/-!
# Sprint 66E Pillar 2B (26/26 Global Unfiltered Atlas Milestone — `36,668` Unfiltered Words!):
#   `ZeroC_k5_d6_e3(3435)` (`34`c / `41` AST, `1,664` Unfiltered Words)
#   First Standalone Active-`e3` `1^4` Side-B Closure `omega = 3 < 4 = r_K = r_+ = r_NFA` — Pure-Kernel Lean 4.24.0

* **Standalone pure Lean 4.24.0 core `Init`** with zero extra module dependencies and
  clean standard Lean foundations.
* **26TH ATLAS FAMILY (`ZeroC_k5_d6_e3(3435)`)**:
  `utZeroCK5D6E3 = (D_L(6) zc5_e3)` (`34`c / `41` AST, zero Church numerals, `K_4`-free `omega = 3`!)
  instantiates `ActiveEmSideBSchema 3` (`m = 3`, `stripped = [1, 1, 1, 1, 30, -26]`,
  `832` pos + `832` neg = `1,664` unfiltered words) and proves:
  1. `theorem_Atlas26_ZeroCK5D6E3_rK_ge_4_every_field`: `4 <= r_K` over EVERY `[FieldK K]`;
  2. `theorem_Atlas26_ZeroCK5D6E3_exact_rK_rplus_rNFA_4`: exact Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]`!
-/

namespace Track66EAtlas26SideB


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
-- SECTION 7: 12-BIT WORD UNPACKER (`radix = 4096`) + `T4096` + `invKill` ACCELERATOR
-- ============================================================================

-- 12-bit GMP word unpacker (`radix = 4096`, `B96_65 = 4096^8`, length field `< 1024`)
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

def Nfa4Op.isZeroOp : Nfa4Op → Bool
  | .zero => true
  | _ => false

theorem Nfa4Op.eq_zero_of_isZeroOp {op : Nfa4Op} (h : op.isZeroOp = true) : op = .zero := by
  cases op <;> first | rfl | cases h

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

def okStep64 (k : Nat) (ok : Bool) : Bool :=
  match k with | 0 => false | _ => ok

theorem okStep64_eq (k : Nat) (ok : Bool) : okStep64 k ok = (if ok then Nat.ble 1 k else false) := by
  cases k with
  | zero => cases ok <;> rfl
  | succ n => cases ok with
    | false => rfl
    | true =>
      have hb : Nat.ble 1 (n + 1) = true := Nat.ble_eq.mpr (Nat.succ_le_succ (Nat.zero_le n))
      simp [okStep64, hb]

def fastStep64 (k : Nat) (s : Stack) : Stack :=
  match k with
  | 1 => fastAtomNeg 1 s
  | 2 => fastAtomPos 1 s
  | _ => fastStep55 k s

theorem fastStep64_eq (k : Nat) (s : Stack) : fastStep64 k s = stepLetter (decLetter k) s := by
  cases k with
  | zero => exact fastStep55_eq 0 s
  | succ k1 => cases k1 with
    | zero => simp [fastStep64, decLetter, stepLetter, fastAtomNeg_eq]
    | succ k2 => cases k2 with
      | zero => simp [fastStep64, decLetter, stepLetter, fastAtomPos_eq]
      | succ _ => unfold fastStep64; exact fastStep55_eq _ s

def invNatFast64 (k : Nat) : Nat :=
  match k with
  | 1 => 2
  | 2 => 1
  | _ => invNatStrict k

theorem invNatFast64_eq (k : Nat) : invNatFast64 k = invNat k := by
  cases k with
  | zero => rfl
  | succ k1 => cases k1 with
    | zero => rfl
    | succ k2 => cases k2 with
      | zero => rfl
      | succ _ => unfold invNatFast64; exact invNatStrict_eq _

structure Nfa4Entry where
  nfaOp : Nfa4Op
  invKill : Bool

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

def checkNfaInvKillEntry (fE : Nat → Nfa4Entry) (k : Nat) : Bool :=
  if (fE k).invKill then (fE (invNat k)).nfaOp.isZeroOp else true

def checkNfaInvKillPow2 (fE : Nat → Nfa4Entry) : Nat → Nat → Bool
  | 0, lo => checkNfaInvKillEntry fE lo
  | d + 1, lo => checkNfaInvKillPow2 fE d lo && checkNfaInvKillPow2 fE d (lo + 2 ^ d)

theorem checkNfaInvKillPow2_sound (fE : Nat → Nfa4Entry) :
    ∀ (d lo : Nat), checkNfaInvKillPow2 fE d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → checkNfaInvKillEntry fE k = true
  | 0, lo, h, k, h1, h2 => by
      have heq : k = lo := by omega
      subst heq; exact h
  | d + 1, lo, h, k, h1, h2 => by
      simp only [checkNfaInvKillPow2, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
        change 2 ^ d * 2 = 2 ^ d + 2 ^ d; omega
      by_cases hlt : k < lo + 2 ^ d
      · exact checkNfaInvKillPow2_sound fE d lo h.1 k h1 hlt
      · exact checkNfaInvKillPow2_sound fE d (lo + 2 ^ d) h.2 k (by omega) (by omega)

theorem getT512_ge {α : Type} (t : T512 α) (d : α) {k : Nat} (hk : 512 ≤ k) :
    getT512 t d k = d := by
  unfold getT512
  have hblt : Nat.blt k 512 = false := by
    cases hb : Nat.blt k 512
    · rfl
    · have := Nat.blt_eq.mp hb; omega
  rw [hblt]

theorem getT1024_ge {α : Type} (t : T1024 α) (d : α) {k : Nat} (hk : 1024 ≤ k) :
    getT1024 t d k = d := by
  unfold getT1024
  have hblt : Nat.blt k 512 = false := by
    cases hb : Nat.blt k 512
    · rfl
    · have := Nat.blt_eq.mp hb; omega
  rw [hblt, withStrictNat_eq]
  exact getT512_ge t.hi d (by change 512 ≤ k - 512; omega)

theorem getT2048_ge {α : Type} (t : T2048 α) (d : α) {k : Nat} (hk : 2048 ≤ k) :
    getT2048 t d k = d := by
  unfold getT2048
  have hblt : Nat.blt k 1024 = false := by
    cases hb : Nat.blt k 1024
    · rfl
    · have := Nat.blt_eq.mp hb; omega
  rw [hblt, withStrictNat_eq]
  exact getT1024_ge t.hi d (by change 1024 ≤ k - 1024; omega)

theorem getT4096_ge {α : Type} (t : T4096 α) (d : α) {k : Nat} (hk : 4096 ≤ k) :
    getT4096 t d k = d := by
  unfold getT4096
  have hblt : Nat.blt k 2048 = false := by
    cases hb : Nat.blt k 2048
    · rfl
    · have := Nat.blt_eq.mp hb; omega
  rw [hblt, withStrictNat_eq]
  exact getT2048_ge t.hi d (by change 2048 ≤ k - 2048; omega)

def jointFwdNfa4Killed (fE : Nat → Nfa4Entry) :
    List Nat → Bool → Stack → Mask4 → Bool → List Nat →
    (Bool × Stack × Mask4 × Bool × List Nat)
  | [], ok, stk, m4, rk, inv => (ok, stk, m4, rk, inv)
  | k :: rest, ok, stk, m4, rk, inv =>
      let ok' := okStep64 k ok
      let stk' := fastStep64 k stk
      match fE k with
      | ⟨opN, ikill⟩ =>
          let m4' := stepMask4 opN m4
          match rk with
          | true => jointFwdNfa4Killed fE rest ok' stk' m4' true []
          | false =>
              match ikill with
              | true => jointFwdNfa4Killed fE rest ok' stk' m4' true []
              | false =>
                  withStrictNat (invNatFast64 k) fun ik =>
                    jointFwdNfa4Killed fE rest ok' stk' m4' false (ik :: inv)

def checkJointNfa4Killed (acc : Mask4) (fE : Nat → Nfa4Entry) (v : Nat) : Bool :=
  match jointFwdNfa4Killed fE (unpack72Word v) true [0] m4_1 false [] with
  | (ok, stk, m4, rk, inv) =>
      if ok then
        match stackCmp3 [0] stk with
        | .neg =>
            if acc.hit m4 then
              if rk then true
              else !(evalNfa4Nat acc (fun k => (fE k).nfaOp) inv)
            else false
        | _ => false
      else false

theorem jointFwdNfa4Killed_spec (fE : Nat → Nfa4Entry) :
    ∀ (ns : List Nat) (ok : Bool) (stk : Stack) (m4 : Mask4) (rk : Bool) (inv : List Nat),
      let r := jointFwdNfa4Killed fE ns ok stk m4 rk inv
      r.1 = (ok && ns.all (fun k => Nat.ble 1 k)) ∧
      r.2.1 = evalWord (decWord ns) stk ∧
      r.2.2.1 = evalNfa4AuxNat (fun k => (fE k).nfaOp) m4 ns ∧
      (r.2.2.2.1 = true → rk = true ∨ ∃ k ∈ ns, (fE k).invKill = true) ∧
      (r.2.2.2.1 = false → rk = false ∧ r.2.2.2.2 = (ns.reverse).map invNat ++ inv)
  | [], ok, stk, m4, rk, inv => by
      simp [jointFwdNfa4Killed, decWord, evalWord, evalNfa4AuxNat]
  | k :: rest, ok, stk, m4, rk, inv => by
      unfold jointFwdNfa4Killed
      cases he : fE k with
      | mk opN ikill =>
        dsimp only
        have hfkN : (fE k).nfaOp = opN := by rw [he]
        have hfkI : (fE k).invKill = ikill := by rw [he]
        cases rk with
        | true =>
          have ih := jointFwdNfa4Killed_spec fE rest (okStep64 k ok) (fastStep64 k stk) (stepMask4 opN m4) true []
          refine ⟨?_, ?_, ?_, fun _ => Or.inl rfl, fun hf => absurd (ih.2.2.2.2 hf).1 (by decide)⟩
          · rw [ih.1, okStep64_eq]; cases ok <;> simp [List.all]
          · rw [ih.2.1, fastStep64_eq]; rfl
          · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfkN]
        | false =>
          cases ikill with
          | true =>
            have ih := jointFwdNfa4Killed_spec fE rest (okStep64 k ok) (fastStep64 k stk) (stepMask4 opN m4) true []
            refine ⟨?_, ?_, ?_, fun _ => Or.inr ⟨k, List.Mem.head _, hfkI⟩, fun hf => absurd (ih.2.2.2.2 hf).1 (by decide)⟩
            · rw [ih.1, okStep64_eq]; cases ok <;> simp [List.all]
            · rw [ih.2.1, fastStep64_eq]; rfl
            · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfkN]
          | false =>
            simp only [withStrictNat_eq, invNatFast64_eq]
            have ih := jointFwdNfa4Killed_spec fE rest (okStep64 k ok) (fastStep64 k stk) (stepMask4 opN m4) false (invNat k :: inv)
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [ih.1, okStep64_eq]; cases ok <;> simp [List.all]
            · rw [ih.2.1, fastStep64_eq]; rfl
            · rw [ih.2.2.1, evalNfa4AuxNat_cons, hfkN]
            · intro ht; rcases ih.2.2.2.1 ht with hbad | ⟨k', hmem, hk'⟩
              · cases hbad
              · exact Or.inr ⟨k', List.Mem.tail _ hmem, hk'⟩
            · intro hf; exact ⟨trivial, by rw [(ih.2.2.2.2 hf).2]; simp [List.reverse_cons, List.append_assoc]⟩

theorem checkJointNfa4Killed_sound (acc : Mask4) (fE : Nat → Nfa4Entry)
    (hkill : ∀ k : Nat, (fE k).invKill = true → (fE (invNat k)).nfaOp = .zero)
    {v : Nat} (h : checkJointNfa4Killed acc fE v = true) :
    checkPdNatWord (unpack72Word v) = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) (unpack72Word v) = true ∧
    evalNfa4Nat acc (fun k => (fE k).nfaOp) (invWordNat (unpack72Word v)) = false := by
  unfold checkJointNfa4Killed at h
  have hf := jointFwdNfa4Killed_spec fE (unpack72Word v) true [0] m4_1 false []
  rcases heq : jointFwdNfa4Killed fE (unpack72Word v) true [0] m4_1 false [] with ⟨ok, stk, m4, rk, inv⟩
  rw [heq] at h hf; dsimp only at hf
  rcases hf with ⟨hok, hstk, hm4, hrkt, hrkf⟩
  rw [Bool.true_and] at hok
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
              rw [hacc] at h; simp only [ite_true] at h
              cases rk with
              | true =>
                rcases hrkt rfl with hbad | ⟨k, hmem, hik⟩
                · cases hbad
                · have hkz := hkill k hik
                  have hmemInv : invNat k ∈ invWordNat (unpack72Word v) := by
                    unfold invWordNat
                    exact List.mem_map_of_mem (List.mem_reverse.mpr hmem)
                  have hn0 : evalNfa4AuxNat (fun j => (fE j).nfaOp) m4_1 (invWordNat (unpack72Word v)) = m4_0 :=
                    evalNfa4AuxNat_m4_0_of_mem _ _ _ ⟨invNat k, hmemInv, hkz⟩
                  refine ⟨?_, ?_, ?_⟩
                  · unfold checkPdNatWord isStrictPdBool; rw [← hok, ← hstk, hcmp]; rfl
                  · unfold evalNfa4Nat; rw [← hm4]; exact hacc
                  · unfold evalNfa4Nat; rw [hn0]; exact hit_m4_0 acc
              | false =>
                simp only [Bool.false_eq_true, ite_false, Bool.not_eq_true'] at h
                have hinv := (hrkf rfl).2; rw [List.append_nil] at hinv
                refine ⟨?_, ?_, ?_⟩
                · unfold checkPdNatWord isStrictPdBool; rw [← hok, ← hstk, hcmp]; rfl
                · unfold evalNfa4Nat; rw [← hm4]; exact hacc
                · unfold invWordNat; rw [← hinv]; exact h


-- ============================================================================

-- ============================================================================

-- ============================================================================
-- SECTION 8: 26TH ATLAS FAMILY `ZeroC_k5_d6_e3(3435)` (`34`c / `41` AST, `1,664` WORDS)
--   FIRST STANDALONE ACTIVE-`e3` `1^4` OBSTRUCTION SIDE-B CLOSURE (`4 = r_K = r_+ = r_NFA`)
--   DIRECT INSTANTIATION OF `theorem_universal_dormant_vs_active_em_dichotomy` AT `m = 3`!
-- ============================================================================

def utZc5E3Body : UTerm := (.lam (.lam (.lam (.lam (.lam (.app (.lam (.app (.var 0) (.app (.var 0) (.var 4)))) (.lam (.app (.app (.var 1) (.app (.var 2) (.app (.var 3) (.app (.var 4) (.app (.var 5) (.var 0)))))) (.app (.var 1) (.var 0))))))))))
def utDriverL6 : UTerm := .lam (.app (.app (.app (.app (.app (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))

/-- `34`-cell / `41`-AST zero-Church closed UTLC term `utZeroCK5D6E3` (standalone active-`e3` Side-B family). -/
def utZeroCK5D6E3 : UTerm := .app utDriverL6 utZc5E3Body

theorem utZeroCK5D6E3_isClosed : utZeroCK5D6E3.isClosed 0 = true := rfl
theorem utZeroCK5D6E3_astSize : utZeroCK5D6E3.astSize = 41 := rfl

private def a26_d8 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a26_d64 : T64 Nfa4Entry := T64.mk a26_d8 a26_d8 a26_d8 a26_d8 a26_d8 a26_d8 a26_d8 a26_d8
private def a26_d512 : T512 Nfa4Entry := T512.mk a26_d64 a26_d64 a26_d64 a26_d64 a26_d64 a26_d64 a26_d64 a26_d64
private def a26_8_0_0_0 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨(.mat m4_4 m4_11 m4_11 m4_2), false⟩
private def a26_8_0_0_1 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨(.mat m4_4 m4_3 m4_3 m4_12), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a26_8_0_0_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_0_0_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_0_0_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨(.mat m4_9 m4_1 m4_2 m4_2), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a26_64_0_0 : T64 Nfa4Entry := T64.mk a26_8_0_0_0 a26_8_0_0_1 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_6 a26_8_0_0_7
private def a26_8_0_1_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a26_8_0_1_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a26_8_0_1_2 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_13 m4_6 m4_1 m4_15), false⟩
private def a26_8_0_1_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_8 m4_1 m4_1 m4_2), false⟩ ⟨(.mat m4_14 m4_0 m4_8 m4_14), false⟩ ⟨(.mat m4_2 m4_3 m4_5 m4_0), false⟩ ⟨(.mat m4_2 m4_4 m4_8 m4_0), false⟩ ⟨(.mat m4_1 m4_14 m4_7 m4_1), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a26_8_0_1_4 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_10 m4_13 m4_6 m4_6), false⟩ ⟨(.mat m4_1 m4_1 m4_2 m4_8), false⟩ ⟨.full, true⟩
private def a26_8_0_1_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a26_8_0_1_6 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_1 m4_9 m4_3 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_0 m4_0 m4_2 m4_8), false⟩ ⟨(.mat m4_2 m4_0 m4_4 m4_0), false⟩ ⟨.full, true⟩
private def a26_8_0_1_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_4 m4_14 m4_8 m4_5), false⟩ ⟨(.mat m4_1 m4_0 m4_1 m4_8), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_7 m4_6 m4_1 m4_9), false⟩ ⟨(.mat m4_0 m4_2 m4_0 m4_9), false⟩ ⟨(.mat m4_12 m4_0 m4_3 m4_2), false⟩
private def a26_64_0_1 : T64 Nfa4Entry := T64.mk a26_8_0_1_0 a26_8_0_1_1 a26_8_0_1_2 a26_8_0_1_3 a26_8_0_1_4 a26_8_0_1_5 a26_8_0_1_6 a26_8_0_1_7
private def a26_8_0_2_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_5 m4_12 m4_2), false⟩ ⟨(.mat m4_8 m4_10 m4_4 m4_0), false⟩ ⟨(.mat m4_8 m4_0 m4_10 m4_1), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_12 m4_15 m4_11 m4_7), false⟩ ⟨(.mat m4_12 m4_8 m4_11 m4_3), false⟩ ⟨.full, true⟩
private def a26_8_0_2_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_1 m4_4 m4_13 m4_6), false⟩ ⟨(.mat m4_1 m4_4 m4_1 m4_8), false⟩ ⟨(.mat m4_13 m4_5 m4_12 m4_8), false⟩ ⟨(.mat m4_7 m4_5 m4_10 m4_5), false⟩ ⟨(.mat m4_0 m4_10 m4_12 m4_0), false⟩ ⟨(.mat m4_1 m4_12 m4_0 m4_0), false⟩ ⟨(.mat m4_1 m4_12 m4_14 m4_1), false⟩
private def a26_8_0_2_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_12 m4_15 m4_3 m4_15), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_14 m4_8 m4_5 m4_11), false⟩ ⟨(.mat m4_1 m4_2 m4_10 m4_0), false⟩ ⟨(.mat m4_12 m4_15 m4_15 m4_15), false⟩ ⟨(.mat m4_0 m4_10 m4_7 m4_10), false⟩ ⟨.id, false⟩
private def a26_8_0_2_3 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_2 m4_15 m4_4 m4_1), false⟩ ⟨(.mat m4_3 m4_10 m4_4 m4_3), false⟩ ⟨.full, true⟩
private def a26_8_0_2_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_1 m4_4 m4_7 m4_5), false⟩ ⟨(.mat m4_8 m4_0 m4_6 m4_0), false⟩ ⟨(.mat m4_9 m4_9 m4_4 m4_5), false⟩ ⟨(.mat m4_0 m4_2 m4_0 m4_0), false⟩ ⟨(.mat m4_7 m4_12 m4_9 m4_14), false⟩ ⟨(.mat m4_8 m4_4 m4_1 m4_8), false⟩ ⟨(.mat m4_1 m4_4 m4_5 m4_13), false⟩
private def a26_8_0_2_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_2 m4_11 m4_8), false⟩ ⟨(.mat m4_10 m4_1 m4_11 m4_11), false⟩ ⟨(.mat m4_12 m4_12 m4_7 m4_7), false⟩ ⟨(.mat m4_12 m4_15 m4_13 m4_12), false⟩ ⟨(.mat m4_0 m4_0 m4_11 m4_15), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a26_8_0_2_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨(.mat m4_8 m4_8 m4_0 m4_10), false⟩ ⟨.id, false⟩
private def a26_8_0_2_7 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨(.mat m4_0 m4_3 m4_6 m4_13), false⟩ ⟨(.mat m4_0 m4_0 m4_3 m4_6), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_14 m4_4 m4_13 m4_9), false⟩ ⟨(.mat m4_4 m4_3 m4_0 m4_0), false⟩ ⟨(.mat m4_11 m4_8 m4_5 m4_8), false⟩
private def a26_64_0_2 : T64 Nfa4Entry := T64.mk a26_8_0_2_0 a26_8_0_2_1 a26_8_0_2_2 a26_8_0_2_3 a26_8_0_2_4 a26_8_0_2_5 a26_8_0_2_6 a26_8_0_2_7
private def a26_8_0_3_0 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_12 m4_10 m4_15 m4_8), false⟩ ⟨(.mat m4_8 m4_14 m4_0 m4_4), false⟩ ⟨(.mat m4_6 m4_11 m4_0 m4_0), false⟩ ⟨(.mat m4_2 m4_2 m4_12 m4_0), false⟩ ⟨(.mat m4_2 m4_0 m4_6 m4_4), false⟩ ⟨(.mat m4_3 m4_2 m4_12 m4_8), false⟩ ⟨(.mat m4_6 m4_14 m4_2 m4_0), false⟩ ⟨(.mat m4_12 m4_7 m4_10 m4_14), false⟩
private def a26_8_0_3_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_10 m4_3 m4_4), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_10 m4_6 m4_10 m4_14), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a26_8_0_3_2 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_0 m4_2 m4_0 m4_4), false⟩
private def a26_8_0_3_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_1 m4_8 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_12 m4_14 m4_2 m4_8), false⟩ ⟨(.mat m4_12 m4_11 m4_0 m4_8), false⟩ ⟨(.mat m4_15 m4_4 m4_6 m4_1), false⟩ ⟨(.mat m4_8 m4_2 m4_5 m4_1), false⟩ ⟨(.mat m4_0 m4_6 m4_12 m4_3), false⟩
private def a26_8_0_3_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_0 m4_0 m4_13), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_3 m4_4 m4_3 m4_15), false⟩ ⟨(.mat m4_2 m4_3 m4_2 m4_11), false⟩ ⟨(.mat m4_4 m4_8 m4_1 m4_1), false⟩
private def a26_8_0_3_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_5 m4_4 m4_0 m4_7), false⟩ ⟨(.mat m4_14 m4_1 m4_14 m4_0), false⟩ ⟨(.mat m4_1 m4_9 m4_1 m4_0), false⟩ ⟨(.mat m4_4 m4_5 m4_3 m4_14), false⟩ ⟨(.mat m4_0 m4_12 m4_7 m4_0), false⟩ ⟨(.mat m4_3 m4_2 m4_1 m4_6), false⟩ ⟨(.mat m4_14 m4_2 m4_15 m4_1), false⟩ ⟨(.mat m4_11 m4_0 m4_1 m4_4), false⟩
private def a26_8_0_3_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_1 m4_6 m4_8), false⟩ ⟨(.mat m4_6 m4_10 m4_3 m4_15), false⟩ ⟨(.mat m4_14 m4_11 m4_10 m4_5), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_0_3_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_1 m4_13 m4_13), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_64_0_3 : T64 Nfa4Entry := T64.mk a26_8_0_3_0 a26_8_0_3_1 a26_8_0_3_2 a26_8_0_3_3 a26_8_0_3_4 a26_8_0_3_5 a26_8_0_3_6 a26_8_0_3_7
private def a26_8_0_4_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_2 m4_7 m4_15 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_1 m4_1 m4_1 m4_7), false⟩
private def a26_8_0_4_1 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_14 m4_5 m4_3), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_0_4_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_4 m4_13 m4_9 m4_10), false⟩ ⟨(.mat m4_4 m4_10 m4_6 m4_3), false⟩ ⟨(.mat m4_2 m4_4 m4_0 m4_0), false⟩ ⟨(.mat m4_7 m4_0 m4_4 m4_9), false⟩ ⟨(.mat m4_8 m4_6 m4_3 m4_11), false⟩ ⟨(.mat m4_3 m4_1 m4_7 m4_5), false⟩ ⟨(.mat m4_12 m4_5 m4_3 m4_7), false⟩
private def a26_8_0_4_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_15 m4_9 m4_1), false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_8 m4_10 m4_7 m4_10), false⟩ ⟨(.mat m4_1 m4_0 m4_0 m4_8), false⟩ ⟨(.mat m4_5 m4_5 m4_0 m4_1), false⟩ ⟨(.mat m4_9 m4_12 m4_13 m4_5), false⟩ ⟨.id, false⟩
private def a26_8_0_4_4 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨(.mat m4_6 m4_2 m4_7 m4_4), false⟩ ⟨(.mat m4_5 m4_13 m4_1 m4_0), false⟩ ⟨(.mat m4_4 m4_0 m4_8 m4_9), false⟩ ⟨(.mat m4_0 m4_13 m4_0 m4_7), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_7 m4_11 m4_4 m4_8), false⟩
private def a26_8_0_4_5 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨.full, false⟩ ⟨(.mat m4_1 m4_0 m4_1 m4_1), false⟩ ⟨.full, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_0_4_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_64_0_4 : T64 Nfa4Entry := T64.mk a26_8_0_4_0 a26_8_0_4_1 a26_8_0_4_2 a26_8_0_4_3 a26_8_0_4_4 a26_8_0_4_5 a26_8_0_0_2 a26_8_0_4_7
private def a26_8_0_5_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_1 m4_2 m4_0 m4_0), false⟩ ⟨(.mat m4_8 m4_2 m4_4 m4_0), false⟩ ⟨(.mat m4_10 m4_5 m4_15 m4_15), false⟩ ⟨(.mat m4_0 m4_8 m4_0 m4_0), false⟩ ⟨.full, true⟩
private def a26_8_0_5_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_2 m4_2 m4_8 m4_11), false⟩ ⟨(.mat m4_14 m4_11 m4_4 m4_6), false⟩ ⟨(.mat m4_0 m4_9 m4_1 m4_14), false⟩ ⟨(.mat m4_10 m4_0 m4_0 m4_2), false⟩ ⟨(.mat m4_10 m4_2 m4_7 m4_9), false⟩ ⟨(.mat m4_10 m4_1 m4_6 m4_1), false⟩ ⟨(.mat m4_4 m4_9 m4_4 m4_12), false⟩
private def a26_8_0_5_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_14 m4_5 m4_13), false⟩ ⟨(.mat m4_5 m4_13 m4_1 m4_0), false⟩ ⟨(.mat m4_5 m4_0 m4_0 m4_14), false⟩ ⟨(.mat m4_8 m4_4 m4_0 m4_1), false⟩ ⟨(.mat m4_0 m4_1 m4_12 m4_15), false⟩ ⟨(.mat m4_7 m4_10 m4_9 m4_10), false⟩ ⟨(.mat m4_10 m4_3 m4_6 m4_1), false⟩ ⟨.full, true⟩
private def a26_8_0_5_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_3 m4_3 m4_11 m4_0), false⟩ ⟨(.mat m4_4 m4_8 m4_3 m4_1), false⟩ ⟨(.mat m4_4 m4_3 m4_3 m4_6), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_0_5_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_10 m4_7 m4_12 m4_0), false⟩ ⟨.full, true⟩
private def a26_8_0_5_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩
private def a26_8_0_5_7 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_5 m4_10 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩
private def a26_64_0_5 : T64 Nfa4Entry := T64.mk a26_8_0_5_0 a26_8_0_0_2 a26_8_0_5_2 a26_8_0_5_3 a26_8_0_5_4 a26_8_0_5_5 a26_8_0_5_6 a26_8_0_5_7
private def a26_8_0_6_0 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_7 m4_1 m4_12 m4_7), false⟩ ⟨(.mat m4_4 m4_14 m4_0 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_0_6_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_4 m4_3 m4_9 m4_0), false⟩ ⟨(.mat m4_6 m4_11 m4_8 m4_10), false⟩ ⟨(.mat m4_8 m4_0 m4_0 m4_8), false⟩ ⟨(.mat m4_0 m4_14 m4_0 m4_10), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_12 m4_10 m4_12 m4_5), false⟩
private def a26_8_0_6_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_7 m4_11 m4_14), false⟩ ⟨(.mat m4_12 m4_15 m4_1 m4_10), false⟩ ⟨(.mat m4_3 m4_8 m4_15 m4_3), false⟩ ⟨(.mat m4_8 m4_8 m4_14 m4_10), false⟩ ⟨(.mat m4_2 m4_9 m4_7 m4_12), false⟩ ⟨(.mat m4_10 m4_1 m4_1 m4_0), false⟩ ⟨(.mat m4_3 m4_2 m4_7 m4_10), false⟩ ⟨(.mat m4_10 m4_5 m4_11 m4_15), false⟩
private def a26_8_0_6_4 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_15 m4_14 m4_6), false⟩ ⟨(.mat m4_1 m4_4 m4_6 m4_2), false⟩ ⟨.full, false⟩ ⟨(.mat m4_1 m4_4 m4_4 m4_5), false⟩ ⟨(.mat m4_0 m4_6 m4_0 m4_8), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_0 m4_6 m4_1 m4_15), false⟩
private def a26_8_0_6_5 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨.full, false⟩ ⟨(.mat m4_1 m4_0 m4_0 m4_7), false⟩ ⟨.full, false⟩ ⟨(.mat m4_1 m4_6 m4_4 m4_5), false⟩ ⟨(.mat m4_6 m4_3 m4_7 m4_12), false⟩ ⟨.full, false⟩ ⟨(.mat m4_4 m4_8 m4_4 m4_0), false⟩
private def a26_8_0_6_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_1 m4_14 m4_3 m4_0), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_0_6_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_64_0_6 : T64 Nfa4Entry := T64.mk a26_8_0_6_0 a26_8_0_0_2 a26_8_0_6_2 a26_8_0_6_3 a26_8_0_6_4 a26_8_0_6_5 a26_8_0_6_6 a26_8_0_6_7
private def a26_8_0_7_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, false⟩ ⟨(.mat m4_0 m4_1 m4_0 m4_2), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_0_7_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨(.mat m4_13 m4_6 m4_4 m4_0), false⟩ ⟨.full, true⟩
private def a26_8_0_7_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_10 m4_4 m4_7 m4_15), false⟩ ⟨(.mat m4_8 m4_6 m4_12 m4_4), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_0_7_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_14 m4_10 m4_14 m4_4), false⟩
private def a26_8_0_7_5 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_7 m4_9 m4_15), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_5 m4_6 m4_6 m4_10), false⟩ ⟨(.mat m4_0 m4_10 m4_5 m4_0), false⟩ ⟨(.mat m4_7 m4_8 m4_8 m4_1), false⟩
private def a26_8_0_7_6 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_13 m4_4 m4_2 m4_13), false⟩ ⟨(.mat m4_7 m4_11 m4_15 m4_9), false⟩ ⟨(.mat m4_4 m4_13 m4_1 m4_9), false⟩ ⟨(.mat m4_1 m4_0 m4_15 m4_9), false⟩ ⟨(.mat m4_15 m4_3 m4_1 m4_4), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_0_7_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_3 m4_7 m4_13 m4_9), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_64_0_7 : T64 Nfa4Entry := T64.mk a26_8_0_7_0 a26_8_0_7_1 a26_8_0_0_2 a26_8_0_7_3 a26_8_0_7_4 a26_8_0_7_5 a26_8_0_7_6 a26_8_0_7_7
private def a26_512_0 : T512 Nfa4Entry := T512.mk a26_64_0_0 a26_64_0_1 a26_64_0_2 a26_64_0_3 a26_64_0_4 a26_64_0_5 a26_64_0_6 a26_64_0_7
private def a26_8_1_0_0 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_7 m4_6 m4_15 m4_8), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_64_1_0 : T64 Nfa4Entry := T64.mk a26_8_1_0_0 a26_8_0_0_2 a26_8_0_4_7 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_2
private def a26_8_1_1_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_9 m4_0 m4_6 m4_6), false⟩ ⟨(.mat m4_0 m4_5 m4_10 m4_13), false⟩ ⟨(.mat m4_15 m4_9 m4_13 m4_7), false⟩
private def a26_8_1_1_3 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_4 m4_7 m4_4 m4_9), false⟩ ⟨(.mat m4_1 m4_11 m4_8 m4_3), false⟩ ⟨(.mat m4_8 m4_12 m4_12 m4_11), false⟩ ⟨(.mat m4_11 m4_0 m4_1 m4_9), false⟩ ⟨.full, false⟩ ⟨(.mat m4_7 m4_10 m4_8 m4_6), false⟩ ⟨(.mat m4_3 m4_11 m4_3 m4_9), false⟩ ⟨(.mat m4_4 m4_7 m4_4 m4_11), false⟩
private def a26_8_1_1_4 : T8 Nfa4Entry := T8.mk ⟨.full, false⟩ ⟨(.mat m4_9 m4_0 m4_11 m4_4), false⟩ ⟨(.mat m4_0 m4_10 m4_0 m4_13), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩
private def a26_8_1_1_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_0 m4_0 m4_10 m4_13), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_1_1_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_8 m4_12 m4_14 m4_11), false⟩ ⟨(.mat m4_0 m4_5 m4_12 m4_7), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_64_1_1 : T64 Nfa4Entry := T64.mk a26_8_0_0_2 a26_8_0_0_2 a26_8_1_1_2 a26_8_1_1_3 a26_8_1_1_4 a26_8_1_1_5 a26_8_0_0_2 a26_8_1_1_7
private def a26_8_1_2_1 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_1_2_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩
private def a26_64_1_2 : T64 Nfa4Entry := T64.mk a26_8_0_1_5 a26_8_1_2_1 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_1_0 a26_8_0_0_2 a26_8_1_2_7
private def a26_8_1_3_0 : T8 Nfa4Entry := T8.mk ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_1_3_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_1 m4_8 m4_11 m4_12), false⟩ ⟨(.mat m4_0 m4_8 m4_0 m4_14), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_1_3_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨(.mat m4_9 m4_14 m4_11 m4_5), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_64_1_3 : T64 Nfa4Entry := T64.mk a26_8_1_3_0 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_2 a26_8_1_3_4 a26_8_0_0_2 a26_8_1_3_6 a26_8_0_0_2
private def a26_8_1_4_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_12 m4_9 m4_14 m4_14), false⟩ ⟨(.mat m4_0 m4_14 m4_13 m4_10), false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_1_4_3 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_1_4_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a26_64_1_4 : T64 Nfa4Entry := T64.mk a26_8_0_0_6 a26_8_1_4_1 a26_8_0_1_5 a26_8_1_4_3 a26_8_1_4_4 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_2
private def a26_8_1_5_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_64_1_5 : T64 Nfa4Entry := T64.mk a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_2 a26_8_1_5_3 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_2 a26_8_0_0_2
private def a26_8_1_6_1 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_4 m4_0 m4_0 m4_6), false⟩ ⟨.full, false⟩ ⟨(.mat m4_10 m4_4 m4_12 m4_14), false⟩
private def a26_8_1_6_2 : T8 Nfa4Entry := T8.mk ⟨(.mat m4_0 m4_5 m4_8 m4_14), false⟩ ⟨(.mat m4_1 m4_2 m4_1 m4_3), false⟩ ⟨.full, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩
private def a26_8_1_6_3 : T8 Nfa4Entry := T8.mk ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨(.mat m4_15 m4_5 m4_13 m4_5), false⟩ ⟨.full, false⟩ ⟨.full, true⟩
private def a26_8_1_6_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a26_8_1_6_5 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_8_1_6_7 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_64_1_6 : T64 Nfa4Entry := T64.mk a26_8_0_0_2 a26_8_1_6_1 a26_8_1_6_2 a26_8_1_6_3 a26_8_1_6_4 a26_8_1_6_5 a26_8_0_0_2 a26_8_1_6_7
private def a26_8_1_7_3 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩
private def a26_8_1_7_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a26_64_1_7 : T64 Nfa4Entry := T64.mk a26_8_0_0_6 a26_8_0_0_2 a26_8_1_6_7 a26_8_1_7_3 a26_8_0_1_0 a26_8_1_7_5 a26_8_0_0_2 a26_8_1_6_7
private def a26_512_1 : T512 Nfa4Entry := T512.mk a26_64_1_0 a26_64_1_1 a26_64_1_2 a26_64_1_3 a26_64_1_4 a26_64_1_5 a26_64_1_6 a26_64_1_7
private def a26_8_2_0_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩
private def a26_8_2_0_6 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a26_64_2_0 : T64 Nfa4Entry := T64.mk a26_8_0_0_2 a26_8_0_1_1 a26_8_1_4_3 a26_8_0_0_2 a26_8_0_1_0 a26_8_2_0_5 a26_8_2_0_6 a26_8_1_4_3
private def a26_8_2_1_4 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨(.mat m4_0 m4_0 m4_4 m4_2), false⟩ ⟨.full, false⟩ ⟨.full, true⟩
private def a26_8_2_1_5 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a26_8_2_1_6 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a26_8_2_1_7 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a26_64_2_1 : T64 Nfa4Entry := T64.mk a26_8_0_0_2 a26_8_1_5_3 a26_8_0_1_0 a26_8_0_1_5 a26_8_2_1_4 a26_8_2_1_5 a26_8_2_1_6 a26_8_2_1_7
private def a26_8_2_2_1 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a26_8_2_2_2 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a26_8_2_2_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a26_8_2_2_5 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a26_64_2_2 : T64 Nfa4Entry := T64.mk a26_8_2_1_7 a26_8_2_2_1 a26_8_2_2_2 a26_8_1_4_4 a26_8_2_2_4 a26_8_2_2_5 a26_8_2_0_6 a26_d8
private def a26_8_2_3_2 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a26_8_2_3_3 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a26_8_2_3_6 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a26_8_2_3_7 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a26_64_2_3 : T64 Nfa4Entry := T64.mk a26_d8 a26_8_2_1_7 a26_8_2_3_2 a26_8_2_3_3 a26_8_0_1_1 a26_8_2_1_7 a26_8_2_3_6 a26_8_2_3_7
private def a26_8_2_4_1 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩
private def a26_8_2_4_2 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a26_8_2_4_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩
private def a26_8_2_4_6 : T8 Nfa4Entry := T8.mk ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩
private def a26_64_2_4 : T64 Nfa4Entry := T64.mk a26_8_2_2_1 a26_8_2_4_1 a26_8_2_4_2 a26_8_2_3_3 a26_8_2_4_4 a26_8_2_2_1 a26_8_2_4_6 a26_8_2_4_4
private def a26_8_2_5_4 : T8 Nfa4Entry := T8.mk ⟨.zero, false⟩ ⟨.id, false⟩ ⟨.id, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.full, true⟩ ⟨.zero, false⟩ ⟨.id, false⟩
private def a26_64_2_5 : T64 Nfa4Entry := T64.mk a26_8_2_3_6 a26_8_2_2_5 a26_8_2_4_4 a26_8_2_4_1 a26_8_2_5_4 a26_d8 a26_d8 a26_d8
private def a26_512_2 : T512 Nfa4Entry := T512.mk a26_64_2_0 a26_64_2_1 a26_64_2_2 a26_64_2_3 a26_64_2_4 a26_64_2_5 a26_d64 a26_d64
private def a26_1024_0 : T1024 Nfa4Entry := T1024.mk a26_512_0 a26_512_1
private def a26_1024_1 : T1024 Nfa4Entry := T1024.mk a26_512_2 a26_d512
private def a26_1024_2 : T1024 Nfa4Entry := T1024.mk a26_d512 a26_d512
private def a26_1024_3 : T1024 Nfa4Entry := T1024.mk a26_d512 a26_d512
private def a26_2048_lo : T2048 Nfa4Entry := T2048.mk a26_1024_0 a26_1024_1
private def a26_2048_hi : T2048 Nfa4Entry := T2048.mk a26_1024_2 a26_1024_3
private def a26Tbl : T4096 Nfa4Entry := T4096.mk a26_2048_lo a26_2048_hi
def atlas26Nfa4EntryNat (k : Nat) : Nfa4Entry :=
  match k with
  | 0 => ⟨.id, false⟩
  | 1 => ⟨.id, false⟩
  | 2 => ⟨.id, false⟩
  | _ => getT4096 a26Tbl ⟨.id, false⟩ k
def atlas26Nfa4OpNat (k : Nat) : Nfa4Op := (atlas26Nfa4EntryNat k).nfaOp
def atlas26NFA4 : PromiseSafeNFA 4 := nfa4OfOp m4_12 (fun l => atlas26Nfa4OpNat (encLetter l))

theorem atlas26Nfa4EntryNat_invKill_sound : ∀ k : Nat, (atlas26Nfa4EntryNat k).invKill = true →
    (atlas26Nfa4EntryNat (invNat k)).nfaOp = .zero := by
  have hlo : checkNfaInvKillPow2 atlas26Nfa4EntryNat 12 0 = true := Eq.refl true
  intro k hk
  by_cases hlt : k < 4096
  · have hc := checkNfaInvKillPow2_sound atlas26Nfa4EntryNat 12 0 hlo k (Nat.zero_le k) (by omega)
    unfold checkNfaInvKillEntry at hc
    rw [hk] at hc; simp only [ite_true] at hc
    exact Nfa4Op.eq_zero_of_isZeroOp hc
  · have hge : 4096 ≤ k := by omega
    have heq : atlas26Nfa4EntryNat k = getT4096 a26Tbl ⟨.id, false⟩ k := by
      cases k with | zero => omega | succ k1 => cases k1 with | zero => omega | succ k2 => cases k2 with | zero => omega | succ _ => rfl
    rw [heq, getT4096_ge a26Tbl ⟨.id, false⟩ hge] at hk; cases hk

def atlas26Chunk_0 : List Nat := [
  1657331733326049269859479686854441125107773675049777377848241757483242351426500994890752840101237770431488604064543675977491562390549361514236367359110153221457341643183738748085720443093686455395907601779075914234505660892665859394964856732574442758898501709024452509852647795961531639389766348932128878878182722220494075786891962943957091056082784732739982684053239616738193172402196412593391841018881522880240523739800487982605129452726771290399674762648120236258618784254482246295156448909742328754584580257828154660857468732704603042539332202592713249043161226862056806637499758688568108226579514734130298584100658661205020523322027175396645314732538002964844954092776033936303896745050457237251286283701424212394808005905834212594780569037207019527450195320638987266306265706464087318565687246795404912609913314486667621590220639890777974924144058886636470223366367969765499070284693987627709978424795843861334758944305212194729936125368403809146655092954464874976178624138926005121757947010410503990117108457130273454674169473754185625773694825827194293638621838587066479192968328047531186876470017934985823541,
  165706180767191292089899117155053517192887065111642494586796691958306912906076006504992981784385859387036109321801682632271504877768270888330080841167837895533714048303629784224291836391077483028098674946008427546605202320065915695211943666325229302670820852658143105868842027626336785947323331946066893067575582292955398716773244497981325083600579590435168229027103309904347089972102546124049707426280701591350703878037969450098482678033168702123669885540190065671298851971,
  22897064123622612329333883728531133843981446663715923295233574277216162656396741996203525608514189550458896876757179599814459877314683633659279644503018886723048101487357998000894604809370841801518731204871728871595407535709449137417166194092100170865345099576809046137462366876241508434054789805850587734549557284111329660261790856559391804484249203761055839689462049292138693344063207572374555758,
  1026739865407335362372829984117271859288637104267049499559670837173103657532376982965571930106936323043382290302263166400731052116971382700094922851373215918971385923317401249989585899992216837657974530804866017539320323129530915969662520512162231840851040888377764975912757430345795809512582871868422758658886933532919214732341231511679114335342305479778,
  772433223656320512471569284098669522899380065713708825477755011361026141317645916880344010213682200309252966769815105037961160790736597664360853183641769836620226952529817225807695834909351224001470158815822681062352938678836980753328014034242448579173432541768709557956492699891747278578184607742458909547832499244120,
  9749477949247650617062671833931305432936705092588552712864458828156250618506224022428701054524931452706120919627053734941379338536602875341681352801329494349383709133452523644623116016585041769193581242190196865222273426867970194805822607917227545811678023457843282661228959368792806263888,
  63987276341470691104594114773286289689862013330970164987858245270171281270610072509911750924111826317330949588189769290327851906623995125437535471532887899956548959616801999161317917606606613962367593813109118753714644551347509570495513800682960559668035866646500498506,
  26058060613480271497080645770797106683239321436207689553539587364856727242101422442410063255347853498490814191556066484383277595062043603423249464495297297457936369359320523474765726920198632739020525930270959651990608188984479192312712258,
  5518008968405269345686795380197650670183716396781070031471632756987298924622928213758490272623197792247356385853054271327019397457389816989882448347501725201949622524576141922451967626836441128942840337739548268170300,
  44391551107982098607033484875156846457811398348593864551209137175882784471692788818836337834432038918003128351035415094761025528811999852336700027132380154529514845613380957435682114658061665709110,
  879069545312276201692095569299899622341696061358629844281651691789223035602583269053082914967683070906258155867011196365054901645508696184796818662273904030764,
  20166000230133341306914894110062663866876556133506708401492819588884621907098434348886541159044074899367142740822702090628130,
  21971005632626924747727269345069548342524407378646782718992
]
def atlas26Chunk_1 : List Nat := [
  1437506133132491595895911279322480724241482231884695722650584000231099164269443967135704379159636581287129277349304968114638780826137634411321206467813613853440492603840382966115223904519378900348331335707683501742994933480237633941040135760575709752171754199996187972478251319873932146496095226014860491502491806902089743780272226934081325867516286769578661310940695312686632527125397709359547514401572768143033000688839063183932039845182522878986088803748966256269961105892611159294030713734759917422233027679953848942092212657581647646400698910284129811770699286178756951082553542288389719562064062401515338527463805837441472666134342875534713913869894033855131227593134287831175722112987118803588741785909230877170767728569550615741401226810116680649698533309893029083058736293819542767473338992693448091959377746502573497709726730544174261410823814045464601675970069819403736375909470953133475488068244354961455978215663400909136677289937566500854476305136942548359210127275938468089339921929060855795246397420223654354449702059807552137506784416038950892602203652206514560797357194288233211184,
  40455610538865061545385526649182987595919693630772093404979824309603890393407233902411913884892115391015012073395944658559107020176030533134901896679838608088555852610857395726180699618155108352383594144336974535246701832951949302440698489726769939666126528293898343958638896869166354256153371067819372700566821865822317839021293172523144509447664357950940124363799225070974995890356120306114844139917332744424200865582745160819904938184885302279258683012230789742988418,
  80109688753261676374996386540301122194958062061427596441562749376441724771089793567414151276659875033543655068553564025358204608894210140691379873943329672943474081932114504900971216712457770187406713399155516409291097997758403927027751519202390217472515303222289257666238171625856274493415460010717426434413982080478330557262109294812472772706494832130862524509563134743099641813312843978486320238,
  1026739865407335362372830196351417036189272683611534094266165663628443686177316383910769964823081071497404183246356430634353974096582082137260928477765518828195624873853183549045635508756775957229447514788196369491696406650944676165319628568407141808750593889095709466343202591915189337024920704977773391982182519069124474939982709341933416056024176125026,
  23940482340199516096896699244516101940251744051042511888280958481555931694887119962388863259035319626872544115697278656982909906914152429052211781503264003306084841671024618080243058025244022858350741326144688749489389275037491328600591008350809037654483565582600408507458094431588638053433456897188094867538272690637912,
  9749477952580948316138733620690126017816898888088493424330698741760485240135732373756144677821047825134374863984711008017362007901539266471667347516842368334634996757775106681804064223600170456307863028214835158948782256021041613968558048943579455237448053622865061001156662774199046124624,
  2064532260385512370807443190215814219611823300572323561688734803167612650930483923095701689542281971947900137805815300306641700904583025093635075826411278934921285289968799513359981357763826361973050419776645115308058583874223524999470343263654183273318877823819066442,
  26058060604571151038758618547634514083474908425592658415079972907415692010318721687540688094231674219005485311815677402164571086175489302321055138103860249079816399908865385672768630287484127543943784015503058348253335276154187922442030146,
  19305793031369441208934561778914883380923263444092160474575885621654636983912723184833876023310346807947656652937349223595500506880945328366382861662010903323811840484038952292494977122417692145431676828963437056887868,
  1168483849870994183963337608081960509406932497102515091007514769561204666818588603571719460248775097112309297407975125999169105169226509412215269280345574875106939185970718800579625468192534572086,
  3075590271627192228938386001960630543940493631217969988101187044187429918491156523455270579013149472829316567029446856494577911061530496168989587051406069599276,
  2313816953434719508140923292427443845568236912921510831218531214317623945675853399811713862982781118237789205729055954971682,
  21971005632626924747706661442603600356926703341880003800080
]
def atlas26Chunk_2 : List Nat := [
  129613900250101185108642232749428106577373609072830605487528913337425415444373097001784719385363707487114110453412418799452179343027595949128364691213089949792828673835580208017235880538566184214643867775217699520233899238463482062164820048858768163111515311033687826901595515097884735447832789922160773535954838422596302322832180905541005127952560280099026653974251014809254508775798251149365587778555832157671609868529836619499871216199257434704513407314460454984662865595615893631479701924681847392824395017412497250978647458125983543575203620843583035134852350638145993856336102966640926255845276337622244661473178907383725475478825511366104263408965399712515021617762328901662874196831726925244855526172643774518920081948452743728367020026272952508730225529525661441611967137239027817893186416509729378636782105360482295589681086544844496984960307985333899292332129542493933403839483715840744399706948184775980138305485998654262156138829393483035040203742539834636,
  40455610538865061545385516196117239378890082839110342970102117799653129379272028531170447462497714690524301949223539421159131439331077859731401427459362880159906860407829465086753429745150976965131011852991512861713739039019135825942328436671607112794761053475601593092623420492314183052506739474510952438585171926855689026325866210844761646474336364151711238347805257496449467032400897451484710918061666187615599045035475499503432737112925670275056811885577244045302914,
  22897064123622612329333889053133176789756793601767624613878608026659649615450182978811285132179064767670988549179008427399482473105511639954926640349767549178009009246394763275770896605810951749271773743311102310605945375011288852662465488046979162792302647020856803095877882918834135012752269160655837530190267861151975481683105395888698304854471349407010830500495700240376808142361060495346109550,
  1026739865407335362372829984117271859288637104267049499559670837173103657532376982965571930106936323043382290302263166400731052116971382700094922851373215918971385923317401250082553253415543539029590745423516742320145595264996035389005748668814496635592487086428461151528968294888464587829269027283689676664610252180438734415235542306018710650719978916962,
  772433223392229460660747856938724906380756397932487259760137296573632253945936679980129512490996937120863795577961201495453642977878238253521823277807597607227074027616843764527784678257621384836610723944234566898630136236143283212359189710575860371568329138809291729253688442639053873469269717526583538628435879408728,
  9749477949247650617062667551452985200544430718207444940699705168210883387866229025167409918579150895159426256470301996061330052121832396265890984483804625332542644481241371581605769438586681047512372826230450539587934686046331362754604431492258288118488007275196809460922348552276783664208,
  2064532260385512370807443243559929708650597699224881110572200998976940431921723748502836239769968328609178490094623182353035060587055229101822469697193674163159123209351134756886307865401190187659845187014908759945624605751049055870766266688239769351340729395440528458,
  26058060604571151038758618547634514083474908425592693181248375498035777986745223504519333239342011809190384108759835902061560449709172011508338766362123998120773576956913433563162652156712364309027754040383103954613742791783836022768405570,
  5518008970291848985500813539848915708735579423934568016084123238446423920605414759437308616015561144482260113316138567476510484468980380007547171982454656446595489833926144384126268232525786071942982700848131233297468,
  36215514979784974618799445430962184116401466016157066077544138575284895891228154649510915721463649936686654437881918114353088623870867975298319894263404569186198452736192885230592979075433839526966,
  879069545612825678081584538092476460811645933825016398290000762152734691165093384498653157883901750758250477764443267012272151317182304162730209626351833461804,
  2313816953434719508140923292427443845568236912921510831218531214320758665302547548834195323751263019713616614030425257413666,
  6279783791848115364266084308394576762177342111601175563280
]
def atlas26Chunk_3 : List Nat := [
  20648685605876473115081169096549052985727677454039608033660799537174304392462504772363483487993203022876658104496014336408116455738746023579823893911203857957968820260019698099624718939843870631453354064487993852850844920774258629252550206051271138735720485279435941625461765066980842268263102080433158749670590151255230345632089921336232442743998342131146324585607446580520586269783093106740646227874251774164680504776509749202751821720468563876431910782793565749014444718707073251654083044787656673119770810602201377023783924775916893640600889276018523069496054340964450892152436405558873960767894185495192762731255182499219668470574906931114227095547832103930550337242953954444804239720373031509886782974692722447749280242543782592654568519792848532634903301147592206999205675526819619797641933568359278269026849083093447086930081609682752802988317434513332793009049489952287406295349907375266672194634124540,
  9876858041715102916353895742936580777149879983243820350346681960802861391469558218505647200641659852191841950495735649763633193923538713550135407051797248193191928380100250108611681435416963852203913729071945372269902005394634030024043163699726720931872789548762366974511345304080595834312456041551598941118949325225190253827865478676736180179094866681337210172988162811772435260226072167015321845259736234056262501376702065809292876992233768196278515796592154532993,
  838196296024215400254008971682931483284253448962953979409361801400581756350917925649144661219096367095740817849559269886040290247124689737347874734443682952482968555436332245574386782243976773582069645503325621540894612166550548735352647448925517521495333459582007907955439334965758933217372066736256627730102184363741039820529064547458208771438544673594182676044374583316456454148566616315626605,
  1026739865407335362372830010646540017714828882681009218156517290982225372654416000123875462951371084995937270436815795549443543766734856769566508648204528992228906570917013325365715213692411748236246231715943726798321165866271630012412550039666620588153161993569241227286721906970935745978299089151438809048934802404006394045576426191510219304046663144546,
  772433223392229460660748116397965136016773182106859982786080588215997416889249482634705146124121920776032397143412454010152461782860807601566661306347773577861689811261478994273936234442316083102060886271821742589626623136407475344936437605947642118063037202601063822588373457318915911493899095835550605252222443850840,
  9749477949247650617062669818647601942256473138902318358521335064130265701241754743995069014364388860044006437093128644970351081401480583505307762517631751993252591385426385354245809729874713825023729699164078493895324292082574989176765093048027239364641959603769918972907016220930446724176,
  7223154720081401326319827775714581375227276028908691983635030526809461018432770683601932882715361857915652492954042597892580148954935763171042985455671750598739811418333291379243002026243746720693976572285367145504862119145128598035048825702269501787444955644537343050,
  26058060613480271497080645770797106683239321436207689553539639796859657539491050081775758214565188681033448435415224551946076598261299334965654849811562545440002575844220393297030781744907228831830374427915925725790308729095142636838194242,
  168259043195089477680899576948826361061585702260108196466490788055825327740816432593227659888814433995074519422878582159458223692680027355230617772669358862694880723699229140800380211595186229032733231303514985671283772,
  7272782297482861872758884690421413467028699119453659090518106717990083385874146098435046822375517322858401115430393767304517251012672660908899015817727943372820387753586882880445176917399061557,
  879069545312276201692095092334127534382738892569284271453195367528019257260427903155209653617145314284463693790662197488514885805960237952899060096668427881516,
  2313816953434719508140923292427443845568236912921510831218531214320758665302547548834195323751263019713616614030425282587682,
  18836286005932775725225200675350635081776810046615480962064
]
def atlas26Chunk_4 : List Nat := [
  20648685605876473115081183501807332087763143546969445630998134919993461082981664185678443148558006909649092940222725688472037194137153407910678670033150957966807479594291307996190548187186022078587338445914226432705800593982888351858979157295954599435612912592147019753562040109679486293156784645525522233164075101415380308820030836983258257636536005742205231853682421807356760741832267255171821644050195974633705290895157521113080354274598558403722362265505284653875971546225503597572084279364056563258337465413184629799281615148834148980392112151094069222657669099947348699436360126159607414565732434668049856859764906905806730944328850615859309928604518918157282421905048736181245502089144521933056837653248174938651399242376238705506612579335565155487014098525962023766069534070445904656334867897659415495245137124264227231135246187593447914772106587041706717005102897198509554983926734428774597386764815612,
  2411342295340601297937961270237477928238162521342027413846717256479137197870689427390483989440234193874865354210335827018574396619341897864076773348692135879797312758291151540167667862321743258922712545525987629188725959614568634361278062741638099339100594975951139180876077566342922681735896267012066498466946740141895306573552828780092973601388510926227975806918457070294961708270153453980556935638067383084756242225866928617035378067474083195373845253502022784,
  125744078184918100013040218252403484686979828415793924028109680814489641245383794419484060792789508171937454601959111716496361076828532555936530599975526765180563387932948728664641760320432050068220786231323199616945373422398128738685838231299418887011328442325731249200500883254438987463179895176132528063540091124262346549332734520338529783778472285731049473818528668940308624780542500016563309,
  1026739865407335362372830196351417036189272683611534094266165663630927011677426787392163347913518852712838334880979771656785856436983765366905194360329101537962925129691870203764468514852067764133786140794788525101366048395450718950536774099811883878192282757879194080071427727033495981587475260302175532467457421849151111114439354918894530329041807871074,
  772433223656320512471569284093869451783214524520116172315705514925263210099670797078117852416493032061186360809820730704486689279505355482620029348688727002470535560797687236093385075809745050007344862408270294351556279178519580036599761096857111692660908278498287374847993898562112500775696361652424810436694995262552,
  9749477949247650617062674353035934642766266720397191185365302508485414452642787888973413954567123619899077947410959402560871295520205001279548144101763524425347230126718426642408741800613358900293435885330361837464043403424089846206232156153886574245976805977914309526153801463564752391248,
  63987276341470691104594114773286289689862013330970164987858245270171281270610072509911750924111826317330949588189769290327851906623995125437535471532887899956548959616801999161317917606606613531676517633465532863969193194657919695872739829520404362354664282736683922506,
  78161462041513228569027043215784046937109910350136735779608543523137621246676225423971408916628137627297071173115632676936014627653010867628094058292129535401392010540530415096504021249474140735986295228023379972855378661796943215156268098,
  278578826363704361269925179895178015553713741546776495345871524239933290138987275321915438864514617228459508905451695590080421852080617612804718742941359584083076804110377103014434801980232871371254499001792282295888956,
  285274377409910689444174154383938460709963657154341865851156694910049787359758722733469587676877373462198930342011869425950079078679306766584203598116951199314617561916741612947754275794519093,
  879069545612825678081584538092476427919551117720589906874771526575044674678545447831712768563407322734535216724170986731987494792602331687904186289094354013228,
  161459575702265244761650038931709915256174100701235247934697914914459867524704344115515063194367683728360214689265073185,
  21971005632626924747727269345069548540919732396219003046928
]
def atlas26Chunk_5 : List Nat := [
  1230757570616988725369046817214896763286483351152558667614024811611868377155412495553008134281986253009166583024343401665550159036631627674686188833527352249375658963113013491303920443884636658931722883365385764403919556193593498016842039786368973853724341570945260420866195428350416000250675448306879278089236556949188765622937357292856923944552517899603583667276717750316397586910848989195587369850688288811763555716820293586030600400964314770655994816059823639398914207797916635612880129107632568468073413503877842767278901532850927274077869540493696649097440909214986376909372933522576586527059974243115057983102901167569406908387443712184139042876695667670132042022125973015365744049399041364502905568458454878721984798297488931050543159683158144752385931392695266605931284436080259815158878975184668334013310379247248201778112118986522167471613844290918483326699597647139987901277403213711708302586,
  2411342295340601297937960958711898281085498974534607806561654341559041522847283475421837297040645245828255952260187668750505810064303836937752374223029554236392477076893386019807346720638164237387279126334969052032526210686484609635398842895781450254994340101232804718478976185397023733940279794391547276880331356412091631577972105054101940594121382416894881406031726933964990218614289160942186948196094352304337495181396454516669199666120366039368624950283865216,
  1364771373487866659720771534951396813629951874239201742126558677984247365975185751688690519840370985892945341870616650570300810177009322263476293391291831646969777827736699914661908441591420006861018574725473434369132179049658820201798213987462348339014061735000477431872486220408535487088867700858383297170785482067665325719524461844416090595761545248427916815858988270823656012958622813292,
  250668912452962734954304305447956627356354997971662000326643282891677852366038715146429221292345785997595535511000622800084639327129445526749769307671576958416120444501656730923416242159653668421851494220069822445145680831096545490510369198360972284459428100885832740638150342129837057736141112550596205420793340559280188499548738151401562044019438689,
  2316922620833280577939942641730210306873192826905388045992986396442495982315137618191206652775224289937277010059402329778888239833159427888762586163266895640447179799898915462174103098869199341754917710418297622585824732768986574832158107441053465090449301728180697227694219341838432133225745980177768172477361858546776,
  9749477949247650617062671833931305432936705092588552712864458828132670032985152853587294090872381579556185376334156219889333392150661120897212925719332231324858363348599828658098823047580471002654031868595094525613591179989459927944905950201115743568195387055273687848766191774324842572880,
  7223154720081401326320046753712424460516192770040905212669781609818127049628714270113521920078110373539327372239997488494149465109571136939130989461753275216272087325246316131600903769365097147150013628018550501781728803165998184081454396452318473005420787321284957258,
  26058060604571151038758627973141736953154392818056258446902892064303548950530836753240539671828682609752793257641795282217818298216678379929685580344981425571483918655810909082903263298509822933026270957209255788524558820283552852951608386,
  209633173074929525067471816140550825088072334258270671952805494810280392006527509486135172249987605419669342526807668944758316881758661723685201340281402655033276860071505563900909182465721441552579905833931293142903868,
  285274377409910689444174353401501391217912397464166123602620469714042356947873467824287626082289160141647511800344454571120904441495680629744698449980477920779303749747665610099777248019559477,
  27245525293348586360797272912478344844344508439071729498788521897326745163111582713433372079915105936971932944586125932542921007902786337934782682382530070449196,
  161459575702265244761650151571658724561141597357203629034053898542175222424707887811975418590677403178678129364870489121,
  6279783791848115364266084308394576762177342111601200737296
]
def atlas26Chunk_6 : List Nat := [
  11412447445867840455162778671367361225670819984013341891192410293091226619945727689222345556144397676374385589698458581649356138660778034058846765556809910776584404614553879534668765722240172069498956385473777895404761467493165591448162164472436438335325221591921137894030871807446681695444487652011548716501911392298336107150727297457979558666447602132114976563059675491378364512616756278094575571376735166880771161927822538194062536370371159502488787419603659478215206861139314124942325714058579578918539055237674586601596654240264624080121129648733771818747728274934388859696974311356223570331018175658314385180722735093233973967718969397202655721994479442697070069367322512432184978420297961710062802170568067411807670723083663000004328149470866995839423260026156229456630702362303814149739043544040921397854664828765716819594000288561337574658116098523011362031,
  2411342296165027156079819403193971372998964264779374318733893162840640318084468564261621502572835995454255224664211471320128644022577183461949459174512786804335810503945698958785116409723778200390897611732586333904569282672585343158489008641867116016845609094181892496585036664676571175074995860006741856460260444867287087411532740891839101382720687755578997612192743015338319323689421424095811908915750564276456042499533206806445767188336705851931165054721854592,
  1364771373954475159446957910640962279839181426869467145309550536429541294026090073063257034064544903126289755454354425620380318964124893055131683738075110330101751621879330703742099635922081154259882291873482974130899160748542527324200612417358399988043064574870619637785057189079135249695686734535870742520029085988408923468114377549298858275803541450975894191800080344819671520075149567084,
  877012373652223879279637691698625573555054592842797109541594323641072758283893799046343915639318985451129777509085475165473043731379900474572897123786572366538411456221224552012209512385838906877172639724496580313701579093508246982783156353071405830405181588647811306224779057122413887402381346151137341504916334743097644135487156399736709730322697313,
  772433223392229460660747338020208729070243169327998872220108721681299824470538118630808840009830618255033903189577700351447069328626147778161993975900820492100591040411763643216437946277386482557818895683544470104918872338823418940788507564989518360213288402334512141965268281956449684717474822432331055090932299039832,
  34110383750694083865097240403055213231528681983714943849843133835972138287271340429827577928593730609752515525727483673692330793473917053220133425607168537085622161146245526257324595768512842674583345227292940917964487131626714479443960312048878768332590853725678427598914481022177084705872,
  52633166049606815182983366904143156834712388614271590476568663446304587014843198103488391024859126766758258399767580083205319497750933740020004499631343751879838953126699700014258064586110370602335487595008662716976573295269087054178362451898848652879860992884112108618,
  1836489940025858775165046603209658468483940015850409080331588483567987295601835166072035077813546085586353184500806607485038477775475465044922126960864356670872766583542490133836874118255642834895531652833986245374752766132934003836537801794,
  5518008970291848985500813539883205838504550985446553122218277349601218887627066379411024465106785628214075115938440799667457139645610242046060120880033673758600913354675388414574133503226417838186909871752525113300028,
  69647064797341476915081598655799622696322678085056559113562672390012883414857229511772742536226587090668703169664187427903738874625896900929515929808793703817584823164487490041113793952820,
  879069545612825678081584538092476427919551117720589906874771526575044674678545447831712768563407322734535216724170986731987494792602331687904186289094379187244,
  39418841724185850771887225702725705794116221044093396925745024268401994481936808151390029750573596295042209832629280,
  18836286005932775725225200675350635081776810046615506136080
]
def atlas26Chunk_7 : List Nat := [
  165540295038607546582402133030669352455540334699767409685889285358920229045279055387806121445288677080009480957709112117021948447143052060296707658033935759243729957944095507194070549702592962545340425165072938589392738054525285834837725783148584292670870443980780022369349262144069126407980495951384433912686941460567284705731733733066581351361170719498068662681755874078111657071815141279415046801873499654861899893940805432726846443116189936545979219624255859999739177056678774155303967646841053828237388195945416308379012624859339145940650204690900765921174424757381077361813452766468094385030354913903194052151335089181751969577431100223873088252992336144539822777001726632026434372367078294322210067333384025162245812368170842250811132980336681338559065844279474489272770884784248969335645066986024159130700233553265274403659805689302926959521031222463726,
  8436534907460829001677915235220044486998504772066395524765671809320807027667909029793651300571629294903358552262392651201506789325770690216563693805394498451410030031901127792154000319954697136113787004487211639077256513006248833144877236967256117421990171816962164345628895066066450739127771109237457027730958391918154207080876263913679982678547834424064933544057094080515329527472756039383818469223420082847472017783980236467621073655922915524888963006441983104,
  1364771373487866659720770794453406238897186089159665750598299490864259962989811660604309982278396240691253762841457688295193975234848581854568190217128213427613037394694976407378377599025463873748916677531690333653161948720865870116646682531895681467104337707319817490364538397842200013021164882295108170187691102832715015385980014785707440438745648529908423935483667567802941204268644531308,
  877012373652223879279611104138619546556839302643548287304591232092281851553641246744162584095603403386209270369854226529165901769220993801463224062705702296849266894737670142041239926568265505507899099892342185261607255083635211079306859950043243293769811146887924525482675333203258125096384898952981870615504693837246838579897553587955931329800006753,
  772433223392229460660747876897128001727954514494065090938723033872980231342172746771867920499834566724818815920178644569575453841878138780574596430713682892314824223066434538107720252231598464368215035082854781027836332722415686440532846055369225872513615865124265589779633159535095427534897196125982124393139067415640,
  9749477949247650617062674101125471721783311573472746299794539462138077069292406101334172831915391557363767362782646255857879533381976967451500408966455800904532726369645833309849803780555114165223809740981959022982255724672008200487588119135742051276720993469203515524544306970402976969808,
  52633166049606815182983366904143156834712388614271590476568663446304587014843198103488391024859126766758258399767580083205319497750933740020004499631343751879838953126699700014258064586110370602335487595008662720111292921963236076659823220381785269112000460192309316682,
  26058060613480271497080645770959037242934177338440717373603237519494722136801840310521538778666505562058928405212770437570982013051505813382532270457993691313773128358672009706784477075676001455563504302773910470832834206733189492043156546,
  16551333388682018158385050494825769290113541967576474806258382052843722107275533293163117342763826803941287250739654196762288693758284972685594223904821753748087870154187785797248257691902083963084374068091179080102972,
  69647064797341476915081627448847907773032090788128322741311930682191214919155607898863612525194521788531538807504122992145757994214914344416090148672669156336493924521403642275497693416500,
  3075590271627192228938386001960630571712674011265721151299109194043544213964341379614541360878928530735239306825133131963948139629927464248295742353216825723948,
  9623740655318811223605281701872463776520871064039454598363818743621008248511160196273792074274874437071219624991,
  21971005632626924747727269345069548540919732396219028220944
]
def atlas26Chunk_8 : List Nat := [
  193089378318762700599183734102349131463684056658950605061749942534973103712066463225362468684513497338268700724389331992125423658078912990319843917535710159060715061870843179800887415925782625455369443503330480375152029916486847878253173688449176695209195472304917864389647542439705766574075992063286056526896483276340527189030958205089272012513703589129571056588710602985106373710836624637487935337997739508568133669765545451524811909039177248201520872583849633917594428919154514534230119786739688704739913012252946128901786137176004640378830306159982736738159281586155222514723908264318840273567314636098059697933403112593418027408076133229966304924605862594625251607307625648762309712054937587315429982626540898863487218331663236015013820879645388045780993389027090724077753762425415324581464900968101999829392514274682809489947666355103024321451437810781422,
  8436534907460829001677659472719042415264923291447827771463158543232890090586404972205337558234821455560566738821808257880365092993580402592888157585611207837513154369585612341258732279374261902995558114906485374643024872329511336763078989780502934331388590021004859345905588896549565255276655693340151552553235583593110208067391098507965416511543946948278061787418401469831240345380499141032393983420776310695871993665496848848717040279374770846151348888669260928,
  4774909541205267690122634384613246883371070692250058647902104897702698463211031502620380244565826675056765157800381582226215856643412911158910887762248961498330332014223460781759571498564566935046306494980833161238662598410009035644162224032935040019804959901702821691963530368862702512039852624222328879529217223377681782809093588272111998787990423685137716542760707916119855819653304552556,
  1560193090574989690538064363298772462940216588866789475725110911337787449311281085697548999199237239199173776440688859972292960324638909201667539802823989189342887626054809591966581706319779064745288317222857202472500462453316308070915835562428025475629104436545939557652932836218063286769916852381814083599170396730528963615330812310715086539852896,
  23940482340199516096896699244516101940251744051042511888280958481555931694887119962388863259035319626872544115697278656982909906914152429052307282261989619017198839612966073051191413147788331690646324302184900560559176383236835863700279936696311245238458566659249656010151810682787370689562764181027909720799873331104856,
  29243674815961293156196213746436062437571464643410441366438261606583240527785936504958480974222226711938612409736593599823799757466239586288320715023410065854652431202579393443265888389507274969472631226028070252557701369834165971935321012130289454413816916933387233082995678561408888353872,
  504036196383181731154161156510199491523298691689299532598473606693365793246932300637455508658323808052895660246630979014772883112603902822997297582672415286239914545548376617045040440058630359482119888976141128908460841744453233916685504617032755050355651898729545,
  78161462041513228569027043215784046937109910350136735779608606089380086703787583925397651395379260904329169164579325303275505509269608410658255130743792649084330496886676571930593170628983556834616020775281615783168906586383559253863435330,
  19305793031369441208934561778914883380923263444092160474575885621654636983912723184833876023310346807947656652937349223595500506880945328366382861662010903323811840484038952292494977122417692145431676828963437082061884,
  69647064797341476915081611252758247417525040102491445583853373027620882041082448355710096557094965858448990301852244882187611334240439073216987978250977449330550109443771746539748431236148,
  27245525293348586360797272912478344844344508439071729498788521897326745163111582713433372079915105936971932944586125932542921007902786337934782682382530095623212,
  293453925844126807451755945076913687325963927047366573264194006171377578096848946717895758906438639669317384553503,
  374304282051389737543798084293003351750200248067086
]
def atlas26Chunk_9 : List Nat := [
  124971461945696576262706373622663812057291953655140384639198853207951301563404951581890601202864312406816809772682470253869183598206069775795576902704993663071954272092425467685153342121571073451575890877169889601216564290711599862944978025635297216363842599471035489101632473873476779799020976649682902273429580494662432489366539225956748621994674189440749161233379958528960154777002158281392946138717885896983770984873714986737976850111498690833056703659383831236185660432643119708860456249002839965530881166466882496316265800322194231559628188420532057530202137918138930836317300244465166630876482514349420420512765432980052525813198192277784004585015514251217841311707981730458514708983657793444605927109274430163749835013209153946198922323083397913670525326524113291371372710933181515189467457135214404857158648742612604440211957310408640388271181036,
  588706615073388988754385456021820353099696635201205036064784643697909199683043850571253728904823055994024392992003896818366438793850160180427464363688706838019996403947947046398294206922910435960518457318745279150233466472819403985957837015313607367603366016277106286748050079858287552383491920660408900328214537359889784746625256520174335631855514295039948420785668021634102807693227535638682295736985956733438944098980166600260770394688231534723247167722623,
  1364771373954475159446957910640962331417904398327065911235453722385943703367511279997062233690846589349885740101390173741706453273731964127140656322806920532835712152786441784281770946135430271437711032689479103536981361894515579613945959266316693170632993011185283625960017981128909169061435136943519466663947935442231088363208912743528544067527125742313636455710741401529041448664278502508,
  61198464975260053984883962780228704768224906094936153474524658830955618063337417515774245115172451847213403202011249915016940171621479372196793271876242306318924738677281619054910995823791800423834088776414693119909578254221034617263265193448239528027513680652667589992753824975811802085888630470009650022047347329252195114030973958707246532670560,
  23553581707504356512485915407778642513520098453748948416777651916021827792072596355964464761490287696766357012365749477094313292825121371242569869537645863270139688912213146262870718070569059789916303743857208815228089867453989407235788980381619263619375984234247884273850351284233872393596228946371186511209857592331352,
  9749477949247650617062666544057139991212486219157820604176925488316642535129137661835832300316669529852246478553886069412487934180767736945998250619796054392683121323020547728127399838122879110515659641629253460490546458374618100139569752560077257368567945160346563664858004438723791424592,
  11590280238896982097896223478909622346441874793377998601807357973866806228258679048532714236475572222570558799635831809025539807857481091753050778297643401824370988536282451065182244837327990546812276043234722699478715459251452292560062730931244523845720136533752905,
  26058060613480271497080645770959040344062494969776406844406901156999397479502640247804307009051109446259306215807998012739070682542881352149123155241720474877912601885007846301073835178616901980881099633105740133616595990218392006373301314,
  171022934100400120970745021555859643141582468991165049144202246401194890855771225602971027018232444726867380917256123645912796266714257143899797366670596070527020181284092839743456142960189946915310064522796637286839356,
  243673365867769583266977456404995379759415262940461822016466980227162228637067024388666211190047839851239571667088938766675912639935553377820476603901516025672043984038018700411736275553332,
  10835001828437240278770635541657866902139688364856441046428718147581914812499369358204242746341870823799612459423977827150937386122627037452067677350872312875,
  33670468160340089644027805369513863778676559929175867454884154930443385756747060801887911846028598931120202261535,
  374304282179362497583990353848552756693522041662478
]
def atlas26Chunk_10 : List Nat := [
  196070993098530956893960626582331817951463412170467944785968427555611140535553280539054178013766636464190942560693300498170649202877510670495843528595045440415727462172105601983661013490625077569561527981582675845348282497354762372027258757399422857143836863415525262894739278690649917984279731778633478260311609472248040621413903701624639419089162171592122779465350699647021474108941561994892572863160011844524348930017539671594537337740446824364403341262371896670459240266954182715253803264873295341268086218438354129899392064604154476833789917215905848530452211406593816464205305619803784524252765686672606077282654129168634000006822217579264956996532121059878017248180160553248427433178701127526599343764225885032923319702364899667874700656222278443782200112825176385427694596699576387551684738439132301117291514060366329894326607529354736874,
  143727200945651608582613588446311301788172168807718769014007302464750688031140664495340468431465932202001981407078470876583583081865384642963742512607630046131912027705973321784129384867588294122500232568430878018205296714938504051224965435196833331069669487372230416604556613530613205300231590582503921360135940992324845334259065635530197737848224691688282486801158161425657643852511409931580486619683031190129684904366021287183038919363648633605963385982,
  1364771373487866659720771534951396813629951874239201742126558677984247365975185751688690519840370985892945341870616650570300810177009322263476293391291831646969777827736699914661908441591420006861018574725473434369132179049658820201798213987462348339014061735000477484772461852632678802201104908883607106313899812266310060865197171014239901865308634952786892299095610283067474608444502183020,
  61198464954336605213453174271973372561623387496531559119017209564007482403816777032808376911832886585905121388506692429642424590264543215679013194836622115011291931880474708864060552352078787840522593913301861417754097352283398687689882299058169595721807118472373513170481416845096310533677794363505413603314487418526238914548606743037714492925024,
  772433223392229460660747677313097048255972544033912252607571168857144088527722890587906363423868693425671698916098065707283906922363624629310529475712244317287578135380005772637291341626425742276601110862184021019465643888569241081548490824625663041828497798646755540730111400281187918218614410765588112231440274426968,
  9749477949247650617062666544057139991212486219157820604176925488316642535129137826014420575712973819081195460261558698025716299310920246539971670002061469362046704623641460210635977854824860353379068342130680799110213032756569574570680662378876819089575813288428305405714869527052267031632,
  123055712007612727332558847485109445448513123768693312528715184949427678575925667196710014906482516150406964119641520919564875019414198201253960141011995467332465698479465164805866083656745425681268150449455649527323660261632596994138503395619029634857115323464,
  26058060613480271497080645770797106683419935385514716822390858453065610194241579701156741444727265023214539082284284068244448515006757795889060361850293958154848199236630496958416346630430325610272447655964528442090499133073780588605869122,
  19305793031369441208926385742786754242598109950836598079524914405306498373358127246319358938149359959358592764168849650947211450999403912088241585741346354280558572063084433997928412149833935927298141902658150581197884,
  2123727698023993789323655816564794840413001769459234967884105411773875102169535899690595694146606509836630229905511357003784896392338807826292385228689413902028949091346102797267517036311604,
  52396627981202375989681230409341504006453451173846298880777691031126607590635707190623566464257842140133307672033233424797001750288660097763859073438762,
  33670468160340089644027805369513863778676559929175867454884154930489001931019411841905025703472536693350653717535,
  2192709716572594247658692278247826165282459618317
]
def atlas26Chunk_11 : List Nat := [
  443987822314172491156747830212707882172978037456589051996043527054607485963106766682140151668762628413904315652453896681596687295034335021865874547248842187741339671775710469905907523445773227349689772144251838885568035275893805159856874900140501041661318735517609074398253006682597216322324757163936589682256725434194892760922852040851966471260944720145677284624880906452518142575777056469352097205379997635730301599017320010666682783947218705240291227409641661112209691114014446032102711999566366662616023455949531911699968811641645857100303916986010660090688624709467383131400649757510766295386585063348642386379088915467525218382837601910399523013660626904192184072940135229486999415088350091641586973988610349198066026684450516023456973036886155926631672033148389539035408773772923176317368248592218341550448035941155458431064530226408,
  8566808756926751648343415798397210782068220008577898620357384348985511308171724203765236337844209056914642999564494901641412128018695814108752829813942331301885869599395574561976900221817220106799345176935124209671215604164988628778885019625409593791321943452188770133411718109760228098925513320507171692433646991450198778585417734340560951174082455274228454395903701249517975877834853073678141309405887664435884487903626055151292692247401725955196,
  333196136105436196220891565508400916438503097768518267750603380069655389749826033640584284616911678570191558525824925562475727537901717586718247044333366636099657760444021016530618313202444576735022910627756243202106930766768183859857752221388788352375597562362335201700303629605829119285805342379256581337398789199534446840452516275235368882632921295691788407573704902320995579682655339,
  2324974183468962750833669670365880452031957486153154914487478749626039839101933693434772813203244789503079531654651371389319478839438564798010160855988102822469069268746867853634015595761277903386569785379337542487668087953943691791487821228874290093718066940096725638715468866537476600674368219078563675478740454037704144629778938775018572267654240,
  659790778130837986701752523621550027013654712918591062662758453362444678891951887426173878766660653310731044140277188993092514264556665244887848306887304440213156592813350321498155886683033293600118653909934358594430208384252304964730107195118080335122498030111630107395957614222906506524561743098425133516635130967,
  302171369125079006865514088052403758650905052948737691828636064337058254024657063267498684254130473931269926713235179914933069747189051394534268374235362840058974485736083013970640093884241069213753648958475453371448340276027553219934181308969872319167957023394279989023163190375718565459024,
  123055712007612727332558825228210074225103717996172971163523256717737938876254781991412415490744610345910697585023831269325962797890121577525551026845112775004554501704479782946311888950872984158006521596721798698457098528745076668463761879660422043272795403336,
  807632971797753630133650981084466874703563917763525969237892495733123981817952709855541181412400866631134792919454387112233121812213754938282876926433418960639555612031940934538284315002782462593262158314595262771654574686968134904100052034,
  4713328376799179982646474498070652120250744714577385189863042913793780592528387747259470677479732093621216737703485040271829937380932807620140547716495884474782278028749684231695605985972628550157618120115563764795,
  243673365867769583266970069174920262602027372341495303569989872820639198605526262070288685058678811150102971280228343819358598283997936056751079408564178894808092727027613430903710385847348,
  52396627999116520767306359892309528295802773844287964530375265372904404918924492986940393922378877507604394595246616394949410661482943918015594398485546,
  2349546058427444146388007195953249396642409566283974903504573382170029875947345091233767474446756578867547166,
  319720211447957622989003160074987686776537205773
]
def atlas26Chunk_12 : List Nat := [
  41519647788831564453760144833840022009268253953768535744014835734637154397817110216763386515029109576180455332914851996596762630445272326071129691064075036803587804467749570349378376526417107060621385446005391301311828112699478982924540413902198743806277707601363340565451225363812186842914776990277441763739701325745101695846414488659152987820544609165696529337105429437534663033360261163206851519776511282017994619975575125654543852626284530272851946715340820681350697806415917762633053080307874998065726142130693282871900052509170711601440987445502371899781849930148108629524064988230108001176268803483755031730554451698420365067527327558550230276992854870295589025222741711188646476949290071707048871387229502229825385118586598126999613549916923248418394935511047038884289089517830069278124360633021994927967028581180644,
  29972592967414005477470952633517251032604816224251348121158494252887652615304364467732516669488645351777252917590164615407531849274327198917077335555218852025394252941587492526489732917563567725317300512079990506936882370998403965279247896371307940178681796136335625046510525781262655994122346570744434146205237458383189125801194388608774411994226558352513861713663939140658189925824397389557910080435727038187302314114373000542726457876118690073724,
  1165749399708317307159234321024177981240117806472966217253628662794974153110296303723556741436191072097007206174874369916143192903648540309569325563980632851542103433737015905495443902235772881165760529702156574336792107993640477334304913030366926645207125906471353549089623460437436206435406998608010310038341836520992045613619703838422744352290129421626582210336275477225063694510328939,
  61198464954336605213453185340846600305394690252037888423571924187448244463045381540701983262484137505138169720551754870078204518352871068552787809238762785684801630607437106910087794587419984175529927895958075790276480252960799541277903447593277937702434938015779813836558332661898416996474560705952044891723373303076715353756781298635745846627424,
  4807716147463103239775040674565953548686936713186240815746142046724609349963128932681484837905847217678656656256973601251525786424962181536887083780788101994346983678538369570822201407679180942234201775730049607269756456916355252751782306836659951075529056061449879095944942848536993898255714142201488198213523506263,
  34110383750694083865108594513347197227719553606787766521221411608798617849936126803708031469239749686264127820299784135920706841211665107306961346280023136510046957221203075692291814609460033205471287989575092523176513060438868466246484463131322412058098907054696771131440382192979210820688,
  430533571248138029953080899077741329750339482209656265389924065264171513648616121052651637315472801208915329873752468305374430467284253285072686752483716220631143402524759376331744718184322879288735154360782857807445916191751515226671799587612465565290618424392,
  794580866024206407966845337226764371808440354545367344145436956368778006051919966113882184678278977542527299666595667800462442019093970023989469370097932257895085059084743813160021421874992322122900117547360027434686358992263007212387972162,
  51179973895246466080925736362439166281267659731023113269727904006416111329718630245616288430041663710823422176932007508381953330565292144139262436335729549664859716338470067880621411563055063786007804111459257078843,
  69647064797341476915081611252758247417525040102491445583853373027620882041082448355710096557094965858448990301852244882187611334240439073216987978250977449330550109443771746539748456410164,
  157164307474886202063998038724172550577527869686626967438061761607290288208320283717359812693775500983196284395422852328131763689972920613041592778886186,
  2349546058427444146388008835080235797230002897518044402391334865145524383938640802966783795601847612182891550,
  2192709716572594247659214534201899685085915919373
]
def atlas26Chunk_13 : List Nat := [
  147507420587928822726664786102657162432026058754212929674315460096300412738081775703905757496014024764778564740149620276771050772076166495074958371100318533676220758745620486277025457778005709203648514040476362657745891160546510227847511490700621862846887461276618771525849319727934352008418497730155169209936583152152808137620446093906816215862515904061586801460664106190353231838630406504981971965419953607288934065034925491359882826381855788561947150741438968290561244545275209281522123109207986804467235314321713020038890173184767740620509725982493476390181612273924358473111098381367641232396108101767349749198819701780099658651482416989598198732355052117018047180908234894027341161269346916894561589956390974940222928979123506378297948585306044757704466062751097137487538562911273665768082074916976856288,
  8566808756926751648343419340033012735138664770586417258620697406813543321651465958769899455174237238935742804392554245187254025759961599958093400558841956524591451514319060285365418202799342516797942480680917220743983009715567162010491245954262369271722320050417897039175421490082775979936503318401962661356528945238944165423473438651356415425973860855242794543880013080880986379933037578660003762029359734189133601246409843576911655401611692346492,
  8494499163432825917795280116984056455073421462919372766220666222181255999085333249038504255062633349580604055611929223156283755198184513465091836380817437260357734496788907490168511460406792456445537942093707199465031353641240400406209259805385413053262747017004629717591352722213186494369081348715472040333469995259743125962274398611018646090614646815956717205954226327759427624716479595,
  2324974183468962750833669670365880452031957486153154914487478749626039839101933693434772813203244789503079531654651371389319478839438564798010160855988102822469069268746867853634015595761277903386569785379337542487668087953943691791487821228874290093718066940096725638715468866537476600674368219078563675478740454037704144629778938775018572292828256,
  46040607893003789225861283397929393102096643505271465906497907650338090987887454809451911670793353900956989843444735173617780441665499809103162396736465599628229576058742976655576889443149398727450565775047323082197802061927551887603777905570504343610530222629576535983015752293335622298658911896386785647791190,
  7139569046865550086961966246688491806047720860207627286728091212544736456978988404530879144097223318344387795345848046831982362662656147842335564531896127374139878446030567676078860205932942915537574017686947163525592015074240153455579248981306466796434195208838171291342202194771993679,
  9226272810062269645695291453983856250942942658810689990599808662369055176388995087430005273684233134731783497429130970605996533565756147643182304968419274952379779969333697691748708917832358110353208468421839671738237614562887277975042085769147287566446684539976,
  91169029936557414230436784677894105124328832928042905487691120637800299423633003059632998523270927530874758309180607210456205182218373491348426229738324804617940404911891223587131943213761151002881905407743948419781421814270045604245746754,
  328898964429215749841141289411624780837660848874846746928790023115504338748997074515283473334388230064932538166770657200820212804311279401078641333878625077573202548080295780221951676745530152370005719394563130,
  69647064797341476915081611252758247417525040102491445583853373027789333990642684106697336340687098394131937050320388778388700003460135852827531095435338378890178022646885857747810882958388,
  52396627999116520767306359892309528295802773844287964530375265372904404918924492986940393922378877507604394595246616394949410661482943918015594423659562,
  2349546058427444146388007803037386802302913759908594793721080668064268854149618818926466816397875140358048798,
  91382881391445922261716394981988949616459170829
]
def atlas26Chunk_14 : List Nat := [
  32034710300934060676206743527235598374913353515914924074306372005452406170642130792193476241098253202460653410488648374948100757165049396439636927720373397264898266592118935156844933142450005130343614757130836896744623656787534340594519364521756490698081567312840220405790450010561998473166108181266495953574374199294090369430338582076145225676516299600644759398152468262209186470583346332596219452003555631469257024922768771484367860471940969544047244366531602335458105243069529767641889302532136115945806911521581109644471694918012499757053523350709283283326712195413058050338113692747845249224937807207754862326588079872901459793003780537437480652275452809691841377731301714942709058213774742624749863504315052773691154248225121011483519782278934312544300006264705550564578519,
  2423417429983978089509316654538573967769025332174289645213506368457511616665075231347217544726512754735759638751093225242531634576960472902417136009242226896654779889901028255651415932024708785812474018025493024203770536588342373274034887710224559775396068114565774979051550380558720027102121999663463527091399527755642257676308356331561859440097036260853675082076032357060709428004141452914962541735618367326753460120758263242411889723812375994666108,
  81346712916366258842991085943662930347320549144697293169889371274976390443783213638949102150729015358656917251587316863513267415490120823758126429910659608391558517161803379381812994090003882421843831771269620256378965007844710186593362830568814395433138329941460017884614190303100785902168647911925112446022264533713580213566993036657088975411988864757154779361214843538051224833130,
  61198464954336605213453158459294504618807553598344330138936240169061865794350758981740472013697792276864278230925960124680284741166156342695508592289022332448074073166423724360962272456326306997459548492314686828325216068168217817065415032406263226689663782011726896490368656354753239856792265336331523158569903939176492106348426775681231023508576,
  46040607893003789225861302431745821617886805411129430518158513103343978752744621304317742428741937928684273845313206888938091280521751093967977854656926237368821636896306534711091354472015537886165954273247851817575852834801608527649548474675149792205870635123554336759460623534913984508951330902329055267271766,
  8327730407884297818625996343960968861088545299848734010287951017214732172623968433750544868137166738533158479544733518249321665995473105524095878213477013158550452303349934052567719820417665013215832819864449784495836370557183285582098874785735670061030642254573012285497500032308044879,
  369107068596930104513861696315906491891315970753590665407173104673933655397104031745619174364476428213553846036916445516708362294981045190109167082366746787936780094605792898588833258080572967533113037478768829253235486987864607099669192241266444543193363295304,
  1836489940025858775165046603209658468483940015850409080331588483567987295601835166072035077813546085586353184500806607485038477775475465044922126960864356670872766583542490133836874118255642834895531652833986245374752766132934003836562975810,
  328898964429215749841141425382950941931230807112519146887757346450525458089364500648447330769194759146479851918884715929696758751251029814267178441548483593029180149348602402072242769027471596011779190241406010,
  69647064797341476915081627448847907773032090788128322741311930682191214919155607898863612525194521788531538807504123012530662863553267544727554251841400136410528767866712233666274320804916,
  1623959856828962991402587380898189422606701592241959376978275606887445132640566831879576240106611420731562455349445446792746475001878803229347121052267562,
  2349546059230742180518521911892226417306399892823167506252563759811566556573973440162046601917495363969758238,
  2192709716572594247659214673549191011739350600717
]
def atlas26Chunk_15 : List Nat := [
  394252628224143151327303585676240123160561010030359659651977690558556342346515569800072507824186817815084584829925194551862773852675083472491189451513002205037003056318945440492841563962329447293842137872735740514674954518946180242593706603363380983375395204040197770099974343623695008383896273397304502297253743137904847239354396869606852105530188398367570319229427191649528647539765382965207127522074305670215743794678931733257659251588034720826245801746188419713204779219102732229268359721763050658304132128561077203220696407798054098077597854300101345949826566875776072537572491897622102860195258860413668785533112854046494218643309101133871933530166621292810068111183078929257192214735871279530592936310273764801232485166255408095957778202189149493005522,
  510621592815324762364829739334166809030691669618273810066026294637533624265091221500300621128566306346392811857549783655171833209839550146695836874526826129752208870037482746028449955373632086699232362180221677825661063518717611668851096720789091886664115404571725834886410004040915585577776847197042973505659592320870879177786467402442896856819470884839647737456591606735248542282918654016924885062175632867563389142208766877677785312136314,
  81346712916366258842991085943662930347320549144697293169889371274962864278267964821379811754248797052678188197053471241611290584624369279464700513326458827816083290995258884950994388451913301457518667820322835636643104122745203942999581473644526404392783996610302097730207893915924317899685563059737375835386324246834053568845195427790734795089491944592676134587022037820877500845162,
  61198464954336605213453174271973372561623387496531559119016962705983243742848396308653084215603535473104552652646052572097989545269897983644396582138808309568697605783761341891629410606170400872006787760015948223967621676103569865966591241339839731940815567586972786622448081212281566521642617242107915383528158407234109373870334865852050717170784,
  46040607893003789225861302431745821617886805411129430518158513103343978753073752431792429925141965890181202540234650707818429413442831050296372764361992203193308411048747113029059330290213654953786322414750497250644624176915812315547339655767368779108021268688693501632369198894464323341099541845079234019593302,
  581114169910410083357254866990927754999439386805777787741522681664146929226794799424045593552041452008728619508312504360822474115759096746000757039847019176764659951192316642468904393660874960735090455675907018312330063475506294712600471056874110026609758063258659606941302140462158,
  123055712049684859176786974004050820524928890331147809830229214344529723590300962903606520875017195011173397949248971184178841403930701616197226351820486009101748739631920569475814660941128934607745634066481601551573593704812381465156023168729747618408014296136,
  1315551312457120160002558182059560203082005771919478755300630842023921886397332660484423187120455906622109359240244907199627750709526899855946334609210671608505797750259229667183377697967892497458988683769264631176402798071475649943697372226,
  328898964429215749841141289411624780837660848874846746928790023115504338748997074515283473334388230064932538166770657200820212804311279401078641333878625077573202548080295780221951676745749804687375542681340986,
  2123727698023993789323655816564794840413001769459234967884105411773875102169535899690595694146606509836630229905511357003784896392335673106665691079666932441260466880774991696906981975526452,
  183319465614985956486367344973124894148726308406945432460426413047097467938801467920655560339165632519094136741322792403407898150494258931182246952643626,
  2349546058427444146388007803037386802302913759908594793721080668064268854149618818926466816397875140383222814,
  274104037175606582971889302648933299959416181773
]
def atlas26Chunk_16 : List Nat := [
  20382383157192988711829217581283656101227912361286287095870720039722591242185743590719415955360293645203728322533507663328875794474111772228745467199062469677704630670939506073451276218771752527190991901950606239203197679872732494611886212204995165018285253018142684527217445119149533123165408163868826302263985612117775903330140316706140963610064512713448272432229582942695610258473204729085425162407782504620764889710305417474601424861963213826294340503095822000857009475533485732234163227916617522247963749917961478499940223357714959811180593097038550904116316600294523794172928167619867965601571236873139131129475285514538821839684773394218699853236567455370646956303050033270227886815511316794321696003435468505644403791076945099,
  510621592815324762364829581010708878088611347930580324272201863176815854948683766678656295793403849455298348376587067611916334434720586941630165745316592163549827146822101116447340515748895160774475817135102292201532212257927786836600883253513230485409144471329957641164241942916199406282058182903170471288596953488669619197268426884989382432161301246996270875368489413814628787899443003711551492778862024796866448663671663523751060837379194,
  12197361444475469765224391764538180480074565988076995991423053803745740971512247424822193879213538706182455903756770856649968340165282857740354298358487473924221828280661898979078785956429445265997050526542088795990197281448498670002338584875186170705933668935642459953021015607602878782452492548855030730630128300453958797450891354637252643754451778938678863755127743940543061525675114,
  61198464954336605213453201153522639939036812805374904264537111560999436335776608734879040570135931845384163961898706903546397354464054257685299725611767157633969883405922150366156563020566722819523095262509057737721439713220994594303921965856500894419065570002411331667305039824987115243512632730978977564725796247250302953374572600337094913559648,
  46040607893003789225861302431745821617886805411129430518158513103343978752744621304317742428741937928684273845313206888938091280521751093967977854656926237368821636896306534711091354472015537886165954273247851817575852834801735196102805120179832617584908525986864867494906011710489116635061725986639256626400342,
  581114169910410083357254972096163358267349308287415070108441044577019879597083933636530716552643777945661426435441039175046643577576044741560216887264623490729022444583494551338700076560855492129335897733093302510137678747395294716227787637889215179232648066389153720682726358953038,
  123055712007612727332558793432633856842384402662608829912573244966595515561221194750011727179114685141321187319853800441619709846561975021328751771343793845419561990220043160756946725147093965265646645334261404207108993094023184279625319763452817371602111009864,
  91169029936557414230547104461062720007917858530989257142183248677086967722512383795817106485669098373603446088156307392559855850037924096804583790146407699856268221540587221543988660565573685534169327673483255109578486588094014080696806466,
  328898964429215749841141289411624780837660848874846746928790023115504338748997074515283473334388230064932538166770657200820212804311279401078641333878621942853575853931273298761184185738071862911583030947613754,
  243673365867769583267264927998198359446156192445037923958388808865463532101934518381576869577733823414471026057707365966893792558622507772897650319481320673334974646330806248553990326324276,
  157164307474886202063998038724172550577527869686626967438061761607290288208320283717359812693775500983196284395422852328131763689972920613041592804060202,
  8220329140708029698252457243639873609681233343637219232556116768383898502740059598898586264332342466283834398,
  319720211447957622989303044524706616952895017997
]
def atlas26Chunk_17 : List Nat := [
  1214884707760392946709943865614155298544640085773842757694168093187963440548523878498042580800184960311605161975793571053069006369391280078661587724248127611346447604662885606798668319257791305286572283122399795178616483948138637514630319797357492730225473575952595580045491409501889398601342546878483235843284825915447364671482414141863368816917538156954923663119103304601263655734342068271725169480285867234071124039858303595974394219856728535828607204274489386862403262452019383677207596787819269899437367011699412882488840284155982244228308734575424430812375740372824362658470841652926087131124384278983245756061348786533208987632155350873379927880118011196777452415393558365319163657013820916284349829773081122617246573769,
  11741711010497251377219587164706132957929686712231105733781417547609178136309218731241183065387630578688718256919688610368086081017429240005312760794344145047751171819869219835412208449381956607909653316062260934362110691968200022705587813629161620277984342741110760318717549764165294296149060468177921292825121522542924423032893143216529944796315772854551762784882978905746519346938962127858390036888257483630549949352597398939064401110502522,
  81346712944178292718348378577289719497510045987316674216870002443946090927800029393139556630503983804106583890550492646293104149624009856171317510992460352279351688944525355692737594652145284514301629590841414947628761402199666085420521959526925155634982259612237467072323916191880888977023141223041214639201538177435044740243783344914075682403375067629928996372780799546910687890538,
  61198464954336605213453199572255035975672606926675293048496895237226038174636707143671980697839409706346810169897739646473667664684894118485542047578484463432365183245881504333980504950978244186870278577684791354166182767718332126797508995175830544632800581068232381291146059806480574743460363234426449528216259149732677069188903225111889590619232,
  161081732942099117846405875198621232097224720548957684640131967168803738495531020152028039808155289115556270234656457188174050018344732269596911060621739684452389051186548625503530847792331115441836183517334949111751272498506593988481053467722671006160315686258745331030553972041438248361103791510757858474986582,
  581114169910410083357255107231466276751954053251310962426336971648816887610088622330857451694002454663197396312322978722895814419633876442645036030884021491495921390936182661681539790119754555803070367953848329176988823125573379928150066719800757750826641239664479254065095244778574,
  123055712007612727332558879280679975767032243835475482956617074429315079875555811897108714078852752890590201123377832855353949296546221863212960018960545544359510086454591589723947771319841637638900595369532011591648076727406301967169290852970676319152580432968,
  26058060613480271497080645770959037242934177338440717373603237519494722136801840310521538778666505562058928405212770437570982013051505813382532270457993691313773128358672009706784477075676001455563504302773910470832834206733189492068330562,
  328898964429215749841141289411624780837660848874846746928803362860598907602822713735745776447982507944304817862174828301348481368836595009065278952609693053681113011490028712098271031863765453248674427215809594,
  69647064797341476915081596856234104001935273236186258953131822015749759210216831265638539129393839111420296460799619268351616768162641432787856748053660956184047472409474151377986165683252,
  157164307474886202063998038724172550577953590571827413362220133749409173432220041787616252616465010653460097973913843580154666111378222007920449624525866,
  2349546059230742180518521911877625817759905005196812648913463047384589582974200094702729886654369797056246814,
  2192709716572594247659214673549191011739375774733
]
def atlas26Chunk_18 : List Nat := [
  62808067296659240761848480133058671632629577105739185619646995768981050263277949290480486123029344850450563169847703606208041798880335636893650399599209248395208982508663715961078135465974861154864055179487355555250473243798324662847214367685575031595114894886878291212844439892796550432343378883570825377110116953675182857115230006310697375261498286346085275536987810515968986106373612542678962664705206221896383207166564736430168353995262123436739559907591748550412185321625111216653434959358227154979762568547761567960988709161800580075722601702447663795424845101951821506472069062649632266745314814487935664537559424573544795057057660321328389266001699829926478175477775269267582848215988222037186,
  1786505756820082990970835023200293378828010349838328490416813633106087264405151609853732901049567742308654051283340219672317723549386813648159581071788623247543322718943879163171681764801044150437385844836292494712186852317640210615407595791964527819835053128227326042684742403694117172058246004068771145603100417289768357372185961213554491330185058022742434017975210752156838713159687344026755079728920221636469725224799056384063725453184122,
  1829817166216061741769084157602679401854108850468676595892024936830998067240344162848255084722615839155877687181915268833055758686220106842469694674590235302174745999697897476502719805582194386344356261998810799806165937078158149069143666293521802974447614430766134307494225260662482286907905584319560556665820929982326146991293855831296674787568515331764119708816996514421277516194922,
  754303778596081802595116474255926843287801012485149841170272110934845298026088738469471057672932838133335046957287487243657511584903106443992515259400094414418902751873421049495987619088072118610309122317421942884291161318980206888117605028932588444360644645825194960164450402733551880414168028788075902136672685956936174301538021973272895796319,
  46040607908744842557404594665686463237196247998375821990203020472585521312851509876288414051150524747578000196527570538150111568776054306162411454838280351280096574912700131331366583156836382172119501483103261100146230162072569552853733460178202332536513496094807146818020852855010510898657854575392240923849814,
  581114169910410083357254851975894090071706362897295854003508988865033727958306952953044713399671844246626283949204006491324369990913928303430171053453282308883726398507585827407874971637990663113370161256137790696942227496134914343285221617749792938047451458195907566105006039995470,
  3813938876478117174183971570330041032425285180268893539181843118081765250599984676236614640004147667725738858472691136022082084812164016094060866328053945300373373008775934632011154013638355995867147024005629288053239691162513867451915600824738969351405036385352,
  989964670226658549287325333269245133779364033547623535660285494723300120394455546492457047368610681769770286920113395428664461101307830640817636067759564970276761263338917823210179038561204198890716367170675923258030116743285579053636006978,
  328898964429215749841141425382950941931230807112519146887757346450525458087013296093559287249162458814701155021601069078261981050516088820300012667855806293355838820130813960861176501667009539565016258896202810,
  2158612905727921403574910487589966304087726236352745656820782338099771493150481858820373756972768903078927969178619375639505566034234259022786414100131123604411229007814441790774840444073012,
  12792145507596806827955654270662874156835476136192881776875169112100333945688114149841025479885972494005330615970465976453669933727394261046781121577,
  7047491286759404913114337163292038163951108921040320827219259740809669503043318781302922237416823007079314462,
  20607254002940314575543225150693444618
]
def atlas26Chunk_19 : List Nat := [
  13300125588408928191764371003636172275045628802792805284599285348945644028463129833652852713564621083440373224715120362090072692088864715744965661375095252737350919982830835549328800323819430775804158842510037052678853315918372523712046951928736944050214363423329139181022816828964633737355566910504995429716119934905258256102934929381783393843877117079263371747208503226765017759187651898771562315099214595126699485274342415661065283930856624114517841475627597829276905101546850119885880573558019860755394179879143305937489592358268692437823208717094495451594453915910491299391552250083950845241369956713393130201769094914894425656345363290280508737464781778005736191308632951996,
  11485948509495179643638106546138379655416420624314168652277359959295435799501379388449369624803237257547021924729400986692549861234138626108437098478828694152483131239433986717183318868655692173678012639324764552563863505215016932104006017671856620559240613841847471686243305472560110443319480650382482209919148634772310229832403215247137243653081359904867792359678469789144442445496068969425893234376671651336229058304322143783503123219221626,
  4106820402529315791384068228813754612166608225553268427913275062611686268875533755664242125679427328121503241364235266361141433809423299577825380750374400335881078553407891264548223749183891453710904418413849340631977784940476124789736082398279774083083525370774620298862597621336811784238288151352251139529837596930282925871003042833810199062908682654005111532669091001504227676664938,
  3647712764402425599900077899744904059493225231888168360207791578022434834266711440740513668358059131586694390119084177708569522646108323136084086259847356732237904405777099335239267476046141694691993510785238093954154881960114403743802032553556025725571478050648560063185850455673686824436915817451119431067800885523625096419929280934317150,
  46040607893003789225861283397929393102096643505271465906497907650338090987887454809451911670793353900956989843444735173617780441665499809103162396736465599628229576058742976655576889443180146547634080283753590911548113822688661797907740771413224427795936982809398604890088207495079925007568801903566277075536982,
  2033137306612377397131884003210958724477396726114585513463225448132774111382728977553159597634618501797543717507145645738919065527662840373699340870875212218638641661670638672106517678377874362279309884461563264836189169043116313031752924950130323256605554664887179711244242163600462,
  430533571248138029952052042109514740736257598998600555221425390828736248590273515588851089482194803568084679379463046103367177552555271204658209649428920460717206437900442846512848363480871764433620095353503562600118604505416837957958929772571105851297402870856,
  91169029936557414230478158807773945171715405167234629951717607269798461899119317766387872703048511634977025116351646483141547865105356285686317593663886702510683436019119802270789648342140382223464929965315290985163443223055196344205536322,
  1150714935741987300451147584087957894760511602566311810562096159648933583951738998122096285769615323869119719444417486150309636035316839217922951215620098194433001563969334059058817172571695930512059823447618618,
  243673365867769583266977456404995379759415262940461822016466980226832104129441459464103889959153861966556013533268337870897118985640589850553135252020286224098221006983142222754376432346164,
  396474574421133531152696711251022422865855455734297422150681404998274886211025044226456842151166433715435166153272816628201995742023956524423304397865,
  2349546059230742180518521911892226417306399892823164371532940126317304587796081597843757785504518142949340190,
  20607254003288485211592238352992056330
]
def atlas26Chunk_20 : List Nat := [
  85880006184636865295169291864806240163844528865864399221333740679170298148964468464156207567259713013065141928025873127783639340283948713107643436666698971555293781555013124369043069033025820678922710128414828647343283047434642636519450379512153081102972137947489649336775423972694776265138032523517790209607738804365482869722584609095152848180989377111549831323665313865443985732621421410322673018300393822247240533246684414975970067345782568460360585896315145167247148326598765645910755252659116498709575527441663666007699695828269873540051530584444568595852317634037793606433407313435456493370267974233724080942650239965328941947227587998815511342336707766,
  30435418654401586196710439219249660361541813843821197666121436316847988152899959160056782315863476131719675519933669610997427412324241707994875233872073505743166313661858078496809199797529359823042743389490014073115331442540524977782769936231267116224763723594253300083109501307490873852136961803108660591141355256084419786006676933408268408092281937326826219602050897913663024795948877986046663672166155193962177612925970236854766712,
  284606787038163405068508204107043363276259362275437715584129264667578020863906302512436325682114662228036272867131308602615011130602484052316633850739193104824750917239743887605234197535712696698462217123429350904730812406199954217988860296523116083194036616228289579184435272122965070195239335555592756347985471351077041941907932714714786780922235665517603628005093559857560994071658,
  3647712764402425599900077239988647255994283407719824261606898596398224042909461125251818100075508327520410683063724605777341788332413247776004495637796887767676310555375609877967557178517020708512172683660968753859072917625566257141353164207701218604708959255600132840571877868726053551547528109081349441794847385386794028166273258504588382,
  46040607893003789225861283397929393102096643505271465906497907650338090987887454856461458120887195286325959097377692581419498927593588803914355549290604988898815712540169128489208919035729156247406577455695489303302742685648479657048388210097479709669431433534610674593057131484732592638779363080341789547455574,
  581114170109090108641310550015576244462543659692316855450314208374052360065921090469130556453528870650194577216190755845151067251058773188094338626764217592416344721297784038809332295672390084028248751711378712079973668378933120343978965768589466137732590523500041444149868865088590,
  430533571248138029952038990003739677383141280943673371293248565602866471912429969525452428025922886008957176980617201202665624077618974381440645044987140423911037648902449508562834106332131295081629248673628724596081796178784108745383140883410549360864348091464,
  26058060613480271497080645770959037242934177338440717373603237519494721952526331286032228387178740387013536531245847768726157667241874055418249047653211602086520388236179671051623466758333799427228134075881684778521139131935854762613814338,
  328898964429215749841141289411624780837660848874846746928790023115504338748997074515283473334388230064932538166770657200820212804311279401078641333878625077573202548080295780221951676745749804687375542706515002,
  2123727698023993789323655816564794840413001769459234967884105411773875102169535899690595694146606509836630229905511357003784896392335673106665691079666932441260466880774991696906982000700468,
  396474574421135189713929648720612125239799674247169149445188030976450810231062582613357754860029037782564602828035630003911560363053215593237291783209,
  8220329140708029698252457243639873609681233343637219232556116768383898502740059598898586264332342466309008414,
  4652541413786204400661563851099165706
]
def atlas26Chunk_21 : List Nat := [
  2442847265585454703315553356731689797197223292357706352473309523949453744250556390071948907739029188901824150661946170708223698861976659470867622775469938842976580006266814140138298183535748937911465332347276837076466463210400573131150152928904477369535837049753707623376213438694650863896580031536646594238074151561980366674309370188826055540348357955638485215444071833747592696401151719752283879359186855520565567408370760190843289039916239209560574288211549050782785896037366769216577944403437779369681379431413220635204856963420225129525749681225511013785425643124638800224764355656231082403151891951287187696975574649124036450941291697,
  30435418654401586196710444724057517392715529414853007325472921510794727250956639411132094466121949002088303802419025809221096314770059899016160704025286909982823072092269734411299879942619154351674358878444850415601469142724979448771535026208461441826188621603414739891487466410059440592584139875669347714450672425862093974626843167350516594630918522181446524645379926267574027247014315658533687375074569831395549691826061883339705464,
  2521227058897034033022684011508438289642379938084981036556453899909068348642002029566311903705281732876803005541300513373862926582143146309139117156036970048804923439842487538369048924859738162391758704034978627064428652157786242155173293342690857912704626620766900110872203428133292843052670738959076813571377396386204236562551461499107766081787118944096796550937185317536153171135594,
  3647712764402425599900077239988647255994283407719824261606898596398224042909461125251818100075508327520410683063724605777341788332413247776004495637796887767676310555375609877967557178517020708512172683753890541893660102872888773365655398075582975367721918973250162523770043603925888383569775597469201702864243990737884817514595929997446238,
  46040607908744842557404594665686459714137319666964341728553474626602301004978763720072901507355304923261403241359754399291771935541608136875614019392042077850809173518029283737100893116550340628557614164420708810689211058375112536011968553222152210072225278731786946770279791533030017989489955157860820390513750,
  1743058849332409689199698790695432569840590884222826008059575192261393722804449289531316898782279290876796009031853594903059626037205669497627828583328377815647210597610788107641145139619358592796439030443402663326207929383352672502549170328078008399652002424693373618876474881750094,
  30042898439358576008925493664221928623909819006400700333888159412419374725584696324887069779539625916337538187593095067228448182934997386381074841867830821646512563019769724827492338339853833341811702408837228945166259420136681364957917587360922818673409095,
  78161462041513228569027043215784046937321631238571860821288534974010476922056876638782255685186002738318892248999126133267681538126377352111589881854128469948018206663571840632684793339848975126079184111184196574502689340037346950912150594,
  328898964429215749841141289411624780837660848874846746928790023115504338748997074515283473334388230064932538166770657200820212804311279401078641333878621942853575853931273298761184185738071862911583030972787770,
  2123727698023993789323655816564794840413001769459234967884105411773875102169535899690595694146606509836630229905511357003784896392338807826292385228689413902028949091811393134162359456107572,
  3123082398247860431056094691029758375131926157975203617824042730015453242824067751842016290769475715153827356426814224878121480188233226322457640,
  2349546059230742180518521911877625817759905005196812648913463047384589582974200094703251862112331866528812062,
  20607254003288582047782571640694508554
]
def atlas26Chunk_22 : List Nat := [
  15574311642067255288556498893135683509313815451523126360991736457949405744056353853544728457429937570783325203554450946796629918687630916830392858785278063067605566261540111294741612630712459519747758824595452507633035995458751974898060411592130901935230368109858742453679692836402282668317750720203558200184829279947559584408820548663846431791016729228387549410190444215921684819481666141279865499747008184292696252906794135421161870456337386933416487167132499394888783260368072172969910222176897913030055375854874874469764514252748304836494285843488482714771549746930509047889011663683687595812969716127563627628093997768464061856943,
  25997080328235213397127726339097072167069032129316035892421187725652371360159848278802249470384925926871788965921146199740023738709901466704724924142203275687504317998857203217001447095435681413816168659278202527096982637531716020889237739625513612117205982851752940601465323706280318433289516840082444082128270401114215597878868609879849787542963209646949238834967368859279559626784515834404946158345354937485144694158114788904055,
  19860037339887278495690522113596123110879916906226803421093117829673337158856320893349216693471630996644464031871614479193616036700142491130691724870221813512554394441925131603519125872632579869790221458089641288635631817953480343770147872656768495953772697411263414337882102425339823371344175203463520544231111641307231742586138901875944343446857612322690495867729498444955118697,
  82051839520440187620046165858604704485270542893373004508599766624539412929990440916495031784235307157795346625049076421696761720376645735209344562204877417652819769109540064411277382362009147447543062132385562541657211772579185476513895656602121632856435057551072051535707140341845775372740719776308742472391938059724378954266166691905942622,
  11240382786377878228970048314629313769063056419063068210177597767556979915960247783146116797057357628015341428449209401298903129396215191832258443265859002390959210042805047040367735236101959644322936747220544822479519980499862509094767121219012800692333799126224240500427163458064255413685155447973383783509,
  141873576638283711757142327171914882389489577218607194850693614398662903593287815653999773943685891274889369034414357445920663189472705138864882257175227733748882941270128193109104512369674499534507512996716752613626757811135902417907654752699041194074582400030080851441875276877,
  30042898439358576008925494440480975152613212401409416787969545097103988983460640134622171750670070885232103902593708805987772365727217825796432876045490762963296193765580170393314734470931437501856201372209889231389746502842885905858802531849356737094650951,
  78161462041513228569027043215784046937321631238571860787295703433737383055555487079637549685229934253424789665672621757585394388078827524534797633547942707526425784457161850990749636969005964122577585743664793695050298789597608451501984834,
  328898964429215749841141425382950941931230807112519146887757346450525458087013296093559287249162458814701155021601069078261981050516088820300012667855806293355838820130813960861176501667009539565016258921376826,
  243673365867769583267264927998198359446156192445037923958388808865463532101934518381576869577733823414471026057707365966893792558622507772897650319481320673334974646330806248553990351498292,
  3123082398247860431056094691029758375131926157975203617824169398468709888328750577220730910893413831829935201447094162183802603967153529904172072,
  7047491286759404913114337163292038163951108921040320827219259740809669503043318781303557588304362613946453022,
  31908125915980697720940438354579833866
]
def atlas26Chunk_23 : List Nat := [
  53003488604125148260579192151506146757008860996532001483478007050722236211465267214060983843227351127303686066746710842366910891711124534810159698985344761575096119130388054229473657429238239573872059627921355001020592322541126775639234029659754151961853428933858045999161577480011706356705119944684195359634950993529436138229195347925336707062852416308753065228645778918634824665469341004175272545667162465090464436978124502965792953045516543006784599207482913334701141975273666185821858054922718413385177689795985138866508305461747540531296907666273029714643685427461056617707719059193052237680168526335363569033778347,
  68918686240433789762840281165799599792465065949631225930478940661034116532888447396882178217492376177839703062696977988087383172967545353190833675833170643402814442146952636785125042677190918799956488176698814966691999878308706681532197503211129863124393521378192512392411382823425354795617054711688762014339994919413221748299576447671942621302013883266229393335032089446571673846434842544527319200879618755965279589379535277174,
  4848641927025691201865142873552408366791541597464213085922578176100147389624094791875923917425538500976217397422857881479424347038015262634959905661026472138089820384005300980686785227609296579461360134152707072375433865897817421030552038403923330705132054721076873921259018381473751033383861600731336600282835541655804896101216841931839774881516748338788433827540748682146920,
  12762209715615956218674707694133678837633332334277631704820541666300877864030790031307880186004380861212983587318074227793344496883524608004710521530151924480004045395437717409240430083711769919433559696951738227822457776108570558125311217009486329243661183090995830214272068889160555046639418272432258099659588971368020263324397872026834014,
  342749724332015561412640314778817155653379427585589996550372625876070055413184983713500911275190995318791203497177768107129861787327119545699240836804468756165292709370451430191616499659271500275882190091320208961087189781450279511566462757496909232859266692455972723456948752343798294803072770393499908258901,
  141873576638283711757142327171914882389489577218607194850693614398662903593287815653999773943685891274889369034414357445920663189472705138864882257175227733748882941270128193109104512369674499534507512996716752613626757811135902417953270926971392234091696257459606391039650651213,
  765913370554434589328351531063427054828387752266594768684716305088726032624882618307141689363330468284522916652605346217828911871051732159976447286773236583101082260352263984012214708289107811321962618894884693392327947298604515587479726700968584233194429511,
  193989469244191017570030599908878020461045008433927574254257069425971192883769522977022017743720453501581908819566419384493138149767679625696684640020976012377042199910645545429299913500131326080131835742082898164482622890703036216958017,
  328898964429215749841141425382950941931230807112519146887757346450525458134587300643830911673498022094211362949195758779467308369719389666527150664546069939577356668399098336520768364877850814312872691500069946,
  243673365867769583267080652489173870135764704679862878566514841942794687277588708749817575001647376050157893277794274444092703419599164267432980331034749186534899646015911608227699626095668,
  3123082398247860431056095982154697418597546289792436294602018060155308699068353244006468906365786321329089857656336405651835959442489192329927720,
  4270316652315185746581933127554856580186808817195801723052776741262315453741014741796181754128172755996,
  41215156627673568753250388455330952202
]
def atlas26Chunk_24 : List Nat := [
  7527604314795159290495446661817458836437999601204932495884316468539063670155661983226934466873593957492228877741972599572439026977070805286252740345730850768051345826468354449395400217070569509664827748706389463485725310418595345446822684843868149661493488220670465621099538175689126564939043786878403339662790761454392122677764580240521077378224335217247753531081879887413551599172939960983150955424573054313594775239341251787501141859443930767528358150689791286949787515365410188703423294047123541480281304962966405414870863870097138280703658657758532350232834850616141347300722582052104474828440594287784,
  1814092317485903870863344575932534786775146869825131163277324867168360185784910587748088060652774188196395843601178650437894442422982043146581011495932626781924733843807042384549672768146064441303618341287767286925880291369213074568475062872119555997369288036161382415773392332411895502921215426873682570248679420019929736498680080111886469606755068265405365497734408695423882881002092780910436735892123369053359829207446729846,
  111494212351310393907651729073903365755762366378659882516042006510688552371921407853829537265001732922936662408743518140374956149265137364176313475380669982289693769244459289535710563464605696118804712968068354167230318858769465271353519867753967399750779409042248766560847079088702243438527442387538984866931569351203233909344929330045079615039403264807860145720633577932065896,
  3647712764402425599900077145737753380986977107152745185337761033296834192335203961858362603461467190524759178416081518646265899205505393256032683210247868673375935723193998217474093636021957832783213268498603429483349934821676014158185587955523238745088324676856779100654061182460694654445586909804669646550430072664074975911839307573650526,
  2744234078705536676994638645525538510209121913032023066669689118971478225857607261495004595738575423732724511153163817729607917680578040072828572406367527283103356949497931862821841313392538716142053769203765527880502154027026832309257841999568254393362187934947134956288343627666167033289774684822309972,
  496371412747162450470164773331710795632224209602499378522670796315245945694497501678816885812466070779955997215110745654853683568565132055957414931721993155742852266794151019091435530113999887174335093401793578493590570456969937068700678530860441508886154824368399969519152088141,
  30042898449630092572457757325207715454749365480783771774094052393686871066083587530745950645920456519121964381311140118326878092865449120213465511120863343948565010782746241619625618632368691819022656924806567125809270236414395355879328958006650106523810887,
  1553181445871064128801741525286439855356087123044837324033645179239318445449071797634508623198067918260776553361848286716648376393617431839588268795250002683087324444628205384034593126171254078313957231389350852691634102434030171200,
  1150714935741987300451147584087957894760511602566311810562096159648933583951738998122096285769615323869119719444417486150309636035316839217922951215620095059713374869820311577598048690051639828043150005370883130,
  2123727698023993789323655816564794840413001769459234967884105411773875102169535899690595694146606509836630229905511357003784896392338807826292385228689413902028949091811393134162359481281588,
  10926691628395674019239055361682362456751940572303197163731623155481170164687647903998669788269324937812013096136428806844003231216454197462447144,
  4340462595938826817623508289933031553610205315030619099357914410114337409897769750946492191627519472668,
  4652541413786204400665927744189781002
]
def atlas26Chunk_25 : List Nat := [
  1837794022795119511228713652760634782926455261492582260095366852269936248461176682251864652413860159578504464303338220531756920926520343972462863703002972299444068174835730063345547965862650587350363074199331292833358542312989406193247515635605158772173482000865140461501651317567931687253127623879829127085140964589564626782035517303310806056932418768723769963281820663344233180839755211090627797606573876299335950761490869214059313970708734852481428969345957340432887250630211779711603138816873503222461606347489798783147853724871452487608016754270428816585587463963024246357264435897393162332220085415,
  68918686240433789762840281165799599792465065949631225930478940661034116532888447396882178217492376177839703062696977988087383172967545353190833675833170643402814442146952636785282134180817629804300241933836179468065325468712590382391200756808519225055839873694369621504801329957239058018775109376433825062393872166677539188032859104027928435080142686312818342891895024320827504693394557157238175124799308518269370174992860318838,
  4848641927025691201865139115246727860636922406418533627324355436749888304509631120647648670668414302081368716636838816342246353166635590463021103019605797739678347099980906615280642014569022323846531918825255973137633559115290390589843399059617111207803203920055541201334351217505257163458024962857823578233691507018315469403169113628096458121359897677130129940985502333154408,
  3647712764402425599900078748002948521117723400990682426005416824652316461481851765136240762343371493002582202547653892426113347094350702672335031484275112498017105254345887854738003815698744476537616435869950937185829051938391951926749016681817234370654717996856890201498255804494257061607445626304944362376935928231803256780850748100447326,
  69961477819933544957530694585380166953646937518878851780699071921475251292040468727376498833558394365225928140818339325073259335840152657138053964893160475102878753074595727533192277881304921789476091736724623584737949668725999839833563700618978346624431266128391979635879792032006003697281116694311341140,
  496371412747162450470164773331710795632224209602499378522670796315245945694497501678816885812466070779955997215110745654853683568565132055957414931721993155742852266794151019091435530113999887174335093401793578493590570456969937068746294705132792548903268681812360115745515977805,
  105110735168002448718759519043881757173618476792889006663390763086637322244245598028674909186016329592030560786283496387369525458124346378769303343952513395906714306596161497571200045440400524540658466463870240048052250045950183965542947781829127078343953479,
  1553181446402089088981190071759166597294851495798669464086006764598703765902611197848969887840233116786997512635897359305269053362399896879832236912595756867826844133202848044797179681102185238729213046769365554440114529853782363200,
  328898964541664659112740370026166183274825390129409759647291804150027394833012436000345412671195019688679794140598691176295431155180783159217590936278966805662641206032511054306977107489963934413467873668338746,
  645982088579070093794631027778913943006939347085337279003712132920668001631460921181661802030169040052032918189585544965826928510970899549090245667792335073020001372982819992986072824883,
  10926691628395674019239055361682362456751940572303197163731623155481170164687647903998669788269324937812013096136428806844277207471227600514321448,
  489969798368694168224869723337380328720269025204119206389938407380963354531841641319697747581413375004,
  20607254003288582047782571640719682570
]
def atlas26Chunk_26 : List Nat := [
  1837794022166786936156115714925012096098596773488216898036832703137339298601026687733799606477710515462023293498206311056344995258118136099307779891611464995392409608265381900129784304835901083420975167138607836882819828840928008715570058621181526260274904213371184056677508915627574473901983631399643064786429730498494754079889624631469607101748178725749354971167818019587841147642926455611480471448929076559334178850991455697600737134650300979580354065352047297671281412170076197608840187057263271425682841824569767420067055766447938530553060669578919143881142442581134658539320293217023713518858230951,
  1814092317485903870863344622805694363209117284048867086536962601460006240395904498803631084858544078159133505426581815011715731640040860921224820898046635244787460720399536999084314929628815775567087890278100751522585312670037791330983835548633153295507451635410994179847962346251452389909721047431112849624645721993409533540907104996406495943023647187653045005508089667260746204057855890867073349559599281331480455948139498614,
  4848641928683417601486943875389678683467219428774869403748624564948069040640461745147701632179050102834702138383863308411477569969792177914589529453009960253695392481283547603688888464005162685179048610072258397007247109442772648846249580903905237590293137505157478466226328810678077017262084232370446093919580633836499588725263826944620099844610861173076453196616439368256616,
  83878922731741363943689714225372948876403970940587928486535861958912668001856349627498663827959010744735713644277455879652096417889403503851213006814916340243070657063830959779460948078112442990092469006501887624289303967913480865654982443862704160024772153491111426702680575859592991826685338129003183607873724542313610412475268170736743518,
  2744234078705536676994638645525538510209121913032023066669588832301415804732452523980691043406342286940307522356386847526729187837918425248551444752089505420027282811700146163322748254173866700295964020937659540784644412019377445265600105660819772452782324234407178082544074909437442023350600445863146580,
  34637103671455984315708557176297474555535709397477935392351570867051208905048429487654557566050674303999915339221353596714896073215043930846257724807488018791612717450223013379674181326542479490673848872990063384382846343721263359253347712267012904699737702331052395035888716,
  765913370554434589328351531063427054828387752266594768684716305088726032624882618307141689363330468284522916652605346217828911871051732159976447286773236583101082260352263984012214708289107811321962618894884693437944121570955555604593584144921409739064990791,
  48138676392898178479733020712205031999480815814135248955313302261586529194046711798690536019235259841130187840595299374176975181337566636381083197687568579507601573814257691175675304168315456066785087462752612270659803104902700338240,
  986536347191454062365594535757647114402862904523400950375802515839016913771152815460140996627724626457807654008269012565124373811052964105471141255164189101750668149239487180417094725371102831148268138346318906,
  17003677929038446512471092982479029297347478817428274356753023596847264952063976722590733847010052662696533624082441761844807554287057565120853094854764274715954367798559815864131458099,
  3123082399315626666981360905904145735273715614967429341232892001985890624367856317188513143558865226416246932137793076113893693210632631223333928,
  4340462595938826817623508289933031553610205311895899472663765387632876641416081435758327463072292146204,
  41215156627673741167486766437464280074
]
def atlas26Chunk_27 : List Nat := [
  93566898645235975381012898647913069244261064401546793355359448770308536388249753889767774717234453196333714036483500102311008626740382147115228879023594436089617421570011992003936949970266975273652460963969934512781422291185541038286322482998260356671074747837214436004838757197845427434924597372976501242481279506738952418449887260217622197571864535142017384365360228315195796962923352589393201231663077338962542658052494866706025793668357936221137063025411757974452403198632402396659512177811590457179651910645821222704734565954627216457376718548413164248332408859336945130081532422563826852,
  6346943439510550145750880173524043139920573075010880225536928496076737589267052931964957810782720110540303619769063273538441633367976683815071158789282262260454539837950986094382989807631091673689332725545471073446133133862333190987952476518659238350874762802175603023203871102332546073150773239279840061385663593488327988690971207623114710671834902791274726787909787687586432287358080075170224577025054831811896429245374663798,
  4848641928683417601486943875389678854836497392640403779983782102567490524478021322476714703190574650961506753423810408334528277156531279255639905335094639117552983197568006274643592381502523823345847539023833944235095297112875768563280235493195399804425420806343076463251712005726711648317108346032285419424970180728774136990740516992669240188426204406926937748959473736627304,
  12762209715615956218675094594053015659374862921581328694324392179857717685574517222213674040384925108099265744517986243088279206587756932634116632453319796572590879167855376028633465646792885772842748552276994164475786661110880187811317684144471507612691225784478757213579651683138419865315974255661965312182037582030879044797635489430373470,
  2744234078705536676994639141870980297198814469204507747006868956615492580961544748268911274457436602844934240224355003356002506478737426398464985996033422544345924773422819318320498907815213280232807387575531156807220566354518339413085784495060797051059353309735753467892653896417083159014180381515592788,
  34637103671455984315708569704945549666848146128998862966389699755251908645484054420961760207248548962235167110871353568944270749247126239768488854466001794719848468056521652281827922485061795613275796048183811811542883657545969704081370385031576248512740598538282181209361484,
  7334692001796527345929078823394949599217196980160945278453780435569435841854025793690460103364949581051706048989304385246547217140380276003231084653415276807767871639630272789270416313927988656665959820999178911518998061482547179877220922466799594769478,
  1553181445871064128801741164101571127211542313439974623806636290342121114625994168939990168422996272157535755711304537812089359340859936775532757459087541647426977985047912469839858976731146115054265415030961699114513724149364270144,
  986536347191454062365594535757647114400190611216118877365424162799963855414408779125792323338741340100354180013610982844496694006366365286552118637773731450338134928859271984104798062260173444002923769394992186,
  105832911467337717080356155790234529806602209565661310487748512503313881255950343597724667377413677209673931290022938152899110733599411627931098567463456760347186176711502526893239346,
  118648171227668660206200313264239382411859194521052613006429713359083993108793577827887689034837145367349345962289470695458155029449724655210435624,
  4340462595938826817623508289933031553610205311895899472663765387632876641416081435758327463072317320220,
  41215156627673741167486766437489454090
]
def atlas26Chunk_28 : List Nat := [
  22843481114559564302032051612673806479558327085152906362729464100075209741221198336665066370628460113622429787257839306345166591067894758782647361750152500015984131553628138710295283131196682946231703762519489503579206583099680391265097298259831677598920596186588075460710133436548000855518964166927671150711449681294799150822867704101724187967860072591521603891959638169045458628460023648177190259706023139346484172482099696142797657544010494773240065029794395107995509624496531360434809103249512168978121688491289862782821797553036871947353461412802551194119749448247299171392740760925347,
  6346943439510550145799647102813311061349821562757808422631181557396642186192957173079994881825568798396778260106931278513028842280522699314591721292025099964931684152633724314813228147795604544738415410084411652320827570747366044319068518662118223612998205938945369286925072043172701521546988039927321214659195773422371777009000107556306323387820861272596317262601767491075322894265763439455661637076304232565259755543995626614,
  4848641927025691201865142873552408366791541597464213085922578176100147389624094791875923917425538500976217397422857881479424347038015262634959905661026472138089820384005300980686785227609296579461360134152707072375433865897817421030552038403923330705132054721076873921259018381473751033383861600731336600282835541655801761381590147782817293420749255319677672215641489951165544,
  3647712764402425599900077239988647255994283407719824261606750649570420011451744813242738498187275855130228558340433393245814208844003407079877362192145724934941081549117633647111464016119981109234758340536657163747664771526269814182318337921002156806647808474565222411876651691760777952444514886295607802841554489900115704544658387806194782,
  2744234078705536676994638574619046791795024368493390901308918138057362890465204188945558654285119775107693200548067333666796521669105732477870678168133764563950293511832602657136111641263130148778903344950199658121115323800430378940389846575302260234973681487564280314869417824196040333529612788015717460,
  34637103683298236646730336548041547335037833088734026532513681134167398956314676087157802970161552361800146787175365586487392097000673455206607289633949950705178626105961919090608328931275530247876757120551231186425108176663359803713138068826334175250224620807836423658943564,
  7334692004304221819447694659474539905944669306831975530784680760177458843507890308499371450277685468751297343759325632604401898465635381423388561971285380862801580518865131073052403465368169789200609950651893037681686221260014447488470930088562109027398,
  1553181446402089088981190071749514739706475820315342518898224077514214947348917868281010583361855357795406233761076121591524934474351620878174869090281210506594499437740564519657668671298190203089896663913506203432668667234568123456,
  1150714935741987300451182469295665874636060592582023029299075270015388630232699349303207334169707295856391952286294081867668809661202015508459664590188992458773752188288461124285536009498811238924766136378602554,
  4151288558313456754329508290231018706401641813327337161348866196287406095656337948469531405853481817954009774052938355918677206498848311653403613052241571126905156527551026365991986,
  9367722718410861615180852337132248316881274615039075221453411513500112006947760355014989880699530842521601124943003584122619444353102625877537832,
  4340462595938826817623508289933031553610205315030619099357914410114337409897770065077853708157141912604,
  486956098690181343314315724196873
]
def atlas26Chunk_29 : List Nat := [
  1361577577266667145610736397624084915078775466985361751004546543482406451278159361420194795495317272923893886411188351293205994961986643780991727664434279814559694455665453099836556265824719257718695841063896855343725718945239988947110617604139479516571719393277990254708840851420422199401100171845059651132456223201523476715894513439392971061604948808504960464373469366293751032466619470351204627510831453765284691930982352785383327909974874744591815191673616297665330770874000764237400877914536514640761247674402199362295989814567143031681470271829629629635567699907520527917331617,
  1549546738161755406682336131767115568376015256483328133203054309694679988435175975866563336991574594958679460547870238181719110703727513923960869161548855239824787347448241072405518913959560468269702781338946817408222289680377420518402702723548011857641645361594003198443726741676018896061959859095329698937297069971871784074533620487304562777606030906181956877149010469511906283599502277810726605027279057524857996353436789,
  16963886442074978653699648625078401760832033292975289558418349305842996887201446444537420611507574452640788129993159091628492541945128682393827071829986161281153614356495561865246734350046105227696944808798015950163609365668960630311997150487091582841887636908032329870827947582122759847248138906182051177710880582942519485135309948172463828577280578325636333926803145805007976,
  3647712764402425599900077899744904059493225231888168360207791578021540907802902551931261018662699312277923209700092963580978186032347146782445180966780351739215948021855181867485510980333088885279293530985698515293678691232573911539275103764648881852219353622131270733828510060146716882066905937268163491055770348061851107591222609649349726,
  281182949311073353489896287686272234156099654951302767900774213650820181781587486779104767713364651589308768290293301743392392908502541512971893450427462467013929782714693290690185681070850704905439629721406865375225931499748848030457174201725640693816081947809918563312336538189518322151213297510666734676,
  796477993240601683576988003901186779482858147239764181771141263838764086565442200665734470908419087981225329550094629272339377655904081888283654416251599435293762104552384587898849693699016950783294122512278656734238706329193731792795096720930285671942885075985260479328040012,
  168660775509444386958729933815042347799198975457373287671469122489605888087807092939804922738048076608837564703365668669365401843351444284097681204695886143954281411952724026416868507473962243920137931756249202582384393597770428351360354731605104808778822,
  1553181445871064128801740843048354460406136633484283968335990274865832744755626985926873925822635666807541690773831646072384818294715566037022054173405295874169864036849597322932088072454437376682708884603364961977937701866786790464,
  1150714935741987300451147584087957894760511602566311810562096159648933583951738998122096285769615323869119719444417486150309636035316839217922951215620095059713374869820311577598048690051639828043150005396057146,
  128663355453486526225501924013493436818583383342787364531802078372226446458726040054581436788170995094328112006276778408460991523866685456192230668665619098076842129019190528366873650,
  10926691628395674019239055361682362456751940572303197163731623155481170164687647903998669788269324937812013096136428806844277207471227600539495464,
  4340462595938826817623508289933031553610205315030619099357914410114337409897770065077853708157167086620,
  486956166390027241733549490975753
]
def atlas26Chunk_30 : List Nat := [
  389168021760567126757041154012929917636997251806149490098457082740181368833553752890359375790961541479149240462144393803065865617376830737650343644710647193089552495636146543340035261723605267429561242173572536128436937105810886345007054573264260355932399546042370902435116920422933168289417274093283305724714812412554002736427327949651788401297805052660981734873908362084595248279893436222371566051851040492877758161487972220987275888079205627508818409414720771951331139271142398515777639825305425816133027133551790362906383301536996764376053477269108602522069044619224806952500385,
  442893632198706999722496325907668759358283269318824856970938293826900305982860268390599483253065146381775119883352403199440535343429763278714824722246136978296311041289931474645506152978029080318642306320613667878363249702754942322041249165601084277466582574494963185972975710436457440937042942029886670745448318294084499316686779800195150131485599679297894308472419942235061569591352433219959690988550473786362787001310325,
  4848641927025691201865140869057581081161186398766936219022562259712572320284529886209180171369596847178823310152875658551692580621712790542581341401585815836151486564169994709467958549118259681977287542162709305704043662619880292061935922904396178731463790018730294085786987502011003694034649966852698228966572810663091207963674860082325088494686367641119938611250597596388456,
  3647712764402425599900077145737753380986977107152747362324849509293181737028090245695648091631422942172773245433096379178206949122108745646196733023034641866284845915775751693226749454698827586021473430900682063698005941983135071979040318320375360548224000186173298578640268183032902024512639236026102958928213803905998223514220484140248158,
  2744234078705536676994638574619046791795024368493390901308918138057362890465204188945558654285119775107693200548067333666796521669105732477870678168133764563950293511832602657136111641263130148778903344950199658121115323800429948249313666931716370489522324797974405692095446661639843020158028878199141460,
  121184426940225207634299241820713634094696976533286710186627912003528503884793731176622457396838097171467357541328725612392324051986697384914381519971022690276010723076614290076653121219972163281866710456443976501699018562171597813461250549673214410155642577659062405080439884,
  7334692004304221819447694659474540183144245873853383004434444017280918460509814189688645563107815624633956899696752005449746040440830676501521562513040798972194635033773506781112332810603040154597543379622300945382504181056472318394539413585628957248582,
  1553181446402089088981190071759166597294851495798669464086006764598703765902611197848969887840233116786997512635897359305269053362399896879832236912595756867826844133202848044797179681102185238729213046769365554440114529853807537216,
  1150714935741987300451147584087957894760511602566311810562096159648933583951738998122096285769615323869119719444417486150309636035316839217922951215620098194433001563969334059058817172572262781714006369714048058,
  14524064413772200540720072770416461214182402950962245609719263048940943357120273665924082285298872926713722994301512798049302168003291822198424911424091550650280234249413662301228082,
  762471288895416666743496314918004329895524625961668273235776947300537793765026333668216741678463258832989880396731552827250716821915468870695,
  34190395067379637423262579294349224107324171344350831258941335080661066664464579937724437570401307,
  487114555015209871989502812097545
]
def atlas26Chunk_31 : List Nat := [
  389168021760567126757041425510398300453728461888121027283305446465067350132408927709163717289246574914657683082411217989226618453262287576818588371882649166065493813213673381662103279705320230702922447130698211781738708735444794471513567405174633798017611234256777387675648662342812845922468394041244958238768445958754304453233151859735883696075909178954158519743932621322655535246792841386630898677354060737365890959123756849683008894040644940133050585154822388427813481893625482837765277756119273530008129295296434339222476579360041188682809272499674076450550058427039288529249441,
  442893632198706999722496428900450981597489560225607190384703496161625961799027125561767204438781616408071100403310592064757272518157492138375500088347628173522833238925126448187448744015670762645714745257328399442917305910414487298043439215252090642112414897526196720384259259591891778865133427911552063255897897247252313040059370184540383574481172107799313766889753702980969519695761502721428265353644067505228753390333045,
  4848641927025691201865141746024068018634352036994534323804937081036738412276981164299238428726720634262453806224672272301393186129592018088900905295062072919768702049256247884521217065381719659672720633826775704623671640013280708818965803352198436817580434272063089859318797011650578849573393048800185352645956981658967151362767657260699701098939944653870234897522831256466536,
  12762209715615956218681273023609764463691533555383424234580066956898866269804204819112060859425014404392837651631483602339898313208256113153822590222981842476437430916801529066415042814428796299933865864504044204869630669187543762208363124057405087539804106700916333117683622315798790054961821317982098035519098029795914649575194252535663710,
  2744234078705536676994638645525538510209121913032023066669577816148882567160573888388390044617256754693805566039367626525031354526609170979449891849545548010915037718230574637369616151544462597227789584874802535015959470857181487597445223410176494499454066367126792057931942598810225029601781966733298772,
  121184426940225207634354235675963086081765059028623369686913372314876118349826575237257285990818292408412211655228450738044975411154364695665010267479357646343878039019760335503585576572117369895905595302188518660056678014528310341326308404186455247080105823374160966480563276,
  7334692001796527345929077117747631397754736171286899598164271411247852429347572816080148913984953760767352051036001106459066073617890948689518078314498201604934092935750530062774317538476999836973732344165975017805169190681533133412321719463685165943878,
  4658786180109574113430204583155157979554528614886804567552122087665654495160354699133122498788126565652911136932112734135151781299889735438114050525200581988934337059263103874324038486723795261579086366051955176186239371266301637696,
  280936263608883618274333447027527776385588563339728868953183491563753879511390160548528016418427386203950396927209647017232790049179243627679284860816710036652684218774650832237893731834158710923390416849977,
  12451839294062093425611591745076688592021806805499984775849757360795870544783279989648811774103913153523939590085617057495728698375038761582899348843916114125669936322267473476848690,
  2287041679299526761518762777620177811732397381079892037640991644108584852195348993953081847485380436165669880507962841193246476031678621264935,
  119621532804856974664325494721413613437925717788125901025430601561440540575714252174636731278330907,
  487114651729275441159836771824649
]
def atlas26Chunk_32 : List Nat := [
  95011724062638458680918314320053021149595918080359175702626110522619278230698683145198647557872917869429759443951437266478433293624673590530230489435687432360378152975000913819295288854138059078700907766090677530940164511883575786814449701812805935066404513072421781085178791299743571269987961095326651019356708040190897606350511907776735190260081738158232190995414327858422035717434764250795925443792547417598316134388223686784144760625956132099144631634587799409300190354365316239246719731589153638881560589190327644138402851238464290808334977032480907516383280108255536221344,
  2486404020757438965164455556133606511997173275205824399021538745907573824829989729476063686881795453077564346950209660369468189668007959126371700324392950036616322117924130938384994722134539507274761646717055090159220823734213494441873046173457070286728710897310336817193998115275222487336632069487119859391455663998019544574002133625676618653819613998025869261137383411944568013079992744081358665838961248937970837228660,
  4848641927025691201865142873552408366791541597464213085922578176100147389624094791875923917425538500976217397422857881479424347038015262634959905661026495718675341455174142387650437777484048223402054540138521234370663255363827074352945629172877565435004377450108180873290905151055903368377338387746075108947004861046250995332794655073733414740307007385181641251483646366321768,
  83878922731741363943689714225372948876403970940587928486535861958912668001856349627498663827959010744735713644277455879652096417889403503851213006814916340243070657063830959779460948078112442990092469006501887624289303967913480865654982443862704160024772153491111426702680575859592988691965711434854161126412956058207443729240520175808154718,
  85053679087108650952526559865231014467542337664842252346098865446179118899708720863596363683890498007976174353230192187232327866323039922997682229649602799517497696422129232031210283550543739897322500008775079422674624442144919680959080337514959214639598737239389746528150283953332062983786555791737400404,
  34637103671455984315708584024397508904454353645522055770536480644274764514570750137022581797480729500245892781753717584782589341380231168427767517023326078971694588527439679297593037584788251464454854718458833167077751887824931665177635696758603000032901729180854196274990156,
  223654630758896374026812429151701848084659286804987752704313183124434482068002329884659036637773200759814435717462104267703349552631634074276025241493873265847855034667783650866714571113451993034562906005899314906024542312329200667706970232747678593190982,
  1553181445871064128801740481863413970979964580808541459700214992421359501502626971970481194993778209850390857832367781179129218057266845477356589077471967229711620716328525522527372884843255968100943598257194194118725082571090168896,
  19603905941797241559096655183975695152090087718996492084996594913307537771929458712732227310041502523606628999540019035712989666798574686682364315665044203254229240302692588671587995277570380334431822904,
  4151288558313456754329508290205221562052595742426271973400073430835483501106115981124828939515685202528283488287764532965572244848151123361678827973143593968004592822851753937472562,
  23631726170845838953429300176477255046581581587698883624082018022999474962715857427677492379830967121692992155286562727891526810748031677303847,
  34190395079069162319043562629341989199163872474990969187834169823102850684869919419044917771131931,
  487233397258981268495893128023049
]
def atlas26Chunk_33 : List Nat := [
  4796703798727496683034092430300829386361095278452661098311352458901779688314057782965728330428131369255088298080443585037255962865015941636812055826870365456465114580763566017677011419897074255117995722983599458304164109006261432952562921128347836127885287748851943323276713572623121831989008789746968989447603293849553422490536288917449723944371843988060587100653147916463169612005937118019489853281897545552666519323927406949514761658785670720619521565911176107746507874414395288299266256201776755803248745343958244242578387035363818213749669990326506631839912508071262877125792,
  108128328173512451104125079567301943202705876298541224846420481891304328997771595814180540298522655203006673138149667344269903172147591879984695192698189963371127942799022939880508229380351592230235327998846894148621292622572081828101656500913636956694033393372258064333208270421868763224350475453134207691472344555883128270903420465798162821739608825807628226298665129703551763093482433915353744656700177837584478637172,
  1183750470869975000363023407077558214914607320494785005821468111301453477467294278804031733750947515423563656667109064383739374892669873314608667147585370581936901565415979067514673728905404052264953928400666554045583491129213741593710757435865891684588601632454628518787269657941664466882112046340498122142184557414075894343023295294756472611383288569485433928970899426407,
  82051839520440187620046165858604704485270542893373004508599766624539412929990440916495031784235307157795346625049076421696761720376645735209344562204877417652819769109540064411277382362009147447543062132385562541657211772579185476513895656602121632856435057551072051535707140341845775372740719776308742472391938059725080436160238557258058846,
  669979023350531388967714078399679561176705751378385200638927557543535673248388975044841958258698358597196103675520198875045344692503686192148801920004801327752781413699693566553482278199958682359394357836873806237260739120758262812334120873451352382431291025303463491877188666447619005186278884617299,
  34637103671455984315708569704945549666848146128998862966389699755251908645484054420961760207248548962235167110871353568944270749247126239768488854466001464595340842491597089960597132860455860149194857304073895297458318441720901516769855324544381570272295251393984628116284492,
  7334692001796527345929078823394949599217196980160945278453780435569435841854025793690460103364949581051706048989304385246547217140380276003231084653415276807767871639630272789270416313927990334674889699470161393589200476518922884828869949742183014818886,
  1553181445871064128801741565418091936261036366517306077410997100291688804919949142185812404154645414548980594121136905665461039882942351614198242028930494340476554987005169824490217550240878723614870899403529651422308832248873356352,
  19603905941797241559096651131714397169790138401308283107297746769316283202126222746712017491599737984294628189389251106894258805036622205308931888237530560444823140334777099379840678351509359693939084344,
  14524064413772200540720072770416461214182402950962245609719263048940943357120273665924082285298872926713722994301512798049302168003291822198424911424091550650280234249413662326402098,
  186150216951838757458692506307179880538851153553547706469436309796694727234169587406674100033200647032344597791366928136449203224363232294,
  102554495777576884038198290557077244214467775906673644599785034964001817614819720348220399876363291,
  487233532658673065334360678347785
]
def atlas26Chunk_34 : List Nat := [
  175521068416747655878601404612900102434030139708452367131118938243268173465282210764149199480581563067467451937889149342942261297403015321848946951847619792143451712285063396554359565691157765852970488713444133960602481037529380364635464187041874542640683748968838352790786401675625354920486062788210502991179925629813999809137861800889185784573645496163022971106924015078326295718788113814338498120087401211967551069928629380837099788200543088117807177394851263176678620054886424001773461369973583474064647968315812306804136052159654992690549883099077712962988076836064414,
  108128328173512451104125079567301943202705876298541224846420481891304328997771595814180540298522655203006673138149667344269903172147591879984695192698189963371127942799022939880508229380351592230235327998846894148621292622572081828101656500913636956694033393372258064333208270421868856146138510040319455013988568858116996152660183478757880471769292023973363426133497151951040150945743503311959095747489526160255971495028,
  1183750470465256641080357177449544695347250946331316045446169867833765604891012948988200206067028077718103367576002683680837556562234418628035566422556460448149638299663953658737211828416755494684085938459806919843979033174785387633748057720338869226176424063125474218009190335870399421768009159874866565850759082797465217935930916919084421624745590423878471653189183573095,
  33832827225981785898819648287693860067985333242586856278466857469553940450742574371321429690626170333461479919128052590375874989541459432774138416512696171739212430384168224607623642015987976678102419615306099039846857892610477455185723683518507315511205043586912879818053172006875343514175157456754294623951725283953479733169354422352989,
  163569097441764871894993768932187882178250523463452134784853744176814340793675315068584658906807639376457084311179282237768111277783699543051812825787266814335326653835334955722590842646498008053018823256821971664756529164071822157810850289199079954467929636439011095836785748745228420995155496018,
  796477993240601683576988003901186779482858147239764181771141263838764086565442200665734470908419087981225329550094629272339377655904081888283654416251599435293762104552384587898849693699016950783294122512278656734238706329193731792795096720930285671943362175697971434611543116,
  7334692001796527345929078823394949599217196980160945278453780435569435842914961547239804049091510093493718508650942477287067300952162500769677452191842162051670721752450756703504787059726244231877784199035023211754807590666913638467405504161600608756806,
  48138676392898178479733020712205031999480815814135248955313302261586529194046711798690536019235259841130187840595299374176975181337566636381083197687568579507601573814257691175675304168315456066785087462752612270659803104902725512256,
  499781793897866157823755568620720884783715792183639410900933952793684847914278493835272366117305086924132896473975395119602170658676031362512302532859651420985656010939113098657508678557871668027088450616,
  1013498182835486323384707957342590778971862747894068096995082640607446694645949877386885004774303027929985405380317313861270832919987719989396107532243731101779123265351106915377,
  186150216951838757458692467828658202027387115256126328149010719891450231517350495807865206539875308559788087217396408304182392250003633190,
  8347264420746981792788719098907651937139353859476622342362688958921917635874331324014028403738,
  487391853584009797171080215923721
]
def atlas26Chunk_35 : List Nat := [
  215146808860756904012154346996206013278796446591531333125216401439341538419835505430443899396198821645115842568815589649109625679735326194312550787408918954771770553798514692382413679924053492891057955273818250886011564153357990675688258633619481847505131636121410719312554678893479112705480597439012023423978610847146939017869930677740171529949145745670789564318309551680061308831740177554114960527942310612050054135796866223643492422425457366285542235192578032532546193373609406702504102048963932941336307975592591339300252062181932757663693495251980383194713259941825694,
  108128328210480985150968440409832267889398579258672040306119551970029883633882655624290269199053349851060080288467640339529447004307146520444398831559173013096868574492288446086282831158071934165078166966336132768738414512556672800937293428470541470713284925753579907960739012879581764531286220393063661119677571008780077776212146169451769619353129952538638451676694839229015859634408162612940040067594226706955255155828,
  289001579703431797138759001852516413845679285347135920751389091076656485335646937149717714114589728967097628487627045649373125203227521067196184712354068334088844183043017857344223085962636450509591140379117471255282857418851894665894854268562700558756615774158423534591125490050134697842298483448031914904729244160724590645522106695645370319252182263395915190727871590,
  890554874121685937475604955992408217649713191378947353566355365727915260694068005842593022134448074286602346118186758686762252449303502632432905509467859311332018560023237760616579829182883028632640022201784825160233307585597497255045214079921103805862875568211599803712427567543613506080503585776780453914010625202743036115960877194333,
  572277276028284794926764703243646853741594704369037221139034834588595323053103534859118925293276217345582378899675446878653691674156676356376779790324522847419773686542333407992561623263757828679126556011540335639101840955367032151247087843890139363404366920596268707366687064995774170377329062994,
  34637103683298236646730336548041547335037833088734026532513681134167400690519368059857025649700594457980566788045416634627942373629778373384016965692736898206958944450264147139025091625143614508027062131011813935134365837757928770884163874800735239146439300449249005100227660,
  25661800578125597831729176170200988096742926867505146622947694566592138144133847279121511650285463241110036207784263481343088498913157648262225933469287048691212341205947634629896504369935933891797467661089104378402156378404734704377057699360115980766278,
  1553181445871064128801740883180006560871266890648380425387856301533925551901853918794767777950542882271518986612744285790306450251233724370785334737347647673673124080368341878553507651050643580412287653701891240653324283291273006144,
  68587954982637602117705311656327861714100359161637391514712987028088254628941471270219636462275696883752487158977383518821879077308881207429520839890696289873191243223113767914701107452458069749374671928,
  30904305429779834075069168707192800363016456968896599834029699730655922062135300070667227470353922542368385328234746077269445179151599195126119463816094975354797015909207281902641,
  5769464397179159730915805430428334844558491833366823588595163964757737794003697409671049312043143611709340627191294006020091492754717150246,
  63162043747998931468806524789150448539442809297119667064744359051588641034556806491430724633,
  487392037340734378594714754495497
]
def atlas26Chunk_36 : List Nat := [
  69801227054667785458646429910744036698613421736120087710316183204148251218634799922666982899363667373182954879018413849367875996759044088493276734179676939041602812078251241730715430747616836089844520363601615220310691933355140397216934377914699669460028057057235030854305857394110670895155763570029652174672858292608775409324680934040948689571404887655234591521048393281863094482191621762751162943923519131970046427507294093804590544587491177962794922727497412528413520695385454576160791565806383089558930737897146089272841156858540754383279563485506611058952876309661,
  108128328173512451104125032071710526251633423562305900466732635127851574417193640227465324996191991739340407013054868013656727036435861779254492061281467558237479323766044657956627821012147373719292061582732846566236887721290630446347873125441077318288223462645196379470033949189091696925526377839165439096926261907420125057843938610842246850759536095141948252255653337278128380457016025326140216870318544668172931304564,
  289001579703431797138759001852516413845679285347135920751389091076704539928894681249535033454126474902981120079869430354027554896454862016803582598039169256735045071457802305949559930162720471080617669810200781399981071501218502059037130999885841079173070601854527114437801281565408452330028653375128995305766238058134657042722214725850652509278786944748501062293392486,
  890554874121685937475604564814340914291206770552443487961663634182504986447031245650439406944464896177877064196596040342123665922061719796263912464041238598992263333150530879516187596256005155700543378658981045421754476674951988637118702643874904994877052115214274039177233591250161987508068928383458451696350005501539156922785722063965,
  163569097441764871894993768932187882178250523463452134784853744176814340816165664321801305782376217882468315619154817333993727364963423481906329554910509979055685960221732257134510570410651087777509688530956763396006302294100843028680990788909392100671727831040467791136813284064746518409935588434,
  34637103683298236646730336548041547335037833088734026532513681134167398329257612323017988916868871368114775709104319417154538550370033419491335927955946419031229229292071900648871265096320194364012968286256840565057286581820590058274910898795023635870898900575838644904873036,
  7334692001796527345929077117747631397754736171286899598164271411265592490191797447008491450934560069466052300908656175110630692208659541681644924939393727024344545512290093170004065271954569653894640061839399369615051507934784332248367024957748162868294,
  26724445925004820676477489224775613816512341376079844199289633013075032731312023913371887142617867875179991599009468445511279828140329701199110815081284915080654414247583046873287445025280508487711364473710800599288672181616624703,
  607595517367088152734115956675465650752636538508537325139842603899647265210758370078321210283161670000010835697594862410374622605635463409315894121505057140367103525375674611970529463971292336566571109432,
  3545914163518603647640919778469809672186328570315351301664323675001848199491134704753885592475618227246319672234056138650249232285168658896839047076083380282725187809130966322225,
  186150217015482584654173905010435185513648883356042255370157538124579412204697558615233357916749266909393346297936291367434439123471033382,
  63162043747998931468806524789150448539442809342735841337095399068702498478491471397542827033,
  487589923990295458015064075799561
]
def atlas26Chunk_37 : List Nat := [
  3130798124195380718624137036330736202635983450331424437539192170360788272516736548720566488863533910554773211607470724980661553559698603848119830762282347929020333013592094246740652014327548282614704734788658255798677625037933331269425378321022171403530688783523666196743647435410517394564239620216715024783896090916051456848362150452742520864545742306957102327117311530747411726504508661369836198398003916547896429776983367972476006579024504263151062116850197090134987860417596045626910957056154918119665060302833318409106171197809930274724225386336626007610523,
  108128328173512451104125079567301943202705876298541224846420481891304328997771595814180540298522655203006673138149667344269903172147591879836748364894158505654815933638746145754036945300241263415963948125794257168386811132634152016113290623880750816578575235627100585141286459513501418505240237889725213287746792888521625885860466975213166772729008198630851107227825963191256566338597030768368094276676714020924171488372,
  7367803557736135875752617287341765923176629147113025879012199721528449113711519259174810791166090666992446365720436880043349918421681955687633222198977403904656657913215072027373230939053260741881565995151327456107638337349542668699912411365532857313842918863126199127510231912922458264639414088128367040144279188807035312724447354896812667384300319703769525345513901158,
  890554874121685937475605186097129480026150308627619295505240902435608387688649363333811060440143509846299478695418029434897432721686407715392120380591472459985669169777569919332113393765273544988639991243094231143498323409890793763099965375389742176325898180983659864684232740910187061577928146739999320776053300465723484425319076404317,
  163569097441764871894993768932187882178250523463452134784853744176814340816165664321801305782376217882468315619154817333993727364963416283644258285796375525907831562456541931934560029165310817481235037608312727759985489604139843586997484887588894815052353095577887409704208349866734609266255223890,
  34637103683298236646730336547826304701958387217230391334592742612739343243037003809301103177163374397951817654295514411228303525700303055431084432016452237037986531539991414824762739748305141311417743784856618322599403125902617340198693280076397652614063458774563509822909516,
  227328471927530597101686690469386639143543552176290365408768839721784904634951631798542418480166653426139163208221019431266435808441801246064496363224659984303915295846875969327673763785196410484293894837750707525142300804559410861752987316522682410863686,
  379194689063010031489548357363077771776212864474520281853667075039916702907093572292382869326196750073852721910411061800128402145514058260342168366449094774925806681256974257220055399748904186061750869016016229155252719745231935,
  68587954982637602117728142100314252056840693508507193881218151451074399365943631488275965104681688300156112959632996428991446152006543542833254765562971919906379369834021124855960247834116592639450025016,
  30904305429779834075069168707192800363016456968896599834029699730655922062135300070667227470353922542368385328234746077269445179151644811300391814856112089212240958176136964672561,
  186150216951838757458692467828658202027387115256126328149010719891450231517350495807865206539875308559788087217396571270802937781375994918,
  497535730644880640076918162627857373484315261167387802637861001254395149015516767587352,
  486956166411284810687290365971465
]
def atlas26Chunk_38 : List Nat := [
  3130798124195380718624137036330736202635983450331424437539192170360788272516736548720566488863533910554773211607470724980661553559698603848119830762282347929020333013592094246740652014327548282614704734788658255798677625037933331269425378321022171403530688783523666196743647435410517394564239620216715024783896090916051456848362150452742520864545742306957102327117311530747411726504508661369836198398003916547896429776983367972476006579024504263151062116850197090134987860417596045626910957056154918119665060302833364025280443548849947388581669335084010174594203,
  108128328173512451104125057216437744306036643375464213693401493041429035454267486956214244443474935170570805816341994468030932578850990895713923093478515373631533724014820110447697606904028010992572887157963530424220550234382507452674118309000347288940145288931931538435039429199701537652610099348327725007131567119109561365886613962826982739219235890363348633046728633118721112384220971952473086051638101231712354700404,
  1011126425389944234709381399190162157350407570841337146100194177342124444806959556196851420869666104010815978981812483034061585425647201867167446953637698821469682627241883613006404722497785070280586626154609833192568654879707142951830992982442090789773031252761476032574394765596747391245916648628745203004777796506442376327364104693910547809407195142680387681035226214,
  3115773856351551811200445543605842010775484342002987559996451948243821814177916626169328752467599323088320501715753773388014390838032743735130850119366435655628366097409935187051562750851259131787517039569248314584726008136334803344059531027273062609766995983738856925879965389318548320771900790403517705351156432778066456051105769208925,
  490627449021142862920825616406127049704622977758859951460069865638154048314618658505973506336416729547163879138431333928461450471758714167618755422755062655055698144881865426961174817623005039860300330642316218134758108220521607538267748209775241443903916125408637373644173541938642155036754316370,
  34637103671455984315708568809979801778298995667534819483966171077789886472124275741162581050376405969061033961129427343089841007644768256153474512902097839646561527163242449009887872435926834530435214117553880491573565916494109888430563305081496784659321450951166643245571148,
  223654630758896374026812429151701848084659286804987752704313183124434482068002329884659036637773200759814435717462104267703349552631303949768399676569310944616961024190526414524293213167660240747070943769629987872996211662493190138579300542400404029301830,
  92576828352872379350766012913082309199067492094038404453196304460666448510924316573246722722616640441465448249207789472840153914518468100268535344397573245067219655646069261391326886611871221404143722974354819184871279178814,
  19603905941797241559096644547283543726151367855751145825038851235827930144066882215101548408027338922592038394041457576882537027634509259605558864119151013091156844958771226999096260708639721835615751224,
  1013498182835486323384707747845591860851495195473926417662468477148646477292885993165524838396141991127228487469250383850181486459953032794697453908937473260216174432025819751473,
  186150216951838757458692549595516766226145403968837040341020706901270669668998477325577265018766309129409910555302468159946779685862509606,
  497535730644880640076918432580917590993242260584028044036538945460025856400075264111640,
  487590156104052824023865602618377
]
def atlas26Chunk_39 : List Nat := [
  4911991006865782464393970311818834960915304506210779718167760692577903874350072182643023843653395151090437539198483493982440489520684522023116606508170709013158656695555875284251611238519510121386790084128689821324882439473217527884964108841106756622646403404735931467594777790519298899292677686224802402961095627713979058277384504424439952747551110063423930549284044528554965690088749791238218490050961475458564465154468033072571096337785071193163483790158026567756712381931708467129127274413681452684564297490110275728122898801899698364654184479775897,
  108128328173512451104125107505882190120893334186737258053100494520201618731972393740101355302064096841061051014846873476222797604906134049704980203477212081861577025947163415802589827337157511204346524826018092438353464543090795702118167926880655572119528817719111700231690808563229044642717968207717019043532475795756395616298816169805405957957540595754671949622416788994898336443689873734574356523387700771393342803060,
  289001579703431797138758949581240480015348577425893319786940921415104547209782038754211894285988918541095582083265295513915251906580394172431242708103202189595371993645175456941583950165872455185780411741273841859460575224185407648095570224906633923649682210349040600492068247646626585157554183393667890509899789206966309272565357073346263977702407090730352770149266534,
  217420623564864730829005166769203455514772141038816119790400077381868151516194833492774269310218916197944193992161545668843947256710021280329029652414969311902671969671612381825227901565703505408729592927405618543611786474583829111784505395757607147860100282665005421703640404323162360353532992181881039336106729896865295878177426524,
  163569097441764871894993701310487896812505836071492616335724462041192207763229244255327585018709704559672210576496578843893489511406968294349306336018177748377027375592623629413224229308632767035233353666953497326440151928598524548520116814158710810236816852906331029046504129485349684369338414162,
  34637103671455984315708584024397508904454353645522055770536480644274764514570750137022581797480729500245892781753717584782589341380231168427767517023326078971694588527439679297593037584788251464454854718458833167077751887824931665177635696758603000032901729180854196300164172,
  7334692004304221819447694659474539905944669306831965744978252299289808728203556938316400441204290285821958127656881376602198708765779407113566774059699283458333701742597868251086484896224150300399257969275735983040076378292419400791238298429133760336966,
  92576828352872379350766012913082309199067492094038404453196304460666448510924316573246722722616640441465448249207789472840153914518468100395203797654218749750045034429737504418697051121909925339365359232604507994279240535102,
  499781793897866157823755568620720884783715792183639410900933952793684847914278493835272366117305086924132896473975395119602170658676031362512302532859651420985656010939113098657509004498609000669574597688,
  1013498183181996277912477609913384170430021778465366983894358582729678894145123289589152379165681204456986402557577342900135562935530257050401860320098245240963585884879932576817,
  186150216951838757458692467828658202027387115256126328149010719891450231517350492673145579845726286078327319726553363914658262696085949478,
  497535730814985615420207070267562170717396621775504014659363975225889308769301674716184,
  487114651759980626086765896141833
]
def atlas26Chunk_40 : List Nat := [
  71478876758849475259912526789332191203267142811971575714272228648110258800957750509146395833687986177726623523133481040171592178814377136508196588489340678703839834985475537074681024496998810596253166141852852537714361553031693028405640687000514143939681700823864873179916452345984263579720777208586035878406222472832108505120303181258616095836495897887855059072099904591788229103638097303325844521213991848422668907932529363460598091406690428418936078556649846663872374704103046594242228424794058295931896182859826681889696218100415890207894,
  26398517629511959265373154396931706027685200014324228590361218742683077245736511055878560008540224130238275967613061847057686023013418767911559032394435349958832334261186053924515863958796749246875325866292051585563683402957510217935230847199424785667959473446022633453992474634099214756509316235318660494364167586786360306342269852220553081031833449055770094963123123362243019928137625662476396780007571472438445171,
  1011126425389944234710146180283056130410703176148404254089285918239410810245721924035144320187295749690624446741123209023615901368991349986269022759212860791619651511962376377622331392736070249558178700491753458830822561261418394337666971473183492022436647763757954176627522128033328035426401678255841324448977400829709412744300823199834272972204426140403119973210262630,
  5542919334455794777263066788815040066183629324096633708496678534550694370293232842419502756567472229673305777597707546435021300811168420358639038890743184102457830512572945707342532651011094432452666741621020216845118435418409938683092553767979429280701316691864655181661752922723136957911434444781451591529979544926667547463477365852,
  572277276028284794926764703243646853741594704369037221139034834588595323053103534859118925293276217345582378899675446878653691674156676356376779790324522847419773686542333407992561623263757828679126556011540335639101840955367032151247087843890139363404366920596268707366687643656351933036459199570,
  34637103671455984315708584024397508904454353645522055770536480644274764514570750137022581797480729500245892781753717584782589341380231168427767517023326247423644148763190666537376629717335376489345453259579110335597007730594878882898685478964257014523820690232884254545556556,
  7334692001796527345929075601616681792946733155859550949416043949005474760965509054277756583819409609680931272382747255900554985173971721167144568457081029186568592672626309809940755958143647792879564709283220576396868553339805315603817189183757465171014,
  92576828352872379350766034441378107986216969671537716629126380636651423301575693371900015081699577954309792388297704423409062584787817293743375995163534400138293437738605316671601577680476574448427490772496327587941486521406,
  744766641513654992463499894983239446901536717356402561850378755573417748815243688959399710148015055322661969358625465369287897637190939627751685276390774374374591808569240207443674612485557209380317422648,
  247436079793819903170094665001365200403197069207501399167129764054658370908349413695261083878140964409926289577305462113306566822258695943349991251267083760750597099283811376,
  186150216951838757458692467828658202027387115256126328149010719891450231517350495807865206539875308559788087217396571270802937781401168934,
  18901744185345710240712251693224293675241957659136700684879221237721618870819453359098904,
  486956166411284810687290391145481
]
def atlas26Chunk_41 : List Nat := [
  71478876734411205170821167910131666042208331923537060706082464042100069129441210785191999311920621313783560338933979818827778716722742026214068487591542320064738791460135312737951147651983090711519307588636835556236089036435573798334979676132680851310348260277482741286834992785867852199239790092522986250302139537086640501415021090246031827243839844357984572676220396303140851938137004689439257248407180852538044840362753215023656479259951535959173667368140315790933754350985122440068680614314161857879299731442539868249617534701769576156310,
  92360182890996659200749812630431712915739940403113846297946024531798934712321456362842507686954468931024577761228011200917955171906544991573780444625664676494950023372566273826134102241421417343931031210877869341068836667507509181728070233106238063381143815625478881512027467297924180770452775176488229985395384914916529334863300137750139742097538856216070668053024091756969621456979285241311312268671693364057697395,
  866863668202712659257700963780827932269462023293062210574774936924715097629339647037724392364846081794003044297030355042624165072800134071664369147071927723187458146345005247689132059423750779504567636207431693129692375576711949286982763032609352926467660259335132014282611342839094078984215891524690240627767428912598505403782073825201290936213937993984190717209087078,
  217420623564864730829005116209084037512137009614000818741785977961442676322225265339639008068619902914495129431402075923522747709434087263627434205290700187206418138300533003109556419448632902447864773556731302998695060641998287080078936284716602350527535656495411567602079012931906629521927843344042805150415891289738859027818875996,
  6214108949451261517837742574477434560745325138859611749141584131883438992231153874880494909625347386362213804582730184080341082062782800171669211948098945096079819305069509448935251745296482977243435453029929920275539474678437002644162937348479341359098823922529541066008149085191140323208032625746,
  34637103671455984315708584024397508904454353645522055770536480644274764519580877580062053879982612007508774932711923564139912209426814148325701304437076772295589569109849601424404412262534872911080089202243053374407676726499438899028032608636817971860908737722328847103308876,
  6265088031768944783151977740311723460768400141527763704506273865469433274827550064257981100170186272719224942175096196375298757153857925514933402191435979630203559682191689736380717923520174798449954750842631005906818844840039895304242957901623821381,
  2822918311637346306379631276779080806024212629329523395488752713222801581778469305966020587129175743052938324684021345230476263528801495350441613700546091602548290392018111913374165373948476305877596819524815220066019511897150,
  19603905948499718851610444189677607016390863577493661353245085047257219630287091971742471997741436753707447285379354324691229223474805613401683896735768105567218840775952235317623984166880661959964988472,
  247436079793819903170094773688162731321796495322929568563494948855176911127818401955157040218388399993515849436203254643716086284179940802920759079783948465529205691464561712,
  186150216951838757458692549595516766226145403968837040341020706901270669668998477325577265018766309129409910555302468159946779685887683622,
  497535730814985615420207070264470373501009780375039105825041330872086847155441055933464,
  487233532701187049475912874593289
]
def atlas26Chunk_42 : List Nat := [
  71478876734411205170821217776341095191221038055916671522490461390145301660531356285902953567228433326209778721795843141744525614253975474853559879145796781331219674636249336218659254000067918131025870891233553705115515823502000230089814193747218013380248736890792417520800338272165582805676999251745712910697597020061435145850878085926193125617019417639164461804298976056764441523002165986858128615191493817108633289459445239773853790470224608439527795434954289526489864781261810904938089468612301607614042425570950674867570252580279342337174,
  6444950590939071840293711704732427920643961409595899609626263498817948301425016333258349978696520213388009875828146935451619683854478238767122094408079693290679035110590141967804065556493453370723214833667274789228646927373694594979219825694629844541667478879771031212065416324067217339545218098087237205704119656689760639565929453012946521259162867613479163020124749079103745339379592699828886090302309185621106,
  289001579703431797138758942113915342971588456430902945449374688620276698318873337780552464133029733304143130761418269953504056714366925602699864205948718401074171866338370346020416273792543507616359636191875824345281182956822622045132716709241521459141426301470473249705683982570797230236732440111261262357611511793353698227120498634950710505471389386691256844607186022,
  217420623564864730829005076884546712398188317282189384794637599561835528102621127236379485942065691438967570285170114165613701765158816803911943059189730353985599571800510016840326680746864353529549083989711751695507638938715083263568099321176788697483969465684690681266196100961786741770891807150360329504069041269302382856306177116,
  163569097497688327384695819921796767865406677582613574374738173228402275497549994779940550749038147353868685372903339005763162295369734340094632036582351591160135974705246072073312711973526771742453358176793316847490769648176324145188015297347869024045438815560682894910286426490312623827984594002,
  103894403537059407782536672991241965880429201377798676971171807781540973353651123614985757993595557861137152256480073625031686719295745201342586245946679433143834017263858744416480900389696638142781487346450932418146111030036520109782080960778722512203075960373153188114689100,
  134259939805812168134366095968054378331623486284089303671495998603772825683539778218692012504968925127931048299493427775538243201528619795036244685884147110517075343076921092750107475408474537985649781598794502085922251201742434611879319502173854381125,
  323897459738579890961351287982583455261920125900075581626504320540621358929742837217384642976742608719115777602628454291084040497997348843231411893854036856604544333661747864727352229386468389985325847136936483907974824211518,
  19603905941797241559096646572919531462813997581223275811749395334561815975070686409455737658924686950760363169041969184452446133944662934950890561345885321348548160690874564839886316338905979102802480184,
  247436079793819903170094671394706234566465774396194487087418768534922903700028391781529472202302497739575549968280912804315506940235152641324118619618724963555468870238080048,
  186150216951838757458692467828658202027387115256126328149010719891450231517350492673145579845726286078327319726553363914658262696111123494,
  1492364328843205061831370266111876760470735839141323880172931748733416572428828226812952,
  487114651759980626086765921315849
]
def atlas26Chunk_43 : List Nat := [
  17450897640237110637407519362152310410306570909038653802865897164685918150262268194136879073331397020362621003636446538047410433309936628714057627960339079511551065222206614479644355379120348890562262355276920620372331567698216502595315478320638512718615910019261270427547906351469934450613498950451522117755772899041629688260853081893955480233812274912195734748235375928775163534871999534884465545533118690181535088466764636127961694474064376770355101022439014174440838691362222999295792914083854811430210035814499703869006137414288319637,
  6444950593142568180022742772688404791915332034747126120693656919600361016666720573707727165590985789228852538334647531878196473098237681056012368785827222486192412303270430328350876792266254287064929346095086348384920747047738991111822167673067732421986653465644035904149456650263841893539903893859561075548935242279501760813114104696638235170295149529591290275762098252157547831052528018475065511179670083613810,
  70557026294783153598329850844346341426594031472111427660603340716627242940362990948428689697546920811527778240602607278261338754062530099108115328432562413772245350759553562685131113213855083150867141872771129017571130911496837813036866113600602412845649155803794185649298282536237835787816753155949650685693421716216860824811594615789614813122159907938878637151333,
  217420623639199753486948775033654626843319366125531779883721662385815425521948166746594771439153921336839229105125927018228584928355163618951939701201745903931920252125682251359981080601813317470511544140967813268747329158799944889398481822586255796575308550257316359799005635292614960089440921847160357578948553838560627410748836956,
  163569097497688327384695819921796767865406677582613574374738173228402260969195559144653897581754744489217289557756530259191504456732315363318548048549732586508775307719912236363528964262183519800223389899280597745061571576998950408589146399967411788132463606008309681197958801755719948370435912786,
  103894403537059407782536672991241965880429201377798676925987584442209494000129164171187914237597779569161721532054386513842497656765788662898462579598184856303540420677115248364651202532161237198749241497993672235326668394732916897164280450291425639343130858352024718873201740,
  1790696289501105309064715769319592425382924819076622533081146782464026748148241051114927038590316229178434842979533005117641919028976140216772197554311609928911704653066114157937581897580428400513578113120773904643386755615139215201834491229557216325,
  323897459738579890961459101706053817866984891836934986685374666359777480151108558008473250192168593198688358429581811729858866504602883479700973383057440049963648152737222776856061107179517586309181338287292172572759376792638,
  19603905941797241559096651131714397169790138401308283107297746769316283202126222416587509866034813421973397399781959976014423120149464490104251050129591407438216470814031039965015251413700872352926131256,
  247436079878417060037225978984297429831868309150772737858262091308191696693706567902260685443276906908742117369393368678565991893826196835755487519606272380077594304542008368,
  5769464397179183866158268192093413748659072360128181018010771818465594118330956303234765761888705544992939206697841158080605759547012811814,
  497535730814985615420207070267562170717396621775503350856663395565069428532876186610712,
  487392037395057161950890022669321
]
def atlas26Chunk_44 : List Nat := [
  3119955931892400303928384807813812791261021638076191727025758087189516824416594337005799649248911489477875645113989965893208483613235448941695002503961062117948975689907834573362812937622315117890382852287201201366500676575708159388684219756987303930973440532992111212045811215258211542412710615392376393290607646994376134139364426415458106006656717637480752949104084093696079574557713488446935468461975590134964514100258179756079422618027863603694959542035470028907477861262326278226594569591688276866049838546449606772043595891859,
  6444950590939071840293706709087300566530024391705112110829116992598036861544504448773725137706540178792303151898985296570851325843003143818127846817885079162280582864607397732289579719709734000128042733618361533127633761979121322298070917296863246758182000231295330730665547476195773882562990092356458972093084144585138807268660675041097747266645611427882267236356921761307327323174775630516193079049165243167858,
  246857037448716854177468465424003105157055445204245764157070506274510944599772431604468447207292402929172212752646869799769666016001846326890911904483599374087550886273610549182146996464087063616853917611268348266655948328392123662517364580520248023704154721170668633870488666901987160195831368126994510788221386362311306367851065416070397311374553513096708541369445,
  53081206925015803425050067598766287206588944648972017772128320205526251978178986075257685998618775267535654105310581409806243156257600742972533948954452715915119647239300446339060203406843081891344021140490908346657885289842231056279245791971365641899287707558909058743689845021592597949267872700811244472301834174142505865088091,
  163569097497688327384695819920780313269267693230250664151451853280290993020197558201287458331235250999817380417032264387213953101976422367661131461358828871024072947178568343226883143705171490838225935019254075021018294124845413121053932415734226422660130975351417502588895466147337876544759542866,
  34637103671455984315708584024397508904454353645522055770536480644274764519580877580062053879982612007508774932711923564139912209426814148325701304437076772295589569109849601424404412262534999579533345847747736199787913543794208285789370632592225768272494682696531679054400588,
  437181711303980788345877873369041119478253129657378548115514351187506530309629162869855234030838923139266319086800050077549128992937298983400001831549027162884830522897830384220502084221976880772107133283690592554542663060863621785661700350938180,
  92576828384523933469128016933769866211249902880505817472534809742035158543563894188667765109554128682186086089289333032483989572438915407459229504073599342297934488541702275132614096724282694650655497183634614565099804974142,
  19603905941797241559096660249302317321270965704024749324549577877151526320797998736822778056334536761978924651876056222686751850210641498080226634752768712131155015021062272763558889234062215927750986808,
  247436079793819903170094773688162731321796495322929568563494948855176911127818401955157040218388830684592029079789144389167442973769815425694730242340145778900789601281137712,
  159004290302919602534370720410986722807166233139333739581803429689624611123692708555589630679886976399750173675950337300954229539947557,
  18901744185345710240712251693224293675241957659136700684879221237721618870819453384272920,
  487233532701187049475912899767305
]
def atlas26Chunk_45 : List Nat := [
  61998042775014586321720890309723034602899801145539818206738338801299857042391141137846202337179337056399306302066882701637758754506740102175767011707442778654323581132637867351134185597919673860980176220308398816168180155762227474341098891734969081278218811266456386413893550083668489822514488973704314118014411882570976116028314206069483416374947987537174484404979095752522932394734854517194686717070665744482189559297654747882567539569283621371420109847775455414645825191631407731291932269503950605965133918504932267394193,
  6444950593142568180022742772688404791915332034747126120693656919600360845297442609842192789355828251609431054497087954549183402086713132929207753745880122563141705116531328987300500910181575423207338629810627677430216829550377852945023238721492185194138465795540916187118802060973679679407620592673963078523552047230867129758089991034798909664905602637530163469288555350078824327626245442772061043948412888681586,
  2186815883668322446987386142813668815528181848337221749876740702291241420030507608256806327115108584303152656081749721076123661193681110176180518551303848679342797502971966450972712396795564411148805121298065490150811123680907231626314308987487107971017144354061047566113268334909305793779558223369457479775069493114950762381504204738910067163339131219649775602259045,
  1220598973039033647272877194705840503977436615104494972715268696758905833148402593033077774859834036684125220116074428073655820013509997863020005851502593435624594815655014241630283476524527111761453401508361095683202496262870857981833723080674887169512980522866003254642136392934378654055264071719344954565355962523716788989848667,
  163569097441764871894993697084131645667256377249562198001677878979287319807124387559029975788898454612952065500501831392454893688506229667536656747349128995177167267312562624045378663615174898432427844104287112947395027474848082311810789046633916384920533212831077996224955674866396969043966833746,
  121184426940225207634357909517132147057763637600614595588486862740746438227063659111976901773885194608709979818782841703494810458669575530282167594199286294725891997711338258384608213164491201560462703815999512638869157911978976731970584993082446900774611831464788447526390860,
  437181711303980788345878054105934476805758296260890083220826413367357006183506595712331539593037937942248943387824558332356644698404090166284506598318531580965521630932256993491910983302478586437940414624725723413395420250241458350327586048980036,
  323897459738579890961351287982583455261920125900075581626504320540621358929742837217384642976742608719115777602628454291084040497997348843231411893854036856604544333661747864727352229386468389985325847538453537762317342608446,
  58802148532358054063653620228627152109316760571205672669699929332565070109508316751469853552563289170298642896524847134153505796466079169536068473836255685953648213428828095803068494694993270511266534456,
  247436079878417060037225978984297429831868309150772407733754893904909476567552508723125406016769845430934135744648908304921299927784576773014964607201556993588569956386202672,
  11095417556276247349899555715341133814147187593504256906911665411151932296369562080724275881842919888201255516766916663423415618596,
  29655440488152542118842502986931032686709351756408999857324942546040602677490710,
  487590156170184406453926454365193
]
def atlas26Chunk_46 : List Nat := [
  61998042753817765903816634928976104366317652051493441036015391357791130632686420565217652957721808162050280288866970878001143314997009478207969908767774713729848136905685852226103991761732025606093356726216899992993787129590681283361552086837913098156577783516203787099396576546217508050974645645017113729305988864728627729898457172970740332817312617898656954996844554591355177950309926123190007061950435151636690240623990170304757895928332446908087761456154849917501445178919437159107962656599757532120812544836175008048273,
  6444950590939071840293711704732427920643961409595899609626263498817948301471089440273880226099371730076482529310430255211424484511801150731304097178019799034863313034059914541571643499081175741135625712215096490403105171053578744548746381106523736543481312539231352689377867052445047525904573597384404878237779459093007725946991707268870875538465446697832962015701013425672576034269480504123158553496968830651506,
  70557026294783153598329850844346341426594031472111427660603340716627242940362990948428689697546920811527778240602607278261338754062530099108115328432562413772245350759553562685131113213855083150867141872771129017571130911496837813036866113600602412845649155803794185649298282536237835787816753155949650685693421716216906440985866966829631926979589455580963206657125,
  1194011413033006649057586995457018266974345066313588242462716394577574289432820528112570635628585400376983257957167754963982758932639928173875444367948183464655008998081612872356743644370132059667129391635325192206906093234708321346463281320788106427883541001226288085100635949374493435210617023059003149281371414832029847255911515,
  4170029033418509063573521052919636187174733729295662151616756434528544622185258193455725838754081390215511807252069671456412037363061467238548634343931703275613710467493279429268376711078208184089989914746461104970003595347194958118926411788736704996605691253965548591102480435215286034450330487890,
  1056179132034398639175974796570663339635791528077560687564227960096762673362123053462399726793000333334958392292237397817809439791144477689173538617906023541132950769924621812633433613780751416816570835674616701854116053466597016662707161746645643485270386539347110000372757580,
  1529562507756090034945511710886519826797571685061688282634579272222433388294966397060123696952597377705832489100917830180981043058627203263594177318045889782758812457849293388007209366193284803840665364333087604317356031168470860538487478438333508,
  3517061025443476826834389233302307551480808575475206849817359592418953157258185436589414498750914072886665591691585565826030966902019311228221603737971847873782083873625052931554703917130843852929559376035450801971811282072638,
  499781793897866157823755568620720884783715792183639410900933952793684847914278493835272366117305086924132896473975395119602170658676031362512302532859651420985656010939113098657509004498609000669599771704,
  865701700077784093661312626029042077957652391761420396734887746343759233018891519379081564832581328398063695080354086535245985673340987135784970618839845263884583879307179056,
  11095417556276247349899563455899475559410801809190233867420441032639114512250339208090742720045917714218064162121216030552971283492,
  919128706271278955228721676236461623039835967105112523671347285107221956110027798,
  487392037395057161950890047843337
]
def atlas26Chunk_47 : List Nat := [
  15136240911868795488701389235772225017201011901326298724893389230962192613745543989711245677054121846016129572934988070977444155913773677750463191677434762000865580572730714363167360024125684303100905075412346607020380990050242813779856540407278429811761842628686727778543793759685324875506197583949484507490546522249724813319975340382016942038839852697628966319785297555139917348980694526119972940667355617271564284558234916065736083649392208168175726022731297687536881010278069816892785080804867231794197903641220897936,
  483219116197526046601299742520786981578667422890036991908529744298582765657914002810688873612896822026492386855089699242715107292715147565466271938689793220716996956340624654567993559762050424320581000012464133191226298435961498006637964713597218356482378934902737860710380281617492533386945601826531022795485762856394315200604993642889941886496030113707469656270775747640173550564851620373848941185597408425282674,
  70557026318906247637452090208384882289432172222226621999419768993559415203788057769056872806310036480250414811282806441105022392077613672791637375342281313454466558137880675003666102757085429732055697903308719426579117929495656739580678893369581906511227610629443013195735689758615467014125826810124464160327828333230031616821008735291097648772151345926534224528485,
  185714593908283222389303935385789727468782093108878959065238677222561560584410151275838265399243543617448622213751592694441297584978448631221750415337920379079835940109492711867424129734900370946409535627859178494389097058473297050373425830043011499077675112607752881958027311495022555309307694180560593596466849653136961811018843,
  4091750442036912914625955275351185033739597637778246540994939476525471862719677836562983687521259003396098971865915544089401270444832938853824357653902006379414957812910045187020815225999841712552583044764569282054812814745656913589586826881359457821470015155645066454778666057820640302833828945,
  121184426940225207634354235675963086081765059028623369686913372314876118349826575237257285990818292408412211655228450738044975411154364695665010267479357316219370413454835773182354682529047538981517608448838855152292377000475271602869537111097578963166461638754265463729022028,
  11145506440580860207095269740434407937986365174097514954114977519038453940082146703311324954314193285019761484765409058568604987100868779234245409123442900936076799703765776707037216813319650992663266062953112027577941212380473088772757679470253124,
  323897459738579890961596272830199244096559870226438100188622141465794122080692282020165864875055602691762623598176807363847058453441939176883194866804144415828377580688160534276617983380899268502172980122863929910005081058366,
  19603905941797241559096646572919531462813997581223275811749395334561815975070686409455737658924686950760363169041969184452446133944662934950890561345885321348548160690874564839886316338905979102827654200,
  742187457922821845150684818331997906688185685216090808929714626454385721987139466529684078046524753488761317314282068783046676754030116750119313044388747200200252654654338096,
  343886875938127034946654751205311259350587811607676610933878954136154424671489067662005143645088059153829703504547982125827210413092,
  29655440498291588748705808536080740302655771649819964619758984192465338969885718,
  487590156170184406453926479539209
]
def atlas26Chunk_48 : List Nat := [
  45401334237138512310461152924309321552006027749684169641488669544771500287120497334483656584764124847102730492973786980920827534475181149052441505831099670001261630239719446011627048394036175419611141148011683273456593110687509170219479998296989709065724172003568837128780596194541007991387415030799886511605146644810283505655886150578126362037015698026276816650780824582707919763326560293362222225908996068825812686450726093622853716081262426929143908051729747067568352683888568856517895899445437960152625796860868562064,
  1573474265903947309575864934738380076151204110045685088059974833886806789580189151810049504260726823865262562881509661958690368982310559956304479151137246125972430665457627708183759112697908628107371142924765194311307488715926196905453884806346344277164970491919374151049691323417672022060814493933338397177832244906750242461743563318330701722197845120370598330580030440309432155254881401385355858184546038897,
  17225836497749793358967235389111492976243923879054696035978111728681061839116665263339646576121451602452065897371633231539870279960322133289685399767707170155462552618115125749740622979353774524898609190226576078322034447589591994030161235431270894682621479683878080674291518100225460447568286431287075927389854264502975605055558767653914555980133809427878775908,
  1220598973039033647272877194705840503977436615104494972715268696758905833148402593033077774859834036684125220116074428073655820013509997863020005851502593435624594815655014241630283476524527111761453401508361095683202496262870857981833723080674887169512980522866003254642136392934378699671438344070384971679213406493576822955250779,
  39933861680118376927488696609005834182740682634641752035090599659764531328366243709679177783816345963463020032987170528643879772870831076184237789222497684065386665311867686475477719477148586572035476369994718719918598826270074763665915578465656826762710507358555995634409376997945886641273937,
  34637103683298236646730336548041547335037833088733980320349424477210411654161626408105622948351968260221673607338706104280590142426232408461141141609744282498716637254885971582686388041149245822981264336137472332637216403123287964076487827761459270998830234212768402573898828,
  437181711303980788345877952441431963309927950578147148976580584719649102052901555066117598138555820913410334143840149463027357778085563395475262851872977425370482439319865271317209898049147303916019986866753808298851707331273478258273634310366276,
  92576828384523933469128016933769866211249902880505817472534809742035158543563894188667765109554128682186086089289333032483989572438915407459229503642908266118290902651956823775924506849659920679492940986321242981189988398142,
  19603905941797241559096660249302317321270965704024749324549577877151526320797998736822778056334536761978924651876056222686751850210641498080226634752768712131155015021062272763558889234062215927776160824,
  211352954120552757241531402839121601052209777858839451942465719897022694307383406935319104891079375035969467634298966703489745385061423035199185126462420894681130219387951,
  11095417556276247349899555715341133814147187593504256906911665411151932296369562080724275881842919888201255516766916663423440792612,
  88951845696163479198895112640373513726394973852343452918561070547901670769036310,
  299875013345278887540663303
]
def atlas26Chunk_49 : List Nat := [
  902190262478219896785109230098548932675005228542335074153480009422508242022418573473486393531367763304637737539250076318949345240438744331637033606612409499859226839459414536416534380508307108695290556638640028425458850639597603370714491935359857489413198027981877834073547548535428102660288025173850828108639131420437432803207677311349391797308006443287770597557981971417847820100413644403541302324748854676524630687652179563891070981624166952080653075267289004305507744099618085461328147205373167285239090777230,
  1573474265365984336009206593259324191643185277622851206199564067229284104509447873194302378375471092338654462046538062630423565455531816112295904384433502937533426064164758219762544399421913307974521712833582673460286039810076938245231440289073373665139300801487124192372524114231075778738016930433880963941145351979090277540096823580289008863168538644543894147905316832348130502775850338633872077868388646001,
  60267831408378138226818907709981139248767587359703779829920501319755139302995455111725516441559461678881031578408731635682290212114443324382452228736659914202874962471580284148844802686402269721621352059287148904636421839688687622074877213342206779720202550847678208228230546731102345086963999821301148415591936809047486694080817211050850088358853006484205220964,
  12959279034427686383068866503780128807552874661326457187043784735257435541921120687658447745117127113722415322527911611349005433284088250838000465729679262023011958226899700248273145250028509015575982953331328828938906482444108365671785054727240695586993760199571258329202011518705762637811647000193231237532951270727889194074,
  9749477949247650617062674101125471721783311573472746299794539462138077067882180595987218932279845086414669968569446075797427224014112185995567380817923852096460656962799548576293869842855648763894674717685316057492294745942257355163308150925404375745365695364780523472360277634135233750096,
  796477993240601683576988003901186779482858147239764181771141263838764086565442200665734470908419087981225329550094629272339377655904081888283654416251599435293762104552384587898849693699016950783294122512278656734238706329193731792795096720930285671943362175697971434636717132,
  437181711453451026645165363518866294976751166989325018571894214163867161057476005673320478613029358080849697308602337119036792033373045272547934614272224137837531289173273236510554619006159518487177979365489598087822071443324835855007806075702340,
  277685295349930173959148203322598813746401558115095514343155027511082540037736793574588942892894759276312627523705338224387416317778785048610843352338367365018089275528881009635106948233962069650679106692406552789290655571006,
  607595517367088152734115956675465650752636538508537325139842603899647265210758414051700292145805612265191856810459851414831432777077209862070389104970937774961946564229659065182455983224324808763009666104,
  60409199189066665048150873775087843562543213810222688675277072337273908504082879242557522077050601401836080015167892749968046625845470747469208843149588122731141525187631,
  11095417556276247349899563455899475559410801809190233867420441032639114512250339208090742720045917714218064162121216030552996457508,
  29655440498291588748705808536080740302655771649819964619758984192465338995059734,
  464324343425406517358212103
]
def atlas26Chunk_50 : List Nat := [
  770625598790832444985676617548722731940603170099710539938859038990058192596500522518431147485130487072329313469525448913468893554216339741390284339786299931545739198109044709122426738808913176499276706699918358943799564936333624705586228802238724176654732256266579692925400918459177155577804424035535606164564427614772430506226228498554205395342017857718265541914497547857689052709215857366460934422051181715401250909272872697460448768185122792000334726924519908590744853198178652532801763657858478131454796941,
  168303088876124211932875396951203411971253063465344080783067328282275371018440427979965919830447511983936584990096344063604339662544770849832222564182701723209027268894817988650857893630204400801818953255621076596552854065352493410267694880126250297834319666848563342009332736255060039462776298888363795328696806186714169331346177019890876397332643888825129448848136777079620041261005131248819951664651683429489,
  17225836497749793358967241174812039314007071043902812830629546037398557495655166586355089802696366615162967428392820109201265121736632501975082403389138789606816775977160617862716146247907553183675075478367114724010753068249880181025912752584882503184174738928935532637785863064710350936210075203211429123687746890466063941474659144689434359143463852915824800868,
  12959279034427686383068859472331293923045303746266117213447294392883278685326717265921557996007729979904509277982085394709852741745678837171678169880433109462449626304955669209262036903606904235752957951547570396383333974128802205163327407900709334794604483358813358390829774202255038260710667101441409301589425583129593121882,
  9749477949247650617062670070558064986020674471348083992941645505499375329210117116888021529836041007022393380194698503249495596373496549984771390916000470422329150175608612860037340480603740633989640043243376418230661988780367925639128872014712469776316194737026187606330844000032529583184,
  29586041733453419832685671327795116296000148957167192034295664752903017672109548257913551026062028566921707788528083557887571303983900585061919131416292107586030639674145476195648628030581667004725166544981231925138696810508791721538770433837348875482065409085584974836811,
  437181711453451026645165363516149551002779874668823675308085068692507604400592938827522101074341386383715336523925207218295684520330895934041114453453361134554352324402362256086115786712160829395852311198684931685265952014342289136113976753534020,
  92576828352872379350765993776819375777610339730041263600348846606363817736841856594495411266245583701583247826923826102756549018306471967018079974801959300649419875647284605116565446720416919853185897841577382019806036767806,
  4786109849071592177513830966368911043357523869415261243248678847383479860567561620195679618837140588801885870151027588884174660842273142786560366714236807857715794643158671973243351047069151604771895,
  181198109844438927038741410725585426437054510541201813260700980911436935199630290158395899028499223130149902315496612428932156493693165812596332021927689204992973883823151,
  2708842176825255700659071849494040391107950057719809820249949114680206279697456859981542315506890133253008930731398450309686307,
  88951845696163479198895112640373513726394973852343452918561070547901670794210326,
  599759465369770494980719623
]
def atlas26Chunk_51 : List Nat := [
  53774730114830726193494129806670161625242561184737927147975709844030914534510710099599278097783904411694449955924999174789950985373938296362085189259752889544929093435653538554049131875821641983043927059900388711041509367161533476589057997046635976765742403798576944171752843487854055262720857405788691201376209293664196537356785199101669207420161552698002153303132161255211227920954416864241753279687254937074965300374941592355889293536177452041062677293588364002289240549446801050079737460096922262965388,
  384148990567867269533497703432452195225387030669641407763565446100963315088172880407657074800338327723322702330110367339373663974186574087120705272082416602135783014514514630966668946953930147220095307181304382382657514143988181777578881701345987587328563988146661928183597454458936357822498600136513931968388506322753199563455325450121361263077218535636767891359934914335030264275117606024443871423892592,
  869653047349624607381398555907795841847334903093529674663742668249316618625513861728635949944601847500014084746218371594186345513816049260663359856248096660740455994979043093505124008944089184156999902351406038744059116310413025486891897641312662381367718833512462281011211131725900107008413191489141689691375715582381598693791906416705212871404977963380132195428,
  12959279038858399002966211738288743898299845628573087126146599020686389814803028970120025039419060819180536025817175893971452781760813592723027216453438639301205665365837165926524815444023633885057021715342977665388160799612473308166977212684595161951735324914872022273342466561442981409198452693919129960646843366558316719194,
  9749477949247650617062671833931305432936705092588552712864458828132670032985152853587294090872381579556185376334156219889333392150661120897212925719332231324858363348599828658098823047580471002654031868595094525613591179989459927944905950201115743568195387055273687470866159607001162724432,
  2064532260385512370807443616968737949929921556302101742049760860371503856633903570094841036824595230789991459960792525757579470365784147563170441676269223298715703149648153239236919214740548334295563297880533393088651905580422352329380678230829540321307959056279016522,
  1529562507756090034946205853600325957318026443018211509380035868168579071749295003939326880119548738178521181123172371022744209490752772675400387130279566391168500978563534307321643731604534723526418746419487167593110433901545813011844063419184196,
  277685295349930173959148203322598813746401558115095514343155027511082540037736793574588942892894759276312627523705338224387416317778785048610843351907676288838445689639135558278417358359339295679516550495093181205380838995006,
  4786109849071592177513830966368911043357523869415261243248678847383479860567561620195679618837140588801885870151027588884174660842273142786560366714236762241541522292118654859385921528709468299516983,
  14748339640725845287447852858787384742345060627762986361559635269948892428306914470405529476353946187627502746328588532379335356246837415908305927368511344713599552558,
  2708842176825255700659073039358434707190396205534300539017141373206259881684650860924408553092017378794988479862549402750254115,
  275056579053426834299349163385694463435239706583331290819903679042496061750293,
  7086144853547518297094
]
def atlas26Chunk_52 : List Nat := [
  53774730114830726193494117301613042901175793258878909366616205698621730301581738693752018375861206597975934119700557109836912225949735717135482590866575103493304005667736202208528074737134355131933683413304251223704562550352072435881785990957204493548753846807334191867980284533697100288036893645027747310734167813485335837704020815678068200223440714490173526920747547280088530130869706502216973570395961148997703109307968970495510508929215965962155454577819489826638494501523372284963417773215770418437260,
  384148990567867269533497633952008848579789696194360920860713810463200154223147048999610484504640156134133480311236569230728681105046739285709293203722964302644433691214518913637172594505108306979245571323535408062955002544600013060534707720256463477894295421027997566450579474600559556569581164946245037567768585009511252394387415937750188764692321669031153502888132180793067629356250452183117006037322864,
  17225836497749793358967248741295493512352058464870954018701987479645322983674440041980373706069952095729400954485669170591927551071622625536060037631903759122310228293305578834149514250734862664932481591102926627814839250003420203205093024893537804232250443714688644012270494230061778380569438010333853561344085057227180142500434257893395288678054418271938022500,
  45340477028389458591124938445949257741092651005644985125348495031995434171082402843884901848906874119541615098070961152378213458549474944231491101081576717197143677875427750216499593092176061062309847905551553625041939203748694902519630428684075924826422065725475213928371983373349059534806767983164415144585485662115269184602,
  9749477952580948316138733620750711433017651890672062300130019976401463873738746442290526623423967249820748774585902624274970339539885124658349152102239328673175635122960563598170157855262104499923706325749049527398521352935981781180811794216287400473885975545229683949382891551500137401424,
  2064532260385512370807444097065777117279431441159370885523347893016026289160466809451985088173694484357824070495488134445590988453069173174056775726084373367900780475811431063228831940035439038504958896179148893427907060790655237065009599973499236687343242001814391882,
  1311331731546268402559937613872543564821583468761867640520695149582528157584363383654203880597593568117367532142184122949076509967541747066610636276934013567162912862228801268579527384704641052558520070235905269633660656247547100072559779180983364,
  2822918311637346306379631276779080806024212629329523395488752713222801581778469305966020587129175743085339349794579328632758545624490699720472693652840929332752491610164156752814355029835466908592149662801514603950136339991614,
  4786109849071592177513832945012122828211152331096224179604284966634083802448197036480404309246841276976937006425593704309168694461056858130905495896234152218033542451024025807581732830542162112615479,
  14748339640725845287447856288442774493801384885485742602556642821739727922056327090792937856281953804208704320806155936118643881860166917225037715780938776538796536878,
  2708842176825255700659071849494040391107950057719809820249949114680206279697456814365368043155850116139151501215432129024095267,
  1767601995954069025447517765801147334593266009170474431901706519884870676,
  7088451118906677963782
]
def atlas26Chunk_53 : List Nat := [
  53774730114830726193494117301613042901175793258878837621394907945405889765118020711576851165962993907747011183407652735543059671065697046769058127173250838516160268548159276205274914869089552165742300372791940270256115825671834138279807728167432514845093632185183434607150846898847198723301279712905717860904270854324925184468602686045735302961821187930837489201037638542807301569685621640578528633036242807092826282210006981288126386454236846545879004929001140115539634618667668612228664507343478030611596,
  384148990567867269533497624026231222792790175103988840635881684379524522012162324939174193399673942666182079045707550893493855603451825311819198584044659072435741485247818773033363440629634845404958076560633312740293840966255578698549447101100142127408570578422800180377656242840633751057621541530140654330353031643398956031306793636152477881513702003887903410417956949924317948479253780960185072592252016,
  60267831408378138226820734793192440425091230908070548074311634747802354226973391207059889696631327587592035210452455339269230579133671703840407563434172671971516830916190323071435053574356560616989535625003252200178971246562803947157509305537541075109343637634938790755431476402663736239511268387833445682622704921698836115226477244723428577029653757364092810340,
  12959279034427686383068869517398086518929728331495292174243931614271888229017832002349508539036153669415150004991299917108748786226746995183875592620002218383945666932381905535576639222260390130886511898008523918180687237356764071041261153216878909630123662076405559403968169523096686902662883908092063691913165831767284780122,
  297287996591663225391527764963573890859785595398847784848171531508409216372824400183208600682841466037255858317944297769902624621399460925045857790828969566847761580642832122798130217640422122550947605257881277883218240174508056557420228334165348346213782812979045539713320534453258641476688,
  62953181984090723942278313432375391700016947274062674496425864702270190320141497460746748852312584718165301817192876208890047060915498595784517444247366401024636672134674894747230818960171732356697866560770960231254154758177861931328705323865392819698878298010880576586,
  13330854818755172135043885061246266846934514451324209732074331231381564263582368486205282010899376914489327722324667778499495646234594143842764507912249995634558199517249867837870806538539086995508449758091039016597620705213928367995807448367631428,
  323897459738579890961351287982583455261920125900075581626504320540621358929742837217384642976742608719115777602628454291084040497997348843231411893854036856604544333661747864727352229386468389985325847538453537762317367782462,
  16745106196933008329522964545874243700535030840056596361131176813053514109222145607376242489693909357725638538896127809862222581218765687923921377159714685108532646988464862480731225369551100128492599,
  457104062879972610124575012994417863931258890757579936189801886538223713993480051100668933171845468103279519865103664985050694880430232487018440457936733477235230510126,
  661338422076478442543718491129386062138298589850276967539438536270283005018202820894816676041608567463895941145864125287458,
  1767601995954069025447518542223892188902363706422258368301621676767044628,
  7090181064285382300678
]
def atlas26Chunk_54 : List Nat := [
  53774730114830726193494171490185608890673898278356893076786361124588124313946600521674245637485118003452705747387745944559079720132076165046615787371150027676048441398994406365118446684181928434382826700882479281244266524949626608875738158248324469815845440838590386989165072645889552852358589804971007548866587108718819463326077472153184241233708063390008214761071863546590408964669525946004084609961182692576216923763958649663845207111842617910561515760384312546479641671373041574578130753979305659038860,
  8833481575569518061159810273372295739581166441232882387956020216917259179574236787417133907076289222990668104352386295266328594053135102819750913469906628125074810917013689029833026900940280893602937505864698728996205629948027729063657340352680585790525607938087435461206091656816932485648479787022985754298437882415927011196294500331617508820996562263245607271288562207311667373838965252502384752283618416,
  17225836503639220614612326710924420239677571270444519456250462885744384335624426154993566617099176725840475924934258139351633566463580388501019047299078777678412701615464809687419226291962086389871484511436181740676285586507296516205765330785131151428767119080643567305276615147815157563324212836922821249250065359449046453770064818442319894259828022817350224996,
  492332433728468981263280850365028310159473523418809873378877200150659252015098417872651666896104936307378686604131610950313618165155624746764330285676096692193055532332439875705961372106352894254184039665378713856127077578896381436908655922860138197769183366880434201395835168383081501156578298102136594486215730315850611369050,
  34110383750694083865107560418989697140287976930243176084708438394631929371291197631083543531899028909109773883554937132066421628471354980796872266241019217724081850777502876884604499115030724604049648203670436913395239301739703615536374679436871802905212576387832509575848878720555918822480,
  52633166049606815182983366904143156834712388614271590476568663446304587014843198103488391024859126766758258399767580083205319497750933740020004499631343751879838953126699700014258064586110370602335487595008662720111292921963236076659823220381784579439482204439820907594,
  13549832816572820967536371378266015001746627818124912107513477785693699397739865291031743197451034418057740745924956854729551326997821604770638495296189579521145322647071758904042282554438597245956429134716884299875320005973551563743604976600060996,
  323897459738579890961459101706053817866984891836934986685374666359777480151108558008473250192168593253241216109109653386425651437411450270921931635664604843490717392356030156176672411806056728557842440225126777959804087307326,
  16745106196933008329522964545874243700535030840056596361131176813053514109222145607376242489693909357725638538896127809862222581218765687923921377159714730724706919339504879594588669316323107075208247,
  449716832805713552444200740242272155054036658386708584061557481336871890556871950257732932664714790624106322185758415104202070202906103969149870897761314542909399579694,
  661338422076478442543718730343277250556266550677720962717941650375780815418247949082990488977319639574811526872826799809570,
  1767601996558403298181641610638202822716128937329760093927237441007137812,
  7092487611153878416390
]
def atlas26Chunk_55 : List Nat := [
  13128596219441095262083533890815290690443438194667906997397658552254262642562659653390967192992215325715918698395399788844942598959296364506547013393900262597296777522706754628111002683120126438666055861375062208760338408168137588228484556535256815396324935543552824442646634248891905047061853477117995907736463871267004765151180287813613421128073335323828659566904854311983913359296473854971428260974773070142322550057028704961573690257852532552797537577386378024028202985931683876862053107548463846539,
  57600410864837439490408298020300492833834227761137479313860261331954330222422924643891774244944294197577877016898401794786891096795972807296895228152644848555313151081526560078915711439880859768297374390897552060112247773407012991187100477122446849515158947608308188714911842703838782367815377371138426777024569545286885347875296666380896745601102215085471776605514646163345690521463381243947495602310362224,
  17225836497749793358967241619899301529845510567777950751003012398543647237703630587934285399035150189131198708568872954144853013579964306752079541956795395080886686984094050634538883134603749461097122058684009498486664474008755039522012099502025191205287002047728608609691968984393664306181324398436962590157343841011363001225713222447510944747410105572029107300,
  12959279034427686383068863825008610678633321481188813217232967322776395267524983430347333849508910014139833483543982521191420250950829802314234246633740503775857341096069858441903297768856005184621954494511196497594759685736333200663526110978950805565091334926585782980244222726052198357651434350388872813789803419509672916058,
  9749477952580948316138733620750712061749448294381705913834727409945727213997385726798273008650236289461492614993875952208253021589731241502800739900894217819569056149001829718225097349333631011833735359312747314104573724891332067387752186763938669154134876893986915345748060601321525439568,
  7223154720081401326317642427336407063299327413587880124726082377532234323654811329889589772391861636132758535897457414173603808282716375192938939023908360915707486373054431447110772280051604134122827867421344540978178999750088217388057014688569943957602207691704972362,
  437181711453451026645165363518866294976751166989324435292378332506272781435529666577379145339761323503308311682723105277669213295752138283585019801437233681563339185797975091946194412217211449493469888165560892956436176669503789898806064620657732,
  22601764742315413444611332259361611756246587840704443283699318484267914986450504480293164493053818540458414829276405497588989286485592265378105176388573554400163180736167822685051646565293561997957484662319847185282772029,
  1168483849870994183963337215619298422222606159788826395034614148532777375647186440524482533306268138467777888494946883607723332906493495305435762488748871892320159139481466622193752419352650452022,
  14748339640725845287447852858787384742345060627762986361559635269948892428306914470405529476353946187628409170774602404868986349295457054324310369435127378742677169198,
  20166000230133341306914894110062663866876556133506708401492819588884621907098434348886541159044074899135680471035276123190306,
  431543456191016430220127346344535767314020946648378807291140899068947,
  7095370618774677953542
]
def atlas26Chunk_56 : List Nat := [
  782525314059322790031643721556304310199156002927104941936472485108598422183275362601624167827653047523630987948391654096071069893754543165189228468541365747331321197100922081340942398296380421010632656749167571548862253893891197636675797256034087863699335317387600148321858345470959183215541659674955928740673933481681514491454287372337578463874417482810657936090116163415269091158994932345103583473777872927773222788075343067087210372562191917524348747797536001831200414171296114307738901970057,
  1344017551906241849075738175167232299510796152799067877610592761365099209249040815671360290244839691601003545819956506615824112259819885243978648863058547089093918088075097676863284173907907349987814540667428363537602660180819063414354899332192698251763705275159429315128763370709554594511468533550043211804519304349618750491402172159725738195957657534979380842604210073515216874210896279814553704611290224,
  14713826027436068903045760529975175892624293572566301068426195972124854018994984275707164782030969940979040209511341658415271396646732318713752069149819156033040075445931526739475250254851856873693449604496031807951258979467360686069397655565749912383568120476527171218586185249053640806616774036313892057645387843217895900951419363261582809677994026284477539,
  12959279034427686383068859472331293706176966132750880707294903616528667337694487961277773993661835602089795794482062915757205650194171341395177656913952266229709813805212420757566642759889633483196774839199541315164685934989411035105190815671979174234765728820295251090166855984982218074873205637522123292684182310564860529754,
  9749477949247650617062671833931305432936705092588552712864458828132670032985152853587294090872381579556185376334156219889333392150661120897212925719332231324858363348599828658098823047580471002654031868595094525613591179989459927941771230574421594545713926287782186770859020140288373951568,
  2064532260385512370807443616968737949929921556302101742049760860371503856633903570094841142711443666643897092729026116250577079895463094756086807775840608111680132579026285560914606196247479783753965647221461261027855499272019804367839810422269148079249645427327251530,
  1529562507756090034945511710886519826797571685061688282634579272222433388294966397060123696952597377705832489100917830181019395363384096768278993893754769320160260602502275155129587624334380816964404041023677975477836661748293643266933584599977028,
  700509938075238874876711935389976599246158960364631623892831008729794545710999399288128712494439384916479871616979644374470447384193054114891611937310787900170567064404279389064690682692387142259177744021182476290556996669,
  1168483849870994183963337849615555712705259783208161120712554151615795658857154290077828258412357038171604640391628031724529340762586922305520115854949609169691895609764070121070109265855061691446,
  744575656083810396573020843784892543452972703211042080469813792625056409611884214625787710143736941178814623531201788253478670866246517943391965468810824010982351703086,
  2313816953434719508140853146483812056353289999814787582462354180310279642052667747420340757233308634018615320033136774159394,
  1294419717977339739429518706170689456141480679104911584269736639513619,
  4363755773305860
]
def atlas26Chunk_57 : List Nat := [
  782525314059322790031643721556304310199156002927104941936472485108598422174763095139707796583729474327445667843096466655327487105701074392863664035789465453203874674042970717900958990878064027413574518791334307766265421199312556312513456606377890724182602123712502348115366185354741812657923232774866390234000273661173449510430684630025912256633625675653556645158792574370710293842089984641259561394670531465429523596928209202110030209499825791582751258102290003309928699962771829661789584665737,
  1152259456303852054442160423724784496652380431233071331812803286203430729592968036482080534978077758211671194694299552493641495819967969662188990693835736036253534871023320022670256183116941066283211306122894318849420365072821754687029425495490120446643161665740024239151263195031727996376424173777407039123550238986508856671980844676414695828297969175752764669555226764536868928956350409405001087875812464,
  1026739865407335362372830196351417036189272683611534094266165663628443686177316383910769964823081071497404183246356430634353974096582082137260928477765518828195624873853183549045635508756775957229447514788196369491696406650944676165649753076032706733312915119885386016694302199102543631665305025603368701011645268985386029013226922946405300031819314367586,
  12959279034427686383068859472331293706176966132750897997318259161839378657392034788190748891160809786488978558259003418373796111119028911983434536341901372235542089542616377519231608920792602062210273604089264391286463144787491765018847344416247352548309443871237560351618445119370680372153915260528400084360327624033101155418,
  9749477949247650617062671833931305432936705092588552712864458828156250618506224022428701054524931452706120919627053734941379338536602875341681352801329494349383709133452523644623116016585042965609206972694848640340963680581427235492480233122849915755223380310556244665494824159422718151760,
  2064532261091365614338537248839515727860826855861080472643870849843680872716053508743281087069223895903016971033816971630695985776991012940919527191402106154354334894524849448470029163781284055776494491924908597829781515901436458175221843826483284922391768526524032074,
  373428346620139168687880390937803721997522034034848134949391454088503642475317571066574770524828101640887852522199151009307948682008393345491290288472185037844062625749904467810069099795305139440424211513732798316081700299469735246050661944387,
  22601764734587983239933104533411192254734733296913042801139182142417493042039189004495969536227390668813590114772440367819311362854695826110915146089212032874247584264497591045124975077497126482373098460111814211316585533,
  1168483850270492962098744165289368035165603941966181742723583316663307330879350130403164370528763561893693268840920975100958816411386936746891398754650939258557926714724836417687521665498421933110,
  14748339640725845287447849810204815888595406365841720510251885238520429663081973458837089687529689270409704294714180051962924865946887188979562108709614742259381083182,
  661338422076478442543718849958551262129628702103714866458390665816384624734426779744206048334633417947636772992602578357282,
  105357289073113741007299311827215951060409314627046878106414584850,
  8727648897471492
]
def atlas26Chunk_58 : List Nat := [
  573045401992812836470965326581521107208137250404788651350825283103042457243251512394124422912455884801491683253120446203627962780647553536452551708037791609363532132553632215859701898791397491126595536954694411527717258590252839387860474006557624298622401902138936588659973478973564856735890679435160814926876056824704215788441895879989363028255739810590290619840571064018959564013625264710017561527192874458708993837460750003590453236444763897537345982075421041740479774457170421802529197192,
  8641067255518244479911438574828403842032242560920422297219834620787706433275137728001141540772908323366337799566385317624996712447774251638699033257570333709171060576431613287350625794114018170131885532335043730573761700283320909188054483548439803256293997460858206313622039046350871967707386463139157884715310421817066408857640726193667716320807839551635225763086444432453352799239391472777794340591252592,
  1026739865407335362372830435114830345651630071691927553337930886724312483280125757278127853315482509955877005131371075960652360722634040562961531809306505802265679096447326631243502389608403364412765104102016325015154593151191334080603935779081110563793469275752347103106124014247875832193192809877650152858309181701288710479069660749950445125863035436130,
  12959279034427686383068859472331293706176966132750897997318259161839378657392034788190748891160809786488978558259003582552384386515333201212383518049574000848770454672768887113205028303058017031573856904710176873795041161489473007882256044917674691167976018253189034782729354938170242093161783388610141825217192712361576762458,
  9749477949247650617062671833931305432936705092588552712864458828132670032985152853587294090872381579556185376334156219889333392150661120897212925719332231324858363348599828658098823047580471002654031868595094525613591179989459927944905950201115743568195387055273687848766191774324817398864,
  2064532260385512370807443190215814219611823300572323561688734803167612650930483923095701689542281971947900137805815300306641700904583025093635075826411278934921285289968799513359981357763826361973050419776645115308058583874223524999470343263654183273318877823793892426,
  106733816236323434654755359482771475417462878559117956293110494316578733417435395633343308159012814131944502891691171318389107068777368719480654180215696790027789327902284176816524490596996760780042755391517206161989743809205390747201663194179,
  22601764734587983239933098693486157149599815323141832191325593047387657883557068591042206316979401306167577536432767827924242256420512239598914339464439103895476692432728692155949662336504173769589971544676015965211954237,
  1168483849870994183963338121340850299856238362084039106348702384432149365832079354609473708312219586882635044888522492836616962751648337272741100584306000419548854870011640865294996949434686780470,
  457104062879972610124575012994417863931258890427455428564236961975902483099524573811514419550390820443664783722215939036052446602251892073527434947398059415385818653742,
  661338422076478442543718849958551262129628702103714866458390665816384624734426779744206048334633417947636772992602603531298,
  6279783789701088726955607811357491922899889225945768266768,
  103116979203
]
def atlas26Chunk_59 : List Nat := [
  3287191183727900835700412276096145780050127978565952893077939720300590842153329772496090153830066116945858380072044075144956132541133421494662898526398868850222983598085057258238220836814408073697646189296008466761001928063268592909371317259191563070220564006276561430398649434738318680556011166550732071963222471520807966910435215303113434269347727171624007357142385900739559179584050119331035385675819421295720322875216966082948072941630554712599707843511104807055709737064238869457566855,
  1344017551906241849065370630888972891487340845192132376532372304227490889853509786804445547340567788339029607025465583748797534043245029656161736281579484338196033484391200438241237091626943348485238474516581112657949965916275785418170867987822357730830510356577764947397277316204678268865941743203102815308974717385083280317437864789265320883311594702328006351913526976268535182244362410540571022465514608,
  1026739865407335362372829639262646035224878170148969668133772185610619406950064624451490195194106945742154035051239251366252332320066645128258882544745137910421772589570733211495864252991768776435529883111041261785014122017730411723974373333061310158635294384862910128600725756009598107238210501228433224026143980538025774924876663466797004463054661442658,
  772433223392229460660747537604275380822785440962936522149982529157172568839587413421795888730399205658551518519651588117572549171002923842835328316192616579187855723677386014812932923746422785713340078679963513790537615233955020234989489388920237653731479236259015419302079232180690785170142091038530485975459318205528,
  34110383750694083865097240403055213231528681983714943849843133835972138287271340429827577928593730609752515525727483673692330793473917053220133425607168537085622161146245526257324595768512842674583345227292940917964487131626714479447095031675572917355072314494161866438585076249463021909072,
  2064532260385512370807443243559929708650597699224881110572200998976940431921723748502836239769968328609178490094623182353035060587055229101822469697193674163159123209351134756886307865401190187659845187014908759945624605751049055870766266688239769351340729395415354442,
  26058060604571151038758627299844341226797202025478664742110069415323446978638021597134861688906177759494462542526364566926866878031302843079329058263701783757992348609363534501350469571441192402091793476191321615095643148253268349038890050,
  22601764734587983239933114461281976200713490347222338858569813605451618858495918425408488898460133562169803104496341339333754712951384770264303440826797404009249757101319423346625017734449309186895942184049649804043875389,
  44391551107982098607033484875156846457811398348593864551209137175882784471692788818836337834432038918003128351035415094761025528811999852336700027132380154529514845613380957435682114658061640535094,
  744575656083810396573020843784892543452972703211042080469813792625056409611884214625787710143736941178814623531201788253478670866246517943391965468810824010982376877102,
  2313816953434719508140923292427443845568236912921510831218531214320758665302547548834195323751263019323908935992195602723874,
  21971005632626924747706661442603194042122773554262051916816,
  103150539779
]
def atlas26Chunk_60 : List Nat := [
  46642143372256922127702459202734852860471328720379078850018668408365391936723840818469182780257512095813279564331401625276110550716191909313186521746783234606611577720492248202593060001331912436092325580428927137484320634534115894083533369657104593620239886883242785541678564075290741880973248947570790923971548750172449280523257348465293231674676579194151374061062644638555909776783061658187400409426480897298195040129187784191165435884757483692873184704517172924562716803509292058516615,
  93786374650358220100951609561633492130843826592840190418446778477197924824883949481211023901405449288380369097437218518628280209840175677255379518872647881433124901873232950188272567161492417524796120592729079222817456626996554325869457986941033400121978957602279154371031720838000874586644547487731395496488831982322266062648729818012665426627288204295225470788151337556665763757620596212264478577775,
  1026739865758372581876058978499857509296739186134460353051250698533249872364835168509106637011158456686443715125118611648390591005552829490276440326201252334887520451608462867799973500570754892974151667024253060713951228931597837578404115697408981727306503126392217672794030845238970876704736375716880166038190511792571172885763359934629906872466101242978,
  17375152864158832367067036036416804810496179071394555539339728341693615794543009951486174186409122199649329674971053536340809062423649130125347355612730948846074301372305677393986023444014893316010848380906466514089058811582920626773022832942487823716998405888826354713828709636792968888921561637238528772742886428488792,
  9749477949247650617062667551452985200544430718207444940699705168210883387866229025167409918579150895159426256393042472770359483156131666505937542918515527612820938408920331085885360949417675781478178098970837767352559249492490646816906710744135736599455052042564183106579904535568071003216,
  52633166049606815182983366904143156834712388614271590476568663446304587014843198103488391024859126766758258399767580083205319497750933740020004499631343751879838953126699700014258064586110370602335487595008662716976573295269087054178362451898848652879860992884086934602,
  26058060604571151038758618547634514519546102643469673288603923779932673635146463521542364947804915299735336800029247328586937734212297921009779902683499622600003925721072239878152199003058445300210894039593302934462352985021744707935407170,
  5518008968405269345686792956401072488880773766639307951947977936647165878822914158969844059124325734471276272948016292020545397167197499960387924846940263389102643919147371156851200668433915183217784768706220526668860,
  1168483850270492962098744165282106817745617841332773050859277549222542025464003799661545276507224843126979308448991437237932058365866779510346592752084181058834321329127175974164118134232776334390,
  560300147059321086181533078609847151579005780542197256124004160864641636375850396561184969925439662450320673828484970784213882444995539583106470630751414582776426411054,
  20166000230133341306914894110062663866876556133506708401492819588884621907098434348886541159044074899367142740822702065454114,
  6279783789701088726955610082829201429335678276382731889680,
  103175713795
]
def atlas26Chunk_61 : List Nat := [
  11387242034242412628833600259647200645227233841821091166330500406991179355596138073828634314139639174030280382267759622538360912604170049338477034834385961267392304781346150643810588310229882012296252528364346316522617530644014942418147906232861398213057760028559315926634145798138949572691136389180000007845206550977675328623381554449473457823202812347947204749684159257074649967665444988355376155462825590648258237290770019945632616525269353042068188418571920299259933772319505865862,
  7031763615632750539244439897022486279873809295386847107271456396826874197837809374478658335471072089079714887412988162289768039666744117355356457682352530838645135464912522796192112724559416882702222210536480025493456901108751451926043442124460392463986920991777702303230475541458763959045545224602843850086876232764833769769829721814166141652036896465978783908515117184145107611618755914588821778097263,
  1026739865758372581876058978499857604463800094587960886438504826531016981291955140318233941407102356222621518362727081501760745586858059692987608055757910527510917646595160320422992247825267917797201640973482263696253779395724213562423759297588960662296606514532423990642443848596058142868219383149377839552707130318213674621510510558200861312929878860898,
  772433223656320512471569284098669563709222321023097534184151313117134821048197594514793742920769602026848031241772310767217417436530873574302923921555976440216652349629719295242219074895834488421299040875989844127401787177933899602536664156630680522427182867004208746529540706680213086305801770895855455840101422074968,
  9749477949247650617062671833931305432936705092588552712864458828132670032985152853587294090872381579556185376334156219889333392150661120897212925719332231324858363348599828658098823047580471002654031868595094525613591179989459927941771230574421594545713926287782186770859020140288399125584,
  2064532260385512370807444097065777117279431441159370885523347893016026289438061569932821624277985811681078370375151846051336845511308040545748645194107827375181751392053358291997977028771414912154547298774598013699691104713357221132607231154118783770973216418732072010,
  26058060604571151038758632686223504740591523085722157298122679276449757170888951330045083895347520895382623318500397794362332117845411929533732079273934976190473981663185166603332519076626834288719872410740256597573344122624342081453175874,
  5518008968405269345686794097011226963941305404546165731739777592461059119435803974018044917787361689025779927193124177134364153686174350234823115061161351047619902181508351932798206135116094475712999654577517843653692,
  1168483849870994183963337608081960509406932497102515091007514769561204666818588603571719460248775097112309297407975125999169105169226509412215269280345574875106939185970718800579625468192509398070,
  51599842314588075498442605267101624528908202863589558477143447847998889223475028765270234719439590447775580336137867657095926336372427809779483770899070341138935288878,
  661338422302586737992320937739799549798255688246035767865277820514530673057595227388833146541978550449922474313615105188898,
  21971005632626924747706661442603600241198164069664736424976,
  103209278467
]
def atlas26Chunk_62 : List Nat := [
  256145211073694594923635688850709128411082436751558850893268601953919040035289369047371436449412023659924223337241569116659922498408582495188018821172035135855097521227729961806686184136747080374320009058216313525522615810225892533636261495564809456200671218056032457197179313597252968344434588571246516211297549552893445392393111061562262148456952413433003127035636489787054682944087465940925307544276655395752216513411463609699441414684222036136100399004783934269392391105351681838214,
  93786374650358220100951568365779107127146038843747266293222668797671168884648388805893657736387500289227780612306864787059652326697473056522957706022306018044495081269695387511046374428416530678113071935777825075126347473163870389978720412019815862159621668437227885643699704102053160351037396473262067072177710696541815711064961349656927619374959628621263033427312416515945543867983234810811736128623,
  3592242682479509009529939331138458262239536974083396878044262398582462640231083938846450894536367940229183584867955698293192715999734339032895913681065631882453042419605124326432149652880046169942526383616900294244688946604452237039324965801290593446963604757945118195133806138457547169044258113020959737673672108963161625850391978236116601423621972298850,
  17762052783495654108597623340113794314346692628234377083066919247487470175087256837768331386321137494584039379203378165746919985591521222712181128030389568239109864453421530803174878769270829969339733383216096200095525946568098995803065526425414823017679453519900609602949937004223155958919063327926923690817979608161368,
  9749477949247650617062674353035934642766266720397191185365302508485414452642787888973413954567123619899077947331166597632812453364389574448050966192539593862456361784077595294656833484724557571900228453247209638343025359577495636109446629269246254283644470166862251215879998703895217966160,
  2064532261091365614338537248852345188560356681867481859476189680943930049494362611950516040138534985072301370448131526539000186346175278394700910545408517848708579639068519501171297660636668454032080994801154190902072531184416261713855987153029112928554939217390603338,
  26058060613480271497080645770959038609857802997077184164867859060818977478632589199663756732422004528081896539749211065237290364198579124100706392547852390617762296874547263552364577517522333013710073827131339069720381310576979424932017218,
  5518008970291848985500813539883205838504550985446553122218277349601218887627066379411024465106785628214075115938440799667457139645610242045533524932047770572825753743640252325432881252469676338952668031044456938474556,
  3504881175300958994844771637238690382797524963093142072540517409596745378345746800391069266352849553245225125344088502773851520390512200784912323866262336742496579277816389994264026875236802780214,
  12597617752584979369731629064030742708675860074602247866785732132029941320344973346496140072596336953546614605589334482432546584071547653522938644438412838806283309,
  2313816953434719508140923292427443845568236912921510831218531214317623945675853399811713862982781118237789205729055929797666,
  6279783791848115364266084308433600729391401763153540811792,
  103251231747
]
def atlas26Chunk_63 : List Nat := [
  678732516422415532400227064464396089896836702689331950342076648076231079413959865840207625976619634020977542834728429371165646989770797025603707472952175067466037515879840739519006888728611139224139551024672565240786048859037354462787769963908165591645780156005321414564168494352616224517558616165602795295081422515678507052957114890269195940787795662424153468508362603003206884852661855057711861710220866117143840587422127421921481698001251985144799381287859994018082891762820,
  93786374650358220100951536865429087869852437749870472337775819943607157060534583415919407528512822737572469514256012867129921881758537257237590482951565051368096943255039481042907278165653900943697120726841407786234540427963967119257299306582182860557542884362851774940871800589895776393866837204498864187816567494666943199534735686627358478532487227172274538844895458333591920719114941771570134467695,
  51835360965110338174188050979840507617433959430070500055774609342176712669462791784324404593980422466994171425474785065304419130910399512092075339326469793427863330616011938227572225715266801489931370380860655611532967200110083402492464713617769618514503750132747444587685396184874149252770473899097160231083291335064309327751383150011783576447984578071650,
  772433223392229460660747677313097048255972544033912252607571168855275842065877955416348442144222683532381971033091045102417792873626247098326710804085687519491431607419234529034682825209409535859583792298971046523326974680547139033825097716204024119727991815056949873216207953180972033210374787359827678062446159664216,
  9749477949247650617062671833931305432936705092588552712864458828132670032985152853587294090872381579556185376334156219889333392150661120910552670813901085150497583818177060231977954530719808606324773705529836665078011663112480133274715896886407316481112969725678549567994494709357055315024,
  6192589016977513300331632673218367450246082308626070853381585812114735031269446498036478722466431043277071927370895683781488983788099518705005290501611050273325298931206164410878525106678984355873099448064515499919172968226283570605477632705083847918912125521127001162,
  26058060604571151038758627299844341226797202025478664742110069415323446978638021597134861688906177759494462542526387379653836711735711587257131590777308663772607584146674184757892393277290487241287645299264106708541794033202001217895533634,
  5518008970291848985500813539883206082317216556047831566922915440710757940717178260037577289136624009767496197366653602376932149355422797837930105179880642579334011284996508014174740007406176034928823929846553471194172,
  1168483850270492962098744165289368035165603941966180183754676080747838461112026854023574809860610858677398216723263507936144580850227312430901446221527953730296851333658095425701718601654467572790,
  879069545312276201692095092334127549093615202283783784295701220531093655764160478567039206035896879318801710676548132845479436135822600756924173911662683753516,
  1983692445809154583576431796227716914305689122164049462127389813419318656319825923600356285191967113234329483446416450905122,
  21971005632626924747706661442603600356926703341879978626064,
  16784386
]
def atlas26Chunk : Fin 64 → List Nat
  | ⟨0, _⟩ => atlas26Chunk_0
  | ⟨1, _⟩ => atlas26Chunk_1
  | ⟨2, _⟩ => atlas26Chunk_2
  | ⟨3, _⟩ => atlas26Chunk_3
  | ⟨4, _⟩ => atlas26Chunk_4
  | ⟨5, _⟩ => atlas26Chunk_5
  | ⟨6, _⟩ => atlas26Chunk_6
  | ⟨7, _⟩ => atlas26Chunk_7
  | ⟨8, _⟩ => atlas26Chunk_8
  | ⟨9, _⟩ => atlas26Chunk_9
  | ⟨10, _⟩ => atlas26Chunk_10
  | ⟨11, _⟩ => atlas26Chunk_11
  | ⟨12, _⟩ => atlas26Chunk_12
  | ⟨13, _⟩ => atlas26Chunk_13
  | ⟨14, _⟩ => atlas26Chunk_14
  | ⟨15, _⟩ => atlas26Chunk_15
  | ⟨16, _⟩ => atlas26Chunk_16
  | ⟨17, _⟩ => atlas26Chunk_17
  | ⟨18, _⟩ => atlas26Chunk_18
  | ⟨19, _⟩ => atlas26Chunk_19
  | ⟨20, _⟩ => atlas26Chunk_20
  | ⟨21, _⟩ => atlas26Chunk_21
  | ⟨22, _⟩ => atlas26Chunk_22
  | ⟨23, _⟩ => atlas26Chunk_23
  | ⟨24, _⟩ => atlas26Chunk_24
  | ⟨25, _⟩ => atlas26Chunk_25
  | ⟨26, _⟩ => atlas26Chunk_26
  | ⟨27, _⟩ => atlas26Chunk_27
  | ⟨28, _⟩ => atlas26Chunk_28
  | ⟨29, _⟩ => atlas26Chunk_29
  | ⟨30, _⟩ => atlas26Chunk_30
  | ⟨31, _⟩ => atlas26Chunk_31
  | ⟨32, _⟩ => atlas26Chunk_32
  | ⟨33, _⟩ => atlas26Chunk_33
  | ⟨34, _⟩ => atlas26Chunk_34
  | ⟨35, _⟩ => atlas26Chunk_35
  | ⟨36, _⟩ => atlas26Chunk_36
  | ⟨37, _⟩ => atlas26Chunk_37
  | ⟨38, _⟩ => atlas26Chunk_38
  | ⟨39, _⟩ => atlas26Chunk_39
  | ⟨40, _⟩ => atlas26Chunk_40
  | ⟨41, _⟩ => atlas26Chunk_41
  | ⟨42, _⟩ => atlas26Chunk_42
  | ⟨43, _⟩ => atlas26Chunk_43
  | ⟨44, _⟩ => atlas26Chunk_44
  | ⟨45, _⟩ => atlas26Chunk_45
  | ⟨46, _⟩ => atlas26Chunk_46
  | ⟨47, _⟩ => atlas26Chunk_47
  | ⟨48, _⟩ => atlas26Chunk_48
  | ⟨49, _⟩ => atlas26Chunk_49
  | ⟨50, _⟩ => atlas26Chunk_50
  | ⟨51, _⟩ => atlas26Chunk_51
  | ⟨52, _⟩ => atlas26Chunk_52
  | ⟨53, _⟩ => atlas26Chunk_53
  | ⟨54, _⟩ => atlas26Chunk_54
  | ⟨55, _⟩ => atlas26Chunk_55
  | ⟨56, _⟩ => atlas26Chunk_56
  | ⟨57, _⟩ => atlas26Chunk_57
  | ⟨58, _⟩ => atlas26Chunk_58
  | ⟨59, _⟩ => atlas26Chunk_59
  | ⟨60, _⟩ => atlas26Chunk_60
  | ⟨61, _⟩ => atlas26Chunk_61
  | ⟨62, _⟩ => atlas26Chunk_62
  | ⟨63, _⟩ => atlas26Chunk_63
  | ⟨_ + 64, h⟩ => by omega
def W_Atlas26 (w : Word) : Prop := ∃ (c : Fin 64) (v : Nat), v ∈ atlas26Chunk c ∧ w = decWord (unpack72Word v)
def B_Atlas26 (w : Word) : Prop := ∃ (c : Fin 64) (v : Nat), v ∈ atlas26Chunk c ∧ w = invWord (decWord (unpack72Word v))
theorem Atlas26_inv_iff (w : Word) : B_Atlas26 w ↔ W_Atlas26 (invWord w) := by
  constructor
  · rintro ⟨c, v, hm, rfl⟩; rw [invWord_invWord]; exact ⟨c, v, hm, rfl⟩
  · rintro ⟨c, v, hm, hw⟩; exact ⟨c, v, hm, by rw [← hw, invWord_invWord]⟩

def atlas26ObsU : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 2, .neg 4, .pos 1]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 39, .neg 26, .neg 31, .pos 1, .pos 26, .neg 30, .neg 45, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 47, .neg 26, .neg 31, .neg 35, .neg 41, .pos 1, .pos 35, .pos 31, .pos 26, .neg 40, .neg 51, .pos 1, .pos 40, .neg 26, .neg 31, .neg 35, .pos 1, .pos 31, .pos 26, .neg 39, .neg 46, .neg 65, .neg 72, .neg 82, .neg 1, .pos 7, .neg 6, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 39, .neg 26, .neg 31, .pos 1, .pos 26, .neg 30, .neg 45, .neg 1, .neg 1, .neg 1, .neg 1, .pos 2, .neg 7, .pos 1]
  | ⟨_ + 3, h⟩ => by omega
def atlas26ObsV : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 1, .pos 26, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 369, .pos 301, .pos 248, .pos 45, .pos 30, .neg 26, .neg 1, .pos 31, .pos 26, .neg 39, .neg 1, .pos 46, .pos 39, .neg 26, .neg 31, .neg 1, .pos 35, .pos 31, .pos 26, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 51, .pos 40, .neg 26, .neg 31, .neg 35, .neg 1, .pos 41, .pos 35, .pos 31, .pos 26, .neg 47, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 61, .pos 47, .neg 26, .neg 31, .neg 35, .neg 41, .neg 1, .pos 48, .pos 41, .pos 35, .pos 31, .pos 26, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 62, .pos 56, .neg 57, .neg 205]
  | ⟨2, _⟩ => [.pos 71, .pos 64, .pos 59, .pos 45, .pos 30, .neg 26, .neg 1, .pos 31, .pos 26, .neg 39, .neg 1, .pos 46, .pos 39, .neg 26, .neg 31, .neg 1, .pos 35, .pos 31, .pos 26, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def atlas26ObsM1 : Word := [.pos 1]
def atlas26ObsM2 : Word := [.pos 30]
def atlas26ObsM3 : Word := [.neg 26]
def atlas26ObsPre : Word := [.pos 3, .neg 5]
def atlas26ObsTail : Word := [.neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
def atlas26ObsP1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 7, .neg 2]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 26, .neg 31, .neg 35, .pos 1, .pos 31, .pos 26, .neg 39, .neg 46, .pos 1, .pos 39, .neg 26, .neg 31, .pos 1, .pos 26, .neg 30, .neg 45, .neg 59, .neg 64, .neg 71, .neg 1, .pos 7, .neg 2]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 26, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def atlas26ObsQ1 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 31, .pos 26, .neg 38, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨1, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 45, .pos 30, .neg 26, .neg 1, .pos 31, .pos 26, .neg 39, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.pos 1, .pos 1, .pos 1, .pos 45, .pos 30, .neg 26, .neg 1, .pos 31, .pos 26, .neg 39, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 82, .pos 72, .pos 65, .pos 46, .pos 39, .neg 26, .neg 31, .neg 1, .pos 35, .pos 31, .pos 26, .neg 40, .neg 1, .pos 51, .pos 40, .neg 26, .neg 31, .neg 35, .neg 1, .pos 41, .pos 35, .pos 31, .pos 26, .neg 47, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def atlas26ObsP2 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 45]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 26, .neg 31, .neg 35, .pos 1, .pos 31, .pos 26, .neg 39, .neg 46, .pos 1, .pos 39, .neg 26, .neg 31, .pos 1, .pos 26, .neg 30, .neg 45, .neg 59, .neg 64, .neg 71, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 45]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 26, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 45]
  | ⟨_ + 3, h⟩ => by omega
def atlas26ObsQ2 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 26, .neg 1, .pos 31, .pos 26, .neg 39, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 46, .pos 39, .neg 26, .neg 31, .neg 1, .pos 35, .pos 31, .pos 26, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 51, .pos 40, .neg 26, .neg 31, .neg 35, .neg 1, .pos 41, .pos 35, .pos 31, .pos 26, .neg 47, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 61, .pos 47, .neg 26, .neg 31, .neg 35, .neg 41, .neg 1, .pos 48, .pos 41, .pos 35, .pos 31, .pos 26, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 62, .pos 56, .neg 57, .neg 247]
  | ⟨1, _⟩ => [.neg 26, .neg 1, .pos 31, .pos 26, .neg 39, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 26, .neg 1, .pos 31, .pos 26, .neg 39, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 82, .pos 72, .pos 65, .pos 46, .pos 39, .neg 26, .neg 31, .neg 1, .pos 35, .pos 31, .pos 26, .neg 40, .neg 1, .pos 51, .pos 40, .neg 26, .neg 31, .neg 35, .neg 1, .pos 41, .pos 35, .pos 31, .pos 26, .neg 47, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega
def atlas26ObsP3 : Fin 3 → Word
  | ⟨0, _⟩ => [.pos 45, .pos 30]
  | ⟨1, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 40, .neg 26, .neg 31, .neg 35, .pos 1, .pos 31, .pos 26, .neg 39, .neg 46, .pos 1, .pos 39, .neg 26, .neg 31, .pos 1, .pos 26, .neg 30, .neg 45, .neg 59, .neg 64, .neg 71, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 45, .pos 30]
  | ⟨2, _⟩ => [.pos 2, .neg 4, .pos 1, .pos 1, .pos 1, .pos 1, .pos 1, .pos 26, .neg 30, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 45, .pos 30]
  | ⟨_ + 3, h⟩ => by omega
def atlas26ObsQ3 : Fin 3 → Word
  | ⟨0, _⟩ => [.neg 1, .pos 31, .pos 26, .neg 39, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 46, .pos 39, .neg 26, .neg 31, .neg 1, .pos 35, .pos 31, .pos 26, .neg 40, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 51, .pos 40, .neg 26, .neg 31, .neg 35, .neg 1, .pos 41, .pos 35, .pos 31, .pos 26, .neg 47, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 61, .pos 47, .neg 26, .neg 31, .neg 35, .neg 41, .neg 1, .pos 48, .pos 41, .pos 35, .pos 31, .pos 26, .neg 56, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 7, .neg 2, .pos 1, .pos 1, .pos 1, .pos 1, .pos 62, .pos 56, .neg 57, .neg 247]
  | ⟨1, _⟩ => [.neg 1, .pos 31, .pos 26, .neg 39, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨2, _⟩ => [.neg 1, .pos 31, .pos 26, .neg 39, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 6, .neg 7, .pos 1, .pos 82, .pos 72, .pos 65, .pos 46, .pos 39, .neg 26, .neg 31, .neg 1, .pos 35, .pos 31, .pos 26, .neg 40, .neg 1, .pos 51, .pos 40, .neg 26, .neg 31, .neg 35, .neg 1, .pos 41, .pos 35, .pos 31, .pos 26, .neg 47, .neg 1, .neg 1, .neg 1, .neg 1, .neg 1, .pos 4, .neg 2]
  | ⟨_ + 3, h⟩ => by omega

section
set_option maxRecDepth 2000000
set_option maxHeartbeats 80000000
private def checkAtlas26Packed (v : Nat) : Bool := checkJointNfa4Killed m4_12 atlas26Nfa4EntryNat v
private theorem atlas26Chunk_0_ok : atlas26Chunk_0.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_1_ok : atlas26Chunk_1.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_2_ok : atlas26Chunk_2.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_3_ok : atlas26Chunk_3.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_4_ok : atlas26Chunk_4.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_5_ok : atlas26Chunk_5.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_6_ok : atlas26Chunk_6.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_7_ok : atlas26Chunk_7.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_8_ok : atlas26Chunk_8.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_9_ok : atlas26Chunk_9.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_10_ok : atlas26Chunk_10.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_11_ok : atlas26Chunk_11.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_12_ok : atlas26Chunk_12.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_13_ok : atlas26Chunk_13.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_14_ok : atlas26Chunk_14.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_15_ok : atlas26Chunk_15.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_16_ok : atlas26Chunk_16.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_17_ok : atlas26Chunk_17.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_18_ok : atlas26Chunk_18.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_19_ok : atlas26Chunk_19.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_20_ok : atlas26Chunk_20.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_21_ok : atlas26Chunk_21.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_22_ok : atlas26Chunk_22.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_23_ok : atlas26Chunk_23.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_24_ok : atlas26Chunk_24.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_25_ok : atlas26Chunk_25.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_26_ok : atlas26Chunk_26.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_27_ok : atlas26Chunk_27.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_28_ok : atlas26Chunk_28.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_29_ok : atlas26Chunk_29.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_30_ok : atlas26Chunk_30.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_31_ok : atlas26Chunk_31.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_32_ok : atlas26Chunk_32.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_33_ok : atlas26Chunk_33.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_34_ok : atlas26Chunk_34.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_35_ok : atlas26Chunk_35.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_36_ok : atlas26Chunk_36.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_37_ok : atlas26Chunk_37.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_38_ok : atlas26Chunk_38.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_39_ok : atlas26Chunk_39.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_40_ok : atlas26Chunk_40.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_41_ok : atlas26Chunk_41.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_42_ok : atlas26Chunk_42.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_43_ok : atlas26Chunk_43.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_44_ok : atlas26Chunk_44.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_45_ok : atlas26Chunk_45.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_46_ok : atlas26Chunk_46.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_47_ok : atlas26Chunk_47.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_48_ok : atlas26Chunk_48.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_49_ok : atlas26Chunk_49.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_50_ok : atlas26Chunk_50.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_51_ok : atlas26Chunk_51.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_52_ok : atlas26Chunk_52.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_53_ok : atlas26Chunk_53.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_54_ok : atlas26Chunk_54.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_55_ok : atlas26Chunk_55.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_56_ok : atlas26Chunk_56.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_57_ok : atlas26Chunk_57.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_58_ok : atlas26Chunk_58.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_59_ok : atlas26Chunk_59.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_60_ok : atlas26Chunk_60.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_61_ok : atlas26Chunk_61.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_62_ok : atlas26Chunk_62.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_63_ok : atlas26Chunk_63.all checkAtlas26Packed = true := Eq.refl true
private theorem atlas26Chunk_all_ok : ∀ c : Fin 64, (atlas26Chunk c).all checkAtlas26Packed = true
  | ⟨n, hn⟩ => by
    match n, hn with
    | 0, _ => exact atlas26Chunk_0_ok
    | 1, _ => exact atlas26Chunk_1_ok
    | 2, _ => exact atlas26Chunk_2_ok
    | 3, _ => exact atlas26Chunk_3_ok
    | 4, _ => exact atlas26Chunk_4_ok
    | 5, _ => exact atlas26Chunk_5_ok
    | 6, _ => exact atlas26Chunk_6_ok
    | 7, _ => exact atlas26Chunk_7_ok
    | 8, _ => exact atlas26Chunk_8_ok
    | 9, _ => exact atlas26Chunk_9_ok
    | 10, _ => exact atlas26Chunk_10_ok
    | 11, _ => exact atlas26Chunk_11_ok
    | 12, _ => exact atlas26Chunk_12_ok
    | 13, _ => exact atlas26Chunk_13_ok
    | 14, _ => exact atlas26Chunk_14_ok
    | 15, _ => exact atlas26Chunk_15_ok
    | 16, _ => exact atlas26Chunk_16_ok
    | 17, _ => exact atlas26Chunk_17_ok
    | 18, _ => exact atlas26Chunk_18_ok
    | 19, _ => exact atlas26Chunk_19_ok
    | 20, _ => exact atlas26Chunk_20_ok
    | 21, _ => exact atlas26Chunk_21_ok
    | 22, _ => exact atlas26Chunk_22_ok
    | 23, _ => exact atlas26Chunk_23_ok
    | 24, _ => exact atlas26Chunk_24_ok
    | 25, _ => exact atlas26Chunk_25_ok
    | 26, _ => exact atlas26Chunk_26_ok
    | 27, _ => exact atlas26Chunk_27_ok
    | 28, _ => exact atlas26Chunk_28_ok
    | 29, _ => exact atlas26Chunk_29_ok
    | 30, _ => exact atlas26Chunk_30_ok
    | 31, _ => exact atlas26Chunk_31_ok
    | 32, _ => exact atlas26Chunk_32_ok
    | 33, _ => exact atlas26Chunk_33_ok
    | 34, _ => exact atlas26Chunk_34_ok
    | 35, _ => exact atlas26Chunk_35_ok
    | 36, _ => exact atlas26Chunk_36_ok
    | 37, _ => exact atlas26Chunk_37_ok
    | 38, _ => exact atlas26Chunk_38_ok
    | 39, _ => exact atlas26Chunk_39_ok
    | 40, _ => exact atlas26Chunk_40_ok
    | 41, _ => exact atlas26Chunk_41_ok
    | 42, _ => exact atlas26Chunk_42_ok
    | 43, _ => exact atlas26Chunk_43_ok
    | 44, _ => exact atlas26Chunk_44_ok
    | 45, _ => exact atlas26Chunk_45_ok
    | 46, _ => exact atlas26Chunk_46_ok
    | 47, _ => exact atlas26Chunk_47_ok
    | 48, _ => exact atlas26Chunk_48_ok
    | 49, _ => exact atlas26Chunk_49_ok
    | 50, _ => exact atlas26Chunk_50_ok
    | 51, _ => exact atlas26Chunk_51_ok
    | 52, _ => exact atlas26Chunk_52_ok
    | 53, _ => exact atlas26Chunk_53_ok
    | 54, _ => exact atlas26Chunk_54_ok
    | 55, _ => exact atlas26Chunk_55_ok
    | 56, _ => exact atlas26Chunk_56_ok
    | 57, _ => exact atlas26Chunk_57_ok
    | 58, _ => exact atlas26Chunk_58_ok
    | 59, _ => exact atlas26Chunk_59_ok
    | 60, _ => exact atlas26Chunk_60_ok
    | 61, _ => exact atlas26Chunk_61_ok
    | 62, _ => exact atlas26Chunk_62_ok
    | 63, _ => exact atlas26Chunk_63_ok
    | _ + 64, h => omega

private theorem atlas26_obs_diag : ∀ i : Fin 3, W_Atlas26 (atlas26ObsU i ++ atlas26ObsV i)
  | ⟨0, _⟩ => ⟨⟨58, by decide⟩, atlas26Chunk_58[11]'(by decide), List.getElem_mem (l := atlas26Chunk_58) (n := 11) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨42, by decide⟩, atlas26Chunk_42[2]'(by decide), List.getElem_mem (l := atlas26Chunk_42) (n := 2) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨57, by decide⟩, atlas26Chunk_57[4]'(by decide), List.getElem_mem (l := atlas26Chunk_57) (n := 4) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas26_obs_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas26 (atlas26ObsU i ++ atlas26ObsV j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨29, by decide⟩, atlas26Chunk_29[4]'(by decide), List.getElem_mem (l := atlas26Chunk_29) (n := 4) (by decide), by rfl⟩
  · exact ⟨⟨13, by decide⟩, atlas26Chunk_13[11]'(by decide), List.getElem_mem (l := atlas26Chunk_13) (n := 11) (by decide), by rfl⟩
  · exact ⟨⟨42, by decide⟩, atlas26Chunk_42[9]'(by decide), List.getElem_mem (l := atlas26Chunk_42) (n := 9) (by decide), by rfl⟩
private theorem atlas26_obs_ann : ∀ i : Fin 3, B_Atlas26 (atlas26ObsU i ++ ((List.replicate (3 + 1) atlas26ObsM1 ++ [atlas26ObsM2, atlas26ObsM3]).flatten ++ atlas26ObsTail))
  | ⟨0, _⟩ => ⟨⟨58, by decide⟩, atlas26Chunk_58[11]'(by decide), List.getElem_mem (l := atlas26Chunk_58) (n := 11) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨53, by decide⟩, atlas26Chunk_53[10]'(by decide), List.getElem_mem (l := atlas26Chunk_53) (n := 10) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, atlas26Chunk_2[7]'(by decide), List.getElem_mem (l := atlas26Chunk_2) (n := 7) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas26_obs_pre : W_Atlas26 (atlas26ObsPre ++ atlas26ObsTail) :=
  ⟨⟨28, by decide⟩, atlas26Chunk_28[12]'(by decide), List.getElem_mem (l := atlas26Chunk_28) (n := 12) (by decide), by rfl⟩
private theorem atlas26_obs_p1_diag : ∀ i : Fin 3, W_Atlas26 ((atlas26ObsP1 i ++ atlas26ObsM1) ++ atlas26ObsQ1 i)
  | ⟨0, _⟩ => ⟨⟨59, by decide⟩, atlas26Chunk_59[11]'(by decide), List.getElem_mem (l := atlas26Chunk_59) (n := 11) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨42, by decide⟩, atlas26Chunk_42[9]'(by decide), List.getElem_mem (l := atlas26Chunk_42) (n := 9) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, atlas26Chunk_2[7]'(by decide), List.getElem_mem (l := atlas26Chunk_2) (n := 7) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas26_obs_p1_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas26 ((atlas26ObsP1 i ++ atlas26ObsM1) ++ atlas26ObsQ1 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨52, by decide⟩, atlas26Chunk_52[11]'(by decide), List.getElem_mem (l := atlas26Chunk_52) (n := 11) (by decide), by rfl⟩
  · exact ⟨⟨13, by decide⟩, atlas26Chunk_13[9]'(by decide), List.getElem_mem (l := atlas26Chunk_13) (n := 9) (by decide), by rfl⟩
  · exact ⟨⟨57, by decide⟩, atlas26Chunk_57[4]'(by decide), List.getElem_mem (l := atlas26Chunk_57) (n := 4) (by decide), by rfl⟩
private theorem atlas26_obs_p2_diag : ∀ i : Fin 3, W_Atlas26 ((atlas26ObsP2 i ++ atlas26ObsM2) ++ atlas26ObsQ2 i)
  | ⟨0, _⟩ => ⟨⟨60, by decide⟩, atlas26Chunk_60[3]'(by decide), List.getElem_mem (l := atlas26Chunk_60) (n := 3) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨42, by decide⟩, atlas26Chunk_42[9]'(by decide), List.getElem_mem (l := atlas26Chunk_42) (n := 9) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, atlas26Chunk_2[7]'(by decide), List.getElem_mem (l := atlas26Chunk_2) (n := 7) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas26_obs_p2_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas26 ((atlas26ObsP2 i ++ atlas26ObsM2) ++ atlas26ObsQ2 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨8, by decide⟩, atlas26Chunk_8[12]'(by decide), List.getElem_mem (l := atlas26Chunk_8) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨55, by decide⟩, atlas26Chunk_55[9]'(by decide), List.getElem_mem (l := atlas26Chunk_55) (n := 9) (by decide), by rfl⟩
  · exact ⟨⟨57, by decide⟩, atlas26Chunk_57[4]'(by decide), List.getElem_mem (l := atlas26Chunk_57) (n := 4) (by decide), by rfl⟩
private theorem atlas26_obs_p3_diag : ∀ i : Fin 3, W_Atlas26 ((atlas26ObsP3 i ++ atlas26ObsM3) ++ atlas26ObsQ3 i)
  | ⟨0, _⟩ => ⟨⟨60, by decide⟩, atlas26Chunk_60[3]'(by decide), List.getElem_mem (l := atlas26Chunk_60) (n := 3) (by decide), by rfl⟩
  | ⟨1, _⟩ => ⟨⟨42, by decide⟩, atlas26Chunk_42[9]'(by decide), List.getElem_mem (l := atlas26Chunk_42) (n := 9) (by decide), by rfl⟩
  | ⟨2, _⟩ => ⟨⟨2, by decide⟩, atlas26Chunk_2[7]'(by decide), List.getElem_mem (l := atlas26Chunk_2) (n := 7) (by decide), by rfl⟩
  | ⟨_ + 3, h⟩ => by omega
private theorem atlas26_obs_p3_upper : ∀ i j : Fin 3, i.val < j.val → B_Atlas26 ((atlas26ObsP3 i ++ atlas26ObsM3) ++ atlas26ObsQ3 j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij
  have hc : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨8, by decide⟩, atlas26Chunk_8[12]'(by decide), List.getElem_mem (l := atlas26Chunk_8) (n := 12) (by decide), by rfl⟩
  · exact ⟨⟨55, by decide⟩, atlas26Chunk_55[9]'(by decide), List.getElem_mem (l := atlas26Chunk_55) (n := 9) (by decide), by rfl⟩
  · exact ⟨⟨57, by decide⟩, atlas26Chunk_57[4]'(by decide), List.getElem_mem (l := atlas26Chunk_57) (n := 4) (by decide), by rfl⟩
end

/-- Concrete `EmThreeFactorObsSchema 3` (`1^4`, standalone active `e3`) instantiation on `ZeroC_k5_d6_e3(3435)`! -/
def atlas26ObsE3Schema : EmThreeFactorObsSchema 3 W_Atlas26 B_Atlas26 where
  u := atlas26ObsU; v := atlas26ObsV; hdiag := atlas26_obs_diag; hupper := atlas26_obs_upper
  m1 := atlas26ObsM1; m2 := atlas26ObsM2; m3 := atlas26ObsM3; pre := atlas26ObsPre; tail := atlas26ObsTail
  hann := atlas26_obs_ann; hpre := atlas26_obs_pre
  p1 := atlas26ObsP1; q1 := atlas26ObsQ1; hdiag1 := atlas26_obs_p1_diag; hupper1 := atlas26_obs_p1_upper
  p2 := atlas26ObsP2; q2 := atlas26ObsQ2; hdiag2 := atlas26_obs_p2_diag; hupper2 := atlas26_obs_p2_upper
  p3 := atlas26ObsP3; q3 := atlas26ObsQ3; hdiag3 := atlas26_obs_p3_diag; hupper3 := atlas26_obs_p3_upper

theorem atlas26NFA4_certifies : NFAPromiseCertifies atlas26NFA4 W_Atlas26 B_Atlas26 := by
  constructor
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_12 atlas26Nfa4EntryNat atlas26Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas26Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact (evalNfa4Nat_iff m4_12 atlas26Nfa4OpNat (unpack72Word v) hpd.1).mp hc.2.1
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_12 atlas26Nfa4EntryNat atlas26Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas26Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    intro hacc
    rw [← decWord_invWordNat hpd.1] at hacc
    have ht := (evalNfa4Nat_iff m4_12 (fun k => (atlas26Nfa4EntryNat k).nfaOp) (invWordNat (unpack72Word v)) (invWordNat_ge_one hpd.1)).mpr hacc
    rw [hc.2.2] at ht; cases ht

/-- Concrete `ActiveEmSideBSchema 3` instantiation for `ZeroC_k5_d6_e3(3435)`! -/
def atlas26SideBSchema : ActiveEmSideBSchema 3 W_Atlas26 B_Atlas26 where
  obs := atlas26ObsE3Schema
  A4 := atlas26NFA4
  hA4 := atlas26NFA4_certifies

/-- `[机证]` 26TH ATLAS FAMILY `ZeroC_k5_d6_e3(3435)` (`34`c / `41` AST, `1,664` UNFILTERED WORDS):
    Direct instantiation of `theorem_general_em_3factor_obs_forces_rK_ge_4_every_field` at `m = 3` (`1^4`)
    proves `4 <= r_K` over EVERY `[FieldK K]` (char 0 AND every finite characteristic)! -/
theorem theorem_Atlas26_ZeroCK5D6E3_rK_ge_4_every_field (K : Type) [FieldK K] :
    utZeroCK5D6E3.isClosed 0 = true ∧
    utZeroCK5D6E3.astSize = 41 ∧
    (∀ w, B_Atlas26 w ↔ W_Atlas26 (invWord w)) ∧
    (∀ w, W_Atlas26 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas26 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas26 B_Atlas26) := by
  refine ⟨utZeroCK5D6E3_isClosed, utZeroCK5D6E3_astSize, Atlas26_inv_iff, ?_, ?_,
    theorem_general_em_3factor_obs_forces_rK_ge_4_every_field K 3 W_Atlas26 B_Atlas26 atlas26ObsE3Schema⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_12 atlas26Nfa4EntryNat atlas26Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas26Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.1, hpd.2.2.1⟩
  · rintro w ⟨c, v, hmem, rfl⟩
    have hc := checkJointNfa4Killed_sound m4_12 atlas26Nfa4EntryNat atlas26Nfa4EntryNat_invKill_sound
      (List.all_eq_true.mp (atlas26Chunk_all_ok c) v hmem)
    have hpd := pd_of_checkPdNatWord hc.1
    exact ⟨hpd.2.2.2.1, hpd.2.2.2.2⟩

/-- `[机证]` 26TH ATLAS FAMILY CROWN JEWEL (`ZeroC_k5_d6_e3(3435)`, `34`c / `41` AST, `1,664` UNFILTERED WORDS):
    Direct instantiation of `theorem_universal_dormant_vs_active_em_dichotomy` at `m = 3` proves
    EXACT Side-B `4 = r_K = r_+ = r_NFA` over EVERY `[OrderedFieldK K]`! -/
theorem theorem_Atlas26_ZeroCK5D6E3_exact_rK_rplus_rNFA_4 (K : Type) [OrderedFieldK K] :
    utZeroCK5D6E3.isClosed 0 = true ∧
    utZeroCK5D6E3.astSize = 41 ∧
    (∀ w, B_Atlas26 w ↔ W_Atlas26 (invWord w)) ∧
    (∀ w, W_Atlas26 w → ValidWord w ∧ inPd w) ∧
    (∀ w, B_Atlas26 w → ValidWord w ∧ ¬ inPd w) ∧
    (∀ r < 4, ∀ rep : LinearRep K r, ¬ SignedPromiseCertifies rep W_Atlas26 B_Atlas26) ∧
    SignedPromiseCertifies (nfaToNonNeg K atlas26NFA4).rep W_Atlas26 B_Atlas26 ∧
    (∀ r < 4, ∀ nn : NonNegLinearRep K r, ¬ NonNegPromiseCertifies nn W_Atlas26 B_Atlas26) ∧
    NonNegPromiseCertifies (nfaToNonNeg K atlas26NFA4) W_Atlas26 B_Atlas26 ∧
    (∀ r < 4, ∀ A : PromiseSafeNFA r, ¬ NFAPromiseCertifies A W_Atlas26 B_Atlas26) ∧
    NFAPromiseCertifies atlas26NFA4 W_Atlas26 B_Atlas26 := by
  have hbase := theorem_Atlas26_ZeroCK5D6E3_rK_ge_4_every_field K
  have hdich := (theorem_universal_dormant_vs_active_em_dichotomy K).2 3 W_Atlas26 B_Atlas26 atlas26SideBSchema
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    hdich.1, hdich.2.1, hdich.2.2.1, hdich.2.2.2.1, hdich.2.2.2.2.1, hdich.2.2.2.2.2⟩

end Track66EAtlas26SideB
