/-
  OrderCutsAutomataEquiv.lean

  Standalone `Init`-only (`0` imports) Lean 4.24.0 formalization of:
  - Part 1: Abstract ordered monoid action on `(X, ≤, o)`, Dedekind downward-closed
            cut completion `Cut O`, `SafeNFA`, `GreedyCutChain`, `NonNegMatrixRep`.
  - Part 2: Exact 3-way equivalence theorem (`OrderCuts/Automata.md §二`) and
            exact equality of all minimum certificate sizes.
  - Part 3: Concrete timestamped stack semantics (`ValidStack`, `stepPos`, `stepNeg`),
            pointwise generator monotonicity `X_1 ≥ X_2 ≥ ... ≥ X_d`, and exact
            soundness + greedy optimality of the `k = 1` blind cut automaton.
  - Part 4: Upper-triangular Hankel matrix rank lower bound over any field
            (`FieldLike K`, `OrderCuts/Tower.md §1, §3`).
-/

namespace S8S10.OrderCutsAutomataEquiv

-- ============================================================================
-- Section 0: Lightweight `Fin` sums, `List` helpers, and algebraic structures
-- ============================================================================

section Helpers

def finSum {α : Type u} (zero : α) (add : α → α → α) : ∀ {n : Nat}, (Fin n → α) → α
  | 0, _ => zero
  | _ + 1, f => add (finSum zero add (fun i => f i.castSucc)) (f (Fin.last _))

theorem finSum_zero {α : Type u} (zero : α) (add : α → α → α) (f : Fin 0 → α) :
    finSum zero add f = zero := rfl

theorem finSum_succ {α : Type u} (zero : α) (add : α → α → α) {n : Nat}
    (f : Fin (n + 1) → α) :
    finSum zero add f = add (finSum zero add (fun i => f i.castSucc)) (f (Fin.last n)) := rfl

theorem finSum_congr {α : Type u} (zero : α) (add : α → α → α) {n : Nat}
    {f g : Fin n → α} (h : ∀ i, f i = g i) :
    finSum zero add f = finSum zero add g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

/-- Strictly increasing insertion of an index skip: skips `p : Fin (n + 1)`. -/
def skipIdx {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < p.val then ⟨i.val, Nat.lt_trans h p.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipIdx_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : skipIdx p i ≠ p := by
  unfold skipIdx
  split
  · next h =>
    intro heq
    have : i.val = p.val := congrArg Fin.val heq
    omega
  · next h =>
    intro heq
    have : i.val + 1 = p.val := congrArg Fin.val heq
    omega

theorem skipIdx_inj {n : Nat} (p : Fin (n + 1)) {i j : Fin n}
    (h : skipIdx p i = skipIdx p j) : i = j := by
  apply Fin.ext
  have hv : (skipIdx p i).val = (skipIdx p j).val := congrArg Fin.val h
  dsimp only [skipIdx] at hv
  split at hv <;> split at hv <;> dsimp only at hv <;> omega

theorem exists_skipIdx_of_ne {n : Nat} (p j : Fin (n + 1)) (h : j ≠ p) :
    ∃ i : Fin n, skipIdx p i = j := by
  have hne : j.val ≠ p.val := fun hv => h (Fin.ext hv)
  by_cases hlt : j.val < p.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp [skipIdx, hlt]
  · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have hge : ¬ (j.val - 1 < p.val) := by omega
    simp [skipIdx, hge]
    omega

/-- All elements of `Fin n` as a list `[0, 1, ..., n-1]`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [Fin.last n]

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    simp only [finList, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases h : i.val < m
    · left
      refine ⟨⟨i.val, h⟩, ih ⟨i.val, h⟩, ?_⟩
      apply Fin.ext; rfl
    · right
      apply Fin.ext
      have := i.isLt
      simp [Fin.last]
      omega

theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finList, ih]

/-- List without duplicates. -/
inductive NoDup {α : Type u} : List α → Prop where
  | nil : NoDup []
  | cons {a : α} {l : List α} : a ∉ l → NoDup l → NoDup (a :: l)

/-- Pairwise sorted relation along a list. -/
inductive PairwiseRel {α : Type u} (R : α → α → Prop) : List α → Prop where
  | nil : PairwiseRel R []
  | cons {a : α} {l : List α} : (∀ b ∈ l, R a b) → PairwiseRel R l → PairwiseRel R (a :: l)

theorem pairwiseRel_get {α : Type u} {R : α → α → Prop} {l : List α}
    (hp : PairwiseRel R l) :
    ∀ (i j : Fin l.length), i.val < j.val → R (l.get i) (l.get j) := by
  induction hp with
  | nil =>
    intro i; exact i.elim0
  | @cons a tail ha htail ih =>
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        simp only [List.get_eq_getElem]
        exact ha _ (List.getElem_mem j'.isLt)
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        simp only [List.get_eq_getElem]
        have hij' : i'.val < j'.val := Nat.lt_of_succ_lt_succ hij
        exact ih i' j' hij'

/-- Insert `x` into a strictly sorted list (deduplicating equal elements). -/
noncomputable def insertSortedDedup {α : Type u} (le : α → α → Prop)
    (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    open Classical in
    if le x y then
      if le y x then y :: ys
      else x :: y :: ys
    else y :: insertSortedDedup le x ys

noncomputable def sortDedup {α : Type u} (le : α → α → Prop) : List α → List α
  | [] => []
  | x :: xs => insertSortedDedup le x (sortDedup le xs)

theorem insertSortedDedup_length_le {α : Type u} (le : α → α → Prop) (x : α) (l : List α) :
    (insertSortedDedup le x l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [insertSortedDedup]
  | cons y ys ih =>
    simp only [insertSortedDedup]
    split
    · split
      · simp
      · simp
    · simp only [List.length_cons]
      omega

theorem sortDedup_length_le {α : Type u} (le : α → α → Prop) (l : List α) :
    (sortDedup le l).length ≤ l.length := by
  induction l with
  | nil => simp [sortDedup]
  | cons x xs ih =>
    simp only [sortDedup, List.length_cons]
    exact Nat.le_trans (insertSortedDedup_length_le le x (sortDedup le xs)) (Nat.succ_le_succ ih)

theorem mem_insertSortedDedup {α : Type u} {le : α → α → Prop}
    (antisymm : ∀ {a b}, le a b → le b a → a = b)
    (x z : α) (l : List α) :
    z ∈ insertSortedDedup le x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil =>
    simp [insertSortedDedup]
  | cons y ys ih =>
    simp only [insertSortedDedup]
    split
    · next hxy =>
      split
      · next hyx =>
        have heq : x = y := antisymm hxy hyx
        subst heq
        simp only [List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · intro h; cases h with
          | inl hzx => exact Or.inl hzx
          | inr h => exact h
      · simp only [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_sortDedup {α : Type u} {le : α → α → Prop}
    (antisymm : ∀ {a b}, le a b → le b a → a = b)
    (z : α) (l : List α) :
    z ∈ sortDedup le l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortDedup]
  | cons x xs ih =>
    simp only [sortDedup, mem_insertSortedDedup antisymm, List.mem_cons, ih]

theorem pairwise_insertSortedDedup {α : Type u} (le : α → α → Prop)
    (trans : ∀ {a b c}, le a b → le b c → le a c)
    (antisymm : ∀ {a b}, le a b → le b a → a = b)
    (total : ∀ a b, le a b ∨ le b a)
    (x : α) {l : List α}
    (hp : PairwiseRel (fun a b => le a b ∧ a ≠ b) l) :
    PairwiseRel (fun a b => le a b ∧ a ≠ b) (insertSortedDedup le x l) := by
  induction hp with
  | nil =>
    simp only [insertSortedDedup]
    exact PairwiseRel.cons (fun _ h => by cases h) PairwiseRel.nil
  | @cons y ys hy hys ih =>
    simp only [insertSortedDedup]
    split
    · next hxy =>
      split
      · exact PairwiseRel.cons hy hys
      · next hnyx =>
        have hxney : x ≠ y := fun h => by subst h; exact hnyx hxy
        apply PairwiseRel.cons
        · intro b hb
          cases hb with
          | head => exact ⟨hxy, hxney⟩
          | tail _ hb' =>
            have hyb := hy b hb'
            refine ⟨trans hxy hyb.1, ?_⟩
            intro hxb
            subst hxb
            exact hnyx hyb.1
        · exact PairwiseRel.cons hy hys
    · next hnxy =>
      have hyx : le y x := by
        cases total x y with
        | inl h => exact False.elim (hnxy h)
        | inr h => exact h
      have hynex : y ≠ x := fun h => hnxy (h ▸ hyx)
      apply PairwiseRel.cons
      · intro b hb
        rw [mem_insertSortedDedup antisymm] at hb
        cases hb with
        | inl hbx => subst hbx; exact ⟨hyx, hynex⟩
        | inr hbys => exact hy b hbys
      · exact ih

theorem pairwise_sortDedup {α : Type u} (le : α → α → Prop)
    (trans : ∀ {a b c}, le a b → le b c → le a c)
    (antisymm : ∀ {a b}, le a b → le b a → a = b)
    (total : ∀ a b, le a b ∨ le b a)
    (l : List α) :
    PairwiseRel (fun a b => le a b ∧ a ≠ b) (sortDedup le l) := by
  induction l with
  | nil => exact PairwiseRel.nil
  | cons x xs ih =>
    exact pairwise_insertSortedDedup le trans antisymm total x ih

/-- Nonnegative ordered semiring with positive support characterization (e.g. `Nat`, `Rat`, `ℝ`). -/
structure PosSemiring (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  nonneg : R → Prop
  pos : R → Prop
  zero_nonneg : nonneg zero
  one_nonneg : nonneg one
  one_pos : pos one
  not_pos_zero : ¬ pos zero
  pos_imp_nonneg : ∀ {a}, pos a → nonneg a
  eq_zero_of_nonneg_not_pos : ∀ {a}, nonneg a → ¬ pos a → a = zero
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  add_nonneg : ∀ {a b}, nonneg a → nonneg b → nonneg (add a b)
  mul_nonneg : ∀ {a b}, nonneg a → nonneg b → nonneg (mul a b)
  add_pos_iff : ∀ {a b}, nonneg a → nonneg b → (pos (add a b) ↔ pos a ∨ pos b)
  mul_pos_iff : ∀ {a b}, nonneg a → nonneg b → (pos (mul a b) ↔ pos a ∧ pos b)

def posSemiringNat : PosSemiring Nat where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  nonneg := fun _ => True
  pos := fun n => 0 < n
  zero_nonneg := trivial
  one_nonneg := trivial
  one_pos := Nat.zero_lt_one
  not_pos_zero := Nat.lt_irrefl 0
  pos_imp_nonneg := fun _ => trivial
  eq_zero_of_nonneg_not_pos := fun _ h => by omega
  add_zero := Nat.add_zero
  zero_add := Nat.zero_add
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  mul_zero := Nat.mul_zero
  zero_mul := Nat.zero_mul
  mul_one := Nat.mul_one
  one_mul := Nat.one_mul
  mul_assoc := Nat.mul_assoc
  left_distrib := Nat.left_distrib
  right_distrib := Nat.right_distrib
  add_nonneg := fun _ _ => trivial
  mul_nonneg := fun _ _ => trivial
  add_pos_iff := fun _ _ => by omega
  mul_pos_iff := fun _ _ => by
    constructor
    · intro h
      have ha : 0 < _ := Nat.pos_of_mul_pos_right h
      have hb : 0 < _ := Nat.pos_of_mul_pos_left h
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      exact Nat.mul_pos ha hb

theorem finSum_nonneg {R : Type u} (S : PosSemiring R) {n : Nat} {f : Fin n → R}
    (hf : ∀ i, S.nonneg (f i)) : S.nonneg (finSum S.zero S.add f) := by
  induction n with
  | zero => exact S.zero_nonneg
  | succ m ih =>
    simp only [finSum_succ]
    exact S.add_nonneg (ih (fun i => hf i.castSucc)) (hf (Fin.last m))

theorem finSum_pos_iff {R : Type u} (S : PosSemiring R) {n : Nat} {f : Fin n → R}
    (hf : ∀ i, S.nonneg (f i)) :
    S.pos (finSum S.zero S.add f) ↔ ∃ i : Fin n, S.pos (f i) := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    constructor
    · intro h; exact False.elim (S.not_pos_zero h)
    · rintro ⟨i, _⟩; exact i.elim0
  | succ m ih =>
    simp only [finSum_succ]
    have hnn := finSum_nonneg S (fun i => hf i.castSucc)
    rw [S.add_pos_iff hnn (hf (Fin.last m)), ih (fun i => hf i.castSucc)]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last m, hlast⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.lastCases with
      | last => exact Or.inr hi
      | cast j => exact Or.inl ⟨j, hi⟩

theorem finSum_mul_left {R : Type u} (S : PosSemiring R) {n : Nat} (c : R) (f : Fin n → R) :
    S.mul c (finSum S.zero S.add f) = finSum S.zero S.add (fun i => S.mul c (f i)) := by
  induction n with
  | zero => exact S.mul_zero c
  | succ m ih =>
    simp only [finSum_succ]
    rw [S.left_distrib, ih]

theorem finSum_mul_right {R : Type u} (S : PosSemiring R) {n : Nat} (f : Fin n → R) (c : R) :
    S.mul (finSum S.zero S.add f) c = finSum S.zero S.add (fun i => S.mul (f i) c) := by
  induction n with
  | zero => exact S.zero_mul c
  | succ m ih =>
    simp only [finSum_succ]
    rw [S.right_distrib, ih]

theorem finSum_add {R : Type u} (S : PosSemiring R) {n : Nat} (f g : Fin n → R) :
    S.add (finSum S.zero S.add f) (finSum S.zero S.add g) =
      finSum S.zero S.add (fun i => S.add (f i) (g i)) := by
  induction n with
  | zero => exact S.add_zero S.zero
  | succ m ih =>
    simp only [finSum_succ]
    rw [← ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have h1 := S.add_assoc
    have h2 := S.add_comm
    rw [h1, ← h1 (f (Fin.last m)), h2 (f (Fin.last m)), h1, ← h1]

theorem finSum_swap {R : Type u} (S : PosSemiring R) {m n : Nat} (f : Fin m → Fin n → R) :
    finSum S.zero S.add (fun i => finSum S.zero S.add (fun j => f i j)) =
      finSum S.zero S.add (fun j => finSum S.zero S.add (fun i => f i j)) := by
  have hzero : ∀ k : Nat, S.zero = finSum S.zero S.add (fun _ : Fin k => S.zero) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ihk => simp only [finSum_succ]; rw [← ihk, S.add_zero]
  induction m with
  | zero =>
    simp only [finSum_zero]
    exact hzero n
  | succ m ih =>
    simp only [finSum_succ]
    rw [ih (fun i j => f i.castSucc j)]
    exact finSum_add S _ _

end Helpers

-- ============================================================================
-- Section 1 (Part 1): Abstract Ordered Monoid Action & Cut Completion
-- ============================================================================

section Part1AbstractOrder

/-- A total order on `X`. -/
structure TotalOrder (X : Type u) where
  le : X → X → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  antisymm : ∀ {x y}, le x y → le y x → x = y
  total : ∀ x y, le x y ∨ le y x

/-- Strictly order-preserving bijection (order automorphism) on `(X, O)`. -/
structure OrderAut {X : Type u} (O : TotalOrder X) where
  toFun : X → X
  invFun : X → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  mono : ∀ {x y}, O.le x y → O.le (toFun x) (toFun y)
  inv_mono : ∀ {x y}, O.le x y → O.le (invFun x) (invFun y)

def OrderAut.symm {X : Type u} {O : TotalOrder X} (f : OrderAut O) : OrderAut O where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  mono := f.inv_mono
  inv_mono := f.mono

theorem OrderAut.le_iff {X : Type u} {O : TotalOrder X} (f : OrderAut O) (x y : X) :
    O.le (f.toFun x) (f.toFun y) ↔ O.le x y := by
  constructor
  · intro h
    have h' := f.inv_mono h
    rwa [f.left_inv, f.left_inv] at h'
  · exact f.mono

theorem OrderAut.inv_le_iff {X : Type u} {O : TotalOrder X} (f : OrderAut O) (x y : X) :
    O.le (f.invFun x) y ↔ O.le x (f.toFun y) := by
  constructor
  · intro h
    have h' := f.mono h
    rwa [f.right_inv] at h'
  · intro h
    have h' := f.inv_mono h
    rwa [f.left_inv] at h'

/-- Signed timestamp alphabet `Σ = Fin d ⊕ Fin d` (`inl e` = `X_e`, `inr e` = `X_e⁻¹`). -/
abbrev SignedAlpha (d : Nat) := Fin d ⊕ Fin d

/-- Signed words over `SignedAlpha d`. -/
abbrev Word (d : Nat) := List (SignedAlpha d)

def invLetter {d : Nat} : SignedAlpha d → SignedAlpha d
  | Sum.inl e => Sum.inr e
  | Sum.inr e => Sum.inl e

def invWord {d : Nat} : Word d → Word d
  | [] => []
  | a :: u => invWord u ++ [invLetter a]

/-- Action of a signed timestamp alphabet by order automorphisms on `(X, ≤, o)`. -/
structure SignedOrderAction (d : Nat) where
  X : Type u
  ord : TotalOrder X
  base : X
  gen : Fin d → OrderAut ord

def SignedOrderAction.letterAut {d : Nat} (act : SignedOrderAction d) :
    SignedAlpha d → OrderAut act.ord
  | Sum.inl e => act.gen e
  | Sum.inr e => (act.gen e).symm

/-- Left-to-right word action: `(a :: u)(x) = u(a(x))`. -/
def SignedOrderAction.evalWord {d : Nat} (act : SignedOrderAction d) :
    Word d → act.X → act.X
  | [], x => x
  | a :: u, x => act.evalWord u ((act.letterAut a).toFun x)

theorem SignedOrderAction.evalWord_nil {d : Nat} (act : SignedOrderAction d) (x : act.X) :
    act.evalWord [] x = x := rfl

theorem SignedOrderAction.evalWord_append {d : Nat} (act : SignedOrderAction d)
    (u v : Word d) (x : act.X) :
    act.evalWord (u ++ v) x = act.evalWord v (act.evalWord u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih ((act.letterAut a).toFun x)

theorem SignedOrderAction.evalWord_snoc {d : Nat} (act : SignedOrderAction d)
    (u : Word d) (a : SignedAlpha d) (x : act.X) :
    act.evalWord (u ++ [a]) x = (act.letterAut a).toFun (act.evalWord u x) := by
  rw [act.evalWord_append]; rfl

theorem SignedOrderAction.evalWord_invLetter {d : Nat} (act : SignedOrderAction d)
    (a : SignedAlpha d) (x : act.X) :
    (act.letterAut (invLetter a)).toFun ((act.letterAut a).toFun x) = x := by
  cases a with
  | inl e => exact (act.gen e).left_inv x
  | inr e => exact (act.gen e).right_inv x

theorem SignedOrderAction.evalWord_invWord {d : Nat} (act : SignedOrderAction d)
    (u : Word d) (x : act.X) :
    act.evalWord (invWord u) (act.evalWord u x) = x := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [invWord, SignedOrderAction.evalWord]
    rw [act.evalWord_snoc, ih ((act.letterAut a).toFun x)]
    exact act.evalWord_invLetter a x

/-- The positive comparison language `P_d = { u | u(o) ≥ o }`. -/
def PosLang {d : Nat} (act : SignedOrderAction d) (u : Word d) : Prop :=
  act.ord.le act.base (act.evalWord u act.base)

-- ---------------- Dedekind / Downward-Closed Cut Completion ----------------

/-- Downward-closed subsets of `(X, O)`: complete linear order with endpoints `⊥, ⊤`. -/
structure Cut {X : Type u} (O : TotalOrder X) where
  mem : X → Prop
  down : ∀ {x y}, O.le x y → mem y → mem x

def Cut.le {X : Type u} {O : TotalOrder X} (A B : Cut O) : Prop :=
  ∀ x, A.mem x → B.mem x

theorem Cut.ext {X : Type u} {O : TotalOrder X} {A B : Cut O}
    (h : ∀ x, A.mem x ↔ B.mem x) : A = B := by
  cases A; cases B
  simp only [Cut.mk.injEq]
  funext x
  exact propext (h x)

theorem Cut.le_refl {X : Type u} {O : TotalOrder X} (A : Cut O) : Cut.le A A :=
  fun _ hx => hx

theorem Cut.le_trans {X : Type u} {O : TotalOrder X} {A B C : Cut O}
    (h1 : Cut.le A B) (h2 : Cut.le B C) : Cut.le A C :=
  fun x hx => h2 x (h1 x hx)

theorem Cut.le_antisymm {X : Type u} {O : TotalOrder X} {A B : Cut O}
    (h1 : Cut.le A B) (h2 : Cut.le B A) : A = B :=
  Cut.ext (fun x => ⟨h1 x, h2 x⟩)

theorem Cut.le_total {X : Type u} {O : TotalOrder X} (A B : Cut O) :
    Cut.le A B ∨ Cut.le B A := by
  open Classical in
  by_cases h : Cut.le A B
  · exact Or.inl h
  · right
    intro b hb
    have hex : ∃ a, A.mem a ∧ ¬ B.mem a := by
      apply Classical.byContradiction
      intro hno
      apply h
      intro a ha
      apply Classical.byContradiction
      intro hnb
      exact hno ⟨a, ha, hnb⟩
    rcases hex with ⟨a, ha, hna⟩
    cases O.total b a with
    | inl hba => exact A.down hba ha
    | inr hab => exact False.elim (hna (B.down hab hb))

def Cut.ofPoint {X : Type u} (O : TotalOrder X) (x : X) : Cut O where
  mem y := O.le y x
  down hxy hyx := O.trans hxy hyx

theorem Cut.ofPoint_le_iff {X : Type u} (O : TotalOrder X) (x y : X) :
    Cut.le (Cut.ofPoint O x) (Cut.ofPoint O y) ↔ O.le x y := by
  constructor
  · intro h; exact h x (O.refl x)
  · intro hxy z hzx; exact O.trans hzx hxy

def Cut.bot {X : Type u} (O : TotalOrder X) : Cut O where
  mem _ := False
  down _ h := h

def Cut.top {X : Type u} (O : TotalOrder X) : Cut O where
  mem _ := True
  down _ _ := trivial

theorem Cut.bot_le {X : Type u} (O : TotalOrder X) (c : Cut O) : Cut.le (Cut.bot O) c :=
  fun _ h => False.elim h

theorem Cut.le_top {X : Type u} (O : TotalOrder X) (c : Cut O) : Cut.le c (Cut.top O) :=
  fun _ _ => trivial

/-- Arbitrary infimum of cuts = intersection of downward-closed sets. -/
def Cut.sInf {X : Type u} (O : TotalOrder X) (P : Cut O → Prop) : Cut O where
  mem x := ∀ c, P c → c.mem x
  down hxy hy c hc := c.down hxy (hy c hc)

theorem Cut.sInf_le {X : Type u} (O : TotalOrder X) {P : Cut O → Prop} {c : Cut O}
    (hc : P c) : Cut.le (Cut.sInf O P) c :=
  fun _ hx => hx c hc

theorem Cut.le_sInf {X : Type u} (O : TotalOrder X) {P : Cut O → Prop} {b : Cut O}
    (hb : ∀ c, P c → Cut.le b c) : Cut.le b (Cut.sInf O P) :=
  fun x hx c hc => hb c hc x hx

/-- Order-automorphism action lifted to `Cut O`. -/
def Cut.map {X : Type u} {O : TotalOrder X} (f : OrderAut O) (c : Cut O) : Cut O where
  mem x := c.mem (f.invFun x)
  down hxy hy := c.down (f.inv_mono hxy) hy

theorem Cut.map_mono {X : Type u} {O : TotalOrder X} (f : OrderAut O) {c1 c2 : Cut O}
    (h : Cut.le c1 c2) : Cut.le (Cut.map f c1) (Cut.map f c2) :=
  fun x hx => h (f.invFun x) hx

theorem Cut.map_ofPoint {X : Type u} {O : TotalOrder X} (f : OrderAut O) (x : X) :
    Cut.map f (Cut.ofPoint O x) = Cut.ofPoint O (f.toFun x) := by
  apply Cut.ext
  intro y
  exact f.inv_le_iff y x

/-- Order-automorphisms preserve arbitrary infima constructively on `Cut O`. -/
theorem Cut.map_sInf {X : Type u} {O : TotalOrder X} (f : OrderAut O) (P : Cut O → Prop) :
    Cut.map f (Cut.sInf O P) = Cut.sInf O (fun c' => ∃ c, P c ∧ c' = Cut.map f c) := by
  apply Cut.ext
  intro x
  constructor
  · intro hx c' ⟨c, hc, hceq⟩
    subst hceq
    exact hx c hc
  · intro hx c hc
    exact hx (Cut.map f c) ⟨c, hc, rfl⟩

-- ---------------- Definitions of the 3 Certificate Models ----------------

/-- Model 1: Safe NFA with `r` states (`L(A) ⊆ P_d`, safety via `SafeNFA.isSafe`). -/
structure SafeNFA {d : Nat} (act : SignedOrderAction d) (r : Nat) where
  init : Fin r → Prop
  accept : Fin r → Prop
  step : Fin r → SignedAlpha d → Fin r → Prop

def SafeNFA.runFrom {d r : Nat} {act : SignedOrderAction d} (A : SafeNFA act r) :
    Fin r → Word d → Fin r → Prop
  | q, [], q' => q = q'
  | q, a :: u, q' => ∃ q1, A.step q a q1 ∧ A.runFrom q1 u q'

theorem SafeNFA.runFrom_append {d r : Nat} {act : SignedOrderAction d} (A : SafeNFA act r)
    {q q1 q2 : Fin r} {u v : Word d}
    (hu : A.runFrom q u q1) (hv : A.runFrom q1 v q2) :
    A.runFrom q (u ++ v) q2 := by
  induction u generalizing q with
  | nil =>
    cases hu; exact hv
  | cons a u ih =>
    rcases hu with ⟨qm, hstep, hrest⟩
    exact ⟨qm, hstep, ih hrest⟩

theorem SafeNFA.runFrom_snoc {d r : Nat} {act : SignedOrderAction d} (A : SafeNFA act r)
    {q q1 q2 : Fin r} {u : Word d} {a : SignedAlpha d}
    (hu : A.runFrom q u q1) (ha : A.step q1 a q2) :
    A.runFrom q (u ++ [a]) q2 :=
  A.runFrom_append hu ⟨q2, ha, rfl⟩

def SafeNFA.accepts {d r : Nat} {act : SignedOrderAction d} (A : SafeNFA act r)
    (u : Word d) : Prop :=
  ∃ q0 qf, A.init q0 ∧ A.runFrom q0 u qf ∧ A.accept qf

def SafeNFA.isSafe {d r : Nat} {act : SignedOrderAction d} (A : SafeNFA act r) : Prop :=
  ∀ u, A.accepts u → PosLang act u

def ExistsSafeNFA {d : Nat} (act : SignedOrderAction d) (W : List (Word d)) (r : Nat) : Prop :=
  ∃ A : SafeNFA act r, A.isSafe ∧ ∀ w ∈ W, A.accepts w

/-- Model 2: Linearly ordered greedy cut chain `c_0 ≤ c_1 ≤ ... ≤ c_{r-1}` in `Cut act.ord`. -/
structure GreedyCutChain {d : Nat} (act : SignedOrderAction d) (r : Nat) where
  cuts : Fin r → Cut act.ord
  mono : ∀ {i j : Fin r}, i.val ≤ j.val → Cut.le (cuts i) (cuts j)

/-- Strictly increasing variant `c_0 < c_1 < ... < c_{r-1}` (no duplicate cuts). -/
structure StrictGreedyCutChain {d : Nat} (act : SignedOrderAction d) (r : Nat) where
  cuts : Fin r → Cut act.ord
  strictMono : ∀ {i j : Fin r}, i.val < j.val →
    Cut.le (cuts i) (cuts j) ∧ cuts i ≠ cuts j

def StrictGreedyCutChain.toGreedy {d r : Nat} {act : SignedOrderAction d}
    (C : StrictGreedyCutChain act r) : GreedyCutChain act r where
  cuts := C.cuts
  mono := fun {i j} hij => by
    by_cases heq : i.val = j.val
    · have : i = j := Fin.ext heq
      subst this; exact Cut.le_refl _
    · exact (C.strictMono (Nat.lt_of_le_of_ne hij heq)).1

/-- Largest index `i : Fin r` satisfying `P i` (returns `none` if none exists). -/
noncomputable def maxIndex {r : Nat} (P : Fin r → Prop) : Option (Fin r) :=
  match r with
  | 0 => none
  | m + 1 =>
    open Classical in
    if P (Fin.last m) then some (Fin.last m)
    else (maxIndex (fun i : Fin m => P i.castSucc)).map Fin.castSucc

theorem maxIndex_spec_some {r : Nat} {P : Fin r → Prop} {i : Fin r}
    (h : maxIndex P = some i) :
    P i ∧ ∀ j : Fin r, P j → j.val ≤ i.val := by
  induction r with
  | zero => simp [maxIndex] at h
  | succ m ih =>
    simp only [maxIndex] at h
    split at h
    · next hlast =>
      cases h
      refine ⟨hlast, fun j _ => Nat.le_of_lt_succ j.isLt⟩
    · next hnlast =>
      cases hrec : maxIndex (fun k : Fin m => P k.castSucc) with
      | none => simp [hrec] at h
      | some k =>
        simp [hrec] at h
        subst h
        have ⟨hkP, hkmax⟩ := ih hrec
        refine ⟨hkP, fun j hj => ?_⟩
        cases j using Fin.lastCases with
        | last => exact False.elim (hnlast hj)
        | cast j' => exact hkmax j' hj

theorem maxIndex_spec_none {r : Nat} {P : Fin r → Prop}
    (h : maxIndex P = none) : ∀ j : Fin r, ¬ P j := by
  induction r with
  | zero => intro j; exact j.elim0
  | succ m ih =>
    simp only [maxIndex] at h
    split at h
    · simp at h
    · next hnlast =>
      cases hrec : maxIndex (fun k : Fin m => P k.castSucc) with
      | none =>
        intro j
        cases j using Fin.lastCases with
        | last => exact hnlast
        | cast j' => exact ih hrec j'
      | some k => simp [hrec] at h

theorem maxIndex_exists_some {r : Nat} {P : Fin r → Prop} {j : Fin r} (hj : P j) :
    ∃ i : Fin r, maxIndex P = some i ∧ P i ∧ j.val ≤ i.val := by
  cases h : maxIndex P with
  | none => exact False.elim (maxIndex_spec_none h j hj)
  | some i =>
    have ⟨hiP, himax⟩ := maxIndex_spec_some h
    exact ⟨i, rfl, hiP, himax j hj⟩

noncomputable def GreedyCutChain.greedyInit {d r : Nat} {act : SignedOrderAction d}
    (C : GreedyCutChain act r) : Option (Fin r) :=
  maxIndex (fun i => Cut.le (C.cuts i) (Cut.ofPoint act.ord act.base))

noncomputable def GreedyCutChain.greedyStep {d r : Nat} {act : SignedOrderAction d}
    (C : GreedyCutChain act r) (i : Fin r) (a : SignedAlpha d) : Option (Fin r) :=
  maxIndex (fun j => Cut.le (C.cuts j) (Cut.map (act.letterAut a) (C.cuts i)))

noncomputable def GreedyCutChain.greedyRunFrom {d r : Nat} {act : SignedOrderAction d}
    (C : GreedyCutChain act r) : Option (Fin r) → Word d → Option (Fin r)
  | st, [] => st
  | none, _ :: _ => none
  | some i, a :: u => C.greedyRunFrom (C.greedyStep i a) u

noncomputable def GreedyCutChain.accepts {d r : Nat} {act : SignedOrderAction d}
    (C : GreedyCutChain act r) (u : Word d) : Prop :=
  ∃ i : Fin r, C.greedyRunFrom C.greedyInit u = some i ∧
    Cut.le (Cut.ofPoint act.ord act.base) (C.cuts i)

def ExistsGreedyCutChain {d : Nat} (act : SignedOrderAction d) (W : List (Word d)) (r : Nat) : Prop :=
  ∃ C : GreedyCutChain act r, ∀ w ∈ W, C.accepts w

def ExistsStrictGreedyCutChain {d : Nat} (act : SignedOrderAction d) (W : List (Word d)) (r : Nat) : Prop :=
  ∃ C : StrictGreedyCutChain act r, ∀ w ∈ W, C.toGreedy.accepts w

/-- Model 3: Nonnegative matrix representation of dimension `r` over any `PosSemiring R`. -/
structure NonNegMatrixRep {d : Nat} (act : SignedOrderAction d) {R : Type u}
    (S : PosSemiring R) (r : Nat) where
  alpha : Fin r → R
  omega : Fin r → R
  mat : SignedAlpha d → Fin r → Fin r → R
  alpha_nonneg : ∀ i, S.nonneg (alpha i)
  omega_nonneg : ∀ i, S.nonneg (omega i)
  mat_nonneg : ∀ a i j, S.nonneg (mat a i j)

def vecMatStep {R : Type u} (S : PosSemiring R) {r : Nat}
    (v : Fin r → R) (M : Fin r → Fin r → R) : Fin r → R :=
  fun j => finSum S.zero S.add (fun i => S.mul (v i) (M i j))

def evalVec {d r : Nat} {R : Type u} (S : PosSemiring R)
    (mat : SignedAlpha d → Fin r → Fin r → R) : (Fin r → R) → Word d → (Fin r → R)
  | v, [] => v
  | v, a :: u => evalVec S mat (vecMatStep S v (mat a)) u

def dotVec {R : Type u} (S : PosSemiring R) {r : Nat} (v w : Fin r → R) : R :=
  finSum S.zero S.add (fun i => S.mul (v i) (w i))

def NonNegMatrixRep.eval {d r : Nat} {act : SignedOrderAction d} {R : Type u}
    {S : PosSemiring R} (M : NonNegMatrixRep act S r) (u : Word d) : R :=
  dotVec S (evalVec S M.mat M.alpha u) M.omega

def NonNegMatrixRep.isSafe {d r : Nat} {act : SignedOrderAction d} {R : Type u}
    {S : PosSemiring R} (M : NonNegMatrixRep act S r) : Prop :=
  ∀ u, ¬ PosLang act u → M.eval u = S.zero

def ExistsNonNegMatrixRep {d : Nat} (act : SignedOrderAction d) {R : Type u}
    (S : PosSemiring R) (W : List (Word d)) (r : Nat) : Prop :=
  ∃ M : NonNegMatrixRep act S r, M.isSafe ∧ ∀ w ∈ W, S.pos (M.eval w)

end Part1AbstractOrder

-- ============================================================================
-- Section 2 (Part 2): Exact 3-Way Equivalence Theorem (`OrderCuts/Automata.md §二`)
-- ============================================================================

section Part2ThreeWayEquiv

-- -------- Direction A: `NonNegMatrixRep ↔ SafeNFA` --------

theorem evalVec_nonneg {d r : Nat} {R : Type u} (S : PosSemiring R)
    (mat : SignedAlpha d → Fin r → Fin r → R)
    (hmat : ∀ a i j, S.nonneg (mat a i j))
    (u : Word d) :
    ∀ (v : Fin r → R), (∀ i, S.nonneg (v i)) → ∀ j, S.nonneg (evalVec S mat v u j) := by
  induction u with
  | nil => intro v hv j; exact hv j
  | cons a u ih =>
    intro v hv j
    apply ih
    intro k
    exact finSum_nonneg S (fun i => S.mul_nonneg (hv i) (hmat a i k))

theorem evalVec_pos_iff_runFrom {d r : Nat} {act : SignedOrderAction d} {R : Type u}
    {S : PosSemiring R} (M : NonNegMatrixRep act S r)
    (A : SafeNFA act r)
    (hstep : ∀ i a j, A.step i a j ↔ S.pos (M.mat a i j))
    (u : Word d) :
    ∀ (v : Fin r → R), (∀ i, S.nonneg (v i)) → ∀ q : Fin r,
      S.pos (evalVec S M.mat v u q) ↔ ∃ q0, S.pos (v q0) ∧ A.runFrom q0 u q := by
  induction u with
  | nil =>
    intro v _ q
    constructor
    · intro h; exact ⟨q, h, rfl⟩
    · rintro ⟨q0, hq0, hrun⟩; cases hrun; exact hq0
  | cons a u ih =>
    intro v hv q
    have hv1 : ∀ k, S.nonneg (vecMatStep S v (M.mat a) k) :=
      fun k => finSum_nonneg S (fun i => S.mul_nonneg (hv i) (M.mat_nonneg a i k))
    rw [evalVec, ih (vecMatStep S v (M.mat a)) hv1 q]
    constructor
    · rintro ⟨q1, hpos1, hrun⟩
      unfold vecMatStep at hpos1
      rw [finSum_pos_iff S (fun i => S.mul_nonneg (hv i) (M.mat_nonneg a i q1))] at hpos1
      rcases hpos1 with ⟨q0, hmul⟩
      rw [S.mul_pos_iff (hv q0) (M.mat_nonneg a q0 q1)] at hmul
      exact ⟨q0, hmul.1, ⟨q1, (hstep q0 a q1).2 hmul.2, hrun⟩⟩
    · rintro ⟨q0, hq0, ⟨q1, hst, hrun⟩⟩
      refine ⟨q1, ?_, hrun⟩
      unfold vecMatStep
      rw [finSum_pos_iff S (fun i => S.mul_nonneg (hv i) (M.mat_nonneg a i q1))]
      refine ⟨q0, ?_⟩
      rw [S.mul_pos_iff (hv q0) (M.mat_nonneg a q0 q1)]
      exact ⟨hq0, (hstep q0 a q1).1 hst⟩

theorem nonNegMatrixRep_eval_pos_iff {d r : Nat} {act : SignedOrderAction d} {R : Type u}
    {S : PosSemiring R} (M : NonNegMatrixRep act S r)
    (A : SafeNFA act r)
    (hinit : ∀ i, A.init i ↔ S.pos (M.alpha i))
    (hacc : ∀ i, A.accept i ↔ S.pos (M.omega i))
    (hstep : ∀ i a j, A.step i a j ↔ S.pos (M.mat a i j))
    (u : Word d) :
    S.pos (M.eval u) ↔ A.accepts u := by
  unfold NonNegMatrixRep.eval dotVec
  have hvec := evalVec_nonneg S M.mat M.mat_nonneg u M.alpha M.alpha_nonneg
  rw [finSum_pos_iff S (fun i => S.mul_nonneg (hvec i) (M.omega_nonneg i))]
  constructor
  · rintro ⟨qf, hmul⟩
    rw [S.mul_pos_iff (hvec qf) (M.omega_nonneg qf)] at hmul
    rw [evalVec_pos_iff_runFrom M A hstep u M.alpha M.alpha_nonneg qf] at hmul
    rcases hmul with ⟨⟨q0, hq0, hrun⟩, hqf⟩
    exact ⟨q0, qf, (hinit q0).2 hq0, hrun, (hacc qf).2 hqf⟩
  · rintro ⟨q0, qf, hq0, hrun, hqf⟩
    refine ⟨qf, ?_⟩
    rw [S.mul_pos_iff (hvec qf) (M.omega_nonneg qf)]
    refine ⟨?_, (hacc qf).1 hqf⟩
    rw [evalVec_pos_iff_runFrom M A hstep u M.alpha M.alpha_nonneg qf]
    exact ⟨q0, (hinit q0).1 hq0, hrun⟩

theorem theorem_nonNegMatrixRep_to_safeNFA {d r : Nat} {act : SignedOrderAction d}
    {R : Type u} {S : PosSemiring R} {W : List (Word d)}
    (hM : ExistsNonNegMatrixRep act S W r) :
    ExistsSafeNFA act W r := by
  rcases hM with ⟨M, hsafe, hcov⟩
  let A : SafeNFA act r := {
    init := fun i => S.pos (M.alpha i)
    accept := fun i => S.pos (M.omega i)
    step := fun i a j => S.pos (M.mat a i j)
  }
  have hiff : ∀ u, S.pos (M.eval u) ↔ A.accepts u :=
    nonNegMatrixRep_eval_pos_iff M A (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  refine ⟨A, ?_, ?_⟩
  · intro u hacc
    open Classical in
    apply Classical.byContradiction
    intro hnpos
    have hzero := hsafe u hnpos
    have hpos := (hiff u).2 hacc
    rw [hzero] at hpos
    exact S.not_pos_zero hpos
  · intro w hw
    exact (hiff w).1 (hcov w hw)

theorem theorem_safeNFA_to_nonNegMatrixRep {d r : Nat} {act : SignedOrderAction d}
    {R : Type u} (S : PosSemiring R) {W : List (Word d)}
    (hA : ExistsSafeNFA act W r) :
    ExistsNonNegMatrixRep act S W r := by
  open Classical in
  rcases hA with ⟨A, hsafe, hcov⟩
  let ind (P : Prop) : R := if P then S.one else S.zero
  have hind_nn : ∀ P, S.nonneg (ind P) := fun P => by
    dsimp [ind]; split
    · exact S.one_nonneg
    · exact S.zero_nonneg
  have hind_pos : ∀ P, P ↔ S.pos (ind P) := fun P => by
    dsimp [ind]; split
    · next hP => exact ⟨fun _ => S.one_pos, fun _ => hP⟩
    · next hnP => exact ⟨fun hP => False.elim (hnP hP), fun hpos => False.elim (S.not_pos_zero hpos)⟩
  let M : NonNegMatrixRep act S r := {
    alpha := fun i => ind (A.init i)
    omega := fun i => ind (A.accept i)
    mat := fun a i j => ind (A.step i a j)
    alpha_nonneg := fun i => hind_nn _
    omega_nonneg := fun i => hind_nn _
    mat_nonneg := fun a i j => hind_nn _
  }
  have hiff : ∀ u, S.pos (M.eval u) ↔ A.accepts u :=
    nonNegMatrixRep_eval_pos_iff M A (fun i => hind_pos _) (fun i => hind_pos _) (fun i a j => hind_pos _)
  refine ⟨M, ?_, ?_⟩
  · intro u hnpos
    have hnn : S.nonneg (M.eval u) := by
      unfold NonNegMatrixRep.eval dotVec
      exact finSum_nonneg S (fun i =>
        S.mul_nonneg (evalVec_nonneg S M.mat M.mat_nonneg u M.alpha M.alpha_nonneg i) (M.omega_nonneg i))
    apply S.eq_zero_of_nonneg_not_pos hnn
    intro hpos
    exact hnpos (hsafe u ((hiff u).1 hpos))
  · intro w hw
    exact (hiff w).2 (hcov w hw)

theorem theorem_safeNFA_iff_nonNegMatrixRep {d r : Nat} {act : SignedOrderAction d}
    {R : Type u} (S : PosSemiring R) (W : List (Word d)) :
    ExistsSafeNFA act W r ↔ ExistsNonNegMatrixRep act S W r :=
  ⟨theorem_safeNFA_to_nonNegMatrixRep S, theorem_nonNegMatrixRep_to_safeNFA⟩

-- -------- Direction B: `GreedyCutChain → SafeNFA` --------

theorem greedyCutChain_run_lower_bound {d r : Nat} {act : SignedOrderAction d}
    (C : GreedyCutChain act r) (u : Word d) :
    ∀ (i j : Fin r) (x : act.X),
      Cut.le (C.cuts i) (Cut.ofPoint act.ord x) →
      C.greedyRunFrom (some i) u = some j →
      Cut.le (C.cuts j) (Cut.ofPoint act.ord (act.evalWord u x)) := by
  induction u with
  | nil =>
    intro i j x hle hrun
    simp only [GreedyCutChain.greedyRunFrom] at hrun
    cases hrun
    exact hle
  | cons a u ih =>
    intro i j x hle hrun
    simp only [GreedyCutChain.greedyRunFrom] at hrun
    cases hstep : C.greedyStep i a with
    | none =>
      rw [hstep] at hrun
      cases u <;> simp [GreedyCutChain.greedyRunFrom] at hrun
    | some k =>
      rw [hstep] at hrun
      have hk := (maxIndex_spec_some hstep).1
      have hmap : Cut.le (Cut.map (act.letterAut a) (C.cuts i))
          (Cut.ofPoint act.ord ((act.letterAut a).toFun x)) := by
        rw [← Cut.map_ofPoint]
        exact Cut.map_mono (act.letterAut a) hle
      exact ih k j ((act.letterAut a).toFun x) (Cut.le_trans hk hmap) hrun

theorem theorem_greedyCutChain_sound {d r : Nat} {act : SignedOrderAction d}
    (C : GreedyCutChain act r) (u : Word d) (hacc : C.accepts u) :
    PosLang act u := by
  rcases hacc with ⟨jf, hrun, hge⟩
  cases hinit : C.greedyInit with
  | none =>
    rw [hinit] at hrun
    cases u <;> simp [GreedyCutChain.greedyRunFrom] at hrun
  | some i0 =>
    rw [hinit] at hrun
    have hi0 := (maxIndex_spec_some hinit).1
    have hlb := greedyCutChain_run_lower_bound C u i0 jf act.base hi0 hrun
    exact (Cut.ofPoint_le_iff act.ord act.base (act.evalWord u act.base)).1 (Cut.le_trans hge hlb)

theorem theorem_greedyCutChain_to_safeNFA {d r : Nat} {act : SignedOrderAction d}
    {W : List (Word d)} (hC : ExistsGreedyCutChain act W r) :
    ExistsSafeNFA act W r := by
  rcases hC with ⟨C, hcov⟩
  let A : SafeNFA act r := {
    init := fun i => C.greedyInit = some i
    accept := fun i => Cut.le (Cut.ofPoint act.ord act.base) (C.cuts i)
    step := fun i a j => C.greedyStep i a = some j
  }
  have hrun_iff : ∀ (u : Word d) (i j : Fin r),
      A.runFrom i u j ↔ C.greedyRunFrom (some i) u = some j := by
    intro u
    induction u with
    | nil =>
      intro i j
      simp [SafeNFA.runFrom, GreedyCutChain.greedyRunFrom]
    | cons a u ih =>
      intro i j
      simp only [SafeNFA.runFrom, GreedyCutChain.greedyRunFrom]
      constructor
      · rintro ⟨k, hst, hrest⟩
        dsimp [A] at hst
        rw [hst]
        exact (ih k j).1 hrest
      · intro hrun
        cases hst : C.greedyStep i a with
        | none =>
          rw [hst] at hrun
          cases u <;> simp [GreedyCutChain.greedyRunFrom] at hrun
        | some k =>
          rw [hst] at hrun
          exact ⟨k, hst, (ih k j).2 hrun⟩
  have hacc_iff : ∀ u, A.accepts u ↔ C.accepts u := by
    intro u
    constructor
    · rintro ⟨q0, qf, hq0, hrun, hqf⟩
      dsimp [A] at hq0 hqf
      refine ⟨qf, ?_, hqf⟩
      rw [hq0]
      exact (hrun_iff u q0 qf).1 hrun
    · rintro ⟨qf, hrun, hqf⟩
      cases hinit : C.greedyInit with
      | none =>
        rw [hinit] at hrun
        cases u <;> simp [GreedyCutChain.greedyRunFrom] at hrun
      | some i0 =>
        rw [hinit] at hrun
        exact ⟨i0, qf, hinit, (hrun_iff u i0 qf).2 hrun, hqf⟩
  refine ⟨A, ?_, ?_⟩
  · intro u hacc
    exact theorem_greedyCutChain_sound C u ((hacc_iff u).1 hacc)
  · intro w hw
    exact (hacc_iff w).2 (hcov w hw)

-- -------- Direction C: `SafeNFA → StrictGreedyCutChain → GreedyCutChain` --------

def SafeNFA.reachable {d r : Nat} {act : SignedOrderAction d} (A : SafeNFA act r)
    (q : Fin r) : Prop :=
  ∃ q0 u, A.init q0 ∧ A.runFrom q0 u q

/-- Canonical cut of state `q`: `c_q = inf { u(o) | ∃ q0 ∈ init, q0 —u→ q }`. -/
def SafeNFA.stateCut {d r : Nat} {act : SignedOrderAction d} (A : SafeNFA act r)
    (q : Fin r) : Cut act.ord where
  mem x := ∀ q0 u, A.init q0 → A.runFrom q0 u q → act.ord.le x (act.evalWord u act.base)
  down hxy hy q0 u hinit hrun := act.ord.trans hxy (hy q0 u hinit hrun)

theorem SafeNFA.stateCut_eq_sInf {d r : Nat} {act : SignedOrderAction d} (A : SafeNFA act r)
    (q : Fin r) :
    A.stateCut q = Cut.sInf act.ord
      (fun c => ∃ q0 u, A.init q0 ∧ A.runFrom q0 u q ∧ c = Cut.ofPoint act.ord (act.evalWord u act.base)) := by
  apply Cut.ext
  intro x
  constructor
  · intro hx c ⟨q0, u, hi, hr, hceq⟩
    subst hceq
    exact hx q0 u hi hr
  · intro hx q0 u hi hr
    exact hx (Cut.ofPoint act.ord (act.evalWord u act.base)) ⟨q0, u, hi, hr, rfl⟩

theorem SafeNFA.stateCut_init_le {d r : Nat} {act : SignedOrderAction d} (A : SafeNFA act r)
    {q0 : Fin r} (hinit : A.init q0) :
    Cut.le (A.stateCut q0) (Cut.ofPoint act.ord act.base) :=
  fun _ hx => hx q0 [] hinit rfl

theorem SafeNFA.stateCut_accept_ge {d r : Nat} {act : SignedOrderAction d} (A : SafeNFA act r)
    (hsafe : A.isSafe) {qf : Fin r} (hacc : A.accept qf) :
    Cut.le (Cut.ofPoint act.ord act.base) (A.stateCut qf) := by
  intro x hx q0 u hinit hrun
  exact act.ord.trans hx (hsafe u ⟨q0, qf, hinit, hrun, hacc⟩)

theorem SafeNFA.stateCut_step_le {d r : Nat} {act : SignedOrderAction d} (A : SafeNFA act r)
    {q q' : Fin r} {a : SignedAlpha d} (hstep : A.step q a q') :
    Cut.le (A.stateCut q') (Cut.map (act.letterAut a) (A.stateCut q)) := by
  intro x hx q0 u hinit hrun
  have hrun' : A.runFrom q0 (u ++ [a]) q' := A.runFrom_snoc hrun hstep
  have hle := hx q0 (u ++ [a]) hinit hrun'
  rw [act.evalWord_snoc] at hle
  exact ((act.letterAut a).inv_le_iff x (act.evalWord u act.base)).2 hle

/-- Dominance lemma: any greedy cut chain containing all reachable state cuts of `A`
    accepts every word accepted by `A`. -/
theorem greedyCutChain_dominates_safeNFA {d r m : Nat} {act : SignedOrderAction d}
    (A : SafeNFA act r) (hsafe : A.isSafe) (C : GreedyCutChain act m)
    (hmem : ∀ q : Fin r, A.reachable q → ∃ i : Fin m, C.cuts i = A.stateCut q)
    (u : Word d) (hacc : A.accepts u) :
    C.accepts u := by
  rcases hacc with ⟨q0, qf, hinit, hrun, hqf⟩
  have hreach0 : A.reachable q0 := ⟨q0, [], hinit, rfl⟩
  rcases hmem q0 hreach0 with ⟨i0, hi0_eq⟩
  have hi0_le : Cut.le (C.cuts i0) (Cut.ofPoint act.ord act.base) := by
    rw [hi0_eq]; exact A.stateCut_init_le hinit
  rcases maxIndex_exists_some (P := fun i => Cut.le (C.cuts i) (Cut.ofPoint act.ord act.base)) hi0_le with
    ⟨istart, hstart_eq, _, hstart_ge⟩
  have hdom_start : Cut.le (A.stateCut q0) (C.cuts istart) := by
    rw [← hi0_eq]; exact C.mono hstart_ge
  have hstep_ind : ∀ (w : Word d) (q : Fin r) (i : Fin m),
      A.reachable q →
      A.runFrom q w qf →
      Cut.le (A.stateCut q) (C.cuts i) →
      ∃ j : Fin m, C.greedyRunFrom (some i) w = some j ∧
        Cut.le (A.stateCut qf) (C.cuts j) := by
    intro w
    induction w with
    | nil =>
      intro q i _ hrunw hdom
      cases hrunw
      exact ⟨i, rfl, hdom⟩
    | cons a w ih =>
      intro q i hreach hrunw hdom
      rcases hrunw with ⟨q1, hst, hrest⟩
      rcases hreach with ⟨qs, us, hqs, hrus⟩
      have hreach1 : A.reachable q1 := ⟨qs, us ++ [a], hqs, A.runFrom_snoc hrus hst⟩
      rcases hmem q1 hreach1 with ⟨k1, hk1_eq⟩
      have hk1_le : Cut.le (C.cuts k1) (Cut.map (act.letterAut a) (C.cuts i)) := by
        rw [hk1_eq]
        exact Cut.le_trans (A.stateCut_step_le hst) (Cut.map_mono (act.letterAut a) hdom)
      rcases maxIndex_exists_some
        (P := fun k => Cut.le (C.cuts k) (Cut.map (act.letterAut a) (C.cuts i))) hk1_le with
        ⟨kmax, hkmax_eq, _, hkmax_ge⟩
      have hdom1 : Cut.le (A.stateCut q1) (C.cuts kmax) := by
        rw [← hk1_eq]; exact C.mono hkmax_ge
      rcases ih q1 kmax hreach1 hrest hdom1 with ⟨j, hjrun, hjdom⟩
      refine ⟨j, ?_, hjdom⟩
      simp only [GreedyCutChain.greedyRunFrom]
      change C.greedyRunFrom (C.greedyStep i a) w = some j
      have hstep_eq : C.greedyStep i a = some kmax := hkmax_eq
      rw [hstep_eq]
      exact hjrun
  rcases hstep_ind u q0 istart hreach0 hrun hdom_start with ⟨jf, hjfrun, hjfdom⟩
  refine ⟨jf, ?_, Cut.le_trans (A.stateCut_accept_ge hsafe hqf) hjfdom⟩
  change C.greedyRunFrom C.greedyInit u = some jf
  have hinit_eq : C.greedyInit = some istart := hstart_eq
  rw [hinit_eq]
  exact hjfrun

/-- Prune unreachable states, take state cuts, deduplicate equal cuts, and sort ascending.
    Produces a strictly increasing `StrictGreedyCutChain` of size `m ≤ r` dominating `A`. -/
theorem theorem_safeNFA_to_strictGreedyCutChain {d r : Nat} {act : SignedOrderAction d}
    (A : SafeNFA act r) (hsafe : A.isSafe) :
    ∃ (m : Nat) (C : StrictGreedyCutChain act m),
      m ≤ r ∧ (∀ u, A.accepts u → C.toGreedy.accepts u) := by
  open Classical in
  let reachList : List (Fin r) := (finList r).filter (fun q => decide (A.reachable q))
  let cutList : List (Cut act.ord) := reachList.map A.stateCut
  let sorted : List (Cut act.ord) := sortDedup Cut.le cutList
  have hlen : sorted.length ≤ r := by
    have h1 : sorted.length ≤ cutList.length := sortDedup_length_le Cut.le cutList
    have h2 : cutList.length = reachList.length := List.length_map _
    have h3 : reachList.length ≤ (finList r).length := List.length_filter_le _ _
    have h4 : (finList r).length = r := finList_length r
    omega
  have hpair : PairwiseRel (fun a b => Cut.le a b ∧ a ≠ b) sorted :=
    pairwise_sortDedup Cut.le Cut.le_trans Cut.le_antisymm Cut.le_total cutList
  let C : StrictGreedyCutChain act sorted.length := {
    cuts := fun i => sorted.get i
    strictMono := fun {i j} hij => pairwiseRel_get hpair i j hij
  }
  refine ⟨sorted.length, C, hlen, ?_⟩
  intro u hacc
  apply greedyCutChain_dominates_safeNFA A hsafe C.toGreedy ?_ u hacc
  intro q hreach
  have hq_reach : q ∈ reachList := by
    simp only [reachList, List.mem_filter, decide_eq_true_eq]
    exact ⟨mem_finList q, hreach⟩
  have hc_mem : A.stateCut q ∈ sorted := by
    rw [mem_sortDedup Cut.le_antisymm]
    exact List.mem_map.2 ⟨q, hq_reach, rfl⟩
  rcases List.getElem_of_mem hc_mem with ⟨idx, hlt, heq⟩
  exact ⟨⟨idx, hlt⟩, heq⟩

/-- Padding a nonempty `GreedyCutChain` from `m ≤ r` to exact size `r` preserves its language. -/
theorem greedyCutChain_same_image_equiv {d m r : Nat} {act : SignedOrderAction d}
    (C1 : GreedyCutChain act m) (C2 : GreedyCutChain act r)
    (h12 : ∀ i : Fin m, ∃ j : Fin r, C2.cuts j = C1.cuts i)
    (h21 : ∀ j : Fin r, ∃ i : Fin m, C1.cuts i = C2.cuts j) :
    ∀ u, C1.accepts u ↔ C2.accepts u := by
  have hmax_eq : ∀ (target : Cut act.ord),
      (maxIndex (fun i : Fin m => Cut.le (C1.cuts i) target)).map C1.cuts =
      (maxIndex (fun j : Fin r => Cut.le (C2.cuts j) target)).map C2.cuts := by
    intro target
    cases h1 : maxIndex (fun i : Fin m => Cut.le (C1.cuts i) target) with
    | none =>
      cases h2 : maxIndex (fun j : Fin r => Cut.le (C2.cuts j) target) with
      | none => rfl
      | some j =>
        have hj := (maxIndex_spec_some h2).1
        rcases h21 j with ⟨i, hi_eq⟩
        rw [← hi_eq] at hj
        exact False.elim (maxIndex_spec_none h1 i hj)
    | some i =>
      have hi := maxIndex_spec_some h1
      rcases h12 i with ⟨j0, hj0_eq⟩
      have hj0_le : Cut.le (C2.cuts j0) target := by rw [hj0_eq]; exact hi.1
      rcases maxIndex_exists_some (P := fun j : Fin r => Cut.le (C2.cuts j) target) hj0_le with
        ⟨j, hj_eq, hj_le, hj0_le_j⟩
      rw [hj_eq]
      simp only [Option.map_some, Option.some.injEq]
      apply Cut.le_antisymm
      · rw [← hj0_eq]; exact C2.mono hj0_le_j
      · rcases h21 j with ⟨i', hi'_eq⟩
        have hi'_le : Cut.le (C1.cuts i') target := by rw [hi'_eq]; exact hj_le
        rw [← hi'_eq]
        exact C1.mono (hi.2 i' hi'_le)
  have hrun_eq : ∀ (u : Word d) (st1 : Option (Fin m)) (st2 : Option (Fin r)),
      st1.map C1.cuts = st2.map C2.cuts →
      (C1.greedyRunFrom st1 u).map C1.cuts = (C2.greedyRunFrom st2 u).map C2.cuts := by
    intro u
    induction u with
    | nil => intro st1 st2 h; simp only [GreedyCutChain.greedyRunFrom]; exact h
    | cons a u ih =>
      intro st1 st2 hst
      cases st1 with
      | none =>
        cases st2 with
        | none => rfl
        | some j => simp at hst
      | some i =>
        cases st2 with
        | none => simp at hst
        | some j =>
          simp only [Option.map_some, Option.some.injEq] at hst
          simp only [GreedyCutChain.greedyRunFrom]
          apply ih
          unfold GreedyCutChain.greedyStep
          rw [hst]
          exact hmax_eq (Cut.map (act.letterAut a) (C2.cuts j))
  intro u
  have heq := hrun_eq u C1.greedyInit C2.greedyInit (hmax_eq (Cut.ofPoint act.ord act.base))
  constructor
  · rintro ⟨i, hi, hacc⟩
    cases h2 : C2.greedyRunFrom C2.greedyInit u with
    | none => rw [hi, h2] at heq; simp at heq
    | some j =>
      rw [hi, h2] at heq
      simp only [Option.map_some, Option.some.injEq] at heq
      exact ⟨j, h2, heq ▸ hacc⟩
  · rintro ⟨j, hj, hacc⟩
    cases h1 : C1.greedyRunFrom C1.greedyInit u with
    | none => rw [h1, hj] at heq; simp at heq
    | some i =>
      rw [h1, hj] at heq
      simp only [Option.map_some, Option.some.injEq] at heq
      exact ⟨i, h1, heq.symm ▸ hacc⟩

theorem theorem_safeNFA_to_greedyCutChain {d r : Nat} {act : SignedOrderAction d}
    {W : List (Word d)} (hA : ExistsSafeNFA act W r) :
    ExistsGreedyCutChain act W r := by
  rcases hA with ⟨A, hsafe, hcov⟩
  rcases theorem_safeNFA_to_strictGreedyCutChain A hsafe with ⟨m, Cstrict, hmle, hdom⟩
  cases m with
  | zero =>
    -- No reachable states in A, hence W must be empty!
    have hW_empty : W = [] := by
      cases W with
      | nil => rfl
      | cons w ws =>
        have hacc : Cstrict.toGreedy.accepts w := hdom w (hcov w (List.Mem.head ws))
        rcases hacc with ⟨i, _, _⟩
        exact i.elim0
    subst hW_empty
    refine ⟨{ cuts := fun _ => Cut.top act.ord, mono := fun _ => Cut.le_refl _ }, ?_⟩
    intro w hw; cases hw
  | succ m' =>
    -- Pad `Cstrict.toGreedy` from `m' + 1 ≤ r` to `r` by repeating the largest cut.
    let Cpad : GreedyCutChain act r := {
      cuts := fun i =>
        if h : i.val < m' + 1 then Cstrict.cuts ⟨i.val, h⟩
        else Cstrict.cuts (Fin.last m')
      mono := fun {i j} hij => by
        split
        · next hi =>
          split
          · next hj => exact Cstrict.toGreedy.mono hij
          · next hnj => exact Cstrict.toGreedy.mono (Nat.le_of_lt_succ hi)
        · next hni =>
          split
          · next hj => omega
          · exact Cut.le_refl _
    }
    have h12 : ∀ i : Fin (m' + 1), ∃ j : Fin r, Cpad.cuts j = Cstrict.toGreedy.cuts i := by
      intro i
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hmle⟩, ?_⟩
      simp [Cpad, StrictGreedyCutChain.toGreedy, i.isLt]
    have h21 : ∀ j : Fin r, ∃ i : Fin (m' + 1), Cstrict.toGreedy.cuts i = Cpad.cuts j := by
      intro j
      change ∃ i : Fin (m' + 1), Cstrict.cuts i =
        (if h : j.val < m' + 1 then Cstrict.cuts ⟨j.val, h⟩ else Cstrict.cuts (Fin.last m'))
      split
      · next hj => exact ⟨⟨j.val, hj⟩, rfl⟩
      · exact ⟨Fin.last m', rfl⟩
    refine ⟨Cpad, ?_⟩
    intro w hw
    exact (greedyCutChain_same_image_equiv Cstrict.toGreedy Cpad h12 h21 w).1 (hdom w (hcov w hw))

-- -------- Main Part 2 Theorem: Exact 3-Way Equivalence & Min-Size Equality --------

/-- **Crown-Jewel Theorem 1 (`OrderCuts/Automata.md §二`)**:
    For every signed ordered action `act`, every nonnegative ordered semiring `S`
    (e.g. `Nat`, `Rat`, `ℝ`), every finite query set `W`, and every `r : Nat`,
    existence of an `r`-state Safe NFA, an `r`-cut Greedy Cut Chain, and an
    `r`-dimensional Nonnegative Matrix Representation are **EXACTLY EQUIVALENT**. -/
theorem theorem_ordercuts_three_way_equivalence {d : Nat} (act : SignedOrderAction d)
    {R : Type u} (S : PosSemiring R) (W : List (Word d)) (r : Nat) :
    ExistsSafeNFA act W r ↔
      ExistsGreedyCutChain act W r ∧ ExistsNonNegMatrixRep act S W r := by
  constructor
  · intro hA
    exact ⟨theorem_safeNFA_to_greedyCutChain hA, theorem_safeNFA_to_nonNegMatrixRep S hA⟩
  · rintro ⟨hC, _⟩
    exact theorem_greedyCutChain_to_safeNFA hC

/-- Explicit pairwise 3-way equivalence (including `Nat` specialization). -/
theorem theorem_ordercuts_three_way_pairwise {d : Nat} (act : SignedOrderAction d)
    {R : Type u} (S : PosSemiring R) (W : List (Word d)) (r : Nat) :
    (ExistsSafeNFA act W r ↔ ExistsGreedyCutChain act W r) ∧
    (ExistsGreedyCutChain act W r ↔ ExistsNonNegMatrixRep act S W r) ∧
    (ExistsSafeNFA act W r ↔ ExistsNonNegMatrixRep act S W r) := by
  have h1 : ExistsSafeNFA act W r ↔ ExistsGreedyCutChain act W r :=
    ⟨theorem_safeNFA_to_greedyCutChain, theorem_greedyCutChain_to_safeNFA⟩
  have h3 : ExistsSafeNFA act W r ↔ ExistsNonNegMatrixRep act S W r :=
    theorem_safeNFA_iff_nonNegMatrixRep S W
  exact ⟨h1, h1.symm.trans h3, h3⟩

/-- `r` is the minimum size for a predicate `P : Nat → Prop`. -/
def IsMinSize (P : Nat → Prop) (r : Nat) : Prop :=
  P r ∧ ∀ r', P r' → r ≤ r'

/-- Exact equality of minimum sizes across ALL FOUR models
    (`SafeNFA`, `GreedyCutChain`, `StrictGreedyCutChain`, `NonNegMatrixRep`). -/
theorem theorem_ordercuts_min_size_equality {d : Nat} (act : SignedOrderAction d)
    {R : Type u} (S : PosSemiring R) (W : List (Word d)) (r : Nat) :
    (IsMinSize (ExistsSafeNFA act W) r ↔ IsMinSize (ExistsGreedyCutChain act W) r) ∧
    (IsMinSize (ExistsSafeNFA act W) r ↔ IsMinSize (ExistsStrictGreedyCutChain act W) r) ∧
    (IsMinSize (ExistsSafeNFA act W) r ↔ IsMinSize (ExistsNonNegMatrixRep act S W) r) := by
  have hiff := theorem_ordercuts_three_way_pairwise act S W
  have hG : IsMinSize (ExistsSafeNFA act W) r ↔ IsMinSize (ExistsGreedyCutChain act W) r := by
    unfold IsMinSize
    constructor
    · rintro ⟨hr, hmin⟩
      exact ⟨(hiff r).1.1 hr, fun r' hr' => hmin r' ((hiff r').1.2 hr')⟩
    · rintro ⟨hr, hmin⟩
      exact ⟨(hiff r).1.2 hr, fun r' hr' => hmin r' ((hiff r').1.1 hr')⟩
  have hM : IsMinSize (ExistsSafeNFA act W) r ↔ IsMinSize (ExistsNonNegMatrixRep act S W) r := by
    unfold IsMinSize
    constructor
    · rintro ⟨hr, hmin⟩
      exact ⟨(hiff r).2.2.1 hr, fun r' hr' => hmin r' ((hiff r').2.2.2 hr')⟩
    · rintro ⟨hr, hmin⟩
      exact ⟨(hiff r).2.2.2 hr, fun r' hr' => hmin r' ((hiff r').2.2.1 hr')⟩
  have hS : IsMinSize (ExistsSafeNFA act W) r ↔ IsMinSize (ExistsStrictGreedyCutChain act W) r := by
    unfold IsMinSize
    constructor
    · rintro ⟨⟨A, hsafe, hcov⟩, hmin⟩
      rcases theorem_safeNFA_to_strictGreedyCutChain A hsafe with ⟨m, Cstrict, hmle, hdom⟩
      have hCcov : ∀ w ∈ W, Cstrict.toGreedy.accepts w := fun w hw => hdom w (hcov w hw)
      have hm_safe : ExistsSafeNFA act W m :=
        theorem_greedyCutChain_to_safeNFA ⟨Cstrict.toGreedy, hCcov⟩
      have hrm : r ≤ m := hmin m hm_safe
      have hmeq : m = r := Nat.le_antisymm hmle hrm
      subst hmeq
      refine ⟨⟨Cstrict, hCcov⟩, ?_⟩
      intro r' ⟨C', hC'cov⟩
      exact hmin r' (theorem_greedyCutChain_to_safeNFA ⟨C'.toGreedy, hC'cov⟩)
    · rintro ⟨⟨Cstrict, hcov⟩, hmin⟩
      have hr_safe : ExistsSafeNFA act W r :=
        theorem_greedyCutChain_to_safeNFA ⟨Cstrict.toGreedy, hcov⟩
      refine ⟨hr_safe, ?_⟩
      intro r' ⟨A', hsafe', hcov'⟩
      rcases theorem_safeNFA_to_strictGreedyCutChain A' hsafe' with ⟨m, Cm, hmle, hdom⟩
      have hrm : r ≤ m := hmin m ⟨Cm, fun w hw => hdom w (hcov' w hw)⟩
      exact Nat.le_trans hrm hmle
  exact ⟨hG, hS, hM⟩

/-- Non-vacuity: every single positive word `w ∈ P_d` has a SafeNFA of size `w.length + 1`,
    and every finite `W ⊆ P_d` has a finite SafeNFA (so the minimum size always exists!). -/
def chainNFA {d : Nat} (act : SignedOrderAction d) (w : Word d) : SafeNFA act (w.length + 1) where
  init i := i.val = 0
  accept i := i.val = w.length
  step i a j := ∃ h : i.val < w.length, j.val = i.val + 1 ∧ w.get ⟨i.val, h⟩ = a

theorem chainNFA_runFrom_iff {d : Nat} (act : SignedOrderAction d) (w : Word d) :
    ∀ (u : Word d) (i j : Fin (w.length + 1)),
      (chainNFA act w).runFrom i u j ↔
        j.val = i.val + u.length ∧ u = (w.drop i.val).take u.length := by
  intro u
  induction u with
  | nil =>
    intro i j
    simp only [SafeNFA.runFrom, List.length_nil, Nat.add_zero, List.take_zero]
    constructor
    · intro h; subst h; exact ⟨rfl, trivial⟩
    · rintro ⟨h, _⟩; exact Fin.ext h.symm
  | cons a u ih =>
    intro i j
    simp only [SafeNFA.runFrom, List.length_cons]
    constructor
    · rintro ⟨k, ⟨hlt, hk, ha⟩, hrest⟩
      rw [ih k j] at hrest
      rcases hrest with ⟨hj, hu⟩
      refine ⟨by omega, ?_⟩
      have hdrop : w.drop i.val = a :: w.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        congr 1
      rw [hdrop, List.take_succ_cons, ← hk, ← hu]
    · rintro ⟨hj, hu⟩
      have hlt : i.val < w.length := by
        have := j.isLt; omega
      have hdrop : w.drop i.val = w[i.val] :: w.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hdrop, List.take_succ_cons] at hu
      have hinj := List.cons.inj hu
      refine ⟨⟨i.val + 1, by omega⟩, ⟨hlt, rfl, hinj.1.symm⟩, ?_⟩
      rw [ih]
      exact ⟨by dsimp only; omega, hinj.2⟩

theorem chainNFA_accepts_iff {d : Nat} (act : SignedOrderAction d) (w u : Word d) :
    (chainNFA act w).accepts u ↔ u = w := by
  constructor
  · rintro ⟨q0, qf, h0, hrun, hf⟩
    dsimp [chainNFA] at h0 hf
    rw [chainNFA_runFrom_iff] at hrun
    rcases hrun with ⟨hlen, hu⟩
    rw [h0, Nat.zero_add] at hlen
    have hu_len : u.length = w.length := by omega
    rw [hu, h0, List.drop_zero, hu_len, List.take_length]
  · intro heq
    subst heq
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨u.length, Nat.lt_succ_self _⟩, rfl, ?_, rfl⟩
    rw [chainNFA_runFrom_iff]
    simp

/-- Disjoint union of two SafeNFAs preserves safety and unions their languages. -/
def unionNFA {d r1 r2 : Nat} {act : SignedOrderAction d}
    (A1 : SafeNFA act r1) (A2 : SafeNFA act r2) : SafeNFA act (r1 + r2) where
  init i :=
    if h : i.val < r1 then A1.init ⟨i.val, h⟩
    else A2.init ⟨i.val - r1, by omega⟩
  accept i :=
    if h : i.val < r1 then A1.accept ⟨i.val, h⟩
    else A2.accept ⟨i.val - r1, by omega⟩
  step i a j :=
    if hi : i.val < r1 then
      if hj : j.val < r1 then A1.step ⟨i.val, hi⟩ a ⟨j.val, hj⟩ else False
    else
      if hj : j.val < r1 then False
      else A2.step ⟨i.val - r1, by omega⟩ a ⟨j.val - r1, by omega⟩

theorem unionNFA_runFrom_left {d r1 r2 : Nat} {act : SignedOrderAction d}
    (A1 : SafeNFA act r1) (A2 : SafeNFA act r2) (u : Word d) :
    ∀ (i j : Fin (r1 + r2)) (hi : i.val < r1),
      (unionNFA A1 A2).runFrom i u j ↔
        ∃ hj : j.val < r1, A1.runFrom ⟨i.val, hi⟩ u ⟨j.val, hj⟩ := by
  induction u with
  | nil =>
    intro i j hi
    simp only [SafeNFA.runFrom]
    constructor
    · intro h; subst h; exact ⟨hi, rfl⟩
    · rintro ⟨hj, h⟩
      apply Fin.ext
      have hv := congrArg Fin.val h
      exact hv
  | cons a u ih =>
    intro i j hi
    simp only [SafeNFA.runFrom]
    constructor
    · rintro ⟨k, hst, hrest⟩
      dsimp [unionNFA] at hst
      rw [dif_pos hi] at hst
      split at hst
      · next hk =>
        rw [ih k j hk] at hrest
        rcases hrest with ⟨hj, hr1⟩
        exact ⟨hj, ⟨⟨k.val, hk⟩, hst, hr1⟩⟩
      · exact False.elim hst
    · rintro ⟨hj, ⟨k1, hst1, hr1⟩⟩
      let k : Fin (r1 + r2) := ⟨k1.val, Nat.lt_of_lt_of_le k1.isLt (Nat.le_add_right r1 r2)⟩
      refine ⟨k, ?_, ?_⟩
      · dsimp [unionNFA]; rw [dif_pos hi, dif_pos k1.isLt]; exact hst1
      · rw [ih k j k1.isLt]; exact ⟨hj, hr1⟩

theorem unionNFA_runFrom_right {d r1 r2 : Nat} {act : SignedOrderAction d}
    (A1 : SafeNFA act r1) (A2 : SafeNFA act r2) (u : Word d) :
    ∀ (i j : Fin (r1 + r2)) (hi : ¬ i.val < r1),
      (unionNFA A1 A2).runFrom i u j ↔
        ∃ hj : ¬ j.val < r1, A2.runFrom ⟨i.val - r1, by omega⟩ u ⟨j.val - r1, by omega⟩ := by
  induction u with
  | nil =>
    intro i j hi
    simp only [SafeNFA.runFrom]
    constructor
    · intro h; subst h; exact ⟨hi, rfl⟩
    · rintro ⟨hj, h⟩
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
  | cons a u ih =>
    intro i j hi
    simp only [SafeNFA.runFrom]
    constructor
    · rintro ⟨k, hst, hrest⟩
      dsimp [unionNFA] at hst
      rw [dif_neg hi] at hst
      split at hst
      · exact False.elim hst
      · next hnk =>
        rw [ih k j hnk] at hrest
        rcases hrest with ⟨hnj, hr2⟩
        exact ⟨hnj, ⟨⟨k.val - r1, by omega⟩, hst, hr2⟩⟩
    · rintro ⟨hnj, ⟨k2, hst2, hr2⟩⟩
      let k : Fin (r1 + r2) := ⟨r1 + k2.val, Nat.add_lt_add_left k2.isLt r1⟩
      have hnk : ¬ k.val < r1 := by dsimp [k]; omega
      refine ⟨k, ?_, ?_⟩
      · dsimp [unionNFA]; rw [dif_neg hi, dif_neg hnk]
        have hksub : (⟨k.val - r1, by omega⟩ : Fin r2) = k2 := by
          apply Fin.ext; dsimp [k]; omega
        rw [hksub]; exact hst2
      · rw [ih k j hnk]
        refine ⟨hnj, ?_⟩
        have hksub : (⟨k.val - r1, by omega⟩ : Fin r2) = k2 := by
          apply Fin.ext; dsimp [k]; omega
        rw [hksub]; exact hr2

theorem unionNFA_accepts_iff {d r1 r2 : Nat} {act : SignedOrderAction d}
    (A1 : SafeNFA act r1) (A2 : SafeNFA act r2) (u : Word d) :
    (unionNFA A1 A2).accepts u ↔ A1.accepts u ∨ A2.accepts u := by
  constructor
  · rintro ⟨q0, qf, h0, hrun, hf⟩
    by_cases hq0 : q0.val < r1
    · left
      dsimp [unionNFA] at h0; rw [dif_pos hq0] at h0
      rw [unionNFA_runFrom_left A1 A2 u q0 qf hq0] at hrun
      rcases hrun with ⟨hqf, hr1⟩
      dsimp [unionNFA] at hf; rw [dif_pos hqf] at hf
      exact ⟨⟨q0.val, hq0⟩, ⟨qf.val, hqf⟩, h0, hr1, hf⟩
    · right
      dsimp [unionNFA] at h0; rw [dif_neg hq0] at h0
      rw [unionNFA_runFrom_right A1 A2 u q0 qf hq0] at hrun
      rcases hrun with ⟨hqf, hr2⟩
      dsimp [unionNFA] at hf; rw [dif_neg hqf] at hf
      exact ⟨⟨q0.val - r1, by omega⟩, ⟨qf.val - r1, by omega⟩, h0, hr2, hf⟩
  · rintro (⟨q0, qf, h0, hr1, hf⟩ | ⟨q0, qf, h0, hr2, hf⟩)
    · let i0 : Fin (r1 + r2) := ⟨q0.val, Nat.lt_of_lt_of_le q0.isLt (Nat.le_add_right r1 r2)⟩
      let if_ : Fin (r1 + r2) := ⟨qf.val, Nat.lt_of_lt_of_le qf.isLt (Nat.le_add_right r1 r2)⟩
      refine ⟨i0, if_, ?_, ?_, ?_⟩
      · dsimp [unionNFA]; rw [dif_pos q0.isLt]; exact h0
      · rw [unionNFA_runFrom_left A1 A2 u i0 if_ q0.isLt]; exact ⟨qf.isLt, hr1⟩
      · dsimp [unionNFA]; rw [dif_pos qf.isLt]; exact hf
    · let i0 : Fin (r1 + r2) := ⟨r1 + q0.val, Nat.add_lt_add_left q0.isLt r1⟩
      let if_ : Fin (r1 + r2) := ⟨r1 + qf.val, Nat.add_lt_add_left qf.isLt r1⟩
      have hn0 : ¬ i0.val < r1 := by dsimp [i0]; omega
      have hnf : ¬ if_.val < r1 := by dsimp [if_]; omega
      have hs0 : (⟨i0.val - r1, by omega⟩ : Fin r2) = q0 := by apply Fin.ext; dsimp [i0]; omega
      have hsf : (⟨if_.val - r1, by omega⟩ : Fin r2) = qf := by apply Fin.ext; dsimp [if_]; omega
      refine ⟨i0, if_, ?_, ?_, ?_⟩
      · dsimp [unionNFA]; rw [dif_neg hn0, hs0]; exact h0
      · rw [unionNFA_runFrom_right A1 A2 u i0 if_ hn0]; refine ⟨hnf, ?_⟩; rw [hs0, hsf]; exact hr2
      · dsimp [unionNFA]; rw [dif_neg hnf, hsf]; exact hf

/-- Every finite query set `W ⊆ P_d` admits a finite `SafeNFA` (so a minimum size exists). -/
theorem theorem_finite_pos_lang_has_safeNFA {d : Nat} (act : SignedOrderAction d)
    (W : List (Word d)) (hW : ∀ w ∈ W, PosLang act w) :
    ∃ r : Nat, ExistsSafeNFA act W r := by
  induction W with
  | nil =>
    refine ⟨0, { init := fun i => i.elim0, accept := fun i => i.elim0, step := fun i _ _ => i.elim0 }, ?_, ?_⟩
    · intro u ⟨q0, _⟩; exact q0.elim0
    · intro w hw; cases hw
  | cons w ws ih =>
    have hws : ∀ u ∈ ws, PosLang act u := fun u hu => hW u (List.Mem.tail w hu)
    rcases ih hws with ⟨r2, A2, hsafe2, hcov2⟩
    let A1 := chainNFA act w
    refine ⟨(w.length + 1) + r2, unionNFA A1 A2, ?_, ?_⟩
    · intro u hacc
      rw [unionNFA_accepts_iff] at hacc
      cases hacc with
      | inl h1 =>
        rw [chainNFA_accepts_iff] at h1
        subst h1
        exact hW u (List.Mem.head ws)
      | inr h2 => exact hsafe2 u h2
    · intro u hu
      rw [unionNFA_accepts_iff]
      cases hu with
      | head => exact Or.inl ((chainNFA_accepts_iff act w w).2 rfl)
      | tail _ hu' => exact Or.inr (hcov2 u hu')

/-- Every finite `W ⊆ P_d` has a well-defined minimum size `r*` simultaneously realizing
    all four models (`SafeNFA`, `GreedyCutChain`, `StrictGreedyCutChain`, `NonNegMatrixRep`). -/
theorem theorem_ordercuts_min_size_exists_and_equal {d : Nat} (act : SignedOrderAction d)
    {R : Type u} (S : PosSemiring R) (W : List (Word d)) (hW : ∀ w ∈ W, PosLang act w) :
    ∃ r : Nat,
      IsMinSize (ExistsSafeNFA act W) r ∧
      IsMinSize (ExistsGreedyCutChain act W) r ∧
      IsMinSize (ExistsStrictGreedyCutChain act W) r ∧
      IsMinSize (ExistsNonNegMatrixRep act S W) r := by
  open Classical in
  have hex := theorem_finite_pos_lang_has_safeNFA act W hW
  have hwell : ∀ n : Nat, ExistsSafeNFA act W n → ∃ r, IsMinSize (ExistsSafeNFA act W) r := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hlt : ∃ m < n, ExistsSafeNFA act W m
      · rcases hlt with ⟨m, hmn, hm⟩
        exact ih m hmn hm
      · refine ⟨n, hn, ?_⟩
        intro r' hr'
        apply Classical.byContradiction
        intro hgt
        exact hlt ⟨r', by omega, hr'⟩
  rcases hex with ⟨n, hn⟩
  rcases hwell n hn with ⟨r, hr⟩
  have heq := theorem_ordercuts_min_size_equality act S W r
  exact ⟨r, hr, heq.1.1 hr, heq.2.1.1 hr, heq.2.2.1 hr⟩

end Part2ThreeWayEquiv

-- ============================================================================
-- Section 3 (Part 3): Concrete Timestamped Stack Semantics & `k = 1` Soundness
-- ============================================================================

section Part3ConcreteStackAndK1

/-- Lexicographic point order on stacks (`List Nat`):
    smaller symbol = larger point (`0 > 1 > 2 > ... > ∞`), empty sentinel `[]` is smallest. -/
def stackLe : List Nat → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => b < a ∨ (a = b ∧ stackLe as bs)

theorem stackLe_refl (s : List Nat) : stackLe s s := by
  induction s with
  | nil => trivial
  | cons a as ih => exact Or.inr ⟨rfl, ih⟩

theorem stackLe_trans {s1 s2 s3 : List Nat}
    (h12 : stackLe s1 s2) (h23 : stackLe s2 s3) : stackLe s1 s3 := by
  induction s1 generalizing s2 s3 with
  | nil => trivial
  | cons a as ih =>
    cases s2 with
    | nil => exact False.elim h12
    | cons b bs =>
      cases s3 with
      | nil => exact False.elim h23
      | cons c cs =>
        rcases h12 with hba | ⟨hab, h12'⟩
        · rcases h23 with hcb | ⟨hbc, _⟩
          · exact Or.inl (Nat.lt_trans hcb hba)
          · subst hbc; exact Or.inl hba
        · subst hab
          rcases h23 with hca | ⟨hac, h23'⟩
          · exact Or.inl hca
          · subst hac; exact Or.inr ⟨rfl, ih h12' h23'⟩

theorem stackLe_antisymm {s1 s2 : List Nat}
    (h12 : stackLe s1 s2) (h21 : stackLe s2 s1) : s1 = s2 := by
  induction s1 generalizing s2 with
  | nil =>
    cases s2 with
    | nil => rfl
    | cons _ _ => exact False.elim h21
  | cons a as ih =>
    cases s2 with
    | nil => exact False.elim h12
    | cons b bs =>
      rcases h12 with hba | ⟨hab, h12'⟩
      · rcases h21 with hab | ⟨hba', _⟩
        · omega
        · omega
      · subst hab
        rcases h21 with haa | ⟨_, h21'⟩
        · omega
        · exact congrArg (a :: ·) (ih h12' h21')

theorem stackLe_total (s1 s2 : List Nat) : stackLe s1 s2 ∨ stackLe s2 s1 := by
  induction s1 generalizing s2 with
  | nil => exact Or.inl trivial
  | cons a as ih =>
    cases s2 with
    | nil => exact Or.inr trivial
    | cons b bs =>
      by_cases h1 : b < a
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : a < b
        · exact Or.inr (Or.inl h2)
        · have heq : a = b := by omega
          subst heq
          cases ih bs with
          | inl h => exact Or.inl (Or.inr ⟨rfl, h⟩)
          | inr h => exact Or.inr (Or.inr ⟨rfl, h⟩)

theorem stackLe_zero_prepend (s : List Nat) : stackLe s (0 :: s) := by
  induction s with
  | nil => trivial
  | cons a as ih =>
    cases a with
    | zero => exact Or.inr ⟨rfl, ih⟩
    | succ a' => exact Or.inl (Nat.zero_lt_succ a')

theorem stackLe_append_zero (s : List Nat) : stackLe s (s ++ [0]) := by
  induction s with
  | nil => trivial
  | cons a as ih => exact Or.inr ⟨rfl, ih⟩

theorem stackLe_append_zero_ne (s : List Nat) : s ≠ s ++ [0] := by
  intro h
  have hlen := congrArg List.length h
  simp at hlen

/-- Valid stack invariant 1: nonempty and ends with `0`. -/
def EndsZero : List Nat → Prop
  | [] => False
  | [x] => x = 0
  | _ :: y :: ys => EndsZero (y :: ys)

theorem endsZero_cons_of_endsZero {x : Nat} {xs : List Nat} (h : EndsZero xs) :
    EndsZero (x :: xs) := by
  cases xs with
  | nil => exact False.elim h
  | cons _ _ => exact h

theorem endsZero_tail_of_pos {x : Nat} {xs : List Nat} (hx : x ≠ 0) (h : EndsZero (x :: xs)) :
    EndsZero xs := by
  cases xs with
  | nil => exact False.elim (hx h)
  | cons _ _ => exact h

theorem endsZero_append_zero (s : List Nat) : EndsZero (s ++ [0]) := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs => exact ih

/-- Valid stack invariant 2: every contiguous run of positive timestamps is weakly decreasing
    (`a ≥ 1, b ≥ 1 ⇒ b ≤ a`), matching the nested polynomial encoding (`OrderCuts/Automata.md §四`). -/
def NoAscPos : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (a = 0 ∨ b = 0 ∨ b ≤ a) ∧ NoAscPos (b :: rest)

theorem noAscPos_tail {a : Nat} {s : List Nat} (h : NoAscPos (a :: s)) : NoAscPos s := by
  cases s with
  | nil => trivial
  | cons _ _ => exact h.2

theorem noAscPos_zero_cons {s : List Nat} (h : NoAscPos s) : NoAscPos (0 :: s) := by
  cases s with
  | nil => trivial
  | cons _ _ => exact ⟨Or.inl rfl, h⟩

theorem noAscPos_append_zero {s : List Nat} (he : EndsZero s) (hn : NoAscPos s) :
    NoAscPos (s ++ [0]) := by
  induction s with
  | nil => exact False.elim he
  | cons a as ih =>
    cases as with
    | nil =>
      have : a = 0 := he
      subst this
      exact ⟨Or.inl rfl, trivial⟩
    | cons b bs =>
      exact ⟨hn.1, ih he hn.2⟩

theorem stackLe_pos_prepend {e : Nat} (he : 1 ≤ e) {s : List Nat}
    (hz : EndsZero s) (hn : NoAscPos (e :: s)) :
    stackLe (e :: s) s := by
  induction s with
  | nil => exact False.elim hz
  | cons a rest ih =>
    rcases hn with ⟨hpair, hrest⟩
    by_cases hlt : a < e
    · exact Or.inl hlt
    · have haeq : a = e := by
        rcases hpair with h0 | ha0 | hle
        · omega
        · omega
        · omega
      subst haeq
      refine Or.inr ⟨rfl, ih (endsZero_tail_of_pos (by omega) hz) hrest⟩

/-- A valid timestamped stack. -/
def StackOK (s : List Nat) : Prop := EndsZero s ∧ NoAscPos s

abbrev ValidStack := { s : List Nat // StackOK s }

def baseStack : ValidStack := ⟨[0], ⟨rfl, trivial⟩⟩

def validStackOrder : TotalOrder ValidStack where
  le s1 s2 := stackLe s1.val s2.val
  refl s := stackLe_refl s.val
  trans h12 h23 := stackLe_trans h12 h23
  antisymm h12 h21 := Subtype.ext (stackLe_antisymm h12 h21)
  total s1 s2 := stackLe_total s1.val s2.val

/-- Concrete positive atomic action `X_e` (`e ≥ 1`) on timestamped stacks
    (`PrefixTheory/README.md`, `OrderCuts/Automata.md §四`). -/
def stepPosList (e : Nat) : List Nat → List Nat
  | [] => []
  | [0] => [e, 0]
  | 0 :: h :: tail =>
      if h < e then h :: tail
      else if h = e then e :: 0 :: tail
      else e :: 0 :: h :: tail
  | (h + 1) :: tail =>
      if e < h + 1 then (h + 1) :: tail
      else e :: (h + 1) :: tail

/-- Concrete negative atomic action `X_e⁻¹` (`e ≥ 1`), inspecting at most 3 top symbols
    (`OrderCuts/Automata.md §三`). -/
def stepNegList (e : Nat) : List Nat → List Nat
  | [] => []
  | h :: rest =>
      if h < e then 0 :: h :: rest
      else if e < h then h :: rest
      else
        match rest with
        | [] => []
        | [0] => [0]
        | 0 :: k :: tail =>
            if k ≤ e then 0 :: e :: k :: tail
            else 0 :: k :: tail
        | (k + 1) :: tail => (k + 1) :: tail

theorem stepPosList_ok {e : Nat} (he : 1 ≤ e) {s : List Nat} (hs : StackOK s) :
    StackOK (stepPosList e s) := by
  rcases hs with ⟨hz, hn⟩
  cases s with
  | nil => exact False.elim hz
  | cons a rest =>
    cases a with
    | zero =>
      cases rest with
      | nil =>
        simp only [stepPosList]
        exact ⟨rfl, ⟨Or.inr (Or.inl rfl), trivial⟩⟩
      | cons h tail =>
        simp only [stepPosList]
        split
        · exact ⟨hz, noAscPos_tail hn⟩
        · split
          · next heq =>
            subst heq
            have htz : EndsZero tail := endsZero_tail_of_pos (by omega) hz
            exact ⟨endsZero_cons_of_endsZero (endsZero_cons_of_endsZero htz),
              ⟨Or.inr (Or.inl rfl), noAscPos_zero_cons (noAscPos_tail (noAscPos_tail hn))⟩⟩
          · exact ⟨endsZero_cons_of_endsZero hz, ⟨Or.inr (Or.inl rfl), hn⟩⟩
    | succ h' =>
      simp only [stepPosList]
      split
      · exact ⟨hz, hn⟩
      · next hle =>
        exact ⟨endsZero_cons_of_endsZero hz, ⟨Or.inr (Or.inr (by omega)), hn⟩⟩

theorem stepNegList_ok {e : Nat} (he : 1 ≤ e) {s : List Nat} (hs : StackOK s) :
    StackOK (stepNegList e s) := by
  rcases hs with ⟨hz, hn⟩
  cases s with
  | nil => exact False.elim hz
  | cons h rest =>
    simp only [stepNegList]
    split
    · exact ⟨endsZero_cons_of_endsZero hz, noAscPos_zero_cons hn⟩
    · split
      · exact ⟨hz, hn⟩
      · next hge1 hge2 =>
        have hhe : h = e := by omega
        subst hhe
        cases rest with
        | nil =>
          have : h = 0 := hz
          omega
        | cons r rs =>
          cases r with
          | zero =>
            cases rs with
            | nil => exact ⟨rfl, trivial⟩
            | cons k tail =>
              dsimp only
              split
              · next hkle =>
                exact ⟨endsZero_cons_of_endsZero (endsZero_cons_of_endsZero hz),
                  ⟨Or.inl rfl, ⟨Or.inr (Or.inr hkle), noAscPos_tail (noAscPos_tail hn)⟩⟩⟩
              · exact ⟨endsZero_cons_of_endsZero hz,
                  noAscPos_zero_cons (noAscPos_tail (noAscPos_tail hn))⟩
          | succ k' =>
            exact ⟨hz, noAscPos_tail hn⟩

theorem stepNegList_stepPosList {e : Nat} (he : 1 ≤ e) {s : List Nat} (hs : StackOK s) :
    stepNegList e (stepPosList e s) = s := by
  rcases hs with ⟨hz, hn⟩
  cases s with
  | nil => exact False.elim hz
  | cons a rest =>
    cases a with
    | zero =>
      cases rest with
      | nil =>
        simp [stepPosList, stepNegList]
      | cons h tail =>
        simp only [stepPosList]
        split
        · next hlt =>
          simp [stepNegList, hlt]
        · split
          · next hge heq =>
            subst heq
            cases tail with
            | nil =>
              have : h = 0 := hz
              omega
            | cons k ks =>
              have hpair : h = 0 ∨ k = 0 ∨ k ≤ h := (noAscPos_tail hn).1
              have hkle : k ≤ h := by
                rcases hpair with h0 | hk0 | hle <;> omega
              simp [stepNegList, hkle]
          · next hge hne =>
            have hgt : e < h := by omega
            have hngt : ¬ (h ≤ e) := by omega
            simp [stepNegList, hngt]
    | succ h' =>
      simp only [stepPosList]
      split
      · next hlt =>
        have hnlt : ¬ (h' + 1 < e) := by omega
        simp [stepNegList, hlt, hnlt]
      · next hnlt =>
        simp [stepNegList]

theorem stepPosList_stepNegList {e : Nat} (he : 1 ≤ e) {s : List Nat} (hs : StackOK s) :
    stepPosList e (stepNegList e s) = s := by
  rcases hs with ⟨hz, hn⟩
  cases s with
  | nil => exact False.elim hz
  | cons h rest =>
    simp only [stepNegList]
    split
    · next hlt =>
      simp [stepPosList, hlt]
    · split
      · next hnlt hgt =>
        cases h with
        | zero => omega
        | succ h' => simp [stepPosList, hgt]
      · next hnlt hngt =>
        have hhe : h = e := by omega
        subst hhe
        cases rest with
        | nil =>
          have : h = 0 := hz
          omega
        | cons r rs =>
          cases r with
          | zero =>
            cases rs with
            | nil =>
              simp [stepPosList]
            | cons k tail =>
              dsimp only
              split
              · next hkle =>
                simp [stepPosList]
              · next hnkle =>
                have hgt1 : ¬ (k < h) := by omega
                have hgt2 : k ≠ h := by omega
                simp [stepPosList, hgt1, hgt2]
          | succ k' =>
            have hpair : h = 0 ∨ k' + 1 = 0 ∨ k' + 1 ≤ h := hn.1
            have hkle : ¬ (h < k' + 1) := by
              rcases hpair with h0 | hk0 | hle <;> omega
            simp [stepPosList, hkle]

theorem stepPosList_mono {e : Nat} (he : 1 ≤ e) {s1 s2 : List Nat}
    (h1 : StackOK s1) (h2 : StackOK s2) (hle : stackLe s1 s2) :
    stackLe (stepPosList e s1) (stepPosList e s2) := by
  rcases h1 with ⟨hz1, hn1⟩
  rcases h2 with ⟨hz2, hn2⟩
  cases s1 with
  | nil => exact False.elim hz1
  | cons a1 t1 =>
    cases s2 with
    | nil => exact False.elim hz2
    | cons a2 t2 =>
      cases a1 with
      | zero =>
        cases a2 with
        | zero =>
          have ht : stackLe t1 t2 := by
            rcases hle with hlt | ⟨_, ht⟩
            · omega
            · exact ht
          cases t1 with
          | nil =>
            cases t2 with
            | nil => exact stackLe_refl _
            | cons h2 r2 =>
              simp only [stepPosList]
              split
              · exact Or.inl ‹h2 < e›
              · split
                · refine Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
                  cases r2 with
                  | nil =>
                    have : h2 = 0 := hz2
                    omega
                  | cons _ _ => trivial
                · exact Or.inr ⟨rfl, Or.inr ⟨rfl, trivial⟩⟩
          | cons h1 r1 =>
            cases t2 with
            | nil => exact False.elim ht
            | cons h2 r2 =>
              simp only [stepPosList]
              rcases ht with h21 | ⟨heqh, hr⟩
              · split
                · next h1lt =>
                  have h2lt : h2 < e := Nat.lt_trans h21 h1lt
                  rw [if_pos h2lt]
                  exact Or.inl h21
                · split
                  · next h1ge h1eq =>
                    subst h1eq
                    rw [if_pos h21]
                    exact Or.inl h21
                  · next h1ge h1ne =>
                    split
                    · next h2lt => exact Or.inl h2lt
                    · split
                      · next h2ge h2eq =>
                        subst h2eq
                        cases r2 with
                        | nil =>
                          have : h2 = 0 := hz2
                          omega
                        | cons k2 ks2 =>
                          have hp2 : h2 = 0 ∨ k2 = 0 ∨ k2 ≤ h2 := (noAscPos_tail hn2).1
                          have hk2lt : k2 < h1 := by rcases hp2 with _ | _ | _ <;> omega
                          exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hk2lt⟩⟩
                      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h21⟩⟩
              · subst heqh
                split
                · exact Or.inr ⟨rfl, hr⟩
                · split
                  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, hr⟩⟩
                  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, hr⟩⟩⟩
        | succ h2' =>
          rcases hle with hlt | ⟨heq, _⟩ <;> omega
      | succ h1' =>
        cases a2 with
        | zero =>
          cases t2 with
          | nil =>
            simp only [stepPosList]
            split
            · next h1gt => exact Or.inl h1gt
            · exact Or.inr ⟨rfl, Or.inl (Nat.zero_lt_succ h1')⟩
          | cons h2 r2 =>
            simp only [stepPosList]
            split
            · next h1gt =>
              split
              · next h2lt => exact Or.inl (Nat.lt_trans h2lt h1gt)
              · split
                · exact Or.inl h1gt
                · exact Or.inl h1gt
            · next h1le =>
              split
              · next h2lt => exact Or.inl h2lt
              · split
                · exact Or.inr ⟨rfl, Or.inl (Nat.zero_lt_succ h1')⟩
                · exact Or.inr ⟨rfl, Or.inl (Nat.zero_lt_succ h1')⟩
        | succ h2' =>
          simp only [stepPosList]
          rcases hle with h21 | ⟨heqh, ht⟩
          · split
            · next h1gt =>
              split
              · exact Or.inl h21
              · exact Or.inl h1gt
            · next h1le =>
              have h2le : ¬ (e < h2' + 1) := by omega
              rw [if_neg h2le]
              exact Or.inr ⟨rfl, Or.inl h21⟩
          · have : h1' = h2' := Nat.succ.inj heqh
            subst this
            split
            · exact Or.inr ⟨rfl, ht⟩
            · exact Or.inr ⟨rfl, Or.inr ⟨rfl, ht⟩⟩

theorem stepNegList_mono {e : Nat} (he : 1 ≤ e) {s1 s2 : List Nat}
    (h1 : StackOK s1) (h2 : StackOK s2) (hle : stackLe s1 s2) :
    stackLe (stepNegList e s1) (stepNegList e s2) := by
  cases stackLe_total (stepNegList e s1) (stepNegList e s2) with
  | inl h => exact h
  | inr hrev =>
    have hpos := stepPosList_mono he (stepNegList_ok he h2) (stepNegList_ok he h1) hrev
    rw [stepPosList_stepNegList he h2, stepPosList_stepNegList he h1] at hpos
    have heq := stackLe_antisymm hle hpos
    subst heq
    exact stackLe_refl _

def stepPosAut (e : Nat) (he : 1 ≤ e) : OrderAut validStackOrder where
  toFun s := ⟨stepPosList e s.val, stepPosList_ok he s.property⟩
  invFun s := ⟨stepNegList e s.val, stepNegList_ok he s.property⟩
  left_inv s := Subtype.ext (stepNegList_stepPosList he s.property)
  right_inv s := Subtype.ext (stepPosList_stepNegList he s.property)
  mono := fun {x y} h => stepPosList_mono he x.property y.property h
  inv_mono := fun {x y} h => stepNegList_mono he x.property y.property h

def stepNegAut (e : Nat) (he : 1 ≤ e) : OrderAut validStackOrder :=
  (stepPosAut e he).symm

/-- Concrete timestamped stack `SignedOrderAction d`, directly instantiating Part 1!
    Generator `e : Fin d` acts as timestamp `e.val + 1 ≥ 1`. -/
def concreteStackAction (d : Nat) : SignedOrderAction d where
  X := ValidStack
  ord := validStackOrder
  base := baseStack
  gen e := stepPosAut (e.val + 1) (Nat.succ_le_succ (Nat.zero_le e.val))

/-- **Pointwise Generator Monotonicity (`OrderCuts/Automata.md §四`)**:
    `X_1 ≥ X_2 ≥ ... ≥ X_d` and `X_1⁻¹ ≤ X_2⁻¹ ≤ ... ≤ X_d⁻¹` on ALL valid stacks. -/
theorem theorem_concrete_generator_monotone {e1 e2 : Nat}
    (h1 : 1 ≤ e1) (h12 : e1 ≤ e2) {s : List Nat} (hs : StackOK s) :
    stackLe (stepPosList e2 s) (stepPosList e1 s) ∧
    stackLe (stepNegList e1 s) (stepNegList e2 s) := by
  have h2 : 1 ≤ e2 := Nat.le_trans h1 h12
  have hpos : ∀ {t : List Nat}, StackOK t → stackLe (stepPosList e2 t) (stepPosList e1 t) := by
    intro t ht
    rcases ht with ⟨hz, hn⟩
    cases t with
    | nil => exact False.elim hz
    | cons a rest =>
      cases a with
      | zero =>
        cases rest with
        | nil =>
          simp only [stepPosList]
          by_cases heq : e1 = e2
          · subst heq; exact stackLe_refl _
          · exact Or.inl (Nat.lt_of_le_of_ne h12 heq)
        | cons h tail =>
          simp only [stepPosList]
          by_cases hlt1 : h < e1
          · have hlt2 : h < e2 := Nat.lt_of_lt_of_le hlt1 h12
            rw [if_pos hlt2, if_pos hlt1]
            exact stackLe_refl _
          · by_cases heq1 : h = e1
            · subst heq1
              rw [if_neg hlt1, if_pos rfl]
              by_cases heq12 : h = e2
              · subst heq12
                rw [if_neg hlt1, if_pos rfl]
                exact stackLe_refl _
              · have hlt2 : h < e2 := Nat.lt_of_le_of_ne h12 heq12
                rw [if_pos hlt2]
                exact Or.inr ⟨rfl, stackLe_zero_prepend tail⟩
            · have hgt1 : e1 < h := by omega
              rw [if_neg hlt1, if_neg heq1]
              split
              · next hlt2 => exact Or.inl hgt1
              · split
                · next _ heq2 => subst heq2; exact Or.inl hgt1
                · next _ hne2 =>
                  by_cases heq12 : e1 = e2
                  · subst heq12; exact stackLe_refl _
                  · exact Or.inl (Nat.lt_of_le_of_ne h12 heq12)
      | succ h' =>
        simp only [stepPosList]
        by_cases h1lt : e1 < h' + 1
        · rw [if_pos h1lt]
          split
          · exact stackLe_refl _
          · next h2ge =>
            have hle2 : h' + 1 ≤ e2 := by omega
            have hok : NoAscPos (e2 :: (h' + 1) :: rest) :=
              ⟨Or.inr (Or.inr hle2), hn⟩
            exact stackLe_pos_prepend h2 hz hok
        · have h2ge : ¬ (e2 < h' + 1) := by omega
          rw [if_neg h1lt, if_neg h2ge]
          by_cases heq12 : e1 = e2
          · subst heq12; exact stackLe_refl _
          · exact Or.inl (Nat.lt_of_le_of_ne h12 heq12)
  refine ⟨hpos hs, ?_⟩
  have hneg_ok : StackOK (stepNegList e2 s) := stepNegList_ok h2 hs
  have hmid : stackLe s (stepPosList e1 (stepNegList e2 s)) := by
    have hp := hpos hneg_ok
    rwa [stepPosList_stepNegList h2 hs] at hp
  have hfin := stepNegList_mono h1 hs (stepPosList_ok h1 hneg_ok) hmid
  rwa [stepNegList_stepPosList h1 hneg_ok] at hfin

-- ---------------- Concrete `k = 1` Blind Cut Automaton ----------------

/-- Concrete `k = 1` cut state `(c, h)`:
    - `(c, none)`   represents `0^c` (with `(0, none) = ⊥`, `(1, none) = [0] = o`)
    - `(c, some h)` represents `0^c h^∞` (for `1 ≤ h`). -/
abbrev K1State := Nat × Option Nat

def k1Valid (st : K1State) : Prop :=
  match st.2 with
  | none => True
  | some h => 1 ≤ h

/-- Exact lower-bound predicate `cut(st) ≤ s` on concrete stacks `s`. -/
def k1LowerBound (st : K1State) (s : List Nat) : Prop :=
  match st with
  | (c, none) => ∃ rest, s = List.replicate c 0 ++ rest
  | (c, some h) => ∃ k rest, s = List.replicate c 0 ++ (k :: rest) ∧ k ≤ h

theorem k1LowerBound_mono_stack {st : K1State} {s1 s2 : List Nat}
    (hlb : k1LowerBound st s1) (hle : stackLe s1 s2) :
    k1LowerBound st s2 := by
  rcases st with ⟨c, h⟩
  cases h with
  | none =>
    rcases hlb with ⟨rest, hs1⟩
    subst hs1
    induction c generalizing s2 with
    | zero => exact ⟨s2, rfl⟩
    | succ c ih =>
      cases s2 with
      | nil => exact False.elim hle
      | cons b bs =>
        rcases hle with hlt | ⟨hb0, hrest⟩
        · omega
        · subst hb0
          rcases ih hrest with ⟨r2, hr2⟩
          exact ⟨r2, by simp [List.replicate_succ, hr2]⟩
  | some h =>
    rcases hlb with ⟨k, rest, hs1, hkh⟩
    subst hs1
    induction c generalizing s2 with
    | zero =>
      cases s2 with
      | nil => exact False.elim hle
      | cons b bs =>
        rcases hle with hlt | ⟨hbk, _⟩
        · exact ⟨b, bs, rfl, by omega⟩
        · subst hbk; exact ⟨k, bs, rfl, hkh⟩
    | succ c ih =>
      cases s2 with
      | nil => exact False.elim hle
      | cons b bs =>
        rcases hle with hlt | ⟨hb0, hrest⟩
        · omega
        · subst hb0
          rcases ih hrest with ⟨k2, r2, hr2, hk2⟩
          exact ⟨k2, r2, by simp [List.replicate_succ, hr2], hk2⟩

/-- Embed every `K1State` canonically into the Dedekind completion `Cut validStackOrder`. -/
def k1Cut (st : K1State) : Cut validStackOrder where
  mem x := ∀ y : ValidStack, k1LowerBound st y.val → stackLe x.val y.val
  down hxy hy z hz := stackLe_trans hxy (hy z hz)

theorem stackLe_replicate_zero_iff (c : Nat) (s : List Nat) :
    stackLe (List.replicate c 0) s ↔ ∃ rest, s = List.replicate c 0 ++ rest := by
  induction c generalizing s with
  | zero => exact ⟨fun _ => ⟨s, rfl⟩, fun _ => trivial⟩
  | succ c ih =>
    cases s with
    | nil =>
      simp only [List.replicate_succ, stackLe, List.cons_append]
      exact ⟨False.elim, fun ⟨_, h⟩ => by cases h⟩
    | cons b bs =>
      simp only [List.replicate_succ, stackLe, List.cons_append]
      constructor
      · intro h
        rcases h with hlt | ⟨hb0, hrest⟩
        · omega
        · subst hb0
          rcases (ih bs).1 hrest with ⟨r, hr⟩
          exact ⟨r, by rw [hr]⟩
      · rintro ⟨r, hr⟩
        have hinj := List.cons.inj hr
        rw [hinj.1]
        exact Or.inr ⟨rfl, (ih bs).2 ⟨r, hinj.2⟩⟩

theorem replicate_zero_ok {c : Nat} (hc : 1 ≤ c) : StackOK (List.replicate c 0) := by
  induction c with
  | zero => omega
  | succ c' ih =>
    cases c' with
    | zero => exact ⟨rfl, trivial⟩
    | succ c'' =>
      have hsub := ih (Nat.succ_le_succ (Nat.zero_le c''))
      exact ⟨endsZero_cons_of_endsZero hsub.1, noAscPos_zero_cons hsub.2⟩

theorem replicate_zero_pos_zero_ok (c h : Nat) :
    StackOK (List.replicate c 0 ++ [h, 0]) := by
  induction c with
  | zero => exact ⟨rfl, ⟨Or.inr (Or.inl rfl), trivial⟩⟩
  | succ c ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact ⟨endsZero_cons_of_endsZero ih.1, noAscPos_zero_cons ih.2⟩

/-- Exact equivalence between `Cut.le (k1Cut st) (Cut.ofPoint s)` and `k1LowerBound st s`. -/
theorem k1Cut_le_ofPoint_iff {st : K1State} (hv : k1Valid st) (s : ValidStack) :
    Cut.le (k1Cut st) (Cut.ofPoint validStackOrder s) ↔ k1LowerBound st s.val := by
  constructor
  · intro hcut
    rcases st with ⟨c, hopt⟩
    cases hopt with
    | none =>
      cases c with
      | zero => exact ⟨s.val, rfl⟩
      | succ c' =>
        let z : ValidStack := ⟨List.replicate (c' + 1) 0, replicate_zero_ok (Nat.succ_le_succ (Nat.zero_le _))⟩
        have hz_mem : (k1Cut (c' + 1, none)).mem z := by
          intro y hy
          exact (stackLe_replicate_zero_iff (c' + 1) y.val).2 hy
        have hzs : stackLe z.val s.val := hcut z hz_mem
        exact (stackLe_replicate_zero_iff (c' + 1) s.val).1 hzs
    | some h =>
      open Classical in
      apply Classical.byContradiction
      intro hnlb
      -- Build a valid stack `w` strictly larger than `s` that is STILL ≤ every `y ≥ (c, some h)`.
      have h_le_all : ∀ (w : ValidStack), (¬ k1LowerBound (c, some h) w.val) →
          (k1Cut (c, some h)).mem w := by
        intro w hnw y hy
        cases stackLe_total w.val y.val with
        | inl hwy => exact hwy
        | inr hyw => exact False.elim (hnw (k1LowerBound_mono_stack hy hyw))
      -- Case 1: `s` has `< c` leading zeros (so `¬ k1LowerBound (c, none) s.val`).
      by_cases hc0 : k1LowerBound (c, none) s.val
      · rcases hc0 with ⟨rest, hs_eq⟩
        cases rest with
        | nil =>
          -- `s.val = 0^c`; pick `w = 0^c ++ [h + 1, 0]`!
          let w : ValidStack := ⟨List.replicate c 0 ++ [h + 1, 0], replicate_zero_pos_zero_ok c (h + 1)⟩
          have hnw : ¬ k1LowerBound (c, some h) w.val := by
            rintro ⟨k, r, hweq, hkh⟩
            have hdrop := List.append_cancel_left hweq
            have hk := (List.cons.inj hdrop).1
            omega
          have hws : stackLe w.val s.val := hcut w (h_le_all w hnw)
          have hsw : stackLe s.val w.val := by
            rw [hs_eq, List.append_nil]
            exact (stackLe_replicate_zero_iff c w.val).2 ⟨[h + 1, 0], rfl⟩
          have heq := stackLe_antisymm hws hsw
          have hlen := congrArg List.length heq
          rw [hs_eq] at hlen
          simp [w] at hlen
        | cons k tail =>
          -- `s.val = 0^c ++ (k :: tail)` with `k > h`! Pick `w = s.val ++ [0]`!
          have hkgt : h < k := by
            apply Classical.byContradiction
            intro hle
            exact hnlb ⟨k, tail, hs_eq, by omega⟩
          let w : ValidStack := ⟨s.val ++ [0], ⟨endsZero_append_zero s.val, noAscPos_append_zero s.property.1 s.property.2⟩⟩
          have hnw : ¬ k1LowerBound (c, some h) w.val := by
            rintro ⟨k', r', hweq, hk'h⟩
            have hweq' : List.replicate c 0 ++ (k :: (tail ++ [0])) = List.replicate c 0 ++ (k' :: r') := by
              simpa [w, hs_eq, List.append_assoc] using hweq
            have hk := (List.cons.inj (List.append_cancel_left hweq')).1
            omega
          have hws : stackLe w.val s.val := hcut w (h_le_all w hnw)
          have hsw : stackLe s.val w.val := stackLe_append_zero s.val
          exact stackLe_append_zero_ne s.val (stackLe_antisymm hsw hws)
      · -- `s` does not start with `0^c` (hence `c ≥ 1`); pick `w = 0^c`!
        cases c with
        | zero => exact hc0 ⟨s.val, rfl⟩
        | succ c' =>
          let w : ValidStack := ⟨List.replicate (c' + 1) 0, replicate_zero_ok (Nat.succ_le_succ (Nat.zero_le _))⟩
          have hnw : ¬ k1LowerBound (c' + 1, some h) w.val := by
            rintro ⟨k, r, hweq, _⟩
            have hlen := congrArg List.length hweq
            simp [w] at hlen
          have hws : stackLe w.val s.val := hcut w (h_le_all w hnw)
          exact hc0 ((stackLe_replicate_zero_iff (c' + 1) s.val).1 hws)
  · intro hlb x hx
    exact hx s hlb

/-- Exact `k = 1` positive transition table (`OrderCuts/README.md §二`). -/
def k1Pos (e : Nat) (st : K1State) : K1State :=
  match st with
  | (0, none) => (0, none)
  | (0, some h) => (0, some (Nat.max e h))
  | (1, none) => (0, some e)
  | (1, some h) => (0, some (Nat.min e h))
  | (c + 2, h) => (c + 1, h)

/-- Exact `k = 1` negative transition table (`OrderCuts/README.md §二`). -/
def k1Neg (e : Nat) (st : K1State) : K1State :=
  match st with
  | (0, none) => (0, none)
  | (0, some h) => if h < e then (1, some h) else (0, some h)
  | (c + 1, h) => (c + 2, h)

def k1Init : K1State := (1, none)

def k1Step {d : Nat} (st : K1State) : SignedAlpha d → K1State
  | Sum.inl e => k1Pos (e.val + 1) st
  | Sum.inr e => k1Neg (e.val + 1) st

def k1RunFrom {d : Nat} : K1State → Word d → K1State
  | st, [] => st
  | st, a :: u => k1RunFrom (k1Step st a) u

def k1Run {d : Nat} (u : Word d) : K1State := k1RunFrom k1Init u

/-- Exact sound acceptance condition: `c ≥ 1` (covers all `0^c` and `0^c h^∞` with `c ≥ 1`). -/
def k1Accepts {d : Nat} (u : Word d) : Prop := 1 ≤ (k1Run u).1

theorem k1Pos_valid {e : Nat} (he : 1 ≤ e) {st : K1State} (hv : k1Valid st) :
    k1Valid (k1Pos e st) := by
  rcases st with ⟨c, hopt⟩
  cases c with
  | zero =>
    cases hopt with
    | none => trivial
    | some h => exact Nat.le_trans he (Nat.le_max_left e h)
  | succ c' =>
    cases c' with
    | zero =>
      cases hopt with
      | none => exact he
      | some h =>
        dsimp [k1Valid] at hv
        dsimp [k1Pos, k1Valid]
        simp only [Nat.min_def]
        split <;> omega
    | succ c'' => exact hv

theorem k1Neg_valid {e : Nat} (_ : 1 ≤ e) {st : K1State} (hv : k1Valid st) :
    k1Valid (k1Neg e st) := by
  rcases st with ⟨c, hopt⟩
  cases c with
  | zero =>
    cases hopt with
    | none => trivial
    | some h =>
      dsimp [k1Neg]
      split <;> exact hv
  | succ c' => exact hv

theorem k1Pos_sound {e : Nat} (he : 1 ≤ e) {st : K1State} (_ : k1Valid st)
    {s : List Nat} (hs : StackOK s) (hlb : k1LowerBound st s) :
    k1LowerBound (k1Pos e st) (stepPosList e s) := by
  rcases st with ⟨c, hopt⟩
  cases c with
  | zero =>
    cases hopt with
    | none => exact ⟨stepPosList e s, rfl⟩
    | some h =>
      rcases hlb with ⟨k, rest, hs_eq, hkh⟩
      simp only [List.replicate_zero, List.nil_append] at hs_eq
      subst hs_eq
      cases k with
      | zero =>
        cases rest with
        | nil => exact ⟨e, [0], rfl, Nat.le_max_left e h⟩
        | cons k2 tail =>
          simp only [stepPosList]
          split
          · next hlt =>
            refine ⟨k2, tail, rfl, ?_⟩
            exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_max_left e h)
          · split
            · exact ⟨e, 0 :: tail, rfl, Nat.le_max_left e h⟩
            · exact ⟨e, 0 :: k2 :: tail, rfl, Nat.le_max_left e h⟩
      | succ k' =>
        simp only [stepPosList]
        split
        · exact ⟨k' + 1, rest, rfl, Nat.le_trans hkh (Nat.le_max_right e h)⟩
        · exact ⟨e, (k' + 1) :: rest, rfl, Nat.le_max_left e h⟩
  | succ c' =>
    cases c' with
    | zero =>
      cases hopt with
      | none =>
        rcases hlb with ⟨rest, hs_eq⟩
        simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at hs_eq
        subst hs_eq
        cases rest with
        | nil => exact ⟨e, [0], rfl, Nat.le_refl e⟩
        | cons k2 tail =>
          simp only [stepPosList]
          split
          · next hlt => exact ⟨k2, tail, rfl, Nat.le_of_lt hlt⟩
          · split
            · exact ⟨e, 0 :: tail, rfl, Nat.le_refl e⟩
            · exact ⟨e, 0 :: k2 :: tail, rfl, Nat.le_refl e⟩
      | some h =>
        rcases hlb with ⟨k, rest, hs_eq, hkh⟩
        simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at hs_eq
        subst hs_eq
        simp only [stepPosList]
        split
        · next hlt =>
          refine ⟨k, rest, rfl, ?_⟩
          simp only [Nat.min_def]; split <;> omega
        · split
          · refine ⟨e, 0 :: rest, rfl, ?_⟩
            simp only [Nat.min_def]; split <;> omega
          · refine ⟨e, 0 :: k :: rest, rfl, ?_⟩
            simp only [Nat.min_def]; split <;> omega
    | succ c'' =>
      have h0e : 0 < e := by omega
      cases hopt with
      | none =>
        rcases hlb with ⟨rest, hs_eq⟩
        simp only [List.replicate_succ, List.cons_append] at hs_eq
        subst hs_eq
        simp only [stepPosList, if_pos h0e]
        exact ⟨rest, by simp [List.replicate_succ]⟩
      | some h =>
        rcases hlb with ⟨k, rest, hs_eq, hkh⟩
        simp only [List.replicate_succ, List.cons_append] at hs_eq
        subst hs_eq
        simp only [stepPosList, if_pos h0e]
        exact ⟨k, rest, by simp [List.replicate_succ], hkh⟩

theorem k1Neg_sound {e : Nat} (he : 1 ≤ e) {st : K1State} (_ : k1Valid st)
    {s : List Nat} (hs : StackOK s) (hlb : k1LowerBound st s) :
    k1LowerBound (k1Neg e st) (stepNegList e s) := by
  rcases st with ⟨c, hopt⟩
  cases c with
  | zero =>
    cases hopt with
    | none => exact ⟨stepNegList e s, rfl⟩
    | some h =>
      rcases hlb with ⟨k, rest, hs_eq, hkh⟩
      simp only [List.replicate_zero, List.nil_append] at hs_eq
      subst hs_eq
      dsimp only [k1Neg]
      split
      · next hlt =>
        have hke : k < e := Nat.lt_of_le_of_lt hkh hlt
        simp only [stepNegList, if_pos hke]
        exact ⟨k, rest, rfl, hkh⟩
      · next hge =>
        simp only [stepNegList]
        split
        · exact ⟨0, k :: rest, rfl, Nat.zero_le h⟩
        · split
          · exact ⟨k, rest, rfl, hkh⟩
          · next hnlt hngt =>
            have hke : k = e := by omega
            subst hke
            cases rest with
            | nil =>
              have : k = 0 := hs.1
              omega
            | cons r rs =>
              cases r with
              | zero =>
                cases rs with
                | nil => exact ⟨0, [], rfl, Nat.zero_le h⟩
                | cons k2 tail =>
                  dsimp only
                  split
                  · exact ⟨0, k :: k2 :: tail, rfl, Nat.zero_le h⟩
                  · exact ⟨0, k2 :: tail, rfl, Nat.zero_le h⟩
              | succ k2' =>
                have hp : k = 0 ∨ k2' + 1 = 0 ∨ k2' + 1 ≤ k := hs.2.1
                have hk2le : k2' + 1 ≤ h := by rcases hp with _ | _ | _ <;> omega
                exact ⟨k2' + 1, rs, rfl, hk2le⟩
  | succ c' =>
    have h0e : 0 < e := by omega
    cases hopt with
    | none =>
      rcases hlb with ⟨rest, hs_eq⟩
      simp only [List.replicate_succ, List.cons_append] at hs_eq
      subst hs_eq
      simp only [stepNegList, if_pos h0e]
      exact ⟨rest, by simp [List.replicate_succ]⟩
    | some h =>
      rcases hlb with ⟨k, rest, hs_eq, hkh⟩
      simp only [List.replicate_succ, List.cons_append] at hs_eq
      subst hs_eq
      simp only [stepNegList, if_pos h0e]
      exact ⟨k, rest, by simp [List.replicate_succ], hkh⟩

theorem k1RunFrom_sound {d : Nat} (u : Word d) :
    ∀ (st : K1State) (s : ValidStack),
      k1Valid st →
      k1LowerBound st s.val →
      k1Valid (k1RunFrom st u) ∧
      k1LowerBound (k1RunFrom st u) ((concreteStackAction d).evalWord u s).val := by
  induction u with
  | nil => intro st s hv hlb; exact ⟨hv, hlb⟩
  | cons a u ih =>
    intro st s hv hlb
    cases a with
    | inl e =>
      exact ih (k1Pos (e.val + 1) st)
        ((concreteStackAction d).letterAut (Sum.inl e) |>.toFun s)
        (k1Pos_valid (Nat.succ_le_succ (Nat.zero_le e.val)) hv)
        (k1Pos_sound (e := e.val + 1) (Nat.succ_le_succ (Nat.zero_le e.val)) hv s.property hlb)
    | inr e =>
      exact ih (k1Neg (e.val + 1) st)
        ((concreteStackAction d).letterAut (Sum.inr e) |>.toFun s)
        (k1Neg_valid (Nat.succ_le_succ (Nat.zero_le e.val)) hv)
        (k1Neg_sound (e := e.val + 1) (Nat.succ_le_succ (Nat.zero_le e.val)) hv s.property hlb)

/-- Every state reachable from `k1Init = (1, none)` satisfies `h = none → c ≥ 1`
    (i.e. the bottom state `(0, none)` is unreachable). -/
theorem k1RunFrom_ne_bot {d : Nat} (u : Word d) :
    ∀ st : K1State, (st.2 = none → 1 ≤ st.1) →
      ((k1RunFrom st u).2 = none → 1 ≤ (k1RunFrom st u).1) := by
  induction u with
  | nil => intro st h; exact h
  | cons a u ih =>
    intro st h
    apply ih
    rcases st with ⟨c, hopt⟩
    cases a with
    | inl e =>
      cases c with
      | zero =>
        cases hopt with
        | none => exact False.elim (by have := h rfl; omega)
        | some _ => intro heq; simp [k1Step, k1Pos] at heq
      | succ c' =>
        cases c' with
        | zero =>
          cases hopt with
          | none => intro heq; simp [k1Step, k1Pos] at heq
          | some _ => intro heq; simp [k1Step, k1Pos] at heq
        | succ c'' =>
          intro _; simp [k1Step, k1Pos]
    | inr e =>
      cases c with
      | zero =>
        cases hopt with
        | none => exact False.elim (by have := h rfl; omega)
        | some h' =>
          dsimp [k1Step, k1Neg]
          split <;> intro heq <;> cases heq
      | succ c' =>
        intro _; simp [k1Step, k1Neg]

/-- **Crown-Jewel Theorem 2 (`OrderCuts/README.md §二` — Concrete `k = 1` Soundness)**:
    For EVERY signed word `u : Word d`:
    1. `k1Run u` stays a valid lower bound of the exact stack `u(o)` (both concretely
       and in the Dedekind completion `Cut validStackOrder`);
    2. Whenever `k1Accepts u` (`c ≥ 1`), `u(o) ≥ o` holds **UNCONDITIONALLY**;
    3. Every reachable state with `h = none` (`∞`) automatically has `c ≥ 1`, hence
       accepts and satisfies `u(o) ≥ o` unconditionally. -/
theorem theorem_k1_cut_automaton_soundness {d : Nat} (u : Word d) :
    k1LowerBound (k1Run u) ((concreteStackAction d).evalWord u baseStack).val ∧
    Cut.le (k1Cut (k1Run u)) (Cut.ofPoint validStackOrder ((concreteStackAction d).evalWord u baseStack)) ∧
    (k1Accepts u → PosLang (concreteStackAction d) u) ∧
    ((k1Run u).2 = none → k1Accepts u ∧ PosLang (concreteStackAction d) u) := by
  have hinv := k1RunFrom_sound u k1Init baseStack trivial ⟨[], rfl⟩
  have hcut : Cut.le (k1Cut (k1Run u))
      (Cut.ofPoint validStackOrder ((concreteStackAction d).evalWord u baseStack)) :=
    (k1Cut_le_ofPoint_iff hinv.1 _).2 hinv.2
  have hacc_pos : k1Accepts u → PosLang (concreteStackAction d) u := by
    intro hacc
    have hlb : k1LowerBound (k1Run u) ((concreteStackAction d).evalWord u baseStack).val := hinv.2
    rcases hst : k1Run u with ⟨c, hopt⟩
    rw [hst] at hlb
    unfold k1Accepts at hacc
    rw [hst] at hacc
    cases c with
    | zero => omega
    | succ c' =>
      cases hopt with
      | none =>
        rcases hlb with ⟨rest, heq⟩
        change stackLe [0] ((concreteStackAction d).evalWord u baseStack).val
        rw [heq]
        simp [List.replicate_succ, stackLe]
      | some h =>
        rcases hlb with ⟨k, rest, heq, _⟩
        change stackLe [0] ((concreteStackAction d).evalWord u baseStack).val
        rw [heq]
        simp [List.replicate_succ, stackLe]
  have hinf_acc : (k1Run u).2 = none → k1Accepts u ∧ PosLang (concreteStackAction d) u := by
    intro hnone
    have hc1 : 1 ≤ (k1Run u).1 := k1RunFrom_ne_bot u k1Init (fun _ => Nat.le_refl 1) hnone
    exact ⟨hc1, hacc_pos hc1⟩
  exact ⟨hinv.2, hcut, hacc_pos, hinf_acc⟩

theorem replicate_add_eq {α : Type u} (m n : Nat) (a : α) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

/-- **Exact Greedy Optimality of the `k = 1` Transition Table**:
    `k1Pos` and `k1Neg` compute the exact GREATEST `K1State` lower bound below
    `Cut.map (stepPos/stepNeg) (k1Cut st)` (no larger `k = 1` cut is sound!). -/
theorem theorem_k1_step_optimal_greedy {e : Nat} (he : 1 ≤ e) {st : K1State} (hv : k1Valid st) :
    (Cut.le (k1Cut (k1Pos e st)) (Cut.map (stepPosAut e he) (k1Cut st)) ∧
      ∀ st2 : K1State, k1Valid st2 →
        Cut.le (k1Cut st2) (Cut.map (stepPosAut e he) (k1Cut st)) →
        Cut.le (k1Cut st2) (k1Cut (k1Pos e st))) ∧
    (Cut.le (k1Cut (k1Neg e st)) (Cut.map (stepNegAut e he) (k1Cut st)) ∧
      ∀ st2 : K1State, k1Valid st2 →
        Cut.le (k1Cut st2) (Cut.map (stepNegAut e he) (k1Cut st)) →
        Cut.le (k1Cut st2) (k1Cut (k1Neg e st))) := by
  have hpos_sound_cut : Cut.le (k1Cut (k1Pos e st)) (Cut.map (stepPosAut e he) (k1Cut st)) := by
    intro x hx y hy
    have hpy : k1LowerBound (k1Pos e st) (stepPosList e y.val) := k1Pos_sound he hv y.property hy
    have hxpy : validStackOrder.le x ((stepPosAut e he).toFun y) :=
      hx ⟨stepPosList e y.val, stepPosList_ok he y.property⟩ hpy
    exact ((stepPosAut e he).inv_le_iff x y).2 hxpy
  have hneg_sound_cut : Cut.le (k1Cut (k1Neg e st)) (Cut.map (stepNegAut e he) (k1Cut st)) := by
    intro x hx y hy
    have hny : k1LowerBound (k1Neg e st) (stepNegList e y.val) := k1Neg_sound he hv y.property hy
    have hxny : validStackOrder.le x ((stepNegAut e he).toFun y) :=
      hx ⟨stepNegList e y.val, stepNegList_ok he y.property⟩ hny
    exact ((stepNegAut e he).inv_le_iff x y).2 hxny
  have hpoint_pos : ∀ st2, k1Valid st2 →
      Cut.le (k1Cut st2) (Cut.map (stepPosAut e he) (k1Cut st)) →
      ∀ s : ValidStack, k1LowerBound st s.val → k1LowerBound st2 (stepPosList e s.val) := by
    intro st2 hv2 hle s hs
    have h1 : Cut.le (k1Cut st2) (Cut.ofPoint validStackOrder ((stepPosAut e he).toFun s)) := by
      rw [← Cut.map_ofPoint]
      exact Cut.le_trans hle (Cut.map_mono (stepPosAut e he) (fun x hx => hx s hs))
    exact (k1Cut_le_ofPoint_iff hv2 ((stepPosAut e he).toFun s)).1 h1
  have hpoint_neg : ∀ st2, k1Valid st2 →
      Cut.le (k1Cut st2) (Cut.map (stepNegAut e he) (k1Cut st)) →
      ∀ s : ValidStack, k1LowerBound st s.val → k1LowerBound st2 (stepNegList e s.val) := by
    intro st2 hv2 hle s hs
    have h1 : Cut.le (k1Cut st2) (Cut.ofPoint validStackOrder ((stepNegAut e he).toFun s)) := by
      rw [← Cut.map_ofPoint]
      exact Cut.le_trans hle (Cut.map_mono (stepNegAut e he) (fun x hx => hx s hs))
    exact (k1Cut_le_ofPoint_iff hv2 ((stepNegAut e he).toFun s)).1 h1
  have hle_zero_pos_witness : ∀ (c a : Nat) (st2 : K1State), 1 ≤ a →
      k1LowerBound st2 (List.replicate c 0 ++ [a, 0]) →
      ∀ y : ValidStack, k1LowerBound (c, some a) y.val → k1LowerBound st2 y.val := by
    intro c a st2 ha hlb2 y hy
    rcases hy with ⟨ky, ry, hy_eq, hky⟩
    rcases st2 with ⟨c2, hopt2⟩
    cases hopt2 with
    | none =>
      rcases hlb2 with ⟨r2, heq2⟩
      have hc2le : c2 ≤ c := by
        apply Classical.byContradiction
        intro hgt
        have hlt : c < c2 := by omega
        have hget : (List.replicate c 0 ++ [a, 0])[c]? = (List.replicate c2 0 ++ r2)[c]? :=
          congrArg (fun l => l[c]?) heq2
        have hL : (List.replicate c 0 ++ [a, 0])[c]? = some a := by simp
        have hR : (List.replicate c2 0 ++ r2)[c]? = some 0 := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [hlt]
        rw [hL, hR] at hget
        cases hget
        omega
      refine ⟨List.replicate (c - c2) 0 ++ (ky :: ry), ?_⟩
      rw [hy_eq, ← List.append_assoc, ← replicate_add_eq]
      have : c2 + (c - c2) = c := by omega
      rw [this]
    | some h2 =>
      rcases hlb2 with ⟨k2, r2, heq2, hk2⟩
      by_cases hc2lt : c2 < c
      · refine ⟨0, List.replicate (c - c2 - 1) 0 ++ (ky :: ry), ?_, Nat.zero_le h2⟩
        rw [hy_eq]
        have hrep : List.replicate c 0 = List.replicate c2 0 ++ (0 :: List.replicate (c - c2 - 1) 0) := by
          have : c = c2 + (1 + (c - c2 - 1)) := by omega
          conv => lhs; rw [this, replicate_add_eq, replicate_add_eq]
          simp
        rw [hrep, List.append_assoc]
        rfl
      · have hc2eq : c2 = c := by
          apply Classical.byContradiction
          intro hne
          have hgt : c < c2 := by omega
          have hget : (List.replicate c 0 ++ [a, 0])[c]? = (List.replicate c2 0 ++ (k2 :: r2))[c]? :=
            congrArg (fun l => l[c]?) heq2
          have hL : (List.replicate c 0 ++ [a, 0])[c]? = some a := by simp
          have hR : (List.replicate c2 0 ++ (k2 :: r2))[c]? = some 0 := by
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
            simp [hgt]
          rw [hL, hR] at hget
          cases hget
          omega
        subst hc2eq
        have hk2eq : a = k2 := (List.cons.inj (List.append_cancel_left heq2)).1
        exact ⟨ky, ry, hy_eq, by omega⟩
  have hle_zero_witness : ∀ (c : Nat) (st2 : K1State),
      k1LowerBound st2 (List.replicate c 0) →
      ∀ y : ValidStack, k1LowerBound (c, none) y.val → k1LowerBound st2 y.val := by
    intro c st2 hlb2 y hy
    have hle_c : stackLe (List.replicate c 0) y.val := (stackLe_replicate_zero_iff c y.val).2 hy
    exact k1LowerBound_mono_stack hlb2 hle_c
  have hle_pos_any_witness : ∀ (a : Nat) (tail : List Nat) (st2 : K1State), 1 ≤ a →
      k1LowerBound st2 (a :: tail) →
      ∀ y : ValidStack, k1LowerBound (0, some a) y.val → k1LowerBound st2 y.val := by
    intro a tail st2 ha hlb2 y hy
    rcases hy with ⟨ky, ry, hy_eq, hky⟩
    simp only [List.replicate_zero, List.nil_append] at hy_eq
    rcases st2 with ⟨c2, hopt2⟩
    cases c2 with
    | zero =>
      cases hopt2 with
      | none => exact ⟨y.val, rfl⟩
      | some h2 =>
        rcases hlb2 with ⟨k2, r2, heq2, hk2⟩
        simp only [List.replicate_zero, List.nil_append] at heq2
        have : a = k2 := (List.cons.inj heq2).1
        exact ⟨ky, ry, hy_eq, by omega⟩
    | succ c2' =>
      cases hopt2 with
      | none =>
        rcases hlb2 with ⟨r2, heq2⟩
        simp only [List.replicate_succ, List.cons_append] at heq2
        have : a = 0 := (List.cons.inj heq2).1
        omega
      | some h2 =>
        rcases hlb2 with ⟨k2, r2, heq2, _⟩
        simp only [List.replicate_succ, List.cons_append] at heq2
        have : a = 0 := (List.cons.inj heq2).1
        omega
  constructor
  · -- Positive direction optimality
    refine ⟨hpos_sound_cut, fun st2 hv2 hle => ?_⟩
    have hpt := hpoint_pos st2 hv2 hle
    intro x hx y hy
    apply hx y
    rcases st with ⟨c, hopt⟩
    cases c with
    | zero =>
      cases hopt with
      | none =>
        rcases st2 with ⟨c2, hopt2⟩
        cases c2 with
        | zero =>
          cases hopt2 with
          | none => exact ⟨y.val, rfl⟩
          | some h2 =>
            let big := e + h2 + 1
            let s : ValidStack := ⟨[big, 0], replicate_zero_pos_zero_ok 0 big⟩
            have hlb := hpt s ⟨s.val, rfl⟩
            have hbig : stepPosList e s.val = [big, 0] := by
              change stepPosList e [e + h2 + 1, 0] = [e + h2 + 1, 0]
              simp only [stepPosList]
              rw [if_pos (by omega)]
            rw [hbig] at hlb
            rcases hlb with ⟨k, r, heq, hkh2⟩
            simp only [List.replicate_zero, List.nil_append] at heq
            have : big = k := (List.cons.inj heq).1
            omega
        | succ c2' =>
          let s : ValidStack := ⟨[e + 1, 0], replicate_zero_pos_zero_ok 0 (e + 1)⟩
          have hlb := hpt s ⟨s.val, rfl⟩
          have hst : stepPosList e s.val = [e + 1, 0] := by
            change stepPosList e [e + 1, 0] = [e + 1, 0]
            simp [stepPosList]
          rw [hst] at hlb
          cases hopt2 with
          | none =>
            rcases hlb with ⟨r, heq⟩
            simp only [List.replicate_succ, List.cons_append] at heq
            have : e + 1 = 0 := (List.cons.inj heq).1
            omega
          | some h2 =>
            rcases hlb with ⟨k, r, heq, _⟩
            simp only [List.replicate_succ, List.cons_append] at heq
            have : e + 1 = 0 := (List.cons.inj heq).1
            omega
      | some h =>
        dsimp [k1Valid] at hv
        cases h with
        | zero => omega
        | succ h' =>
          let s : ValidStack := ⟨[h' + 1, 0], replicate_zero_pos_zero_ok 0 (h' + 1)⟩
          have hlb := hpt s ⟨h' + 1, [0], rfl, Nat.le_refl _⟩
          dsimp only [k1Pos] at hy
          by_cases hlt : e < h' + 1
          · have hstep : stepPosList e s.val = [h' + 1, 0] := by
              change stepPosList e [h' + 1, 0] = [h' + 1, 0]
              simp [stepPosList, hlt]
            rw [hstep] at hlb
            have hmax : Nat.max e (h' + 1) = h' + 1 := by simp only [Nat.max_def]; split <;> omega
            rw [hmax] at hy
            exact hle_pos_any_witness (h' + 1) [0] st2 (by omega) hlb y hy
          · have hstep : stepPosList e s.val = [e, h' + 1, 0] := by
              change stepPosList e [h' + 1, 0] = [e, h' + 1, 0]
              simp [stepPosList, hlt]
            rw [hstep] at hlb
            have hmax : Nat.max e (h' + 1) = e := by simp only [Nat.max_def]; split <;> omega
            rw [hmax] at hy
            exact hle_pos_any_witness e [h' + 1, 0] st2 he hlb y hy
    | succ c' =>
      cases c' with
      | zero =>
        cases hopt with
        | none =>
          have hlb := hpt baseStack ⟨[], rfl⟩
          exact hle_pos_any_witness e [0] st2 he hlb y hy
        | some h =>
          dsimp [k1Valid] at hv
          let s : ValidStack := ⟨[0, h, 0], replicate_zero_pos_zero_ok 1 h⟩
          have hlb := hpt s ⟨h, [0], rfl, Nat.le_refl h⟩
          dsimp only [k1Pos] at hy
          by_cases hlt : h < e
          · have hstep : stepPosList e s.val = [h, 0] := by
              change stepPosList e [0, h, 0] = [h, 0]
              simp [stepPosList, hlt]
            rw [hstep] at hlb
            have hmin : Nat.min e h = h := by simp only [Nat.min_def]; split <;> omega
            rw [hmin] at hy
            exact hle_pos_any_witness h [0] st2 hv hlb y hy
          · by_cases heq : h = e
            · have hstep : stepPosList e s.val = [e, 0, 0] := by
                change stepPosList e [0, h, 0] = [e, 0, 0]
                simp [stepPosList, heq]
              rw [hstep] at hlb
              have hmin : Nat.min e h = e := by simp only [Nat.min_def]; split <;> omega
              rw [hmin] at hy
              exact hle_pos_any_witness e [0, 0] st2 he hlb y hy
            · have hstep : stepPosList e s.val = [e, 0, h, 0] := by
                change stepPosList e [0, h, 0] = [e, 0, h, 0]
                simp [stepPosList, hlt, heq]
              rw [hstep] at hlb
              have hmin : Nat.min e h = e := by simp only [Nat.min_def]; split <;> omega
              rw [hmin] at hy
              exact hle_pos_any_witness e [0, h, 0] st2 he hlb y hy
      | succ c'' =>
        have h0e : 0 < e := by omega
        cases hopt with
        | none =>
          let s : ValidStack := ⟨List.replicate (c'' + 2) 0, replicate_zero_ok (by omega)⟩
          have hlb := hpt s ⟨[], by simp [s]⟩
          have hs_step : stepPosList e s.val = List.replicate (c'' + 1) 0 := by
            simp [s, List.replicate_succ, stepPosList, h0e]
          rw [hs_step] at hlb
          exact hle_zero_witness (c'' + 1) st2 hlb y hy
        | some h =>
          dsimp [k1Valid] at hv
          let s : ValidStack := ⟨List.replicate (c'' + 2) 0 ++ [h, 0], replicate_zero_pos_zero_ok (c'' + 2) h⟩
          have hlb := hpt s ⟨h, [0], rfl, Nat.le_refl h⟩
          have hs_step : stepPosList e s.val = List.replicate (c'' + 1) 0 ++ [h, 0] := by
            simp [s, List.replicate_succ, stepPosList, h0e]
          rw [hs_step] at hlb
          exact hle_zero_pos_witness (c'' + 1) h st2 hv hlb y hy
  · -- Negative direction optimality
    refine ⟨hneg_sound_cut, fun st2 hv2 hle => ?_⟩
    have hpt := hpoint_neg st2 hv2 hle
    intro x hx y hy
    apply hx y
    rcases st with ⟨c, hopt⟩
    cases c with
    | zero =>
      cases hopt with
      | none =>
        rcases st2 with ⟨c2, hopt2⟩
        cases c2 with
        | zero =>
          cases hopt2 with
          | none => exact ⟨y.val, rfl⟩
          | some h2 =>
            let big := e + h2 + 1
            let s : ValidStack := ⟨[big, 0], replicate_zero_pos_zero_ok 0 big⟩
            have hlb := hpt s ⟨s.val, rfl⟩
            have hbig : stepNegList e s.val = [big, 0] := by
              change stepNegList e [big, 0] = [big, 0]
              have h1 : ¬ (big < e) := by omega
              have h2' : e < big := by omega
              simp [stepNegList, h1, h2']
            rw [hbig] at hlb
            rcases hlb with ⟨k, r, heq, hkh2⟩
            simp only [List.replicate_zero, List.nil_append] at heq
            have : big = k := (List.cons.inj heq).1
            omega
        | succ c2' =>
          let s : ValidStack := ⟨[e + 1, 0], replicate_zero_pos_zero_ok 0 (e + 1)⟩
          have hlb := hpt s ⟨s.val, rfl⟩
          have hst : stepNegList e s.val = [e + 1, 0] := by
            change stepNegList e [e + 1, 0] = [e + 1, 0]
            have h1 : ¬ (e + 1 < e) := by omega
            have h2' : e < e + 1 := by omega
            simp [stepNegList, h1, h2']
          rw [hst] at hlb
          cases hopt2 with
          | none =>
            rcases hlb with ⟨r, heq⟩
            simp only [List.replicate_succ, List.cons_append] at heq
            have : e + 1 = 0 := (List.cons.inj heq).1
            omega
          | some h2 =>
            rcases hlb with ⟨k, r, heq, _⟩
            simp only [List.replicate_succ, List.cons_append] at heq
            have : e + 1 = 0 := (List.cons.inj heq).1
            omega
      | some h =>
        dsimp [k1Valid] at hv
        dsimp only [k1Neg] at hy
        split at hy
        · next hlt =>
          let s : ValidStack := ⟨[h, 0], replicate_zero_pos_zero_ok 0 h⟩
          have hlb := hpt s ⟨h, [0], rfl, Nat.le_refl h⟩
          have hst : stepNegList e s.val = [0, h, 0] := by
            change stepNegList e [h, 0] = [0, h, 0]
            simp [stepNegList, hlt]
          rw [hst] at hlb
          exact hle_zero_pos_witness 1 h st2 hv hlb y hy
        · next hge =>
          by_cases heq : h = e
          · subst heq
            have hsok : StackOK [h, h, 0] :=
              ⟨rfl, ⟨Or.inr (Or.inr (Nat.le_refl h)), ⟨Or.inr (Or.inl rfl), trivial⟩⟩⟩
            let s : ValidStack := ⟨[h, h, 0], hsok⟩
            have hlb := hpt s ⟨h, [h, 0], rfl, Nat.le_refl h⟩
            have hst : stepNegList h s.val = [h, 0] := by
              change stepNegList h [h, h, 0] = [h, 0]
              cases h with
              | zero => omega
              | succ h' => simp [stepNegList]
            rw [hst] at hlb
            exact hle_pos_any_witness h [0] st2 hv hlb y hy
          · have hgt : e < h := by omega
            let s : ValidStack := ⟨[h, 0], replicate_zero_pos_zero_ok 0 h⟩
            have hlb := hpt s ⟨h, [0], rfl, Nat.le_refl h⟩
            have hst : stepNegList e s.val = [h, 0] := by
              change stepNegList e [h, 0] = [h, 0]
              have hnlt : ¬ (h < e) := by omega
              simp [stepNegList, hnlt, hgt]
            rw [hst] at hlb
            exact hle_pos_any_witness h [0] st2 hv hlb y hy
    | succ c' =>
      have h0e : 0 < e := by omega
      cases hopt with
      | none =>
        let s : ValidStack := ⟨List.replicate (c' + 1) 0, replicate_zero_ok (by omega)⟩
        have hlb := hpt s ⟨[], by simp [s]⟩
        have hst : stepNegList e s.val = List.replicate (c' + 2) 0 := by
          simp [s, List.replicate_succ, stepNegList, h0e]
        rw [hst] at hlb
        exact hle_zero_witness (c' + 2) st2 hlb y hy
      | some h =>
        dsimp [k1Valid] at hv
        let s : ValidStack := ⟨List.replicate (c' + 1) 0 ++ [h, 0], replicate_zero_pos_zero_ok (c' + 1) h⟩
        have hlb := hpt s ⟨h, [0], rfl, Nat.le_refl h⟩
        have hst : stepNegList e s.val = List.replicate (c' + 2) 0 ++ [h, 0] := by
          simp [s, List.replicate_succ, stepNegList, h0e]
        rw [hst] at hlb
        exact hle_zero_pos_witness (c' + 2) h st2 hv hlb y hy

-- ---------------- Concrete Witnesses & Tightness Checks ----------------

/-- Tightness witness: accepting `c = 0` with finite `h` is UNSOUND!
    On `u = [X_1]`, `k1Run u = (0, some 1)` while exact `u(o) = [1, 0] < [0] = o`. -/
theorem witness_k1_c0_finite_not_pos :
    let u : Word 1 := [Sum.inl ⟨0, Nat.zero_lt_one⟩]
    k1Run u = (0, some 1) ∧
    ((concreteStackAction 1).evalWord u baseStack).val = [1, 0] ∧
    ¬ PosLang (concreteStackAction 1) u := by
  dsimp only
  have hev : ((concreteStackAction 1).evalWord [Sum.inl ⟨0, Nat.zero_lt_one⟩] baseStack).val = [1, 0] := by
    simp [concreteStackAction, SignedOrderAction.evalWord, SignedOrderAction.letterAut,
          stepPosAut, stepPosList, baseStack]
  refine ⟨rfl, hev, ?_⟩
  intro h
  have hle : stackLe [0] ((concreteStackAction 1).evalWord [Sum.inl ⟨0, Nat.zero_lt_one⟩] baseStack).val := h
  rw [hev] at hle
  simp [stackLe] at hle

/-- Concrete witness: `k = 1` accepts `p = X_1 X_2⁻¹` (`u(o) = [0, 1, 0] > [0]`). -/
theorem witness_k1_accepts_p :
    let u : Word 2 := [Sum.inl ⟨0, Nat.zero_lt_succ 1⟩, Sum.inr ⟨1, Nat.lt_succ_self 1⟩]
    k1Run u = (1, some 1) ∧ k1Accepts u ∧ PosLang (concreteStackAction 2) u := by
  dsimp only
  refine ⟨rfl, Nat.le_refl 1, ?_⟩
  exact (theorem_k1_cut_automaton_soundness [Sum.inl ⟨0, Nat.zero_lt_succ 1⟩, Sum.inr ⟨1, Nat.lt_succ_self 1⟩]).2.2.1 (Nat.le_refl 1)

/-- Concrete witness matching `Tower.md §3`: `q = X_2 X_1⁻¹` repeated `j` times maps
    `o = [0]` to `2^j :: [0]` (representing `ε_2^j`). -/
def repeatWord {d : Nat} (A : Word d) : Nat → Word d
  | 0 => []
  | n + 1 => A ++ repeatWord A n

theorem repeatWord_succ_right {d : Nat} (A : Word d) (n : Nat) :
    repeatWord A (n + 1) = repeatWord A n ++ A := by
  induction n with
  | zero => simp [repeatWord]
  | succ m ih =>
    change A ++ repeatWord A (m + 1) = (A ++ repeatWord A m) ++ A
    rw [ih, List.append_assoc]

theorem witness_tower_q_pow (j : Nat) :
    let q : Word 2 := [Sum.inl ⟨1, Nat.lt_succ_self 1⟩, Sum.inr ⟨0, Nat.zero_lt_succ 1⟩]
    ((concreteStackAction 2).evalWord (repeatWord q j) baseStack).val =
      List.replicate j 2 ++ [0] := by
  dsimp only
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [repeatWord_succ_right, (concreteStackAction 2).evalWord_append]
    change stepNegList 1 (stepPosList 2
      ((concreteStackAction 2).evalWord (repeatWord [Sum.inl ⟨1, Nat.lt_succ_self 1⟩, Sum.inr ⟨0, Nat.zero_lt_succ 1⟩] n) baseStack).val) =
      List.replicate (n + 1) 2 ++ [0]
    rw [ih]
    cases n with
    | zero => rfl
    | succ m =>
      simp [List.replicate_succ, stepPosList, stepNegList]

/-- Concrete witness matching `Tower.md §3`: for ANY word `w` over `{±1, ±2}` (embedded in
    `Word 3`), appending `A C⁻¹ = X_1 X_3⁻¹` is ALWAYS accepted by `k = 1` (hence unconditionally
    in `P_3`)! -/
theorem witness_k1_accepts_any_old_prefix_then_AC_inv (w : Word 3)
    (hw : ∀ a ∈ w, match a with | Sum.inl e => e.val < 2 | Sum.inr e => e.val < 2) :
    let u : Word 3 := w ++ [Sum.inl ⟨0, Nat.zero_lt_succ 2⟩, Sum.inr ⟨2, Nat.lt_succ_self 2⟩]
    k1Accepts u ∧ PosLang (concreteStackAction 3) u := by
  have hbound : ∀ (v : Word 3) (st : K1State),
      (∀ a ∈ v, match a with | Sum.inl e => e.val < 2 | Sum.inr e => e.val < 2) →
      (match st.2 with | none => 1 ≤ st.1 | some h => h ≤ 2) →
      (match (k1RunFrom st v).2 with | none => 1 ≤ (k1RunFrom st v).1 | some h => h ≤ 2) := by
    intro v
    induction v with
    | nil => intro st _ hst; exact hst
    | cons a v ih =>
      intro st hv hst
      apply ih _ (fun x hx => hv x (List.Mem.tail a hx))
      have ha := hv a (List.Mem.head v)
      rcases st with ⟨c, hopt⟩
      cases a with
      | inl e =>
        dsimp only at ha
        cases c with
        | zero =>
          cases hopt with
          | none => simp at hst
          | some h =>
            dsimp [k1Step, k1Pos]
            simp only [Nat.max_def]
            split <;> omega
        | succ c' =>
          cases c' with
          | zero =>
            cases hopt with
            | none => dsimp [k1Step, k1Pos]; omega
            | some h =>
              dsimp [k1Step, k1Pos]
              simp only [Nat.min_def]
              split <;> omega
          | succ c'' =>
            cases hopt with
            | none => simp [k1Step, k1Pos]
            | some h => exact hst
      | inr e =>
        dsimp only at ha
        cases c with
        | zero =>
          cases hopt with
          | none => simp at hst
          | some h =>
            by_cases hlt : h < e.val + 1
            · simp only [k1Step, k1Neg, if_pos hlt]; exact hst
            · simp only [k1Step, k1Neg, if_neg hlt]; exact hst
        | succ c' =>
          cases hopt with
          | none => simp [k1Step, k1Neg]
          | some h => exact hst
  have hrun_append : ∀ (u1 u2 : Word 3) (st : K1State),
      k1RunFrom st (u1 ++ u2) = k1RunFrom (k1RunFrom st u1) u2 := by
    intro u1 u2
    induction u1 with
    | nil => intro _; rfl
    | cons a u1 ih => intro st; exact ih (k1Step st a)
  have hacc : k1Accepts (w ++ [Sum.inl ⟨0, Nat.zero_lt_succ 2⟩, Sum.inr ⟨2, Nat.lt_succ_self 2⟩]) := by
    unfold k1Accepts k1Run
    rw [hrun_append]
    have hst := hbound w k1Init hw (Nat.le_refl 1)
    rcases heq : k1RunFrom k1Init w with ⟨c, hopt⟩
    rw [heq] at hst
    cases c with
    | zero =>
      cases hopt with
      | none => simp at hst
      | some h =>
        have hmax : Nat.max 1 h < 3 := by simp only [Nat.max_def]; split <;> omega
        simp [k1RunFrom, k1Step, k1Pos, k1Neg, hmax]
    | succ c' =>
      cases c' with
      | zero =>
        cases hopt with
        | none => simp [k1RunFrom, k1Step, k1Pos, k1Neg]
        | some h =>
          have hmin : Nat.min 1 h < 3 := by simp only [Nat.min_def]; split <;> omega
          simp [k1RunFrom, k1Step, k1Pos, k1Neg, hmin]
      | succ c'' =>
        simp [k1RunFrom, k1Step, k1Pos, k1Neg]
  exact ⟨hacc, (theorem_k1_cut_automaton_soundness _).2.2.1 hacc⟩

end Part3ConcreteStackAndK1

-- ============================================================================
-- Section 4 (Part 4): Upper-Triangular Hankel Matrix Rank Lower Bound (`Tower.md`)
-- ============================================================================

section Part4HankelRankLowerBound

/-- Lightweight field structure (zero Mathlib imports). -/
structure FieldLike (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  one_ne_zero : one ≠ zero
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_neg_self : ∀ a, add a (neg a) = zero
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_inv_cancel : ∀ {a}, a ≠ zero → mul a (inv a) = one

/-- Concrete non-vacuity witness: `Bool` as the finite field `𝔽_2`. -/
def fieldLikeF2 : FieldLike Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  one_ne_zero := by decide
  add_zero := by decide
  zero_add := by decide
  add_assoc := by decide
  add_comm := by decide
  add_neg_self := by decide
  mul_zero := by decide
  zero_mul := by decide
  mul_one := by decide
  one_mul := by decide
  mul_assoc := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_inv_cancel := by intro a ha; cases a <;> simp_all

namespace FieldLike

variable {K : Type u} (F : FieldLike K)

theorem neg_add_self (a : K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm]; exact F.add_neg_self a

theorem add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 : F.add (F.neg a) (F.add a b) = F.add (F.neg a) (F.add a c) :=
    congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add_self, F.zero_add, F.zero_add] at h1
  exact h1

theorem eq_neg_of_add_eq_zero {a b : K} (h : F.add a b = F.zero) : b = F.neg a := by
  apply F.add_left_cancel (a := a)
  rw [h, F.add_neg_self]

theorem neg_zero : F.neg F.zero = F.zero :=
  (F.eq_neg_of_add_eq_zero (F.add_zero F.zero)).symm

theorem neg_add (a b : K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply F.eq_neg_of_add_eq_zero
  rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
      F.add_assoc (F.neg a) b (F.neg b), F.add_neg_self, F.add_zero, F.add_neg_self]

theorem mul_neg_left (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  apply F.eq_neg_of_add_eq_zero
  rw [← F.right_distrib, F.add_neg_self, F.zero_mul]

theorem mul_neg_right (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg_left, F.mul_comm]

theorem inv_mul_cancel {a : K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm]; exact F.mul_inv_cancel ha

theorem eq_zero_of_mul_eq_zero_right {a b : K} (h : F.mul a b = F.zero) (hb : b ≠ F.zero) :
    a = F.zero := by
  have h1 := congrArg (fun x => F.mul x (F.inv b)) h
  dsimp only at h1
  rw [F.mul_assoc, F.mul_inv_cancel hb, F.mul_one, F.zero_mul] at h1
  exact h1

def sub (a b : K) : K := F.add a (F.neg b)

end FieldLike

def fSum {K : Type u} (F : FieldLike K) {n : Nat} (f : Fin n → K) : K :=
  finSum F.zero F.add f

theorem fSum_zero_dim {K : Type u} (F : FieldLike K) (f : Fin 0 → K) :
    fSum F f = F.zero := rfl

theorem fSum_succ {K : Type u} (F : FieldLike K) {n : Nat} (f : Fin (n + 1) → K) :
    fSum F f = F.add (fSum F (fun i => f i.castSucc)) (f (Fin.last n)) := rfl

theorem fSum_congr {K : Type u} (F : FieldLike K) {n : Nat} {f g : Fin n → K}
    (h : ∀ i, f i = g i) : fSum F f = fSum F g :=
  finSum_congr F.zero F.add h

theorem fSum_eq_zero {K : Type u} (F : FieldLike K) {n : Nat} {f : Fin n → K}
    (h : ∀ i, f i = F.zero) : fSum F f = F.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [fSum_succ, ih (fun i => h i.castSucc), h (Fin.last m), F.add_zero]

theorem fSum_single {K : Type u} (F : FieldLike K) {n : Nat} (j : Fin n) {f : Fin n → K}
    (h : ∀ i, i ≠ j → f i = F.zero) : fSum F f = f j := by
  induction n with
  | zero => exact j.elim0
  | succ m ih =>
    rw [fSum_succ]
    cases j using Fin.lastCases with
    | last =>
      have hpre : fSum F (fun i : Fin m => f i.castSucc) = F.zero := by
        apply fSum_eq_zero
        intro i
        apply h i.castSucc
        intro heq
        have hv := congrArg Fin.val heq
        have := i.isLt
        simp [Fin.last] at hv
        omega
      rw [hpre, F.zero_add]
    | cast j' =>
      have hlast : f (Fin.last m) = F.zero := by
        apply h (Fin.last m)
        intro heq
        have hv := congrArg Fin.val heq
        have := j'.isLt
        simp [Fin.last] at hv
        omega
      rw [hlast, F.add_zero]
      apply ih j'
      intro i hine
      apply h i.castSucc
      intro heq
      have hv := congrArg Fin.val heq
      exact hine (Fin.ext hv)

theorem fSum_add {K : Type u} (F : FieldLike K) {n : Nat} (f g : Fin n → K) :
    F.add (fSum F f) (fSum F g) = fSum F (fun i => F.add (f i) (g i)) := by
  induction n with
  | zero => exact F.add_zero F.zero
  | succ m ih =>
    simp only [fSum_succ]
    rw [← ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [F.add_assoc, ← F.add_assoc (f (Fin.last m)), F.add_comm (f (Fin.last m)),
        F.add_assoc, ← F.add_assoc]

theorem fSum_neg {K : Type u} (F : FieldLike K) {n : Nat} (f : Fin n → K) :
    F.neg (fSum F f) = fSum F (fun i => F.neg (f i)) := by
  induction n with
  | zero => exact F.neg_zero
  | succ m ih =>
    simp only [fSum_succ]
    rw [F.neg_add, ih]

theorem fSum_mul_left {K : Type u} (F : FieldLike K) {n : Nat} (c : K) (f : Fin n → K) :
    F.mul c (fSum F f) = fSum F (fun i => F.mul c (f i)) := by
  induction n with
  | zero => exact F.mul_zero c
  | succ m ih =>
    simp only [fSum_succ]
    rw [F.left_distrib, ih]

theorem fSum_mul_right {K : Type u} (F : FieldLike K) {n : Nat} (f : Fin n → K) (c : K) :
    F.mul (fSum F f) c = fSum F (fun i => F.mul (f i) c) := by
  induction n with
  | zero => exact F.zero_mul c
  | succ m ih =>
    simp only [fSum_succ]
    rw [F.right_distrib, ih]

theorem fSum_swap {K : Type u} (F : FieldLike K) {m n : Nat} (f : Fin m → Fin n → K) :
    fSum F (fun i => fSum F (fun j => f i j)) =
      fSum F (fun j => fSum F (fun i => f i j)) := by
  have hzero : ∀ k : Nat, F.zero = fSum F (fun _ : Fin k => F.zero) := fun k =>
    (fSum_eq_zero F (fun _ : Fin k => rfl)).symm
  induction m with
  | zero => exact hzero n
  | succ m ih =>
    simp only [fSum_succ]
    rw [ih (fun i j => f i.castSucc j)]
    exact fSum_add F _ _

theorem skipIdx_last {n : Nat} (i : Fin n) :
    skipIdx (Fin.last n) i = i.castSucc := by
  apply Fin.ext
  simp [skipIdx]

theorem skipIdx_castSucc_castSucc {n : Nat} (q : Fin (n + 1)) (i : Fin n) :
    skipIdx q.castSucc i.castSucc = (skipIdx q i).castSucc := by
  apply Fin.ext
  dsimp only [skipIdx]
  by_cases h : i.val < q.val
  · simp [h]
  · simp [h]

theorem skipIdx_castSucc_last {n : Nat} (q : Fin (n + 1)) :
    skipIdx q.castSucc (Fin.last n) = Fin.last (n + 1) := by
  apply Fin.ext
  have hge : ¬ (n < q.val) := by
    have := q.isLt
    omega
  simp [skipIdx, Fin.last, hge]

/-- Splitting a finite sum over `Fin (n + 1)` at an arbitrary pivot `p : Fin (n + 1)`. -/
theorem fSum_split_pivot {K : Type u} (F : FieldLike K) {n : Nat}
    (p : Fin (n + 1)) (f : Fin (n + 1) → K) :
    fSum F f = F.add (f p) (fSum F (fun i : Fin n => f (skipIdx p i))) := by
  induction n with
  | zero =>
    rw [fSum_succ, fSum_zero_dim, fSum_zero_dim, F.zero_add, F.add_zero]
    have hp : p = Fin.last 0 := Fin.ext (by omega)
    rw [hp]
  | succ m ih =>
    cases p using Fin.lastCases with
    | last =>
      rw [fSum_succ, F.add_comm]
      congr 1
      apply fSum_congr
      intro i
      rw [skipIdx_last]
    | cast q =>
      rw [fSum_succ, ih q (fun j => f j.castSucc)]
      rw [fSum_succ F (fun i : Fin (m + 1) => f (skipIdx q.castSucc i))]
      rw [skipIdx_castSucc_last q, F.add_assoc]
      congr 1
      congr 1
      apply fSum_congr
      intro i
      rw [skipIdx_castSucc_castSucc]

/-- Linear independence of `n` vectors in `K^r` over `FieldLike K`. -/
def LinIndep {K : Type u} (F : FieldLike K) {n r : Nat} (v : Fin n → Fin r → K) : Prop :=
  ∀ c : Fin n → K, (∀ k : Fin r, fSum F (fun i => F.mul (c i) (v i k)) = F.zero) →
    ∀ i : Fin n, c i = F.zero

/-- **Steinitz / Gaussian Elimination Dimension Bound**:
    Over ANY `FieldLike K`, `n` linearly independent vectors in `K^r` satisfy `n ≤ r`. -/
theorem theorem_linIndep_le_dim {K : Type u} (F : FieldLike K) :
    ∀ {r n : Nat} (v : Fin n → Fin r → K), LinIndep F v → n ≤ r := by
  intro r
  induction r with
  | zero =>
    intro n v hli
    cases n with
    | zero => exact Nat.le_refl 0
    | succ m =>
      have hzero : (fun _ : Fin (m + 1) => F.one) ⟨0, Nat.zero_lt_succ m⟩ = F.zero :=
        hli (fun _ => F.one) (fun k => k.elim0) ⟨0, Nat.zero_lt_succ m⟩
      exact False.elim (F.one_ne_zero hzero)
  | succ r ih =>
    intro n v hli
    cases n with
    | zero => exact Nat.zero_le (r + 1)
    | succ m =>
      open Classical in
      by_cases hall : ∀ i : Fin (m + 1), v i (Fin.last r) = F.zero
      · -- Drop the zero last coordinate: all `m + 1` vectors stay linearly independent in `K^r`!
        let v' : Fin (m + 1) → Fin r → K := fun i k => v i k.castSucc
        have hli' : LinIndep F v' := by
          intro c hc
          apply hli c
          intro k
          cases k using Fin.lastCases with
          | last =>
            apply fSum_eq_zero
            intro i
            rw [hall i, F.mul_zero]
          | cast k' => exact hc k'
        exact Nat.le_trans (ih v' hli') (Nat.le_succ r)
      · -- Find a pivot `p` with `v p (Fin.last r) ≠ 0` and eliminate coordinate `Fin.last r`!
        have hex : ∃ p : Fin (m + 1), v p (Fin.last r) ≠ F.zero := by
          apply Classical.byContradiction
          intro hno
          apply hall
          intro i
          apply Classical.byContradiction
          intro hne
          exact hno ⟨i, hne⟩
        rcases hex with ⟨p, hp⟩
        let piv := v p (Fin.last r)
        let pivInv := F.inv piv
        let ratio : Fin m → K := fun i => F.mul (v (skipIdx p i) (Fin.last r)) pivInv
        let w : Fin m → Fin r → K := fun i k =>
          F.sub (v (skipIdx p i) k.castSucc) (F.mul (ratio i) (v p k.castSucc))
        have hli_w : LinIndep F w := by
          intro c hc
          let dp : K := F.neg (fSum F (fun i : Fin m => F.mul (c i) (ratio i)))
          let d : Fin (m + 1) → K := fun j =>
            if h : j = p then dp
            else c (Classical.choose (exists_skipIdx_of_ne p j h))
          have hd_p : d p = dp := by simp [d]
          have hd_skip : ∀ i : Fin m, d (skipIdx p i) = c i := by
            intro i
            have hne : skipIdx p i ≠ p := skipIdx_ne p i
            dsimp only [d]
            rw [dif_neg hne]
            have hspec := Classical.choose_spec (exists_skipIdx_of_ne p (skipIdx p i) hne)
            have hi_eq := skipIdx_inj p hspec
            rw [hi_eq]
          have hd_zero : ∀ j : Fin (m + 1), d j = F.zero := by
            apply hli d
            intro k
            rw [fSum_split_pivot F p]
            rw [hd_p]
            have hcongr : fSum F (fun i : Fin m => F.mul (d (skipIdx p i)) (v (skipIdx p i) k)) =
                fSum F (fun i : Fin m => F.mul (c i) (v (skipIdx p i) k)) :=
              fSum_congr F (fun i => by rw [hd_skip i])
            rw [hcongr]
            cases k using Fin.lastCases with
            | last =>
              have hdp_mul : F.mul dp piv = F.neg (fSum F (fun i : Fin m => F.mul (c i) (v (skipIdx p i) (Fin.last r)))) := by
                dsimp only [dp]
                rw [F.mul_neg_left, fSum_mul_right]
                congr 1
                apply fSum_congr
                intro i
                dsimp only [ratio]
                rw [F.mul_assoc (c i), F.mul_assoc (v (skipIdx p i) (Fin.last r)),
                    F.inv_mul_cancel hp, F.mul_one]
              change F.add (F.mul dp piv) (fSum F (fun i : Fin m => F.mul (c i) (v (skipIdx p i) (Fin.last r)))) = F.zero
              rw [hdp_mul, F.neg_add_self]
            | cast k' =>
              have hdp_mul : F.mul dp (v p k'.castSucc) =
                  fSum F (fun i : Fin m => F.neg (F.mul (c i) (F.mul (ratio i) (v p k'.castSucc)))) := by
                dsimp only [dp]
                rw [F.mul_neg_left, fSum_mul_right, fSum_neg]
                apply fSum_congr
                intro i
                rw [F.mul_assoc]
              rw [hdp_mul, F.add_comm, fSum_add]
              have hrew : fSum F (fun i : Fin m =>
                    F.add (F.mul (c i) (v (skipIdx p i) k'.castSucc))
                          (F.neg (F.mul (c i) (F.mul (ratio i) (v p k'.castSucc))))) =
                  fSum F (fun i : Fin m => F.mul (c i) (w i k')) := by
                apply fSum_congr
                intro i
                dsimp only [w, FieldLike.sub]
                rw [F.left_distrib, F.mul_neg_right]
              rw [hrew]
              exact hc k'
          intro i
          rw [← hd_skip i]
          exact hd_zero (skipIdx p i)
        exact Nat.succ_le_succ (ih w hli_w)

/-- **Upper-Triangular Matrix Factorization Rank Lower Bound**:
    Over ANY `FieldLike K`, if an `n × n` matrix `H` is upper triangular (`j < i → H i j = 0`)
    with nonzero diagonal (`H i i ≠ 0`) and factors as `H i j = ∑_{k < r} L i k * R k j`,
    then the rows of `L` are linearly independent in `K^r` and `n ≤ r`. -/
theorem theorem_upper_triangular_factor_rank_lb {K : Type u} (F : FieldLike K)
    {n r : Nat} (H : Fin n → Fin n → K) (L : Fin n → Fin r → K) (R : Fin r → Fin n → K)
    (hupper : ∀ i j : Fin n, j.val < i.val → H i j = F.zero)
    (hdiag : ∀ i : Fin n, H i i ≠ F.zero)
    (hfac : ∀ i j : Fin n, H i j = fSum F (fun k : Fin r => F.mul (L i k) (R k j))) :
    LinIndep F L ∧ n ≤ r := by
  have hli : LinIndep F L := by
    intro c hc
    have hstrong : ∀ m : Nat, ∀ j : Fin n, j.val = m → c j = F.zero := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro j hjm
        have hsum0 : fSum F (fun i : Fin n => F.mul (c i) (H i j)) = F.zero := by
          have h1 : fSum F (fun k : Fin r => F.mul (fSum F (fun i : Fin n => F.mul (c i) (L i k))) (R k j)) = F.zero := by
            apply fSum_eq_zero
            intro k
            rw [hc k, F.zero_mul]
          have h2 : fSum F (fun k : Fin r => F.mul (fSum F (fun i : Fin n => F.mul (c i) (L i k))) (R k j)) =
              fSum F (fun i : Fin n => F.mul (c i) (H i j)) := by
            calc fSum F (fun k : Fin r => F.mul (fSum F (fun i : Fin n => F.mul (c i) (L i k))) (R k j))
                = fSum F (fun k : Fin r => fSum F (fun i : Fin n => F.mul (F.mul (c i) (L i k)) (R k j))) := by
                    apply fSum_congr; intro k; exact fSum_mul_right F _ _
              _ = fSum F (fun i : Fin n => fSum F (fun k : Fin r => F.mul (F.mul (c i) (L i k)) (R k j))) :=
                    fSum_swap F _
              _ = fSum F (fun i : Fin n => fSum F (fun k : Fin r => F.mul (c i) (F.mul (L i k) (R k j)))) := by
                    apply fSum_congr; intro i; apply fSum_congr; intro k; exact F.mul_assoc _ _ _
              _ = fSum F (fun i : Fin n => F.mul (c i) (fSum F (fun k : Fin r => F.mul (L i k) (R k j)))) := by
                    apply fSum_congr; intro i; exact (fSum_mul_left F _ _).symm
              _ = fSum F (fun i : Fin n => F.mul (c i) (H i j)) := by
                    apply fSum_congr; intro i; rw [← hfac i j]
          rw [← h2]; exact h1
        have hsingle : fSum F (fun i : Fin n => F.mul (c i) (H i j)) = F.mul (c j) (H j j) := by
          apply fSum_single F j
          intro i hine
          by_cases hlt : i.val < j.val
          · have hci : c i = F.zero := ih i.val (by omega) i rfl
            rw [hci, F.zero_mul]
          · have hgt : j.val < i.val := by
              have hne : i.val ≠ j.val := fun hv => hine (Fin.ext hv)
              omega
            rw [hupper i j hgt, F.mul_zero]
        rw [hsingle] at hsum0
        exact F.eq_zero_of_mul_eq_zero_right hsum0 (hdiag j)
    intro i
    exact hstrong i.val i rfl
  exact ⟨hli, theorem_linIndep_le_dim F L hli⟩

-- ---------------- Linear Matrix Representations & Hankel Matrix ----------------

/-- Arbitrary-field linear representation `f(u) = α M_{a_1} ... M_{a_l} ω` of dimension `r`. -/
structure LinearMatrixRep {K : Type u} (F : FieldLike K) (d r : Nat) where
  alpha : Fin r → K
  omega : Fin r → K
  mat : SignedAlpha d → Fin r → Fin r → K

def vecMatF {K : Type u} (F : FieldLike K) {r : Nat}
    (v : Fin r → K) (M : Fin r → Fin r → K) : Fin r → K :=
  fun j => fSum F (fun i => F.mul (v i) (M i j))

def matVecF {K : Type u} (F : FieldLike K) {r : Nat}
    (M : Fin r → Fin r → K) (w : Fin r → K) : Fin r → K :=
  fun i => fSum F (fun j => F.mul (M i j) (w j))

def evalVecF {K : Type u} (F : FieldLike K) {d r : Nat}
    (mat : SignedAlpha d → Fin r → Fin r → K) : (Fin r → K) → Word d → (Fin r → K)
  | v, [] => v
  | v, a :: u => evalVecF F mat (vecMatF F v (mat a)) u

def evalRightF {K : Type u} (F : FieldLike K) {d r : Nat}
    (mat : SignedAlpha d → Fin r → Fin r → K) : Word d → (Fin r → K) → (Fin r → K)
  | [], w => w
  | a :: u, w => matVecF F (mat a) (evalRightF F mat u w)

def dotVecF {K : Type u} (F : FieldLike K) {r : Nat} (v w : Fin r → K) : K :=
  fSum F (fun i => F.mul (v i) (w i))

def LinearMatrixRep.eval {K : Type u} {F : FieldLike K} {d r : Nat}
    (M : LinearMatrixRep F d r) (u : Word d) : K :=
  dotVecF F (evalVecF F M.mat M.alpha u) M.omega

theorem dotVecF_vecMatF_eq_matVecF {K : Type u} (F : FieldLike K) {r : Nat}
    (v : Fin r → K) (A : Fin r → Fin r → K) (w : Fin r → K) :
    dotVecF F (vecMatF F v A) w = dotVecF F v (matVecF F A w) := by
  unfold dotVecF vecMatF matVecF
  calc fSum F (fun j => F.mul (fSum F (fun i => F.mul (v i) (A i j))) (w j))
      = fSum F (fun j => fSum F (fun i => F.mul (F.mul (v i) (A i j)) (w j))) := by
          apply fSum_congr; intro j; exact fSum_mul_right F _ _
    _ = fSum F (fun i => fSum F (fun j => F.mul (F.mul (v i) (A i j)) (w j))) :=
          fSum_swap F _
    _ = fSum F (fun i => fSum F (fun j => F.mul (v i) (F.mul (A i j) (w j)))) := by
          apply fSum_congr; intro i; apply fSum_congr; intro j; exact F.mul_assoc _ _ _
    _ = fSum F (fun i => F.mul (v i) (fSum F (fun j => F.mul (A i j) (w j)))) := by
          apply fSum_congr; intro i; exact (fSum_mul_left F _ _).symm

theorem evalVecF_append {K : Type u} (F : FieldLike K) {d r : Nat}
    (mat : SignedAlpha d → Fin r → Fin r → K) (v : Fin r → K) (u1 u2 : Word d) :
    evalVecF F mat v (u1 ++ u2) = evalVecF F mat (evalVecF F mat v u1) u2 := by
  induction u1 generalizing v with
  | nil => rfl
  | cons a u1 ih => exact ih (vecMatF F v (mat a))

theorem dotVecF_evalVecF_eq_evalRightF {K : Type u} (F : FieldLike K) {d r : Nat}
    (mat : SignedAlpha d → Fin r → Fin r → K) (u : Word d) :
    ∀ (v w : Fin r → K), dotVecF F (evalVecF F mat v u) w = dotVecF F v (evalRightF F mat u w) := by
  induction u with
  | nil => intro _ _; rfl
  | cons a u ih =>
    intro v w
    simp only [evalVecF, evalRightF]
    rw [ih (vecMatF F v (mat a)) w]
    exact dotVecF_vecMatF_eq_matVecF F v (mat a) (evalRightF F mat u w)

theorem LinearMatrixRep.eval_append_factor {K : Type u} {F : FieldLike K} {d r : Nat}
    (M : LinearMatrixRep F d r) (u1 u2 : Word d) :
    M.eval (u1 ++ u2) =
      fSum F (fun k : Fin r =>
        F.mul (evalVecF F M.mat M.alpha u1 k) (evalRightF F M.mat u2 M.omega k)) := by
  unfold LinearMatrixRep.eval
  rw [evalVecF_append, dotVecF_evalVecF_eq_evalRightF]
  rfl

theorem repeatWord_add {d : Nat} (A : Word d) (m n : Nat) :
    repeatWord A (m + n) = repeatWord A m ++ repeatWord A n := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih =>
    rw [Nat.succ_add, repeatWord, repeatWord, ih, List.append_assoc]

/-- The `(J + 1) × (J + 1)` Hankel matrix `H_{i,j} = f(u A^{i + J - j} v)`. -/
def hankelMatrix {K : Type u} {F : FieldLike K} {d r : Nat}
    (M : LinearMatrixRep F d r) (u A v : Word d) (J : Nat)
    (i j : Fin (J + 1)) : K :=
  M.eval (u ++ repeatWord A (i.val + J - j.val) ++ v)

/-- **Crown-Jewel Theorem 3 (`OrderCuts/Tower.md §1, §3` — Hankel Rank Lower Bound)**:
    Over ANY field `FieldLike K`, if an `r`-dimensional linear representation `M` satisfies
    `f(u A^J v) ≠ 0` and `f(u A^j v) = 0` for all `j > J`, then:
    1. The `(J + 1) × (J + 1)` Hankel matrix `H_{i,j} = f(u A^{i + J - j} v)` is
       upper triangular (`j < i → H i j = 0`) with nonzero diagonal (`H i i ≠ 0`);
    2. `H` factors through `r` dimensions;
    3. **`J + 1 ≤ r`** unconditionally (even allowing arbitrary negative / field cancellations!). -/
theorem theorem_hankel_upper_triangular_rank_lower_bound {K : Type u} (F : FieldLike K)
    {d r : Nat} (M : LinearMatrixRep F d r) (u A v : Word d) (J : Nat)
    (hJ : M.eval (u ++ repeatWord A J ++ v) ≠ F.zero)
    (hgt : ∀ j : Nat, J < j → M.eval (u ++ repeatWord A j ++ v) = F.zero) :
    (∀ i j : Fin (J + 1), j.val < i.val → hankelMatrix M u A v J i j = F.zero) ∧
    (∀ i : Fin (J + 1), hankelMatrix M u A v J i i ≠ F.zero) ∧
    J + 1 ≤ r := by
  let H := hankelMatrix M u A v J
  have hupper : ∀ i j : Fin (J + 1), j.val < i.val → H i j = F.zero := by
    intro i j hij
    apply hgt (i.val + J - j.val)
    omega
  have hdiag : ∀ i : Fin (J + 1), H i i ≠ F.zero := by
    intro i
    have heq : i.val + J - i.val = J := by omega
    dsimp only [H, hankelMatrix]
    rw [heq]
    exact hJ
  let L : Fin (J + 1) → Fin r → K := fun i =>
    evalVecF F M.mat M.alpha (u ++ repeatWord A i.val)
  let R : Fin r → Fin (J + 1) → K := fun k j =>
    evalRightF F M.mat (repeatWord A (J - j.val) ++ v) M.omega k
  have hfac : ∀ i j : Fin (J + 1), H i j = fSum F (fun k : Fin r => F.mul (L i k) (R k j)) := by
    intro i j
    have hjle : j.val ≤ J := Nat.le_of_lt_succ j.isLt
    have hexp : i.val + J - j.val = i.val + (J - j.val) := by omega
    dsimp only [H, hankelMatrix, L, R]
    rw [hexp, repeatWord_add]
    have hword : u ++ (repeatWord A i.val ++ repeatWord A (J - j.val)) ++ v =
        (u ++ repeatWord A i.val) ++ (repeatWord A (J - j.val) ++ v) := by
      simp [List.append_assoc]
    rw [hword]
    exact M.eval_append_factor _ _
  have hlb := theorem_upper_triangular_factor_rank_lb F H L R hupper hdiag hfac
  exact ⟨hupper, hdiag, hlb.2⟩

/-- **Tower Corollary (`OrderCuts/Tower.md §1, §3`)**:
    If `f(u A^{m0} v) ≠ 0` and `f(u A^j v) = 0` for all `j > N` (where `m0 ≤ N`),
    then choosing the last nonzero index `J ∈ [m0, N]` immediately yields **`m0 + 1 ≤ r`**!
    - For `Tower.md §1` (`m0 = m + 1`, `N = m + 2`): `m + 2 ≤ r`.
    - For `Tower.md §3` (`m0 = N + 1`, `N' = |v| + 1`): `N + 2 ≤ r`. -/
theorem theorem_hankel_last_nonzero_rank_lower_bound {K : Type u} (F : FieldLike K)
    {d r : Nat} (M : LinearMatrixRep F d r) (u A v : Word d) (m0 N : Nat)
    (hle : m0 ≤ N)
    (hm0 : M.eval (u ++ repeatWord A m0 ++ v) ≠ F.zero)
    (hvanish : ∀ j : Nat, N < j → M.eval (u ++ repeatWord A j ++ v) = F.zero) :
    ∃ J : Nat, m0 ≤ J ∧ J ≤ N ∧
      M.eval (u ++ repeatWord A J ++ v) ≠ F.zero ∧
      (∀ j : Nat, J < j → M.eval (u ++ repeatWord A j ++ v) = F.zero) ∧
      m0 + 1 ≤ r := by
  open Classical in
  have hexLast : ∀ gap : Nat,
      ∀ k : Nat, k = m0 + gap →
        (∀ j : Nat, k < j → M.eval (u ++ repeatWord A j ++ v) = F.zero) →
        ∃ J : Nat, m0 ≤ J ∧ J ≤ k ∧
          M.eval (u ++ repeatWord A J ++ v) ≠ F.zero ∧
          (∀ j : Nat, J < j → M.eval (u ++ repeatWord A j ++ v) = F.zero) := by
    intro gap
    induction gap with
    | zero =>
      intro k hk hv
      rw [hk, Nat.add_zero] at hv
      exact ⟨m0, Nat.le_refl m0, by omega, hm0, hv⟩
    | succ g ih =>
      intro k hk hv
      by_cases hk0 : M.eval (u ++ repeatWord A k ++ v) = F.zero
      · have hv' : ∀ j : Nat, m0 + g < j → M.eval (u ++ repeatWord A j ++ v) = F.zero := by
          intro j hj
          by_cases hjk : j = k
          · subst hjk; exact hk0
          · exact hv j (by omega)
        rcases ih (m0 + g) rfl hv' with ⟨J, h1, h2, h3, h4⟩
        exact ⟨J, h1, by omega, h3, h4⟩
      · exact ⟨k, by omega, Nat.le_refl k, hk0, hv⟩
  rcases hexLast (N - m0) N (by omega) hvanish with ⟨J, hm0J, hJN, hJnz, hJvan⟩
  have hrank := (theorem_hankel_upper_triangular_rank_lower_bound F M u A v J hJnz hJvan).2.2
  exact ⟨J, hm0J, hJN, hJnz, hJvan, by omega⟩

/-- Ordered field extension of `FieldLike K` (models `ℚ`, `ℝ`, etc., zero Mathlib).
    Directly induces a `PosSemiring K`, so `theorem_ordercuts_three_way_equivalence`
    applies verbatim to nonnegative matrices over ANY ordered field (including `ℝ`). -/
structure OrderedFieldLike (K : Type u) extends FieldLike K where
  le : K → K → Prop
  lt : K → K → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  lt_iff_le_ne : ∀ a b, lt a b ↔ le a b ∧ a ≠ b
  zero_lt_one : lt zero one
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  add_lt_add_of_lt_of_le : ∀ {a b c d}, lt a b → le c d → lt (add a c) (add b d)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)

def OrderedFieldLike.toPosSemiring {K : Type u} (O : OrderedFieldLike K) : PosSemiring K where
  zero := O.zero
  one := O.one
  add := O.add
  mul := O.mul
  nonneg a := O.le O.zero a
  pos a := O.lt O.zero a
  zero_nonneg := O.le_refl O.zero
  one_nonneg := ((O.lt_iff_le_ne O.zero O.one).1 O.zero_lt_one).1
  one_pos := O.zero_lt_one
  not_pos_zero := fun h => ((O.lt_iff_le_ne O.zero O.zero).1 h).2 rfl
  pos_imp_nonneg := fun h => ((O.lt_iff_le_ne O.zero _).1 h).1
  eq_zero_of_nonneg_not_pos := fun {a} hnn hnp => by
    open Classical in
    apply Classical.byContradiction
    intro hne
    exact hnp ((O.lt_iff_le_ne O.zero a).2 ⟨hnn, fun h => hne h.symm⟩)
  add_zero := O.add_zero
  zero_add := O.zero_add
  add_assoc := O.add_assoc
  add_comm := O.add_comm
  mul_zero := O.mul_zero
  zero_mul := O.zero_mul
  mul_one := O.mul_one
  one_mul := O.one_mul
  mul_assoc := O.mul_assoc
  left_distrib := O.left_distrib
  right_distrib := O.right_distrib
  add_nonneg := fun {a b} ha hb => by
    have h := O.add_le_add ha hb
    rwa [O.add_zero] at h
  mul_nonneg := O.mul_nonneg
  add_pos_iff := fun {a b} ha hb => by
    constructor
    · intro hab
      open Classical in
      apply Classical.byContradiction
      intro hnor
      have ha0 : a = O.zero := by
        apply Classical.byContradiction
        intro hne
        exact hnor (Or.inl ((O.lt_iff_le_ne O.zero a).2 ⟨ha, fun h => hne h.symm⟩))
      have hb0 : b = O.zero := by
        apply Classical.byContradiction
        intro hne
        exact hnor (Or.inr ((O.lt_iff_le_ne O.zero b).2 ⟨hb, fun h => hne h.symm⟩))
      rw [ha0, hb0, O.add_zero] at hab
      exact ((O.lt_iff_le_ne O.zero O.zero).1 hab).2 rfl
    · rintro (hpa | hpb)
      · have h := O.add_lt_add_of_lt_of_le hpa hb
        rwa [O.add_zero] at h
      · have h := O.add_lt_add_of_lt_of_le hpb ha
        rw [O.add_zero, O.add_comm] at h
        exact h
  mul_pos_iff := fun {a b} ha hb => by
    constructor
    · intro hab
      have hne : O.mul a b ≠ O.zero := fun h => ((O.lt_iff_le_ne O.zero _).1 hab).2 h.symm
      have ha_ne : a ≠ O.zero := fun h => hne (by rw [h, O.zero_mul])
      have hb_ne : b ≠ O.zero := fun h => hne (by rw [h, O.mul_zero])
      exact ⟨(O.lt_iff_le_ne O.zero a).2 ⟨ha, fun h => ha_ne h.symm⟩,
             (O.lt_iff_le_ne O.zero b).2 ⟨hb, fun h => hb_ne h.symm⟩⟩
    · rintro ⟨hpa, hpb⟩
      exact O.mul_pos hpa hpb

/-- **End-to-End Concrete `Tower.md §3` Lower Bound**:
    For `q = X_2 X_1⁻¹` on `concreteStackAction 2`, `q^j(o) = 2^j :: [0]`, and any
    word `v : Word 2` can remove at most `|v|` leading `2`s, so `q^j v ∉ P_2` for all
    `j > |v|`. Consequently, ANY `r`-dimensional linear representation over ANY field
    `FieldLike K` that vanishes outside `P_2` and is nonzero on `q^{m0} v` satisfies
    **`m0 + 1 ≤ r`**! -/
theorem theorem_tower_q_pow_concrete_rank_lower_bound {K : Type u} (F : FieldLike K)
    {r : Nat} (M : LinearMatrixRep F 2 r)
    (hsafe : ∀ u : Word 2, ¬ PosLang (concreteStackAction 2) u → M.eval u = F.zero)
    (v : Word 2) (m0 : Nat)
    (hpos : M.eval (repeatWord [Sum.inl ⟨1, Nat.lt_succ_self 1⟩, Sum.inr ⟨0, Nat.zero_lt_succ 1⟩] m0 ++ v) ≠ F.zero) :
    m0 + 1 ≤ r := by
  let q : Word 2 := [Sum.inl ⟨1, Nat.lt_succ_self 1⟩, Sum.inr ⟨0, Nat.zero_lt_succ 1⟩]
  -- Helper: `a :: List.replicate k a ++ rest = List.replicate k a ++ a :: rest`
  have hrep_shift : ∀ (k : Nat) (rest : List Nat),
      2 :: (List.replicate k 2 ++ rest) = List.replicate k 2 ++ (2 :: rest) := by
    intro k rest
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append]
      exact congrArg (2 :: ·) ih
  -- Each letter in `Word 2` reduces a leading run of `≥ 2` copies of `2` by at most `1`.
  have hrun2_step : ∀ (a : SignedAlpha 2) (k : Nat) (s : ValidStack) (rest : List Nat),
      s.val = List.replicate (k + 2) 2 ++ rest →
      ∃ rest', ((concreteStackAction 2).letterAut a |>.toFun s).val =
        List.replicate (k + 1) 2 ++ rest' := by
    intro a k s rest hs_eq
    cases a with
    | inl e =>
      change ∃ rest', stepPosList (e.val + 1) s.val = List.replicate (k + 1) 2 ++ rest'
      rw [hs_eq]
      have he : e.val = 0 ∨ e.val = 1 := by have := e.isLt; omega
      rcases he with h0 | h1
      · rw [h0]
        refine ⟨2 :: rest, ?_⟩
        simp only [List.replicate_succ, List.cons_append, stepPosList]
        exact congrArg (2 :: ·) (hrep_shift k rest)
      · rw [h1]
        refine ⟨2 :: 2 :: rest, ?_⟩
        simp only [List.replicate_succ, List.cons_append, stepPosList]
        have h1' := hrep_shift k rest
        have h2' := hrep_shift k (2 :: rest)
        rw [← h2', ← h1']
        simp
    | inr e =>
      change ∃ rest', stepNegList (e.val + 1) s.val = List.replicate (k + 1) 2 ++ rest'
      rw [hs_eq]
      have he : e.val = 0 ∨ e.val = 1 := by have := e.isLt; omega
      rcases he with h0 | h1
      · rw [h0]
        refine ⟨2 :: rest, ?_⟩
        simp only [List.replicate_succ, List.cons_append, stepNegList]
        exact congrArg (2 :: ·) (hrep_shift k rest)
      · rw [h1]
        refine ⟨rest, ?_⟩
        simp [List.replicate_succ, stepNegList]
  have hrun2_word : ∀ (w : Word 2) (j : Nat) (s : ValidStack) (rest : List Nat),
      w.length < j →
      s.val = List.replicate j 2 ++ rest →
      ∃ rest', ((concreteStackAction 2).evalWord w s).val =
        List.replicate (j - w.length) 2 ++ rest' := by
    intro w
    induction w with
    | nil =>
      intro j s rest _ hs_eq
      exact ⟨rest, by simpa [SignedOrderAction.evalWord] using hs_eq⟩
    | cons a w ih =>
      intro j s rest hlt hs_eq
      simp only [List.length_cons] at hlt
      cases j with
      | zero => omega
      | succ j1 =>
        cases j1 with
        | zero => omega
        | succ k =>
          rcases hrun2_step a k s rest hs_eq with ⟨rest1, hst1⟩
          rcases ih (k + 1) ((concreteStackAction 2).letterAut a |>.toFun s) rest1 (by omega) hst1 with ⟨rest2, hst2⟩
          refine ⟨rest2, ?_⟩
          simp only [List.length_cons]
          have hsub : k + 1 + 1 - (w.length + 1) = k + 1 - w.length := by omega
          rw [hsub]
          exact hst2
  have hvanish : ∀ j : Nat, Nat.max m0 v.length < j →
      M.eval ([] ++ repeatWord q j ++ v) = F.zero := by
    intro j hj
    have hvlt : v.length < j := by simp only [Nat.max_def] at hj; split at hj <;> omega
    apply hsafe
    intro hposLang
    have hq_val : ((concreteStackAction 2).evalWord (repeatWord q j) baseStack).val =
        List.replicate j 2 ++ [0] := witness_tower_q_pow j
    rcases hrun2_word v j ((concreteStackAction 2).evalWord (repeatWord q j) baseStack) [0] hvlt hq_val with
      ⟨rest', hfinal⟩
    have heval : ((concreteStackAction 2).evalWord ([] ++ repeatWord q j ++ v) baseStack).val =
        List.replicate (j - v.length) 2 ++ rest' := by
      simp only [List.nil_append, SignedOrderAction.evalWord_append]
      exact hfinal
    have hle : stackLe [0] ((concreteStackAction 2).evalWord ([] ++ repeatWord q j ++ v) baseStack).val := hposLang
    rw [heval] at hle
    have hge1 : ∃ t, j - v.length = t + 1 := ⟨j - v.length - 1, by omega⟩
    rcases hge1 with ⟨t, ht⟩
    rw [ht, List.replicate_succ, List.cons_append] at hle
    simp [stackLe] at hle
  have hm0_le : m0 ≤ Nat.max m0 v.length := Nat.le_max_left m0 v.length
  have hm0_nz : M.eval ([] ++ repeatWord q m0 ++ v) ≠ F.zero := by
    simpa [q] using hpos
  rcases theorem_hankel_last_nonzero_rank_lower_bound F M [] q v m0 (Nat.max m0 v.length) hm0_le hm0_nz hvanish with
    ⟨_, _, _, _, _, hrank⟩
  exact hrank

end Part4HankelRankLowerBound

-- ============================================================================
-- Section 5: Master Packaging Theorem (`Track 45A`)
-- ============================================================================

/-- **Track 45A Master Theorem**:
    Simultaneously packages all four machine-checked pillars of `cdd102`'s `OrderCuts`
    automata and rank lower-bound theory in standalone `Init`-only Lean `4.24.0`:
    1. Exact 3-way equivalence & exact equality of minimum sizes (`SafeNFA` = `GreedyCutChain`
       = `StrictGreedyCutChain` = `NonNegMatrixRep` over any `PosSemiring`);
    2. Concrete timestamped stack semantics (`concreteStackAction`) with exact pointwise
       generator monotonicity (`X_1 ≥ ... ≥ X_d`, `X_1⁻¹ ≤ ... ≤ X_d⁻¹`);
    3. Exact unconditional soundness & greedy optimality of the `k = 1` blind cut automaton
       (plus tightness witness showing `c = 0` with finite `h` is unsound);
    4. Exact upper-triangular Hankel matrix rank lower bound `J + 1 ≤ r` over ANY field
       `FieldLike K` (plus the last-nonzero `Tower.md` corollary `m0 + 1 ≤ r`). -/
theorem track45a_ordercuts_master :
    (∀ (d : Nat) (act : SignedOrderAction d) (R : Type) (S : PosSemiring R)
        (W : List (Word d)) (r : Nat),
      ExistsSafeNFA act W r ↔
        ExistsGreedyCutChain act W r ∧ ExistsNonNegMatrixRep act S W r) ∧
    (∀ (d : Nat) (act : SignedOrderAction d) (R : Type) (S : PosSemiring R)
        (W : List (Word d)),
      (∀ w ∈ W, PosLang act w) →
      ∃ r : Nat,
        IsMinSize (ExistsSafeNFA act W) r ∧
        IsMinSize (ExistsGreedyCutChain act W) r ∧
        IsMinSize (ExistsStrictGreedyCutChain act W) r ∧
        IsMinSize (ExistsNonNegMatrixRep act S W) r) ∧
    (∀ {e1 e2 : Nat}, 1 ≤ e1 → e1 ≤ e2 → ∀ {s : List Nat}, StackOK s →
      stackLe (stepPosList e2 s) (stepPosList e1 s) ∧
      stackLe (stepNegList e1 s) (stepNegList e2 s)) ∧
    (∀ (d : Nat) (u : Word d),
      k1LowerBound (k1Run u) ((concreteStackAction d).evalWord u baseStack).val ∧
      (k1Accepts u → PosLang (concreteStackAction d) u) ∧
      ((k1Run u).2 = none → k1Accepts u ∧ PosLang (concreteStackAction d) u)) ∧
    (∀ (K : Type) (F : FieldLike K) (d r : Nat) (M : LinearMatrixRep F d r)
        (u A v : Word d) (J : Nat),
      M.eval (u ++ repeatWord A J ++ v) ≠ F.zero →
      (∀ j : Nat, J < j → M.eval (u ++ repeatWord A j ++ v) = F.zero) →
      J + 1 ≤ r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d act R S W r
    exact theorem_ordercuts_three_way_equivalence act S W r
  · intro d act R S W hW
    exact theorem_ordercuts_min_size_exists_and_equal act S W hW
  · intro e1 e2 h1 h12 s hs
    exact theorem_concrete_generator_monotone h1 h12 hs
  · intro d u
    have h := theorem_k1_cut_automaton_soundness u
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  · intro K F d r M u A v J hJ hgt
    exact (theorem_hankel_upper_triangular_rank_lower_bound F M u A v J hJ hgt).2.2

end S8S10.OrderCutsAutomataEquiv
