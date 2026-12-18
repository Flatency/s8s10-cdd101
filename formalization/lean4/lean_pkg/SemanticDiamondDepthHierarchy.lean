/-!
Sprint 44 — Track 44D (`Candidate 101` / `s8s10-cdd101`):
Exact Semantic Diamond-Depth & Bounded-`ConjSh`-Depth Hierarchy.

Standalone `Init`-only Lean `4.24.0` formalization (zero Mathlib, zero external imports,
zero warnings, zero stdout, standard Lean axioms only).

Core machine-checked theorems:
  1. **Unconditional Subadditivity of Breakpoint Count `B` and Piece Count `P` on `PAHomeo`**:
     - Genuine piecewise-affine order-preserving homeomorphisms over any ordered field `F`
       with canonical exact breakpoint list `bps` (`x ∈ g.bps ↔ ¬ LocallyAffineAt F g.fwd x`).
     - `theorem_PAHomeo_B_id` (`B(id) = 0`), `theorem_PAHomeo_B_inv` (`B(g⁻¹) = B(g)`),
       `theorem_PAHomeo_B_subadd` (`B(g1 ∘ g2) ≤ B(g1) + B(g2)`),
       `theorem_PAHomeo_P_subadd` (`P(g1 ∘ g2) - 1 ≤ (P(g1) - 1) + (P(g2) - 1)`).
     - `theorem_tree_B_le_sum_leaves` and `theorem_tree_P_le_sum_leaves`: in any sharing-free
       expression tree, `B(eval t) ≤ sumLeafB t` and `P(eval t) ≤ sumLeafP t`.
  2. **Exact Bounded-`ConjSh`-Depth Theorem on `D / ≡_F`**:
     - `theorem_bounded_ampSharingDepth_pow2_bound`: for any path-simple derivation `t`,
       `2 ^ (t.rank - t.ampSharingDepth) - 1 ≤ t.ampClasses.length`.
     - `theorem_bounded_conjShDepth_semStCAS`: under `NoFFSelfSquaring S`,
       `d_conj ≤ K ⇒ SemStCAS_le D (K + log2Nat (|V_ff / ≡_F| + 1))`
       (even if total `ConjSh = Ω(u)` across parallel branches!).
     - `theorem_bounded_conjShDepth_detQuasiPolyRAM`: ANY constant `d_conj = O(1)` (or
       even `d_conj ≤ C * log2Nat (D.n + 1)`) implies `SemStCAS = O(log n)` and hence
       `DetQuasiPolyRAM`.
  3. **Exact Semantic Diamond-Depth Hierarchy Theorem (via Subadditivity!)**:
     - `theorem_diamondDepth_piece_bound`: for ANY semantically consistent `t` with
       `atomBound B0`, `S.P t.val ≤ 2 ^ t.diamondDepth * t.distinctVals.length * B0`.
     - `theorem_diamondDepth_const_linear_detPolyRAM`:
       `DiamondDepth ≤ K = O(1) ⇒ P_max ≤ 2 ^ K * D.n * B0 = O(D.n)` (LINEAR `P_max` ⇒ `DetPolyRAM`!).
     - `theorem_diamondDepth_log_detPolyRAM`:
       `DiamondDepth ≤ C * log2Nat (D.n + 1) ⇒ P_max ≤ (D.n + 1) ^ (C + 1) * B0` (POLYNOMIAL `P_max` ⇒ `DetPolyRAM`!).
     - `theorem_diamondDepth_polylog_detQuasiPolyRAM`:
       `DiamondDepth ≤ C * (log2Nat (D.n + 1)) ^ 2 ⇒ P_max ≤ 2 ^ (C * (log2Nat (D.n + 1)) ^ 2) * D.n * B0` (`DetQuasiPolyRAM`!).
  4. **Non-Vacuity & Tightness Witnesses**:
     - `nestedDiamondTree B0 d`: achieves exact `diamondDepth = d` and `B = 2 ^ d * B0` (`P = 2 ^ d * B0 + 1`).
     - `parallelConjDiamonds B0 m` in `TagDomain` (which satisfies `NoFFSelfSquaring`):
       for `m ≥ 1`, achieves total `conjSharingCount = m`, nesting depth `conjSharingDepth = 1`,
       `diamondDepth = 1`, and linear `P = 6 * m * B0 + 1`.
  5. **Master Theorem (`track44d_semantic_diamond_depth_hierarchy_master`)**.
-/

namespace S8S10.SemanticDiamondDepthHierarchy

/-! ## Part 0: Constructive `log2Nat` & List Membership/Dedup Helpers -/

def log2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + log2Aux fuel (n / 2)

def log2Nat (n : Nat) : Nat := log2Aux n n

theorem one_le_pow_of_pos (a n : Nat) (ha : 1 ≤ a) : 1 ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul ih ha
    omega

theorem lt_pow2_log2Aux_succ :
    ∀ (fuel n : Nat), n ≤ fuel → n < 2 ^ (log2Aux fuel n + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hle
    have : n = 0 := by omega
    subst this
    simp [log2Aux]
  | succ f ih =>
    intro n hle
    simp only [log2Aux]
    split
    · rename_i h1
      simp
      omega
    · rename_i hgt
      have hhalf_le : n / 2 ≤ f := by omega
      have hrec := ih (n / 2) hhalf_le
      have hpow : 2 ^ (1 + log2Aux f (n / 2) + 1) = 2 * 2 ^ (log2Aux f (n / 2) + 1) := by
        have heq : 1 + log2Aux f (n / 2) + 1 = (log2Aux f (n / 2) + 1) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      omega

theorem le_pow2_log2Nat_succ (n : Nat) : n + 1 ≤ 2 ^ (log2Nat (n + 2) + 1) := by
  have hlt := lt_pow2_log2Aux_succ (n + 2) (n + 2) (Nat.le_refl _)
  change n + 2 < 2 ^ (log2Nat (n + 2) + 1) at hlt
  omega

theorem pow2_log2Aux_le :
    ∀ (fuel n : Nat), 1 ≤ n → n ≤ fuel → 2 ^ log2Aux fuel n ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n h1 hle
    omega
  | succ f ih =>
    intro n h1 hle
    simp only [log2Aux]
    split
    · simp
      omega
    · rename_i hgt
      have hhalf1 : 1 ≤ n / 2 := by omega
      have hhalf_le : n / 2 ≤ f := by omega
      have hrec := ih (n / 2) hhalf1 hhalf_le
      have hpow : 2 ^ (1 + log2Aux f (n / 2)) = 2 * 2 ^ log2Aux f (n / 2) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega

theorem pow2_log2Nat_le (n : Nat) (h : 1 ≤ n) : 2 ^ log2Nat n ≤ n :=
  pow2_log2Aux_le n n h (Nat.le_refl n)

theorem pow2_le_implies_le_log2Aux :
    ∀ (fuel n s : Nat), n ≤ fuel → 2 ^ s ≤ n → s ≤ log2Aux fuel n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n s hle hpow
    have hn : n = 0 := by omega
    subst hn
    have hpos : 1 ≤ 2 ^ s := one_le_pow_of_pos 2 s (by omega)
    omega
  | succ f ih =>
    intro n s hle hpow
    simp only [log2Aux]
    split
    · rename_i h1
      cases s with
      | zero => omega
      | succ s' =>
        have h2 : 2 ≤ 2 ^ (s' + 1) := by
          rw [Nat.pow_succ]
          have hpos : 1 ≤ 2 ^ s' := one_le_pow_of_pos 2 s' (by omega)
          omega
        omega
    · rename_i hgt
      cases s with
      | zero => omega
      | succ s' =>
        have hhalf_le : n / 2 ≤ f := by omega
        have hpow_half : 2 ^ s' ≤ n / 2 := by
          rw [Nat.pow_succ] at hpow
          omega
        have hrec := ih (n / 2) s' hhalf_le hpow_half
        omega

theorem pow2_sub1_le_implies_le_log2Nat (s M : Nat) (h : 2 ^ s - 1 ≤ M) :
    s ≤ log2Nat (M + 1) := by
  have hpos : 1 ≤ 2 ^ s := one_le_pow_of_pos 2 s (by omega)
  have h2 : 2 ^ s ≤ M + 1 := by omega
  exact pow2_le_implies_le_log2Aux (M + 1) (M + 1) s (Nat.le_refl _) h2

theorem log2Aux_mono :
    ∀ (fuel a b : Nat), a ≤ b → b ≤ fuel → log2Aux fuel a ≤ log2Aux fuel b := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b _ _
    simp [log2Aux]
  | succ f ih =>
    intro a b hab hbf
    simp only [log2Aux]
    split
    · omega
    · rename_i ha
      split
      · omega
      · have hdiv : a / 2 ≤ b / 2 := by omega
        have hbf2 : b / 2 ≤ f := by omega
        have hrec := ih (a / 2) (b / 2) hdiv hbf2
        omega

theorem log2Aux_fuel_irrel :
    ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → log2Aux f1 n = log2Aux f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n h1 _
    have hn : n = 0 := by omega
    subst hn
    cases f2 <;> simp [log2Aux]
  | succ f1' ih =>
    intro f2 n h1 h2
    cases f2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp [log2Aux]
    | succ f2' =>
      simp only [log2Aux]
      split
      · rfl
      · have hn1 : n / 2 ≤ f1' := by omega
        have hn2 : n / 2 ≤ f2' := by omega
        rw [ih f2' (n / 2) hn1 hn2]

theorem log2Nat_mono {a b : Nat} (h : a ≤ b) : log2Nat a ≤ log2Nat b := by
  unfold log2Nat
  rw [log2Aux_fuel_irrel a b a (Nat.le_refl a) h]
  exact log2Aux_mono b a b h (Nat.le_refl b)

/-- Deduplication of a list using `DecidableEq`. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedupList xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedupList_iff {α : Type} [DecidableEq α] (x : α) :
    ∀ (l : List α), x ∈ dedupList l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [dedupList]
  | cons a tl ih =>
    simp only [dedupList]
    split
    · rename_i ha
      constructor
      · intro hx
        exact List.Mem.tail a (ih.mp hx)
      · intro hx
        cases hx with
        | head => exact ha
        | tail _ htl => exact ih.mpr htl
    · constructor
      · intro hx
        cases hx with
        | head => exact List.Mem.head tl
        | tail _ htl => exact List.Mem.tail a (ih.mp htl)
      · intro hx
        cases hx with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail a (ih.mpr htl)

inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons : ∀ {x : α} {xs : List α}, x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem nodup_dedupList {α : Type} [DecidableEq α] :
    ∀ (l : List α), NoDup (dedupList l) := by
  intro l
  induction l with
  | nil => exact NoDup.nil
  | cons a tl ih =>
    simp only [dedupList]
    split
    · exact ih
    · rename_i hna
      exact NoDup.cons hna ih

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, NoDup l → NoDup (l.filter p) := by
  intro l hnd
  induction hnd with
  | nil => exact NoDup.nil
  | cons hna _ ih =>
    simp only [List.filter_cons]
    cases hp : p _ with
    | false => exact ih
    | true =>
      refine NoDup.cons ?_ ih
      intro hmem
      exact hna (List.mem_filter.mp hmem).1

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, NoDup l → NoDup (l.map f) := by
  intro l hnd
  induction hnd with
  | nil => exact NoDup.nil
  | cons hna _ ih =>
    simp only [List.map_cons]
    refine NoDup.cons ?_ ih
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hna (hinj _ _ hfy ▸ hy)

theorem length_dedupList_le {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedupList l).length ≤ l.length := by
  intro l
  induction l with
  | nil => simp [dedupList]
  | cons a tl ih =>
    simp only [dedupList, List.length_cons]
    split
    · omega
    · simp only [List.length_cons]
      omega

theorem length_filter_le {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length ≤ l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte, List.length_cons]
      omega

def eraseFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseFirst x ys

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {x y : α} (hne : y ≠ x) :
    ∀ {l : List α}, y ∈ l → y ∈ eraseFirst x l := by
  intro l hy
  induction l with
  | nil => cases hy
  | cons a tl ih =>
    simp only [eraseFirst]
    split
    · rename_i hxa
      cases hy with
      | head => exact False.elim (hne hxa.symm)
      | tail _ htl => exact htl
    · cases hy with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail a (ih htl)

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → (eraseFirst x l).length + 1 = l.length := by
  intro l hx
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    simp only [eraseFirst]
    split
    · simp
    · rename_i hne
      cases hx with
      | head => exact False.elim (hne rfl)
      | tail _ htl =>
        have hrec := ih htl
        simp [hrec]

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, NoDup l1 → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _
    simp
  | cons a tl ih =>
    intro l2 hnd hsub
    cases hnd with
    | cons hna hnd_tl =>
      have ha_in : a ∈ l2 := hsub a (List.Mem.head tl)
      have hlen_er := length_eraseFirst_of_mem ha_in
      have hsub_tl : ∀ x, x ∈ tl → x ∈ eraseFirst a l2 := by
        intro x hx
        have hne : x ≠ a := fun h => hna (h ▸ hx)
        exact mem_eraseFirst_of_ne hne (hsub x (List.Mem.tail a hx))
      have hrec := ih hnd_tl hsub_tl
      simp only [List.length_cons]
      omega

theorem length_dedupList_le_of_subset {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hsub : ∀ x, x ∈ l1 → x ∈ l2) :
    (dedupList l1).length ≤ (dedupList l2).length := by
  apply nodup_length_le_of_subset (nodup_dedupList l1)
  intro x hx
  exact (mem_dedupList_iff x l2).mpr (hsub x ((mem_dedupList_iff x l1).mp hx))

theorem length_dedupList_append_of_disjoint {α : Type} [DecidableEq α]
    (l1 l2 : List α)
    (hdisj : ∀ x, x ∈ l1 → x ∉ l2) :
    (dedupList (l1 ++ l2)).length = (dedupList l1).length + (dedupList l2).length := by
  induction l1 with
  | nil => simp [dedupList]
  | cons a tl ih =>
    have hdisj_tl : ∀ x, x ∈ tl → x ∉ l2 := fun x hx => hdisj x (List.Mem.tail a hx)
    have ha_not_l2 : a ∉ l2 := hdisj a (List.Mem.head tl)
    have hrec := ih hdisj_tl
    simp only [List.cons_append, dedupList]
    have hiff : a ∈ dedupList (tl ++ l2) ↔ a ∈ dedupList tl := by
      rw [mem_dedupList_iff, mem_dedupList_iff, List.mem_append]
      constructor
      · intro h
        cases h with
        | inl htl => exact htl
        | inr hl2 => exact False.elim (ha_not_l2 hl2)
      · intro htl
        exact Or.inl htl
    by_cases hmem : a ∈ dedupList tl
    · have hmem2 : a ∈ dedupList (tl ++ l2) := hiff.mpr hmem
      simp [hmem, hmem2, hrec]
    · have hmem2 : a ∉ dedupList (tl ++ l2) := fun h => hmem (hiff.mp h)
      simp [hmem, hmem2, hrec]
      omega

/-- Computable overlap check between two lists. -/
def hasCommonElem {α : Type} [DecidableEq α] (l1 l2 : List α) : Bool :=
  l1.any (fun w => decide (w ∈ l2))

theorem hasCommonElem_eq_true_iff {α : Type} [DecidableEq α] (l1 l2 : List α) :
    hasCommonElem l1 l2 = true ↔ ∃ w : α, w ∈ l1 ∧ w ∈ l2 := by
  unfold hasCommonElem
  induction l1 with
  | nil =>
    simp
  | cons a tl ih =>
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      cases h with
      | inl ha => exact ⟨a, List.Mem.head tl, ha⟩
      | inr htl =>
        rcases ih.mp htl with ⟨w, hw1, hw2⟩
        exact ⟨w, List.Mem.tail a hw1, hw2⟩
    · intro h
      rcases h with ⟨w, hw1, hw2⟩
      cases hw1 with
      | head => exact Or.inl hw2
      | tail _ htl => exact Or.inr (ih.mpr ⟨w, htl, hw2⟩)

theorem hasCommonElem_eq_false_iff {α : Type} [DecidableEq α] (l1 l2 : List α) :
    hasCommonElem l1 l2 = false ↔ ∀ w : α, w ∈ l1 → w ∉ l2 := by
  constructor
  · intro hf w hw1 hw2
    have ht := (hasCommonElem_eq_true_iff l1 l2).mpr ⟨w, hw1, hw2⟩
    rw [hf] at ht
    cases ht
  · intro hdisj
    cases h : hasCommonElem l1 l2 with
    | false => rfl
    | true =>
      rcases (hasCommonElem_eq_true_iff l1 l2).mp h with ⟨w, hw1, hw2⟩
      exact False.elim (hdisj w hw1 hw2)

/-! ## Part 1: Unconditional Subadditivity of `B` and `P` on Concrete `PAHomeo` -/

/-- Minimal ordered field axioms (satisfied by `ℚ`, `ℝ`, etc.) sufficient for
    piecewise-affine homeomorphisms and exact local affineness. -/
structure OrderedField where
  F : Type
  decEq : DecidableEq F
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  lt : F → F → Prop
  decLt : DecidableRel lt
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, lt zero a → mul (inv a) a = one
  inv_pos : ∀ a, lt zero a → lt zero (inv a)
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  zero_lt_one : lt zero one
  add_lt_add_left : ∀ {a b} (c : F), lt a b → lt (add c a) (add c b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)

attribute [instance] OrderedField.decEq OrderedField.decLt

def OrderedField.maxF (K : OrderedField) (a b : K.F) : K.F :=
  if K.lt a b then b else a

def OrderedField.minF (K : OrderedField) (a b : K.F) : K.F :=
  if K.lt a b then a else b

theorem OrderedField.maxF_lt (K : OrderedField) {a b x : K.F}
    (ha : K.lt a x) (hb : K.lt b x) : K.lt (K.maxF a b) x := by
  unfold OrderedField.maxF
  split <;> assumption

theorem OrderedField.lt_minF (K : OrderedField) {a b x : K.F}
    (ha : K.lt x a) (hb : K.lt x b) : K.lt x (K.minF a b) := by
  unfold OrderedField.minF
  split <;> assumption

theorem OrderedField.lt_of_maxF_lt (K : OrderedField) {a b y : K.F}
    (h : K.lt (K.maxF a b) y) : K.lt a y ∧ K.lt b y := by
  unfold OrderedField.maxF at h
  split at h
  · rename_i hab
    exact ⟨K.lt_trans hab h, h⟩
  · rename_i hnab
    refine ⟨h, ?_⟩
    rcases K.lt_total a b with hab | rfl | hba
    · exact False.elim (hnab hab)
    · exact h
    · exact K.lt_trans hba h

theorem OrderedField.lt_of_lt_minF (K : OrderedField) {a b y : K.F}
    (h : K.lt y (K.minF a b)) : K.lt y a ∧ K.lt y b := by
  unfold OrderedField.minF at h
  split at h
  · rename_i hab
    exact ⟨h, K.lt_trans h hab⟩
  · rename_i hnab
    refine ⟨?_, h⟩
    rcases K.lt_total a b with hab | rfl | hba
    · exact False.elim (hnab hab)
    · exact h
    · exact K.lt_trans h hba

theorem OrderedField.neg_one_lt_zero (K : OrderedField) : K.lt (K.neg K.one) K.zero := by
  have h := K.add_lt_add_left (K.neg K.one) K.zero_lt_one
  rw [K.add_zero, K.add_comm (K.neg K.one) K.one, K.add_neg] at h
  exact h

/-- `f : K.F → K.F` is **locally affine with positive slope** at `x`:
    there exists an open interval `(lo, hi) ∋ x` and an affine chart `y ↦ m * y + c` (`m > 0`)
    agreeing with `f` on `(lo, hi)`. -/
def LocallyAffineAt (K : OrderedField) (f : K.F → K.F) (x : K.F) : Prop :=
  ∃ (lo hi m c : K.F),
    K.lt lo x ∧ K.lt x hi ∧ K.lt K.zero m ∧
    ∀ y, K.lt lo y → K.lt y hi → f y = K.add (K.mul m y) c

theorem locallyAffineAt_id (K : OrderedField) (x : K.F) :
    LocallyAffineAt K (fun y => y) x := by
  refine ⟨K.add x (K.neg K.one), K.add x K.one, K.one, K.zero, ?_, ?_, K.zero_lt_one, ?_⟩
  · have h := K.add_lt_add_left x (K.neg_one_lt_zero)
    rw [K.add_zero] at h
    exact h
  · have h := K.add_lt_add_left x K.zero_lt_one
    rw [K.add_zero] at h
    exact h
  · intro y _ _
    rw [K.one_mul, K.add_zero]

/-- Concrete piecewise-affine order-preserving homeomorphism on `K`, equipped with
    its **exact canonical breakpoint list** `bps` (`NoDup bps` and `x ∈ bps ↔ ¬ LocallyAffineAt f x`). -/
structure PAHomeo (K : OrderedField) where
  fwd : K.F → K.F
  bwd : K.F → K.F
  left_inv : ∀ x, bwd (fwd x) = x
  right_inv : ∀ y, fwd (bwd y) = y
  mono : ∀ {a b}, K.lt a b ↔ K.lt (fwd a) (fwd b)
  bps : List K.F
  bps_nodup : NoDup bps
  bps_exact : ∀ x, x ∈ bps ↔ ¬ LocallyAffineAt K fwd x

/-- Breakpoint count `B(g)` and piece count `P(g) = B(g) + 1`. -/
def PAHomeo.B {K : OrderedField} (g : PAHomeo K) : Nat := g.bps.length
def PAHomeo.P {K : OrderedField} (g : PAHomeo K) : Nat := g.bps.length + 1

theorem PAHomeo.bwd_mono {K : OrderedField} (g : PAHomeo K) {a b : K.F} :
    K.lt a b ↔ K.lt (g.bwd a) (g.bwd b) := by
  have h := g.mono (a := g.bwd a) (b := g.bwd b)
  rw [g.right_inv a, g.right_inv b] at h
  exact h.symm

theorem PAHomeo.fwd_inj {K : OrderedField} (g : PAHomeo K) {a b : K.F}
    (h : g.fwd a = g.fwd b) : a = b := by
  have h2 := congrArg g.bwd h
  rw [g.left_inv, g.left_inv] at h2
  exact h2

/-- Composition preserves local affineness away from `g2.bps ∪ g2⁻¹(g1.bps)`. -/
theorem locallyAffineAt_comp {K : OrderedField} (g1 g2 : PAHomeo K) (x : K.F)
    (h2 : LocallyAffineAt K g2.fwd x)
    (h1 : LocallyAffineAt K g1.fwd (g2.fwd x)) :
    LocallyAffineAt K (fun y => g1.fwd (g2.fwd y)) x := by
  rcases h2 with ⟨lo2, hi2, m2, c2, hlo2, hhi2, hm2, haff2⟩
  rcases h1 with ⟨lo1, hi1, m1, c1, hlo1, hhi1, hm1, haff1⟩
  let lo := K.maxF lo2 (g2.bwd lo1)
  let hi := K.minF hi2 (g2.bwd hi1)
  have hlo1' : K.lt (g2.bwd lo1) x := by
    rw [g2.mono, g2.right_inv]
    exact hlo1
  have hhi1' : K.lt x (g2.bwd hi1) := by
    rw [g2.mono, g2.right_inv]
    exact hhi1
  refine ⟨lo, hi, K.mul m1 m2, K.add (K.mul m1 c2) c1,
    K.maxF_lt hlo2 hlo1', K.lt_minF hhi2 hhi1', K.mul_pos hm1 hm2, ?_⟩
  intro y hly hyh
  have hlo_y := K.lt_of_maxF_lt hly
  have hhi_y := K.lt_of_lt_minF hyh
  have hg2y : g2.fwd y = K.add (K.mul m2 y) c2 := haff2 y hlo_y.1 hhi_y.1
  have hg2_lo : K.lt lo1 (g2.fwd y) := by
    have := g2.mono.mp hlo_y.2
    rw [g2.right_inv] at this
    exact this
  have hg2_hi : K.lt (g2.fwd y) hi1 := by
    have := g2.mono.mp hhi_y.2
    rw [g2.right_inv] at this
    exact this
  have hg1y := haff1 (g2.fwd y) hg2_lo hg2_hi
  dsimp only
  rw [hg1y, hg2y, K.left_distrib, K.mul_assoc, K.add_assoc]

/-- Inverse preserves local affineness: `g⁻¹` is locally affine at `y` iff `g` is at `g⁻¹(y)`. -/
theorem locallyAffineAt_inv_of {K : OrderedField} (g : PAHomeo K) (y : K.F)
    (h : LocallyAffineAt K g.fwd (g.bwd y)) :
    LocallyAffineAt K g.bwd y := by
  rcases h with ⟨lo, hi, m, c, hlo, hhi, hm, haff⟩
  let m' := K.inv m
  let c' := K.neg (K.mul m' c)
  have hlo' : K.lt (g.fwd lo) y := by
    have := g.mono.mp hlo
    rw [g.right_inv] at this
    exact this
  have hhi' : K.lt y (g.fwd hi) := by
    have := g.mono.mp hhi
    rw [g.right_inv] at this
    exact this
  refine ⟨g.fwd lo, g.fwd hi, m', c', hlo', hhi', K.inv_pos m hm, ?_⟩
  intro z hlz hzh
  have hlo_z : K.lt lo (g.bwd z) := by
    have := g.bwd_mono.mp hlz
    rw [g.left_inv] at this
    exact this
  have hhi_z : K.lt (g.bwd z) hi := by
    have := g.bwd_mono.mp hzh
    rw [g.left_inv] at this
    exact this
  have hgz : z = K.add (K.mul m (g.bwd z)) c := by
    have htmp := haff (g.bwd z) hlo_z hhi_z
    rw [g.right_inv] at htmp
    exact htmp
  have hstep : K.add (K.mul m' z) c' = g.bwd z := by
    calc K.add (K.mul m' z) c'
        = K.add (K.mul m' (K.add (K.mul m (g.bwd z)) c)) c' :=
          congrArg (fun t => K.add (K.mul m' t) c') hgz
      _ = g.bwd z := by
          rw [K.left_distrib, ← K.mul_assoc, K.mul_inv_cancel m hm, K.one_mul,
              K.add_assoc, K.add_neg, K.add_zero]
  exact hstep.symm

theorem locallyAffineAt_inv_iff {K : OrderedField} (g : PAHomeo K) (y : K.F) :
    LocallyAffineAt K g.bwd y ↔ LocallyAffineAt K g.fwd (g.bwd y) := by
  constructor
  · intro h
    -- Apply `locallyAffineAt_inv_of` to the flipped homeomorphism (fwd := bwd, bwd := fwd):
    rcases h with ⟨lo, hi, m, c, hlo, hhi, hm, haff⟩
    let m' := K.inv m
    let c' := K.neg (K.mul m' c)
    have hlo' : K.lt (g.bwd lo) (g.bwd y) := g.bwd_mono.mp hlo
    have hhi' : K.lt (g.bwd y) (g.bwd hi) := g.bwd_mono.mp hhi
    refine ⟨g.bwd lo, g.bwd hi, m', c', hlo', hhi', K.inv_pos m hm, ?_⟩
    intro z hlz hzh
    have hlo_z : K.lt lo (g.fwd z) := by
      have := g.mono.mp hlz
      rw [g.right_inv] at this
      exact this
    have hhi_z : K.lt (g.fwd z) hi := by
      have := g.mono.mp hzh
      rw [g.right_inv] at this
      exact this
    have hgz : z = K.add (K.mul m (g.fwd z)) c := by
      have htmp := haff (g.fwd z) hlo_z hhi_z
      rw [g.left_inv] at htmp
      exact htmp
    have hstep : K.add (K.mul m' z) c' = g.fwd z := by
      calc K.add (K.mul m' z) c'
          = K.add (K.mul m' (K.add (K.mul m (g.fwd z)) c)) c' :=
            congrArg (fun t => K.add (K.mul m' t) c') hgz
        _ = g.fwd z := by
            rw [K.left_distrib, ← K.mul_assoc, K.mul_inv_cancel m hm, K.one_mul,
                K.add_assoc, K.add_neg, K.add_zero]
    exact hstep.symm
  · exact locallyAffineAt_inv_of g y

/-- Identity `PAHomeo`. -/
def PAHomeo.id (K : OrderedField) : PAHomeo K where
  fwd := fun x => x
  bwd := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  mono := Iff.rfl
  bps := []
  bps_nodup := NoDup.nil
  bps_exact := fun x => by
    constructor
    · intro h; cases h
    · intro h; exact False.elim (h (locallyAffineAt_id K x))

/-- Inverse `PAHomeo`. -/
def PAHomeo.inv {K : OrderedField} (g : PAHomeo K) : PAHomeo K where
  fwd := g.bwd
  bwd := g.fwd
  left_inv := g.right_inv
  right_inv := g.left_inv
  mono := g.bwd_mono
  bps := g.bps.map g.fwd
  bps_nodup := nodup_map_of_inj g.fwd (fun _ _ h => g.fwd_inj h) g.bps_nodup
  bps_exact := fun y => by
    rw [locallyAffineAt_inv_iff g y]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
      have hx' : x = g.bwd y := by rw [← hfx, g.left_inv]
      rw [← hx']
      exact (g.bps_exact x).mp hx
    · intro hna
      have hb : g.bwd y ∈ g.bps := (g.bps_exact (g.bwd y)).mpr hna
      exact List.mem_map.mpr ⟨g.bwd y, hb, g.right_inv y⟩

/-- Composition `g1 ∘ g2` of two `PAHomeo`s, with exact canonical breakpoint list
    filtered from `dedupList (g2.bps ++ g1.bps.map g2.bwd)`. -/
noncomputable def PAHomeo.comp {K : OrderedField} (g1 g2 : PAHomeo K) : PAHomeo K :=
  let cand := dedupList (g2.bps ++ g1.bps.map g2.bwd)
  let p : K.F → Bool := fun x =>
    @decide (¬ LocallyAffineAt K (fun y => g1.fwd (g2.fwd y)) x) (Classical.propDecidable _)
  { fwd := fun y => g1.fwd (g2.fwd y)
    bwd := fun y => g2.bwd (g1.bwd y)
    left_inv := fun x => by simp [g1.left_inv, g2.left_inv]
    right_inv := fun y => by simp [g1.right_inv, g2.right_inv]
    mono := fun {a b} => Iff.trans g2.mono g1.mono
    bps := cand.filter p
    bps_nodup := nodup_filter p (nodup_dedupList _)
    bps_exact := fun x => by
      constructor
      · intro hmem
        have hp := (List.mem_filter.mp hmem).2
        exact @of_decide_eq_true _ (Classical.propDecidable _) hp
      · intro hna
        refine List.mem_filter.mpr ⟨?_, @decide_eq_true _ (Classical.propDecidable _) hna⟩
        rw [mem_dedupList_iff, List.mem_append]
        by_cases h2 : LocallyAffineAt K g2.fwd x
        · right
          have h1 : ¬ LocallyAffineAt K g1.fwd (g2.fwd x) :=
            fun h1 => hna (locallyAffineAt_comp g1 g2 x h2 h1)
          have hmem1 : g2.fwd x ∈ g1.bps := (g1.bps_exact (g2.fwd x)).mpr h1
          exact List.mem_map.mpr ⟨g2.fwd x, hmem1, g2.left_inv x⟩
        · left
          exact (g2.bps_exact x).mpr h2 }

theorem theorem_PAHomeo_B_id (K : OrderedField) : (PAHomeo.id K).B = 0 := rfl

theorem theorem_PAHomeo_P_id (K : OrderedField) : (PAHomeo.id K).P = 1 := rfl

theorem theorem_PAHomeo_B_inv {K : OrderedField} (g : PAHomeo K) :
    (PAHomeo.inv g).B = g.B := by
  simp [PAHomeo.B, PAHomeo.inv]

theorem theorem_PAHomeo_P_inv {K : OrderedField} (g : PAHomeo K) :
    (PAHomeo.P (PAHomeo.inv g)) = g.P := by
  simp [PAHomeo.P, PAHomeo.inv]

/-- **Unconditional Subadditivity of Breakpoint Count on `PAHomeo`**:
    `B(g1 ∘ g2) ≤ B(g1) + B(g2)`! -/
theorem theorem_PAHomeo_B_subadd {K : OrderedField} (g1 g2 : PAHomeo K) :
    (PAHomeo.comp g1 g2).B ≤ g1.B + g2.B := by
  unfold PAHomeo.B PAHomeo.comp
  refine Nat.le_trans (length_filter_le _ _) ?_
  refine Nat.le_trans (length_dedupList_le _) ?_
  simp only [List.length_append, List.length_map]
  omega

/-- **Unconditional Subadditivity of Piece Count on `PAHomeo`**:
    `P(g1 ∘ g2) - 1 ≤ (P(g1) - 1) + (P(g2) - 1)` and `P(g1 ∘ g2) ≤ P(g1) + P(g2)`. -/
theorem theorem_PAHomeo_P_subadd {K : OrderedField} (g1 g2 : PAHomeo K) :
    (PAHomeo.comp g1 g2).P - 1 ≤ (g1.P - 1) + (g2.P - 1) ∧
    (PAHomeo.comp g1 g2).P ≤ g1.P + g2.P := by
  have hb := theorem_PAHomeo_B_subadd g1 g2
  unfold PAHomeo.B PAHomeo.P at *
  omega

/-- Sharing-free expression tree over `PAHomeo K`. -/
inductive PAExprTree (K : OrderedField) : Type where
  | leaf (g : PAHomeo K) : PAExprTree K
  | inv (t : PAExprTree K) : PAExprTree K
  | comp (t1 t2 : PAExprTree K) : PAExprTree K

noncomputable def PAExprTree.eval {K : OrderedField} : PAExprTree K → PAHomeo K
  | .leaf g => g
  | .inv t => PAHomeo.inv t.eval
  | .comp t1 t2 => PAHomeo.comp t1.eval t2.eval

def PAExprTree.sumLeafB {K : OrderedField} : PAExprTree K → Nat
  | .leaf g => g.B
  | .inv t => t.sumLeafB
  | .comp t1 t2 => t1.sumLeafB + t2.sumLeafB

def PAExprTree.sumLeafP {K : OrderedField} : PAExprTree K → Nat
  | .leaf g => g.P
  | .inv t => t.sumLeafP
  | .comp t1 t2 => t1.sumLeafP + t2.sumLeafP

/-- **Zero-Sharing Tree Subadditivity**: in any sharing-free tree over `PAHomeo K`,
    `B(eval t) ≤ sum of leaf B's` and `P(eval t) ≤ sum of leaf P's`! -/
theorem theorem_tree_B_le_sum_leaves {K : OrderedField} :
    ∀ (t : PAExprTree K), t.eval.B ≤ t.sumLeafB := by
  intro t
  induction t with
  | leaf g => exact Nat.le_refl g.B
  | inv t ih =>
    simp only [PAExprTree.eval, PAExprTree.sumLeafB, theorem_PAHomeo_B_inv]
    exact ih
  | comp t1 t2 ih1 ih2 =>
    simp only [PAExprTree.eval, PAExprTree.sumLeafB]
    have h := theorem_PAHomeo_B_subadd t1.eval t2.eval
    omega

theorem theorem_tree_P_le_sum_leaves {K : OrderedField} :
    ∀ (t : PAExprTree K), t.eval.P ≤ t.sumLeafP := by
  intro t
  induction t with
  | leaf g => exact Nat.le_refl g.P
  | inv t ih =>
    simp only [PAExprTree.eval, PAExprTree.sumLeafP, theorem_PAHomeo_P_inv]
    exact ih
  | comp t1 t2 ih1 ih2 =>
    simp only [PAExprTree.eval, PAExprTree.sumLeafP]
    have h := (theorem_PAHomeo_P_subadd t1.eval t2.eval).2
    omega

/-! ## Part 2: Semantic Domain (`SemDomain`), `RopeDAG`, `SemTree`, & `QuotientWitness` -/

structure SemDomain where
  G : Type
  decEq : DecidableEq G
  id : G
  inv : G → G
  comp : G → G → G
  P : G → Nat
  isAb0 : G → Bool
  P_ge_one : ∀ g, 1 ≤ P g
  P_id : P id = 1
  P_inv : ∀ g, P (inv g) = P g
  P_comp_subadd : ∀ g h, P (comp g h) - 1 ≤ (P g - 1) + (P h - 1)

attribute [instance] SemDomain.decEq

theorem SemDomain.P_comp_le_add (S : SemDomain) (g h : S.G) :
    S.P (S.comp g h) ≤ S.P g + S.P h := by
  have h1 := S.P_ge_one g
  have h2 := S.P_ge_one h
  have h3 := S.P_comp_subadd g h
  omega

/-- Amplifying `[F, F]` composition predicate on `D / ≡_F`:
    `ab(c) = (0, 0)` and `P(c) > max(P(c1), P(c2))`. -/
def isAmpPair (S : SemDomain) (c1 c2 : S.G) : Bool :=
  S.isAb0 (S.comp c1 c2) && decide (S.P (S.comp c1 c2) > max (S.P c1) (S.P c2))

/-- Strictly piece-growing composition predicate (regardless of `isAb0`):
    `P(c1 · c2) > max(P(c1), P(c2))`. -/
def isGrowPair (S : SemDomain) (c1 c2 : S.G) : Bool :=
  decide (S.P (S.comp c1 c2) > max (S.P c1) (S.P c2))

def NoFFSelfSquaring (S : SemDomain) : Prop :=
  ∀ g : S.G, S.isAb0 (S.comp g g) = true → S.P (S.comp g g) ≤ S.P g

theorem noFFSelfSquaring_rules_out_direct_sq (S : SemDomain)
    (hno : NoFFSelfSquaring S) (g : S.G) :
    isAmpPair S g g = false := by
  cases h : isAmpPair S g g with
  | false => rfl
  | true =>
    simp only [isAmpPair, Bool.and_eq_true, decide_eq_true_eq] at h
    have hle := hno g h.1
    have hmax : max (S.P g) (S.P g) = S.P g := Nat.max_self (S.P g)
    omega

structure RopeDAG (S : SemDomain) where
  n : Nat
  kind : Fin n → Nat
  atomVal : Fin n → S.G
  uChild : Fin n → Fin n
  lChild : Fin n → Fin n
  rChild : Fin n → Fin n
  u_lt : ∀ i, kind i = 1 → (uChild i).val < i.val
  l_lt : ∀ i, kind i = 2 → (lChild i).val < i.val
  r_lt : ∀ i, kind i = 2 → (rChild i).val < i.val

def semAux {S : SemDomain} (D : RopeDAG S) : Nat → Fin D.n → S.G
  | 0, i => D.atomVal i
  | fuel + 1, i =>
    if D.kind i = 1 then S.inv (semAux D fuel (D.uChild i))
    else if D.kind i = 2 then S.comp (semAux D fuel (D.lChild i)) (semAux D fuel (D.rChild i))
    else D.atomVal i

def sem {S : SemDomain} (D : RopeDAG S) (i : Fin D.n) : S.G :=
  semAux D i.val i

inductive SemTree (S : SemDomain) : Type where
  | atom (g : S.G) : SemTree S
  | unary (g : S.G) (c : SemTree S) : SemTree S
  | cat (g1 g2 : S.G) (t1 t2 : SemTree S) : SemTree S

def SemTree.val {S : SemDomain} : SemTree S → S.G
  | .atom g => g
  | .unary g _ => g
  | .cat g1 g2 _ _ => S.comp g1 g2

def SemTree.ValidIn {S : SemDomain} (D : RopeDAG S) : SemTree S → Prop
  | .atom g => ∃ i : Fin D.n, D.kind i = 0 ∧ sem D i = g
  | .unary g c =>
    (∃ i : Fin D.n, D.kind i = 1 ∧ sem D i = g ∧ sem D (D.uChild i) = c.val) ∧
    c.ValidIn D
  | .cat g1 g2 t1 t2 =>
    t1.val = g1 ∧ t2.val = g2 ∧
    (∃ i : Fin D.n, D.kind i = 2 ∧ sem D (D.lChild i) = g1 ∧ sem D (D.rChild i) = g2) ∧
    t1.ValidIn D ∧ t2.ValidIn D

def SemTree.rank {S : SemDomain} : SemTree S → Nat
  | .atom _ => 0
  | .unary _ c => c.rank
  | .cat g1 g2 t1 t2 =>
    let r1 := t1.rank
    let r2 := t2.rank
    if isAmpPair S g1 g2 then
      if r1 = r2 then r1 + 1 else max r1 r2
    else
      max r1 r2

def SemStCAS_le {S : SemDomain} (D : RopeDAG S) (k : Nat) : Prop :=
  ∀ i : Fin D.n, ∃ t : SemTree S, t.ValidIn D ∧ t.val = sem D i ∧ t.rank ≤ k

def SemTree.PathSimple {S : SemDomain} (anc : List S.G) : SemTree S → Prop
  | .atom g => g ∉ anc
  | .unary g c => g ∉ anc ∧ c.PathSimple (g :: anc)
  | .cat g1 g2 t1 t2 =>
    let g := S.comp g1 g2
    g ∉ anc ∧ t1.PathSimple (g :: anc) ∧ t2.PathSimple (g :: anc)

def SemTree.ampList {S : SemDomain} : SemTree S → List S.G
  | .atom _ => []
  | .unary _ c => c.ampList
  | .cat g1 g2 t1 t2 =>
    let sub := t1.ampList ++ t2.ampList
    if isAmpPair S g1 g2 then S.comp g1 g2 :: sub else sub

def SemTree.ampClasses {S : SemDomain} (t : SemTree S) : List S.G :=
  dedupList t.ampList

def SemTree.allVals {S : SemDomain} : SemTree S → List S.G
  | .atom g => [g]
  | .unary g c => g :: c.allVals
  | .cat g1 g2 t1 t2 => S.comp g1 g2 :: (t1.allVals ++ t2.allVals)

def SemTree.distinctVals {S : SemDomain} (t : SemTree S) : List S.G :=
  dedupList t.allVals

def SemTree.atomBound {S : SemDomain} (B0 : Nat) : SemTree S → Prop
  | .atom g => S.P g ≤ B0
  | .unary _ c => c.atomBound B0
  | .cat _ _ t1 t2 => t1.atomBound B0 ∧ t2.atomBound B0

def SemTree.SemConsistent {S : SemDomain} : SemTree S → Prop
  | .atom _ => True
  | .unary g c => S.P g = S.P c.val ∧ c.SemConsistent
  | .cat g1 g2 t1 t2 => t1.val = g1 ∧ t2.val = g2 ∧ t1.SemConsistent ∧ t2.SemConsistent

def SemTree.BaseBound {S : SemDomain} (B0 : Nat) : SemTree S → Prop
  | .atom g => S.P g ≤ B0
  | .unary g c => (S.isAb0 g = false → S.P g ≤ B0) ∧ c.BaseBound B0
  | .cat g1 g2 t1 t2 =>
    (S.isAb0 (S.comp g1 g2) = false → S.P (S.comp g1 g2) ≤ B0) ∧
    t1.BaseBound B0 ∧ t2.BaseBound B0

theorem SemTree.baseBound_implies_atomBound {S : SemDomain} (B0 : Nat) :
    ∀ (t : SemTree S), t.BaseBound B0 → t.atomBound B0 := by
  intro t
  induction t with
  | atom _ => intro h; exact h
  | unary _ _ ih => intro h; exact ih h.2
  | cat _ _ _ _ ih1 ih2 => intro h; exact ⟨ih1 h.2.1, ih2 h.2.2⟩

theorem SemTree.ampList_disjoint_anc {S : SemDomain} :
    ∀ (t : SemTree S) (anc : List S.G),
      t.PathSimple anc → ∀ x, x ∈ t.ampList → x ∉ anc := by
  intro t
  induction t with
  | atom _ => intro _ _ _ hx; cases hx
  | unary g c ih =>
    intro anc hps x hx ha
    exact ih (g :: anc) hps.2 x hx (List.Mem.tail g ha)
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro anc hps x hx ha
    rcases hps with ⟨hg_not_anc, hps1, hps2⟩
    simp only [SemTree.ampList] at hx
    split at hx
    · cases hx with
      | head => exact hg_not_anc ha
      | tail _ hsub =>
        cases List.mem_append.mp hsub with
        | inl h1 => exact ih1 (S.comp g1 g2 :: anc) hps1 x h1 (List.Mem.tail _ ha)
        | inr h2 => exact ih2 (S.comp g1 g2 :: anc) hps2 x h2 (List.Mem.tail _ ha)
    · cases List.mem_append.mp hx with
      | inl h1 => exact ih1 (S.comp g1 g2 :: anc) hps1 x h1 (List.Mem.tail _ ha)
      | inr h2 => exact ih2 (S.comp g1 g2 :: anc) hps2 x h2 (List.Mem.tail _ ha)

/-! Strahler Piece-Count Bound (reproduced cleanly for self-contained `DetQuasiPolyRAM` closure) -/

def countNotIn {α : Type} [DecidableEq α] (anc : List α) : List α → Nat
  | [] => 0
  | x :: xs => (if x ∈ anc then 0 else 1) + countNotIn anc xs

theorem countNotIn_le_length {α : Type} [DecidableEq α] (anc : List α) :
    ∀ (U : List α), countNotIn anc U ≤ U.length := by
  intro U
  induction U with
  | nil => simp [countNotIn]
  | cons a tl ih =>
    simp only [countNotIn, List.length_cons]
    split <;> omega

theorem countNotIn_cons_lt {α : Type} [DecidableEq α] {g : α} {anc : List α}
    (hg_not : g ∉ anc) :
    ∀ {U : List α}, g ∈ U → countNotIn (g :: anc) U < countNotIn anc U := by
  intro U hgU
  induction U with
  | nil => cases hgU
  | cons a tl ih =>
    simp only [countNotIn]
    cases hgU with
    | head =>
      have h1 : g ∈ g :: anc := List.Mem.head anc
      simp only [h1, hg_not, ↓reduceIte]
      have hle : countNotIn (g :: anc) tl ≤ countNotIn anc tl := by
        clear ih h1
        induction tl with
        | nil => simp [countNotIn]
        | cons b bs ihb =>
          simp only [countNotIn]
          by_cases hb : b ∈ anc
          · have hb2 : b ∈ g :: anc := List.Mem.tail g hb
            simp [hb, hb2]
            exact ihb
          · simp [hb]
            split <;> omega
      omega
    | tail _ htl =>
      have hrec := ih htl
      by_cases ha : a ∈ anc
      · have ha2 : a ∈ g :: anc := List.Mem.tail g ha
        simp [ha, ha2]
        exact hrec
      · simp only [ha, ↓reduceIte]
        split <;> omega

def strahlerBound (B0 Q m r : Nat) : Nat :=
  if r = 0 then B0 else B0 * (m + 1) * (Q + 1) ^ (r - 1)

theorem strahlerBound_le_pow (B0 Q m r : Nat) (hm : m ≤ Q) :
    strahlerBound B0 Q m r ≤ B0 * (Q + 1) ^ r := by
  unfold strahlerBound
  split
  · rename_i hr; subst hr; simp
  · rename_i hr
    have h1 : m + 1 ≤ Q + 1 := by omega
    have hmul : B0 * (m + 1) ≤ B0 * (Q + 1) := Nat.mul_le_mul_left B0 h1
    have hmul2 : B0 * (m + 1) * (Q + 1) ^ (r - 1) ≤ B0 * (Q + 1) * (Q + 1) ^ (r - 1) :=
      Nat.mul_le_mul_right _ hmul
    have hpow : (Q + 1) * (Q + 1) ^ (r - 1) = (Q + 1) ^ r := by
      cases r with
      | zero => exact False.elim (hr rfl)
      | succ r' => simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
    have hmul3 : B0 * (Q + 1) * (Q + 1) ^ (r - 1) = B0 * (Q + 1) ^ r := by
      rw [Nat.mul_assoc, hpow]
    omega

theorem strahlerBound_mono_m (B0 Q m1 m2 r : Nat) (hm : m1 ≤ m2) :
    strahlerBound B0 Q m1 r ≤ strahlerBound B0 Q m2 r := by
  unfold strahlerBound
  split
  · exact Nat.le_refl _
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B0 (by omega))

theorem strahlerBound_mono_r (B0 Q m r1 r2 : Nat) (_hm : m ≤ Q) (hr : r1 ≤ r2) :
    strahlerBound B0 Q m r1 ≤ strahlerBound B0 Q m r2 := by
  by_cases h1 : r1 = 0
  · subst h1
    unfold strahlerBound
    simp only [↓reduceIte]
    split
    · exact Nat.le_refl _
    · have hpos1 : 1 ≤ m + 1 := by omega
      have hpos2 : 1 ≤ (Q + 1) ^ (r2 - 1) := one_le_pow_of_pos (Q + 1) (r2 - 1) (by omega)
      have hprod : 1 ≤ (m + 1) * (Q + 1) ^ (r2 - 1) := Nat.mul_le_mul hpos1 hpos2
      have := Nat.mul_le_mul_left B0 hprod
      rw [Nat.mul_one, ← Nat.mul_assoc] at this
      exact this
  · have h2 : r2 ≠ 0 := by omega
    unfold strahlerBound
    simp only [h1, h2, ↓reduceIte]
    have hpow : (Q + 1) ^ (r1 - 1) ≤ (Q + 1) ^ (r2 - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul_left _ hpow

theorem SemTree.piece_bound_ind {S : SemDomain} (B0 : Nat) :
    ∀ (t : SemTree S) (anc U : List S.G),
      t.SemConsistent →
      t.BaseBound B0 →
      t.PathSimple anc →
      (∀ x, x ∈ t.allVals → x ∈ U) →
      S.P t.val ≤ strahlerBound B0 U.length (countNotIn anc U) t.rank := by
  intro t
  induction t with
  | atom g =>
    intro anc U _ hbb _ _
    simp only [SemTree.val, SemTree.rank, strahlerBound, ↓reduceIte]
    exact hbb
  | unary g c ih =>
    intro anc U hsc hbb hps hall
    rcases hsc with ⟨hPg, hsc_c⟩
    rcases hbb with ⟨_, hbb_c⟩
    rcases hps with ⟨hg_not, hps_c⟩
    have hg_in_U : g ∈ U := hall g (List.Mem.head _)
    have hall_c : ∀ x, x ∈ c.allVals → x ∈ U := fun x hx => hall x (List.Mem.tail g hx)
    have hrec := ih (g :: anc) U hsc_c hbb_c hps_c hall_c
    have hlt : countNotIn (g :: anc) U < countNotIn anc U := countNotIn_cons_lt hg_not hg_in_U
    simp only [SemTree.val, SemTree.rank]
    rw [hPg]
    exact Nat.le_trans hrec (strahlerBound_mono_m B0 U.length _ _ c.rank (by omega))
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro anc U hsc hbb hps hall
    rcases hsc with ⟨hv1, hv2, hsc1, hsc2⟩
    rcases hbb with ⟨hnonab0, hbb1, hbb2⟩
    rcases hps with ⟨hg_not, hps1, hps2⟩
    let g := S.comp g1 g2
    let Q := U.length
    let m := countNotIn anc U
    let m' := countNotIn (g :: anc) U
    have hg_in_U : g ∈ U := hall g (List.Mem.head _)
    have hall1 : ∀ x, x ∈ t1.allVals → x ∈ U :=
      fun x hx => hall x (List.Mem.tail g (List.mem_append.mpr (Or.inl hx)))
    have hall2 : ∀ x, x ∈ t2.allVals → x ∈ U :=
      fun x hx => hall x (List.Mem.tail g (List.mem_append.mpr (Or.inr hx)))
    have h1 := ih1 (g :: anc) U hsc1 hbb1 hps1 hall1
    have h2 := ih2 (g :: anc) U hsc2 hbb2 hps2 hall2
    rw [hv1] at h1
    rw [hv2] at h2
    have hlt : m' < m := countNotIn_cons_lt hg_not hg_in_U
    have hm_le_Q : m ≤ Q := countNotIn_le_length anc U
    have hm'_le_Q : m' ≤ Q := by omega
    simp only [SemTree.val, SemTree.rank]
    by_cases hamp : isAmpPair S g1 g2 = true
    · simp only [hamp, ↓reduceIte]
      have hadd := S.P_comp_le_add g1 g2
      by_cases heq : t1.rank = t2.rank
      · simp only [heq, ↓reduceIte]
        rw [heq] at h1
        let r := t2.rank
        have h1_pow : S.P g1 ≤ B0 * (Q + 1) ^ r :=
          Nat.le_trans h1 (strahlerBound_le_pow B0 Q m' r hm'_le_Q)
        have h2_pow : S.P g2 ≤ B0 * (Q + 1) ^ r :=
          Nat.le_trans h2 (strahlerBound_le_pow B0 Q m' r hm'_le_Q)
        have hsum : S.P (S.comp g1 g2) ≤ 2 * (B0 * (U.length + 1) ^ t2.rank) := by
          dsimp only [Q, r] at h1_pow h2_pow
          omega
        unfold strahlerBound
        have hne0 : t2.rank + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, Nat.add_sub_cancel]
        have hm2 : 2 ≤ countNotIn anc U + 1 := by
          dsimp only [m, m'] at hlt
          omega
        have hmul : 2 * (B0 * (U.length + 1) ^ t2.rank) ≤ (countNotIn anc U + 1) * (B0 * (U.length + 1) ^ t2.rank) :=
          Nat.mul_le_mul_right _ hm2
        have hcomm : (countNotIn anc U + 1) * (B0 * (U.length + 1) ^ t2.rank) =
            B0 * (countNotIn anc U + 1) * (U.length + 1) ^ t2.rank := by
          rw [← Nat.mul_assoc, Nat.mul_comm (countNotIn anc U + 1) B0]
        omega
      · simp only [heq, ↓reduceIte]
        by_cases h12 : t1.rank < t2.rank
        · have hmax : max t1.rank t2.rank = t2.rank := Nat.max_eq_right (by omega)
          rw [hmax]
          have hr2_ne0 : t2.rank ≠ 0 := by omega
          have h1_pow : S.P g1 ≤ B0 * (Q + 1) ^ (t2.rank - 1) := by
            have ha := Nat.le_trans h1 (strahlerBound_le_pow B0 Q m' t1.rank hm'_le_Q)
            have hb : (Q + 1) ^ t1.rank ≤ (Q + 1) ^ (t2.rank - 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.le_trans ha (Nat.mul_le_mul_left B0 hb)
          have h2_b : S.P g2 ≤ B0 * m * (Q + 1) ^ (t2.rank - 1) := by
            unfold strahlerBound at h2
            simp only [hr2_ne0, ↓reduceIte] at h2
            exact Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B0 (by omega)))
          unfold strahlerBound
          simp only [hr2_ne0, ↓reduceIte]
          have hcomb : B0 * (Q + 1) ^ (t2.rank - 1) + B0 * m * (Q + 1) ^ (t2.rank - 1) =
              B0 * (m + 1) * (Q + 1) ^ (t2.rank - 1) := by
            rw [← Nat.add_mul]
            have : B0 + B0 * m = B0 * (m + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
            rw [this]
          dsimp only [Q, m] at h1_pow h2_b hcomb
          omega
        · have h21 : t2.rank < t1.rank := by omega
          have hmax : max t1.rank t2.rank = t1.rank := Nat.max_eq_left (by omega)
          rw [hmax]
          have hr1_ne0 : t1.rank ≠ 0 := by omega
          have h2_pow : S.P g2 ≤ B0 * (Q + 1) ^ (t1.rank - 1) := by
            have ha := Nat.le_trans h2 (strahlerBound_le_pow B0 Q m' t2.rank hm'_le_Q)
            have hb : (Q + 1) ^ t2.rank ≤ (Q + 1) ^ (t1.rank - 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.le_trans ha (Nat.mul_le_mul_left B0 hb)
          have h1_b : S.P g1 ≤ B0 * m * (Q + 1) ^ (t1.rank - 1) := by
            unfold strahlerBound at h1
            simp only [hr1_ne0, ↓reduceIte] at h1
            exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B0 (by omega)))
          unfold strahlerBound
          simp only [hr1_ne0, ↓reduceIte]
          have hcomb : B0 * m * (Q + 1) ^ (t1.rank - 1) + B0 * (Q + 1) ^ (t1.rank - 1) =
              B0 * (m + 1) * (Q + 1) ^ (t1.rank - 1) := by
            rw [← Nat.add_mul]
            have : B0 * m + B0 = B0 * (m + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
            rw [this]
          dsimp only [Q, m] at h2_pow h1_b hcomb
          omega
    · have hampF : isAmpPair S g1 g2 = false := by
        cases h : isAmpPair S g1 g2 with
        | false => rfl
        | true => exact False.elim (hamp h)
      simp only [hampF, Bool.false_eq_true, ↓reduceIte]
      cases hab : S.isAb0 g with
      | false =>
        have hB : S.P g ≤ B0 := hnonab0 hab
        have h0 : B0 = strahlerBound B0 Q m 0 := by simp [strahlerBound]
        rw [h0] at hB
        exact Nat.le_trans hB (strahlerBound_mono_r B0 Q m 0 (max t1.rank t2.rank) hm_le_Q (Nat.zero_le _))
      | true =>
        have hnotgt : ¬ (S.P g > max (S.P g1) (S.P g2)) := by
          intro hgt
          have htr : isAmpPair S g1 g2 = true := by
            dsimp only [g] at hab hgt
            simp [isAmpPair, hab, hgt]
          rw [htr] at hampF
          cases hampF
        have h1_m : S.P g1 ≤ strahlerBound B0 Q m (max t1.rank t2.rank) := by
          have ha := Nat.le_trans h1 (strahlerBound_mono_m B0 Q m' m t1.rank (by omega))
          exact Nat.le_trans ha (strahlerBound_mono_r B0 Q m t1.rank (max t1.rank t2.rank) hm_le_Q (Nat.le_max_left _ _))
        have h2_m : S.P g2 ≤ strahlerBound B0 Q m (max t1.rank t2.rank) := by
          have ha := Nat.le_trans h2 (strahlerBound_mono_m B0 Q m' m t2.rank (by omega))
          exact Nat.le_trans ha (strahlerBound_mono_r B0 Q m t2.rank (max t1.rank t2.rank) hm_le_Q (Nat.le_max_right _ _))
        dsimp only [g, Q, m] at hnotgt h1_m h2_m
        omega

theorem theorem_semTree_piece_bound {S : SemDomain} (B0 : Nat)
    (t : SemTree S) (U : List S.G)
    (hsc : t.SemConsistent) (hbb : t.BaseBound B0) (hps : t.PathSimple [])
    (hall : ∀ x, x ∈ t.allVals → x ∈ U) :
    S.P t.val ≤ B0 * (U.length + 1) ^ t.rank := by
  have h := SemTree.piece_bound_ind B0 t [] U hsc hbb hps hall
  exact Nat.le_trans h (strahlerBound_le_pow B0 U.length _ t.rank (countNotIn_le_length [] U))

structure QuotientWitness {S : SemDomain} (D : RopeDAG S) (B0 : Nat) where
  U_all : List S.G
  V_ff  : List S.G
  hU_le : U_all.length ≤ D.n
  hV_le : V_ff.length ≤ D.n
  deriv : Fin D.n → SemTree S
  hvalid : ∀ i, (deriv i).ValidIn D
  hval   : ∀ i, (deriv i).val = sem D i
  hcons  : ∀ i, (deriv i).SemConsistent
  hbase  : ∀ i, (deriv i).BaseBound B0
  hsimp  : ∀ i, (deriv i).PathSimple []
  hall   : ∀ i x, x ∈ (deriv i).allVals → x ∈ U_all
  hamp_in_Vff : ∀ i x, x ∈ (deriv i).ampList → x ∈ V_ff

/-! ## Part 3: Exact Bounded-`ConjSh`-Depth Theorem (`d_conj ≤ K ⇒ SemStCAS ≤ K + log₂(|V_ff|+1)`) -/

/-- Local amplifying-sharing check at a `cat` node:
    either direct `[F, F]` self-squaring (`g1 = g2`) OR overlapping amplifying classes
    across sibling subtrees (`∃ w ∈ t1.ampList ∩ t2.ampList`). -/
def isLocalAmpSharing {S : SemDomain} (g1 g2 : S.G) (t1 t2 : SemTree S) : Bool :=
  isAmpPair S g1 g2 && (decide (g1 = g2) || hasCommonElem t1.ampList t2.ampList)

/-- Local genuine conjugate-sharing check at a `cat` node:
    `isAmpPair S g1 g2 = true ∧ g1 ≠ g2 ∧ ∃ w ∈ t1.ampList ∩ t2.ampList`. -/
def isLocalConjSharing {S : SemDomain} (g1 g2 : S.G) (t1 t2 : SemTree S) : Bool :=
  isAmpPair S g1 g2 && (!decide (g1 = g2)) && hasCommonElem t1.ampList t2.ampList

/-- Maximum nesting depth of amplifying-sharing nodes along any root-to-leaf path in `t`. -/
def SemTree.ampSharingDepth {S : SemDomain} : SemTree S → Nat
  | .atom _ => 0
  | .unary _ c => c.ampSharingDepth
  | .cat g1 g2 t1 t2 =>
    let d := max t1.ampSharingDepth t2.ampSharingDepth
    if isLocalAmpSharing g1 g2 t1 t2 then d + 1 else d

/-- Maximum nesting depth `d_conj` of genuine conjugate-sharing nodes along any root-to-leaf path. -/
def SemTree.conjSharingDepth {S : SemDomain} : SemTree S → Nat
  | .atom _ => 0
  | .unary _ c => c.conjSharingDepth
  | .cat g1 g2 t1 t2 =>
    let d := max t1.conjSharingDepth t2.conjSharingDepth
    if isLocalConjSharing g1 g2 t1 t2 then d + 1 else d

/-- Total count of genuine conjugate-sharing nodes across the entire tree (including parallel branches). -/
def SemTree.conjSharingCount {S : SemDomain} : SemTree S → Nat
  | .atom _ => 0
  | .unary _ c => c.conjSharingCount
  | .cat g1 g2 t1 t2 =>
    t1.conjSharingCount + t2.conjSharingCount +
    (if isLocalConjSharing g1 g2 t1 t2 then 1 else 0)

/-- Under `NoFFSelfSquaring S`, `isLocalAmpSharing` coincides identically with `isLocalConjSharing`. -/
theorem isLocalAmpSharing_eq_conjSharing_of_noFFSelfSq {S : SemDomain}
    (hno : NoFFSelfSquaring S) (g1 g2 : S.G) (t1 t2 : SemTree S) :
    isLocalAmpSharing g1 g2 t1 t2 = isLocalConjSharing g1 g2 t1 t2 := by
  unfold isLocalAmpSharing isLocalConjSharing
  by_cases heq : g1 = g2
  · subst heq
    rw [noFFSelfSquaring_rules_out_direct_sq S hno g1]
    simp
  · simp [heq]

theorem theorem_ampSharingDepth_eq_conjSharingDepth_of_noFFSelfSq {S : SemDomain}
    (hno : NoFFSelfSquaring S) :
    ∀ (t : SemTree S), t.ampSharingDepth = t.conjSharingDepth := by
  intro t
  induction t with
  | atom _ => rfl
  | unary _ _ ih => exact ih
  | cat g1 g2 t1 t2 ih1 ih2 =>
    simp only [SemTree.ampSharingDepth, SemTree.conjSharingDepth, ih1, ih2,
      isLocalAmpSharing_eq_conjSharing_of_noFFSelfSq hno g1 g2 t1 t2]

/-- **Core Exponential Copy-Tax Bound with Bounded Sharing Nesting Depth**:
    For ANY path-simple semantic derivation `t`,
      `2 ^ (t.rank - t.ampSharingDepth) - 1 ≤ t.ampClasses.length`!
    Notice that parallel sharing nodes in sibling subtrees DO NOT add — only nested
    sharing along a single root-to-leaf path increments `ampSharingDepth`! -/
theorem theorem_bounded_ampSharingDepth_pow2_bound_aux {S : SemDomain} :
    ∀ (t : SemTree S) (anc : List S.G),
      t.PathSimple anc →
      2 ^ (t.rank - t.ampSharingDepth) - 1 ≤ t.ampClasses.length := by
  intro t
  induction t with
  | atom _ =>
    intro anc _
    simp [SemTree.rank, SemTree.ampSharingDepth, SemTree.ampClasses, SemTree.ampList, dedupList]
  | unary g c ih =>
    intro anc hps
    exact ih (g :: anc) hps.2
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro anc hps
    rcases hps with ⟨_, hps1, hps2⟩
    have h1 := ih1 (S.comp g1 g2 :: anc) hps1
    have h2 := ih2 (S.comp g1 g2 :: anc) hps2
    have hsub1 : t1.ampClasses.length ≤ (dedupList (t1.ampList ++ t2.ampList)).length :=
      length_dedupList_le_of_subset (fun x hx => List.mem_append.mpr (Or.inl hx))
    have hsub2 : t2.ampClasses.length ≤ (dedupList (t1.ampList ++ t2.ampList)).length :=
      length_dedupList_le_of_subset (fun x hx => List.mem_append.mpr (Or.inr hx))
    simp only [SemTree.rank, SemTree.ampSharingDepth, SemTree.ampClasses, SemTree.ampList]
    by_cases hamp : isAmpPair S g1 g2 = true
    · simp only [hamp, ↓reduceIte]
      have hroot_not_1 : S.comp g1 g2 ∉ t1.ampList :=
        fun h => SemTree.ampList_disjoint_anc t1 (S.comp g1 g2 :: anc) hps1 _ h (List.Mem.head anc)
      have hroot_not_2 : S.comp g1 g2 ∉ t2.ampList :=
        fun h => SemTree.ampList_disjoint_anc t2 (S.comp g1 g2 :: anc) hps2 _ h (List.Mem.head anc)
      have hroot_not_app : S.comp g1 g2 ∉ dedupList (t1.ampList ++ t2.ampList) := by
        rw [mem_dedupList_iff, List.mem_append]
        intro h
        cases h with
        | inl ha => exact hroot_not_1 ha
        | inr hb => exact hroot_not_2 hb
      have hlen_cons :
          (dedupList (S.comp g1 g2 :: (t1.ampList ++ t2.ampList))).length =
          (dedupList (t1.ampList ++ t2.ampList)).length + 1 := by
        simp [dedupList, hroot_not_app]
      rw [hlen_cons]
      by_cases hsh : isLocalAmpSharing g1 g2 t1 t2 = true
      · simp only [hsh, ↓reduceIte]
        -- `r ≤ max r1 r2 + 1`, `d = max d1 d2 + 1`, so `r - d ≤ max (r1 - d1) (r2 - d2)`
        have hexp_le : (if t1.rank = t2.rank then t1.rank + 1 else max t1.rank t2.rank) -
            (max t1.ampSharingDepth t2.ampSharingDepth + 1) ≤
            max (t1.rank - t1.ampSharingDepth) (t2.rank - t2.ampSharingDepth) := by
          split <;> omega
        by_cases hm : t1.rank - t1.ampSharingDepth ≤ t2.rank - t2.ampSharingDepth
        · have hle_e : (if t1.rank = t2.rank then t1.rank + 1 else max t1.rank t2.rank) -
              (max t1.ampSharingDepth t2.ampSharingDepth + 1) ≤ t2.rank - t2.ampSharingDepth := by
            omega
          have hpow_le : 2 ^ ((if t1.rank = t2.rank then t1.rank + 1 else max t1.rank t2.rank) -
              (max t1.ampSharingDepth t2.ampSharingDepth + 1)) ≤ 2 ^ (t2.rank - t2.ampSharingDepth) :=
            Nat.pow_le_pow_right (by omega) hle_e
          have h2' : 2 ^ (t2.rank - t2.ampSharingDepth) - 1 ≤ (dedupList (t1.ampList ++ t2.ampList)).length :=
            Nat.le_trans h2 hsub2
          omega
        · have hle_e : (if t1.rank = t2.rank then t1.rank + 1 else max t1.rank t2.rank) -
              (max t1.ampSharingDepth t2.ampSharingDepth + 1) ≤ t1.rank - t1.ampSharingDepth := by
            omega
          have hpow_le : 2 ^ ((if t1.rank = t2.rank then t1.rank + 1 else max t1.rank t2.rank) -
              (max t1.ampSharingDepth t2.ampSharingDepth + 1)) ≤ 2 ^ (t1.rank - t1.ampSharingDepth) :=
            Nat.pow_le_pow_right (by omega) hle_e
          have h1' : 2 ^ (t1.rank - t1.ampSharingDepth) - 1 ≤ (dedupList (t1.ampList ++ t2.ampList)).length :=
            Nat.le_trans h1 hsub1
          omega
      · have hshF : isLocalAmpSharing g1 g2 t1 t2 = false := by
          cases h : isLocalAmpSharing g1 g2 t1 t2 with
          | false => rfl
          | true => exact False.elim (hsh h)
        simp only [hshF, Bool.false_eq_true, ↓reduceIte]
        have hcomF : hasCommonElem t1.ampList t2.ampList = false := by
          unfold isLocalAmpSharing at hshF
          simp only [hamp, Bool.true_and, Bool.or_eq_false_iff] at hshF
          exact hshF.2
        have hdisj : ∀ w, w ∈ t1.ampList → w ∉ t2.ampList :=
          (hasCommonElem_eq_false_iff t1.ampList t2.ampList).mp hcomF
        have hlen_app := length_dedupList_append_of_disjoint t1.ampList t2.ampList hdisj
        rw [hlen_app]
        by_cases heq : t1.rank = t2.rank
        · simp only [heq, ↓reduceIte]
          by_cases hd : t1.ampSharingDepth = t2.ampSharingDepth
          · rw [hd, Nat.max_self]
            by_cases hlt : t2.rank < t2.ampSharingDepth
            · have hz : t2.rank + 1 - t2.ampSharingDepth = 0 := by omega
              rw [hz]
              simp
            · have hexp : t2.rank + 1 - t2.ampSharingDepth = (t2.rank - t2.ampSharingDepth) + 1 := by omega
              rw [hexp, Nat.pow_succ]
              have h1' : 2 ^ (t2.rank - t2.ampSharingDepth) - 1 ≤ (dedupList t1.ampList).length := by
                rw [← heq, ← hd]; exact h1
              have h2' : 2 ^ (t2.rank - t2.ampSharingDepth) - 1 ≤ (dedupList t2.ampList).length := h2
              have hpos : 1 ≤ 2 ^ (t2.rank - t2.ampSharingDepth) := one_le_pow_of_pos 2 _ (by omega)
              omega
          · by_cases hd12 : t1.ampSharingDepth < t2.ampSharingDepth
            · have hle_e : t2.rank + 1 - max t1.ampSharingDepth t2.ampSharingDepth ≤
                  t1.rank - t1.ampSharingDepth := by omega
              have hpow_le : 2 ^ (t2.rank + 1 - max t1.ampSharingDepth t2.ampSharingDepth) ≤
                  2 ^ (t1.rank - t1.ampSharingDepth) := Nat.pow_le_pow_right (by omega) hle_e
              have h1' : 2 ^ (t1.rank - t1.ampSharingDepth) - 1 ≤ (dedupList t1.ampList).length := h1
              omega
            · have hle_e : t2.rank + 1 - max t1.ampSharingDepth t2.ampSharingDepth ≤
                  t2.rank - t2.ampSharingDepth := by omega
              have hpow_le : 2 ^ (t2.rank + 1 - max t1.ampSharingDepth t2.ampSharingDepth) ≤
                  2 ^ (t2.rank - t2.ampSharingDepth) := Nat.pow_le_pow_right (by omega) hle_e
              have h2' : 2 ^ (t2.rank - t2.ampSharingDepth) - 1 ≤ (dedupList t2.ampList).length := h2
              omega
        · simp only [heq, ↓reduceIte]
          by_cases hr12 : t1.rank ≤ t2.rank
          · have hle_e : max t1.rank t2.rank - max t1.ampSharingDepth t2.ampSharingDepth ≤
                t2.rank - t2.ampSharingDepth := by omega
            have hpow_le : 2 ^ (max t1.rank t2.rank - max t1.ampSharingDepth t2.ampSharingDepth) ≤
                2 ^ (t2.rank - t2.ampSharingDepth) := Nat.pow_le_pow_right (by omega) hle_e
            have h2' : 2 ^ (t2.rank - t2.ampSharingDepth) - 1 ≤ (dedupList t2.ampList).length := h2
            omega
          · have hle_e : max t1.rank t2.rank - max t1.ampSharingDepth t2.ampSharingDepth ≤
                t1.rank - t1.ampSharingDepth := by omega
            have hpow_le : 2 ^ (max t1.rank t2.rank - max t1.ampSharingDepth t2.ampSharingDepth) ≤
                2 ^ (t1.rank - t1.ampSharingDepth) := Nat.pow_le_pow_right (by omega) hle_e
            have h1' : 2 ^ (t1.rank - t1.ampSharingDepth) - 1 ≤ (dedupList t1.ampList).length := h1
            omega
    · have hampF : isAmpPair S g1 g2 = false := by
        cases h : isAmpPair S g1 g2 with
        | false => rfl
        | true => exact False.elim (hamp h)
      have hshF : isLocalAmpSharing g1 g2 t1 t2 = false := by
        unfold isLocalAmpSharing
        simp [hampF]
      simp only [hampF, hshF, Bool.false_eq_true, ↓reduceIte]
      by_cases hr12 : t1.rank ≤ t2.rank
      · have hle_e : max t1.rank t2.rank - max t1.ampSharingDepth t2.ampSharingDepth ≤
            t2.rank - t2.ampSharingDepth := by omega
        have hpow_le : 2 ^ (max t1.rank t2.rank - max t1.ampSharingDepth t2.ampSharingDepth) ≤
            2 ^ (t2.rank - t2.ampSharingDepth) := Nat.pow_le_pow_right (by omega) hle_e
        have h2' : 2 ^ (t2.rank - t2.ampSharingDepth) - 1 ≤ (dedupList (t1.ampList ++ t2.ampList)).length :=
          Nat.le_trans h2 hsub2
        omega
      · have hle_e : max t1.rank t2.rank - max t1.ampSharingDepth t2.ampSharingDepth ≤
            t1.rank - t1.ampSharingDepth := by omega
        have hpow_le : 2 ^ (max t1.rank t2.rank - max t1.ampSharingDepth t2.ampSharingDepth) ≤
            2 ^ (t1.rank - t1.ampSharingDepth) := Nat.pow_le_pow_right (by omega) hle_e
        have h1' : 2 ^ (t1.rank - t1.ampSharingDepth) - 1 ≤ (dedupList (t1.ampList ++ t2.ampList)).length :=
          Nat.le_trans h1 hsub1
        omega

/-- **Exact Bounded-`AmpSh`-Depth Strahler Bound**:
    `t.rank ≤ t.ampSharingDepth + log2Nat (V_ff.length + 1)`. -/
theorem theorem_bounded_ampSharingDepth_rank_le {S : SemDomain}
    (t : SemTree S) (V_ff : List S.G)
    (hps : t.PathSimple [])
    (hamp : ∀ x, x ∈ t.ampList → x ∈ V_ff) :
    t.rank ≤ t.ampSharingDepth + log2Nat (V_ff.length + 1) := by
  have hpow := theorem_bounded_ampSharingDepth_pow2_bound_aux t [] hps
  have hcard : t.ampClasses.length ≤ V_ff.length := by
    apply nodup_length_le_of_subset (nodup_dedupList t.ampList)
    intro x hx
    exact hamp x ((mem_dedupList_iff x _).mp hx)
  have hlog := pow2_sub1_le_implies_le_log2Nat (t.rank - t.ampSharingDepth) V_ff.length
    (Nat.le_trans hpow hcard)
  omega

/-- **Exact Bounded-`ConjSh`-Depth Theorem (`SqFF = 0 ∧ d_conj ≤ K ⇒ SemStCAS ≤ K + log₂(|V_ff|+1)`)**:
    Generalizes 43D's `ConjSh = 0` theorem to arbitrary bounded nesting depth `K`,
    even if total `ConjSh = Ω(u)` across parallel branches! -/
theorem theorem_bounded_conjShDepth_semStCAS {S : SemDomain}
    (hno : NoFFSelfSquaring S) (D : RopeDAG S) (B0 K : Nat)
    (W : QuotientWitness D B0)
    (hK : ∀ i : Fin D.n, (W.deriv i).conjSharingDepth ≤ K) :
    SemStCAS_le D (K + log2Nat (W.V_ff.length + 1)) := by
  intro i
  refine ⟨W.deriv i, W.hvalid i, W.hval i, ?_⟩
  have hr := theorem_bounded_ampSharingDepth_rank_le (W.deriv i) W.V_ff (W.hsimp i) (W.hamp_in_Vff i)
  rw [theorem_ampSharingDepth_eq_conjSharingDepth_of_noFFSelfSq hno (W.deriv i)] at hr
  have hKi := hK i
  omega

/-- **Bounded-`ConjSh`-Depth ⇒ `DetQuasiPolyRAM` Closure**:
    For ANY `K` (in particular `K = O(1)` or `K = O(log D.n)`), `d_conj ≤ K` and `SqFF = 0`
    implies:
      `SemStCAS_le D (K + log2Nat (W.V_ff.length + 1))` AND
      `S.P (sem D i) ≤ B0 * 2 ^ ((log2Nat (D.n + 2) + 1) * (K + log2Nat (D.n + 1)))`! -/
theorem theorem_bounded_conjShDepth_detQuasiPolyRAM {S : SemDomain}
    (hno : NoFFSelfSquaring S) (D : RopeDAG S) (B0 K : Nat)
    (W : QuotientWitness D B0)
    (hK : ∀ i : Fin D.n, (W.deriv i).conjSharingDepth ≤ K) :
    SemStCAS_le D (K + log2Nat (W.V_ff.length + 1)) ∧
    ∀ i : Fin D.n,
      S.P (sem D i) ≤ B0 * 2 ^ ((log2Nat (D.n + 2) + 1) * (K + log2Nat (D.n + 1))) := by
  have hsem := theorem_bounded_conjShDepth_semStCAS hno D B0 K W hK
  refine ⟨hsem, ?_⟩
  intro i
  have hr := theorem_bounded_ampSharingDepth_rank_le (W.deriv i) W.V_ff (W.hsimp i) (W.hamp_in_Vff i)
  rw [theorem_ampSharingDepth_eq_conjSharingDepth_of_noFFSelfSq hno (W.deriv i)] at hr
  have hKi := hK i
  have hlog_le : log2Nat (W.V_ff.length + 1) ≤ log2Nat (D.n + 1) :=
    log2Nat_mono (by have := W.hV_le; omega)
  have hr_n : (W.deriv i).rank ≤ K + log2Nat (D.n + 1) := by omega
  have hp := theorem_semTree_piece_bound B0 (W.deriv i) W.U_all (W.hcons i) (W.hbase i) (W.hsimp i) (W.hall i)
  rw [W.hval i] at hp
  have hbase1 : W.U_all.length + 1 ≤ D.n + 1 := by have := W.hU_le; omega
  have hbase2 : D.n + 1 ≤ 2 ^ (log2Nat (D.n + 2) + 1) := le_pow2_log2Nat_succ D.n
  have hpow1 : (W.U_all.length + 1) ^ (W.deriv i).rank ≤ (2 ^ (log2Nat (D.n + 2) + 1)) ^ (W.deriv i).rank :=
    Nat.pow_le_pow_left (Nat.le_trans hbase1 hbase2) _
  have hpow2 : (2 ^ (log2Nat (D.n + 2) + 1)) ^ (W.deriv i).rank ≤
      (2 ^ (log2Nat (D.n + 2) + 1)) ^ (K + log2Nat (D.n + 1)) :=
    Nat.pow_le_pow_right (one_le_pow_of_pos 2 _ (by omega)) hr_n
  have hpow3 : (2 ^ (log2Nat (D.n + 2) + 1)) ^ (K + log2Nat (D.n + 1)) =
      2 ^ ((log2Nat (D.n + 2) + 1) * (K + log2Nat (D.n + 1))) :=
    (Nat.pow_mul 2 (log2Nat (D.n + 2) + 1) (K + log2Nat (D.n + 1))).symm
  rw [hpow3] at hpow2
  exact Nat.le_trans hp (Nat.mul_le_mul_left B0 (Nat.le_trans hpow1 hpow2))

/-- Corollary: `d_conj ≤ C * log2Nat (D.n + 1)` STILL implies `SemStCAS = O(log n)` and `DetQuasiPolyRAM`! -/
theorem theorem_log_conjShDepth_detQuasiPolyRAM {S : SemDomain}
    (hno : NoFFSelfSquaring S) (D : RopeDAG S) (B0 C : Nat)
    (W : QuotientWitness D B0)
    (hC : ∀ i : Fin D.n, (W.deriv i).conjSharingDepth ≤ C * log2Nat (D.n + 1)) :
    SemStCAS_le D ((C + 1) * log2Nat (D.n + 1)) ∧
    ∀ i : Fin D.n,
      S.P (sem D i) ≤ B0 * 2 ^ ((log2Nat (D.n + 2) + 1) * ((C + 1) * log2Nat (D.n + 1))) := by
  have hmain := theorem_bounded_conjShDepth_detQuasiPolyRAM hno D B0 (C * log2Nat (D.n + 1)) W hC
  have hadd : C * log2Nat (D.n + 1) + log2Nat (D.n + 1) = (C + 1) * log2Nat (D.n + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  refine ⟨?_, ?_⟩
  · intro i
    rcases hmain.1 i with ⟨t, hv, hval, hr⟩
    have hlog_le : log2Nat (W.V_ff.length + 1) ≤ log2Nat (D.n + 1) :=
      log2Nat_mono (by have := W.hV_le; omega)
    exact ⟨t, hv, hval, by omega⟩
  · intro i
    have hi := hmain.2 i
    rw [hadd] at hi
    exact hi

/-! ## Part 4: Exact Semantic Diamond-Depth Hierarchy Theorem (Sharp Subadditive Bound!) -/

/-- A `cat` node is a **semantic sharing diamond** iff it strictly increases piece count
    (`P(g1 · g2) > max(P(g1), P(g2))`) AND some semantic class `w` appears in BOTH
    left and right sub-DAGs (`∃ w ∈ t1.allVals ∩ t2.allVals`). -/
def isDiamondNode {S : SemDomain} (g1 g2 : S.G) (t1 t2 : SemTree S) : Bool :=
  isGrowPair S g1 g2 && hasCommonElem t1.allVals t2.allVals

/-- Maximum nesting depth of semantic sharing diamonds along any root-to-leaf path. -/
def SemTree.diamondDepth {S : SemDomain} : SemTree S → Nat
  | .atom _ => 0
  | .unary _ c => c.diamondDepth
  | .cat g1 g2 t1 t2 =>
    let d := max t1.diamondDepth t2.diamondDepth
    if isDiamondNode g1 g2 t1 t2 then d + 1 else d

/-- **Exact Subadditive Diamond-Depth Piece-Count Theorem**:
    Because `P(g1 · g2) ≤ P(g1) + P(g2)` is SUBADDITIVE (not multiplicative!),
    EVERY semantically consistent derivation `t` with `atomBound B0` satisfies:
      `S.P t.val ≤ 2 ^ t.diamondDepth * t.distinctVals.length * B0`!
    Notice:
      - Does NOT even require `PathSimple` or `BaseBound` on non-`ab0` wires!
      - Each diamond layer at most DOUBLES (`× 2`) the linear leaf-sum bound `|V| · B0`! -/
theorem theorem_diamondDepth_piece_bound {S : SemDomain} (B0 : Nat) :
    ∀ (t : SemTree S),
      t.SemConsistent →
      t.atomBound B0 →
      S.P t.val ≤ 2 ^ t.diamondDepth * t.distinctVals.length * B0 := by
  intro t
  induction t with
  | atom g =>
    intro _ hab
    simp only [SemTree.val, SemTree.diamondDepth, SemTree.distinctVals, SemTree.allVals,
      dedupList, List.not_mem_nil, ↓reduceIte, List.length_singleton, Nat.pow_zero, Nat.one_mul]
    exact hab
  | unary g c ih =>
    intro hsc hab
    rcases hsc with ⟨hPg, hsc_c⟩
    have hc := ih hsc_c hab
    have hsub : c.distinctVals.length ≤ (SemTree.unary g c).distinctVals.length :=
      length_dedupList_le_of_subset (fun x hx => List.Mem.tail g hx)
    simp only [SemTree.val, SemTree.diamondDepth]
    rw [hPg]
    exact Nat.le_trans hc (Nat.mul_le_mul_right B0 (Nat.mul_le_mul_left (2 ^ c.diamondDepth) hsub))
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro hsc hab
    rcases hsc with ⟨hv1, hv2, hsc1, hsc2⟩
    rcases hab with ⟨hab1, hab2⟩
    have h1 := ih1 hsc1 hab1
    have h2 := ih2 hsc2 hab2
    rw [hv1] at h1
    rw [hv2] at h2
    let V := (SemTree.cat g1 g2 t1 t2).distinctVals.length
    have hV1 : t1.distinctVals.length ≤ V :=
      length_dedupList_le_of_subset (fun x hx => List.Mem.tail _ (List.mem_append.mpr (Or.inl hx)))
    have hV2 : t2.distinctVals.length ≤ V :=
      length_dedupList_le_of_subset (fun x hx => List.Mem.tail _ (List.mem_append.mpr (Or.inr hx)))
    let dm := max t1.diamondDepth t2.diamondDepth
    have hd1 : 2 ^ t1.diamondDepth ≤ 2 ^ dm :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hd2 : 2 ^ t2.diamondDepth ≤ 2 ^ dm :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    simp only [SemTree.val, SemTree.diamondDepth]
    change S.P (S.comp g1 g2) ≤
      2 ^ (if isDiamondNode g1 g2 t1 t2 then dm + 1 else dm) * V * B0
    by_cases hgrow : isGrowPair S g1 g2 = true
    · by_cases hcom : hasCommonElem t1.allVals t2.allVals = true
      · -- Case 3: Semantic sharing diamond! `d = dm + 1`, factor `2` absorbs `P(g1) + P(g2)`.
        have hdia : isDiamondNode g1 g2 t1 t2 = true := by
          simp [isDiamondNode, hgrow, hcom]
        simp only [hdia, ↓reduceIte]
        have hadd := S.P_comp_le_add g1 g2
        have h1' : S.P g1 ≤ 2 ^ dm * V * B0 :=
          Nat.le_trans h1 (Nat.mul_le_mul_right B0 (Nat.mul_le_mul hd1 hV1))
        have h2' : S.P g2 ≤ 2 ^ dm * V * B0 :=
          Nat.le_trans h2 (Nat.mul_le_mul_right B0 (Nat.mul_le_mul hd2 hV2))
        have hpow : 2 ^ (dm + 1) * V * B0 = 2 ^ dm * V * B0 + 2 ^ dm * V * B0 := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ dm) 2]
          have : 2 * 2 ^ dm * V * B0 = 2 * (2 ^ dm * V * B0) := by
            simp only [Nat.mul_assoc]
          rw [this, Nat.two_mul]
        omega
      · -- Case 2: Growing but NO diamond (`t1.allVals ∩ t2.allVals = ∅`) ⇒ `V ≥ V1 + V2`!
        have hcomF : hasCommonElem t1.allVals t2.allVals = false := by
          cases h : hasCommonElem t1.allVals t2.allVals with
          | false => rfl
          | true => exact False.elim (hcom h)
        have hdiaF : isDiamondNode g1 g2 t1 t2 = false := by
          simp [isDiamondNode, hcomF]
        simp only [hdiaF, Bool.false_eq_true, ↓reduceIte]
        have hdisj : ∀ w, w ∈ t1.allVals → w ∉ t2.allVals :=
          (hasCommonElem_eq_false_iff t1.allVals t2.allVals).mp hcomF
        have hVapp : (dedupList (t1.allVals ++ t2.allVals)).length =
            t1.distinctVals.length + t2.distinctVals.length :=
          length_dedupList_append_of_disjoint t1.allVals t2.allVals hdisj
        have hVsum : t1.distinctVals.length + t2.distinctVals.length ≤ V := by
          rw [← hVapp]
          exact length_dedupList_le_of_subset (fun x hx => List.Mem.tail _ hx)
        have hadd := S.P_comp_le_add g1 g2
        have h1' : S.P g1 ≤ 2 ^ dm * t1.distinctVals.length * B0 :=
          Nat.le_trans h1 (Nat.mul_le_mul_right B0 (Nat.mul_le_mul_right _ hd1))
        have h2' : S.P g2 ≤ 2 ^ dm * t2.distinctVals.length * B0 :=
          Nat.le_trans h2 (Nat.mul_le_mul_right B0 (Nat.mul_le_mul_right _ hd2))
        have hsum : 2 ^ dm * t1.distinctVals.length * B0 + 2 ^ dm * t2.distinctVals.length * B0 =
            2 ^ dm * (t1.distinctVals.length + t2.distinctVals.length) * B0 := by
          rw [← Nat.add_mul, ← Nat.mul_add]
        have hleV : 2 ^ dm * (t1.distinctVals.length + t2.distinctVals.length) * B0 ≤
            2 ^ dm * V * B0 :=
          Nat.mul_le_mul_right B0 (Nat.mul_le_mul_left (2 ^ dm) hVsum)
        omega
    · -- Case 1: Non-growing (`P(g1 · g2) ≤ max(P(g1), P(g2))`), `d = dm`.
      have hgrowF : isGrowPair S g1 g2 = false := by
        cases h : isGrowPair S g1 g2 with
        | false => rfl
        | true => exact False.elim (hgrow h)
      have hdiaF : isDiamondNode g1 g2 t1 t2 = false := by
        simp [isDiamondNode, hgrowF]
      simp only [hdiaF, Bool.false_eq_true, ↓reduceIte]
      have hnotgt : ¬ (S.P (S.comp g1 g2) > max (S.P g1) (S.P g2)) := by
        intro hgt
        have ht : isGrowPair S g1 g2 = true := by simp [isGrowPair, hgt]
        rw [ht] at hgrowF
        cases hgrowF
      have h1' : S.P g1 ≤ 2 ^ dm * V * B0 :=
        Nat.le_trans h1 (Nat.mul_le_mul_right B0 (Nat.mul_le_mul hd1 hV1))
      have h2' : S.P g2 ≤ 2 ^ dm * V * B0 :=
        Nat.le_trans h2 (Nat.mul_le_mul_right B0 (Nat.mul_le_mul hd2 hV2))
      omega

/-- Helper: `t.distinctVals.length ≤ U.length` whenever all values of `t` lie in `U`. -/
theorem SemTree.distinctVals_length_le {S : SemDomain}
    (t : SemTree S) (U : List S.G)
    (hall : ∀ x, x ∈ t.allVals → x ∈ U) :
    t.distinctVals.length ≤ U.length := by
  apply nodup_length_le_of_subset (nodup_dedupList t.allVals)
  intro x hx
  exact hall x ((mem_dedupList_iff x t.allVals).mp hx)

/-- **Tier 1 (`DiamondDepth ≤ K = O(1)` ⇒ LINEAR `P_max` ⇒ `DetPolyRAM`)**:
    Constant semantic diamond nesting depth `K` implies linear piece count
    `S.P (sem D i) ≤ 2 ^ K * D.n * B0`! -/
theorem theorem_diamondDepth_const_linear_detPolyRAM {S : SemDomain}
    (D : RopeDAG S) (B0 K : Nat)
    (W : QuotientWitness D B0)
    (hK : ∀ i : Fin D.n, (W.deriv i).diamondDepth ≤ K) :
    ∀ i : Fin D.n, S.P (sem D i) ≤ 2 ^ K * D.n * B0 := by
  intro i
  have hp := theorem_diamondDepth_piece_bound B0 (W.deriv i) (W.hcons i)
    (SemTree.baseBound_implies_atomBound B0 (W.deriv i) (W.hbase i))
  rw [W.hval i] at hp
  have hV : (W.deriv i).distinctVals.length ≤ D.n :=
    Nat.le_trans (SemTree.distinctVals_length_le (W.deriv i) W.U_all (W.hall i)) W.hU_le
  have hd : 2 ^ (W.deriv i).diamondDepth ≤ 2 ^ K :=
    Nat.pow_le_pow_right (by omega) (hK i)
  exact Nat.le_trans hp (Nat.mul_le_mul_right B0 (Nat.mul_le_mul hd hV))

/-- **Tier 2 (`DiamondDepth ≤ C * log2Nat (D.n + 1)` ⇒ POLYNOMIAL `P_max` ⇒ `DetPolyRAM`)**:
    Logarithmic semantic diamond nesting depth STILL implies polynomial piece count
    `S.P (sem D i) ≤ (D.n + 1) ^ (C + 1) * B0` (`DetPolyRAM`!!)! -/
theorem theorem_diamondDepth_log_detPolyRAM {S : SemDomain}
    (D : RopeDAG S) (B0 C : Nat)
    (W : QuotientWitness D B0)
    (hC : ∀ i : Fin D.n, (W.deriv i).diamondDepth ≤ C * log2Nat (D.n + 1)) :
    ∀ i : Fin D.n, S.P (sem D i) ≤ (D.n + 1) ^ (C + 1) * B0 := by
  intro i
  have hp := theorem_diamondDepth_piece_bound B0 (W.deriv i) (W.hcons i)
    (SemTree.baseBound_implies_atomBound B0 (W.deriv i) (W.hbase i))
  rw [W.hval i] at hp
  have hV : (W.deriv i).distinctVals.length ≤ D.n + 1 :=
    Nat.le_trans (Nat.le_trans (SemTree.distinctVals_length_le (W.deriv i) W.U_all (W.hall i)) W.hU_le)
      (Nat.le_succ D.n)
  have hd1 : 2 ^ (W.deriv i).diamondDepth ≤ 2 ^ (C * log2Nat (D.n + 1)) :=
    Nat.pow_le_pow_right (by omega) (hC i)
  have hpow_mul : 2 ^ (C * log2Nat (D.n + 1)) = (2 ^ log2Nat (D.n + 1)) ^ C := by
    rw [Nat.mul_comm, Nat.pow_mul]
  have hlog : 2 ^ log2Nat (D.n + 1) ≤ D.n + 1 := pow2_log2Nat_le (D.n + 1) (by omega)
  have hd2 : 2 ^ (W.deriv i).diamondDepth ≤ (D.n + 1) ^ C := by
    rw [hpow_mul] at hd1
    exact Nat.le_trans hd1 (Nat.pow_le_pow_left hlog C)
  have hprod : 2 ^ (W.deriv i).diamondDepth * (W.deriv i).distinctVals.length ≤ (D.n + 1) ^ (C + 1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul hd2 hV
  exact Nat.le_trans hp (Nat.mul_le_mul_right B0 hprod)

/-- **Tier 3 (`DiamondDepth ≤ C * (log2Nat (D.n + 1)) ^ 2` ⇒ `DetQuasiPolyRAM`)**:
    Polylogarithmic (`O(log² n)`) semantic diamond nesting depth implies quasipolynomial
    piece count `S.P (sem D i) ≤ 2 ^ (C * (log2Nat (D.n + 1)) ^ 2) * D.n * B0`! -/
theorem theorem_diamondDepth_polylog_detQuasiPolyRAM {S : SemDomain}
    (D : RopeDAG S) (B0 C : Nat)
    (W : QuotientWitness D B0)
    (hC : ∀ i : Fin D.n, (W.deriv i).diamondDepth ≤ C * (log2Nat (D.n + 1)) ^ 2) :
    ∀ i : Fin D.n,
      S.P (sem D i) ≤ 2 ^ (C * (log2Nat (D.n + 1)) ^ 2) * D.n * B0 := by
  intro i
  have hp := theorem_diamondDepth_piece_bound B0 (W.deriv i) (W.hcons i)
    (SemTree.baseBound_implies_atomBound B0 (W.deriv i) (W.hbase i))
  rw [W.hval i] at hp
  have hV : (W.deriv i).distinctVals.length ≤ D.n :=
    Nat.le_trans (SemTree.distinctVals_length_le (W.deriv i) W.U_all (W.hall i)) W.hU_le
  have hd : 2 ^ (W.deriv i).diamondDepth ≤ 2 ^ (C * (log2Nat (D.n + 1)) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (hC i)
  exact Nat.le_trans hp (Nat.mul_le_mul_right B0 (Nat.mul_le_mul hd hV))

/-! ## Part 5: Explicit Non-Vacuity & Tightness Witnesses -/

/-- Witness Domain 1 (`AddDomain`): `G = Nat`, `B(g) = g`, `P(g) = g + 1`, `comp a b = a + b`.
    Demonstrates exact `2^d · B0` tightness of nested diamonds! -/
def AddDomain : SemDomain where
  G := Nat
  decEq := inferInstance
  id := 0
  inv := fun x => x
  comp := fun a b => a + b
  P := fun x => x + 1
  isAb0 := fun _ => true
  P_ge_one := fun _ => by omega
  P_id := rfl
  P_inv := fun _ => rfl
  P_comp_subadd := fun a b => by omega

def nestedDiamondTree (B0 : Nat) : Nat → SemTree AddDomain
  | 0 => .atom B0
  | d + 1 =>
    let sub := nestedDiamondTree B0 d
    .cat sub.val sub.val sub sub

theorem nestedDiamondTree_val (B0 : Nat) :
    ∀ d, (nestedDiamondTree B0 d).val = 2 ^ d * B0 := by
  intro d
  induction d with
  | zero =>
    simp [nestedDiamondTree, SemTree.val]
    exact (Nat.one_mul B0).symm
  | succ d ih =>
    change AddDomain.comp (nestedDiamondTree B0 d).val (nestedDiamondTree B0 d).val = 2 ^ (d + 1) * B0
    rw [ih]
    change 2 ^ d * B0 + 2 ^ d * B0 = 2 ^ (d + 1) * B0
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc, Nat.two_mul]

theorem nestedDiamondTree_val_mem_allVals (B0 : Nat) :
    ∀ d, (nestedDiamondTree B0 d).val ∈ (nestedDiamondTree B0 d).allVals := by
  intro d
  cases d with
  | zero => exact List.Mem.head _
  | succ d => exact List.Mem.head _

theorem nestedDiamondTree_semConsistent (B0 : Nat) :
    ∀ d, (nestedDiamondTree B0 d).SemConsistent := by
  intro d
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨rfl, rfl, ih, ih⟩

theorem nestedDiamondTree_atomBound (B0 : Nat) :
    ∀ d, (nestedDiamondTree B0 d).atomBound (B0 + 1) := by
  intro d
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact ⟨ih, ih⟩

theorem nestedDiamondTree_diamondDepth (B0 : Nat) (hB : 1 ≤ B0) :
    ∀ d, (nestedDiamondTree B0 d).diamondDepth = d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [nestedDiamondTree, SemTree.diamondDepth]
    let v : Nat := (nestedDiamondTree B0 d).val
    have hval : v = 2 ^ d * B0 := nestedDiamondTree_val B0 d
    have hpos : 1 ≤ v := by
      rw [hval]
      have h2 := one_le_pow_of_pos 2 d (by omega)
      have := Nat.mul_le_mul h2 hB
      omega
    have hgrow : isGrowPair AddDomain (nestedDiamondTree B0 d).val (nestedDiamondTree B0 d).val = true := by
      simp only [isGrowPair, AddDomain, decide_eq_true_eq]
      change v + v + 1 > max (v + 1) (v + 1)
      omega
    have hcom : hasCommonElem (nestedDiamondTree B0 d).allVals (nestedDiamondTree B0 d).allVals = true :=
      (hasCommonElem_eq_true_iff _ _).mpr
        ⟨(nestedDiamondTree B0 d).val, nestedDiamondTree_val_mem_allVals B0 d,
         nestedDiamondTree_val_mem_allVals B0 d⟩
    have hdia : isDiamondNode (nestedDiamondTree B0 d).val (nestedDiamondTree B0 d).val
        (nestedDiamondTree B0 d) (nestedDiamondTree B0 d) = true := by
      simp [isDiamondNode, hgrow, hcom]
    simp [hdia, ih]

/-- **Tightness Witness 1**: `d` nested diamonds achieve exact `diamondDepth = d` and
    `P = 2 ^ d * B0 + 1` (exact exponential `2^d` growth)! -/
theorem witness_nested_diamonds_tight (B0 d : Nat) (hB : 1 ≤ B0) :
    (nestedDiamondTree B0 d).SemConsistent ∧
    (nestedDiamondTree B0 d).atomBound (B0 + 1) ∧
    (nestedDiamondTree B0 d).diamondDepth = d ∧
    AddDomain.P (nestedDiamondTree B0 d).val = 2 ^ d * B0 + 1 := by
  refine ⟨nestedDiamondTree_semConsistent B0 d, nestedDiamondTree_atomBound B0 d,
    nestedDiamondTree_diamondDepth B0 hB d, ?_⟩
  simp [AddDomain, nestedDiamondTree_val B0 d]

/-- Witness Domain 2 (`TagDomain`): `G = Nat × Nat` where `(bps, tag)` has `P = bps + 1`,
    and `comp g1 g2 = if g1 = g2 then g1 else (g1.1 + g2.1, max g1.2 g2.2 + 1)`.
    Crucially, `TagDomain` satisfies `NoFFSelfSquaring TagDomain`! -/
def TagDomain : SemDomain where
  G := Nat × Nat
  decEq := inferInstance
  id := (0, 0)
  inv := fun x => x
  comp := fun a b => if a = b then a else (a.1 + b.1, max a.2 b.2 + 1)
  P := fun x => x.1 + 1
  isAb0 := fun _ => true
  P_ge_one := fun _ => by omega
  P_id := rfl
  P_inv := fun _ => rfl
  P_comp_subadd := fun a b => by
    split <;> omega

theorem tagDomain_noFFSelfSquaring : NoFFSelfSquaring TagDomain := by
  intro g _
  simp [TagDomain]

/-- Single conjugate-sharing diamond with tag namespace `10 * k + {0..9}`:
    - `w = (2 * B0, 10 * k + 2)` from distinct atoms `(B0, 10*k)` and `(B0, 10*k+1)`
    - `L = (3 * B0, 10 * k + 4)` from `w` and `(B0, 10*k+3)`
    - `R = (3 * B0, 10 * k + 5)` from `w` and `(B0, 10*k+4)`
    - `D_k = (6 * B0, 10 * k + 6)` from `L` and `R` (distinct `L ≠ R`, shared `w ∈ ampList`!).
    All tags in `D_k` lie strictly in `[10 * k, 10 * k + 6]`! -/
def singleConjDiamond (B0 k : Nat) : SemTree TagDomain :=
  let a1 : TagDomain.G := (B0, 10 * k)
  let a2 : TagDomain.G := (B0, 10 * k + 1)
  let tW := SemTree.cat a1 a2 (.atom a1) (.atom a2)
  let a3 : TagDomain.G := (B0, 10 * k + 3)
  let tL := SemTree.cat tW.val a3 tW (.atom a3)
  let a4 : TagDomain.G := (B0, 10 * k + 4)
  let tR := SemTree.cat tW.val a4 tW (.atom a4)
  SemTree.cat tL.val tR.val tL tR

theorem singleConjDiamond_val (B0 k : Nat) :
    (singleConjDiamond B0 k).val = (6 * B0, 10 * k + 6) := by
  dsimp only [singleConjDiamond, SemTree.val, TagDomain]
  have h1 : ((B0, 10 * k) : Nat × Nat) ≠ (B0, 10 * k + 1) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  have h2 : ((B0 + B0, max (10 * k) (10 * k + 1) + 1) : Nat × Nat) ≠ (B0, 10 * k + 3) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  have h3 : ((B0 + B0, max (10 * k) (10 * k + 1) + 1) : Nat × Nat) ≠ (B0, 10 * k + 4) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  have h4 :
      ((B0 + B0 + B0, max (max (10 * k) (10 * k + 1) + 1) (10 * k + 3) + 1) : Nat × Nat) ≠
      (B0 + B0 + B0, max (max (10 * k) (10 * k + 1) + 1) (10 * k + 4) + 1) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  simp only [h1, h2, h3, h4, ↓reduceIte]
  have hm1 : max (10 * k) (10 * k + 1) = 10 * k + 1 := by omega
  have hm2 : max (10 * k + 1 + 1) (10 * k + 3) = 10 * k + 3 := by omega
  have hm3 : max (10 * k + 1 + 1) (10 * k + 4) = 10 * k + 4 := by omega
  have hm4 : max (10 * k + 3 + 1) (10 * k + 4 + 1) = 10 * k + 5 := by omega
  rw [hm1, hm2, hm3, hm4]
  have hb : B0 + B0 + B0 + (B0 + B0 + B0) = 6 * B0 := by omega
  rw [hb]

theorem singleConjDiamond_semConsistent (B0 k : Nat) :
    (singleConjDiamond B0 k).SemConsistent := by
  unfold singleConjDiamond
  exact ⟨rfl, rfl, ⟨rfl, rfl, ⟨rfl, rfl, trivial, trivial⟩, trivial⟩,
                   ⟨rfl, rfl, ⟨rfl, rfl, trivial, trivial⟩, trivial⟩⟩

theorem singleConjDiamond_tags_range (B0 k : Nat) :
    ∀ g, g ∈ (singleConjDiamond B0 k).allVals → 10 * k ≤ g.2 ∧ g.2 ≤ 10 * k + 6 := by
  intro g hg
  dsimp only [singleConjDiamond, SemTree.allVals, SemTree.val, TagDomain] at hg
  have h1 : ((B0, 10 * k) : Nat × Nat) ≠ (B0, 10 * k + 1) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  have h2 : ((B0 + B0, max (10 * k) (10 * k + 1) + 1) : Nat × Nat) ≠ (B0, 10 * k + 3) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  have h3 : ((B0 + B0, max (10 * k) (10 * k + 1) + 1) : Nat × Nat) ≠ (B0, 10 * k + 4) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  have h4 :
      ((B0 + B0 + B0, max (max (10 * k) (10 * k + 1) + 1) (10 * k + 3) + 1) : Nat × Nat) ≠
      (B0 + B0 + B0, max (max (10 * k) (10 * k + 1) + 1) (10 * k + 4) + 1) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  simp only [h1, h2, h3, h4, ↓reduceIte, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

theorem singleConjDiamond_amp_subset_allVals {S : SemDomain} :
    ∀ (t : SemTree S) (x : S.G), x ∈ t.ampList → x ∈ t.allVals := by
  intro t
  induction t with
  | atom _ => intro x hx; cases hx
  | unary g c ih => intro x hx; exact List.Mem.tail g (ih x hx)
  | cat g1 g2 t1 t2 ih1 ih2 =>
    intro x hx
    simp only [SemTree.ampList] at hx
    simp only [SemTree.allVals]
    split at hx
    · cases hx with
      | head => exact List.Mem.head _
      | tail _ hsub =>
        cases List.mem_append.mp hsub with
        | inl h1 => exact List.Mem.tail _ (List.mem_append.mpr (Or.inl (ih1 x h1)))
        | inr h2 => exact List.Mem.tail _ (List.mem_append.mpr (Or.inr (ih2 x h2)))
    · cases List.mem_append.mp hx with
      | inl h1 => exact List.Mem.tail _ (List.mem_append.mpr (Or.inl (ih1 x h1)))
      | inr h2 => exact List.Mem.tail _ (List.mem_append.mpr (Or.inr (ih2 x h2)))

theorem singleConjDiamond_metrics (B0 k : Nat) (hB : 1 ≤ B0) :
    (singleConjDiamond B0 k).conjSharingCount = 1 ∧
    (singleConjDiamond B0 k).conjSharingDepth = 1 ∧
    (singleConjDiamond B0 k).diamondDepth = 1 := by
  dsimp only [singleConjDiamond]
  have h1 : ((B0, 10 * k) : Nat × Nat) ≠ (B0, 10 * k + 1) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  have h2 : ((B0 + B0, 10 * k + 2) : Nat × Nat) ≠ (B0, 10 * k + 3) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  have h3 : ((B0 + B0, 10 * k + 2) : Nat × Nat) ≠ (B0, 10 * k + 4) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  have h4 : ((B0 + B0 + B0, 10 * k + 4) : Nat × Nat) ≠ (B0 + B0 + B0, 10 * k + 5) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  have hm1 : max (10 * k) (10 * k + 1) = 10 * k + 1 := by omega
  have hm2 : max (10 * k + 2) (10 * k + 3) = 10 * k + 3 := by omega
  have hm3 : max (10 * k + 2) (10 * k + 4) = 10 * k + 4 := by omega
  have hW_val : (SemTree.cat (S := TagDomain) (B0, 10 * k) (B0, 10 * k + 1)
      (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1))).val = (B0 + B0, 10 * k + 2) := by
    simp [SemTree.val, TagDomain, h1, hm1]
  rw [hW_val]
  have hL_val : (SemTree.cat (S := TagDomain) (B0 + B0, 10 * k + 2) (B0, 10 * k + 3)
      (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
      (.atom (B0, 10 * k + 3))).val = (B0 + B0 + B0, 10 * k + 4) := by
    simp [SemTree.val, TagDomain, h2, hm2]
  have hR_val : (SemTree.cat (S := TagDomain) (B0 + B0, 10 * k + 2) (B0, 10 * k + 4)
      (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
      (.atom (B0, 10 * k + 4))).val = (B0 + B0 + B0, 10 * k + 5) := by
    simp [SemTree.val, TagDomain, h3, hm3]
  rw [hL_val, hR_val]
  have hampW : isAmpPair TagDomain (B0, 10 * k) (B0, 10 * k + 1) = true := by
    simp only [isAmpPair, TagDomain, h1, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
    omega
  have hampL : isAmpPair TagDomain (B0 + B0, 10 * k + 2) (B0, 10 * k + 3) = true := by
    simp only [isAmpPair, TagDomain, h2, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
    omega
  have hampR : isAmpPair TagDomain (B0 + B0, 10 * k + 2) (B0, 10 * k + 4) = true := by
    simp only [isAmpPair, TagDomain, h3, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
    omega
  have hampTop : isAmpPair TagDomain (B0 + B0 + B0, 10 * k + 4) (B0 + B0 + B0, 10 * k + 5) = true := by
    simp only [isAmpPair, TagDomain, h4, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
    omega
  have hgrowTop : isGrowPair TagDomain (B0 + B0 + B0, 10 * k + 4) (B0 + B0 + B0, 10 * k + 5) = true := by
    simp only [isGrowPair, TagDomain, h4, ↓reduceIte, decide_eq_true_eq]
    omega
  have hshW : isLocalConjSharing (S := TagDomain) (B0, 10 * k) (B0, 10 * k + 1)
      (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)) = false := by
    simp [isLocalConjSharing, SemTree.ampList, hasCommonElem]
  have hshL : isLocalConjSharing (S := TagDomain) (B0 + B0, 10 * k + 2) (B0, 10 * k + 3)
      (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
      (.atom (B0, 10 * k + 3)) = false := by
    have hdisj : hasCommonElem (SemTree.cat (S := TagDomain) (B0, 10 * k) (B0, 10 * k + 1)
        (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1))).ampList
        (SemTree.atom (S := TagDomain) (B0, 10 * k + 3)).ampList = false := by
      rw [hasCommonElem_eq_false_iff]
      intro w _ hw2
      cases hw2
    simp [isLocalConjSharing, hdisj]
  have hshR : isLocalConjSharing (S := TagDomain) (B0 + B0, 10 * k + 2) (B0, 10 * k + 4)
      (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
      (.atom (B0, 10 * k + 4)) = false := by
    have hdisj : hasCommonElem (SemTree.cat (S := TagDomain) (B0, 10 * k) (B0, 10 * k + 1)
        (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1))).ampList
        (SemTree.atom (S := TagDomain) (B0, 10 * k + 4)).ampList = false := by
      rw [hasCommonElem_eq_false_iff]
      intro w _ hw2
      cases hw2
    simp [isLocalConjSharing, hdisj]
  have hcomTopAmp : hasCommonElem
      (SemTree.cat (S := TagDomain) (B0 + B0, 10 * k + 2) (B0, 10 * k + 3)
        (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
        (.atom (B0, 10 * k + 3))).ampList
      (SemTree.cat (S := TagDomain) (B0 + B0, 10 * k + 2) (B0, 10 * k + 4)
        (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
        (.atom (B0, 10 * k + 4))).ampList = true := by
    rw [hasCommonElem_eq_true_iff]
    refine ⟨(B0 + B0, 10 * k + 2), ?_, ?_⟩
    · simp only [SemTree.ampList, hampL, hampW, ↓reduceIte, List.append_nil, List.mem_cons]
      right; left
      simp [TagDomain, h1, hm1]
    · simp only [SemTree.ampList, hampR, hampW, ↓reduceIte, List.append_nil, List.mem_cons]
      right; left
      simp [TagDomain, h1, hm1]
  have hshTop : isLocalConjSharing (S := TagDomain) (B0 + B0 + B0, 10 * k + 4) (B0 + B0 + B0, 10 * k + 5)
      (SemTree.cat (B0 + B0, 10 * k + 2) (B0, 10 * k + 3)
        (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
        (.atom (B0, 10 * k + 3)))
      (SemTree.cat (B0 + B0, 10 * k + 2) (B0, 10 * k + 4)
        (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
        (.atom (B0, 10 * k + 4))) = true := by
    simp [isLocalConjSharing, hampTop, h4, hcomTopAmp]
  have hdiaW : isDiamondNode (S := TagDomain) (B0, 10 * k) (B0, 10 * k + 1)
      (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)) = false := by
    have hdisj : hasCommonElem (SemTree.atom (S := TagDomain) (B0, 10 * k)).allVals
        (SemTree.atom (S := TagDomain) (B0, 10 * k + 1)).allVals = false := by
      rw [hasCommonElem_eq_false_iff]
      intro w hw1 hw2
      simp only [SemTree.allVals, List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rw [hw1] at hw2
      exact h1 hw2
    simp [isDiamondNode, hdisj]
  have hdiaL : isDiamondNode (S := TagDomain) (B0 + B0, 10 * k + 2) (B0, 10 * k + 3)
      (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
      (.atom (B0, 10 * k + 3)) = false := by
    have hdisj : hasCommonElem (SemTree.cat (S := TagDomain) (B0, 10 * k) (B0, 10 * k + 1)
        (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1))).allVals
        (SemTree.atom (S := TagDomain) (B0, 10 * k + 3)).allVals = false := by
      rw [hasCommonElem_eq_false_iff]
      intro w hw1 hw2
      simp only [SemTree.allVals, TagDomain, h1, hm1, ↓reduceIte, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl <;> (have h := congrArg Prod.snd hw2; dsimp only at h; omega)
    simp [isDiamondNode, hdisj]
  have hdiaR : isDiamondNode (S := TagDomain) (B0 + B0, 10 * k + 2) (B0, 10 * k + 4)
      (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
      (.atom (B0, 10 * k + 4)) = false := by
    have hdisj : hasCommonElem (SemTree.cat (S := TagDomain) (B0, 10 * k) (B0, 10 * k + 1)
        (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1))).allVals
        (SemTree.atom (S := TagDomain) (B0, 10 * k + 4)).allVals = false := by
      rw [hasCommonElem_eq_false_iff]
      intro w hw1 hw2
      simp only [SemTree.allVals, TagDomain, h1, hm1, ↓reduceIte, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl <;> (have h := congrArg Prod.snd hw2; dsimp only at h; omega)
    simp [isDiamondNode, hdisj]
  have hcomTopAll : hasCommonElem
      (SemTree.cat (S := TagDomain) (B0 + B0, 10 * k + 2) (B0, 10 * k + 3)
        (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
        (.atom (B0, 10 * k + 3))).allVals
      (SemTree.cat (S := TagDomain) (B0 + B0, 10 * k + 2) (B0, 10 * k + 4)
        (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
        (.atom (B0, 10 * k + 4))).allVals = true := by
    rw [hasCommonElem_eq_true_iff]
    refine ⟨(B0, 10 * k), ?_, ?_⟩
    · simp [SemTree.allVals]
    · simp [SemTree.allVals]
  have hdiaTop : isDiamondNode (S := TagDomain) (B0 + B0 + B0, 10 * k + 4) (B0 + B0 + B0, 10 * k + 5)
      (SemTree.cat (B0 + B0, 10 * k + 2) (B0, 10 * k + 3)
        (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
        (.atom (B0, 10 * k + 3)))
      (SemTree.cat (B0 + B0, 10 * k + 2) (B0, 10 * k + 4)
        (SemTree.cat (B0, 10 * k) (B0, 10 * k + 1) (.atom (B0, 10 * k)) (.atom (B0, 10 * k + 1)))
        (.atom (B0, 10 * k + 4))) = true := by
    simp [isDiamondNode, hgrowTop, hcomTopAll]
  refine ⟨?_, ?_, ?_⟩
  · simp [SemTree.conjSharingCount, hshTop, hshL, hshR, hshW]
  · simp [SemTree.conjSharingDepth, hshTop, hshL, hshR, hshW]
  · simp [SemTree.diamondDepth, hdiaTop, hdiaL, hdiaR, hdiaW]

/-- `m + 1` parallel non-nested conjugate-sharing diamonds `D_0, D_1, ..., D_m` combined
    sequentially with disjoint tag namespaces! -/
def parallelConjDiamonds (B0 : Nat) : Nat → SemTree TagDomain
  | 0 => singleConjDiamond B0 0
  | m + 1 =>
    let prev := parallelConjDiamonds B0 m
    let cur := singleConjDiamond B0 (m + 1)
    SemTree.cat prev.val cur.val prev cur

theorem parallelConjDiamonds_val (B0 : Nat) :
    ∀ m, (parallelConjDiamonds B0 m).val = (6 * (m + 1) * B0, 10 * m + 6 + (if m = 0 then 0 else 1)) := by
  intro m
  induction m with
  | zero =>
    simp [parallelConjDiamonds, singleConjDiamond_val]
  | succ m ih =>
    change TagDomain.comp (parallelConjDiamonds B0 m).val (singleConjDiamond B0 (m + 1)).val = _
    rw [ih, singleConjDiamond_val]
    dsimp only [TagDomain]
    have hne : ((6 * (m + 1) * B0, 10 * m + 6 + if m = 0 then 0 else 1) : Nat × Nat) ≠
        (6 * B0, 10 * (m + 1) + 6) := by
      intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; split at h2 <;> omega
    simp only [hne, ↓reduceIte]
    have h1 : 6 * (m + 1) * B0 + 6 * B0 = 6 * (m + 1 + 1) * B0 := by
      have : 6 * (m + 1 + 1) = 6 * (m + 1) + 6 := by omega
      rw [this, Nat.add_mul]
    have h2 : max (10 * m + 6 + if m = 0 then 0 else 1) (10 * (m + 1) + 6) + 1 =
        10 * (m + 1) + 6 + 1 := by
      split <;> omega
    have hne0 : (if m + 1 = 0 then 0 else 1) = 1 := by simp
    rw [h1, h2, hne0]

theorem parallelConjDiamonds_tags_le (B0 : Nat) :
    ∀ m g, g ∈ (parallelConjDiamonds B0 m).allVals → g.2 ≤ 10 * m + 7 := by
  intro m
  induction m with
  | zero =>
    intro g hg
    have h := singleConjDiamond_tags_range B0 0 g hg
    omega
  | succ m ih =>
    intro g hg
    simp only [parallelConjDiamonds, SemTree.allVals, List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | hprev | hcur
    · have hv : TagDomain.comp (parallelConjDiamonds B0 m).val (singleConjDiamond B0 (m + 1)).val =
          (6 * (m + 1 + 1) * B0, 10 * (m + 1) + 6 + (if m + 1 = 0 then 0 else 1)) :=
        parallelConjDiamonds_val B0 (m + 1)
      rw [hv]
      dsimp only
      split <;> omega
    · have h := ih g hprev
      omega
    · have h := singleConjDiamond_tags_range B0 (m + 1) g hcur
      omega

theorem parallelConjDiamonds_semConsistent (B0 : Nat) :
    ∀ m, (parallelConjDiamonds B0 m).SemConsistent := by
  intro m
  induction m with
  | zero => exact singleConjDiamond_semConsistent B0 0
  | succ m ih => exact ⟨rfl, rfl, ih, singleConjDiamond_semConsistent B0 (m + 1)⟩

/-- **Non-Vacuity & Separation Witness 2**:
    `m + 1` parallel conjugate-sharing diamonds in `TagDomain` (which satisfies `NoFFSelfSquaring`!)
    achieve:
      - total `conjSharingCount = m + 1` (unbounded `Ω(m)` total `ConjSh`!),
      - nesting depth `conjSharingDepth = 1` (constant `d_conj = 1`!),
      - `diamondDepth = 1` (constant!),
      - linear piece count `P = 6 * (m + 1) * B0 + 1 = O(m · B0)` (NO exponential blowup!). -/
theorem witness_parallel_conjDiamonds_linear (B0 : Nat) (hB : 1 ≤ B0) :
    ∀ m,
      (parallelConjDiamonds B0 m).SemConsistent ∧
      (parallelConjDiamonds B0 m).conjSharingCount = m + 1 ∧
      (parallelConjDiamonds B0 m).conjSharingDepth = 1 ∧
      (parallelConjDiamonds B0 m).diamondDepth = 1 ∧
      TagDomain.P (parallelConjDiamonds B0 m).val = 6 * (m + 1) * B0 + 1 := by
  intro m
  induction m with
  | zero =>
    have hm := singleConjDiamond_metrics B0 0 hB
    refine ⟨singleConjDiamond_semConsistent B0 0, hm.1, hm.2.1, hm.2.2, ?_⟩
    simp [parallelConjDiamonds, TagDomain, singleConjDiamond_val]
  | succ m ih =>
    rcases ih with ⟨hcons, hcnt, hcd, hdd, _⟩
    have hm := singleConjDiamond_metrics B0 (m + 1) hB
    have hdisjAll : hasCommonElem (parallelConjDiamonds B0 m).allVals
        (singleConjDiamond B0 (m + 1)).allVals = false := by
      rw [hasCommonElem_eq_false_iff]
      intro w hw1 hw2
      have h1 := parallelConjDiamonds_tags_le B0 m w hw1
      have h2 := singleConjDiamond_tags_range B0 (m + 1) w hw2
      omega
    have hdisjAmp : hasCommonElem (parallelConjDiamonds B0 m).ampList
        (singleConjDiamond B0 (m + 1)).ampList = false := by
      rw [hasCommonElem_eq_false_iff]
      intro w hw1 hw2
      have h1 := parallelConjDiamonds_tags_le B0 m w (singleConjDiamond_amp_subset_allVals _ w hw1)
      have h2 := singleConjDiamond_tags_range B0 (m + 1) w (singleConjDiamond_amp_subset_allVals _ w hw2)
      omega
    have hshF : isLocalConjSharing (parallelConjDiamonds B0 m).val (singleConjDiamond B0 (m + 1)).val
        (parallelConjDiamonds B0 m) (singleConjDiamond B0 (m + 1)) = false := by
      simp [isLocalConjSharing, hdisjAmp]
    have hdiaF : isDiamondNode (parallelConjDiamonds B0 m).val (singleConjDiamond B0 (m + 1)).val
        (parallelConjDiamonds B0 m) (singleConjDiamond B0 (m + 1)) = false := by
      simp [isDiamondNode, hdisjAll]
    refine ⟨⟨rfl, rfl, hcons, singleConjDiamond_semConsistent B0 (m + 1)⟩, ?_, ?_, ?_, ?_⟩
    · simp only [parallelConjDiamonds, SemTree.conjSharingCount, hshF, Bool.false_eq_true, ↓reduceIte]
      rw [hcnt, hm.1]
    · simp only [parallelConjDiamonds, SemTree.conjSharingDepth, hshF, Bool.false_eq_true, ↓reduceIte]
      rw [hcd, hm.2.1]
      rfl
    · simp only [parallelConjDiamonds, SemTree.diamondDepth, hdiaF, Bool.false_eq_true, ↓reduceIte]
      rw [hdd, hm.2.2]
      rfl
    · have hv := parallelConjDiamonds_val B0 (m + 1)
      simp [TagDomain, hv]

/-! ## Part 6: Track 44D Master Theorem -/

/-- **Track 44D Master Theorem (`track44d_semantic_diamond_depth_hierarchy_master`)**:
    Packages all 4 pillars:
      1. Unconditional subadditivity of `B` and `P` on concrete `PAHomeo` (`B(g1 ∘ g2) ≤ B(g1) + B(g2)`)
         and zero-sharing tree linearity (`B(eval t) ≤ sumLeafB t`),
      2. Exact Bounded-`ConjSh`-Depth Theorem (`SqFF = 0 ∧ d_conj ≤ K ⇒ SemStCAS ≤ K + log₂(|V_ff|+1) ⇒ DetQuasiPolyRAM`,
         and even `d_conj ≤ C · log₂(n+1) ⇒ SemStCAS = O(log n) ⇒ DetQuasiPolyRAM`),
      3. Complete Semantic Diamond-Depth Hierarchy (`P ≤ 2^d · |V| · B0`):
         - `d ≤ K = O(1)` ⇒ LINEAR `P_max ≤ 2^K · n · B0` (`DetPolyRAM`),
         - `d ≤ C · log₂(n+1)` ⇒ POLYNOMIAL `P_max ≤ (n+1)^(C+1) · B0` (`DetPolyRAM`),
         - `d ≤ C · (log₂(n+1))²` ⇒ QUASIPOLYNOMIAL `P_max` (`DetQuasiPolyRAM`),
      4. Explicit non-vacuity & tightness witnesses (exponential `2^d · B0` nested diamonds
         vs. linear `6(m+1)B0 + 1` parallel `ConjSh = m+1` diamonds with `d_conj = 1` under `NoFFSelfSquaring`). -/
theorem track44d_semantic_diamond_depth_hierarchy_master :
    (∀ (K : OrderedField) (g1 g2 : PAHomeo K), (PAHomeo.comp g1 g2).B ≤ g1.B + g2.B) ∧
    (∀ (K : OrderedField) (t : PAExprTree K), t.eval.B ≤ t.sumLeafB) ∧
    (∀ (S : SemDomain) (_ : NoFFSelfSquaring S) (D : RopeDAG S) (B0 C : Nat)
        (W : QuotientWitness D B0),
      (∀ i : Fin D.n, (W.deriv i).conjSharingDepth ≤ C * log2Nat (D.n + 1)) →
      SemStCAS_le D ((C + 1) * log2Nat (D.n + 1)) ∧
      ∀ i : Fin D.n,
        S.P (sem D i) ≤ B0 * 2 ^ ((log2Nat (D.n + 2) + 1) * ((C + 1) * log2Nat (D.n + 1)))) ∧
    (∀ (S : SemDomain) (D : RopeDAG S) (B0 K : Nat) (W : QuotientWitness D B0),
      (∀ i : Fin D.n, (W.deriv i).diamondDepth ≤ K) →
      ∀ i : Fin D.n, S.P (sem D i) ≤ 2 ^ K * D.n * B0) ∧
    (∀ (S : SemDomain) (D : RopeDAG S) (B0 C : Nat) (W : QuotientWitness D B0),
      (∀ i : Fin D.n, (W.deriv i).diamondDepth ≤ C * log2Nat (D.n + 1)) →
      ∀ i : Fin D.n, S.P (sem D i) ≤ (D.n + 1) ^ (C + 1) * B0) ∧
    (∀ (S : SemDomain) (D : RopeDAG S) (B0 C : Nat) (W : QuotientWitness D B0),
      (∀ i : Fin D.n, (W.deriv i).diamondDepth ≤ C * (log2Nat (D.n + 1)) ^ 2) →
      ∀ i : Fin D.n, S.P (sem D i) ≤ 2 ^ (C * (log2Nat (D.n + 1)) ^ 2) * D.n * B0) ∧
    (∀ (B0 d : Nat), 1 ≤ B0 →
      (nestedDiamondTree B0 d).diamondDepth = d ∧
      AddDomain.P (nestedDiamondTree B0 d).val = 2 ^ d * B0 + 1) ∧
    (NoFFSelfSquaring TagDomain ∧
      ∀ (B0 m : Nat), 1 ≤ B0 →
        (parallelConjDiamonds B0 m).conjSharingCount = m + 1 ∧
        (parallelConjDiamonds B0 m).conjSharingDepth = 1 ∧
        (parallelConjDiamonds B0 m).diamondDepth = 1 ∧
        TagDomain.P (parallelConjDiamonds B0 m).val = 6 * (m + 1) * B0 + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ g1 g2 => theorem_PAHomeo_B_subadd g1 g2
  · exact fun _ t => theorem_tree_B_le_sum_leaves t
  · exact fun _ hno D B0 C W hC => theorem_log_conjShDepth_detQuasiPolyRAM hno D B0 C W hC
  · exact fun _ D B0 K W hK => theorem_diamondDepth_const_linear_detPolyRAM D B0 K W hK
  · exact fun _ D B0 C W hC => theorem_diamondDepth_log_detPolyRAM D B0 C W hC
  · exact fun _ D B0 C W hC => theorem_diamondDepth_polylog_detQuasiPolyRAM D B0 C W hC
  · intro B0 d hB
    have hw := witness_nested_diamonds_tight B0 d hB
    exact ⟨hw.2.2.1, hw.2.2.2⟩
  · refine ⟨tagDomain_noFFSelfSquaring, fun B0 m hB => ?_⟩
    have hw := witness_parallel_conjDiamonds_linear B0 hB m
    exact ⟨hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩

end S8S10.SemanticDiamondDepthHierarchy
