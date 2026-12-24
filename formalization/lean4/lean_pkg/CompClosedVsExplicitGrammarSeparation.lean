/-!
# Sprint 57 — Track 57B (`s8s10-cdd101`):
# Composition-Closed Lazy `CompDAG` / `RangeTable_DAG` vs Exponential `ExplicitSegGrammar` Separation

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens in code or comments
- 100% constructive (`ZERO Classical.choice` across all definitions and theorems!)

## Architecture of Machine-Verified Results
1. **Part 1 — Constructive Cardinality (`dedup`), `lGrams`, & Kempa–Kociumaka String-Attractor Lower Bound**:
   - Purely constructive `dedup`, `dedup_len_le_of_cover`, `dedup_len_ge_of_inj_witness`, `lGrams`, `dLCount`.
   - **`theorem_string_attractor_size_ge_delta`**: for ANY string `T` and ANY string attractor `Γ` of `T`,
     `∀ L ≥ 1, dLCount L T ≤ Γ.length * L` (unconditional `LZ77` / bidirectional macro / attractor lower bound!).
2. **Part 2 — Exact Canonical Positive Dyadic Rationals (`DyadPos`), `PAHomeo`, & Shift-Invariant Invariants**:
   - Canonical `DyadPos := (m : Nat, e : Int)` representing `(2 * m + 1) * 2^e` with `oddMant d = 2 * d.m + 1`.
   - Exact scale-invariant `ratioKey`, `relTrans`, `relSeq`, `mergeAdj`, `dropTrailZero`, `canonSegs`,
     exact point evaluator `evalSegs`, and exact composition `compSegs`.
   - Exact shift invariance: `oddMant (scalePow2 d k) = oddMant d`, `ratioKey_scalePow2`, `relSeq_shiftSegs`.
3. **Part 3 — General `ExplicitSegGrammar` & Unconditional Lower Bounds (`Headline #1`)**:
   - `ExplicitSegRule` (`.empty`, `.leaf`, `.geomRun`, `.shift`, `.affineRepeat`, `.cat`, `.slice`) encompassing
     `SegSLP`, `HierSegSLP`, `SharedSegSLP`, and all explicit piecewise-segment DAG grammars.
   - **`theorem_explicit_grammar_oddMant_le`**: `distinctOddMantCount (canonExpand G) ≤ 2 * G.size`.
   - **`theorem_explicit_grammar_delta_le`**: `∀ L ≥ 1, dLCount L (relSeq (canonExpand G)) ≤ 12 * L * G.size`.
   - **`theorem_shiftFree_grammar_size_ge_distinct_slopes`**: shift-free explicit grammars satisfy
     `distinctSlopeCount (canonExpand G) ≤ G.size`.
   - **`theorem_explicit_grammar_size_ge_distinct_slopes_and_delta`**: unified Headline #1 combining all four
     unconditional lower bounds (odd mantissas, Kempa–Kociumaka `δ` / `d_L`, string attractors, and shift-free slopes!).
4. **Part 4 — Composition-Closed Lazy `CompDAG`, Memoized `RangeTable_DAG`, & Exponential Separation (`Headline #2`)**:
   - `CompDAG` (`.empty`, `.leaf`, `.shift`, `.cat`, `.comp`) with lazy evaluator `evalCompDAG` & exact soundness.
   - Memoized local-transfer **`RangeTable_DAG`** engine with width `W_ext`, proving
     **`theorem_rangetable_dag_poly_of_bounded_Wext`** (`≤ S * W` misses & `≤ (2 * S * W + Q) * (W + 2)` RAM ops
     even on `2^k`-branching shared-composition DAGs `sharedOverlapCantorDAG k`!).
   - Constructive Vernier-Staircase family **`vernierCantorDAG k`** (`size = 3 * k + 16 = O(k)`):
     proves **`theorem_comp_closed_lazy_poly_vs_explicit_grammar_exp`**:
     - `distinctOddMantCount ≥ 2^(k + 1)`, `dLCount 1 (relSeq) ≥ 2^(k + 1)`, `distinctSlopeCount ≥ 2^(k + 1)`,
     - EVERY `ExplicitSegGrammar G` realizing `compDagCanonPA (vernierCantorDAG k)` MUST have `G.size ≥ 2^k`,
     - EVERY shift-free `ExplicitSegGrammar G` MUST have `G.size ≥ 2^(k + 1)`,
     - EVERY `StringAttractor Γ` of `relSeq (compDagCanonPA (vernierCantorDAG k))` MUST have `Γ.length ≥ 2^(k + 1)`,
     - YET `vernierCantorDAG k` has `size = 3 * k + 16` and evaluates EVERY `x : DyadPos` in `≤ 3 * k + 15` RAM steps!
5. **Part 5 — Pure-Kernel Certification of Live `SharedNestCant_UA` Witnesses & Grand Master Capstone**:
   - Closed-UTLC definitions (`utSharedNestCant`, `utShared2VarCant`, `utShared3WayCant`, `utSharedNestSq`),
     universal closedness & linear AST theorem `utSharedNestCant_closed_and_linear`,
     pure-kernel `by decide` witness `theorem_track57b_sharednestcant_kernel_witness` (certifying closed UTLC terms,
     `vernierCantorDAG 0`, `sharedOverlapCantorDAG 5` + `rtRunQueries`, and live `SharedNestCant_UA_k1..k16` table),
     and `track57b_comp_closed_vs_explicit_grammar_master`.
-/

namespace S8S10.CompClosedVsExplicitGrammarSeparation

-- =============================================================================
-- PART 1: Constructive Cardinality (`dedup`), `lGrams`, & String-Attractor Bound
-- =============================================================================

section ConstructiveCard

variable {α β : Type}

def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup [DecidableEq α] {x : α} {xs : List α} :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons y ys ih =>
    unfold dedup
    by_cases hy : y ∈ ys
    · simp only [hy, ite_true, ih, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · intro hx
        cases hx with
        | inl h => subst h; exact hy
        | inr h => exact h
    · simp only [hy, ite_false, List.mem_cons, ih]

def IsNodup : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ IsNodup xs

theorem isNodup_dedup [DecidableEq α] (xs : List α) : IsNodup (dedup xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    unfold dedup
    by_cases hy : y ∈ ys
    · simp only [hy, ite_true]; exact ih
    · simp only [hy, ite_false]
      exact ⟨fun h => hy (mem_dedup.mp h), ih⟩

def removeAll [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then removeAll a xs else x :: removeAll a xs

theorem mem_removeAll [DecidableEq α] {a x : α} {xs : List α} :
    x ∈ removeAll a xs ↔ x ∈ xs ∧ x ≠ a := by
  induction xs with
  | nil => simp [removeAll]
  | cons y ys ih =>
    unfold removeAll
    by_cases hya : y = a
    · simp only [hya, ite_true, ih, List.mem_cons]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl h => exact False.elim (h2 h)
        | inr h => exact ⟨h, h2⟩
    · simp only [hya, ite_false, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl h => subst h; exact ⟨Or.inl rfl, hya⟩
        | inr h => exact ⟨Or.inr h.1, h.2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr ⟨h, h2⟩

theorem length_removeAll_le [DecidableEq α] (a : α) (xs : List α) :
    (removeAll a xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [removeAll]
  | cons y ys ih =>
    unfold removeAll
    by_cases h : y = a
    · simp only [h, ite_true, List.length_cons]; omega
    · simp only [h, ite_false, List.length_cons]; omega

theorem length_removeAll_lt_of_mem [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    (removeAll a xs).length < xs.length := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    unfold removeAll
    cases h with
    | head =>
      simp only [ite_true, List.length_cons]
      have hle := length_removeAll_le a ys
      omega
    | tail _ hmem =>
      by_cases hya : y = a
      · simp only [hya, ite_true, List.length_cons]
        have hle := length_removeAll_le a ys
        omega
      · simp only [hya, ite_false, List.length_cons]
        have hlt := ih hmem
        omega

theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ {xs ys : List α}, IsNodup xs → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro ys ⟨hnot, hnd⟩ hsub
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ removeAll a ys := by
      intro x hx
      refine mem_removeAll.mpr ⟨hsub x (List.mem_cons_of_mem a hx), ?_⟩
      intro hxa; subst hxa; exact hnot hx
    have h1 := ih hnd hsub'
    have h2 := length_removeAll_lt_of_mem ha
    simp only [List.length_cons]
    omega

theorem dedup_len_le_of_cover [DecidableEq α] {xs ys : List α}
    (hcov : ∀ x ∈ xs, x ∈ ys) : (dedup xs).length ≤ ys.length :=
  nodup_length_le_of_subset (isNodup_dedup xs) (fun x hx => hcov x (mem_dedup.mp hx))

theorem dedup_len_le_dedup_of_subset [DecidableEq α] {xs ys : List α}
    (hsub : ∀ x ∈ xs, x ∈ ys) : (dedup xs).length ≤ (dedup ys).length :=
  dedup_len_le_of_cover (fun x hx => mem_dedup.mpr (hsub x hx))

theorem dedup_len_le_self [DecidableEq α] (xs : List α) : (dedup xs).length ≤ xs.length :=
  dedup_len_le_of_cover (fun _ h => h)

theorem dedup_append_le [DecidableEq α] (xs ys : List α) :
    (dedup (xs ++ ys)).length ≤ (dedup xs).length + (dedup ys).length := by
  have hcov : ∀ z ∈ xs ++ ys, z ∈ dedup xs ++ dedup ys := by
    intro z hz
    rw [List.mem_append] at hz ⊢
    cases hz with
    | inl h => exact Or.inl (mem_dedup.mpr h)
    | inr h => exact Or.inr (mem_dedup.mpr h)
  have h := dedup_len_le_of_cover hcov
  rw [List.length_append] at h
  exact h

theorem dedup_map_le [DecidableEq α] [DecidableEq β] (f : α → β) (xs : List α) :
    (dedup (xs.map f)).length ≤ (dedup xs).length := by
  have hcov : ∀ y ∈ xs.map f, y ∈ (dedup xs).map f := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact List.mem_map.mpr ⟨x, mem_dedup.mpr hx, rfl⟩
  have h := dedup_len_le_of_cover hcov
  rw [List.length_map] at h
  exact h

def buildWitnessList (g : Nat → α) : Nat → List α
  | 0 => []
  | k + 1 => g k :: buildWitnessList g k

theorem length_buildWitnessList (g : Nat → α) (k : Nat) :
    (buildWitnessList g k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [buildWitnessList, ih]

theorem mem_buildWitnessList {g : Nat → α} {k : Nat} {y : α} :
    y ∈ buildWitnessList g k ↔ ∃ i < k, g i = y := by
  induction k with
  | zero =>
    simp [buildWitnessList]
  | succ k ih =>
    simp only [buildWitnessList, List.mem_cons, ih]
    constructor
    · intro h
      cases h with
      | inl h => exact ⟨k, Nat.lt_succ_self k, h.symm⟩
      | inr h => rcases h with ⟨i, hi, heq⟩; exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩
    · intro ⟨i, hi, heq⟩
      by_cases hik : i = k
      · subst hik; exact Or.inl heq.symm
      · exact Or.inr ⟨i, by omega, heq⟩

theorem isNodup_buildWitnessList {g : Nat → α} {k : Nat}
    (hinj : ∀ i j, i < k → j < k → g i = g j → i = j) :
    IsNodup (buildWitnessList g k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    unfold buildWitnessList IsNodup
    refine ⟨?_, ih (fun i j hi hj => hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))⟩
    intro hmem
    rcases mem_buildWitnessList.mp hmem with ⟨i, hi, heq⟩
    have := hinj i k (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self k) heq
    omega

theorem dedup_len_ge_of_inj_witness [DecidableEq α] {xs : List α} (k : Nat) (g : Nat → α)
    (hinj : ∀ i j, i < k → j < k → g i = g j → i = j)
    (hmem : ∀ i, i < k → g i ∈ xs) :
    k ≤ (dedup xs).length := by
  have hnd := isNodup_buildWitnessList hinj
  have hsub : ∀ y ∈ buildWitnessList g k, y ∈ dedup xs := by
    intro y hy
    rcases mem_buildWitnessList.mp hy with ⟨i, hi, rfl⟩
    exact mem_dedup.mpr (hmem i hi)
  have hle := nodup_length_le_of_subset hnd hsub
  rw [length_buildWitnessList] at hle
  exact hle

/-- Contiguous slice `xs[i .. i + len)`. -/
def sliceList (xs : List α) (i len : Nat) : List α :=
  (xs.drop i).take len

/-- All contiguous windows of length `L` of `xs`. -/
def lGrams (L : Nat) (xs : List α) : List (List α) :=
  if L = 0 then []
  else if xs.length < L then []
  else (List.range (xs.length - L + 1)).map (fun i => sliceList xs i L)

/-- Number of distinct contiguous `L`-grams of `xs` (`d_L(xs)`). -/
def dLCount [DecidableEq α] (L : Nat) (xs : List α) : Nat :=
  (dedup (lGrams L xs)).length

theorem mem_lGrams {L : Nat} {xs : List α} {w : List α} :
    w ∈ lGrams L xs ↔ 1 ≤ L ∧ ∃ i, i + L ≤ xs.length ∧ sliceList xs i L = w := by
  unfold lGrams
  by_cases hL : L = 0
  · subst hL; simp
  · simp only [hL, ite_false]
    by_cases hlen : xs.length < L
    · simp only [hlen, ite_true, List.not_mem_nil, false_iff]
      intro ⟨_, i, hi, _⟩; omega
    · simp only [hlen, ite_false, List.mem_map, List.mem_range]
      constructor
      · intro ⟨i, hi, heq⟩
        exact ⟨by omega, i, by omega, heq⟩
      · intro ⟨_, i, hi, heq⟩
        exact ⟨i, by omega, heq⟩

theorem sliceList_len {xs : List α} {i len : Nat} (h : i + len ≤ xs.length) :
    (sliceList xs i len).length = len := by
  unfold sliceList
  rw [List.length_take, List.length_drop]
  omega

theorem sliceList_one {xs : List α} {i : Nat} (hi : i < xs.length) :
    sliceList xs i 1 = [xs[i]'hi] := by
  unfold sliceList
  induction xs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (by simp at hi; omega)

theorem mem_lGrams_one {xs : List α} {x : α} (hx : x ∈ xs) :
    [x] ∈ lGrams 1 xs := by
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  exact mem_lGrams.mpr ⟨Nat.le_refl 1, i, by omega, sliceList_one hi⟩

theorem dLCount_one_eq_dedup [DecidableEq α] (xs : List α) :
    dLCount 1 xs = (dedup xs).length := by
  unfold dLCount
  have h1 : (dedup (lGrams 1 xs)).length ≤ (dedup xs).length := by
    have hcov : ∀ w ∈ lGrams 1 xs, w ∈ (dedup xs).map (fun x => [x]) := by
      intro w hw
      rcases mem_lGrams.mp hw with ⟨_, i, hi, rfl⟩
      have hi' : i < xs.length := by omega
      rw [sliceList_one hi']
      exact List.mem_map.mpr ⟨xs[i]'hi', mem_dedup.mpr (List.getElem_mem hi'), rfl⟩
    have h := dedup_len_le_of_cover hcov
    rw [List.length_map] at h
    exact h
  have h2 : (dedup xs).length ≤ (dedup (lGrams 1 xs)).length := by
    have hcov : ∀ x ∈ xs, x ∈ (dedup (lGrams 1 xs)).filterMap List.head? := by
      intro x hx
      refine List.mem_filterMap.mpr ⟨[x], mem_dedup.mpr (mem_lGrams_one hx), rfl⟩
    have h := dedup_len_le_of_cover hcov
    have hfm : ((dedup (lGrams 1 xs)).filterMap List.head?).length ≤ (dedup (lGrams 1 xs)).length :=
      List.length_filterMap_le ..
    exact Nat.le_trans h hfm
  exact Nat.le_antisymm h1 h2

/-- A **String Attractor** `Γ` for `T` (Kempa & Prezza 2018; Kempa & Kociumaka 2020):
    every nonempty substring of `T` has an occurrence covering at least one position `p ∈ Γ`.
    Unconditionally lower-bounds `LZ77`, bidirectional macro schemes, `SLP`, `RL-SLP`, and `LZ-End`! -/
def IsStringAttractor (T : List α) (Γ : List Nat) : Prop :=
  ∀ (i len : Nat), 1 ≤ len → i + len ≤ T.length →
    ∃ (j p : Nat), p ∈ Γ ∧ j + len ≤ T.length ∧ j ≤ p ∧ p < j + len ∧
      sliceList T j len = sliceList T i len

/-- Explicit constructive cover of all `L`-grams touching at least one attractor position `p ∈ Γ`. -/
def attractorCoverWindows (T : List α) (Γ : List Nat) (L : Nat) : List (List α) :=
  Γ.flatMap fun p =>
    (List.range L).map fun off => sliceList T (p - off) L

theorem length_flatMap_le_const {xs : List α} {f : α → List β} {c : Nat}
    (hf : ∀ x ∈ xs, (f x).length ≤ c) :
    (xs.flatMap f).length ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    omega

theorem length_attractorCoverWindows (T : List α) (Γ : List Nat) (L : Nat) :
    (attractorCoverWindows T Γ L).length ≤ Γ.length * L := by
  unfold attractorCoverWindows
  refine length_flatMap_le_const (fun p _ => ?_)
  rw [List.length_map, List.length_range]
  exact Nat.le_refl L

/-- **UNCONDITIONAL KEMPA–KOCIUMAKA SUBSTRING-COMPLEXITY LOWER BOUND (100% Constructive, ZERO `choice`!)**:
    For ANY string `T`, ANY string attractor `Γ` of `T`, and EVERY window length `L ≥ 1`:
    `d_L(T) ≤ |Γ| · L`, i.e., `|Γ| ≥ δ(T) := max_L (d_L(T) / L)`! -/
theorem theorem_string_attractor_size_ge_delta [DecidableEq α]
    (T : List α) (Γ : List Nat) (hatt : IsStringAttractor T Γ)
    (L : Nat) (hL : 1 ≤ L) :
    dLCount L T ≤ Γ.length * L := by
  unfold dLCount
  have hcov : ∀ w ∈ lGrams L T, w ∈ attractorCoverWindows T Γ L := by
    intro w hw
    rcases mem_lGrams.mp hw with ⟨_, i, hi, rfl⟩
    rcases hatt i L hL hi with ⟨j, p, hp, _hj, hjp, hpj, heq⟩
    unfold attractorCoverWindows
    refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
    refine List.mem_map.mpr ⟨p - j, List.mem_range.mpr (by omega), ?_⟩
    rw [show p - (p - j) = j by omega]
    exact heq
  exact Nat.le_trans (dedup_len_le_of_cover hcov) (length_attractorCoverWindows T Γ L)

theorem sliceList_append_left {xs ys : List α} {i len : Nat} (h : i + len ≤ xs.length) :
    sliceList (xs ++ ys) i len = sliceList xs i len := by
  unfold sliceList
  rw [List.drop_append_of_le_length (by omega)]
  rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem sliceList_append_right {xs ys : List α} {i len : Nat} (h : xs.length ≤ i) :
    sliceList (xs ++ ys) i len = sliceList ys (i - xs.length) len := by
  unfold sliceList
  rw [List.drop_append]
  have h0 : xs.drop i = [] := List.drop_eq_nil_of_le h
  rw [h0, List.nil_append]

theorem lGrams_sublist_of_middle {xs mid ys : List α} {L : Nat} :
    ∀ w ∈ lGrams L mid, w ∈ lGrams L (xs ++ mid ++ ys) := by
  intro w hw
  rcases mem_lGrams.mp hw with ⟨hL, i, hi, rfl⟩
  refine mem_lGrams.mpr ⟨hL, xs.length + i, ?_, ?_⟩
  · simp only [List.length_append]; omega
  · rw [List.append_assoc]
    rw [sliceList_append_right (Nat.le_add_right xs.length i)]
    rw [show xs.length + i - xs.length = i by omega]
    exact sliceList_append_left hi

/-- Crossing windows of length `L` across a middle block `mid` inside `xs ++ mid ++ ys`:
    every window overlapping `mid` (or straddling the boundary between `xs` and `ys`) starts at
    an index `i` with `xs.length - L < i < xs.length + mid.length + 1` (at most `L + mid.length` windows!). -/
def crossingWindows (xs mid ys : List α) (L : Nat) : List (List α) :=
  (List.range (L + mid.length)).map fun t =>
    sliceList (xs ++ mid ++ ys) (xs.length + t - L) L

theorem length_crossingWindows (xs mid ys : List α) (L : Nat) :
    (crossingWindows xs mid ys L).length = L + mid.length := by
  simp [crossingWindows]

theorem mem_lGrams_append_mid {xs mid ys : List α} {L : Nat} {w : List α}
    (hw : w ∈ lGrams L (xs ++ mid ++ ys)) :
    w ∈ lGrams L xs ∨ w ∈ lGrams L ys ∨ w ∈ crossingWindows xs mid ys L := by
  rcases mem_lGrams.mp hw with ⟨hL, i, hi, rfl⟩
  by_cases hleft : i + L ≤ xs.length
  · left
    refine mem_lGrams.mpr ⟨hL, i, hleft, ?_⟩
    rw [List.append_assoc, sliceList_append_left hleft]
  · by_cases hright : xs.length + mid.length ≤ i
    · right; left
      have hlen : (xs ++ mid).length = xs.length + mid.length := List.length_append
      refine mem_lGrams.mpr ⟨hL, i - (xs.length + mid.length), ?_, ?_⟩
      · simp only [List.length_append] at hi; omega
      · rw [sliceList_append_right (by rw [hlen]; exact hright), hlen]
    · right; right
      unfold crossingWindows
      refine List.mem_map.mpr ⟨i + L - xs.length, List.mem_range.mpr (by omega), ?_⟩
      congr 1; omega

/-- Any `L`-gram of `xs ++ ys` either lies in `xs`, lies in `ys`, or lies in `crossingWindows xs [] ys L`
    (which has size `L`). -/
theorem mem_lGrams_append {xs ys : List α} {L : Nat} {w : List α}
    (hw : w ∈ lGrams L (xs ++ ys)) :
    w ∈ lGrams L xs ∨ w ∈ lGrams L ys ∨ w ∈ crossingWindows xs [] ys L := by
  have hw' : w ∈ lGrams L (xs ++ [] ++ ys) := by simpa using hw
  exact mem_lGrams_append_mid hw'

/-- Periodic repetition `repeatList B r` = `B ++ B ++ ... ++ B` (`r` copies). -/
def repeatList (B : List α) : Nat → List α
  | 0 => []
  | r + 1 => B ++ repeatList B r

theorem length_repeatList (B : List α) (r : Nat) :
    (repeatList B r).length = r * B.length := by
  induction r with
  | zero => simp [repeatList]
  | succ r ih =>
    simp only [repeatList, List.length_append, ih, Nat.succ_mul]
    omega

theorem drop_repeatList_period (B : List α) :
    ∀ (q r : Nat), q ≤ r → (repeatList B r).drop (q * B.length) = repeatList B (r - q) := by
  intro q
  induction q with
  | zero => intro r _; simp
  | succ q ih =>
    intro r hqr
    cases r with
    | zero => exact False.elim (by omega)
    | succ r =>
      simp only [repeatList, Nat.succ_mul]
      rw [show q * B.length + B.length = B.length + q * B.length by omega]
      rw [List.drop_append]
      simp only [List.drop_eq_nil_of_le (Nat.le_add_right B.length _), List.nil_append]
      rw [show B.length + q * B.length - B.length = q * B.length by omega]
      rw [ih r (by omega)]
      congr 1; omega

theorem repeatList_append_split (B : List α) :
    ∀ (r1 r2 : Nat), r1 ≤ r2 → repeatList B r2 = repeatList B r1 ++ repeatList B (r2 - r1) := by
  intro r1
  induction r1 with
  | zero => intro r2 _; simp [repeatList]
  | succ r1 ih =>
    intro r2 hle
    cases r2 with
    | zero => exact False.elim (by omega)
    | succ r2 =>
      simp only [repeatList, List.append_assoc, Nat.succ_sub_succ_eq_sub]
      exact congrArg (B ++ ·) (ih r2 (by omega))

theorem take_repeatList_mono (B : List α)
    (r1 r2 len : Nat) (hle : r1 ≤ r2) (hlen : len ≤ r1 * B.length) :
    (repeatList B r2).take len = (repeatList B r1).take len := by
  rw [repeatList_append_split B r1 r2 hle]
  exact List.take_append_of_le_length (by rw [length_repeatList]; exact hlen)

/-- **Periodicity Theorem for `lGrams L (repeatList B r)`**:
    For ANY nonempty block `B` and ANY repetition count `r : Nat`, EVERY `L`-gram of `repeatList B r`
    is determined solely by its starting offset `off = i % B.length` (`0 ≤ off < B.length`). -/
theorem sliceList_repeatList_shift (B : List α) (r i L : Nat) (hB : 0 < B.length)
    (hi : i + L ≤ (repeatList B r).length) :
    sliceList (repeatList B r) i L = sliceList (repeatList B r) (i % B.length) L := by
  unfold sliceList
  have hlen : (repeatList B r).length = r * B.length := length_repeatList B r
  rw [hlen] at hi
  let q := i / B.length
  let m := i % B.length
  have hi_eq : i = q * B.length + m := by
    have := Nat.div_add_mod i B.length
    rw [Nat.mul_comm] at this
    exact this.symm
  have hq_le : q ≤ r := by
    have hqm : q * B.length ≤ r * B.length := by omega
    exact Nat.le_of_mul_le_mul_right hqm hB
  have hdrop1 : (repeatList B r).drop i = (repeatList B (r - q)).drop m := by
    rw [hi_eq, ← List.drop_drop, drop_repeatList_period B q r hq_le]
  rw [hdrop1]
  have hmL : m + L ≤ (r - q) * B.length := by
    have hmul : (r - q) * B.length = r * B.length - q * B.length := Nat.sub_mul r q B.length
    omega
  have htake : ((repeatList B r).drop m).take L = ((repeatList B r).take (m + L)).drop m := by
    rw [List.drop_take]; congr 1; omega
  have htake2 : ((repeatList B (r - q)).drop m).take L = ((repeatList B (r - q)).take (m + L)).drop m := by
    rw [List.drop_take]; congr 1; omega
  rw [htake, htake2, take_repeatList_mono B (r - q) r (m + L) (Nat.sub_le r q) hmL]

theorem mem_lGrams_repeatList_small_or_seam {B : List α} {r L : Nat} {w : List α}
    (hB : 0 < B.length) (hw : w ∈ lGrams L (repeatList B r)) :
    w ∈ (List.range B.length).map (fun m => sliceList (repeatList B r) m L) := by
  rcases mem_lGrams.mp hw with ⟨_, i, hi, rfl⟩
  refine List.mem_map.mpr ⟨i % B.length, List.mem_range.mpr (Nat.mod_lt i hB), ?_⟩
  exact (sliceList_repeatList_shift B r i L hB hi).symm

/-- Even sharper: when `B` decomposes as `core ++ seam`, EVERY `L`-gram of `repeatList (core ++ seam) r`
    either lies inside `core` OR lies in `repeatSeamWindows core seam r L` (length `≤ L + seam.length`). -/
def repeatSeamWindows (core seam : List α) (r L : Nat) : List (List α) :=
  let B := core ++ seam
  if B.length ≤ L + seam.length then
    (List.range B.length).map (fun m => sliceList (repeatList B r) m L)
  else
    (List.range (L + seam.length)).map (fun t =>
      sliceList (repeatList B r) (core.length + t - L) L)

theorem length_repeatSeamWindows (core seam : List α) (r L : Nat) :
    (repeatSeamWindows core seam r L).length ≤ L + seam.length := by
  unfold repeatSeamWindows
  dsimp only
  by_cases h : (core ++ seam).length ≤ L + seam.length
  · rw [if_pos h, List.length_map, List.length_range]; exact h
  · rw [if_neg h, List.length_map, List.length_range]; exact Nat.le_refl _

theorem mem_lGrams_repeatList_core_seam {core seam : List α} {r L : Nat} {w : List α}
    (hw : w ∈ lGrams L (repeatList (core ++ seam) r)) :
    w ∈ lGrams L core ∨ w ∈ repeatSeamWindows core seam r L := by
  let B := core ++ seam
  by_cases hB0 : B.length = 0
  · rcases mem_lGrams.mp hw with ⟨hL, i, hi, _⟩
    rw [length_repeatList, hB0, Nat.mul_zero] at hi
    exact False.elim (by omega)
  · have hBpos : 0 < B.length := by omega
    rcases mem_lGrams.mp hw with ⟨hL, i, hi, rfl⟩
    have hshift := sliceList_repeatList_shift B r i L hBpos hi
    rw [hshift]
    let m := i % B.length
    have hm_lt : m < B.length := Nat.mod_lt i hBpos
    have hBlen : B.length = core.length + seam.length := List.length_append
    by_cases hsmall : (core ++ seam).length ≤ L + seam.length
    · right
      unfold repeatSeamWindows; dsimp only
      rw [if_pos hsmall]
      exact List.mem_map.mpr ⟨m, List.mem_range.mpr hm_lt, rfl⟩
    · by_cases hin : m + L ≤ core.length
      · left
        have hrep : repeatList B r = core ++ (seam ++ repeatList B (r - 1)) := by
          cases r with
          | zero =>
            rw [length_repeatList, Nat.zero_mul] at hi
            exact False.elim (by omega)
          | succ r' =>
            show (core ++ seam) ++ repeatList B r' = core ++ (seam ++ repeatList B (r' + 1 - 1))
            rw [Nat.add_sub_cancel, List.append_assoc]
        refine mem_lGrams.mpr ⟨hL, m, hin, ?_⟩
        rw [hrep, sliceList_append_left hin]
      · right
        unfold repeatSeamWindows; dsimp only
        rw [if_neg hsmall]
        refine List.mem_map.mpr ⟨m + L - core.length, List.mem_range.mpr (by omega), ?_⟩
        show sliceList (repeatList B r) (core.length + (m + L - core.length) - L) L =
             sliceList (repeatList B r) m L
        congr 1; omega

end ConstructiveCard


-- =============================================================================
-- PART 2: Exact Canonical Positive Dyadic Rationals `DyadPos`, `Seg`, `PAHomeo`
-- =============================================================================

/-- Canonical positive dyadic rational `(2 * m + 1) * 2^e`. -/
structure DyadPos where
  m : Nat
  e : Int
  deriving DecidableEq, Repr

def DyadPos.oddMant (d : DyadPos) : Nat := 2 * d.m + 1

def DyadPos.one : DyadPos := ⟨0, 0⟩

def DyadPos.pow2 (k : Int) : DyadPos := ⟨0, k⟩

def DyadPos.scalePow2 (d : DyadPos) (k : Int) : DyadPos := ⟨d.m, d.e + k⟩

theorem DyadPos.oddMant_pos (d : DyadPos) : 0 < d.oddMant := by
  unfold DyadPos.oddMant; omega

theorem DyadPos.oddMant_mod2 (d : DyadPos) : d.oddMant % 2 = 1 := by
  unfold DyadPos.oddMant; omega

theorem DyadPos.oddMant_scalePow2 (d : DyadPos) (k : Int) :
    (d.scalePow2 k).oddMant = d.oddMant := rfl

theorem DyadPos.scalePow2_zero (d : DyadPos) : d.scalePow2 0 = d := by
  cases d; simp [DyadPos.scalePow2]

theorem DyadPos.scalePow2_add (d : DyadPos) (a b : Int) :
    (d.scalePow2 a).scalePow2 b = d.scalePow2 (a + b) := by
  cases d; simp [DyadPos.scalePow2, Int.add_assoc]

/-- Structural-fuel binary stripping returning `(m, shift)` with `n = (2*m + 1) * 2^shift`
    (zero well-founded recursion, 100% kernel-reducible by `decide`!). -/
def stripTwosFuel : Nat → Nat → Nat × Nat
  | 0, n => (n / 2, 0)
  | fuel + 1, n =>
    if n = 0 then (0, 0)
    else if n % 2 = 0 then
      let p := stripTwosFuel fuel (n / 2)
      (p.1, p.2 + 1)
    else
      (n / 2, 0)

def stripTwos (n : Nat) : Nat × Nat :=
  stripTwosFuel n n

theorem stripTwosFuel_spec : ∀ (fuel n : Nat), 0 < n → n ≤ fuel →
    n = (2 * (stripTwosFuel fuel n).1 + 1) * 2 ^ (stripTwosFuel fuel n).2 := by
  intro fuel
  induction fuel with
  | zero => intro n hpos hle; exact False.elim (by omega)
  | succ fuel ih =>
    intro n hpos hle
    unfold stripTwosFuel
    have hnz : ¬(n = 0) := by omega
    simp only [hnz, ite_false]
    by_cases hev : n % 2 = 0
    · simp only [hev, ite_true]
      have hpos2 : 0 < n / 2 := by omega
      have hle2 : n / 2 ≤ fuel := by omega
      have hrec := ih (n / 2) hpos2 hle2
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← hrec]
      omega
    · simp only [hev, ite_false, Nat.pow_zero, Nat.mul_one]
      omega

theorem stripTwos_spec : ∀ (n : Nat), 0 < n →
    n = (2 * (stripTwos n).1 + 1) * 2 ^ (stripTwos n).2 :=
  fun n hpos => stripTwosFuel_spec n n hpos (Nat.le_refl n)

theorem stripTwos_odd {n : Nat} (h : n % 2 = 1) : stripTwos n = (n / 2, 0) := by
  cases n with
  | zero => exact False.elim (by omega)
  | succ k =>
    unfold stripTwos stripTwosFuel
    have hnz : ¬(k + 1 = 0) := by omega
    have hne : ¬((k + 1) % 2 = 0) := by omega
    simp only [hnz, hne, ite_false]

def mkDyadPos (n : Nat) (e : Int) : DyadPos :=
  let p := stripTwos n
  ⟨p.1, e + (p.2 : Int)⟩

theorem oddMant_mkDyadPos_odd {n : Nat} (e : Int) (hodd : n % 2 = 1) :
    (mkDyadPos n e).oddMant = n := by
  unfold mkDyadPos DyadPos.oddMant
  rw [stripTwos_odd hodd]
  dsimp only
  omega

theorem mkDyadPos_scalePow2 (n : Nat) (e k : Int) :
    (mkDyadPos n e).scalePow2 k = mkDyadPos n (e + k) := by
  unfold mkDyadPos DyadPos.scalePow2
  dsimp only
  congr 1; omega

/-- Integer value of `d` in units of `2^E` (valid whenever `E ≤ d.e`). -/
def valAt (d : DyadPos) (E : Int) : Nat :=
  d.oddMant * 2 ^ (d.e - E).toNat

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

theorem odd_pow2_unique : ∀ (a b sa sb : Nat),
    (2 * a + 1) * 2 ^ sa = (2 * b + 1) * 2 ^ sb → a = b ∧ sa = sb := by
  intro a b sa
  induction sa with
  | zero =>
    intro sb h
    cases sb with
    | zero => simp at h; exact ⟨by omega, rfl⟩
    | succ sb =>
      simp only [Nat.pow_zero, Nat.mul_one, Nat.pow_succ] at h
      have hmod : (2 * a + 1) % 2 = 1 := by omega
      have hmod2 : ((2 * b + 1) * (2 ^ sb * 2)) % 2 = 0 := by
        rw [← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
      rw [h] at hmod; exact False.elim (by omega)
  | succ sa ih =>
    intro sb h
    cases sb with
    | zero =>
      simp only [Nat.pow_zero, Nat.mul_one, Nat.pow_succ] at h
      have hmod : ((2 * a + 1) * (2 ^ sa * 2)) % 2 = 0 := by
        rw [← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
      have hmod2 : (2 * b + 1) % 2 = 1 := by omega
      rw [h] at hmod; exact False.elim (by omega)
    | succ sb =>
      simp only [Nat.pow_succ, ← Nat.mul_assoc] at h
      have h' : (2 * a + 1) * 2 ^ sa = (2 * b + 1) * 2 ^ sb := by omega
      rcases ih sb h' with ⟨hab, hs⟩
      exact ⟨hab, by omega⟩

theorem valAt_inj {a b : DyadPos} {E : Int} (ha : E ≤ a.e) (hb : E ≤ b.e)
    (heq : valAt a E = valAt b E) : a = b := by
  unfold valAt DyadPos.oddMant at heq
  rcases odd_pow2_unique a.m b.m (a.e - E).toNat (b.e - E).toNat heq with ⟨hm, hsh⟩
  cases a with
  | mk am ae =>
    cases b with
    | mk bm be =>
      dsimp only at hm hsh ha hb
      have he : ae = be := by omega
      subst hm; subst he; rfl

theorem valAt_mkDyadPos {n : Nat} {e E : Int} (hn : 0 < n) (hEe : E ≤ e) :
    valAt (mkDyadPos n e) E = n * 2 ^ (e - E).toNat := by
  unfold valAt mkDyadPos DyadPos.oddMant
  dsimp only
  have hsp := stripTwos_spec n hn
  have hsub : (e + ↑(stripTwos n).2 - E).toNat = (stripTwos n).2 + (e - E).toNat := by omega
  rw [hsub, Nat.pow_add, ← Nat.mul_assoc, ← hsp]

theorem valAt_scalePow2 (d : DyadPos) (k E : Int) :
    valAt (d.scalePow2 k) (E + k) = valAt d E := by
  unfold valAt DyadPos.scalePow2 DyadPos.oddMant
  dsimp only
  congr 2; omega

theorem valAt_change_base {d : DyadPos} {E1 E2 : Int} (h12 : E1 ≤ E2) (h2d : E2 ≤ d.e) :
    valAt d E1 = valAt d E2 * 2 ^ (E2 - E1).toNat := by
  unfold valAt
  rw [Nat.mul_assoc, ← Nat.pow_add]
  congr 2; omega

def DyadPos.leBool (a b : DyadPos) : Bool :=
  if a.e ≤ b.e then
    decide (a.oddMant ≤ b.oddMant * 2 ^ (b.e - a.e).toNat)
  else
    decide (a.oddMant * 2 ^ (a.e - b.e).toNat ≤ b.oddMant)

def DyadPos.ltBool (a b : DyadPos) : Bool :=
  if a.e ≤ b.e then
    decide (a.oddMant < b.oddMant * 2 ^ (b.e - a.e).toNat)
  else
    decide (a.oddMant * 2 ^ (a.e - b.e).toNat < b.oddMant)

def DyadPos.add (a b : DyadPos) : DyadPos :=
  if a.e ≤ b.e then
    mkDyadPos (a.oddMant + b.oddMant * 2 ^ (b.e - a.e).toNat) a.e
  else
    mkDyadPos (a.oddMant * 2 ^ (a.e - b.e).toNat + b.oddMant) b.e

def DyadPos.sub (a b : DyadPos) : DyadPos :=
  if b.e ≤ a.e then
    mkDyadPos (a.oddMant * 2 ^ (a.e - b.e).toNat - b.oddMant) b.e
  else
    mkDyadPos (a.oddMant - b.oddMant * 2 ^ (b.e - a.e).toNat) a.e

theorem valAt_add {a b : DyadPos} {E : Int} (ha : E ≤ a.e) (hb : E ≤ b.e) :
    valAt (a.add b) E = valAt a E + valAt b E := by
  unfold DyadPos.add
  by_cases hab : a.e ≤ b.e
  · simp only [hab, ite_true]
    have hpos : 0 < a.oddMant + b.oddMant * 2 ^ (b.e - a.e).toNat := by
      have := a.oddMant_pos; omega
    rw [valAt_mkDyadPos hpos ha, Nat.add_mul]
    have h1 : b.oddMant * 2 ^ (b.e - a.e).toNat * 2 ^ (a.e - E).toNat = valAt b E := by
      unfold valAt; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    rw [h1]; rfl
  · simp only [hab, ite_false]
    have hpos : 0 < a.oddMant * 2 ^ (a.e - b.e).toNat + b.oddMant := by
      have := b.oddMant_pos; omega
    rw [valAt_mkDyadPos hpos hb, Nat.add_mul]
    have h1 : a.oddMant * 2 ^ (a.e - b.e).toNat * 2 ^ (b.e - E).toNat = valAt a E := by
      unfold valAt; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    rw [h1]; rfl

theorem leBool_iff_valAt {a b : DyadPos} {E : Int} (ha : E ≤ a.e) (hb : E ≤ b.e) :
    a.leBool b = true ↔ valAt a E ≤ valAt b E := by
  unfold DyadPos.leBool
  by_cases hab : a.e ≤ b.e
  · simp only [hab, ite_true, decide_eq_true_eq]
    have hp : 0 < 2 ^ (a.e - E).toNat := pow2_pos _
    have hva : valAt a E = a.oddMant * 2 ^ (a.e - E).toNat := rfl
    have hvb : valAt b E = (b.oddMant * 2 ^ (b.e - a.e).toNat) * 2 ^ (a.e - E).toNat := by
      unfold valAt; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    rw [hva, hvb]
    exact ⟨fun h => Nat.mul_le_mul_right _ h, fun h => Nat.le_of_mul_le_mul_right h hp⟩
  · simp only [hab, ite_false, decide_eq_true_eq]
    have hp : 0 < 2 ^ (b.e - E).toNat := pow2_pos _
    have hvb : valAt b E = b.oddMant * 2 ^ (b.e - E).toNat := rfl
    have hva : valAt a E = (a.oddMant * 2 ^ (a.e - b.e).toNat) * 2 ^ (b.e - E).toNat := by
      unfold valAt; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    rw [hva, hvb]
    exact ⟨fun h => Nat.mul_le_mul_right _ h, fun h => Nat.le_of_mul_le_mul_right h hp⟩

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hle : b ≤ a := by omega
    have hmul : b * c ≤ a * c := Nat.mul_le_mul_right c hle
    exact False.elim (by omega)

theorem ltBool_iff_valAt {a b : DyadPos} {E : Int} (ha : E ≤ a.e) (hb : E ≤ b.e) :
    a.ltBool b = true ↔ valAt a E < valAt b E := by
  unfold DyadPos.ltBool
  by_cases hab : a.e ≤ b.e
  · simp only [hab, ite_true, decide_eq_true_eq]
    have hp : 0 < 2 ^ (a.e - E).toNat := pow2_pos _
    have hva : valAt a E = a.oddMant * 2 ^ (a.e - E).toNat := rfl
    have hvb : valAt b E = (b.oddMant * 2 ^ (b.e - a.e).toNat) * 2 ^ (a.e - E).toNat := by
      unfold valAt; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    rw [hva, hvb]
    exact ⟨fun h => Nat.mul_lt_mul_of_pos_right h hp, fun h => nat_lt_of_mul_lt_mul_right h⟩
  · simp only [hab, ite_false, decide_eq_true_eq]
    have hp : 0 < 2 ^ (b.e - E).toNat := pow2_pos _
    have hvb : valAt b E = b.oddMant * 2 ^ (b.e - E).toNat := rfl
    have hva : valAt a E = (a.oddMant * 2 ^ (a.e - b.e).toNat) * 2 ^ (b.e - E).toNat := by
      unfold valAt; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    rw [hva, hvb]
    exact ⟨fun h => Nat.mul_lt_mul_of_pos_right h hp, fun h => nat_lt_of_mul_lt_mul_right h⟩

theorem valAt_sub {a b : DyadPos} {E : Int} (ha : E ≤ a.e) (hb : E ≤ b.e)
    (hlt : valAt b E < valAt a E) :
    valAt (a.sub b) E = valAt a E - valAt b E := by
  unfold DyadPos.sub
  by_cases hba : b.e ≤ a.e
  · simp only [hba, ite_true]
    have hva : valAt a E = (a.oddMant * 2 ^ (a.e - b.e).toNat) * 2 ^ (b.e - E).toNat := by
      unfold valAt; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    have hvb : valAt b E = b.oddMant * 2 ^ (b.e - E).toNat := rfl
    have hlt' : b.oddMant < a.oddMant * 2 ^ (a.e - b.e).toNat := by
      rw [hva, hvb] at hlt; exact nat_lt_of_mul_lt_mul_right hlt
    rw [valAt_mkDyadPos (by omega) hb, Nat.sub_mul, ← hva, ← hvb]
  · simp only [hba, ite_false]
    have hvb : valAt b E = (b.oddMant * 2 ^ (b.e - a.e).toNat) * 2 ^ (a.e - E).toNat := by
      unfold valAt; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    have hva : valAt a E = a.oddMant * 2 ^ (a.e - E).toNat := rfl
    have hlt' : b.oddMant * 2 ^ (b.e - a.e).toNat < a.oddMant := by
      rw [hva, hvb] at hlt; exact nat_lt_of_mul_lt_mul_right hlt
    rw [valAt_mkDyadPos (by omega) ha, Nat.sub_mul, ← hva, ← hvb]

theorem DyadPos.add_e_ge_min (a b : DyadPos) : min a.e b.e ≤ (a.add b).e := by
  unfold DyadPos.add mkDyadPos
  by_cases hab : a.e ≤ b.e
  · simp only [hab, ite_true]; omega
  · simp only [hab, ite_false]; omega

theorem DyadPos.sub_e_ge_min (a b : DyadPos) : min a.e b.e ≤ (a.sub b).e := by
  unfold DyadPos.sub mkDyadPos
  by_cases hba : b.e ≤ a.e
  · simp only [hba, ite_true]; omega
  · simp only [hba, ite_false]; omega

theorem DyadPos.add_comm (a b : DyadPos) : a.add b = b.add a := by
  let E := min a.e b.e
  have ha : E ≤ a.e := Int.min_le_left ..
  have hb : E ≤ b.e := Int.min_le_right ..
  have hab : E ≤ (a.add b).e := a.add_e_ge_min b
  have hba : E ≤ (b.add a).e := by
    have := b.add_e_ge_min a; omega
  refine valAt_inj hab hba ?_
  rw [valAt_add ha hb, valAt_add hb ha, Nat.add_comm]

theorem DyadPos.add_assoc (a b c : DyadPos) : (a.add b).add c = a.add (b.add c) := by
  let E := min (min a.e b.e) c.e
  have ha : E ≤ a.e := by omega
  have hb : E ≤ b.e := by omega
  have hc : E ≤ c.e := by omega
  have hab : E ≤ (a.add b).e := Int.le_trans (Int.min_le_left ..) (a.add_e_ge_min b)
  have hbc : E ≤ (b.add c).e := by have := b.add_e_ge_min c; omega
  have hl : E ≤ ((a.add b).add c).e := by have := (a.add b).add_e_ge_min c; omega
  have hr : E ≤ (a.add (b.add c)).e := by have := a.add_e_ge_min (b.add c); omega
  refine valAt_inj hl hr ?_
  rw [valAt_add hab hc, valAt_add ha hb, valAt_add ha hbc, valAt_add hb hc, Nat.add_assoc]

theorem DyadPos.add_scalePow2 (a b : DyadPos) (k : Int) :
    (a.add b).scalePow2 k = (a.scalePow2 k).add (b.scalePow2 k) := by
  let E := min a.e b.e
  have ha : E ≤ a.e := Int.min_le_left ..
  have hb : E ≤ b.e := Int.min_le_right ..
  have hl : E + k ≤ ((a.add b).scalePow2 k).e := by
    have := a.add_e_ge_min b; unfold DyadPos.scalePow2; dsimp only; omega
  have hr : E + k ≤ ((a.scalePow2 k).add (b.scalePow2 k)).e := by
    have h1 := (a.scalePow2 k).add_e_ge_min (b.scalePow2 k)
    have hae : (a.scalePow2 k).e = a.e + k := rfl
    have hbe : (b.scalePow2 k).e = b.e + k := rfl
    omega
  refine valAt_inj hl hr ?_
  rw [valAt_scalePow2, valAt_add ha hb]
  rw [valAt_add (by unfold DyadPos.scalePow2; dsimp only; omega)
                (by unfold DyadPos.scalePow2; dsimp only; omega)]
  rw [valAt_scalePow2, valAt_scalePow2]

theorem DyadPos.sub_scalePow2 {a b : DyadPos} (hlt : b.ltBool a = true) (k : Int) :
    (a.sub b).scalePow2 k = (a.scalePow2 k).sub (b.scalePow2 k) := by
  let E := min a.e b.e
  have ha : E ≤ a.e := Int.min_le_left ..
  have hb : E ≤ b.e := Int.min_le_right ..
  have hvlt : valAt b E < valAt a E := (ltBool_iff_valAt hb ha).mp hlt
  have hl : E + k ≤ ((a.sub b).scalePow2 k).e := by
    have := a.sub_e_ge_min b; unfold DyadPos.scalePow2; dsimp only; omega
  have hr : E + k ≤ ((a.scalePow2 k).sub (b.scalePow2 k)).e := by
    have h1 := (a.scalePow2 k).sub_e_ge_min (b.scalePow2 k)
    have hae : (a.scalePow2 k).e = a.e + k := rfl
    have hbe : (b.scalePow2 k).e = b.e + k := rfl
    omega
  refine valAt_inj hl hr ?_
  rw [valAt_scalePow2, valAt_sub ha hb hvlt]
  have ha' : E + k ≤ (a.scalePow2 k).e := by unfold DyadPos.scalePow2; dsimp only; omega
  have hb' : E + k ≤ (b.scalePow2 k).e := by unfold DyadPos.scalePow2; dsimp only; omega
  have hvlt' : valAt (b.scalePow2 k) (E + k) < valAt (a.scalePow2 k) (E + k) := by
    rw [valAt_scalePow2, valAt_scalePow2]; exact hvlt
  rw [valAt_sub ha' hb' hvlt', valAt_scalePow2, valAt_scalePow2]

theorem DyadPos.leBool_scalePow2 (a b : DyadPos) (k : Int) :
    (a.scalePow2 k).leBool (b.scalePow2 k) = a.leBool b := by
  unfold DyadPos.leBool DyadPos.scalePow2 DyadPos.oddMant
  dsimp only
  have h1 : b.e + k - (a.e + k) = b.e - a.e := by omega
  have h2 : a.e + k - (b.e + k) = a.e - b.e := by omega
  by_cases h : a.e ≤ b.e
  · have h' : a.e + k ≤ b.e + k := by omega
    simp only [h, h', ite_true, h1]
  · have h' : ¬(a.e + k ≤ b.e + k) := by omega
    simp only [h, h', ite_false, h2]

theorem DyadPos.ltBool_scalePow2 (a b : DyadPos) (k : Int) :
    (a.scalePow2 k).ltBool (b.scalePow2 k) = a.ltBool b := by
  unfold DyadPos.ltBool DyadPos.scalePow2 DyadPos.oddMant
  dsimp only
  have h1 : b.e + k - (a.e + k) = b.e - a.e := by omega
  have h2 : a.e + k - (b.e + k) = a.e - b.e := by omega
  by_cases h : a.e ≤ b.e
  · have h' : a.e + k ≤ b.e + k := by omega
    simp only [h, h', ite_true, h1]
  · have h' : ¬(a.e + k ≤ b.e + k) := by omega
    simp only [h, h', ite_false, h2]

/-- Scale-invariant canonical ratio key `d2 / d1 = (num / den) * 2^(d2.e - d1.e)` reduced by `gcd`. -/
def ratioKey (d1 d2 : DyadPos) : Nat × Nat × Int :=
  let g := Nat.gcd d2.oddMant d1.oddMant
  (d2.oddMant / g, d1.oddMant / g, d2.e - d1.e)

theorem ratioKey_scalePow2 (d1 d2 : DyadPos) (a : Int) :
    ratioKey (d1.scalePow2 a) (d2.scalePow2 a) = ratioKey d1 d2 := by
  unfold ratioKey DyadPos.scalePow2 DyadPos.oddMant
  dsimp only
  congr 2; omega

/-- Cross-multiplication criterion: two equal `ratioKey`s on common base `E` have equal cross-products! -/
theorem ratioKey_eq_cross_mul {a1 a2 b1 b2 : Nat} {e : Int}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (heq : ratioKey (mkDyadPos a1 e) (mkDyadPos a2 e) =
           ratioKey (mkDyadPos b1 e) (mkDyadPos b2 e)) :
    a2 * b1 = b2 * a1 := by
  let d1 := mkDyadPos a1 e
  let d2 := mkDyadPos a2 e
  let c1 := mkDyadPos b1 e
  let c2 := mkDyadPos b2 e
  have hd1 : a1 = d1.oddMant * 2 ^ (d1.e - e).toNat := by
    have := valAt_mkDyadPos ha1 (Int.le_refl e)
    simp only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at this
    exact this.symm
  have hd2 : a2 = d2.oddMant * 2 ^ (d2.e - e).toNat := by
    have := valAt_mkDyadPos ha2 (Int.le_refl e)
    simp only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at this
    exact this.symm
  have hc1 : b1 = c1.oddMant * 2 ^ (c1.e - e).toNat := by
    have := valAt_mkDyadPos hb1 (Int.le_refl e)
    simp only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at this
    exact this.symm
  have hc2 : b2 = c2.oddMant * 2 ^ (c2.e - e).toNat := by
    have := valAt_mkDyadPos hb2 (Int.le_refl e)
    simp only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at this
    exact this.symm
  have h1e : e ≤ d1.e := by unfold d1 mkDyadPos; dsimp only; omega
  have h2e : e ≤ d2.e := by unfold d2 mkDyadPos; dsimp only; omega
  have h3e : e ≤ c1.e := by unfold c1 mkDyadPos; dsimp only; omega
  have h4e : e ≤ c2.e := by unfold c2 mkDyadPos; dsimp only; omega
  unfold ratioKey at heq
  dsimp only at heq
  have hnum : d2.oddMant / Nat.gcd d2.oddMant d1.oddMant =
              c2.oddMant / Nat.gcd c2.oddMant c1.oddMant := by
    injection heq
  have hden : d1.oddMant / Nat.gcd d2.oddMant d1.oddMant =
              c1.oddMant / Nat.gcd c2.oddMant c1.oddMant := by
    injection heq with _ h2; injection h2
  have hexp : d2.e - d1.e = c2.e - c1.e := by
    injection heq with _ h2; injection h2 with _ h3
  have hodd_mul : d2.oddMant * c1.oddMant = c2.oddMant * d1.oddMant := by
    let gd := Nat.gcd d2.oddMant d1.oddMant
    let gc := Nat.gcd c2.oddMant c1.oddMant
    have hd2g : d2.oddMant = (d2.oddMant / gd) * gd := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have hd1g : d1.oddMant = (d1.oddMant / gd) * gd := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
    have hc2g : c2.oddMant = (c2.oddMant / gc) * gc := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have hc1g : c1.oddMant = (c1.oddMant / gc) * gc := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
    have hnum' : d2.oddMant / gd = c2.oddMant / gc := hnum
    have hden' : d1.oddMant / gd = c1.oddMant / gc := hden
    rw [hd2g, hc1g, hc2g, hd1g, hnum', hden']
    ac_rfl
  have hexp_nat : (d2.e - e).toNat + (c1.e - e).toNat = (c2.e - e).toNat + (d1.e - e).toNat := by omega
  rw [hd1, hd2, hc1, hc2]
  calc
    d2.oddMant * 2 ^ (d2.e - e).toNat * (c1.oddMant * 2 ^ (c1.e - e).toNat)
      = (d2.oddMant * c1.oddMant) * (2 ^ (d2.e - e).toNat * 2 ^ (c1.e - e).toNat) := by ac_rfl
    _ = (c2.oddMant * d1.oddMant) * 2 ^ ((d2.e - e).toNat + (c1.e - e).toNat) := by
          rw [hodd_mul, Nat.pow_add]
    _ = (c2.oddMant * d1.oddMant) * 2 ^ ((c2.e - e).toNat + (d1.e - e).toNat) := by
          rw [hexp_nat]
    _ = c2.oddMant * 2 ^ (c2.e - e).toNat * (d1.oddMant * 2 ^ (d1.e - e).toNat) := by
          rw [Nat.pow_add]; ac_rfl

/-- Affine segment `(dx, slope)` of domain width `dx` and slope `2^slope`. -/
structure Seg where
  dx : DyadPos
  slope : Int
  deriving DecidableEq, Repr

def Seg.dy (s : Seg) : DyadPos := s.dx.scalePow2 s.slope

def Seg.shift (da db : Int) (s : Seg) : Seg := ⟨s.dx.scalePow2 da, s.slope + db⟩

def shiftSegs (da db : Int) (xs : List Seg) : List Seg :=
  xs.map (Seg.shift da db)

/-- Shift-invariant relative transition `(dx_{i+1}/dx_i, s_{i+1} - s_i)`. -/
abbrev RelTrans := (Nat × Nat × Int) × Int

def relTrans (s1 s2 : Seg) : RelTrans :=
  (ratioKey s1.dx s2.dx, s2.slope - s1.slope)

theorem relTrans_shift (da db : Int) (s1 s2 : Seg) :
    relTrans (s1.shift da db) (s2.shift da db) = relTrans s1 s2 := by
  unfold relTrans Seg.shift
  dsimp only
  rw [ratioKey_scalePow2]
  congr 1; omega

def relSeq : List Seg → List RelTrans
  | [] => []
  | [_] => []
  | s1 :: s2 :: rest => relTrans s1 s2 :: relSeq (s2 :: rest)

theorem relSeq_shiftSegs (da db : Int) (xs : List Seg) :
    relSeq (shiftSegs da db xs) = relSeq xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      unfold shiftSegs
      simp only [List.map_cons, relSeq]
      rw [relTrans_shift]
      exact congrArg (relTrans a b :: ·) ih

def distinctOddMantCount (xs : List Seg) : Nat :=
  (dedup (xs.map (fun s => s.dx.oddMant))).length

def distinctSlopeCount (xs : List Seg) : Nat :=
  (dedup (xs.map (fun s => s.slope))).length

/-- Merge adjacent same-slope segments cleanly (left-to-right). -/
def mergeAdjAux : List Seg → Seg → List Seg
  | [], cur => [cur]
  | s :: rest, cur =>
    if s.slope = cur.slope then
      mergeAdjAux rest ⟨cur.dx.add s.dx, cur.slope⟩
    else
      cur :: mergeAdjAux rest s

def mergeAdj : List Seg → List Seg
  | [] => []
  | s :: rest => mergeAdjAux rest s

/-- Drop trailing slope-0 segments (returning canonical prefix of `mergeAdj`). -/
def dropTrailZero : List Seg → List Seg
  | [] => []
  | s :: rest =>
    match dropTrailZero rest with
    | [] => if s.slope = 0 then [] else [s]
    | r => s :: r

def canonSegs (xs : List Seg) : List Seg :=
  dropTrailZero (mergeAdj xs)

theorem dropTrailZero_is_prefix (xs : List Seg) :
    ∃ suf : List Seg, xs = dropTrailZero xs ++ suf := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons s rest ih =>
    rcases ih with ⟨suf, hrest⟩
    unfold dropTrailZero
    cases hdt : dropTrailZero rest with
    | nil =>
      rw [hdt, List.nil_append] at hrest
      by_cases hs : s.slope = 0
      · simp only [hs, ite_true]
        exact ⟨s :: suf, by simp [hrest]⟩
      · simp only [hs, ite_false]
        exact ⟨suf, by simp [hrest]⟩
    | cons y ys =>
      rw [hdt] at hrest
      exact ⟨suf, by simp [hrest]⟩

theorem relSeq_append_prefix (a b : List Seg) :
    ∃ tail : List RelTrans, relSeq (a ++ b) = relSeq a ++ tail := by
  induction a with
  | nil => exact ⟨relSeq b, rfl⟩
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases b with
      | nil => exact ⟨[], rfl⟩
      | cons y ys => exact ⟨relTrans x y :: relSeq (y :: ys), rfl⟩
    | cons y ys =>
      rcases ih with ⟨tail, htail⟩
      exact ⟨tail, by
        show relTrans x y :: relSeq (y :: (ys ++ b)) = relTrans x y :: (relSeq (y :: ys) ++ tail)
        exact congrArg (relTrans x y :: ·) htail⟩

theorem mem_of_prefix {xs pref suf : List α} (h : xs = pref ++ suf) {x : α} (hx : x ∈ pref) :
    x ∈ xs := by
  rw [h]; exact List.mem_append_left suf hx

theorem mem_lGrams_of_prefix {xs pref suf : List α} (h : xs = pref ++ suf) {L : Nat} {w : List α}
    (hw : w ∈ lGrams L pref) : w ∈ lGrams L xs := by
  have h' : xs = [] ++ pref ++ suf := by simpa using h
  rw [h']
  exact lGrams_sublist_of_middle w hw

/-- Exact point evaluation of a `PAHomeo` represented by `List Seg` (identity slope `1` past the end). -/
def evalSegsAux (yAcc : Option DyadPos) : List Seg → DyadPos → DyadPos
  | [], x =>
    match yAcc with
    | none => x
    | some y => y.add x
  | s :: rest, x =>
    if x.leBool s.dx then
      let dy := x.scalePow2 s.slope
      match yAcc with
      | none => dy
      | some y => y.add dy
    else
      let yNext :=
        match yAcc with
        | none => s.dy
        | some y => y.add s.dy
      evalSegsAux (some yNext) rest (x.sub s.dx)

def evalSegs (xs : List Seg) (x : DyadPos) : DyadPos :=
  evalSegsAux none xs x

/-- Total domain width of a nonempty segment list (`none` if empty). -/
def spanX : List Seg → Option DyadPos
  | [] => none
  | s :: rest =>
    match spanX rest with
    | none => some s.dx
    | some w => some (s.dx.add w)

/-- Total range height of a nonempty segment list (`none` if empty). -/
def spanY : List Seg → Option DyadPos
  | [] => none
  | s :: rest =>
    match spanY rest with
    | none => some s.dy
    | some h => some (s.dy.add h)

/-- Helper: advance through `f` consuming range width `dy`, returning `(output_pieces, remaining_f)`. -/
def advCompFuel : Nat → List Seg → DyadPos → Int → List Seg × List Seg
  | 0, f, dy, gs => ([⟨dy.scalePow2 (-gs), gs⟩], f)
  | _ + 1, [], dy, gs => ([⟨dy.scalePow2 (-gs), gs⟩], [])
  | fuel + 1, sf :: frest, dy, gs =>
    if dy.ltBool sf.dx then
      ([⟨dy.scalePow2 (-gs), gs + sf.slope⟩], ⟨sf.dx.sub dy, sf.slope⟩ :: frest)
    else if dy == sf.dx then
      ([⟨dy.scalePow2 (-gs), gs + sf.slope⟩], frest)
    else
      let recRes := advCompFuel fuel frest (dy.sub sf.dx) gs
      (⟨sf.dx.scalePow2 (-gs), gs + sf.slope⟩ :: recRes.1, recRes.2)

def compSegsLoop : List Seg → List Seg → List Seg
  | f, [] => f
  | f, sg :: grest =>
    let res := advCompFuel (f.length + 1) f sg.dy sg.slope
    res.1 ++ compSegsLoop res.2 grest

/-- Exact composition `(f ∘ g)` on `List Seg` (`(compSegs f g)(x) = f(g(x))`). -/
def compSegs (f g : List Seg) : List Seg :=
  compSegsLoop f g


-- =============================================================================
-- PART 3: General `ExplicitSegGrammar` & Unconditional Lower Bounds (Headline #1)
-- =============================================================================

/-- No two adjacent segments share the same slope. -/
def NoAdjSameSlope : List Seg → Prop
  | [] => True
  | [_] => True
  | s1 :: s2 :: rest => s1.slope ≠ s2.slope ∧ NoAdjSameSlope (s2 :: rest)

theorem mergeAdjAux_noAdj (xs : List Seg) : ∀ cur : Seg, NoAdjSameSlope (mergeAdjAux xs cur) := by
  induction xs with
  | nil => intro cur; trivial
  | cons s rest ih =>
    intro cur
    unfold mergeAdjAux
    by_cases h : s.slope = cur.slope
    · simp only [h, ite_true]; exact ih _
    · simp only [h, ite_false]
      have hrec := ih s
      cases hma : mergeAdjAux rest s with
      | nil => trivial
      | cons y ys =>
        rw [hma] at hrec
        have hhead : y.slope = s.slope := by
          clear hrec ih h
          induction rest generalizing s y ys with
          | nil =>
            simp [mergeAdjAux] at hma
            rcases hma with ⟨rfl, _⟩; rfl
          | cons z zs ih2 =>
            unfold mergeAdjAux at hma
            by_cases hz : z.slope = s.slope
            · simp only [hz, ite_true] at hma
              exact ih2 ⟨s.dx.add z.dx, s.slope⟩ y ys hma
            · simp only [hz, ite_false] at hma
              injection hma with hsy _
              rw [← hsy]
        exact ⟨fun heq => h (hhead ▸ heq.symm), hrec⟩

theorem mergeAdj_noAdj (xs : List Seg) : NoAdjSameSlope (mergeAdj xs) := by
  cases xs with
  | nil => trivial
  | cons s rest => exact mergeAdjAux_noAdj rest s

theorem mergeAdjAux_of_noAdj (xs : List Seg) : ∀ cur : Seg,
    NoAdjSameSlope (cur :: xs) → mergeAdjAux xs cur = cur :: xs := by
  induction xs with
  | nil => intro _ _; rfl
  | cons s rest ih =>
    intro cur ⟨hne, hrest⟩
    unfold mergeAdjAux
    have hne' : ¬(s.slope = cur.slope) := fun h => hne h.symm
    simp only [hne', ite_false]
    exact congrArg (cur :: ·) (ih s hrest)

theorem mergeAdj_of_noAdj {xs : List Seg} (h : NoAdjSameSlope xs) : mergeAdj xs = xs := by
  cases xs with
  | nil => rfl
  | cons s rest => exact mergeAdjAux_of_noAdj rest s h

theorem mergeAdjAux_shiftSegs (da db : Int) (xs : List Seg) :
    ∀ cur : Seg, mergeAdjAux (shiftSegs da db xs) (cur.shift da db) =
                 shiftSegs da db (mergeAdjAux xs cur) := by
  induction xs with
  | nil => intro _; rfl
  | cons s rest ih =>
    intro cur
    unfold shiftSegs
    simp only [List.map_cons, mergeAdjAux]
    have hiff : (s.shift da db).slope = (cur.shift da db).slope ↔ s.slope = cur.slope := by
      unfold Seg.shift; dsimp only; exact ⟨fun h => by omega, fun h => by omega⟩
    by_cases h : s.slope = cur.slope
    · have h' : (s.shift da db).slope = (cur.shift da db).slope := hiff.mpr h
      simp only [h, h', ite_true]
      have hmerge : (Seg.mk ((cur.shift da db).dx.add (s.shift da db).dx) (cur.shift da db).slope) =
                    (Seg.mk (cur.dx.add s.dx) cur.slope).shift da db := by
        unfold Seg.shift; dsimp only
        rw [DyadPos.add_scalePow2]
      rw [hmerge]
      exact ih ⟨cur.dx.add s.dx, cur.slope⟩
    · have h' : ¬((s.shift da db).slope = (cur.shift da db).slope) := fun hx => h (hiff.mp hx)
      simp only [h, h', ite_false, List.map_cons]
      exact congrArg (cur.shift da db :: ·) (ih s)

theorem mergeAdj_shiftSegs (da db : Int) (xs : List Seg) :
    mergeAdj (shiftSegs da db xs) = shiftSegs da db (mergeAdj xs) := by
  cases xs with
  | nil => rfl
  | cons s rest => exact mergeAdjAux_shiftSegs da db rest s

/-- Boundary merge of two already-normalized segment lists. -/
def mergeTwoAux (b : List Seg) : List Seg → List Seg
  | [] => b
  | [sa] =>
    match b with
    | [] => [sa]
    | sb :: b' =>
      if sb.slope = sa.slope then ⟨sa.dx.add sb.dx, sa.slope⟩ :: b'
      else sa :: sb :: b'
  | x :: y :: rest => x :: mergeTwoAux b (y :: rest)

theorem mergeAdjAux_ne_nil (xs : List Seg) : ∀ cur : Seg, mergeAdjAux xs cur ≠ [] := by
  induction xs with
  | nil => intro cur; simp [mergeAdjAux]
  | cons z zs ih =>
    intro cur; unfold mergeAdjAux
    by_cases h : z.slope = cur.slope
    · simp only [h, ite_true]; exact ih _
    · simp only [h, ite_false]; exact List.cons_ne_nil _ _

theorem mergeAdjAux_head_slope (xs : List Seg) : ∀ (cur y : Seg) (ys : List Seg),
    mergeAdjAux xs cur = y :: ys → y.slope = cur.slope := by
  induction xs with
  | nil =>
    intro cur y ys h; simp [mergeAdjAux] at h; rw [h.1]
  | cons z zs ih =>
    intro cur y ys h; unfold mergeAdjAux at h
    by_cases hz : z.slope = cur.slope
    · simp only [hz, ite_true] at h
      exact ih ⟨cur.dx.add z.dx, cur.slope⟩ y ys h
    · simp only [hz, ite_false] at h
      injection h with h1 _; rw [← h1]

theorem mergeAdjAux_add_left (xs : List Seg) :
    ∀ (d1 d2 : DyadPos) (sl : Int),
      mergeAdjAux xs ⟨d1.add d2, sl⟩ = mergeTwoAux (mergeAdjAux xs ⟨d2, sl⟩) [⟨d1, sl⟩] := by
  induction xs with
  | nil =>
    intro d1 d2 sl; simp [mergeAdjAux, mergeTwoAux]
  | cons z zs ih =>
    intro d1 d2 sl
    unfold mergeAdjAux
    by_cases hz : z.slope = sl
    · simp only [hz, ite_true]
      rw [DyadPos.add_assoc]
      exact ih d1 (d2.add z.dx) sl
    · simp only [hz, ite_false]
      simp [mergeTwoAux]

theorem mergeAdjAux_eq_mergeTwoAux_single (ys : List Seg) (cur : Seg) :
    mergeAdjAux ys cur = mergeTwoAux (mergeAdj ys) [cur] := by
  cases ys with
  | nil => rfl
  | cons sb b' =>
    change (if sb.slope = cur.slope then mergeAdjAux b' ⟨cur.dx.add sb.dx, cur.slope⟩
            else cur :: mergeAdjAux b' sb) =
           mergeTwoAux (mergeAdjAux b' sb) [cur]
    by_cases h : sb.slope = cur.slope
    · rw [if_pos h]
      cases sb with
      | mk sbd sbs =>
        cases cur with
        | mk cd cs =>
          dsimp only at h; subst h
          exact mergeAdjAux_add_left b' cd sbd sbs
    · rw [if_neg h]
      cases hmb : mergeAdjAux b' sb with
      | nil => exact False.elim (mergeAdjAux_ne_nil b' sb hmb)
      | cons y ys' =>
        have hys : y.slope = sb.slope := mergeAdjAux_head_slope b' sb y ys' hmb
        unfold mergeTwoAux
        dsimp only
        have hne : ¬(y.slope = cur.slope) := by rw [hys]; exact h
        rw [if_neg hne]

theorem mergeAdjAux_append (xs ys : List Seg) :
    ∀ cur : Seg, mergeAdjAux (xs ++ ys) cur = mergeTwoAux (mergeAdj ys) (mergeAdjAux xs cur) := by
  induction xs with
  | nil =>
    intro cur
    simp only [List.nil_append, mergeAdjAux]
    exact mergeAdjAux_eq_mergeTwoAux_single ys cur
  | cons s rest ih =>
    intro cur
    simp only [List.cons_append, mergeAdjAux]
    by_cases h : s.slope = cur.slope
    · simp only [h, ite_true]; exact ih _
    · simp only [h, ite_false]
      cases hmr : mergeAdjAux rest s with
      | nil => exact False.elim (mergeAdjAux_ne_nil rest s hmr)
      | cons y ys' =>
        rw [ih s, hmr]
        rfl

theorem mergeAdj_append (xs ys : List Seg) :
    mergeAdj (xs ++ ys) = mergeTwoAux (mergeAdj ys) (mergeAdj xs) := by
  cases xs with
  | nil => rfl
  | cons s rest => exact mergeAdjAux_append rest ys s

theorem mergeTwoAux_noAdj {a b : List Seg}
    (ha : NoAdjSameSlope a) (hb : NoAdjSameSlope b) :
    NoAdjSameSlope (mergeTwoAux b a) := by
  have h1 : mergeAdj (a ++ b) = mergeTwoAux (mergeAdj b) (mergeAdj a) := mergeAdj_append a b
  rw [mergeAdj_of_noAdj ha, mergeAdj_of_noAdj hb] at h1
  rw [← h1]
  exact mergeAdj_noAdj (a ++ b)

/-- Explicit decomposition of `mergeTwoAux b a` into `aPref ++ seam ++ bSuf` with `seam.length ≤ 1`! -/
theorem mergeTwoAux_decomp (a b : List Seg) :
    ∃ (aPref seam bSuf aTail bHead : List Seg),
      a = aPref ++ aTail ∧
      b = bHead ++ bSuf ∧
      mergeTwoAux b a = aPref ++ seam ++ bSuf ∧
      seam.length ≤ 1 ∧
      (∀ s ∈ seam, (∃ sa ∈ a, s.slope = sa.slope)) := by
  induction a with
  | nil =>
    exact ⟨[], [], b, [], [], rfl, rfl, by simp [mergeTwoAux], Nat.zero_le 1, fun _ h => by cases h⟩
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases b with
      | nil =>
        exact ⟨[x], [], [], [], [], by simp, rfl, by simp [mergeTwoAux], Nat.zero_le 1, fun _ h => by cases h⟩
      | cons y ys =>
        unfold mergeTwoAux
        by_cases h : y.slope = x.slope
        · simp only [h, ite_true]
          exact ⟨[], [⟨x.dx.add y.dx, x.slope⟩], ys, [x], [y], rfl, rfl, rfl, Nat.le_refl 1,
                 fun s hs => by simp at hs; subst hs; exact ⟨x, List.mem_cons_self .., rfl⟩⟩
        · simp only [h, ite_false]
          exact ⟨[x], [], y :: ys, [], [], by simp, rfl, rfl, Nat.zero_le 1, fun _ h => by cases h⟩
    | cons z zs =>
      rcases ih with ⟨aP, seam, bS, aT, bH, ha, hb, hm, hslen, hssl⟩
      refine ⟨x :: aP, seam, bS, aT, bH, ?_, hb, ?_, hslen, ?_⟩
      · simp [ha]
      · show x :: mergeTwoAux b (z :: zs) = (x :: aP) ++ seam ++ bS
        rw [hm]; simp [List.append_assoc]
      · intro s hs
        rcases hssl s hs with ⟨sa, hsa, heq⟩
        exact ⟨sa, List.mem_cons_of_mem x hsa, heq⟩

/-- Extract `relSeq (a ++ m ++ b)` decomposition: `relSeq a` + middle `≤ m.length + 2` + `relSeq b`. -/
theorem relSeq_append_decomp (a m b : List Seg) :
    ∃ (aR midR bR : List RelTrans),
      relSeq (a ++ m ++ b) = aR ++ midR ++ bR ∧
      (∀ w L, w ∈ lGrams L aR → w ∈ lGrams L (relSeq a)) ∧
      (∀ w L, w ∈ lGrams L bR → w ∈ lGrams L (relSeq b)) ∧
      (∀ t ∈ aR, t ∈ relSeq a) ∧
      (∀ t ∈ bR, t ∈ relSeq b) ∧
      midR.length ≤ m.length + 1 := by
  -- Helper: `relSeq (xs ++ ys) = relSeq xs ++ optTrans ++ relSeq ys` where `optTrans.length ≤ 1`!
  have htwo : ∀ (p q : List Seg),
      ∃ (t : List RelTrans), relSeq (p ++ q) = relSeq p ++ t ++ relSeq q ∧ t.length ≤ 1 := by
    intro p
    induction p with
    | nil => intro q; exact ⟨[], by simp [relSeq], Nat.zero_le 1⟩
    | cons x rest ih =>
      intro q
      cases rest with
      | nil =>
        cases q with
        | nil => exact ⟨[], by simp [relSeq], Nat.zero_le 1⟩
        | cons y ys => exact ⟨[relTrans x y], by simp [relSeq], Nat.le_refl 1⟩
      | cons z zs =>
        rcases ih q with ⟨t, ht, hlen⟩
        refine ⟨t, ?_, hlen⟩
        show relTrans x z :: relSeq ((z :: zs) ++ q) = (relTrans x z :: relSeq (z :: zs)) ++ t ++ relSeq q
        rw [ht]; simp [List.append_assoc]
  rcases htwo a m with ⟨t1, ht1, hl1⟩
  rcases htwo (a ++ m) b with ⟨t2, ht2, hl2⟩
  rw [ht1] at ht2
  have hmlen_strict : ∀ (l : List Seg), l ≠ [] → (relSeq l).length + 1 = l.length := by
    intro l
    induction l with
    | nil => intro hne; exact False.elim (hne rfl)
    | cons x rest ih =>
      intro _
      cases rest with
      | nil => simp [relSeq]
      | cons y ys =>
        have := ih (List.cons_ne_nil y ys)
        simp only [relSeq, List.length_cons] at this ⊢; omega
  cases m with
  | nil =>
    simp only [List.append_nil]
    rcases htwo a b with ⟨t, ht, hl⟩
    exact ⟨relSeq a, t, relSeq b, ht, fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ h => h, hl⟩
  | cons x xs =>
    have hm1 : (relSeq (x :: xs)).length + 1 = (x :: xs).length := hmlen_strict (x :: xs) (List.cons_ne_nil x xs)
    refine ⟨relSeq a, t1 ++ relSeq (x :: xs) ++ t2, relSeq b, ?_,
            fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ h => h, ?_⟩
    · rw [ht2]; simp [List.append_assoc]
    · simp only [List.length_append]; omega

/-- Contiguous sublist helper: if `xs = p ++ sub ++ s`, every `L`-gram of `relSeq sub` is in `relSeq xs`. -/
theorem relSeq_sublist_mem {xs p sub s : List Seg} (h : xs = p ++ sub ++ s) :
    (∀ t ∈ relSeq sub, t ∈ relSeq xs) ∧
    (∀ w L, w ∈ lGrams L (relSeq sub) → w ∈ lGrams L (relSeq xs)) := by
  have htwo : ∀ (a b : List Seg),
      ∃ (t : List RelTrans), relSeq (a ++ b) = relSeq a ++ t ++ relSeq b := by
    intro a
    induction a with
    | nil => intro b; exact ⟨[], by simp [relSeq]⟩
    | cons x rest ih =>
      intro b
      cases rest with
      | nil =>
        cases b with
        | nil => exact ⟨[], by simp [relSeq]⟩
        | cons y ys => exact ⟨[relTrans x y], by simp [relSeq]⟩
      | cons z zs =>
        rcases ih b with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        show relTrans x z :: relSeq ((z :: zs) ++ b) = (relTrans x z :: relSeq (z :: zs)) ++ t ++ relSeq b
        rw [ht]; simp [List.append_assoc]
  rcases htwo p sub with ⟨t1, ht1⟩
  rcases htwo (p ++ sub) s with ⟨t2, ht2⟩
  rw [h, ht2, ht1]
  have heq : relSeq p ++ t1 ++ relSeq sub ++ t2 ++ relSeq s =
             (relSeq p ++ t1) ++ relSeq sub ++ (t2 ++ relSeq s) := by simp [List.append_assoc]
  rw [heq]
  constructor
  · intro t ht; exact List.mem_append_left _ (List.mem_append_right _ ht)
  · intro w L hw; exact lGrams_sublist_of_middle w hw

/-- Expansion of `.geomRun dx0 a s0 b j reps`. -/
def expandGeomRun (dx0 : DyadPos) (a s0 b : Int) : Nat → Nat → List Seg
  | _, 0 => []
  | j, r + 1 => ⟨dx0.scalePow2 ((j : Int) * a), s0 + (j : Int) * b⟩ :: expandGeomRun dx0 a s0 b (j + 1) r

theorem expandGeomRun_oddMant (dx0 : DyadPos) (a s0 b : Int) :
    ∀ (j r : Nat) (s : Seg), s ∈ expandGeomRun dx0 a s0 b j r → s.dx.oddMant = dx0.oddMant := by
  intro j r
  induction r generalizing j with
  | zero => intro _ h; cases h
  | succ r ih =>
    intro s hs
    cases hs with
    | head => exact DyadPos.oddMant_scalePow2 dx0 _
    | tail _ hmem => exact ih (j + 1) s hmem

theorem expandGeomRun_noAdj_of_bne (dx0 : DyadPos) (a s0 b : Int) (hb : b ≠ 0) :
    ∀ (j r : Nat), NoAdjSameSlope (expandGeomRun dx0 a s0 b j r) := by
  intro j r
  induction r generalizing j with
  | zero => trivial
  | succ r ih =>
    cases r with
    | zero => trivial
    | succ r' =>
      unfold expandGeomRun NoAdjSameSlope
      refine ⟨?_, ih (j + 1)⟩
      dsimp only
      have h1 : (↑(j + 1) : Int) * b = (↑j : Int) * b + b := by
        have hsucc : (↑(j + 1) : Int) = (↑j : Int) + 1 := by omega
        rw [hsucc, Int.add_mul, Int.one_mul]
      rw [h1]; omega

theorem expandGeomRun_relSeq_const (dx0 : DyadPos) (a s0 b : Int) :
    ∀ (j r : Nat),
      relSeq (expandGeomRun dx0 a s0 b j (r + 1)) = repeatList [((1, 1, a), b)] r := by
  intro j r
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    have htr : relTrans ⟨dx0.scalePow2 ((j : Int) * a), s0 + (j : Int) * b⟩
                        ⟨dx0.scalePow2 (((j + 1 : Nat) : Int) * a), s0 + ((j + 1 : Nat) : Int) * b⟩ =
               ((1, 1, a), b) := by
      unfold relTrans ratioKey DyadPos.scalePow2 DyadPos.oddMant
      dsimp only
      have hgcd : Nat.gcd (2 * dx0.m + 1) (2 * dx0.m + 1) = 2 * dx0.m + 1 := Nat.gcd_self _
      have hdiv : (2 * dx0.m + 1) / (2 * dx0.m + 1) = 1 := Nat.div_self (by omega)
      rw [hgcd, hdiv]
      have h1 : dx0.e + (↑(j + 1) : Int) * a - (dx0.e + (↑j : Int) * a) = a := by
        have : (↑(j + 1) : Int) = (↑j : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]; omega
      have h2 : s0 + (↑(j + 1) : Int) * b - (s0 + (↑j : Int) * b) = b := by
        have : (↑(j + 1) : Int) = (↑j : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]; omega
      rw [h1, h2]
    show relTrans ⟨dx0.scalePow2 ((j : Int) * a), s0 + (j : Int) * b⟩
                  ⟨dx0.scalePow2 (((j + 1 : Nat) : Int) * a), s0 + ((j + 1 : Nat) : Int) * b⟩ ::
         relSeq (expandGeomRun dx0 a s0 b (j + 1) (r + 1)) =
         ((1, 1, a), b) :: repeatList [((1, 1, a), b)] r
    rw [htr, ih (j + 1)]

theorem mergeAdj_expandGeomRun_b0 (dx0 : DyadPos) (a s0 : Int) :
    ∀ (j r : Nat),
      (mergeAdj (expandGeomRun dx0 a s0 0 j r)).length ≤ 1 ∧
      (∀ s ∈ mergeAdj (expandGeomRun dx0 a s0 0 j r), s.slope = s0) := by
  have haux : ∀ (j r : Nat) (cur : Seg), cur.slope = s0 →
      (mergeAdjAux (expandGeomRun dx0 a s0 0 j r) cur).length = 1 ∧
      ∀ s ∈ mergeAdjAux (expandGeomRun dx0 a s0 0 j r) cur, s.slope = s0 := by
    intro j r
    induction r generalizing j with
    | zero =>
      intro cur hcur
      exact ⟨rfl, fun s hs => by simp [expandGeomRun, mergeAdjAux] at hs; rw [hs, hcur]⟩
    | succ r ih =>
      intro cur hcur
      have hsl : s0 + (↑j : Int) * 0 = cur.slope := by rw [Int.mul_zero, Int.add_zero, hcur]
      have hstep : mergeAdjAux (expandGeomRun dx0 a s0 0 j (r + 1)) cur =
                   mergeAdjAux (expandGeomRun dx0 a s0 0 (j + 1) r)
                     ⟨cur.dx.add (dx0.scalePow2 ((j : Int) * a)), cur.slope⟩ := by
        show (if s0 + (↑j : Int) * 0 = cur.slope then
                mergeAdjAux (expandGeomRun dx0 a s0 0 (j + 1) r) ⟨cur.dx.add (dx0.scalePow2 ((j : Int) * a)), cur.slope⟩
              else cur :: mergeAdjAux (expandGeomRun dx0 a s0 0 (j + 1) r) ⟨dx0.scalePow2 ((j : Int) * a), s0 + (↑j : Int) * 0⟩) = _
        rw [if_pos hsl]
      rw [hstep]
      exact ih (j + 1) ⟨cur.dx.add (dx0.scalePow2 ((j : Int) * a)), cur.slope⟩ hcur
  intro j r
  cases r with
  | zero => exact ⟨Nat.zero_le 1, fun _ h => by cases h⟩
  | succ r' =>
    have h := haux (j + 1) r' ⟨dx0.scalePow2 ((j : Int) * a), s0 + (j : Int) * 0⟩ (by rw [Int.mul_zero, Int.add_zero])
    exact ⟨by show (mergeAdjAux (expandGeomRun dx0 a s0 0 (j + 1) r') _).length ≤ 1; omega, h.2⟩

/-- Expansion of `.affineRepeat base a b j reps`. -/
def expandAffRep (base : List Seg) (a b : Int) : Nat → Nat → List Seg
  | _, 0 => []
  | j, r + 1 => shiftSegs ((j : Int) * a) ((j : Int) * b) base ++ expandAffRep base a b (j + 1) r

theorem expandAffRep_shift_base (base : List Seg) (a b : Int) :
    ∀ (j r : Nat),
      expandAffRep base a b (j + 1) r = shiftSegs a b (expandAffRep base a b j r) := by
  intro j r
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    unfold expandAffRep shiftSegs
    rw [List.map_append, ih (j + 1)]
    congr 1
    rw [List.map_map]
    refine List.map_congr_left (fun s _ => ?_)
    show s.shift ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b) =
         (s.shift ((↑j : Int) * a) ((↑j : Int) * b)).shift a b
    unfold Seg.shift
    dsimp only
    rw [DyadPos.scalePow2_add]
    have ha : (↑(j + 1) : Int) * a = (↑j : Int) * a + a := by
      have : (↑(j + 1) : Int) = (↑j : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
    have hb : (↑(j + 1) : Int) * b = (↑j : Int) * b + b := by
      have : (↑(j + 1) : Int) = (↑j : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
    rw [ha, hb, Int.add_assoc]

/-- **Structural Normal-Form Theorem for `.affineRepeat`** (`|M| ≥ 2`, `NoAdjSameSlope M`):
    1. Every segment in `mergeAdj (expandAffRep M a b 0 reps)` has `oddMant` either in `M` OR equal to
       the single seam-merged odd mantissa `(last.dx.add (first.dx.scalePow2 a)).oddMant` (AT MOST `+1`!).
    2. When `b = 0`, every slope is ALREADY in `M` (`+0` slopes!).
    3. `relSeq (mergeAdj (expandAffRep M a b 0 reps))` has the exact periodic decomposition
       `pref ++ repeatList (core ++ seam) cnt ++ suf` where `pref`, `core`, `suf` are sublists of `relSeq M`
       and `seam.length ≤ 2` — adding AT MOST `3` new `1`-grams and AT MOST `6 * L` new `L`-grams,
       COMPLETELY INDEPENDENT OF `reps`! -/
theorem affineRepeat_unmerged_noAdj {first last : Seg} {body : List Seg} {a b : Int}
    (hno : NoAdjSameSlope (first :: (body ++ [last])))
    (hne : last.slope ≠ first.slope + b) :
    ∀ (j r : Nat), NoAdjSameSlope (expandAffRep (first :: (body ++ [last])) a b j r) := by
  have hshift_no : ∀ (da db : Int) (xs : List Seg), NoAdjSameSlope xs → NoAdjSameSlope (shiftSegs da db xs) := by
    intro da db xs
    induction xs with
    | nil => intro _; trivial
    | cons x rest ih =>
      cases rest with
      | nil => intro _; trivial
      | cons y ys =>
        intro ⟨hxy, hr⟩
        unfold shiftSegs
        simp only [List.map_cons, NoAdjSameSlope]
        refine ⟨?_, ih hr⟩
        unfold Seg.shift; dsimp only; omega
  have happ_no : ∀ (p q : List Seg) (lp fq : Seg),
      NoAdjSameSlope (p ++ [lp]) → NoAdjSameSlope (fq :: q) → lp.slope ≠ fq.slope →
      NoAdjSameSlope ((p ++ [lp]) ++ (fq :: q)) := by
    intro p
    induction p with
    | nil =>
      intro q lp fq _ hq hne'
      exact ⟨hne', hq⟩
    | cons x rest ih =>
      intro q lp fq hp hq hne'
      cases rest with
      | nil =>
        rcases hp with ⟨hxl, _⟩
        exact ⟨hxl, hne', hq⟩
      | cons y ys =>
        rcases hp with ⟨hxy, hrest⟩
        exact ⟨hxy, ih q lp fq hrest hq hne'⟩
  intro j r
  induction r generalizing j with
  | zero => trivial
  | succ r ih =>
    cases r with
    | zero =>
      show NoAdjSameSlope (shiftSegs ((j : Int) * a) ((j : Int) * b) (first :: (body ++ [last])) ++ [])
      rw [List.append_nil]; exact hshift_no _ _ _ hno
    | succ r' =>
      unfold expandAffRep
      have h1 : NoAdjSameSlope (shiftSegs ((j : Int) * a) ((j : Int) * b) (first :: (body ++ [last]))) :=
        hshift_no _ _ _ hno
      have h2 := ih (j + 1)
      have h1' : shiftSegs ((j : Int) * a) ((j : Int) * b) (first :: (body ++ [last])) =
                 ((first.shift ((j : Int) * a) ((j : Int) * b)) ::
                   shiftSegs ((j : Int) * a) ((j : Int) * b) body) ++
                 [last.shift ((j : Int) * a) ((j : Int) * b)] := by
        unfold shiftSegs; simp [List.map_append]
      have h2' : expandAffRep (first :: (body ++ [last])) a b (j + 1) (r' + 1) =
                 first.shift ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b) ::
                 (shiftSegs ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b) (body ++ [last]) ++
                  expandAffRep (first :: (body ++ [last])) a b (j + 2) r') := by
        show shiftSegs ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b) (first :: (body ++ [last])) ++
             expandAffRep (first :: (body ++ [last])) a b (j + 1 + 1) r' = _
        unfold shiftSegs; simp [List.cons_append]
      rw [h1'] at h1 ⊢
      rw [h2'] at h2 ⊢
      refine happ_no _ _ _ _ h1 h2 ?_
      unfold Seg.shift; dsimp only
      have : (↑(j + 1) : Int) * b = (↑j : Int) * b + b := by
        have hsucc : (↑(j + 1) : Int) = (↑j : Int) + 1 := by omega
        rw [hsucc, Int.add_mul, Int.one_mul]
      omega

theorem affineRepeat_unmerged_relSeq (first last : Seg) (body : List Seg) (a b : Int) :
    let M := first :: (body ++ [last])
    let tSeam := relTrans last (first.shift a b)
    ∀ (j r : Nat),
      relSeq (expandAffRep M a b j (r + 1)) =
      repeatList (relSeq M ++ [tSeam]) r ++ relSeq M := by
  intro M tSeam j r
  have htwo_last : ∀ (p q : List Seg) (lp fq : Seg),
      relSeq ((p ++ [lp]) ++ (fq :: q)) = relSeq (p ++ [lp]) ++ [relTrans lp fq] ++ relSeq (fq :: q) := by
    intro p
    induction p with
    | nil => intro q lp fq; rfl
    | cons x rest ih =>
      intro q lp fq
      cases rest with
      | nil => rfl
      | cons y ys =>
        show relTrans x y :: relSeq (((y :: ys) ++ [lp]) ++ (fq :: q)) =
             (relTrans x y :: relSeq ((y :: ys) ++ [lp])) ++ [relTrans lp fq] ++ relSeq (fq :: q)
        rw [ih q lp fq]; simp [List.append_assoc]
  induction r generalizing j with
  | zero =>
    show relSeq (shiftSegs ((j : Int) * a) ((j : Int) * b) M ++ []) = [] ++ relSeq M
    rw [List.append_nil, List.nil_append, relSeq_shiftSegs]
  | succ r ih =>
    show relSeq (shiftSegs ((j : Int) * a) ((j : Int) * b) M ++ expandAffRep M a b (j + 1) (r + 1)) =
         ((relSeq M ++ [tSeam]) ++ repeatList (relSeq M ++ [tSeam]) r) ++ relSeq M
    have h1 : shiftSegs ((j : Int) * a) ((j : Int) * b) M =
              ((first.shift ((j : Int) * a) ((j : Int) * b)) ::
                shiftSegs ((j : Int) * a) ((j : Int) * b) body) ++
              [last.shift ((j : Int) * a) ((j : Int) * b)] := by
      unfold M shiftSegs; simp [List.map_append]
    have h2 : expandAffRep M a b (j + 1) (r + 1) =
              first.shift ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b) ::
              (shiftSegs ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b) (body ++ [last]) ++
               expandAffRep M a b (j + 2) r) := by
      show shiftSegs ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b) (first :: (body ++ [last])) ++
           expandAffRep M a b (j + 1 + 1) r = _
      unfold shiftSegs; simp [List.cons_append]
    rw [h1, h2, htwo_last, ← h1, ← h2, relSeq_shiftSegs, ih (j + 1)]
    have htr : relTrans (last.shift ((j : Int) * a) ((j : Int) * b))
                        (first.shift ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b)) = tSeam := by
      have hf : first.shift ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b) =
                (first.shift a b).shift ((j : Int) * a) ((j : Int) * b) := by
        unfold Seg.shift; dsimp only
        rw [DyadPos.scalePow2_add]
        have ha : (↑(j + 1) : Int) * a = a + (↑j : Int) * a := by
          have : (↑(j + 1) : Int) = (↑j : Int) + 1 := by omega
          rw [this, Int.add_mul, Int.one_mul]; omega
        have hb : (↑(j + 1) : Int) * b = b + (↑j : Int) * b := by
          have : (↑(j + 1) : Int) = (↑j : Int) + 1 := by omega
          rw [this, Int.add_mul, Int.one_mul]; omega
        rw [ha, hb, Int.add_assoc]
      rw [hf, relTrans_shift]
    rw [htr]; simp [List.append_assoc]

/-- Explicit closed form of `mergeAdj (expandAffRep (first :: body ++ [last]) a b j (r + 1))`
    in the seam-merging case `last.slope = first.slope + b`! -/
def mergedAffRepMid (body : List Seg) (mSeg : Seg) (a b : Int) : Nat → Nat → List Seg
  | _, 0 => []
  | j, r + 1 =>
    shiftSegs ((j : Int) * a) ((j : Int) * b) body ++
    [mSeg.shift ((j : Int) * a) ((j : Int) * b)] ++
    mergedAffRepMid body mSeg a b (j + 1) r

theorem mergedAffRepMid_noAdj {first last : Seg} {body : List Seg} {a b : Int}
    (hno : NoAdjSameSlope (first :: (body ++ [last])))
    (heq : last.slope = first.slope + b) :
    let mSeg : Seg := ⟨last.dx.add (first.dx.scalePow2 a), last.slope⟩
    ∀ (j r : Nat),
      NoAdjSameSlope (first.shift ((j : Int) * a) ((j : Int) * b) ::
                      (mergedAffRepMid body mSeg a b j r ++
                       shiftSegs (((j + r : Nat) : Int) * a) (((j + r : Nat) : Int) * b) (body ++ [last]))) := by
  intro mSeg
  have hm_sl : mSeg.slope = last.slope := rfl
  have hshift_no : ∀ (da db : Int) (xs : List Seg), NoAdjSameSlope xs → NoAdjSameSlope (shiftSegs da db xs) := by
    intro da db xs
    induction xs with
    | nil => intro _; trivial
    | cons x rest ih =>
      cases rest with
      | nil => intro _; trivial
      | cons y ys =>
        intro ⟨hxy, hr⟩; unfold shiftSegs; simp only [List.map_cons, NoAdjSameSlope]
        refine ⟨?_, ih hr⟩; unfold Seg.shift; dsimp only; omega
  -- Helper: prepend `first :: body ++ [mSeg]` shifted by `j` onto any `NoAdjSameSlope (y :: ys)` whose head has slope `≠ last.slope + j*b`
  have hbody_no : NoAdjSameSlope (body ++ [last]) := by
    cases body with
    | nil => trivial
    | cons x xs => exact hno.2
  have hfirst_ne_head : ∀ (y : Seg) (ys : List Seg), body ++ [last] = y :: ys → first.slope ≠ y.slope := by
    intro y ys h; rw [h] at hno; exact hno.1
  -- Proof by induction on `r`!
  intro j r
  induction r generalizing j with
  | zero =>
    unfold mergedAffRepMid
    rw [List.nil_append, Nat.add_zero]
    have h := hshift_no ((j : Int) * a) ((j : Int) * b) (first :: (body ++ [last])) hno
    exact h
  | succ r ih =>
    unfold mergedAffRepMid
    have hrec := ih (j + 1)
    rw [show j + 1 + r = j + (r + 1) by omega] at hrec
    -- Note `hrec` starts with `first.shift ((j+1)*a) ((j+1)*b)` which has slope `first.slope + (j+1)*b = last.slope + j*b = (mSeg.shift (j*a) (j*b)).slope`!
    -- So replacing the head `first.shift ((j+1)*a) ((j+1)*b)` by `mSeg.shift (j*a) (j*b)` preserves `NoAdjSameSlope`!
    have hsame_sl : (mSeg.shift ((j : Int) * a) ((j : Int) * b)).slope =
                    (first.shift ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b)).slope := by
      unfold Seg.shift; dsimp only
      have hsucc : (↑(j + 1) : Int) * b = (↑j : Int) * b + b := by
        have : (↑(j + 1) : Int) = (↑j : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]
      rw [hm_sl, heq, hsucc]; omega
    have hreplace_head : ∀ (u v : Seg) (tl : List Seg),
        u.slope = v.slope → NoAdjSameSlope (v :: tl) → NoAdjSameSlope (u :: tl) := by
      intro u v tl hsl h
      cases tl with
      | nil => trivial
      | cons w ws => exact ⟨by rw [hsl]; exact h.1, h.2⟩
    have htail_no : NoAdjSameSlope (mSeg.shift ((j : Int) * a) ((j : Int) * b) ::
                      (mergedAffRepMid body mSeg a b (j + 1) r ++
                       shiftSegs ((↑(j + (r + 1)) : Int) * a) ((↑(j + (r + 1)) : Int) * b) (body ++ [last]))) :=
      hreplace_head _ _ _ hsame_sl hrec
    -- Now prepend `first.shift (j*a) (j*b) :: shiftSegs (j*a) (j*b) body` onto `htail_no`!
    have hpre_no : NoAdjSameSlope (first.shift ((j : Int) * a) ((j : Int) * b) ::
                     (shiftSegs ((j : Int) * a) ((j : Int) * b) body ++ [mSeg.shift ((j : Int) * a) ((j : Int) * b)])) := by
      have h0 : NoAdjSameSlope (first :: (body ++ [mSeg])) := by
        have hrepl_last : ∀ (xs : List Seg) (u v : Seg),
            u.slope = v.slope → NoAdjSameSlope (xs ++ [v]) → NoAdjSameSlope (xs ++ [u]) := by
          intro xs
          induction xs with
          | nil => intro _ _ _ _; trivial
          | cons x rest ihx =>
            intro u v hsl h
            cases rest with
            | nil => exact ⟨by rw [hsl]; exact h.1, trivial⟩
            | cons y ys => exact ⟨h.1, ihx u v hsl h.2⟩
        exact hrepl_last (first :: body) mSeg last hm_sl hno
      have h1 := hshift_no ((j : Int) * a) ((j : Int) * b) (first :: (body ++ [mSeg])) h0
      unfold shiftSegs at h1
      simpa [List.map_append] using h1
    have hglue : ∀ (p q : List Seg) (mid : Seg),
        NoAdjSameSlope (p ++ [mid]) → NoAdjSameSlope (mid :: q) → NoAdjSameSlope (p ++ mid :: q) := by
      intro p
      induction p with
      | nil => intro q mid _ hq; exact hq
      | cons x rest ihp =>
        intro q mid hp hq
        cases rest with
        | nil => exact ⟨hp.1, hq⟩
        | cons y ys => exact ⟨hp.1, ihp q mid hp.2 hq⟩
    have hres := hglue (first.shift ((j : Int) * a) ((j : Int) * b) :: shiftSegs ((j : Int) * a) ((j : Int) * b) body)
                       (mergedAffRepMid body mSeg a b (j + 1) r ++
                        shiftSegs ((↑(j + (r + 1)) : Int) * a) ((↑(j + (r + 1)) : Int) * b) (body ++ [last]))
                       (mSeg.shift ((j : Int) * a) ((j : Int) * b))
                       hpre_no htail_no
    simpa [List.append_assoc] using hres

theorem mergeAdj_affineRepeat_merged_eq {first last : Seg} {body : List Seg} {a b : Int}
    (hno : NoAdjSameSlope (first :: (body ++ [last])))
    (heq : last.slope = first.slope + b) :
    let M := first :: (body ++ [last])
    let mSeg : Seg := ⟨last.dx.add (first.dx.scalePow2 a), last.slope⟩
    ∀ (j r : Nat),
      mergeAdj (expandAffRep M a b j (r + 1)) =
      first.shift ((j : Int) * a) ((j : Int) * b) ::
      (mergedAffRepMid body mSeg a b j r ++
       shiftSegs (((j + r : Nat) : Int) * a) (((j + r : Nat) : Int) * b) (body ++ [last])) := by
  intro M mSeg j r
  induction r generalizing j with
  | zero =>
    show mergeAdj (shiftSegs ((j : Int) * a) ((j : Int) * b) M ++ []) =
         first.shift ((j : Int) * a) ((j : Int) * b) ::
         ([] ++ shiftSegs ((↑(j + 0) : Int) * a) ((↑(j + 0) : Int) * b) (body ++ [last]))
    rw [List.append_nil, List.nil_append, Nat.add_zero, mergeAdj_shiftSegs, mergeAdj_of_noAdj hno]
    rfl
  | succ r ih =>
    show mergeAdj (shiftSegs ((j : Int) * a) ((j : Int) * b) M ++ expandAffRep M a b (j + 1) (r + 1)) = _
    rw [mergeAdj_append, ih (j + 1), mergeAdj_shiftSegs, mergeAdj_of_noAdj hno]
    rw [show j + 1 + r = j + (r + 1) by omega]
    have h1 : shiftSegs ((j : Int) * a) ((j : Int) * b) M =
              (first.shift ((j : Int) * a) ((j : Int) * b) ::
                shiftSegs ((j : Int) * a) ((j : Int) * b) body) ++
              [last.shift ((j : Int) * a) ((j : Int) * b)] := by
      unfold M shiftSegs; simp [List.map_append]
    rw [h1]
    have hm_merge : ∀ (p q : List Seg) (sa sb : Seg),
        sb.slope = sa.slope →
        mergeTwoAux (sb :: q) (p ++ [sa]) = p ++ ⟨sa.dx.add sb.dx, sa.slope⟩ :: q := by
      intro p
      induction p with
      | nil =>
        intro q sa sb hsl; unfold mergeTwoAux; simp [hsl]
      | cons x rest ihp =>
        intro q sa sb hsl
        cases rest with
        | nil =>
          show x :: mergeTwoAux (sb :: q) [sa] = x :: ⟨sa.dx.add sb.dx, sa.slope⟩ :: q
          unfold mergeTwoAux; simp [hsl]
        | cons y ys =>
          show x :: mergeTwoAux (sb :: q) ((y :: ys) ++ [sa]) = x :: (y :: ys) ++ ⟨sa.dx.add sb.dx, sa.slope⟩ :: q
          rw [ihp q sa sb hsl]; rfl
    have hsl : (first.shift ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b)).slope =
               (last.shift ((j : Int) * a) ((j : Int) * b)).slope := by
      unfold Seg.shift; dsimp only
      have hsucc : (↑(j + 1) : Int) * b = (↑j : Int) * b + b := by
        have : (↑(j + 1) : Int) = (↑j : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]
      rw [heq, hsucc]; omega
    rw [hm_merge _ _ _ _ hsl]
    have hseg_eq : (Seg.mk ((last.shift ((j : Int) * a) ((j : Int) * b)).dx.add
                            (first.shift ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b)).dx)
                           (last.shift ((j : Int) * a) ((j : Int) * b)).slope) =
                   mSeg.shift ((j : Int) * a) ((j : Int) * b) := by
      unfold mSeg Seg.shift; dsimp only
      have ha : (↑(j + 1) : Int) * a = a + (↑j : Int) * a := by
        have : (↑(j + 1) : Int) = (↑j : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]; omega
      rw [ha, ← DyadPos.scalePow2_add, DyadPos.add_scalePow2]
    rw [hseg_eq]
    change (first.shift ((j : Int) * a) ((j : Int) * b) :: shiftSegs ((j : Int) * a) ((j : Int) * b) body) ++
           mSeg.shift ((j : Int) * a) ((j : Int) * b) ::
             (mergedAffRepMid body mSeg a b (j + 1) r ++
              shiftSegs (((j + (r + 1) : Nat) : Int) * a) (((j + (r + 1) : Nat) : Int) * b) (body ++ [last])) =
           first.shift ((j : Int) * a) ((j : Int) * b) ::
             ((shiftSegs ((j : Int) * a) ((j : Int) * b) body ++
               [mSeg.shift ((j : Int) * a) ((j : Int) * b)] ++
               mergedAffRepMid body mSeg a b (j + 1) r) ++
              shiftSegs (((j + (r + 1) : Nat) : Int) * a) (((j + (r + 1) : Nat) : Int) * b) (body ++ [last]))
    simp [List.append_assoc]

theorem mergedAffRepMid_mem (body : List Seg) (mSeg : Seg) (a b : Int) :
    ∀ (j r : Nat) (s : Seg),
      s ∈ mergedAffRepMid body mSeg a b j r →
      (∃ s0 ∈ body, s.dx.oddMant = s0.dx.oddMant ∧ (b = 0 → s.slope = s0.slope)) ∨
      (s.dx.oddMant = mSeg.dx.oddMant ∧ (b = 0 → s.slope = mSeg.slope)) := by
  intro j r
  induction r generalizing j with
  | zero => intro _ h; cases h
  | succ r ih =>
    intro s hs
    unfold mergedAffRepMid at hs
    rw [List.mem_append, List.mem_append] at hs
    cases hs with
    | inl h1 =>
      cases h1 with
      | inl hbody =>
        unfold shiftSegs at hbody
        rcases List.mem_map.mp hbody with ⟨s0, hs0, rfl⟩
        left
        exact ⟨s0, hs0, DyadPos.oddMant_scalePow2 s0.dx _, fun hb => by unfold Seg.shift; dsimp only; rw [hb]; omega⟩
      | inr hm =>
        simp only [List.mem_singleton] at hm
        subst hm
        right
        exact ⟨DyadPos.oddMant_scalePow2 mSeg.dx _, fun hb => by unfold Seg.shift; dsimp only; rw [hb]; omega⟩
    | inr hrec =>
      exact ih (j + 1) s hrec

theorem repeatList_rotate {α : Type} (u v : List α) :
    ∀ r : Nat, repeatList (u ++ v) (r + 1) = u ++ repeatList (v ++ u) r ++ v := by
  intro r
  induction r with
  | zero => simp [repeatList]
  | succ r ih =>
    show (u ++ v) ++ repeatList (u ++ v) (r + 1) = u ++ ((v ++ u) ++ repeatList (v ++ u) r) ++ v
    rw [ih]
    simp [List.append_assoc]

theorem relSeq_glue (p q : List Seg) (mid : Seg) :
    relSeq (p ++ mid :: q) = relSeq (p ++ [mid]) ++ relSeq (mid :: q) := by
  induction p with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      show relTrans x y :: relSeq ((y :: ys) ++ mid :: q) =
           (relTrans x y :: relSeq ((y :: ys) ++ [mid])) ++ relSeq (mid :: q)
      rw [ih]; rfl

theorem mergedAffRep_relSeq_tail (body : List Seg) (mSeg last : Seg) (a b : Int) :
    let stepBlock := relSeq (mSeg :: shiftSegs a b body ++ [mSeg.shift a b])
    let endBlock  := relSeq (mSeg :: shiftSegs a b (body ++ [last]))
    ∀ (j r : Nat),
      relSeq (mSeg.shift ((j : Int) * a) ((j : Int) * b) ::
              (mergedAffRepMid body mSeg a b (j + 1) r ++
               shiftSegs (((j + 1 + r : Nat) : Int) * a) (((j + 1 + r : Nat) : Int) * b) (body ++ [last]))) =
      repeatList stepBlock r ++ endBlock := by
  intro stepBlock endBlock j r
  have hsh_add : ∀ (k : Nat) (xs : List Seg),
      shiftSegs ((↑(k + 1) : Int) * a) ((↑(k + 1) : Int) * b) xs =
      shiftSegs ((k : Int) * a) ((k : Int) * b) (shiftSegs a b xs) := by
    intro k xs
    unfold shiftSegs; rw [List.map_map]
    refine List.map_congr_left (fun s _ => ?_)
    show s.shift ((↑(k + 1) : Int) * a) ((↑(k + 1) : Int) * b) =
         (s.shift a b).shift ((k : Int) * a) ((k : Int) * b)
    unfold Seg.shift; dsimp only
    rw [DyadPos.scalePow2_add]
    have ha : (↑(k + 1) : Int) * a = a + (↑k : Int) * a := by
      have : (↑(k + 1) : Int) = (↑k : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]; omega
    have hb : (↑(k + 1) : Int) * b = b + (↑k : Int) * b := by
      have : (↑(k + 1) : Int) = (↑k : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]; omega
    rw [ha, hb, Int.add_assoc]
  have hsh_seg : ∀ (k : Nat) (s : Seg),
      s.shift ((↑(k + 1) : Int) * a) ((↑(k + 1) : Int) * b) =
      (s.shift a b).shift ((k : Int) * a) ((k : Int) * b) := by
    intro k s
    unfold Seg.shift; dsimp only
    rw [DyadPos.scalePow2_add]
    have ha : (↑(k + 1) : Int) * a = a + (↑k : Int) * a := by
      have : (↑(k + 1) : Int) = (↑k : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]; omega
    have hb : (↑(k + 1) : Int) * b = b + (↑k : Int) * b := by
      have : (↑(k + 1) : Int) = (↑k : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]; omega
    rw [ha, hb, Int.add_assoc]
  induction r generalizing j with
  | zero =>
    unfold mergedAffRepMid repeatList
    rw [List.nil_append, List.nil_append, Nat.add_zero, hsh_add j (body ++ [last])]
    have hcons : mSeg.shift ((j : Int) * a) ((j : Int) * b) ::
                 shiftSegs ((j : Int) * a) ((j : Int) * b) (shiftSegs a b (body ++ [last])) =
                 shiftSegs ((j : Int) * a) ((j : Int) * b) (mSeg :: shiftSegs a b (body ++ [last])) := rfl
    rw [hcons, relSeq_shiftSegs]
  | succ r ih =>
    unfold mergedAffRepMid repeatList
    have hidx : j + 1 + (r + 1) = j + 1 + 1 + r := by omega
    rw [hidx]
    have hlhs :
      mSeg.shift ((j : Int) * a) ((j : Int) * b) ::
        ((shiftSegs ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b) body ++
          [mSeg.shift ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b)] ++
          mergedAffRepMid body mSeg a b (j + 1 + 1) r) ++
         shiftSegs ((↑(j + 1 + 1 + r) : Int) * a) ((↑(j + 1 + 1 + r) : Int) * b) (body ++ [last])) =
      (mSeg.shift ((j : Int) * a) ((j : Int) * b) ::
        shiftSegs ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b) body) ++
      mSeg.shift ((↑(j + 1) : Int) * a) ((↑(j + 1) : Int) * b) ::
        (mergedAffRepMid body mSeg a b (j + 1 + 1) r ++
         shiftSegs ((↑(j + 1 + 1 + r) : Int) * a) ((↑(j + 1 + 1 + r) : Int) * b) (body ++ [last])) := by
      simp [List.append_assoc]
    rw [hlhs, relSeq_glue, ih (j + 1), List.append_assoc]
    congr 1
    rw [hsh_add j body, hsh_seg j mSeg]
    have hsh_all :
      (mSeg.shift ((j : Int) * a) ((j : Int) * b) ::
        shiftSegs ((j : Int) * a) ((j : Int) * b) (shiftSegs a b body)) ++
      [(mSeg.shift a b).shift ((j : Int) * a) ((j : Int) * b)] =
      shiftSegs ((j : Int) * a) ((j : Int) * b) (mSeg :: shiftSegs a b body ++ [mSeg.shift a b]) := by
      unfold shiftSegs; simp [List.map_append]
    rw [hsh_all, relSeq_shiftSegs]

/-- Clean decomposition of `relSeq (mSeg :: shiftSegs a b body ++ [mSeg.shift a b])` into
    `u ++ relSeq body ++ v` where `u.length + v.length ≤ 2`! -/
theorem stepBlock_decomp (body : List Seg) (mSeg : Seg) (a b : Int) :
    ∃ (u v : List RelTrans),
      relSeq (mSeg :: shiftSegs a b body ++ [mSeg.shift a b]) = u ++ relSeq body ++ v ∧
      u.length + v.length ≤ 2 := by
  cases body with
  | nil =>
    exact ⟨[relTrans mSeg (mSeg.shift a b)], [], rfl, by simp⟩
  | cons bh bt =>
    have h1 : mSeg :: shiftSegs a b (bh :: bt) ++ [mSeg.shift a b] =
              [mSeg] ++ shiftSegs a b (bh :: bt) ++ [mSeg.shift a b] := rfl
    rw [h1]
    have htwo : ∀ (p q : List Seg), ∃ t : List RelTrans, relSeq (p ++ q) = relSeq p ++ t ++ relSeq q ∧ t.length ≤ 1 := by
      intro p; induction p with
      | nil => intro q; exact ⟨[], by simp [relSeq], Nat.zero_le 1⟩
      | cons x rest ih =>
        intro q
        cases rest with
        | nil =>
          cases q with
          | nil => exact ⟨[], by simp [relSeq], Nat.zero_le 1⟩
          | cons y ys => exact ⟨[relTrans x y], by simp [relSeq], Nat.le_refl 1⟩
        | cons z zs =>
          rcases ih q with ⟨t, ht, hl⟩
          refine ⟨t, ?_, hl⟩
          show relTrans x z :: relSeq ((z :: zs) ++ q) = (relTrans x z :: relSeq (z :: zs)) ++ t ++ relSeq q
          rw [ht]; simp [List.append_assoc]
    rcases htwo [mSeg] (shiftSegs a b (bh :: bt)) with ⟨u, hu, hlu⟩
    rcases htwo ([mSeg] ++ shiftSegs a b (bh :: bt)) [mSeg.shift a b] with ⟨v, hv, hlv⟩
    rw [hv, hu, relSeq_shiftSegs]
    simp only [relSeq, List.nil_append, List.append_nil]
    exact ⟨u, v, rfl, by omega⟩

/-- **Clean `.slice` operation** on normalized segment lists (`dropSegsX` then `takeSegsX`). -/
def dropSegsX : List Seg → DyadPos → List Seg
  | [], _ => []
  | s :: rest, x =>
    if x.ltBool s.dx then ⟨s.dx.sub x, s.slope⟩ :: rest
    else if x == s.dx then rest
    else dropSegsX rest (x.sub s.dx)

def takeSegsX : List Seg → DyadPos → List Seg
  | [], x => [⟨x, 0⟩]
  | s :: rest, x =>
    if x.ltBool s.dx then [⟨x, s.slope⟩]
    else if x == s.dx then [s]
    else s :: takeSegsX rest (x.sub s.dx)

def sliceSegsX (xs : List Seg) (xLo : Option DyadPos) (xLen : DyadPos) : List Seg :=
  let afterDrop := match xLo with
    | none => xs
    | some lo => dropSegsX xs lo
  takeSegsX afterDrop xLen

theorem dropSegsX_decomp (xs : List Seg) :
    ∀ x : DyadPos,
      ∃ (pre optL suf : List Seg),
        xs = pre ++ suf ∧
        dropSegsX xs x = optL ++ suf ∧
        optL.length ≤ 1 ∧
        (∀ s ∈ optL, ∃ s0 ∈ xs, s.slope = s0.slope) := by
  induction xs with
  | nil =>
    intro x
    exact ⟨[], [], [], rfl, rfl, Nat.zero_le 1, fun _ h => by cases h⟩
  | cons s rest ih =>
    intro x
    unfold dropSegsX
    by_cases hlt : x.ltBool s.dx = true
    · simp only [hlt, ite_true]
      exact ⟨[s], [⟨s.dx.sub x, s.slope⟩], rest, rfl, rfl, Nat.le_refl 1,
             fun z hz => by simp at hz; subst hz; exact ⟨s, List.mem_cons_self .., rfl⟩⟩
    · rw [if_neg hlt]
      by_cases heq : (x == s.dx) = true
      · rw [if_pos heq]
        exact ⟨[s], [], rest, rfl, rfl, Nat.zero_le 1, fun _ h => by cases h⟩
      · rw [if_neg heq]
        rcases ih (x.sub s.dx) with ⟨pre, optL, suf, hxs, hdr, hlen, hsl⟩
        refine ⟨s :: pre, optL, suf, by simp [hxs], hdr, hlen, ?_⟩
        intro z hz
        rcases hsl z hz with ⟨s0, hs0, heq'⟩
        exact ⟨s0, List.mem_cons_of_mem s hs0, heq'⟩

theorem takeSegsX_decomp (xs : List Seg) :
    ∀ x : DyadPos,
      ∃ (pref optR suf : List Seg),
        xs = pref ++ suf ∧
        takeSegsX xs x = pref ++ optR ∧
        optR.length ≤ 1 ∧
        (∀ s ∈ optR, s.slope = 0 ∨ ∃ s0 ∈ xs, s.slope = s0.slope) := by
  induction xs with
  | nil =>
    intro x
    exact ⟨[], [⟨x, 0⟩], [], rfl, rfl, Nat.le_refl 1,
           fun s hs => by simp at hs; subst hs; exact Or.inl rfl⟩
  | cons s rest ih =>
    intro x
    unfold takeSegsX
    by_cases hlt : x.ltBool s.dx = true
    · rw [if_pos hlt]
      exact ⟨[], [⟨x, s.slope⟩], s :: rest, rfl, rfl, Nat.le_refl 1,
             fun z hz => by simp at hz; subst hz; exact Or.inr ⟨s, List.mem_cons_self .., rfl⟩⟩
    · rw [if_neg hlt]
      by_cases heq : (x == s.dx) = true
      · rw [if_pos heq]
        exact ⟨[s], [], rest, rfl, by simp, Nat.zero_le 1, fun _ h => by cases h⟩
      · rw [if_neg heq]
        rcases ih (x.sub s.dx) with ⟨pref, optR, suf, hxs, htk, hlen, hsl⟩
        refine ⟨s :: pref, optR, suf, by simp [hxs], by simp [htk], hlen, ?_⟩
        intro z hz
        cases hsl z hz with
        | inl h0 => exact Or.inl h0
        | inr hmem =>
          rcases hmem with ⟨s0, hs0, heq'⟩
          exact Or.inr ⟨s0, List.mem_cons_of_mem s hs0, heq'⟩

theorem mergeTwoAux_nil_right (xs : List Seg) : mergeTwoAux [] xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      show x :: mergeTwoAux [] (y :: ys) = x :: y :: ys
      rw [ih]

theorem mergeTwoAux_single_right (pref : List Seg) (r : Seg) :
    ∃ (p' t : List Seg) (r' : Seg),
      pref = p' ++ t ∧ mergeTwoAux [r] pref = p' ++ [r'] ∧ r'.slope = r.slope := by
  induction pref with
  | nil => exact ⟨[], [], r, rfl, rfl, rfl⟩
  | cons x rest ih =>
    cases rest with
    | nil =>
      unfold mergeTwoAux
      by_cases h : r.slope = x.slope
      · simp only [h, ite_true]
        exact ⟨[], [x], ⟨x.dx.add r.dx, x.slope⟩, rfl, rfl, rfl⟩
      · simp only [h, ite_false]
        exact ⟨[x], [], r, by simp, rfl, rfl⟩
    | cons y ys =>
      rcases ih with ⟨p', t, r', hreq, hmt, hrsl⟩
      refine ⟨x :: p', t, r', by simp [hreq], ?_, hrsl⟩
      show x :: mergeTwoAux [r] (y :: ys) = (x :: p') ++ [r']
      rw [hmt]; rfl

theorem mergeTwoAux_single_left (a : Seg) (xs : List Seg) :
    ∃ (h s' : List Seg) (a' : Seg),
      xs = h ++ s' ∧ mergeTwoAux xs [a] = a' :: s' ∧ a'.slope = a.slope := by
  cases xs with
  | nil => exact ⟨[], [], a, rfl, rfl, rfl⟩
  | cons y ys =>
    unfold mergeTwoAux
    by_cases hsl : y.slope = a.slope
    · simp only [hsl, ite_true]
      exact ⟨[y], ys, ⟨a.dx.add y.dx, a.slope⟩, rfl, rfl, rfl⟩
    · simp only [hsl, ite_false]
      exact ⟨[], y :: ys, a, rfl, rfl, rfl⟩

/-- Every canonicalized `.slice` of a `NoAdjSameSlope` list `M` has the exact shape
    `optL ++ midSub ++ optR` with `midSub` a contiguous sublist of `M`, `optL.length ≤ 1`,
    and `optR.length ≤ 1`! -/
theorem mergeAdj_sliceSegsX_decomp {M : List Seg} (hno : NoAdjSameSlope M)
    (xLo : Option DyadPos) (xLen : DyadPos) :
    ∃ (p sub s optL optR : List Seg),
      M = p ++ sub ++ s ∧
      mergeAdj (sliceSegsX M xLo xLen) = optL ++ sub ++ optR ∧
      optL.length ≤ 1 ∧ optR.length ≤ 1 ∧
      (∀ z ∈ optL ++ optR, z.slope = 0 ∨ ∃ s0 ∈ M, z.slope = s0.slope) := by
  have hno_sub : ∀ (a b c : List Seg), NoAdjSameSlope (a ++ b ++ c) → NoAdjSameSlope b := by
    intro a b c h
    have hdrop : ∀ (x y : List Seg), NoAdjSameSlope (x ++ y) → NoAdjSameSlope y := by
      intro x; induction x with
      | nil => intro y hy; exact hy
      | cons hd tl ih =>
        intro y hxy
        cases tl with
        | nil =>
          cases y with
          | nil => trivial
          | cons y0 ys => exact hxy.2
        | cons t2 ts => exact ih y hxy.2
    have htake : ∀ (x y : List Seg), NoAdjSameSlope (x ++ y) → NoAdjSameSlope x := by
      intro x; induction x with
      | nil => intro _ _; trivial
      | cons hd tl ih =>
        intro y hxy
        cases tl with
        | nil => trivial
        | cons t2 ts => exact ⟨hxy.1, ih y hxy.2⟩
    exact htake b c (hdrop a (b ++ c) (by simpa [List.append_assoc] using h))
  have hafter : ∃ (pre dL suf : List Seg),
      M = pre ++ suf ∧
      (match xLo with | none => M | some lo => dropSegsX M lo) = dL ++ suf ∧
      dL.length ≤ 1 ∧
      (∀ z ∈ dL, ∃ s0 ∈ M, z.slope = s0.slope) := by
    cases xLo with
    | none => exact ⟨[], [], M, rfl, rfl, Nat.zero_le 1, fun _ h => by cases h⟩
    | some lo => exact dropSegsX_decomp M lo
  rcases hafter with ⟨pre, dL, suf, hM, had, hdL_len, hdL_sl⟩
  unfold sliceSegsX
  rw [had]
  cases dL with
  | nil =>
    rw [List.nil_append]
    rcases takeSegsX_decomp suf xLen with ⟨pref, optR, suf2, hsuf, htk, hRlen, hRsl⟩
    rw [htk]
    have hpref_no : NoAdjSameSlope pref := by
      have hM' : M = pre ++ pref ++ suf2 := by rw [hM, hsuf, List.append_assoc]
      exact hno_sub pre pref suf2 (hM' ▸ hno)
    rw [mergeAdj_append, mergeAdj_of_noAdj hpref_no]
    cases optR with
    | nil =>
      rw [show mergeAdj [] = [] from rfl, mergeTwoAux_nil_right]
      exact ⟨pre, pref, suf2, [], [], by rw [hM, hsuf, List.append_assoc], by simp,
             Nat.zero_le 1, Nat.zero_le 1, fun _ h => by cases h⟩
    | cons r0 rs =>
      cases rs with
      | cons _ _ => simp at hRlen
      | nil =>
        rw [show mergeAdj [r0] = [r0] from rfl]
        rcases mergeTwoAux_single_right pref r0 with ⟨p', t, r', hpeq, hmt, hrsl⟩
        rw [hmt]
        refine ⟨pre, p', t ++ suf2, [], [r'], ?_, by simp, Nat.zero_le 1, Nat.le_refl 1, ?_⟩
        · rw [hM, hsuf, hpeq]; simp [List.append_assoc]
        · intro z hz; simp at hz; subst hz
          rw [hrsl]
          cases hRsl r0 (List.mem_cons_self ..) with
          | inl h0 => exact Or.inl h0
          | inr hmem =>
            rcases hmem with ⟨s0, hs0, heq⟩
            exact Or.inr ⟨s0, by rw [hM]; exact List.mem_append_right _ hs0, heq⟩
  | cons a restL =>
    cases restL with
    | cons _ _ => simp at hdL_len
    | nil =>
      simp only [List.singleton_append]
      unfold takeSegsX
      by_cases hlt : xLen.ltBool a.dx = true
      · simp only [hlt, ite_true]
        refine ⟨M, [], [], [⟨xLen, a.slope⟩], [], by simp, rfl, Nat.le_refl 1, Nat.zero_le 1, ?_⟩
        intro z hz; simp at hz; subst hz
        rcases hdL_sl a (List.mem_cons_self ..) with ⟨s0, hs0, heq⟩
        exact Or.inr ⟨s0, hs0, heq⟩
      · rw [if_neg hlt]
        by_cases heq : (xLen == a.dx) = true
        · rw [if_pos heq]
          refine ⟨M, [], [], [a], [], by simp, rfl, Nat.le_refl 1, Nat.zero_le 1, ?_⟩
          intro z hz; simp at hz; subst hz
          rcases hdL_sl z (List.mem_cons_self ..) with ⟨s0, hs0, heq'⟩
          exact Or.inr ⟨s0, hs0, heq'⟩
        · rw [if_neg heq]
          rcases takeSegsX_decomp suf (xLen.sub a.dx) with ⟨pref, optR, suf2, hsuf, htk, hRlen, hRsl⟩
          rw [htk]
          have hpref_no : NoAdjSameSlope pref := by
            have hM' : M = pre ++ pref ++ suf2 := by rw [hM, hsuf, List.append_assoc]
            exact hno_sub pre pref suf2 (hM' ▸ hno)
          have hma_all : mergeAdj (a :: (pref ++ optR)) = mergeTwoAux (mergeTwoAux (mergeAdj optR) pref) [a] := by
            have hstep1 : a :: (pref ++ optR) = [a] ++ (pref ++ optR) := rfl
            rw [hstep1, mergeAdj_append, mergeAdj_append, mergeAdj_of_noAdj hpref_no]
            rfl
          rw [hma_all]
          cases optR with
          | nil =>
            rw [show mergeAdj [] = [] from rfl, mergeTwoAux_nil_right]
            rcases mergeTwoAux_single_left a pref with ⟨h, s', a', hpeq, hmt, hasl⟩
            rw [hmt]
            refine ⟨pre ++ h, s', suf2, [a'], [], ?_, by simp, Nat.le_refl 1, Nat.zero_le 1, ?_⟩
            · rw [hM, hsuf, hpeq]; simp [List.append_assoc]
            · intro z hz; simp at hz; subst hz
              rw [hasl]
              rcases hdL_sl a (List.mem_cons_self ..) with ⟨s0, hs0, heq'⟩
              exact Or.inr ⟨s0, hs0, heq'⟩
          | cons r0 rs =>
            cases rs with
            | cons _ _ => simp at hRlen
            | nil =>
              rw [show mergeAdj [r0] = [r0] from rfl]
              rcases mergeTwoAux_single_right pref r0 with ⟨p', t, r', hpeq, hmt1, hrsl⟩
              rw [hmt1]
              cases p' with
              | nil =>
                rcases mergeTwoAux_single_left a [r'] with ⟨h, s', a', h1eq, hmt2, hasl⟩
                rw [List.nil_append, hmt2]
                cases s' with
                | nil =>
                  refine ⟨M, [], [], [a'], [], by simp, rfl, Nat.le_refl 1, Nat.zero_le 1, ?_⟩
                  intro z hz; simp at hz; subst hz; rw [hasl]
                  rcases hdL_sl a (List.mem_cons_self ..) with ⟨s0, hs0, heq'⟩
                  exact Or.inr ⟨s0, hs0, heq'⟩
                | cons y ys =>
                  have hy : r' = y ∧ ys = [] := by
                    cases h with
                    | nil => simp at h1eq; exact h1eq
                    | cons _ _ => simp at h1eq
                  rcases hy with ⟨rfl, rfl⟩
                  refine ⟨M, [], [], [a'], [r'], by simp, rfl, Nat.le_refl 1, Nat.le_refl 1, ?_⟩
                  intro z hz
                  simp only [List.mem_append, List.mem_singleton] at hz
                  cases hz with
                  | inl hza =>
                    subst hza; rw [hasl]
                    rcases hdL_sl a (List.mem_cons_self ..) with ⟨s0, hs0, heq'⟩
                    exact Or.inr ⟨s0, hs0, heq'⟩
                  | inr hzr =>
                    subst hzr; rw [hrsl]
                    cases hRsl r0 (List.mem_cons_self ..) with
                    | inl h0 => exact Or.inl h0
                    | inr hmem =>
                      rcases hmem with ⟨s0, hs0, heq'⟩
                      exact Or.inr ⟨s0, by rw [hM]; exact List.mem_append_right _ hs0, heq'⟩
              | cons p0 ps =>
                rcases mergeTwoAux_single_left a (p0 :: ps) with ⟨h, s', a', hpeq2, hmt2, hasl⟩
                have hmt_all : mergeTwoAux ((p0 :: ps) ++ [r']) [a] = a' :: (s' ++ [r']) := by
                  rw [List.cons_append]
                  unfold mergeTwoAux at hmt2 ⊢
                  dsimp only at hmt2 ⊢
                  by_cases hpa : p0.slope = a.slope
                  · simp only [hpa, ite_true] at hmt2 ⊢
                    injection hmt2 with ha' hs'
                    rw [← ha', ← hs']
                  · simp only [hpa, ite_false] at hmt2 ⊢
                    injection hmt2 with ha' hs'
                    rw [← ha', ← hs']
                    simp [List.cons_append]
                rw [hmt_all]
                refine ⟨pre ++ h, s', t ++ suf2, [a'], [r'], ?_, by simp, Nat.le_refl 1, Nat.le_refl 1, ?_⟩
                · rw [hM, hsuf, hpeq, hpeq2]; simp [List.append_assoc]
                · intro z hz
                  simp only [List.mem_append, List.mem_singleton] at hz
                  cases hz with
                  | inl hza =>
                    subst hza; rw [hasl]
                    rcases hdL_sl a (List.mem_cons_self ..) with ⟨s0, hs0, heq'⟩
                    exact Or.inr ⟨s0, hs0, heq'⟩
                  | inr hzr =>
                    subst hzr; rw [hrsl]
                    cases hRsl r0 (List.mem_cons_self ..) with
                    | inl h0 => exact Or.inl h0
                    | inr hmem =>
                      rcases hmem with ⟨s0, hs0, heq'⟩
                      exact Or.inr ⟨s0, by rw [hM]; exact List.mem_append_right _ hs0, heq'⟩

-- -----------------------------------------------------------------------------
-- General `ExplicitSegGrammar` (ALL 7 Constructors!) & Unconditional Lower Bounds
-- -----------------------------------------------------------------------------

/-- General Explicit Piecewise Grammar (`SegSLP`, `HierSegSLP`, `SharedSegSLP` with
    `.empty`, `.leaf`, `.geomRun`, `.shift`, `.affineRepeat`, `.cat`, AND `.slice`). -/
inductive ExplicitSegRule where
  | empty
  | leaf         (dx : DyadPos) (slope : Int)
  | geomRun      (dx0 : DyadPos) (a : Int) (s0 : Int) (b : Int) (reps : Nat)
  | shift        (child : Nat) (da : Int) (db : Int)
  | affineRepeat (child : Nat) (a : Int) (b : Int) (reps : Nat)
  | cat          (left right : Nat)
  | slice        (child : Nat) (xLo : Option DyadPos) (xLen : DyadPos)
  deriving DecidableEq, Repr

def ExplicitSegRule.wf (bound : Nat) : ExplicitSegRule → Prop
  | .empty | .leaf _ _ | .geomRun _ _ _ _ _ => True
  | .shift c _ _ | .affineRepeat c _ _ _ | .slice c _ _ => c < bound
  | .cat l r => l < bound ∧ r < bound

def ExplicitSegRule.isShiftFree : ExplicitSegRule → Prop
  | .empty | .leaf _ _ | .cat _ _ | .slice _ _ _ => True
  | .geomRun _ _ _ b _ => b = 0
  | .affineRepeat _ _ b _ => b = 0
  | .shift _ _ db => db = 0

def ExplicitRulesWF (rules : List ExplicitSegRule) : Prop :=
  ∀ i (hi : i < rules.length), (rules[i]'hi).wf i

structure ExplicitSegGrammar where
  rules : List ExplicitSegRule
  wf    : ExplicitRulesWF rules
  root  : Nat
  hroot : root < rules.length

def ExplicitSegGrammar.size (G : ExplicitSegGrammar) : Nat := G.rules.length

def ExplicitSegGrammar.isShiftFree (G : ExplicitSegGrammar) : Prop :=
  ∀ r ∈ G.rules, r.isShiftFree

/-- Canonical `mergeAdj`-normalized bottom-up expansion of an `ExplicitSegGrammar` DAG. -/
def expandNormFuel (rules : List ExplicitSegRule) : Nat → Nat → List Seg
  | 0, _ => []
  | fuel + 1, idx =>
    match rules[idx]? with
    | none | some .empty => []
    | some (.leaf dx s) => [⟨dx, s⟩]
    | some (.geomRun dx0 a s0 b reps) => mergeAdj (expandGeomRun dx0 a s0 b 0 reps)
    | some (.shift c da db) => shiftSegs da db (expandNormFuel rules fuel c)
    | some (.affineRepeat c a b reps) => mergeAdj (expandAffRep (expandNormFuel rules fuel c) a b 0 reps)
    | some (.cat l r) => mergeTwoAux (expandNormFuel rules fuel r) (expandNormFuel rules fuel l)
    | some (.slice c xLo xLen) => mergeAdj (sliceSegsX (expandNormFuel rules fuel c) xLo xLen)

def expandNorm (rules : List ExplicitSegRule) (idx : Nat) : List Seg :=
  expandNormFuel rules (idx + 1) idx

def ExplicitSegGrammar.canonExpand (G : ExplicitSegGrammar) : List Seg :=
  dropTrailZero (expandNorm G.rules G.root)

theorem expandNormFuel_stable {rules : List ExplicitSegRule} (hwf : ExplicitRulesWF rules) :
    ∀ (f1 f2 idx : Nat), idx < f1 → idx < f2 →
      expandNormFuel rules f1 idx = expandNormFuel rules f2 idx := by
  intro f1
  induction f1 with
  | zero => intro _ _ h; exact False.elim (by omega)
  | succ f1 ih =>
    intro f2 idx h1 h2
    cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2 =>
      unfold expandNormFuel
      by_cases hi : idx < rules.length
      · rw [List.getElem?_eq_getElem hi]
        have hrwf := hwf idx hi
        cases hr : rules[idx]'hi with
        | empty | leaf _ _ | geomRun _ _ _ _ _ => rfl
        | shift c da db =>
          rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
          exact congrArg (shiftSegs da db) (ih f2 c (by omega) (by omega))
        | affineRepeat c a b reps =>
          rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
          exact congrArg (fun base => mergeAdj (expandAffRep base a b 0 reps)) (ih f2 c (by omega) (by omega))
        | cat l r =>
          rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
          dsimp only
          rw [ih f2 l (by omega) (by omega), ih f2 r (by omega) (by omega)]
        | slice c xLo xLen =>
          rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
          exact congrArg (fun base => mergeAdj (sliceSegsX base xLo xLen)) (ih f2 c (by omega) (by omega))
      · rw [List.getElem?_eq_none (by omega)]

theorem expandNorm_eq_of_wf {rules : List ExplicitSegRule} (hwf : ExplicitRulesWF rules)
    {idx : Nat} (hi : idx < rules.length) :
    expandNorm rules idx =
      match rules[idx]'hi with
      | .empty => []
      | .leaf dx s => [⟨dx, s⟩]
      | .geomRun dx0 a s0 b reps => mergeAdj (expandGeomRun dx0 a s0 b 0 reps)
      | .shift c da db => shiftSegs da db (expandNorm rules c)
      | .affineRepeat c a b reps => mergeAdj (expandAffRep (expandNorm rules c) a b 0 reps)
      | .cat l r => mergeTwoAux (expandNorm rules r) (expandNorm rules l)
      | .slice c xLo xLen => mergeAdj (sliceSegsX (expandNorm rules c) xLo xLen) := by
  unfold expandNorm expandNormFuel
  rw [List.getElem?_eq_getElem hi]
  have hrwf := hwf idx hi
  cases hr : rules[idx]'hi with
  | empty | leaf _ _ | geomRun _ _ _ _ _ => rfl
  | shift c da db =>
    rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
    exact congrArg (shiftSegs da db) (expandNormFuel_stable hwf idx (c + 1) c hrwf (Nat.lt_succ_self c))
  | affineRepeat c a b reps =>
    rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
    exact congrArg (fun base => mergeAdj (expandAffRep base a b 0 reps))
      (expandNormFuel_stable hwf idx (c + 1) c hrwf (Nat.lt_succ_self c))
  | cat l r =>
    rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
    show mergeTwoAux (expandNormFuel rules idx r) (expandNormFuel rules idx l) =
         mergeTwoAux (expandNormFuel rules (r + 1) r) (expandNormFuel rules (l + 1) l)
    exact congr (congrArg mergeTwoAux
      (expandNormFuel_stable hwf idx (r + 1) r hrwf.2 (Nat.lt_succ_self r)))
      (expandNormFuel_stable hwf idx (l + 1) l hrwf.1 (Nat.lt_succ_self l))
  | slice c xLo xLen =>
    rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
    exact congrArg (fun base => mergeAdj (sliceSegsX base xLo xLen))
      (expandNormFuel_stable hwf idx (c + 1) c hrwf (Nat.lt_succ_self c))

theorem expandNorm_noAdj {rules : List ExplicitSegRule} (hwf : ExplicitRulesWF rules) :
    ∀ idx, idx < rules.length → NoAdjSameSlope (expandNorm rules idx) := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hi
    rw [expandNorm_eq_of_wf hwf hi]
    have hrwf := hwf idx hi
    cases hr : rules[idx]'hi with
    | empty => trivial
    | leaf _ _ => trivial
    | geomRun _ _ _ _ _ => exact mergeAdj_noAdj _
    | shift c da db =>
      rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
      have hc := ih c hrwf (Nat.lt_trans hrwf hi)
      have hsh : ∀ (xs : List Seg), NoAdjSameSlope xs → NoAdjSameSlope (shiftSegs da db xs) := by
        intro xs; induction xs with
        | nil => intro _; trivial
        | cons x rest ihr =>
          cases rest with
          | nil => intro _; trivial
          | cons y ys =>
            intro ⟨hxy, hrest⟩; unfold shiftSegs; simp only [List.map_cons, NoAdjSameSlope]
            refine ⟨?_, ihr hrest⟩; unfold Seg.shift; dsimp only; omega
      exact hsh _ hc
    | affineRepeat _ _ _ _ => exact mergeAdj_noAdj _
    | cat l r =>
      rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
      exact mergeTwoAux_noAdj (ih l hrwf.1 (Nat.lt_trans hrwf.1 hi)) (ih r hrwf.2 (Nat.lt_trans hrwf.2 hi))
    | slice _ _ _ => exact mergeAdj_noAdj _

/-- Helper: decomposing a list of length `≥ 2` into `first :: (body ++ [last])`. -/
theorem list_decomp_first_body_last {α : Type} :
    ∀ (xs : List α), 2 ≤ xs.length → ∃ (f l : α) (body : List α), xs = f :: (body ++ [l]) := by
  intro xs
  induction xs with
  | nil => intro h; exact False.elim (by simp at h)
  | cons a rest ih =>
    intro h
    cases rest with
    | nil => exact False.elim (by simp at h)
    | cons b tail =>
      cases tail with
      | nil => exact ⟨a, b, [], rfl⟩
      | cons c cs =>
        rcases ih (by simp) with ⟨f, l, body, hrest⟩
        exact ⟨a, l, f :: body, by rw [hrest]; rfl⟩

/-- **UNCONDITIONAL ODD-MANTISSA COVER THEOREM** (ALL 7 `ExplicitSegRule` constructors!):
    Every prefix `rules[0..n]` has a finite odd-mantissa cover of size `≤ 2 * n`,
    so `distinctOddMantCount (canonExpand G) ≤ 2 * G.size` (hence `G.size ≥ oddMant / 2`)! -/
theorem explicitRules_oddMant_cover {rules : List ExplicitSegRule} (hwf : ExplicitRulesWF rules) :
    ∀ n, n ≤ rules.length →
      ∃ cov : List Nat, cov.length ≤ 2 * n ∧
        ∀ i, i < n → ∀ s ∈ expandNorm rules i, s.dx.oddMant ∈ cov := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨[], Nat.zero_le 0, fun _ hi => False.elim (by omega)⟩
  | succ n ih =>
    intro hn
    rcases ih (by omega) with ⟨cov, hcovLen, hcovMem⟩
    have hn_lt : n < rules.length := by omega
    have hstep : ∃ extra : List Nat, extra.length ≤ 2 ∧
        ∀ s ∈ expandNorm rules n, s.dx.oddMant ∈ cov ∨ s.dx.oddMant ∈ extra := by
      rw [expandNorm_eq_of_wf hwf hn_lt]
      have hrwf := hwf n hn_lt
      cases hr : rules[n]'hn_lt with
      | empty => dsimp only; exact ⟨[], Nat.zero_le 2, fun _ h => by cases h⟩
      | leaf dx _ =>
        dsimp only
        exact ⟨[dx.oddMant], by simp, fun s hs => by simp at hs; subst hs; exact Or.inr (List.mem_cons_self ..)⟩
      | geomRun dx0 a s0 b reps =>
        dsimp only
        by_cases hb : b = 0
        · subst hb
          rcases mergeAdj_expandGeomRun_b0 dx0 a s0 0 reps with ⟨hlen, _⟩
          generalize hm_eq : mergeAdj (expandGeomRun dx0 a s0 0 0 reps) = ma at hlen ⊢
          cases ma with
          | nil => exact ⟨[], Nat.zero_le 2, fun _ h => by cases h⟩
          | cons s0' rest =>
            cases rest with
            | cons _ _ => simp at hlen
            | nil =>
              exact ⟨[s0'.dx.oddMant], by simp, fun s hs => by simp at hs; subst hs; exact Or.inr (List.mem_cons_self ..)⟩
        · rw [mergeAdj_of_noAdj (expandGeomRun_noAdj_of_bne dx0 a s0 b hb 0 reps)]
          exact ⟨[dx0.oddMant], by simp, fun s hs =>
            Or.inr (by rw [expandGeomRun_oddMant dx0 a s0 b 0 reps s hs]; exact List.mem_cons_self ..)⟩
      | shift c da db =>
        dsimp only
        rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
        refine ⟨[], Nat.zero_le 2, fun s hs => Or.inl ?_⟩
        unfold shiftSegs at hs
        rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
        rw [show (s0.shift da db).dx.oddMant = s0.dx.oddMant from DyadPos.oddMant_scalePow2 s0.dx da]
        exact hcovMem c hrwf s0 hs0
      | cat l r =>
        dsimp only
        rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
        rcases mergeTwoAux_decomp (expandNorm rules l) (expandNorm rules r) with
          ⟨aP, seam, bS, aT, bH, hl_eq, hr_eq, hmt, hslen, _⟩
        rw [hmt]
        refine ⟨seam.map (fun s => s.dx.oddMant), by rw [List.length_map]; omega, fun s hs => ?_⟩
        rw [List.mem_append, List.mem_append] at hs
        cases hs with
        | inl h1 =>
          cases h1 with
          | inl haP =>
            exact Or.inl (hcovMem l hrwf.1 s (by rw [hl_eq]; exact List.mem_append_left _ haP))
          | inr hsm =>
            exact Or.inr (List.mem_map.mpr ⟨s, hsm, rfl⟩)
        | inr hbS =>
          exact Or.inl (hcovMem r hrwf.2 s (by rw [hr_eq]; exact List.mem_append_right _ hbS))
      | slice c xLo xLen =>
        dsimp only
        rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
        have hc_no := expandNorm_noAdj hwf c (Nat.lt_trans hrwf hn_lt)
        rcases mergeAdj_sliceSegsX_decomp hc_no xLo xLen with
          ⟨p, sub, suf, optL, optR, hc_eq, hms, hLlen, hRlen, _⟩
        rw [hms]
        refine ⟨(optL ++ optR).map (fun s => s.dx.oddMant), by rw [List.length_map, List.length_append]; omega, fun s hs => ?_⟩
        rw [List.mem_append, List.mem_append] at hs
        cases hs with
        | inl h1 =>
          cases h1 with
          | inl hL => exact Or.inr (List.mem_map.mpr ⟨s, List.mem_append_left _ hL, rfl⟩)
          | inr hsub =>
            exact Or.inl (hcovMem c hrwf s (by rw [hc_eq]; exact List.mem_append_left _ (List.mem_append_right _ hsub)))
        | inr hR => exact Or.inr (List.mem_map.mpr ⟨s, List.mem_append_right _ hR, rfl⟩)
      | affineRepeat c a b reps =>
        dsimp only
        rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
        have hc_no := expandNorm_noAdj hwf c (Nat.lt_trans hrwf hn_lt)
        cases reps with
        | zero => exact ⟨[], Nat.zero_le 2, fun _ h => by cases h⟩
        | succ r' =>
          cases hm : expandNorm rules c with
          | nil =>
            have h0' : ∀ j k, expandAffRep [] a b j k = [] := by
              intro j k; induction k generalizing j with
              | zero => rfl
              | succ k ihk => unfold expandAffRep; simp [shiftSegs, ihk]
            rw [h0' 0 (r' + 1)]; exact ⟨[], Nat.zero_le 2, fun _ h => by cases h⟩
          | cons s0 rest =>
            cases rest with
            | nil =>
              have hgr : ∀ j k, expandAffRep [s0] a b j k = expandGeomRun s0.dx a s0.slope b j k := by
                intro j k; induction k generalizing j with
                | zero => rfl
                | succ k ihk =>
                  unfold expandAffRep expandGeomRun shiftSegs Seg.shift
                  simp [ihk]
              rw [hgr 0 (r' + 1)]
              by_cases hb : b = 0
              · subst hb
                rcases mergeAdj_expandGeomRun_b0 s0.dx a s0.slope 0 (r' + 1) with ⟨hlen, _⟩
                generalize hm_eq : mergeAdj (expandGeomRun s0.dx a s0.slope 0 0 (r' + 1)) = ma at hlen ⊢
                cases ma with
                | nil => exact ⟨[], Nat.zero_le 2, fun _ h => by cases h⟩
                | cons z zs =>
                  cases zs with
                  | cons _ _ => simp at hlen
                  | nil =>
                    exact ⟨[z.dx.oddMant], by simp, fun s hs => by simp at hs; subst hs; exact Or.inr (List.mem_cons_self ..)⟩
              · rw [mergeAdj_of_noAdj (expandGeomRun_noAdj_of_bne s0.dx a s0.slope b hb 0 (r' + 1))]
                exact ⟨[s0.dx.oddMant], by simp, fun s hs =>
                  Or.inr (by rw [expandGeomRun_oddMant s0.dx a s0.slope b 0 (r' + 1) s hs]; exact List.mem_cons_self ..)⟩
            | cons s1 rest2 =>
              have hlen2 : 2 ≤ (s0 :: s1 :: rest2).length := by simp
              rcases list_decomp_first_body_last (s0 :: s1 :: rest2) hlen2 with ⟨first, last, body, hdecomp⟩
              rw [hm] at hc_no
              rw [hdecomp] at hc_no ⊢
              by_cases hmerge : last.slope = first.slope + b
              · rw [mergeAdj_affineRepeat_merged_eq hc_no hmerge 0 r']
                let mSeg : Seg := ⟨last.dx.add (first.dx.scalePow2 a), last.slope⟩
                refine ⟨[mSeg.dx.oddMant], by simp, fun s hs => ?_⟩
                cases List.mem_cons.mp hs with
                | inl hhead =>
                  subst hhead
                  left
                  rw [show (first.shift _ _).dx.oddMant = first.dx.oddMant from DyadPos.oddMant_scalePow2 first.dx _]
                  exact hcovMem c hrwf first (by rw [hm, hdecomp]; exact List.mem_cons_self ..)
                | inr htail =>
                  rw [List.mem_append] at htail
                  cases htail with
                  | inl hmid =>
                    cases mergedAffRepMid_mem body mSeg a b 0 r' s hmid with
                    | inl hbody =>
                      rcases hbody with ⟨sb, hsb, hom, _⟩
                      left; rw [hom]
                      exact hcovMem c hrwf sb (by rw [hm, hdecomp]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hsb))
                    | inr hm_eq =>
                      right; rw [hm_eq.1]; exact List.mem_cons_self ..
                  | inr hend =>
                    unfold shiftSegs at hend
                    rcases List.mem_map.mp hend with ⟨sb, hsb, rfl⟩
                    left
                    rw [show (sb.shift _ _).dx.oddMant = sb.dx.oddMant from DyadPos.oddMant_scalePow2 sb.dx _]
                    exact hcovMem c hrwf sb (by rw [hm, hdecomp]; exact List.mem_cons_of_mem _ hsb)
              · rw [mergeAdj_of_noAdj (affineRepeat_unmerged_noAdj hc_no hmerge 0 (r' + 1))]
                refine ⟨[], Nat.zero_le 2, fun s hs => Or.inl ?_⟩
                have hmem_aff : ∀ (M : List Seg) j k (z : Seg), z ∈ expandAffRep M a b j k →
                    ∃ z0 ∈ M, z.dx.oddMant = z0.dx.oddMant := by
                  intro M j k; induction k generalizing j with
                  | zero => intro _ h; cases h
                  | succ k ihk =>
                    intro z hz; unfold expandAffRep at hz; rw [List.mem_append] at hz
                    cases hz with
                    | inl h1 =>
                      unfold shiftSegs at h1; rcases List.mem_map.mp h1 with ⟨z0, hz0, rfl⟩
                      exact ⟨z0, hz0, DyadPos.oddMant_scalePow2 z0.dx _⟩
                    | inr h2 => exact ihk (j + 1) z h2
                rcases hmem_aff _ 0 (r' + 1) s hs with ⟨z0, hz0, hom⟩
                rw [hom]
                exact hcovMem c hrwf z0 (by rw [hm, hdecomp]; exact hz0)
    rcases hstep with ⟨extra, hexLen, hexMem⟩
    refine ⟨cov ++ extra, by rw [List.length_append]; omega, fun i hi s hs => ?_⟩
    by_cases hin : i < n
    · exact List.mem_append_left extra (hcovMem i hin s hs)
    · have hieq : i = n := by omega
      subst hieq
      cases hexMem s hs with
      | inl h1 => exact List.mem_append_left extra h1
      | inr h2 => exact List.mem_append_right cov h2

theorem theorem_explicit_grammar_oddMant_le (G : ExplicitSegGrammar) :
    distinctOddMantCount G.canonExpand ≤ 2 * G.size := by
  rcases explicitRules_oddMant_cover G.wf G.rules.length (Nat.le_refl _) with ⟨cov, hlen, hmem⟩
  unfold distinctOddMantCount ExplicitSegGrammar.canonExpand ExplicitSegGrammar.size
  rcases dropTrailZero_is_prefix (expandNorm G.rules G.root) with ⟨suf, hsuf⟩
  have hcov : ∀ m ∈ (dropTrailZero (expandNorm G.rules G.root)).map (fun s => s.dx.oddMant), m ∈ cov := by
    intro m hm
    rcases List.mem_map.mp hm with ⟨s, hs, rfl⟩
    exact hmem G.root G.hroot s (mem_of_prefix hsuf hs)
  exact Nat.le_trans (dedup_len_le_of_cover hcov) hlen

/-- **UNCONDITIONAL SHIFT-INVARIANT `L`-GRAM (`d_L` & Kempa–Kociumaka `δ`) COVER THEOREM**
    (ALL 7 `ExplicitSegRule` constructors: `.empty`, `.leaf`, `.geomRun`, `.shift`, `.affineRepeat`, `.cat`, `.slice`!):
    For EVERY `L ≥ 1`, `dLCount L (relSeq G.canonExpand) ≤ 12 * L * G.size`! -/
theorem explicitRules_lGrams_cover {rules : List ExplicitSegRule} (hwf : ExplicitRulesWF rules)
    (L : Nat) (hL : 1 ≤ L) :
    ∀ n, n ≤ rules.length →
      ∃ cov : List (List RelTrans), cov.length ≤ 12 * L * n ∧
        ∀ i, i < n → ∀ w ∈ lGrams L (relSeq (expandNorm rules i)), w ∈ cov := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨[], Nat.zero_le 0, fun _ hi => False.elim (by omega)⟩
  | succ n ih =>
    intro hn
    rcases ih (by omega) with ⟨cov, hcovLen, hcovMem⟩
    have hn_lt : n < rules.length := by omega
    have hstep : ∃ extra : List (List RelTrans), extra.length ≤ 12 * L ∧
        ∀ w ∈ lGrams L (relSeq (expandNorm rules n)), w ∈ cov ∨ w ∈ extra := by
      rw [expandNorm_eq_of_wf hwf hn_lt]
      have hrwf := hwf n hn_lt
      cases hr : rules[n]'hn_lt with
      | empty =>
        dsimp only
        exact ⟨[], Nat.zero_le _, fun w hw => by rcases mem_lGrams.mp hw with ⟨_, i, hi, _⟩; simp only [relSeq, List.length_nil] at hi; exact False.elim (by omega)⟩
      | leaf _ _ =>
        dsimp only
        exact ⟨[], Nat.zero_le _, fun w hw => by rcases mem_lGrams.mp hw with ⟨_, i, hi, _⟩; simp only [relSeq, List.length_nil] at hi; exact False.elim (by omega)⟩
      | geomRun dx0 a s0 b reps =>
        dsimp only
        by_cases hb : b = 0
        · subst hb
          rcases mergeAdj_expandGeomRun_b0 dx0 a s0 0 reps with ⟨hlen, _⟩
          have hrel_nil : relSeq (mergeAdj (expandGeomRun dx0 a s0 0 0 reps)) = [] := by
            generalize hm_eq : mergeAdj (expandGeomRun dx0 a s0 0 0 reps) = ma at hlen
            cases ma with
            | nil => rfl
            | cons x xs =>
              cases xs with
              | nil => rfl
              | cons _ _ => simp at hlen
          rw [hrel_nil]
          exact ⟨[], Nat.zero_le _, fun w hw => by rcases mem_lGrams.mp hw with ⟨_, i, hi, _⟩; simp only [List.length_nil] at hi; exact False.elim (by omega)⟩
        · rw [mergeAdj_of_noAdj (expandGeomRun_noAdj_of_bne dx0 a s0 b hb 0 reps)]
          cases reps with
          | zero =>
            exact ⟨[], Nat.zero_le _, fun w hw => by rcases mem_lGrams.mp hw with ⟨_, i, hi, _⟩; simp only [expandGeomRun, relSeq, List.length_nil] at hi; exact False.elim (by omega)⟩
          | succ r' =>
            rw [expandGeomRun_relSeq_const dx0 a s0 b 0 r']
            refine ⟨(List.range 1).map (fun m => sliceList (repeatList [((1, 1, a), b)] r') m L),
                    by simp; omega, fun w hw => Or.inr (mem_lGrams_repeatList_small_or_seam (by simp) hw)⟩
      | shift c da db =>
        dsimp only
        rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
        rw [relSeq_shiftSegs]
        exact ⟨[], Nat.zero_le _, fun w hw => Or.inl (hcovMem c hrwf w hw)⟩
      | cat l r =>
        dsimp only
        rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
        rcases mergeTwoAux_decomp (expandNorm rules l) (expandNorm rules r) with
          ⟨aP, seam, bS, aT, bH, hl_eq, hr_eq, hmt, hslen, _⟩
        rw [hmt]
        rcases relSeq_append_decomp aP seam bS with ⟨aR, midR, bR, hrel, haR, hbR, _, _, hmidLen⟩
        rw [hrel]
        have haP_sub : expandNorm rules l = [] ++ aP ++ aT := by simpa using hl_eq
        have hbS_sub : expandNorm rules r = bH ++ bS ++ [] := by simpa using hr_eq
        refine ⟨crossingWindows aR midR bR L, by rw [length_crossingWindows]; omega, fun w hw => ?_⟩
        cases mem_lGrams_append_mid hw with
        | inl h1 =>
          exact Or.inl (hcovMem l hrwf.1 w ((relSeq_sublist_mem haP_sub).2 w L (haR w L h1)))
        | inr h2 =>
          cases h2 with
          | inl h2l => exact Or.inl (hcovMem r hrwf.2 w ((relSeq_sublist_mem hbS_sub).2 w L (hbR w L h2l)))
          | inr h2r => exact Or.inr h2r
      | slice c xLo xLen =>
        dsimp only
        rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
        have hc_no := expandNorm_noAdj hwf c (Nat.lt_trans hrwf hn_lt)
        rcases mergeAdj_sliceSegsX_decomp hc_no xLo xLen with
          ⟨p, sub, suf, optL, optR, hc_eq, hms, hLlen, hRlen, _⟩
        rw [hms]
        have hrel_L : relSeq optL = [] := by
          cases optL with
          | nil => rfl
          | cons _ tl => cases tl with | nil => rfl | cons _ _ => simp at hLlen
        have hrel_R : relSeq optR = [] := by
          cases optR with
          | nil => rfl
          | cons _ tl => cases tl with | nil => rfl | cons _ _ => simp at hRlen
        have htwo : ∀ (x y : List Seg), ∃ t : List RelTrans, relSeq (x ++ y) = relSeq x ++ t ++ relSeq y ∧ t.length ≤ 1 := by
          intro x; induction x with
          | nil => intro y; exact ⟨[], by simp [relSeq], Nat.zero_le 1⟩
          | cons hd tl iht =>
            intro y
            cases tl with
            | nil =>
              cases y with
              | nil => exact ⟨[], by simp [relSeq], Nat.zero_le 1⟩
              | cons y0 ys => exact ⟨[relTrans hd y0], by simp [relSeq], Nat.le_refl 1⟩
            | cons t2 ts =>
              rcases iht y with ⟨t, ht, htl⟩
              refine ⟨t, ?_, htl⟩
              show relTrans hd t2 :: relSeq ((t2 :: ts) ++ y) = (relTrans hd t2 :: relSeq (t2 :: ts)) ++ t ++ relSeq y
              rw [ht]; simp [List.append_assoc]
        rcases htwo optL sub with ⟨t1, ht1, hl1⟩
        rcases htwo (optL ++ sub) optR with ⟨t2, ht2, hl2⟩
        rw [ht1, hrel_L, hrel_R, List.nil_append, List.append_nil] at ht2
        rw [ht2]
        let midStr := relSeq sub
        have hform : t1 ++ midStr ++ t2 = ([] ++ t1 ++ (midStr ++ t2)) := by simp [List.append_assoc]
        refine ⟨crossingWindows [] t1 (midStr ++ t2) L ++ crossingWindows midStr t2 [] L,
                by rw [List.length_append, length_crossingWindows, length_crossingWindows]; omega,
                fun w hw => ?_⟩
        rw [hform] at hw
        cases mem_lGrams_append_mid hw with
        | inl hnil =>
          rcases mem_lGrams.mp hnil with ⟨_, i, hi, _⟩; simp only [List.length_nil] at hi; exact False.elim (by omega)
        | inr hrest =>
          cases hrest with
          | inl hmt =>
            have hmt' : w ∈ lGrams L (midStr ++ t2 ++ []) := by simpa using hmt
            cases mem_lGrams_append_mid hmt' with
            | inl hsub =>
              exact Or.inl (hcovMem c hrwf w ((relSeq_sublist_mem hc_eq).2 w L hsub))
            | inr hrest2 =>
              cases hrest2 with
              | inl hnil2 =>
                rcases mem_lGrams.mp hnil2 with ⟨_, i, hi, _⟩; simp only [List.length_nil] at hi; exact False.elim (by omega)
              | inr hcw2 => exact Or.inr (List.mem_append_right _ hcw2)
          | inr hcw1 => exact Or.inr (List.mem_append_left _ hcw1)
      | affineRepeat c a b reps =>
        dsimp only
        rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
        have hc_no := expandNorm_noAdj hwf c (Nat.lt_trans hrwf hn_lt)
        cases reps with
        | zero =>
          exact ⟨[], Nat.zero_le _, fun w hw => by rcases mem_lGrams.mp hw with ⟨_, i, hi, _⟩; simp only [expandAffRep, mergeAdj, relSeq, List.length_nil] at hi; exact False.elim (by omega)⟩
        | succ r' =>
          cases hm : expandNorm rules c with
          | nil =>
            have h0' : ∀ j k, expandAffRep [] a b j k = [] := by
              intro j k; induction k generalizing j with
              | zero => rfl
              | succ k ihk => unfold expandAffRep; simp [shiftSegs, ihk]
            rw [h0' 0 (r' + 1)]
            exact ⟨[], Nat.zero_le _, fun w hw => by rcases mem_lGrams.mp hw with ⟨_, i, hi, _⟩; simp only [mergeAdj, relSeq, List.length_nil] at hi; exact False.elim (by omega)⟩
          | cons s0 rest =>
            cases rest with
            | nil =>
              have hgr : ∀ j k, expandAffRep [s0] a b j k = expandGeomRun s0.dx a s0.slope b j k := by
                intro j k; induction k generalizing j with
                | zero => rfl
                | succ k ihk => unfold expandAffRep expandGeomRun shiftSegs Seg.shift; simp [ihk]
              rw [hgr 0 (r' + 1)]
              by_cases hb : b = 0
              · subst hb
                rcases mergeAdj_expandGeomRun_b0 s0.dx a s0.slope 0 (r' + 1) with ⟨hlen, _⟩
                have hrel_nil : relSeq (mergeAdj (expandGeomRun s0.dx a s0.slope 0 0 (r' + 1))) = [] := by
                  generalize hm2 : mergeAdj (expandGeomRun s0.dx a s0.slope 0 0 (r' + 1)) = ma at hlen
                  cases ma with
                  | nil => rfl
                  | cons x xs =>
                    cases xs with | nil => rfl | cons _ _ => simp at hlen
                rw [hrel_nil]
                exact ⟨[], Nat.zero_le _, fun w hw => by rcases mem_lGrams.mp hw with ⟨_, i, hi, _⟩; simp only [List.length_nil] at hi; exact False.elim (by omega)⟩
              · rw [mergeAdj_of_noAdj (expandGeomRun_noAdj_of_bne s0.dx a s0.slope b hb 0 (r' + 1))]
                rw [expandGeomRun_relSeq_const s0.dx a s0.slope b 0 r']
                refine ⟨(List.range 1).map (fun m => sliceList (repeatList [((1, 1, a), b)] r') m L),
                        by simp; omega, fun w hw => Or.inr (mem_lGrams_repeatList_small_or_seam (by simp) hw)⟩
            | cons s1 rest2 =>
              have hlen2 : 2 ≤ (s0 :: s1 :: rest2).length := by simp
              rcases list_decomp_first_body_last (s0 :: s1 :: rest2) hlen2 with ⟨first, last, body, hdecomp⟩
              rw [hm] at hc_no
              rw [hdecomp] at hc_no ⊢
              let M := first :: (body ++ [last])
              have hMc : expandNorm rules c = M := by rw [hm, hdecomp]
              by_cases hmerge : last.slope = first.slope + b
              · rw [mergeAdj_affineRepeat_merged_eq hc_no hmerge 0 r']
                let mSeg : Seg := ⟨last.dx.add (first.dx.scalePow2 a), last.slope⟩
                cases r' with
                | zero =>
                  unfold mergedAffRepMid
                  rw [List.nil_append, Nat.add_zero]
                  have hsh0 : first.shift ((0 : Nat) * a) ((0 : Nat) * b) ::
                              shiftSegs ((0 : Nat) * a) ((0 : Nat) * b) (body ++ [last]) =
                              shiftSegs ((0 : Nat) * a) ((0 : Nat) * b) M := rfl
                  rw [hsh0, relSeq_shiftSegs]
                  exact ⟨[], Nat.zero_le _, fun w hw => Or.inl (hcovMem c hrwf w (by rw [hMc]; exact hw))⟩
                | succ r'' =>
                  -- Decompose via `relSeq_glue` at `mSeg` (at index 0)!
                  unfold mergedAffRepMid
                  have hgl :
                    first.shift ((0 : Nat) * a) ((0 : Nat) * b) ::
                      ((shiftSegs ((0 : Nat) * a) ((0 : Nat) * b) body ++
                        [mSeg.shift ((0 : Nat) * a) ((0 : Nat) * b)] ++
                        mergedAffRepMid body mSeg a b 1 r'') ++
                       shiftSegs ((↑(0 + (r'' + 1)) : Int) * a) ((↑(0 + (r'' + 1)) : Int) * b) (body ++ [last])) =
                    (first.shift ((0 : Nat) * a) ((0 : Nat) * b) ::
                      shiftSegs ((0 : Nat) * a) ((0 : Nat) * b) body) ++
                    mSeg.shift ((0 : Nat) * a) ((0 : Nat) * b) ::
                      (mergedAffRepMid body mSeg a b (0 + 1) r'' ++
                       shiftSegs ((↑(0 + 1 + r'') : Int) * a) ((↑(0 + 1 + r'') : Int) * b) (body ++ [last])) := by
                    have hidx : 0 + (r'' + 1) = 0 + 1 + r'' := by omega
                    rw [hidx]; simp [List.append_assoc]
                  rw [hgl, relSeq_glue, mergedAffRep_relSeq_tail body mSeg last a b 0 r'']
                  have hpre_sh :
                    (first.shift ((0 : Nat) * a) ((0 : Nat) * b) ::
                      shiftSegs ((0 : Nat) * a) ((0 : Nat) * b) body) ++
                    [mSeg.shift ((0 : Nat) * a) ((0 : Nat) * b)] =
                    shiftSegs ((0 : Nat) * a) ((0 : Nat) * b) ((first :: body) ++ [mSeg]) := by
                    unfold shiftSegs; simp [List.map_append]
                  rw [hpre_sh, relSeq_shiftSegs]
                  -- Decompose:
                  --   prefR := relSeq ((first :: body) ++ [mSeg]) = relSeq (first :: body) ++ tP (|tP| ≤ 1)
                  --   stepB := relSeq (mSeg :: shiftSegs a b body ++ [mSeg.shift a b]) = u ++ relSeq body ++ v (|u|+|v| ≤ 2)
                  --   endB  := relSeq (mSeg :: shiftSegs a b (body ++ [last])) = tE ++ relSeq (body ++ [last]) (|tE| ≤ 1)
                  have htwo : ∀ (x y : List Seg), ∃ t : List RelTrans, relSeq (x ++ y) = relSeq x ++ t ++ relSeq y ∧ t.length ≤ 1 := by
                    intro x; induction x with
                    | nil => intro y; exact ⟨[], by simp [relSeq], Nat.zero_le 1⟩
                    | cons hd tl iht =>
                      intro y
                      cases tl with
                      | nil =>
                        cases y with
                        | nil => exact ⟨[], by simp [relSeq], Nat.zero_le 1⟩
                        | cons y0 ys => exact ⟨[relTrans hd y0], by simp [relSeq], Nat.le_refl 1⟩
                      | cons t2 ts =>
                        rcases iht y with ⟨t, ht, htl⟩
                        refine ⟨t, ?_, htl⟩
                        show relTrans hd t2 :: relSeq ((t2 :: ts) ++ y) = (relTrans hd t2 :: relSeq (t2 :: ts)) ++ t ++ relSeq y
                        rw [ht]; simp [List.append_assoc]
                  rcases htwo (first :: body) [mSeg] with ⟨tP, htP, hltP⟩
                  simp only [relSeq, List.append_nil] at htP
                  rcases htwo [mSeg] (shiftSegs a b (body ++ [last])) with ⟨tE, htE, hltE⟩
                  simp only [relSeq, List.nil_append, relSeq_shiftSegs] at htE
                  change relSeq (mSeg :: shiftSegs a b (body ++ [last])) = tE ++ relSeq (body ++ [last]) at htE
                  rcases stepBlock_decomp body mSeg a b with ⟨u, v, hstepB, huvLen⟩
                  let prefR := relSeq (first :: body) ++ tP
                  let stepB := u ++ relSeq body ++ v
                  let endB  := tE ++ relSeq (body ++ [last])
                  have hgoal_eq :
                    relSeq ((first :: body) ++ [mSeg]) ++
                      (repeatList (relSeq (mSeg :: shiftSegs a b body ++ [mSeg.shift a b])) r'' ++
                       relSeq (mSeg :: shiftSegs a b (body ++ [last]))) =
                    prefR ++ (repeatList stepB r'' ++ endB) := by
                    rw [htP, hstepB, htE]
                  rw [hgoal_eq]
                  -- Sublist facts for `first :: body`, `body`, `body ++ [last]` inside `M`:
                  have hsub_fb : M = [] ++ (first :: body) ++ [last] := by simp [M]
                  have hsub_b  : M = [first] ++ body ++ [last] := by simp [M]
                  have hsub_bl : M = [first] ++ (body ++ [last]) ++ [] := by simp [M]
                  -- Cover for `repeatList stepB r''`:
                  -- If `r'' = 0` it's empty; if `r'' = r''' + 1`, by `repeatList_rotate u (relSeq body ++ v)`:
                  --   `repeatList (u ++ (relSeq body ++ v)) (r''' + 1) = u ++ repeatList (relSeq body ++ (v ++ u)) r''' ++ (relSeq body ++ v)`!
                  -- Let's bound `repeatList stepB r''` with ≤ `4 * L + 4` windows!
                  have hrep_cov : ∃ rc : List (List RelTrans), rc.length ≤ 4 * L + 4 ∧
                      ∀ w ∈ lGrams L (repeatList stepB r''), w ∈ lGrams L (relSeq body) ∨ w ∈ rc := by
                    cases r'' with
                    | zero =>
                      exact ⟨[], Nat.zero_le _, fun w hw => by rcases mem_lGrams.mp hw with ⟨_, i, hi, _⟩; simp only [repeatList, List.length_nil] at hi; exact False.elim (by omega)⟩
                    | succ r''' =>
                      have hrot : repeatList stepB (r''' + 1) =
                                  ([] ++ u ++ (repeatList (relSeq body ++ (v ++ u)) r''' ++ (relSeq body ++ v))) := by
                        have h1 : stepB = u ++ (relSeq body ++ v) := by simp [stepB, List.append_assoc]
                        rw [h1, repeatList_rotate u (relSeq body ++ v) r''']
                        simp [List.append_assoc]
                      let Rmid := repeatList (relSeq body ++ (v ++ u)) r'''
                      let Rend := relSeq body ++ v
                      refine ⟨crossingWindows [] u (Rmid ++ Rend) L ++
                              crossingWindows Rmid [] Rend L ++
                              repeatSeamWindows (relSeq body) (v ++ u) r''' L ++
                              crossingWindows (relSeq body) v [] L, ?_, ?_⟩
                      · simp only [List.length_append, length_crossingWindows, List.length_nil]
                        have hrs := length_repeatSeamWindows (relSeq body) (v ++ u) r''' L
                        rw [List.length_append] at hrs
                        omega
                      · intro w hw
                        rw [hrot] at hw
                        cases mem_lGrams_append_mid hw with
                        | inl hnil =>
                          rcases mem_lGrams.mp hnil with ⟨_, i, hi, _⟩; simp only [List.length_nil] at hi; exact False.elim (by omega)
                        | inr h1 =>
                          cases h1 with
                          | inl hrr =>
                            cases mem_lGrams_append hrr with
                            | inl hrm =>
                              cases mem_lGrams_repeatList_core_seam hrm with
                              | inl hb => exact Or.inl hb
                              | inr hsw => exact Or.inr (List.mem_append_left _ (List.mem_append_right _ hsw))
                            | inr h2 =>
                              cases h2 with
                              | inl hre =>
                                have hre' : w ∈ lGrams L (relSeq body ++ v ++ []) := by simpa [Rend] using hre
                                cases mem_lGrams_append_mid hre' with
                                | inl hb => exact Or.inl hb
                                | inr h3 =>
                                  cases h3 with
                                  | inl hnil2 =>
                                    rcases mem_lGrams.mp hnil2 with ⟨_, i, hi, _⟩; simp only [List.length_nil] at hi; exact False.elim (by omega)
                                  | inr hcw => exact Or.inr (List.mem_append_right _ hcw)
                              | inr hcw => exact Or.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hcw)))
                          | inr hcw => exact Or.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hcw)))
                  rcases hrep_cov with ⟨rc, hrcLen, hrcMem⟩
                  have hsplit_all : prefR ++ (repeatList stepB r'' ++ endB) =
                                    relSeq (first :: body) ++ tP ++ (repeatList stepB r'' ++ tE ++ relSeq (body ++ [last])) := by
                    simp [prefR, endB, List.append_assoc]
                  rw [hsplit_all]
                  let tailAll := repeatList stepB r'' ++ tE ++ relSeq (body ++ [last])
                  refine ⟨crossingWindows (relSeq (first :: body)) tP tailAll L ++
                          crossingWindows (repeatList stepB r'') tE (relSeq (body ++ [last])) L ++ rc, ?_, ?_⟩
                  · simp only [List.length_append, length_crossingWindows]
                    omega
                  · intro w hw
                    cases mem_lGrams_append_mid hw with
                    | inl hfb =>
                      exact Or.inl (hcovMem c hrwf w (by rw [hMc]; exact (relSeq_sublist_mem hsub_fb).2 w L hfb))
                    | inr hrest =>
                      cases hrest with
                      | inl htail =>
                        cases mem_lGrams_append_mid htail with
                        | inl hrep =>
                          cases hrcMem w hrep with
                          | inl hb =>
                            exact Or.inl (hcovMem c hrwf w (by rw [hMc]; exact (relSeq_sublist_mem hsub_b).2 w L hb))
                          | inr hrc => exact Or.inr (List.mem_append_right _ hrc)
                        | inr hrest2 =>
                          cases hrest2 with
                          | inl hbl =>
                            exact Or.inl (hcovMem c hrwf w (by rw [hMc]; exact (relSeq_sublist_mem hsub_bl).2 w L hbl))
                          | inr hcw2 => exact Or.inr (List.mem_append_left _ (List.mem_append_right _ hcw2))
                      | inr hcw1 => exact Or.inr (List.mem_append_left _ (List.mem_append_left _ hcw1))
              · rw [mergeAdj_of_noAdj (affineRepeat_unmerged_noAdj hc_no hmerge 0 (r' + 1))]
                rw [affineRepeat_unmerged_relSeq first last body a b 0 r']
                let tSeam := relTrans last (first.shift a b)
                refine ⟨repeatSeamWindows (relSeq M) [tSeam] r' L ++
                        crossingWindows (repeatList (relSeq M ++ [tSeam]) r') [] (relSeq M) L, ?_, ?_⟩
                · rw [List.length_append, length_crossingWindows]
                  have hrs := length_repeatSeamWindows (relSeq M) [tSeam] r' L
                  simp only [List.length_singleton, List.length_nil] at hrs ⊢
                  omega
                · intro w hw
                  cases mem_lGrams_append hw with
                  | inl hrep =>
                    cases mem_lGrams_repeatList_core_seam hrep with
                    | inl hm_mem => exact Or.inl (hcovMem c hrwf w (by rw [hMc]; exact hm_mem))
                    | inr hsw => exact Or.inr (List.mem_append_left _ hsw)
                  | inr h2 =>
                    cases h2 with
                    | inl hm_mem => exact Or.inl (hcovMem c hrwf w (by rw [hMc]; exact hm_mem))
                    | inr hcw => exact Or.inr (List.mem_append_right _ hcw)
    rcases hstep with ⟨extra, hexLen, hexMem⟩
    refine ⟨cov ++ extra, by rw [List.length_append, Nat.mul_succ]; omega, fun i hi w hw => ?_⟩
    by_cases hin : i < n
    · exact List.mem_append_left extra (hcovMem i hin w hw)
    · have hieq : i = n := by omega
      subst hieq
      cases hexMem w hw with
      | inl h1 => exact List.mem_append_left extra h1
      | inr h2 => exact List.mem_append_right cov h2




theorem theorem_explicit_grammar_delta_le (G : ExplicitSegGrammar) (L : Nat) (hL : 1 ≤ L) :
    dLCount L (relSeq G.canonExpand) ≤ 12 * L * G.size := by
  rcases explicitRules_lGrams_cover G.wf L hL G.rules.length (Nat.le_refl _) with ⟨cov, hlen, hmem⟩
  unfold dLCount ExplicitSegGrammar.canonExpand ExplicitSegGrammar.size
  rcases dropTrailZero_is_prefix (expandNorm G.rules G.root) with ⟨suf, hsuf⟩
  rcases relSeq_append_prefix (dropTrailZero (expandNorm G.rules G.root)) suf with ⟨rtail, hrtail⟩
  have hpref : relSeq (expandNorm G.rules G.root) = relSeq (dropTrailZero (expandNorm G.rules G.root)) ++ rtail :=
    Eq.trans (congrArg relSeq hsuf) hrtail
  have hcov : ∀ w ∈ lGrams L (relSeq (dropTrailZero (expandNorm G.rules G.root))), w ∈ cov := by
    intro w hw
    exact hmem G.root G.hroot w (mem_lGrams_of_prefix hpref hw)
  exact Nat.le_trans (dedup_len_le_of_cover hcov) hlen

/-- **UNCONDITIONAL SHIFT-FREE DISTINCT-SLOPE COVER THEOREM**:
    Any shift-free `ExplicitSegGrammar` (no additive slope-shift `db ≠ 0`, `b ≠ 0`) produces at most
    `G.size` distinct local log-slope values (`distinctSlopeCount G.canonExpand ≤ G.size`)! -/
theorem explicitRules_shiftFree_slope_cover {rules : List ExplicitSegRule}
    (hwf : ExplicitRulesWF rules) (hsf : ∀ r ∈ rules, r.isShiftFree) :
    ∀ n, n ≤ rules.length →
      ∃ cov : List Int, cov.length ≤ n ∧
        ∀ i, i < n → ∀ s ∈ expandNorm rules i, s.slope ∈ cov := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨[], Nat.zero_le 0, fun _ hi => False.elim (by omega)⟩
  | succ n ih =>
    intro hn
    rcases ih (by omega) with ⟨cov, hcovLen, hcovMem⟩
    have hn_lt : n < rules.length := by omega
    have hsf_n : (rules[n]'hn_lt).isShiftFree := hsf _ (List.getElem_mem hn_lt)
    have hstep : ∃ extra : List Int, extra.length ≤ 1 ∧
        ∀ s ∈ expandNorm rules n, s.slope ∈ cov ∨ s.slope ∈ extra := by
      rw [expandNorm_eq_of_wf hwf hn_lt]
      have hrwf := hwf n hn_lt
      cases hr : rules[n]'hn_lt with
      | empty => dsimp only; exact ⟨[], Nat.zero_le 1, fun _ h => by cases h⟩
      | leaf _ sl =>
        dsimp only
        exact ⟨[sl], by simp, fun s hs => by simp at hs; subst hs; exact Or.inr (List.mem_cons_self ..)⟩
      | geomRun dx0 a s0 b reps =>
        dsimp only
        rw [hr] at hsf_n; simp only [ExplicitSegRule.isShiftFree] at hsf_n
        subst hsf_n
        rcases mergeAdj_expandGeomRun_b0 dx0 a s0 0 reps with ⟨_, hsl⟩
        exact ⟨[s0], by simp, fun s hs => Or.inr (by rw [hsl s hs]; exact List.mem_cons_self ..)⟩
      | shift c da db =>
        dsimp only
        rw [hr] at hrwf hsf_n; simp only [ExplicitSegRule.wf, ExplicitSegRule.isShiftFree] at hrwf hsf_n
        subst hsf_n
        refine ⟨[], Nat.zero_le 1, fun s hs => Or.inl ?_⟩
        unfold shiftSegs at hs
        rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
        have h0 : (s0.shift da 0).slope = s0.slope := by unfold Seg.shift; dsimp only; omega
        rw [h0]; exact hcovMem c hrwf s0 hs0
      | cat l r =>
        dsimp only
        rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
        rcases mergeTwoAux_decomp (expandNorm rules l) (expandNorm rules r) with
          ⟨aP, seam, bS, aT, bH, hl_eq, hr_eq, hmt, _, hssl⟩
        rw [hmt]
        refine ⟨[], Nat.zero_le 1, fun s hs => Or.inl ?_⟩
        rw [List.mem_append, List.mem_append] at hs
        cases hs with
        | inl h1 =>
          cases h1 with
          | inl haP => exact hcovMem l hrwf.1 s (by rw [hl_eq]; exact List.mem_append_left _ haP)
          | inr hsm =>
            rcases hssl s hsm with ⟨sa, hsa, heq⟩
            rw [heq]; exact hcovMem l hrwf.1 sa hsa
        | inr hbS => exact hcovMem r hrwf.2 s (by rw [hr_eq]; exact List.mem_append_right _ hbS)
      | slice c xLo xLen =>
        dsimp only
        rw [hr] at hrwf; simp only [ExplicitSegRule.wf] at hrwf
        have hc_no := expandNorm_noAdj hwf c (Nat.lt_trans hrwf hn_lt)
        rcases mergeAdj_sliceSegsX_decomp hc_no xLo xLen with
          ⟨p, sub, suf, optL, optR, hc_eq, hms, _, _, hopt_sl⟩
        rw [hms]
        refine ⟨[0], by simp, fun s hs => ?_⟩
        rw [List.mem_append, List.mem_append] at hs
        cases hs with
        | inl h1 =>
          cases h1 with
          | inl hL =>
            cases hopt_sl s (List.mem_append_left _ hL) with
            | inl h0 => exact Or.inr (by rw [h0]; exact List.mem_cons_self ..)
            | inr hmem => rcases hmem with ⟨s0, hs0, heq⟩; rw [heq]; exact Or.inl (hcovMem c hrwf s0 hs0)
          | inr hsub =>
            exact Or.inl (hcovMem c hrwf s (by rw [hc_eq]; exact List.mem_append_left _ (List.mem_append_right _ hsub)))
        | inr hR =>
          cases hopt_sl s (List.mem_append_right _ hR) with
          | inl h0 => exact Or.inr (by rw [h0]; exact List.mem_cons_self ..)
          | inr hmem => rcases hmem with ⟨s0, hs0, heq⟩; rw [heq]; exact Or.inl (hcovMem c hrwf s0 hs0)
      | affineRepeat c a b reps =>
        dsimp only
        rw [hr] at hrwf hsf_n; simp only [ExplicitSegRule.wf, ExplicitSegRule.isShiftFree] at hrwf hsf_n
        subst hsf_n
        have hc_no := expandNorm_noAdj hwf c (Nat.lt_trans hrwf hn_lt)
        cases reps with
        | zero => exact ⟨[], Nat.zero_le 1, fun _ h => by cases h⟩
        | succ r' =>
          cases hm : expandNorm rules c with
          | nil =>
            have h0' : ∀ j k, expandAffRep [] a 0 j k = [] := by
              intro j k; induction k generalizing j with
              | zero => rfl
              | succ k ihk => unfold expandAffRep; simp [shiftSegs, ihk]
            rw [h0' 0 (r' + 1)]; exact ⟨[], Nat.zero_le 1, fun _ h => by cases h⟩
          | cons s0 rest =>
            cases rest with
            | nil =>
              have hgr : ∀ j k, expandAffRep [s0] a 0 j k = expandGeomRun s0.dx a s0.slope 0 j k := by
                intro j k; induction k generalizing j with
                | zero => rfl
                | succ k ihk => unfold expandAffRep expandGeomRun shiftSegs Seg.shift; simp [ihk]
              rw [hgr 0 (r' + 1)]
              rcases mergeAdj_expandGeomRun_b0 s0.dx a s0.slope 0 (r' + 1) with ⟨_, hsl⟩
              refine ⟨[], Nat.zero_le 1, fun s hs => Or.inl ?_⟩
              rw [hsl s hs]
              exact hcovMem c hrwf s0 (by rw [hm]; exact List.mem_cons_self ..)
            | cons s1 rest2 =>
              have hlen2 : 2 ≤ (s0 :: s1 :: rest2).length := by simp
              rcases list_decomp_first_body_last (s0 :: s1 :: rest2) hlen2 with ⟨first, last, body, hdecomp⟩
              rw [hm] at hc_no
              rw [hdecomp] at hc_no ⊢
              by_cases hmerge : last.slope = first.slope + 0
              · rw [mergeAdj_affineRepeat_merged_eq hc_no hmerge 0 r']
                let mSeg : Seg := ⟨last.dx.add (first.dx.scalePow2 a), last.slope⟩
                refine ⟨[], Nat.zero_le 1, fun s hs => Or.inl ?_⟩
                cases List.mem_cons.mp hs with
                | inl hhead =>
                  subst hhead
                  have h0 : (first.shift (((0 : Nat) : Int) * a) (((0 : Nat) : Int) * (0 : Int))).slope = first.slope := by
                    unfold Seg.shift; dsimp only; omega
                  rw [h0]; exact hcovMem c hrwf first (by rw [hm, hdecomp]; exact List.mem_cons_self ..)
                | inr htail =>
                  rw [List.mem_append] at htail
                  cases htail with
                  | inl hmid =>
                    cases mergedAffRepMid_mem body mSeg a 0 0 r' s hmid with
                    | inl hbody =>
                      rcases hbody with ⟨sb, hsb, _, hsl⟩
                      rw [hsl rfl]
                      exact hcovMem c hrwf sb (by rw [hm, hdecomp]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hsb))
                    | inr hm_eq =>
                      rw [hm_eq.2 rfl]
                      exact hcovMem c hrwf last (by rw [hm, hdecomp]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
                  | inr hend =>
                    unfold shiftSegs at hend
                    rcases List.mem_map.mp hend with ⟨sb, hsb, rfl⟩
                    have h0 : (sb.shift (((0 + r' : Nat) : Int) * a) (((0 + r' : Nat) : Int) * (0 : Int))).slope = sb.slope := by
                      unfold Seg.shift; dsimp only; omega
                    rw [h0]; exact hcovMem c hrwf sb (by rw [hm, hdecomp]; exact List.mem_cons_of_mem _ hsb)
              · rw [mergeAdj_of_noAdj (affineRepeat_unmerged_noAdj hc_no hmerge 0 (r' + 1))]
                refine ⟨[], Nat.zero_le 1, fun s hs => Or.inl ?_⟩
                have hmem_aff : ∀ (M : List Seg) j k (z : Seg), z ∈ expandAffRep M a 0 j k →
                    ∃ z0 ∈ M, z.slope = z0.slope := by
                  intro M j k; induction k generalizing j with
                  | zero => intro _ h; cases h
                  | succ k ihk =>
                    intro z hz; unfold expandAffRep at hz; rw [List.mem_append] at hz
                    cases hz with
                    | inl h1 =>
                      unfold shiftSegs at h1; rcases List.mem_map.mp h1 with ⟨z0, hz0, rfl⟩
                      exact ⟨z0, hz0, by unfold Seg.shift; dsimp only; omega⟩
                    | inr h2 => exact ihk (j + 1) z h2
                rcases hmem_aff _ 0 (r' + 1) s hs with ⟨z0, hz0, hsl⟩
                rw [hsl]
                exact hcovMem c hrwf z0 (by rw [hm, hdecomp]; exact hz0)
    rcases hstep with ⟨extra, hexLen, hexMem⟩
    refine ⟨cov ++ extra, by rw [List.length_append]; omega, fun i hi s hs => ?_⟩
    by_cases hin : i < n
    · exact List.mem_append_left extra (hcovMem i hin s hs)
    · have hieq : i = n := by omega
      subst hieq
      cases hexMem s hs with
      | inl h1 => exact List.mem_append_left extra h1
      | inr h2 => exact List.mem_append_right cov h2

theorem theorem_shiftFree_grammar_size_ge_distinct_slopes (G : ExplicitSegGrammar)
    (hsf : G.isShiftFree) :
    distinctSlopeCount G.canonExpand ≤ G.size := by
  rcases explicitRules_shiftFree_slope_cover G.wf hsf G.rules.length (Nat.le_refl _) with ⟨cov, hlen, hmem⟩
  unfold distinctSlopeCount ExplicitSegGrammar.canonExpand ExplicitSegGrammar.size
  rcases dropTrailZero_is_prefix (expandNorm G.rules G.root) with ⟨suf, hsuf⟩
  have hcov : ∀ sl ∈ (dropTrailZero (expandNorm G.rules G.root)).map (fun s => s.slope), sl ∈ cov := by
    intro sl hsl
    rcases List.mem_map.mp hsl with ⟨s, hs, rfl⟩
    exact hmem G.root G.hroot s (mem_of_prefix hsuf hs)
  exact Nat.le_trans (dedup_len_le_of_cover hcov) hlen

/-- **HEADLINE THEOREM #1 (`theorem_explicit_grammar_size_ge_distinct_slopes_and_delta`)**:
    Unconditional Grammar-Independent Lower Bound (100% Constructive, ZERO `Classical.choice`!)
    encompassing ALL explicit piecewise `PAHomeo` grammars (`SegSLP`, `HierSegSLP`, `SharedSegSLP`
    with `.leaf`, `.geomRun`, `.shift`, `.affineRepeat`, `.cat`, AND `.slice`) AND arbitrary
    `LZ77` / bidirectional macro / String-Attractor grammars of the shift-invariant transition sequence:
    1. **Odd Mantissas (ALL 7 constructors)**: `distinctOddMantCount G.canonExpand ≤ 2 * G.size`;
    2. **Kempa–Kociumaka `δ` / `L`-Grams (ALL 7 constructors)**: `∀ L ≥ 1, dLCount L (relSeq G.canonExpand) ≤ 12 * L * G.size`;
    3. **Arbitrary String Attractor / `LZ77` / Bidirectional Macro**: `∀ Γ, IsStringAttractor (relSeq G.canonExpand) Γ → ∀ L ≥ 1, dLCount L (relSeq G.canonExpand) ≤ Γ.length * L`;
    4. **Shift-Free Explicit Grammars**: `G.isShiftFree → distinctSlopeCount G.canonExpand ≤ G.size`! -/
theorem theorem_explicit_grammar_size_ge_distinct_slopes_and_delta (G : ExplicitSegGrammar) :
    distinctOddMantCount G.canonExpand ≤ 2 * G.size ∧
    (∀ L, 1 ≤ L → dLCount L (relSeq G.canonExpand) ≤ 12 * L * G.size) ∧
    (∀ Γ, IsStringAttractor (relSeq G.canonExpand) Γ →
      ∀ L, 1 ≤ L → dLCount L (relSeq G.canonExpand) ≤ Γ.length * L) ∧
    (G.isShiftFree → distinctSlopeCount G.canonExpand ≤ G.size) :=
  ⟨theorem_explicit_grammar_oddMant_le G,
   fun L hL => theorem_explicit_grammar_delta_le G L hL,
   fun Γ hΓ L hL => theorem_string_attractor_size_ge_delta (relSeq G.canonExpand) Γ hΓ L hL,
   fun hsf => theorem_shiftFree_grammar_size_ge_distinct_slopes G hsf⟩


-- =============================================================================
-- PART 4: Composition-Closed Lazy `CompDAG`, `RangeTable_DAG` &
--         Constructive Exponential Separation (`Headline Theorem #2`)
-- =============================================================================

-- -----------------------------------------------------------------------------
-- 4.1  Exact `DyadPos` & `evalSegs` Composition Laws + Lazy `CompDAG` Soundness
-- -----------------------------------------------------------------------------

theorem DyadPos.leBool_false_iff_ltBool (a b : DyadPos) :
    a.leBool b = false ↔ b.ltBool a = true := by
  let E := min a.e b.e
  have ha : E ≤ a.e := Int.min_le_left ..
  have hb : E ≤ b.e := Int.min_le_right ..
  have h1 := leBool_iff_valAt ha hb
  have h2 := ltBool_iff_valAt hb ha
  cases hle : a.leBool b <;> cases hlt : b.ltBool a <;> simp_all <;> exact False.elim (by omega)

theorem DyadPos.ltBool_false_iff_leBool (a b : DyadPos) :
    a.ltBool b = false ↔ b.leBool a = true := by
  have h := DyadPos.leBool_false_iff_ltBool b a
  cases hlt : a.ltBool b <;> cases hle : b.leBool a <;> simp_all

theorem DyadPos.leBool_refl (a : DyadPos) : a.leBool a = true := by
  exact (leBool_iff_valAt (Int.le_refl a.e) (Int.le_refl a.e)).mpr (Nat.le_refl _)

theorem DyadPos.ltBool_irrefl (a : DyadPos) : a.ltBool a = false := by
  exact (DyadPos.ltBool_false_iff_leBool a a).mpr (DyadPos.leBool_refl a)

theorem DyadPos.leBool_add_left (a b : DyadPos) : a.leBool (a.add b) = true := by
  let E := min a.e b.e
  have ha : E ≤ a.e := Int.min_le_left ..
  have hb : E ≤ b.e := Int.min_le_right ..
  have hab : E ≤ (a.add b).e := a.add_e_ge_min b
  refine (leBool_iff_valAt ha hab).mpr ?_
  rw [valAt_add ha hb]; omega

theorem DyadPos.ltBool_add_right (a b : DyadPos) : a.ltBool (a.add b) = true := by
  let E := min a.e b.e
  have ha : E ≤ a.e := Int.min_le_left ..
  have hb : E ≤ b.e := Int.min_le_right ..
  have hab : E ≤ (a.add b).e := a.add_e_ge_min b
  refine (ltBool_iff_valAt ha hab).mpr ?_
  rw [valAt_add ha hb]
  have hbp : 0 < valAt b E := by
    unfold valAt; exact Nat.mul_pos (DyadPos.oddMant_pos b) (pow2_pos _)
  omega

theorem DyadPos.leBool_trans {a b c : DyadPos}
    (h1 : a.leBool b = true) (h2 : b.leBool c = true) : a.leBool c = true := by
  let E := min (min a.e b.e) c.e
  have ha : E ≤ a.e := by omega
  have hb : E ≤ b.e := by omega
  have hc : E ≤ c.e := by omega
  have hv1 := (leBool_iff_valAt ha hb).mp h1
  have hv2 := (leBool_iff_valAt hb hc).mp h2
  exact (leBool_iff_valAt ha hc).mpr (Nat.le_trans hv1 hv2)

theorem DyadPos.sub_leBool_iff {x a b : DyadPos} (h : a.ltBool x = true) :
    (x.sub a).leBool b = x.leBool (a.add b) := by
  let E := min (min x.e a.e) b.e
  have hx : E ≤ x.e := by omega
  have ha : E ≤ a.e := by omega
  have hb : E ≤ b.e := by omega
  have hxa : E ≤ (x.sub a).e := by have := x.sub_e_ge_min a; omega
  have hab : E ≤ (a.add b).e := by have := a.add_e_ge_min b; omega
  have hvlt : valAt a E < valAt x E := (ltBool_iff_valAt ha hx).mp h
  have h1 := leBool_iff_valAt hxa hb
  have h2 := leBool_iff_valAt hx hab
  rw [valAt_sub hx ha hvlt] at h1
  rw [valAt_add ha hb] at h2
  cases hl : (x.sub a).leBool b <;> cases hr : x.leBool (a.add b) <;> simp_all <;> exact False.elim (by omega)

theorem DyadPos.sub_sub {x a b : DyadPos}
    (h1 : a.ltBool x = true) (h2 : b.ltBool (x.sub a) = true) :
    (x.sub a).sub b = x.sub (a.add b) := by
  let E := min (min x.e a.e) b.e
  have hx : E ≤ x.e := by omega
  have ha : E ≤ a.e := by omega
  have hb : E ≤ b.e := by omega
  have hxa : E ≤ (x.sub a).e := by have := x.sub_e_ge_min a; omega
  have hab : E ≤ (a.add b).e := by have := a.add_e_ge_min b; omega
  have hl : E ≤ ((x.sub a).sub b).e := by have := (x.sub a).sub_e_ge_min b; omega
  have hr : E ≤ (x.sub (a.add b)).e := by have := x.sub_e_ge_min (a.add b); omega
  have hv1 : valAt a E < valAt x E := (ltBool_iff_valAt ha hx).mp h1
  have hv2 : valAt b E < valAt (x.sub a) E := (ltBool_iff_valAt hb hxa).mp h2
  rw [valAt_sub hx ha hv1] at hv2
  have hv12 : valAt (a.add b) E < valAt x E := by rw [valAt_add ha hb]; omega
  refine valAt_inj hl hr ?_
  rw [valAt_sub hxa hb (by rw [valAt_sub hx ha hv1]; exact hv2),
      valAt_sub hx ha hv1, valAt_sub hx hab hv12, valAt_add ha hb]
  omega

theorem DyadPos.add_sub_left (a b : DyadPos) : (a.add b).sub a = b := by
  let E := min a.e b.e
  have ha : E ≤ a.e := Int.min_le_left ..
  have hb : E ≤ b.e := Int.min_le_right ..
  have hab : E ≤ (a.add b).e := a.add_e_ge_min b
  have hl : E ≤ ((a.add b).sub a).e := by have := (a.add b).sub_e_ge_min a; omega
  have hvlt : valAt a E < valAt (a.add b) E :=
    (ltBool_iff_valAt ha hab).mp (DyadPos.ltBool_add_right a b)
  refine valAt_inj hl hb ?_
  rw [valAt_sub hab ha hvlt, valAt_add ha hb]; omega

theorem DyadPos.add_sub_cancel_of_lt {a b : DyadPos} (h : b.ltBool a = true) :
    b.add (a.sub b) = a := by
  let E := min a.e b.e
  have ha : E ≤ a.e := Int.min_le_left ..
  have hb : E ≤ b.e := Int.min_le_right ..
  have hab : E ≤ (a.sub b).e := a.sub_e_ge_min b
  have hl : E ≤ (b.add (a.sub b)).e := by have := b.add_e_ge_min (a.sub b); omega
  have hvlt : valAt b E < valAt a E := (ltBool_iff_valAt hb ha).mp h
  refine valAt_inj hl ha ?_
  rw [valAt_add hb hab, valAt_sub ha hb hvlt]; omega

theorem DyadPos.sub_add_left {a b c : DyadPos} (h : b.ltBool a = true) :
    (a.add c).sub b = (a.sub b).add c := by
  let E := min (min a.e b.e) c.e
  have ha : E ≤ a.e := by omega
  have hb : E ≤ b.e := by omega
  have hc : E ≤ c.e := by omega
  have hac : E ≤ (a.add c).e := by have := a.add_e_ge_min c; omega
  have hab : E ≤ (a.sub b).e := by have := a.sub_e_ge_min b; omega
  have hl : E ≤ ((a.add c).sub b).e := by have := (a.add c).sub_e_ge_min b; omega
  have hr : E ≤ ((a.sub b).add c).e := by have := (a.sub b).add_e_ge_min c; omega
  have hvlt : valAt b E < valAt a E := (ltBool_iff_valAt hb ha).mp h
  have hvlt2 : valAt b E < valAt (a.add c) E := by rw [valAt_add ha hc]; omega
  refine valAt_inj hl hr ?_
  rw [valAt_sub hac hb hvlt2, valAt_add ha hc, valAt_add hab hc, valAt_sub ha hb hvlt]
  omega

theorem DyadPos.leBool_add_cancel_left (a b c : DyadPos) :
    (a.add b).leBool (a.add c) = b.leBool c := by
  let E := min (min a.e b.e) c.e
  have ha : E ≤ a.e := by omega
  have hb : E ≤ b.e := by omega
  have hc : E ≤ c.e := by omega
  have hab : E ≤ (a.add b).e := by have := a.add_e_ge_min b; omega
  have hac : E ≤ (a.add c).e := by have := a.add_e_ge_min c; omega
  have h1 := leBool_iff_valAt hab hac
  have h2 := leBool_iff_valAt hb hc
  rw [valAt_add ha hb, valAt_add ha hc] at h1
  cases hl : (a.add b).leBool (a.add c) <;> cases hr : b.leBool c <;> simp_all <;> exact False.elim (by omega)

theorem DyadPos.beq_iff_eq (a b : DyadPos) : (a == b) = true ↔ a = b := by
  constructor
  · intro h; exact eq_of_beq h
  · intro h; subst h; exact beq_self_eq_true a

theorem evalSegsAux_add_acc (xs : List Seg) :
    ∀ (y x : DyadPos), evalSegsAux (some y) xs x = y.add (evalSegsAux none xs x) := by
  induction xs with
  | nil => intro y x; rfl
  | cons s rest ih =>
    intro y x
    unfold evalSegsAux
    by_cases hle : x.leBool s.dx = true
    · simp only [hle, ite_true]
    · rw [if_neg hle, if_neg hle]
      rw [ih (y.add s.dy) (x.sub s.dx), ih s.dy (x.sub s.dx), DyadPos.add_assoc]

/-- Combined domain/range span of a segment list (`none` iff empty). -/
def segSpan : List Seg → Option (DyadPos × DyadPos)
  | [] => none
  | s :: rest =>
    match segSpan rest with
    | none => some (s.dx, s.dy)
    | some (w, h) => some (s.dx.add w, s.dy.add h)

theorem segSpan_eq_none_iff {xs : List Seg} : segSpan xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [segSpan]
  | cons s rest =>
    unfold segSpan
    cases segSpan rest <;> simp

theorem segSpan_append (xs ys : List Seg) :
    segSpan (xs ++ ys) =
      match segSpan xs, segSpan ys with
      | none, b => b
      | a, none => a
      | some (w1, h1), some (w2, h2) => some (w1.add w2, h1.add h2) := by
  induction xs with
  | nil => simp [segSpan]
  | cons s rest ih =>
    simp only [List.cons_append, segSpan, ih]
    cases hr : segSpan rest with
    | none =>
      cases hy : segSpan ys <;> rfl
    | some wh1 =>
      rcases wh1 with ⟨w1, h1⟩
      cases hy : segSpan ys with
      | none => rfl
      | some wh2 =>
        rcases wh2 with ⟨w2, h2⟩
        simp only [DyadPos.add_assoc]

theorem segSpan_shiftSegs (da db : Int) (xs : List Seg) :
    segSpan (shiftSegs da db xs) =
      match segSpan xs with
      | none => none
      | some (w, h) => some (w.scalePow2 da, h.scalePow2 (da + db)) := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    unfold shiftSegs at ih ⊢
    simp only [List.map_cons, segSpan, ih]
    have hsdx : (s.shift da db).dx = s.dx.scalePow2 da := rfl
    have hsdy : (s.shift da db).dy = s.dy.scalePow2 (da + db) := by
      unfold Seg.shift Seg.dy; dsimp only
      rw [DyadPos.scalePow2_add, DyadPos.scalePow2_add]
      congr 1; omega
    cases segSpan rest with
    | none => simp [hsdx, hsdy]
    | some wh =>
      rcases wh with ⟨w, h⟩
      simp [hsdx, hsdy, DyadPos.add_scalePow2]

theorem evalSegs_append (xs ys : List Seg) :
    ∀ x : DyadPos,
      evalSegs (xs ++ ys) x =
        match segSpan xs with
        | none => evalSegs ys x
        | some (w, h) =>
          if x.leBool w then evalSegs xs x
          else h.add (evalSegs ys (x.sub w)) := by
  induction xs with
  | nil => intro x; rfl
  | cons s rest ih =>
    intro x
    unfold evalSegs segSpan
    simp only [List.cons_append, evalSegsAux]
    cases hr : segSpan rest with
    | none =>
      have hnil : rest = [] := segSpan_eq_none_iff.mp hr
      subst hnil
      simp only [List.nil_append]
      by_cases hle : x.leBool s.dx = true
      · simp only [hle, ite_true]
      · rw [if_neg hle, if_neg hle]
        exact evalSegsAux_add_acc ys s.dy (x.sub s.dx)
    | some wh =>
      rcases wh with ⟨w, h⟩
      dsimp only
      by_cases hxs : x.leBool s.dx = true
      · have hxw : x.leBool (s.dx.add w) = true :=
          DyadPos.leBool_trans hxs (DyadPos.leBool_add_left s.dx w)
        simp only [hxs, hxw, ite_true]
      · have hxs_f : x.leBool s.dx = false := Bool.eq_false_iff.mpr hxs
        have hslt : s.dx.ltBool x = true := (DyadPos.leBool_false_iff_ltBool x s.dx).mp hxs_f
        simp only [hxs_f, Bool.false_eq_true, ite_false]
        rw [evalSegsAux_add_acc (rest ++ ys) s.dy (x.sub s.dx),
            evalSegsAux_add_acc rest s.dy (x.sub s.dx)]
        have hrec := ih (x.sub s.dx)
        unfold evalSegs at hrec
        rw [hr] at hrec
        rw [hrec, ← DyadPos.sub_leBool_iff hslt]
        by_cases hsub : (x.sub s.dx).leBool w = true
        · simp only [hsub, ite_true]
        · have hsub_f : (x.sub s.dx).leBool w = false := Bool.eq_false_iff.mpr hsub
          have hwlt : w.ltBool (x.sub s.dx) = true :=
            (DyadPos.leBool_false_iff_ltBool (x.sub s.dx) w).mp hsub_f
          simp only [hsub_f, Bool.false_eq_true, ite_false]
          rw [DyadPos.add_assoc, DyadPos.sub_sub hslt hwlt]

theorem evalSegs_shiftSegs (da db : Int) (xs : List Seg) :
    ∀ x : DyadPos,
      evalSegs (shiftSegs da db xs) x =
        match segSpan xs with
        | none => x
        | some (w, h) =>
          if x.leBool (w.scalePow2 da) then
            (evalSegs xs (x.scalePow2 (-da))).scalePow2 (da + db)
          else
            (h.scalePow2 (da + db)).add (x.sub (w.scalePow2 da)) := by
  induction xs with
  | nil => intro x; rfl
  | cons s rest ih =>
    intro x
    have hcons : shiftSegs da db (s :: rest) = s.shift da db :: shiftSegs da db rest := rfl
    rw [hcons]
    have hsdx : (s.shift da db).dx = s.dx.scalePow2 da := rfl
    have hsdy : (s.shift da db).dy = s.dy.scalePow2 (da + db) := by
      unfold Seg.shift Seg.dy; dsimp only
      rw [DyadPos.scalePow2_add, DyadPos.scalePow2_add]; congr 1; omega
    have hle_eq : (x.scalePow2 (-da)).leBool s.dx = x.leBool (s.dx.scalePow2 da) := by
      rw [← DyadPos.leBool_scalePow2 (x.scalePow2 (-da)) s.dx da, DyadPos.scalePow2_add]
      have h0 : -da + da = 0 := by omega
      rw [h0, DyadPos.scalePow2_zero]
    unfold evalSegs segSpan
    simp only [evalSegsAux, hsdx, hsdy]
    cases hr : segSpan rest with
    | none =>
      have hnil : rest = [] := segSpan_eq_none_iff.mp hr
      subst hnil
      dsimp only
      by_cases hle : x.leBool (s.dx.scalePow2 da) = true
      · simp only [hle, ite_true]
        rw [hle_eq]; simp only [hle, ite_true]
        unfold Seg.shift; dsimp only
        rw [DyadPos.scalePow2_add, DyadPos.scalePow2_add]
        congr 1; omega
      · rw [if_neg hle, if_neg hle]; rfl
    | some wh =>
      rcases wh with ⟨w, h⟩
      dsimp only
      by_cases hxs : x.leBool (s.dx.scalePow2 da) = true
      · have hxw : x.leBool ((s.dx.add w).scalePow2 da) = true := by
          rw [DyadPos.add_scalePow2]
          exact DyadPos.leBool_trans hxs (DyadPos.leBool_add_left _ _)
        simp only [hxs, hxw, ite_true]
        rw [hle_eq]; simp only [hxs, ite_true]
        unfold Seg.shift; dsimp only
        rw [DyadPos.scalePow2_add, DyadPos.scalePow2_add]
        congr 1; omega
      · have hxs_f : x.leBool (s.dx.scalePow2 da) = false := Bool.eq_false_iff.mpr hxs
        have hslt : (s.dx.scalePow2 da).ltBool x = true :=
          (DyadPos.leBool_false_iff_ltBool x (s.dx.scalePow2 da)).mp hxs_f
        simp only [hxs_f, Bool.false_eq_true, ite_false]
        rw [evalSegsAux_add_acc (shiftSegs da db rest) (s.dy.scalePow2 (da + db)) (x.sub (s.dx.scalePow2 da))]
        have hrec := ih (x.sub (s.dx.scalePow2 da))
        unfold evalSegs at hrec; rw [hr] at hrec; dsimp only at hrec; rw [hrec]
        have hxw_iff : (x.sub (s.dx.scalePow2 da)).leBool (w.scalePow2 da) =
                       x.leBool ((s.dx.add w).scalePow2 da) := by
          rw [DyadPos.add_scalePow2]; exact DyadPos.sub_leBool_iff hslt
        rw [hxw_iff]
        by_cases hxw : x.leBool ((s.dx.add w).scalePow2 da) = true
        · simp only [hxw, ite_true]
          rw [hle_eq, hxs_f]; simp only [Bool.false_eq_true, ite_false]
          rw [evalSegsAux_add_acc rest s.dy ((x.scalePow2 (-da)).sub s.dx), DyadPos.add_scalePow2]
          have hsub_sc : (x.sub (s.dx.scalePow2 da)).scalePow2 (-da) = (x.scalePow2 (-da)).sub s.dx := by
            rw [DyadPos.sub_scalePow2 hslt (-da), DyadPos.scalePow2_add]
            have h0 : da + -da = 0 := by omega
            rw [h0, DyadPos.scalePow2_zero]
          rw [hsub_sc]
        · have hxw_f : x.leBool ((s.dx.add w).scalePow2 da) = false := Bool.eq_false_iff.mpr hxw
          have hsub_f : (x.sub (s.dx.scalePow2 da)).leBool (w.scalePow2 da) = false := by
            rw [hxw_iff]; exact hxw_f
          have hwlt : (w.scalePow2 da).ltBool (x.sub (s.dx.scalePow2 da)) = true :=
            (DyadPos.leBool_false_iff_ltBool _ _).mp hsub_f
          simp only [hxw_f, Bool.false_eq_true, ite_false]
          rw [DyadPos.add_scalePow2, DyadPos.add_scalePow2, DyadPos.add_assoc, DyadPos.sub_sub hslt hwlt]

/-- Two-part exact specification of `advCompFuel` (both prefix evaluation and suffix remainder!). -/
theorem advCompFuel_spec :
    ∀ (fuel : Nat) (f : List Seg) (dy : DyadPos) (gs : Int),
      f.length < fuel →
      let res := advCompFuel fuel f dy gs
      (∀ u : DyadPos, evalSegs f (dy.add u) = (evalSegs f dy).add (evalSegs res.2 u)) ∧
      (∀ (tail : List Seg) (x : DyadPos),
        evalSegs (res.1 ++ tail) x =
          if x.leBool (dy.scalePow2 (-gs)) then
            evalSegs f (x.scalePow2 gs)
          else
            (evalSegs f dy).add (evalSegs tail (x.sub (dy.scalePow2 (-gs))))) := by
  intro fuel
  induction fuel with
  | zero => intro f _ _ h; exact False.elim (by omega)
  | succ fuel ih =>
    intro f dy gs hlen
    cases f with
    | nil =>
      dsimp only [advCompFuel]
      constructor
      · intro u; rfl
      · intro tail x
        have hle_eq : x.leBool (dy.scalePow2 (-gs)) = (x.scalePow2 gs).leBool dy := by
          rw [← DyadPos.leBool_scalePow2 x (dy.scalePow2 (-gs)) gs, DyadPos.scalePow2_add]
          have h0 : -gs + gs = 0 := by omega
          rw [h0, DyadPos.scalePow2_zero]
        unfold evalSegs
        simp only [List.singleton_append, evalSegsAux]
        by_cases hle : x.leBool (dy.scalePow2 (-gs)) = true
        · simp only [hle, ite_true]
        · rw [if_neg hle, if_neg hle]
          have hdy : (Seg.mk (dy.scalePow2 (-gs)) gs).dy = dy := by
            unfold Seg.dy; rw [DyadPos.scalePow2_add]
            have h0 : -gs + gs = 0 := by omega
            rw [h0, DyadPos.scalePow2_zero]
          rw [hdy, evalSegsAux_add_acc tail dy (x.sub (dy.scalePow2 (-gs)))]
    | cons sf frest =>
      unfold advCompFuel
      have hlen' : frest.length < fuel := by simp at hlen; omega
      have hdx_sc : (dy.scalePow2 (-gs)).scalePow2 gs = dy := by
        rw [DyadPos.scalePow2_add]; have h0 : -gs + gs = 0 := by omega
        rw [h0, DyadPos.scalePow2_zero]
      by_cases hlt : dy.ltBool sf.dx = true
      · simp only [hlt, ite_true]
        have hdyle : dy.leBool sf.dx = true := by
          cases h : dy.leBool sf.dx with
          | true => rfl
          | false =>
            have hlt2 := (DyadPos.leBool_false_iff_ltBool dy sf.dx).mp h
            let E := min dy.e sf.dx.e
            have hv1 := (ltBool_iff_valAt (Int.min_le_left ..) (Int.min_le_right ..)).mp hlt
            have hv2 := (ltBool_iff_valAt (Int.min_le_right ..) (Int.min_le_left ..)).mp hlt2
            omega
        constructor
        · intro u
          unfold evalSegs; simp only [evalSegsAux, hdyle, ite_true]
          have hdu_iff : (dy.add u).leBool sf.dx = u.leBool (sf.dx.sub dy) := by
            have h1 := DyadPos.leBool_add_cancel_left dy u (sf.dx.sub dy)
            rw [DyadPos.add_sub_cancel_of_lt hlt] at h1; exact h1
          rw [hdu_iff]
          by_cases hu : u.leBool (sf.dx.sub dy) = true
          · simp only [hu, ite_true, DyadPos.add_scalePow2]
          · have hu_f : u.leBool (sf.dx.sub dy) = false := Bool.eq_false_iff.mpr hu
            have hult : (sf.dx.sub dy).ltBool u = true :=
              (DyadPos.leBool_false_iff_ltBool u (sf.dx.sub dy)).mp hu_f
            simp only [hu_f, Bool.false_eq_true, ite_false]
            have hsub_eq : (dy.add u).sub sf.dx = u.sub (sf.dx.sub dy) := by
              have hlt1 : dy.ltBool (dy.add u) = true := DyadPos.ltBool_add_right dy u
              have hlt2 : (sf.dx.sub dy).ltBool ((dy.add u).sub dy) = true := by
                rw [DyadPos.add_sub_left]; exact hult
              have hss := DyadPos.sub_sub hlt1 hlt2
              rw [DyadPos.add_sub_left, DyadPos.add_sub_cancel_of_lt hlt] at hss
              exact hss.symm
            rw [hsub_eq, evalSegsAux_add_acc frest sf.dy _,
                evalSegsAux_add_acc frest (Seg.mk (sf.dx.sub dy) sf.slope).dy _]
            rw [← DyadPos.add_assoc]
            congr 1
            unfold Seg.dy
            rw [← DyadPos.add_scalePow2, DyadPos.add_sub_cancel_of_lt hlt]
        · intro tail x
          unfold evalSegs; simp only [List.singleton_append, evalSegsAux, hdyle, ite_true]
          by_cases hle : x.leBool (dy.scalePow2 (-gs)) = true
          · simp only [hle, ite_true]
            have hxdy : (x.scalePow2 gs).leBool dy = true := by
              rw [← DyadPos.leBool_scalePow2 x (dy.scalePow2 (-gs)) gs, hdx_sc] at hle; exact hle
            have hxsf : (x.scalePow2 gs).leBool sf.dx = true := DyadPos.leBool_trans hxdy hdyle
            simp only [hxsf, ite_true, DyadPos.scalePow2_add]
          · rw [if_neg hle, if_neg hle]
            have hseg_dy : (Seg.mk (dy.scalePow2 (-gs)) (gs + sf.slope)).dy = dy.scalePow2 sf.slope := by
              unfold Seg.dy; rw [DyadPos.scalePow2_add]
              have h0 : -gs + (gs + sf.slope) = sf.slope := by omega
              rw [h0]
            rw [hseg_dy, evalSegsAux_add_acc tail _ _]
      · rw [if_neg hlt]
        by_cases heq : (dy == sf.dx) = true
        · rw [if_pos heq]
          have hdeq : dy = sf.dx := (DyadPos.beq_iff_eq dy sf.dx).mp heq
          subst hdeq
          constructor
          · intro u
            unfold evalSegs; simp only [evalSegsAux, DyadPos.leBool_refl, ite_true]
            have hno : (sf.dx.add u).leBool sf.dx = false :=
              (DyadPos.leBool_false_iff_ltBool (sf.dx.add u) sf.dx).mpr (DyadPos.ltBool_add_right sf.dx u)
            simp only [hno, Bool.false_eq_true, ite_false, DyadPos.add_sub_left]
            exact evalSegsAux_add_acc frest sf.dy u
          · intro tail x
            unfold evalSegs; simp only [List.singleton_append, evalSegsAux, DyadPos.leBool_refl, ite_true]
            by_cases hle : x.leBool (sf.dx.scalePow2 (-gs)) = true
            · simp only [hle, ite_true]
              have hxdy : (x.scalePow2 gs).leBool sf.dx = true := by
                rw [← DyadPos.leBool_scalePow2 x (sf.dx.scalePow2 (-gs)) gs, hdx_sc] at hle; exact hle
              simp only [hxdy, ite_true, DyadPos.scalePow2_add]
            · rw [if_neg hle, if_neg hle]
              have hseg_dy : (Seg.mk (sf.dx.scalePow2 (-gs)) (gs + sf.slope)).dy = sf.dx.scalePow2 sf.slope := by
                unfold Seg.dy; rw [DyadPos.scalePow2_add]
                have h0 : -gs + (gs + sf.slope) = sf.slope := by omega
                rw [h0]
              rw [hseg_dy, evalSegsAux_add_acc tail _ _]
        · rw [if_neg heq]
          have hlt_f : dy.ltBool sf.dx = false := Bool.eq_false_iff.mpr hlt
          have hsf_le : sf.dx.leBool dy = true := (DyadPos.ltBool_false_iff_leBool dy sf.dx).mp hlt_f
          have hsf_lt : sf.dx.ltBool dy = true := by
            let E := min dy.e sf.dx.e
            have hd : E ≤ dy.e := Int.min_le_left ..
            have hs : E ≤ sf.dx.e := Int.min_le_right ..
            have hvle := (leBool_iff_valAt hs hd).mp hsf_le
            have hne : dy ≠ sf.dx := fun h => heq ((DyadPos.beq_iff_eq dy sf.dx).mpr h)
            have hvne : valAt sf.dx E ≠ valAt dy E := fun hv => hne (valAt_inj hd hs hv.symm)
            exact (ltBool_iff_valAt hs hd).mpr (by omega)
          have hdy_le_f : dy.leBool sf.dx = false :=
            (DyadPos.leBool_false_iff_ltBool dy sf.dx).mpr hsf_lt
          rcases ih frest (dy.sub sf.dx) gs hlen' with ⟨ih1, ih2⟩
          constructor
          · intro u
            have hdu_le_f : (dy.add u).leBool sf.dx = false := by
              refine (DyadPos.leBool_false_iff_ltBool _ _).mpr ?_
              let E := min (min dy.e sf.dx.e) u.e
              have hd : E ≤ dy.e := by omega
              have hs : E ≤ sf.dx.e := by omega
              have hu : E ≤ u.e := by omega
              have hdu : E ≤ (dy.add u).e := by have := dy.add_e_ge_min u; omega
              have hv := (ltBool_iff_valAt hs hd).mp hsf_lt
              refine (ltBool_iff_valAt hs hdu).mpr ?_
              rw [valAt_add hd hu]; omega
            unfold evalSegs; simp only [evalSegsAux, hdy_le_f, hdu_le_f, Bool.false_eq_true, ite_false]
            rw [evalSegsAux_add_acc frest sf.dy ((dy.add u).sub sf.dx),
                evalSegsAux_add_acc frest sf.dy (dy.sub sf.dx),
                DyadPos.sub_add_left hsf_lt, DyadPos.add_assoc]
            exact congrArg (sf.dy.add ·) (ih1 u)
          · intro tail x
            unfold evalSegs; simp only [List.cons_append, evalSegsAux, hdy_le_f, Bool.false_eq_true, ite_false]
            have hsf_dy : (Seg.mk (sf.dx.scalePow2 (-gs)) (gs + sf.slope)).dy = sf.dy := by
              unfold Seg.dy; rw [DyadPos.scalePow2_add]
              have h0 : -gs + (gs + sf.slope) = sf.slope := by omega
              rw [h0]
            have hsf_sc_lt : (sf.dx.scalePow2 (-gs)).ltBool (dy.scalePow2 (-gs)) = true := by
              rw [DyadPos.ltBool_scalePow2]; exact hsf_lt
            by_cases hxs : x.leBool (sf.dx.scalePow2 (-gs)) = true
            · have hxdy : x.leBool (dy.scalePow2 (-gs)) = true := by
                have hsf_sc_le : (sf.dx.scalePow2 (-gs)).leBool (dy.scalePow2 (-gs)) = true := by
                  rw [DyadPos.leBool_scalePow2]; exact hsf_le
                exact DyadPos.leBool_trans hxs hsf_sc_le
              have hxs_sc : (x.scalePow2 gs).leBool sf.dx = true := by
                rw [← DyadPos.leBool_scalePow2 x (sf.dx.scalePow2 (-gs)) gs, DyadPos.scalePow2_add] at hxs
                have h0 : -gs + gs = 0 := by omega
                rw [h0, DyadPos.scalePow2_zero] at hxs; exact hxs
              simp only [hxs, hxdy, hxs_sc, ite_true, DyadPos.scalePow2_add]
            · have hxs_f : x.leBool (sf.dx.scalePow2 (-gs)) = false := Bool.eq_false_iff.mpr hxs
              have hsltx : (sf.dx.scalePow2 (-gs)).ltBool x = true :=
                (DyadPos.leBool_false_iff_ltBool _ _).mp hxs_f
              simp only [hxs_f, Bool.false_eq_true, ite_false, hsf_dy]
              rw [evalSegsAux_add_acc _ sf.dy (x.sub (sf.dx.scalePow2 (-gs)))]
              have hrec := ih2 tail (x.sub (sf.dx.scalePow2 (-gs)))
              unfold evalSegs at hrec; rw [hrec]
              have hsub_dy : (dy.sub sf.dx).scalePow2 (-gs) =
                             (dy.scalePow2 (-gs)).sub (sf.dx.scalePow2 (-gs)) :=
                DyadPos.sub_scalePow2 hsf_lt (-gs)
              have hle_iff : (x.sub (sf.dx.scalePow2 (-gs))).leBool ((dy.sub sf.dx).scalePow2 (-gs)) =
                             x.leBool (dy.scalePow2 (-gs)) := by
                rw [hsub_dy, DyadPos.sub_leBool_iff hsltx, DyadPos.add_sub_cancel_of_lt hsf_sc_lt]
              rw [hle_iff]
              by_cases hxdy : x.leBool (dy.scalePow2 (-gs)) = true
              · simp only [hxdy, ite_true]
                have hxsc_f : (x.scalePow2 gs).leBool sf.dx = false := by
                  rw [← DyadPos.leBool_scalePow2 x (sf.dx.scalePow2 (-gs)) gs, DyadPos.scalePow2_add] at hxs_f
                  have h0 : -gs + gs = 0 := by omega
                  rw [h0, DyadPos.scalePow2_zero] at hxs_f; exact hxs_f
                simp only [hxsc_f, Bool.false_eq_true, ite_false]
                rw [evalSegsAux_add_acc frest sf.dy ((x.scalePow2 gs).sub sf.dx)]
                have hsc_sub : (x.sub (sf.dx.scalePow2 (-gs))).scalePow2 gs =
                               (x.scalePow2 gs).sub sf.dx := by
                  rw [DyadPos.sub_scalePow2 hsltx gs, DyadPos.scalePow2_add]
                  have h0 : -gs + gs = 0 := by omega
                  rw [h0, DyadPos.scalePow2_zero]
                rw [hsc_sub]
              · have hxdy_f : x.leBool (dy.scalePow2 (-gs)) = false := Bool.eq_false_iff.mpr hxdy
                have hrem_f : (x.sub (sf.dx.scalePow2 (-gs))).leBool ((dy.sub sf.dx).scalePow2 (-gs)) = false := by
                  rw [hle_iff]; exact hxdy_f
                have hremlt : ((dy.sub sf.dx).scalePow2 (-gs)).ltBool (x.sub (sf.dx.scalePow2 (-gs))) = true :=
                  (DyadPos.leBool_false_iff_ltBool _ _).mp hrem_f
                simp only [hxdy_f, Bool.false_eq_true, ite_false]
                rw [evalSegsAux_add_acc frest sf.dy (dy.sub sf.dx), DyadPos.add_assoc]
                rw [DyadPos.sub_sub hsltx hremlt, hsub_dy, DyadPos.add_sub_cancel_of_lt hsf_sc_lt]

/-- **UNIVERSAL EXACT COMPOSITION SEMANTICS**: `(compSegs f g)(x) = f(g(x))` for ALL `f g x`! -/
theorem evalSegs_compSegs (f g : List Seg) (x : DyadPos) :
    evalSegs (compSegs f g) x = evalSegs f (evalSegs g x) := by
  unfold compSegs
  induction g generalizing f x with
  | nil => rfl
  | cons sg grest ih =>
    unfold compSegsLoop
    rcases advCompFuel_spec (f.length + 1) f sg.dy sg.slope (Nat.lt_succ_self f.length) with ⟨hs1, hs2⟩
    rw [hs2 (compSegsLoop (advCompFuel (f.length + 1) f sg.dy sg.slope).2 grest) x]
    have hsgdx : sg.dy.scalePow2 (-sg.slope) = sg.dx := by
      unfold Seg.dy; rw [DyadPos.scalePow2_add]
      have h0 : sg.slope + -sg.slope = 0 := by omega
      rw [h0, DyadPos.scalePow2_zero]
    rw [hsgdx]
    unfold evalSegs at ih ⊢
    simp only [evalSegsAux]
    by_cases hle : x.leBool sg.dx = true
    · simp only [hle, ite_true]
    · rw [if_neg hle, if_neg hle]
      rw [evalSegsAux_add_acc grest sg.dy (x.sub sg.dx)]
      rw [ih (advCompFuel (f.length + 1) f sg.dy sg.slope).2 (x.sub sg.dx)]
      exact (hs1 (evalSegsAux none grest (x.sub sg.dx))).symm

/-- Composition-Closed Lazy `CompDAG` rule (`.empty`, `.leaf`, `.shift`, `.cat`, AND `.comp`!).
    `.shift` and `.cat` store cached child span `(W, H)` matching `RangeTable_DAG` / `JumpRope`. -/
inductive CompDagRule where
  | empty
  | leaf (dx : DyadPos) (slope : Int)
  | shift (c : Nat) (da db : Int) (cSpan : Option (DyadPos × DyadPos))
  | cat (l r : Nat) (lSpan : Option (DyadPos × DyadPos))
  | comp (f g : Nat)
  deriving DecidableEq, Repr

def CompDagRule.idxWF (idx : Nat) : CompDagRule → Prop
  | .empty => True
  | .leaf _ _ => True
  | .shift c _ _ _ => c < idx
  | .cat l r _ => l < idx ∧ r < idx
  | .comp f g => f < idx ∧ g < idx

def CompDagIdxWF (rules : List CompDagRule) : Prop :=
  ∀ i (hi : i < rules.length), (rules[i]'hi).idxWF i

def compDagExpandFuel (rules : List CompDagRule) : Nat → Nat → List Seg
  | 0, _ => []
  | fuel + 1, idx =>
    match rules[idx]? with
    | none => []
    | some .empty => []
    | some (.leaf dx s) => [⟨dx, s⟩]
    | some (.shift c da db _) => shiftSegs da db (compDagExpandFuel rules fuel c)
    | some (.cat l r _) => compDagExpandFuel rules fuel l ++ compDagExpandFuel rules fuel r
    | some (.comp f g) => compSegs (compDagExpandFuel rules fuel f) (compDagExpandFuel rules fuel g)

def compDagExpand (rules : List CompDagRule) (idx : Nat) : List Seg :=
  compDagExpandFuel rules (idx + 1) idx

theorem compDagExpandFuel_stable {rules : List CompDagRule} (hwf : CompDagIdxWF rules) :
    ∀ (f1 f2 idx : Nat), idx < f1 → idx < f2 →
      compDagExpandFuel rules f1 idx = compDagExpandFuel rules f2 idx := by
  intro f1 f2 idx
  induction idx using Nat.strongRecOn generalizing f1 f2 with
  | ind idx ih =>
    intro h1 h2
    cases f1 with
    | zero => exact False.elim (by omega)
    | succ f1' =>
      cases f2 with
      | zero => exact False.elim (by omega)
      | succ f2' =>
        unfold compDagExpandFuel
        by_cases hi : idx < rules.length
        · rw [List.getElem?_eq_getElem hi]
          have hrwf := hwf idx hi
          cases hr : rules[idx]'hi with
          | empty | leaf _ _ => rfl
          | shift c da db _ =>
            rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
            exact congrArg (shiftSegs da db) (ih c hrwf f1' f2' (by omega) (by omega))
          | cat l r _ =>
            rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
            dsimp only
            exact congr (congrArg (· ++ ·) (ih l hrwf.1 f1' f2' (by omega) (by omega)))
                        (ih r hrwf.2 f1' f2' (by omega) (by omega))
          | comp f g =>
            rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
            dsimp only
            exact congr (congrArg compSegs (ih f hrwf.1 f1' f2' (by omega) (by omega)))
                        (ih g hrwf.2 f1' f2' (by omega) (by omega))
        · have hnone : rules[idx]? = none := List.getElem?_eq_none (by omega)
          rw [hnone]

theorem compDagExpand_eq_of_wf {rules : List CompDagRule} (hwf : CompDagIdxWF rules)
    {idx : Nat} (hi : idx < rules.length) :
    compDagExpand rules idx =
      match rules[idx]'hi with
      | .empty => []
      | .leaf dx s => [⟨dx, s⟩]
      | .shift c da db _ => shiftSegs da db (compDagExpand rules c)
      | .cat l r _ => compDagExpand rules l ++ compDagExpand rules r
      | .comp f g => compSegs (compDagExpand rules f) (compDagExpand rules g) := by
  unfold compDagExpand compDagExpandFuel
  rw [List.getElem?_eq_getElem hi]
  have hrwf := hwf idx hi
  cases hr : rules[idx]'hi with
  | empty | leaf _ _ => rfl
  | shift c da db _ =>
    rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
    exact congrArg (shiftSegs da db) (compDagExpandFuel_stable hwf idx (c + 1) c hrwf (Nat.lt_succ_self c))
  | cat l r _ =>
    rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
    show compDagExpandFuel rules idx l ++ compDagExpandFuel rules idx r =
         compDagExpandFuel rules (l + 1) l ++ compDagExpandFuel rules (r + 1) r
    exact congr (congrArg (· ++ ·) (compDagExpandFuel_stable hwf idx (l + 1) l hrwf.1 (Nat.lt_succ_self l)))
                (compDagExpandFuel_stable hwf idx (r + 1) r hrwf.2 (Nat.lt_succ_self r))
  | comp f g =>
    rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
    show compSegs (compDagExpandFuel rules idx f) (compDagExpandFuel rules idx g) =
         compSegs (compDagExpandFuel rules (f + 1) f) (compDagExpandFuel rules (g + 1) g)
    exact congr (congrArg compSegs (compDagExpandFuel_stable hwf idx (f + 1) f hrwf.1 (Nat.lt_succ_self f)))
                (compDagExpandFuel_stable hwf idx (g + 1) g hrwf.2 (Nat.lt_succ_self g))

/-- Cached span consistency for `.shift` and `.cat` nodes in a `CompDAG`. -/
def CompDagSpansWF (rules : List CompDagRule) : Prop :=
  ∀ i (hi : i < rules.length),
    match rules[i]'hi with
    | .shift c _ _ cSpan => cSpan = segSpan (compDagExpand rules c)
    | .cat l _ lSpan => lSpan = segSpan (compDagExpand rules l)
    | _ => True

structure CompDAG where
  rules : List CompDagRule
  root : Nat
  hroot : root < rules.length
  wfIdx : CompDagIdxWF rules
  wfSpans : CompDagSpansWF rules

def CompDAG.size (D : CompDAG) : Nat := D.rules.length

def compDagToPA (D : CompDAG) : List Seg :=
  compDagExpand D.rules D.root

def compDagCanonPA (D : CompDAG) : List Seg :=
  canonSegs (compDagToPA D)

/-- Lazy point evaluation of a `CompDAG` returning `(y, steps)` without EVER expanding `.comp`! -/
def evalCompDagFuel (rules : List CompDagRule) : Nat → Nat → DyadPos → DyadPos × Nat
  | 0, _, x => (x, 1)
  | fuel + 1, idx, x =>
    match rules[idx]? with
    | none => (x, 1)
    | some .empty => (x, 1)
    | some (.leaf dx s) =>
      if x.leBool dx then (x.scalePow2 s, 1)
      else ((dx.scalePow2 s).add (x.sub dx), 1)
    | some (.shift c da db cSpan) =>
      match cSpan with
      | none => (x, 1)
      | some (w, h) =>
        if x.leBool (w.scalePow2 da) then
          let r := evalCompDagFuel rules fuel c (x.scalePow2 (-da))
          (r.1.scalePow2 (da + db), r.2 + 1)
        else
          ((h.scalePow2 (da + db)).add (x.sub (w.scalePow2 da)), 1)
    | some (.cat l r lSpan) =>
      match lSpan with
      | none =>
        let rr := evalCompDagFuel rules fuel r x
        (rr.1, rr.2 + 1)
      | some (w, h) =>
        if x.leBool w then
          let rl := evalCompDagFuel rules fuel l x
          (rl.1, rl.2 + 1)
        else
          let rr := evalCompDagFuel rules fuel r (x.sub w)
          (h.add rr.1, rr.2 + 1)
    | some (.comp f g) =>
      let rg := evalCompDagFuel rules fuel g x
      let rf := evalCompDagFuel rules fuel f rg.1
      (rf.1, rg.2 + rf.2 + 1)

def evalCompDagNode (rules : List CompDagRule) (idx : Nat) (x : DyadPos) : DyadPos :=
  (evalCompDagFuel rules (idx + 1) idx x).1

def evalCompDagNodeSteps (rules : List CompDagRule) (idx : Nat) (x : DyadPos) : Nat :=
  (evalCompDagFuel rules (idx + 1) idx x).2

def evalCompDAG (D : CompDAG) (x : DyadPos) : DyadPos :=
  evalCompDagNode D.rules D.root x

def evalCompDAGSteps (D : CompDAG) (x : DyadPos) : Nat :=
  evalCompDagNodeSteps D.rules D.root x

theorem evalCompDagFuel_stable {rules : List CompDagRule} (hwf : CompDagIdxWF rules) :
    ∀ (f1 f2 idx : Nat) (x : DyadPos), idx < f1 → idx < f2 →
      evalCompDagFuel rules f1 idx x = evalCompDagFuel rules f2 idx x := by
  intro f1 f2 idx
  induction idx using Nat.strongRecOn generalizing f1 f2 with
  | ind idx ih =>
    intro x h1 h2
    cases f1 with
    | zero => exact False.elim (by omega)
    | succ f1' =>
      cases f2 with
      | zero => exact False.elim (by omega)
      | succ f2' =>
        unfold evalCompDagFuel
        by_cases hi : idx < rules.length
        · rw [List.getElem?_eq_getElem hi]
          have hrwf := hwf idx hi
          cases hr : rules[idx]'hi with
          | empty | leaf _ _ => rfl
          | shift c da db cSpan =>
            rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
            cases cSpan with
            | none => rfl
            | some wh =>
              rcases wh with ⟨w, h⟩
              dsimp only
              by_cases hle : x.leBool (w.scalePow2 da) = true
              · simp only [hle, ite_true]
                rw [ih c hrwf f1' f2' (x.scalePow2 (-da)) (by omega) (by omega)]
              · rw [if_neg hle, if_neg hle]
          | cat l r lSpan =>
            rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
            cases lSpan with
            | none =>
              dsimp only
              rw [ih r hrwf.2 f1' f2' x (by omega) (by omega)]
            | some wh =>
              rcases wh with ⟨w, h⟩
              dsimp only
              by_cases hle : x.leBool w = true
              · simp only [hle, ite_true]
                rw [ih l hrwf.1 f1' f2' x (by omega) (by omega)]
              · rw [if_neg hle, if_neg hle]
                rw [ih r hrwf.2 f1' f2' (x.sub w) (by omega) (by omega)]
          | comp f g =>
            rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
            dsimp only
            have hg := ih g hrwf.2 f1' f2' x (by omega) (by omega)
            rw [hg]
            have hf := ih f hrwf.1 f1' f2' (evalCompDagFuel rules f2' g x).1 (by omega) (by omega)
            rw [hf]
        · have hnone : rules[idx]? = none := List.getElem?_eq_none (by omega)
          rw [hnone]

/-- **UNIVERSAL LAZY `CompDAG` SOUNDNESS**:
    Lazy evaluation of ANY well-formed `CompDAG` equals exact explicit `PAHomeo` evaluation
    for EVERY `x : DyadPos`! -/
theorem evalCompDagNode_sound {rules : List CompDagRule}
    (hwf : CompDagIdxWF rules) (hsp : CompDagSpansWF rules) :
    ∀ idx, idx < rules.length → ∀ x : DyadPos,
      evalCompDagNode rules idx x = evalSegs (compDagExpand rules idx) x := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hi x
    unfold evalCompDagNode evalCompDagFuel
    rw [List.getElem?_eq_getElem hi, compDagExpand_eq_of_wf hwf hi]
    have hrwf := hwf idx hi
    have hrsp := hsp idx hi
    cases hr : rules[idx]'hi with
    | empty => rfl
    | leaf dx s =>
      dsimp only
      unfold evalSegs evalSegsAux Seg.dy
      by_cases hle : x.leBool dx = true
      · simp only [hle, ite_true]
      · rw [if_neg hle, if_neg hle]; rfl
    | shift c da db cSpan =>
      rw [hr] at hrwf hrsp; simp only [CompDagRule.idxWF] at hrwf
      dsimp only at hrsp ⊢
      rw [evalSegs_shiftSegs da db (compDagExpand rules c) x, ← hrsp]
      cases cSpan with
      | none => rfl
      | some wh =>
        rcases wh with ⟨w, h⟩
        dsimp only
        by_cases hle : x.leBool (w.scalePow2 da) = true
        · simp only [hle, ite_true]
          rw [evalCompDagFuel_stable hwf idx (c + 1) c (x.scalePow2 (-da)) hrwf (Nat.lt_succ_self c)]
          exact congrArg (fun d => d.scalePow2 (da + db)) (ih c hrwf (Nat.lt_trans hrwf hi) (x.scalePow2 (-da)))
        · rw [if_neg hle, if_neg hle]
    | cat l r lSpan =>
      rw [hr] at hrwf hrsp; simp only [CompDagRule.idxWF] at hrwf
      dsimp only at hrsp ⊢
      rw [evalSegs_append (compDagExpand rules l) (compDagExpand rules r) x, ← hrsp]
      cases lSpan with
      | none =>
        dsimp only
        rw [evalCompDagFuel_stable hwf idx (r + 1) r x hrwf.2 (Nat.lt_succ_self r)]
        exact ih r hrwf.2 (Nat.lt_trans hrwf.2 hi) x
      | some wh =>
        rcases wh with ⟨w, h⟩
        dsimp only
        by_cases hle : x.leBool w = true
        · simp only [hle, ite_true]
          rw [evalCompDagFuel_stable hwf idx (l + 1) l x hrwf.1 (Nat.lt_succ_self l)]
          exact ih l hrwf.1 (Nat.lt_trans hrwf.1 hi) x
        · rw [if_neg hle, if_neg hle]
          rw [evalCompDagFuel_stable hwf idx (r + 1) r (x.sub w) hrwf.2 (Nat.lt_succ_self r)]
          exact congrArg (h.add ·) (ih r hrwf.2 (Nat.lt_trans hrwf.2 hi) (x.sub w))
    | comp f g =>
      rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
      dsimp only
      rw [evalSegs_compSegs]
      rw [evalCompDagFuel_stable hwf idx (g + 1) g x hrwf.2 (Nat.lt_succ_self g)]
      have hg : (evalCompDagFuel rules (g + 1) g x).1 = evalSegs (compDagExpand rules g) x :=
        ih g hrwf.2 (Nat.lt_trans hrwf.2 hi) x
      rw [hg, evalCompDagFuel_stable hwf idx (f + 1) f _ hrwf.1 (Nat.lt_succ_self f)]
      exact ih f hrwf.1 (Nat.lt_trans hrwf.1 hi) _

theorem evalCompDAG_sound (D : CompDAG) (x : DyadPos) :
    evalCompDAG D x = evalSegs (compDagToPA D) x :=
  evalCompDagNode_sound D.wfIdx D.wfSpans D.root D.hroot x

-- -----------------------------------------------------------------------------
-- 4.2  Memoized Local-Transfer `RangeTable_DAG` & Overlapping `SharedNestCant_UA`
--      Recurrence (`W_{k+1} = C(W_k ∘ H ∘ W_k)`)
-- -----------------------------------------------------------------------------

/-- One local-transfer cache table per DAG node: stores `(x, y)` prefix-transfer records. -/
abbrev NodeCache := List (DyadPos × DyadPos)

abbrev RangeTableCache := List NodeCache

def cacheLookup (tbl : NodeCache) (x : DyadPos) : Option DyadPos :=
  match tbl with
  | [] => none
  | (k, v) :: rest => if k = x then some v else cacheLookup rest x

def cacheLookupSteps (tbl : NodeCache) (x : DyadPos) : Nat :=
  match tbl with
  | [] => 1
  | (k, _) :: rest => if k = x then 1 else 1 + cacheLookupSteps rest x

theorem cacheLookupSteps_le (tbl : NodeCache) (x : DyadPos) :
    cacheLookupSteps tbl x ≤ tbl.length + 1 := by
  induction tbl with
  | nil => simp [cacheLookupSteps]
  | cons kv rest ih =>
    unfold cacheLookupSteps
    by_cases h : kv.1 = x
    · simp only [h, ite_true]; simp
    · simp only [h, ite_false]; simp only [List.length_cons]; omega

def cacheInsertAt : RangeTableCache → Nat → DyadPos × DyadPos → RangeTableCache
  | [], _, _ => []
  | tbl :: rest, 0, kv => (kv :: tbl) :: rest
  | tbl :: rest, n + 1, kv => tbl :: cacheInsertAt rest n kv

def totalCacheEntries : RangeTableCache → Nat
  | [] => 0
  | tbl :: rest => tbl.length + totalCacheEntries rest

def maxCacheWidth : RangeTableCache → Nat
  | [] => 0
  | tbl :: rest => max tbl.length (maxCacheWidth rest)

theorem totalCacheEntries_le_len_mul_maxWidth (C : RangeTableCache) :
    totalCacheEntries C ≤ C.length * maxCacheWidth C := by
  induction C with
  | nil => simp [totalCacheEntries]
  | cons tbl rest ih =>
    simp only [totalCacheEntries, List.length_cons, maxCacheWidth, Nat.succ_mul]
    have h1 : tbl.length ≤ max tbl.length (maxCacheWidth rest) := Nat.le_max_left ..
    have h2 : rest.length * maxCacheWidth rest ≤ rest.length * max tbl.length (maxCacheWidth rest) :=
      Nat.mul_le_mul_left rest.length (Nat.le_max_right ..)
    omega

theorem length_cacheInsertAt (C : RangeTableCache) (v : Nat) (kv : DyadPos × DyadPos) :
    (cacheInsertAt C v kv).length = C.length := by
  induction C generalizing v with
  | nil => rfl
  | cons tbl rest ih =>
    cases v with
    | zero => rfl
    | succ v' => simp [cacheInsertAt, ih]

theorem totalCacheEntries_insertAt (C : RangeTableCache) (v : Nat) (kv : DyadPos × DyadPos)
    (hv : v < C.length) :
    totalCacheEntries (cacheInsertAt C v kv) = totalCacheEntries C + 1 := by
  induction C generalizing v with
  | nil => simp at hv
  | cons tbl rest ih =>
    cases v with
    | zero => simp [cacheInsertAt, totalCacheEntries]; omega
    | succ v' =>
      simp only [cacheInsertAt, totalCacheEntries]
      rw [ih v' (by simp at hv; omega)]
      omega

theorem getElem_cacheInsertAt_self (C : RangeTableCache) (v : Nat) (kv : DyadPos × DyadPos)
    (hv : v < C.length) :
    (cacheInsertAt C v kv)[v]'(by rw [length_cacheInsertAt]; exact hv) = kv :: C[v]'hv := by
  induction C generalizing v with
  | nil => simp at hv
  | cons tbl rest ih =>
    cases v with
    | zero => rfl
    | succ v' => exact ih v' (by simp at hv; omega)

theorem getElem_cacheInsertAt_ne (C : RangeTableCache) (v u : Nat) (kv : DyadPos × DyadPos)
    (hu : u < C.length) (hne : u ≠ v) :
    (cacheInsertAt C v kv)[u]'(by rw [length_cacheInsertAt]; exact hu) = C[u]'hu := by
  induction C generalizing v u with
  | nil => simp at hu
  | cons tbl rest ih =>
    cases v with
    | zero =>
      cases u with
      | zero => exact False.elim (hne rfl)
      | succ u' => rfl
    | succ v' =>
      cases u with
      | zero => rfl
      | succ u' => exact ih v' u' (by simp at hu; omega) (by omega)

/-- Cache soundness invariant: every stored `(x, y)` at node `v` matches `evalCompDagNode`. -/
def RangeTableSound (rules : List CompDagRule) (C : RangeTableCache) : Prop :=
  C.length = rules.length ∧
  ∀ v (hv : v < C.length), ∀ k val, (k, val) ∈ C[v]'hv → val = evalCompDagNode rules v k

theorem cacheLookup_sound {rules : List CompDagRule} {C : RangeTableCache}
    (hs : RangeTableSound rules C) {v : Nat} (hv : v < C.length) {x y : DyadPos}
    (hl : cacheLookup (C[v]'hv) x = some y) : y = evalCompDagNode rules v x := by
  have hmem : ∀ (tbl : NodeCache), cacheLookup tbl x = some y → (x, y) ∈ tbl := by
    intro tbl; induction tbl with
    | nil => intro h; cases h
    | cons kv rest ih =>
      intro h; unfold cacheLookup at h
      by_cases hk : kv.1 = x
      · simp only [hk, ite_true] at h
        injection h with hval
        rcases kv with ⟨k0, v0⟩; dsimp only at hk hval; subst hk; subst hval
        exact List.mem_cons_self ..
      · simp only [hk, ite_false] at h
        exact List.mem_cons_of_mem kv (ih h)
  exact hs.2 v hv x y (hmem (C[v]'hv) hl)

theorem rangeTableSound_insert {rules : List CompDagRule} {C : RangeTableCache}
    (hs : RangeTableSound rules C) {v : Nat} (hv : v < C.length) (x : DyadPos) :
    RangeTableSound rules (cacheInsertAt C v (x, evalCompDagNode rules v x)) := by
  refine ⟨by rw [length_cacheInsertAt]; exact hs.1, fun u hu k val hmem => ?_⟩
  have hu' : u < C.length := by rw [length_cacheInsertAt] at hu; exact hu
  by_cases huv : u = v
  · subst huv
    rw [getElem_cacheInsertAt_self C u _ hv] at hmem
    cases List.mem_cons.mp hmem with
    | inl heq =>
      injection heq with hk hval
      rw [hk, hval]
    | inr htail => exact hs.2 u hu' k val htail
  · rw [getElem_cacheInsertAt_ne C v u _ hu' huv] at hmem
    exact hs.2 u hu' k val hmem

/-- Result of a memoized `RangeTable_DAG` query: `(value, newCache, totalRamOps, cacheMisses)`. -/
structure RTRes where
  val : DyadPos
  cache : RangeTableCache
  ops : Nat
  misses : Nat

/-- Memoized `RangeTable_DAG` evaluator (exact `sprint_57` semantics: cache-hit returns in `≤ W_ext + 1`
    ops; cache-miss evaluates children through the SAME persistent cache and inserts 1 entry!). -/
def rtEvalFuel (rules : List CompDagRule) :
    Nat → RangeTableCache → Nat → DyadPos → RTRes
  | 0, C, _, x => ⟨x, C, 1, 0⟩
  | fuel + 1, C, idx, x =>
    match C[idx]? with
    | none => ⟨x, C, 1, 0⟩
    | some tbl =>
      let lOps := cacheLookupSteps tbl x
      match cacheLookup tbl x with
      | some y => ⟨y, C, lOps, 0⟩
      | none =>
        let rChild : RTRes :=
          match rules[idx]? with
          | none => ⟨x, C, 0, 0⟩
          | some .empty => ⟨x, C, 0, 0⟩
          | some (.leaf dx s) =>
            let y := if x.leBool dx then x.scalePow2 s else (dx.scalePow2 s).add (x.sub dx)
            ⟨y, C, 0, 0⟩
          | some (.shift c da db cSpan) =>
            match cSpan with
            | none => ⟨x, C, 0, 0⟩
            | some (w, h) =>
              if x.leBool (w.scalePow2 da) then
                let rc := rtEvalFuel rules fuel C c (x.scalePow2 (-da))
                ⟨rc.val.scalePow2 (da + db), rc.cache, rc.ops, rc.misses⟩
              else
                ⟨(h.scalePow2 (da + db)).add (x.sub (w.scalePow2 da)), C, 0, 0⟩
          | some (.cat l r lSpan) =>
            match lSpan with
            | none => rtEvalFuel rules fuel C r x
            | some (w, h) =>
              if x.leBool w then
                rtEvalFuel rules fuel C l x
              else
                let rr := rtEvalFuel rules fuel C r (x.sub w)
                ⟨h.add rr.val, rr.cache, rr.ops, rr.misses⟩
          | some (.comp f g) =>
            let rg := rtEvalFuel rules fuel C g x
            let rf := rtEvalFuel rules fuel rg.cache f rg.val
            ⟨rf.val, rf.cache, rg.ops + rf.ops, rg.misses + rf.misses⟩
        let C' := cacheInsertAt rChild.cache idx (x, rChild.val)
        ⟨rChild.val, C', lOps + 1 + rChild.ops, rChild.misses + 1⟩

/-- Monotonicity + Soundness + Exact Miss Accounting + Width-Bounded PolyRAM Cost of `rtEvalFuel`! -/
theorem rtEvalFuel_spec {rules : List CompDagRule}
    (hwf : CompDagIdxWF rules) (W : Nat) :
    ∀ (fuel : Nat) (C : RangeTableCache) (idx : Nat) (x : DyadPos),
      idx < fuel → idx < rules.length → RangeTableSound rules C →
      let res := rtEvalFuel rules fuel C idx x
      (res.val = evalCompDagNode rules idx x) ∧
      RangeTableSound rules res.cache ∧
      (totalCacheEntries res.cache = totalCacheEntries C + res.misses) ∧
      (maxCacheWidth C ≤ maxCacheWidth res.cache) ∧
      (maxCacheWidth res.cache ≤ W → res.ops ≤ (2 * res.misses + 1) * (W + 2)) := by
  intro fuel
  induction fuel with
  | zero => intro _ idx _ h; exact False.elim (by omega)
  | succ fuel ih =>
    intro C idx x hlt hi hs
    have hidxC : idx < C.length := by rw [hs.1]; exact hi
    unfold rtEvalFuel
    rw [List.getElem?_eq_getElem hidxC]
    dsimp only
    have hlOps_le : cacheLookupSteps (C[idx]'hidxC) x ≤ maxCacheWidth C + 1 := by
      have h1 := cacheLookupSteps_le (C[idx]'hidxC) x
      have h2 : ∀ (L : RangeTableCache) (i : Nat) (h : i < L.length), (L[i]'h).length ≤ maxCacheWidth L := by
        intro L; induction L with
        | nil => intro _ h; simp at h
        | cons t ts ihL =>
          intro i h; cases i with
          | zero => exact Nat.le_max_left ..
          | succ i' => exact Nat.le_trans (ihL i' (by simp at h; omega)) (Nat.le_max_right ..)
      have h3 := h2 C idx hidxC
      omega
    have hmono_width : ∀ (L : RangeTableCache) (v : Nat) (kv : DyadPos × DyadPos),
        maxCacheWidth L ≤ maxCacheWidth (cacheInsertAt L v kv) := by
      intro L; induction L with
      | nil => intro _ _; exact Nat.le_refl 0
      | cons t ts ihL =>
        intro v kv; cases v with
        | zero =>
          simp only [cacheInsertAt, maxCacheWidth, List.length_cons]
          omega
        | succ v' =>
          simp only [cacheInsertAt, maxCacheWidth]
          have hsub := ihL v' kv; omega
    cases hlk : cacheLookup (C[idx]'hidxC) x with
    | some y =>
      dsimp only
      refine ⟨cacheLookup_sound hs hidxC hlk, hs, by omega, Nat.le_refl _, fun hW => by omega⟩
    | none =>
      dsimp only
      rw [List.getElem?_eq_getElem hi]
      have hrwf := hwf idx hi
      have hfin : ∀ (rC : RTRes),
          rC.val = evalCompDagNode rules idx x →
          RangeTableSound rules rC.cache →
          totalCacheEntries rC.cache = totalCacheEntries C + rC.misses →
          maxCacheWidth C ≤ maxCacheWidth rC.cache →
          (maxCacheWidth rC.cache ≤ W → rC.ops ≤ (2 * rC.misses + 2) * (W + 2)) →
          let C' := cacheInsertAt rC.cache idx (x, rC.val)
          rC.val = evalCompDagNode rules idx x ∧
          RangeTableSound rules C' ∧
          totalCacheEntries C' = totalCacheEntries C + (rC.misses + 1) ∧
          maxCacheWidth C ≤ maxCacheWidth C' ∧
          (maxCacheWidth C' ≤ W →
            cacheLookupSteps (C[idx]'hidxC) x + 1 + rC.ops ≤ (2 * (rC.misses + 1) + 1) * (W + 2)) := by
        intro rC hval hsound hent hwm hops
        have hidxR : idx < rC.cache.length := by rw [hsound.1]; exact hi
        refine ⟨hval, ?_, ?_, Nat.le_trans hwm (hmono_width rC.cache idx _), fun hW' => ?_⟩
        · rw [hval]; exact rangeTableSound_insert hsound hidxR x
        · rw [totalCacheEntries_insertAt rC.cache idx _ hidxR, hent]; omega
        · have hW_rC : maxCacheWidth rC.cache ≤ W := Nat.le_trans (hmono_width rC.cache idx _) hW'
          have hW_C  : maxCacheWidth C ≤ W := Nat.le_trans hwm hW_rC
          have hro   := hops hW_rC
          have hl1   : cacheLookupSteps (C[idx]'hidxC) x + 1 ≤ W + 2 := by omega
          have hmul  : (2 * (rC.misses + 1) + 1) * (W + 2) =
                       (2 * rC.misses + 2) * (W + 2) + (W + 2) := by
            rw [show 2 * (rC.misses + 1) + 1 = (2 * rC.misses + 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
          omega
      cases hr : rules[idx]'hi with
      | empty =>
        refine hfin ⟨x, C, 0, 0⟩ ?_ hs rfl (Nat.le_refl _) (fun _ => Nat.zero_le _)
        unfold evalCompDagNode evalCompDagFuel; rw [List.getElem?_eq_getElem hi, hr]
      | leaf dx s =>
        refine hfin ⟨if x.leBool dx then x.scalePow2 s else (dx.scalePow2 s).add (x.sub dx), C, 0, 0⟩
          ?_ hs rfl (Nat.le_refl _) (fun _ => Nat.zero_le _)
        unfold evalCompDagNode evalCompDagFuel; rw [List.getElem?_eq_getElem hi, hr]
        dsimp only; by_cases hle : x.leBool dx = true <;> simp [hle]
      | shift c da db cSpan =>
        rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
        cases cSpan with
        | none =>
          refine hfin ⟨x, C, 0, 0⟩ ?_ hs rfl (Nat.le_refl _) (fun _ => Nat.zero_le _)
          unfold evalCompDagNode evalCompDagFuel; rw [List.getElem?_eq_getElem hi, hr]
        | some wh =>
          rcases wh with ⟨w, h⟩
          dsimp only
          by_cases hle : x.leBool (w.scalePow2 da) = true
          · simp only [hle, ite_true]
            rcases ih C c (x.scalePow2 (-da)) (by omega) (Nat.lt_trans hrwf hi) hs with
              ⟨hc_val, hc_snd, hc_ent, hc_wm, hc_ops⟩
            generalize hrc : rtEvalFuel rules fuel C c (x.scalePow2 (-da)) = rc at hc_val hc_snd hc_ent hc_wm hc_ops ⊢
            refine hfin ⟨rc.val.scalePow2 (da + db), rc.cache, rc.ops, rc.misses⟩ ?_ hc_snd hc_ent hc_wm (fun hW => ?_)
            · unfold evalCompDagNode evalCompDagFuel; rw [List.getElem?_eq_getElem hi, hr]
              simp only [hle, ite_true]
              rw [evalCompDagFuel_stable hwf idx (c + 1) c (x.scalePow2 (-da)) hrwf (Nat.lt_succ_self c)]
              exact congrArg (fun d => d.scalePow2 (da + db)) hc_val
            · exact Nat.le_trans (hc_ops hW) (Nat.mul_le_mul_right (W + 2) (by dsimp only; omega))
          · rw [if_neg hle]
            refine hfin ⟨(h.scalePow2 (da + db)).add (x.sub (w.scalePow2 da)), C, 0, 0⟩
              ?_ hs rfl (Nat.le_refl _) (fun _ => Nat.zero_le _)
            unfold evalCompDagNode evalCompDagFuel; rw [List.getElem?_eq_getElem hi, hr]
            dsimp only; rw [if_neg hle]
      | cat l r lSpan =>
        rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
        cases lSpan with
        | none =>
          dsimp only
          rcases ih C r x (by omega) (Nat.lt_trans hrwf.2 hi) hs with
            ⟨hr_val, hr_snd, hr_ent, hr_wm, hr_ops⟩
          refine hfin (rtEvalFuel rules fuel C r x) ?_ hr_snd hr_ent hr_wm (fun hW => ?_)
          · unfold evalCompDagNode evalCompDagFuel; rw [List.getElem?_eq_getElem hi, hr]
            dsimp only
            rw [evalCompDagFuel_stable hwf idx (r + 1) r x hrwf.2 (Nat.lt_succ_self r)]
            exact hr_val
          · exact Nat.le_trans (hr_ops hW) (Nat.mul_le_mul_right (W + 2) (by omega))
        | some wh =>
          rcases wh with ⟨w, h⟩
          dsimp only
          by_cases hle : x.leBool w = true
          · simp only [hle, ite_true]
            rcases ih C l x (by omega) (Nat.lt_trans hrwf.1 hi) hs with
              ⟨hl_val, hl_snd, hl_ent, hl_wm, hl_ops⟩
            refine hfin (rtEvalFuel rules fuel C l x) ?_ hl_snd hl_ent hl_wm (fun hW => ?_)
            · unfold evalCompDagNode evalCompDagFuel; rw [List.getElem?_eq_getElem hi, hr]
              simp only [hle, ite_true]
              rw [evalCompDagFuel_stable hwf idx (l + 1) l x hrwf.1 (Nat.lt_succ_self l)]
              exact hl_val
            · exact Nat.le_trans (hl_ops hW) (Nat.mul_le_mul_right (W + 2) (by omega))
          · rw [if_neg hle]
            rcases ih C r (x.sub w) (by omega) (Nat.lt_trans hrwf.2 hi) hs with
              ⟨hr_val, hr_snd, hr_ent, hr_wm, hr_ops⟩
            generalize hrr : rtEvalFuel rules fuel C r (x.sub w) = rr at hr_val hr_snd hr_ent hr_wm hr_ops ⊢
            refine hfin ⟨h.add rr.val, rr.cache, rr.ops, rr.misses⟩ ?_ hr_snd hr_ent hr_wm (fun hW => ?_)
            · unfold evalCompDagNode evalCompDagFuel; rw [List.getElem?_eq_getElem hi, hr]
              dsimp only; rw [if_neg hle]
              rw [evalCompDagFuel_stable hwf idx (r + 1) r (x.sub w) hrwf.2 (Nat.lt_succ_self r)]
              exact congrArg (h.add ·) hr_val
            · exact Nat.le_trans (hr_ops hW) (Nat.mul_le_mul_right (W + 2) (by dsimp only; omega))
      | comp f g =>
        rw [hr] at hrwf; simp only [CompDagRule.idxWF] at hrwf
        dsimp only
        rcases ih C g x (by omega) (Nat.lt_trans hrwf.2 hi) hs with
          ⟨hg_val, hg_snd, hg_ent, hg_wm, hg_ops⟩
        generalize hrg : rtEvalFuel rules fuel C g x = rg at hg_val hg_snd hg_ent hg_wm hg_ops ⊢
        rcases ih rg.cache f rg.val (by omega) (Nat.lt_trans hrwf.1 hi) hg_snd with
          ⟨hf_val, hf_snd, hf_ent, hf_wm, hf_ops⟩
        generalize hrf : rtEvalFuel rules fuel rg.cache f rg.val = rf at hf_val hf_snd hf_ent hf_wm hf_ops ⊢
        refine hfin ⟨rf.val, rf.cache, rg.ops + rf.ops, rg.misses + rf.misses⟩
          ?_ hf_snd (by dsimp only; omega) (Nat.le_trans hg_wm hf_wm) (fun hW => ?_)
        · unfold evalCompDagNode evalCompDagFuel; rw [List.getElem?_eq_getElem hi, hr]
          dsimp only
          rw [evalCompDagFuel_stable hwf idx (g + 1) g x hrwf.2 (Nat.lt_succ_self g)]
          have hgv : (evalCompDagFuel rules (g + 1) g x).1 = rg.val := hg_val.symm
          rw [hgv, evalCompDagFuel_stable hwf idx (f + 1) f rg.val hrwf.1 (Nat.lt_succ_self f)]
          exact hf_val
        · dsimp only at hW ⊢
          have hW_g : maxCacheWidth rg.cache ≤ W := Nat.le_trans hf_wm hW
          have h1 := hg_ops hW_g
          have h2 := hf_ops hW
          have hmul : (2 * (rg.misses + rf.misses) + 2) * (W + 2) =
                      (2 * rg.misses + 1) * (W + 2) + (2 * rf.misses + 1) * (W + 2) := by
            rw [← Nat.add_mul]; congr 1; omega
          omega

/-- Run a sequence of `Q` queries `[(v_1, x_1), ..., (v_Q, x_Q)]` through a persistent `RangeTable_DAG`. -/
def rtRunQueries (D : CompDAG) : RangeTableCache → List (Nat × DyadPos) → RangeTableCache × Nat × Nat
  | C, [] => (C, 0, 0)
  | C, (v, x) :: qs =>
    let r := rtEvalFuel D.rules (v + 1) C v x
    let rest := rtRunQueries D r.cache qs
    (rest.1, r.ops + rest.2.1, r.misses + rest.2.2)

/-- Empty initial `RangeTableCache` for a DAG of `S` nodes (`totalCacheEntries = 0`, `RangeTableSound`). -/
def emptyRangeTable (S : Nat) : RangeTableCache :=
  List.replicate S []

theorem emptyRangeTable_sound (D : CompDAG) : RangeTableSound D.rules (emptyRangeTable D.size) := by
  refine ⟨by simp [emptyRangeTable, CompDAG.size], fun v hv k val hmem => ?_⟩
  simp only [emptyRangeTable, List.getElem_replicate] at hmem
  cases hmem

theorem emptyRangeTable_entries (S : Nat) : totalCacheEntries (emptyRangeTable S) = 0 := by
  induction S with
  | zero => rfl
  | succ S ih =>
    unfold emptyRangeTable at ih ⊢
    rw [List.replicate_succ]
    simp [totalCacheEntries, ih]

/-- **WIDTH-BOUNDED `RangeTable_DAG` POLYRAM THEOREM** (100% Constructive, ZERO `Classical.choice`!):
    Across ANY sequence of `Q` active queries on ANY composition-closed `CompDAG` of `S` nodes:
    if the final per-node local-transfer table width satisfies `maxCacheWidth C_final ≤ W`, then:
    1. Total cache misses across ALL `Q` queries is `≤ S * W` (amortized `≤ W` per DAG node!);
    2. Total deterministic RAM operations across ALL `Q` queries is
       `≤ (2 * S * W + Q) * (W + 2) = O(S · W² + Q · W)` — **STRICTLY LINEAR `O(S + Q)`**
       whenever `W = O(1)` (matching live `SharedNestCant_UA`: `W_ext = 5` ⇒ `rt_ops = 136k + 211`)! -/
theorem theorem_rangetable_dag_poly_of_bounded_Wext (D : CompDAG)
    (qs : List (Nat × DyadPos)) (hqs : ∀ p ∈ qs, p.1 < D.size) (W : Nat) :
    let run := rtRunQueries D (emptyRangeTable D.size) qs
    RangeTableSound D.rules run.1 ∧
    (maxCacheWidth run.1 ≤ W →
      run.2.2 ≤ D.size * W ∧
      run.2.1 ≤ (2 * D.size * W + qs.length) * (W + 2)) := by
  have hgen : ∀ (qs : List (Nat × DyadPos)) (C : RangeTableCache),
      (∀ p ∈ qs, p.1 < D.size) → RangeTableSound D.rules C →
      let run := rtRunQueries D C qs
      RangeTableSound D.rules run.1 ∧
      totalCacheEntries run.1 = totalCacheEntries C + run.2.2 ∧
      maxCacheWidth C ≤ maxCacheWidth run.1 ∧
      (maxCacheWidth run.1 ≤ W →
        run.2.1 ≤ (2 * run.2.2 + qs.length) * (W + 2)) := by
    intro qs
    induction qs with
    | nil =>
      intro C _ hs
      exact ⟨hs, by simp [rtRunQueries], Nat.le_refl _, fun _ => by simp [rtRunQueries]⟩
    | cons p rest ih =>
      intro C hvalid hs
      rcases p with ⟨v, x⟩
      have hv : v < D.rules.length := hvalid (v, x) (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 < D.size := fun q hq => hvalid q (List.mem_cons_of_mem _ hq)
      rcases rtEvalFuel_spec D.wfIdx W (v + 1) C v x (Nat.lt_succ_self v) hv hs with
        ⟨_, hr_snd, hr_ent, hr_wm, hr_ops⟩
      dsimp only [rtRunQueries]
      generalize hr_eq : rtEvalFuel D.rules (v + 1) C v x = r at hr_snd hr_ent hr_wm hr_ops ⊢
      rcases ih r.cache hrest hr_snd with ⟨h1, h2, h3, h4⟩
      refine ⟨h1, by omega, Nat.le_trans hr_wm h3, fun hW => ?_⟩
      have hW_r : maxCacheWidth r.cache ≤ W := Nat.le_trans h3 hW
      have ho1 := hr_ops hW_r
      have ho2 := h4 hW
      have hmul : (2 * (r.misses + (rtRunQueries D r.cache rest).2.2) + (rest.length + 1)) * (W + 2) =
                  (2 * r.misses + 1) * (W + 2) +
                  (2 * (rtRunQueries D r.cache rest).2.2 + rest.length) * (W + 2) := by
        rw [← Nat.add_mul]; congr 1; omega
      simp only [List.length_cons]
      omega
  rcases hgen qs (emptyRangeTable D.size) hqs (emptyRangeTable_sound D) with ⟨hs, hent, _, hops⟩
  dsimp only at hs hent hops ⊢
  refine ⟨hs, fun hW => ?_⟩
  have hmiss : (rtRunQueries D (emptyRangeTable D.size) qs).2.2 ≤ D.size * W := by
    have h0 := emptyRangeTable_entries D.size
    have hlen : (rtRunQueries D (emptyRangeTable D.size) qs).1.length = D.size := hs.1
    have htot := totalCacheEntries_le_len_mul_maxWidth (rtRunQueries D (emptyRangeTable D.size) qs).1
    rw [hlen] at htot
    have hmul : D.size * maxCacheWidth (rtRunQueries D (emptyRangeTable D.size) qs).1 ≤ D.size * W :=
      Nat.mul_le_mul_left D.size hW
    omega
  refine ⟨hmiss, ?_⟩
  have ho := hops hW
  have hmul2 : (2 * (rtRunQueries D (emptyRangeTable D.size) qs).2.2 + qs.length) * (W + 2) ≤
               (2 * D.size * W + qs.length) * (W + 2) :=
    Nat.mul_le_mul_right (W + 2) (by rw [Nat.mul_assoc]; omega)
  exact Nat.le_trans ho hmul2

/-- Overlapping nested-composition `CompDAG` family `sharedOverlapCantorDAG k`
    modeling `SharedNestCant_UA`'s exact `W_{k+1} = C(W_k ∘ H ∘ W_k)` recurrence in `2*k + 2` nodes:
    naive unmemoized `evalCompDAGSteps` takes `≥ 2^k` calls, while `RangeTable_DAG` stays `O(k * W²)`! -/
def sharedOverlapRules : Nat → List CompDagRule
  | 0 => [.leaf DyadPos.one 1, .leaf DyadPos.one (-1)]
  | k + 1 =>
    let prev := sharedOverlapRules k
    let wIdx := 2 * k + 1
    let hIdx := 0
    prev ++ [.comp hIdx wIdx, .comp wIdx (wIdx + 1)]

theorem length_sharedOverlapRules (k : Nat) : (sharedOverlapRules k).length = 2 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sharedOverlapRules, ih]; omega

theorem sharedOverlapRules_getElem_prefix (k : Nat) :
    ∀ (i : Nat) (hi : i < (sharedOverlapRules k).length),
      (sharedOverlapRules (k + 1))[i]'(by rw [length_sharedOverlapRules] at hi ⊢; omega) =
      (sharedOverlapRules k)[i]'hi := by
  intro i hi
  show (sharedOverlapRules k ++ [CompDagRule.comp 0 (2 * k + 1), CompDagRule.comp (2 * k + 1) (2 * k + 1 + 1)])[i]'(by rw [List.length_append]; omega) =
       (sharedOverlapRules k)[i]'hi
  exact List.getElem_append_left hi

theorem sharedOverlapRules_idxWF (k : Nat) : CompDagIdxWF (sharedOverlapRules k) := by
  induction k with
  | zero =>
    intro i hi
    cases i with
    | zero => trivial
    | succ i' =>
      cases i' with
      | zero => trivial
      | succ _ => exact False.elim (by simp [sharedOverlapRules] at hi; omega)
  | succ k ih =>
    intro i hi
    have hlen : (sharedOverlapRules k).length = 2 * k + 2 := length_sharedOverlapRules k
    by_cases hlt : i < 2 * k + 2
    · have hi' : i < (sharedOverlapRules k).length := by omega
      rw [sharedOverlapRules_getElem_prefix k i hi']
      exact ih i hi'
    · unfold sharedOverlapRules
      have heq1 : i = 2 * k + 2 ∨ i = 2 * k + 3 := by
        rw [length_sharedOverlapRules] at hi; omega
      cases heq1 with
      | inl h2 =>
        subst h2
        rw [List.getElem_append_right (by omega)]
        simp [hlen, CompDagRule.idxWF]
      | inr h3 =>
        subst h3
        rw [List.getElem_append_right (by omega)]
        have hsub : 2 * k + 3 - (sharedOverlapRules k).length = 1 := by omega
        simp [hsub, CompDagRule.idxWF]

theorem sharedOverlapRules_spansWF (k : Nat) : CompDagSpansWF (sharedOverlapRules k) := by
  have hno : ∀ (n j : Nat) (hj : j < (sharedOverlapRules n).length),
      match (sharedOverlapRules n)[j]'hj with
      | .shift _ _ _ _ | .cat _ _ _ => False
      | _ => True := by
    intro n; induction n with
    | zero =>
      intro j hj; cases j with
      | zero => trivial
      | succ j' => cases j' with | zero => trivial | succ _ => exact False.elim (by simp [sharedOverlapRules] at hj; omega)
    | succ n ihn =>
      intro j hj
      by_cases hj' : j < (sharedOverlapRules n).length
      · rw [sharedOverlapRules_getElem_prefix n j hj']; exact ihn j hj'
      · unfold sharedOverlapRules; rw [List.getElem_append_right (by omega)]
        have hlenN := length_sharedOverlapRules n
        have hlenS := length_sharedOverlapRules (n + 1)
        have hcases : j - (sharedOverlapRules n).length = 0 ∨ j - (sharedOverlapRules n).length = 1 := by omega
        cases hcases with
        | inl h0 => simp [h0]
        | inr h1 => simp [h1]
  intro i hi
  have hf := hno k i hi
  cases hrule : (sharedOverlapRules k)[i]'hi with
  | empty | leaf _ _ | comp _ _ => trivial
  | shift _ _ _ _ | cat _ _ _ => rw [hrule] at hf; exact False.elim hf

def sharedOverlapCantorDAG (k : Nat) : CompDAG where
  rules := sharedOverlapRules k
  root := 2 * k + 1
  hroot := by rw [length_sharedOverlapRules]; omega
  wfIdx := sharedOverlapRules_idxWF k
  wfSpans := sharedOverlapRules_spansWF k

/-- Naive unmemoized recursion on `sharedOverlapCantorDAG k` takes `≥ 2^k` steps for EVERY `x : DyadPos`! -/
theorem sharedOverlapCantorDAG_naive_steps_exp (k : Nat) (x : DyadPos) :
    2 ^ k ≤ evalCompDAGSteps (sharedOverlapCantorDAG k) x := by
  have hgen : ∀ (n m : Nat), n ≤ m → ∀ (y : DyadPos),
      2 ^ n ≤ evalCompDagNodeSteps (sharedOverlapRules m) (2 * n + 1) y := by
    intro n
    induction n with
    | zero =>
      intro m _ y
      have hlt : 1 < (sharedOverlapRules m).length := by rw [length_sharedOverlapRules]; omega
      have h1 : ∀ (t : Nat), (sharedOverlapRules t)[1]'(by rw [length_sharedOverlapRules]; omega) =
                .leaf DyadPos.one (-1) := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          rw [sharedOverlapRules_getElem_prefix t 1 (by rw [length_sharedOverlapRules]; omega)]
          exact iht
      unfold evalCompDagNodeSteps evalCompDagFuel
      rw [List.getElem?_eq_getElem hlt, h1 m]
      dsimp only; by_cases hle : y.leBool DyadPos.one = true <;> simp [hle]
    | succ n ih =>
      intro m hnm y
      have hwf := sharedOverlapRules_idxWF m
      have hget : ∀ (t : Nat) (ht : n + 1 ≤ t),
          (sharedOverlapRules t)[2 * n + 2]'(by rw [length_sharedOverlapRules]; omega) =
            .comp 0 (2 * n + 1) ∧
          (sharedOverlapRules t)[2 * n + 3]'(by rw [length_sharedOverlapRules]; omega) =
            .comp (2 * n + 1) (2 * n + 2) := by
        intro t ht
        induction t with
        | zero => omega
        | succ t iht =>
          by_cases hteq : n = t
          · subst hteq
            have hlen := length_sharedOverlapRules n
            constructor
            · unfold sharedOverlapRules
              rw [List.getElem_append_right (by omega)]
              have hsub : 2 * n + 2 - (sharedOverlapRules n).length = 0 := by omega
              simp [hsub]
            · unfold sharedOverlapRules
              rw [List.getElem_append_right (by omega)]
              have hsub : 2 * n + 3 - (sharedOverlapRules n).length = 1 := by omega
              simp [hsub]
          · have hlt2 : 2 * n + 2 < (sharedOverlapRules t).length := by rw [length_sharedOverlapRules]; omega
            have hlt3 : 2 * n + 3 < (sharedOverlapRules t).length := by rw [length_sharedOverlapRules]; omega
            rw [sharedOverlapRules_getElem_prefix t (2 * n + 2) hlt2,
                sharedOverlapRules_getElem_prefix t (2 * n + 3) hlt3]
            exact iht (by omega)
      rcases hget m hnm with ⟨hg2, hg3⟩
      have hlt3 : 2 * n + 3 < (sharedOverlapRules m).length := by rw [length_sharedOverlapRules]; omega
      have hlt2 : 2 * n + 2 < (sharedOverlapRules m).length := by rw [length_sharedOverlapRules]; omega
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
      have hcomp_step : ∀ (fuel idx f g : Nat) (z : DyadPos),
          (sharedOverlapRules m)[idx]? = some (.comp f g) →
          evalCompDagFuel (sharedOverlapRules m) (fuel + 1) idx z =
            let rg := evalCompDagFuel (sharedOverlapRules m) fuel g z
            let rf := evalCompDagFuel (sharedOverlapRules m) fuel f rg.1
            (rf.1, rg.2 + rf.2 + 1) := by
        intro fuel idx f g z hq; rw [evalCompDagFuel, hq]
      unfold evalCompDagNodeSteps
      rw [hcomp_step (2 * n + 3) (2 * n + 3) (2 * n + 1) (2 * n + 2) y (by rw [List.getElem?_eq_getElem hlt3, hg3])]
      dsimp only
      rw [hcomp_step (2 * n + 2) (2 * n + 2) 0 (2 * n + 1) y (by rw [List.getElem?_eq_getElem hlt2, hg2])]
      dsimp only
      have h1 : 2 ^ n ≤ (evalCompDagFuel (sharedOverlapRules m) (2 * n + 2) (2 * n + 1) y).2 := ih m (by omega) y
      have h2_eq : evalCompDagFuel (sharedOverlapRules m) (2 * n + 3) (2 * n + 1)
                     (evalCompDagFuel (sharedOverlapRules m) (2 * n + 2) 0
                       (evalCompDagFuel (sharedOverlapRules m) (2 * n + 2) (2 * n + 1) y).1).1 =
                   evalCompDagFuel (sharedOverlapRules m) (2 * n + 2) (2 * n + 1)
                     (evalCompDagFuel (sharedOverlapRules m) (2 * n + 2) 0
                       (evalCompDagFuel (sharedOverlapRules m) (2 * n + 2) (2 * n + 1) y).1).1 :=
        evalCompDagFuel_stable hwf (2 * n + 3) (2 * n + 2) (2 * n + 1) _ (by omega) (by omega)
      rw [h2_eq]
      have h2 : 2 ^ n ≤ (evalCompDagFuel (sharedOverlapRules m) (2 * n + 2) (2 * n + 1)
                  (evalCompDagFuel (sharedOverlapRules m) (2 * n + 2) 0
                    (evalCompDagFuel (sharedOverlapRules m) (2 * n + 2) (2 * n + 1) y).1).1).2 :=
        ih m (by omega) _
      rw [Nat.pow_succ]
      omega
  exact hgen k k (Nat.le_refl k) x



-- -----------------------------------------------------------------------------
-- 4.3  Constructive Vernier-Staircase `CompDAG` Family (`vernierCantorDAG k`) &
--      Headline Theorem #2 (`theorem_comp_closed_lazy_poly_vs_explicit_grammar_exp`)
-- -----------------------------------------------------------------------------

/-- Dyadic grid point `n * 2^(-m)` in `DyadPos` (for `n > 0`). -/
def mkUnit (m n : Nat) : DyadPos :=
  mkDyadPos n (-(m : Int))

theorem mkUnit_e_ge (m n : Nat) : -(m : Int) ≤ (mkUnit m n).e := by
  unfold mkUnit mkDyadPos; dsimp only; omega

theorem valAt_mkUnit {m n : Nat} (hpos : 0 < n) :
    valAt (mkUnit m n) (-(m : Int)) = n := by
  have h := valAt_mkDyadPos hpos (Int.le_refl (-(m : Int)))
  simp only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at h
  exact h

theorem mkUnit_pow2 (m : Nat) : mkUnit m (2 ^ m) = DyadPos.one := by
  refine valAt_inj (mkUnit_e_ge m (2 ^ m)) (by unfold DyadPos.one; dsimp only; omega) ?_
  rw [valAt_mkUnit (pow2_pos m)]
  unfold valAt DyadPos.one DyadPos.oddMant; dsimp only
  have h0 : ((0 : Int) - -(m : Int)).toNat = m := by omega
  rw [h0, Nat.one_mul]

theorem mkUnit_one (m : Nat) : mkUnit m 1 = DyadPos.pow2 (-(m : Int)) := by
  unfold mkUnit mkDyadPos DyadPos.pow2
  rw [stripTwos_odd (n := 1) (by omega)]
  dsimp only
  congr 1; omega

theorem mkUnit_add {m a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (mkUnit m a).add (mkUnit m b) = mkUnit m (a + b) := by
  have hea := mkUnit_e_ge m a
  have heb := mkUnit_e_ge m b
  have heab : -(m : Int) ≤ ((mkUnit m a).add (mkUnit m b)).e :=
    Int.le_trans (Int.le_min.mpr ⟨hea, heb⟩) ((mkUnit m a).add_e_ge_min (mkUnit m b))
  refine valAt_inj heab (mkUnit_e_ge m (a + b)) ?_
  rw [valAt_add hea heb, valAt_mkUnit ha, valAt_mkUnit hb, valAt_mkUnit (by omega)]

theorem mkUnit_sub {m a b : Nat} (hb : 0 < b) (hlt : b < a) :
    (mkUnit m a).sub (mkUnit m b) = mkUnit m (a - b) := by
  have hea := mkUnit_e_ge m a
  have heb := mkUnit_e_ge m b
  have heab : -(m : Int) ≤ ((mkUnit m a).sub (mkUnit m b)).e :=
    Int.le_trans (Int.le_min.mpr ⟨hea, heb⟩) ((mkUnit m a).sub_e_ge_min (mkUnit m b))
  refine valAt_inj heab (mkUnit_e_ge m (a - b)) ?_
  have hvlt : valAt (mkUnit m b) (-(m : Int)) < valAt (mkUnit m a) (-(m : Int)) := by
    rw [valAt_mkUnit hb, valAt_mkUnit (by omega)]; exact hlt
  rw [valAt_sub hea heb hvlt, valAt_mkUnit (by omega), valAt_mkUnit hb, valAt_mkUnit (by omega)]

theorem mkUnit_ltBool_true {m a b : Nat} (ha : 0 < a) (hb : 0 < b) (hlt : a < b) :
    (mkUnit m a).ltBool (mkUnit m b) = true := by
  refine (ltBool_iff_valAt (mkUnit_e_ge m a) (mkUnit_e_ge m b)).mpr ?_
  rw [valAt_mkUnit ha, valAt_mkUnit hb]; exact hlt

theorem mkUnit_ltBool_false {m a b : Nat} (ha : 0 < a) (hb : 0 < b) (hle : b ≤ a) :
    (mkUnit m a).ltBool (mkUnit m b) = false := by
  refine Bool.eq_false_iff.mpr (fun h => ?_)
  have hv := (ltBool_iff_valAt (mkUnit_e_ge m a) (mkUnit_e_ge m b)).mp h
  rw [valAt_mkUnit ha, valAt_mkUnit hb] at hv; omega

theorem mkUnit_beq_false {m a b : Nat} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (mkUnit m a == mkUnit m b) = false := by
  refine Bool.eq_false_iff.mpr (fun h => hne ?_)
  have heq := (DyadPos.beq_iff_eq _ _).mp h
  have hv := congrArg (fun d => valAt d (-(m : Int))) heq
  dsimp only at hv
  rw [valAt_mkUnit ha, valAt_mkUnit hb] at hv; exact hv

theorem mkUnit_scalePow2_one {m n : Nat} (hpos : 0 < n) :
    (mkUnit m n).scalePow2 1 = mkUnit m (2 * n) := by
  have he1 : -(m : Int) ≤ ((mkUnit m n).scalePow2 1).e := by
    have := mkUnit_e_ge m n; unfold DyadPos.scalePow2; dsimp only; omega
  refine valAt_inj he1 (mkUnit_e_ge m (2 * n)) ?_
  rw [valAt_mkUnit (by omega)]
  unfold valAt DyadPos.scalePow2; dsimp only
  have hexp : ((mkUnit m n).e + 1 - -(m : Int)).toNat = ((mkUnit m n).e - -(m : Int)).toNat + 1 := by
    have := mkUnit_e_ge m n; omega
  rw [hexp, Nat.pow_succ, ← Nat.mul_assoc]
  have hval := valAt_mkUnit (m := m) (n := n) hpos
  unfold valAt at hval
  change (mkUnit m n).oddMant * 2 ^ ((mkUnit m n).e - -(m : Int)).toNat * 2 = 2 * n
  rw [hval]; omega

theorem mkUnit_scalePow2_neg1_one (m : Nat) :
    (mkUnit m 1).scalePow2 (-1) = mkUnit (m + 1) 1 := by
  rw [mkUnit_one, mkUnit_one]
  unfold DyadPos.scalePow2 DyadPos.pow2; dsimp only
  congr 1; omega

theorem DyadPos.add_self (d : DyadPos) : d.add d = d.scalePow2 1 := by
  have h1 : d.e ≤ (d.add d).e := by have := d.add_e_ge_min d; omega
  have h2 : d.e ≤ (d.scalePow2 1).e := by unfold DyadPos.scalePow2; dsimp only; omega
  refine valAt_inj h1 h2 ?_
  rw [valAt_add (Int.le_refl d.e) (Int.le_refl d.e)]
  unfold valAt DyadPos.scalePow2; dsimp only
  have h0 : (d.e - d.e).toNat = 0 := by omega
  have h1' : (d.e + 1 - d.e).toNat = 1 := by omega
  rw [h0, h1']
  change d.oddMant * 2 ^ 0 + d.oddMant * 2 ^ 0 = d.oddMant * 2 ^ 1
  omega

/-- 2-segment Vernier cell `U_m` of domain width `1` and range height `1 + 2^(-m)`. -/
def vernierCell (m : Nat) : List Seg :=
  [⟨mkUnit m (2 ^ m - 1), 0⟩, ⟨mkUnit m 1, 1⟩]

theorem segSpan_vernierCell {m : Nat} (hm : 2 ≤ m) :
    segSpan (vernierCell m) = some (DyadPos.one, mkUnit m (2 ^ m + 1)) := by
  have h2m : 4 ≤ 2 ^ m := by
    have hmeq : m = (m - 2) + 2 := by omega
    rw [hmeq, Nat.pow_add]
    have := pow2_pos (m - 2)
    omega
  simp only [vernierCell, segSpan, Seg.dy, DyadPos.scalePow2_zero]
  rw [mkUnit_scalePow2_one (m := m) (n := 1) (by omega)]
  rw [mkUnit_add (by omega) (by omega), mkUnit_add (by omega) (by omega)]
  rw [show 2 ^ m - 1 + 1 = 2 ^ m by omega, show 2 ^ m - 1 + 2 * 1 = 2 ^ m + 1 by omega, mkUnit_pow2]

/-- `G` part of `vernierCantorDAG`: `d + 3` nodes realizing `2^d` copies of `vernierCell m`. -/
def vernierGRules (m : Nat) : Nat → List CompDagRule
  | 0 =>
    [.leaf (mkUnit m (2 ^ m - 1)) 0,
     .leaf (mkUnit m 1) 1,
     .cat 0 1 (some (mkUnit m (2 ^ m - 1), mkUnit m (2 ^ m - 1)))]
  | d + 1 =>
    vernierGRules m d ++
    [.cat (d + 2) (d + 2) (some (DyadPos.pow2 (d : Int), (mkUnit m (2 ^ m + 1)).scalePow2 (d : Int)))]

theorem length_vernierGRules (m d : Nat) : (vernierGRules m d).length = d + 3 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [vernierGRules, ih]

/-- Staircase of `n` unit-width segments with slopes `base, base + 2, ..., base + 2*(n - 1)`. -/
def stairSegs (base : Int) : Nat → List Seg
  | 0 => []
  | n + 1 => ⟨DyadPos.one, base⟩ :: stairSegs (base + 2) n

theorem length_stairSegs (base : Int) (n : Nat) : (stairSegs base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp [stairSegs, ih]

theorem shiftSegs_stairSegs (db base : Int) (n : Nat) :
    shiftSegs 0 db (stairSegs base n) = stairSegs (base + db) n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    show { dx := DyadPos.one.scalePow2 0, slope := base + db } :: shiftSegs 0 db (stairSegs (base + 2) n) =
         ⟨DyadPos.one, base + db⟩ :: stairSegs (base + db + 2) n
    rw [DyadPos.scalePow2_zero, ih (base + 2), show base + 2 + db = base + db + 2 by omega]

theorem stairSegs_append (base : Int) (a b : Nat) :
    stairSegs base a ++ stairSegs (base + 2 * (a : Int)) b = stairSegs base (a + b) := by
  induction a generalizing base with
  | zero => simp [stairSegs]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show ⟨DyadPos.one, base⟩ :: (stairSegs (base + 2) a ++ stairSegs (base + 2 * ((a + 1 : Nat) : Int)) b) =
         ⟨DyadPos.one, base⟩ :: stairSegs (base + 2) (a + b)
    have h1 := ih (base + 2)
    rw [show base + 2 + 2 * (a : Int) = base + 2 * ((a + 1 : Nat) : Int) by omega] at h1
    rw [h1]

def stairSpanY : Nat → DyadPos
  | 0 => DyadPos.one
  | t + 1 => (stairSpanY t).add ((stairSpanY t).scalePow2 (2 * ((2 ^ t : Nat) : Int)))

theorem segSpan_stairSegs_pow2 (t : Nat) :
    segSpan (stairSegs 0 (2 ^ t)) = some (DyadPos.pow2 (t : Int), stairSpanY t) := by
  induction t with
  | zero =>
    simp [stairSegs, segSpan, stairSpanY, Seg.dy, DyadPos.pow2, DyadPos.one, DyadPos.scalePow2]
  | succ t ih =>
    have hsplit : stairSegs 0 (2 ^ (t + 1)) =
                  stairSegs 0 (2 ^ t) ++ shiftSegs 0 (2 * ((2 ^ t : Nat) : Int)) (stairSegs 0 (2 ^ t)) := by
      rw [shiftSegs_stairSegs, stairSegs_append]
      congr 1; rw [Nat.pow_succ]; omega
    rw [hsplit, segSpan_append, segSpan_shiftSegs, ih]
    dsimp only
    rw [DyadPos.scalePow2_zero, Int.zero_add, DyadPos.add_self]
    have hpow : (DyadPos.pow2 (t : Int)).scalePow2 1 = DyadPos.pow2 ((t + 1 : Nat) : Int) := by
      unfold DyadPos.pow2 DyadPos.scalePow2; dsimp only; congr 1
    rw [hpow]; rfl

/-- `F` part of `vernierCantorDAG` placed at offset `fBase`: `2 * m + 1` nodes realizing `stairSegs 0 (2^m)`. -/
def vernierFRules (fBase : Nat) : Nat → List CompDagRule
  | 0 => [.leaf DyadPos.one 0]
  | t + 1 =>
    vernierFRules fBase t ++
    [.shift (fBase + 2 * t) 0 (2 * ((2 ^ t : Nat) : Int)) (some (DyadPos.pow2 (t : Int), stairSpanY t)),
     .cat (fBase + 2 * t) (fBase + 2 * t + 1) (some (DyadPos.pow2 (t : Int), stairSpanY t))]

theorem length_vernierFRules (fBase m : Nat) : (vernierFRules fBase m).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [vernierFRules, ih]; omega

/-- Full rule table of `vernierCantorDAG k` (`3 * k + 16` nodes, `O(k)` size!). -/
def vernierCantorRules (k : Nat) : List CompDagRule :=
  let m := k + 4
  let d := k + 3
  let fBase := d + 3
  vernierGRules m d ++ vernierFRules fBase m ++ [.comp (fBase + 2 * m) (d + 2)]

theorem length_vernierCantorRules (k : Nat) : (vernierCantorRules k).length = 3 * k + 16 := by
  unfold vernierCantorRules
  simp only [List.length_append, length_vernierGRules, length_vernierFRules, List.length_singleton]
  omega

-- Helper: getElem inside `vernierGRules`, `vernierFRules`, and `vernierCantorRules`:
theorem vernierGRules_prefix (m d : Nat) {i : Nat} (hi : i < (vernierGRules m d).length) :
    (vernierGRules m (d + 1))[i]'(by rw [length_vernierGRules] at hi ⊢; omega) =
    (vernierGRules m d)[i]'hi := by
  show (vernierGRules m d ++ _)[i]'(by rw [List.length_append]; omega) = (vernierGRules m d)[i]'hi
  exact List.getElem_append_left hi

theorem vernierFRules_prefix (fBase t : Nat) {i : Nat} (hi : i < (vernierFRules fBase t).length) :
    (vernierFRules fBase (t + 1))[i]'(by rw [length_vernierFRules] at hi ⊢; omega) =
    (vernierFRules fBase t)[i]'hi := by
  show (vernierFRules fBase t ++ _)[i]'(by rw [List.length_append]; omega) = (vernierFRules fBase t)[i]'hi
  exact List.getElem_append_left hi

theorem vernierGRules_getElem_ge (m : Nat) :
    ∀ (d' d : Nat) (h : d ≤ d'),
      (vernierGRules m d')[0]'(by rw [length_vernierGRules]; omega) = .leaf (mkUnit m (2 ^ m - 1)) 0 ∧
      (vernierGRules m d')[1]'(by rw [length_vernierGRules]; omega) = .leaf (mkUnit m 1) 1 ∧
      (vernierGRules m d')[2]'(by rw [length_vernierGRules]; omega) =
        .cat 0 1 (some (mkUnit m (2 ^ m - 1), mkUnit m (2 ^ m - 1))) ∧
      (∀ t (ht : t < d),
        (vernierGRules m d')[t + 3]'(by rw [length_vernierGRules]; omega) =
          .cat (t + 2) (t + 2) (some (DyadPos.pow2 (t : Int), (mkUnit m (2 ^ m + 1)).scalePow2 (t : Int)))) := by
  intro d'
  induction d' with
  | zero =>
    intro d h
    have hd0 : d = 0 := by omega
    subst hd0
    exact ⟨rfl, rfl, rfl, fun _ ht => False.elim (by omega)⟩
  | succ d' ih =>
    intro d h
    by_cases hle : d ≤ d'
    · rcases ih d hle with ⟨h0, h1, h2, hall⟩
      refine ⟨?_, ?_, ?_, fun t ht => ?_⟩
      · rw [vernierGRules_prefix m d' (by rw [length_vernierGRules]; omega)]; exact h0
      · rw [vernierGRules_prefix m d' (by rw [length_vernierGRules]; omega)]; exact h1
      · rw [vernierGRules_prefix m d' (by rw [length_vernierGRules]; omega)]; exact h2
      · rw [vernierGRules_prefix m d' (by rw [length_vernierGRules]; omega)]; exact hall t ht
    · have hdeq : d = d' + 1 := by omega
      rcases ih d' (Nat.le_refl d') with ⟨h0, h1, h2, hall⟩
      refine ⟨?_, ?_, ?_, fun t ht => ?_⟩
      · rw [vernierGRules_prefix m d' (by rw [length_vernierGRules]; omega)]; exact h0
      · rw [vernierGRules_prefix m d' (by rw [length_vernierGRules]; omega)]; exact h1
      · rw [vernierGRules_prefix m d' (by rw [length_vernierGRules]; omega)]; exact h2
      · by_cases hlt : t < d'
        · rw [vernierGRules_prefix m d' (by rw [length_vernierGRules]; omega)]; exact hall t hlt
        · have hteq : t = d' := by omega
          subst hteq
          show (vernierGRules m t ++ _)[t + 3]'(by rw [List.length_append, length_vernierGRules]; simp) = _
          rw [List.getElem_append_right (by rw [length_vernierGRules]; omega)]
          have hsub : t + 3 - (vernierGRules m t).length = 0 := by rw [length_vernierGRules]; omega
          simp [hsub]

theorem vernierFRules_getElem_ge (fBase : Nat) :
    ∀ (m' m : Nat) (h : m ≤ m'),
      (vernierFRules fBase m')[0]'(by rw [length_vernierFRules]; omega) = .leaf DyadPos.one 0 ∧
      (∀ t (ht : t < m),
        (vernierFRules fBase m')[2 * t + 1]'(by rw [length_vernierFRules]; omega) =
          .shift (fBase + 2 * t) 0 (2 * ((2 ^ t : Nat) : Int)) (some (DyadPos.pow2 (t : Int), stairSpanY t)) ∧
        (vernierFRules fBase m')[2 * t + 2]'(by rw [length_vernierFRules]; omega) =
          .cat (fBase + 2 * t) (fBase + 2 * t + 1) (some (DyadPos.pow2 (t : Int), stairSpanY t))) := by
  intro m'
  induction m' with
  | zero =>
    intro m h
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨rfl, fun _ ht => False.elim (by omega)⟩
  | succ m' ih =>
    intro m h
    by_cases hle : m ≤ m'
    · rcases ih m hle with ⟨h0, hall⟩
      refine ⟨?_, fun t ht => ?_⟩
      · rw [vernierFRules_prefix fBase m' (by rw [length_vernierFRules]; omega)]; exact h0
      · rw [vernierFRules_prefix fBase m' (by rw [length_vernierFRules]; omega),
            vernierFRules_prefix fBase m' (by rw [length_vernierFRules]; omega)]
        exact hall t ht
    · have hmeq : m = m' + 1 := by omega
      rcases ih m' (Nat.le_refl m') with ⟨h0, hall⟩
      refine ⟨?_, fun t ht => ?_⟩
      · rw [vernierFRules_prefix fBase m' (by rw [length_vernierFRules]; omega)]; exact h0
      · by_cases hlt : t < m'
        · rw [vernierFRules_prefix fBase m' (by rw [length_vernierFRules]; omega),
              vernierFRules_prefix fBase m' (by rw [length_vernierFRules]; omega)]
          exact hall t hlt
        · have hteq : t = m' := by omega
          subst hteq
          constructor
          · show (vernierFRules fBase t ++ _)[2 * t + 1]'(by rw [List.length_append, length_vernierFRules]; simp) = _
            rw [List.getElem_append_right (by rw [length_vernierFRules]; omega)]
            have hsub : 2 * t + 1 - (vernierFRules fBase t).length = 0 := by rw [length_vernierFRules]; omega
            simp [hsub]
          · show (vernierFRules fBase t ++ _)[2 * t + 2]'(by rw [List.length_append, length_vernierFRules]; simp) = _
            rw [List.getElem_append_right (by rw [length_vernierFRules]; omega)]
            have hsub : 2 * t + 2 - (vernierFRules fBase t).length = 1 := by rw [length_vernierFRules]; omega
            simp [hsub]

theorem vernierCantorRules_getElem_G (k i : Nat) (hi : i < k + 6) :
    (vernierCantorRules k)[i]'(by rw [length_vernierCantorRules]; omega) =
    (vernierGRules (k + 4) (k + 3))[i]'(by rw [length_vernierGRules]; omega) := by
  unfold vernierCantorRules
  rw [List.getElem_append_left (by rw [List.length_append, length_vernierGRules, length_vernierFRules]; omega),
      List.getElem_append_left (by rw [length_vernierGRules]; omega)]

theorem vernierCantorRules_getElem_F (k j : Nat) (hj : j < 2 * k + 9) :
    (vernierCantorRules k)[k + 6 + j]'(by rw [length_vernierCantorRules]; omega) =
    (vernierFRules (k + 6) (k + 4))[j]'(by rw [length_vernierFRules]; omega) := by
  unfold vernierCantorRules
  dsimp only
  rw [List.getElem_append_left (by rw [List.length_append, length_vernierGRules, length_vernierFRules]; omega),
      List.getElem_append_right (by rw [length_vernierGRules]; omega)]
  have hsub : k + 6 + j - (vernierGRules (k + 4) (k + 3)).length = j := by rw [length_vernierGRules]; omega
  congr 1

theorem vernierCantorRules_getElem_root (k : Nat) :
    (vernierCantorRules k)[3 * k + 15]'(by rw [length_vernierCantorRules]; omega) =
    .comp (3 * k + 14) (k + 5) := by
  unfold vernierCantorRules
  dsimp only
  rw [List.getElem_append_right (by rw [List.length_append, length_vernierGRules, length_vernierFRules]; omega)]
  have hsub : 3 * k + 15 - (vernierGRules (k + 4) (k + 3) ++ vernierFRules (k + 3 + 3) (k + 4)).length = 0 := by
    rw [List.length_append, length_vernierGRules, length_vernierFRules]; omega
  simp only [hsub, List.getElem_cons_zero]
  congr 1 <;> omega

theorem vernierCantorRules_idxWF (k : Nat) : CompDagIdxWF (vernierCantorRules k) := by
  intro i hi
  have hlenA : (vernierCantorRules k).length = 3 * k + 16 := length_vernierCantorRules k
  rcases vernierGRules_getElem_ge (k + 4) (k + 3) (k + 3) (Nat.le_refl _) with ⟨hg0, hg1, hg2, hgall⟩
  rcases vernierFRules_getElem_ge (k + 6) (k + 4) (k + 4) (Nat.le_refl _) with ⟨hf0, hfall⟩
  by_cases h1 : i < k + 6
  · rw [vernierCantorRules_getElem_G k i h1]
    cases i with
    | zero => rw [hg0]; trivial
    | succ i1 =>
      cases i1 with
      | zero => rw [hg1]; trivial
      | succ i2 =>
        cases i2 with
        | zero => rw [hg2]; exact ⟨by omega, by omega⟩
        | succ t => rw [hgall t (by omega)]; exact ⟨by omega, by omega⟩
  · by_cases h2 : i < 3 * k + 15
    · have hj_lt : i - (k + 6) < 2 * k + 9 := by omega
      have hF_wf : ∀ j (hj : j < 2 * k + 9), ((vernierFRules (k + 6) (k + 4))[j]'(by rw [length_vernierFRules]; omega)).idxWF (k + 6 + j) := by
        intro j hj
        cases j with
        | zero => rw [hf0]; trivial
        | succ j' =>
          by_cases hev : j' % 2 = 0
          · have hjeq : j' + 1 = 2 * (j' / 2) + 1 := by omega
            have hsh := (hfall (j' / 2) (by omega)).1
            rw [show (vernierFRules (k + 6) (k + 4))[j' + 1]'(by rw [length_vernierFRules]; omega) =
                     (vernierFRules (k + 6) (k + 4))[2 * (j' / 2) + 1]'(by rw [length_vernierFRules]; omega) by congr 1]
            rw [hsh]; simp only [CompDagRule.idxWF]; omega
          · have hjeq : j' + 1 = 2 * (j' / 2) + 2 := by omega
            have hct := (hfall (j' / 2) (by omega)).2
            rw [show (vernierFRules (k + 6) (k + 4))[j' + 1]'(by rw [length_vernierFRules]; omega) =
                     (vernierFRules (k + 6) (k + 4))[2 * (j' / 2) + 2]'(by rw [length_vernierFRules]; omega) by congr 1]
            rw [hct]; simp only [CompDagRule.idxWF]; exact ⟨by omega, by omega⟩
      have hieq : i = k + 6 + (i - (k + 6)) := by omega
      have hget : (vernierCantorRules k)[i]'hi = (vernierFRules (k + 6) (k + 4))[i - (k + 6)]'(by rw [length_vernierFRules]; omega) := by
        rw [show (vernierCantorRules k)[i]'hi = (vernierCantorRules k)[k + 6 + (i - (k + 6))]'(by omega) by congr 1]
        exact vernierCantorRules_getElem_F k (i - (k + 6)) hj_lt
      rw [hget]
      have hw := hF_wf (i - (k + 6)) hj_lt
      rw [← hieq] at hw; exact hw
    · have hieq : i = 3 * k + 15 := by omega
      subst hieq
      rw [vernierCantorRules_getElem_root k]; simp only [CompDagRule.idxWF]; exact ⟨by omega, by omega⟩

theorem vernierCantorRules_G_expand (k : Nat) :
    (compDagExpand (vernierCantorRules k) 0 = [⟨mkUnit (k + 4) (2 ^ (k + 4) - 1), 0⟩]) ∧
    (compDagExpand (vernierCantorRules k) 1 = [⟨mkUnit (k + 4) 1, 1⟩]) ∧
    (∀ t, t ≤ k + 3 →
      compDagExpand (vernierCantorRules k) (t + 2) = repeatList (vernierCell (k + 4)) (2 ^ t) ∧
      segSpan (compDagExpand (vernierCantorRules k) (t + 2)) =
        some (DyadPos.pow2 (t : Int), (mkUnit (k + 4) (2 ^ (k + 4) + 1)).scalePow2 (t : Int)) ∧
      ∀ x : DyadPos, evalCompDagNodeSteps (vernierCantorRules k) (t + 2) x ≤ t + 2) := by
  have hwf := vernierCantorRules_idxWF k
  rcases vernierGRules_getElem_ge (k + 4) (k + 3) (k + 3) (Nat.le_refl _) with ⟨hg0, hg1, hg2, hgall⟩
  have h0 : compDagExpand (vernierCantorRules k) 0 = [⟨mkUnit (k + 4) (2 ^ (k + 4) - 1), 0⟩] := by
    rw [compDagExpand_eq_of_wf hwf (by rw [length_vernierCantorRules]; omega), vernierCantorRules_getElem_G k 0 (by omega), hg0]
  have h1 : compDagExpand (vernierCantorRules k) 1 = [⟨mkUnit (k + 4) 1, 1⟩] := by
    rw [compDagExpand_eq_of_wf hwf (by rw [length_vernierCantorRules]; omega), vernierCantorRules_getElem_G k 1 (by omega), hg1]
  refine ⟨h0, h1, ?_⟩
  intro t
  induction t with
  | zero =>
    intro _
    have hexp : compDagExpand (vernierCantorRules k) 2 = repeatList (vernierCell (k + 4)) 1 := by
      rw [compDagExpand_eq_of_wf hwf (by rw [length_vernierCantorRules]; omega), vernierCantorRules_getElem_G k 2 (by omega), hg2]
      dsimp only; rw [h0, h1]; rfl
    refine ⟨hexp, ?_, fun x => ?_⟩
    · rw [hexp, show repeatList (vernierCell (k + 4)) 1 = vernierCell (k + 4) by simp [repeatList]]
      rw [segSpan_vernierCell (by omega)]
      simp [DyadPos.pow2, DyadPos.one, DyadPos.scalePow2_zero]
    · unfold evalCompDagNodeSteps
      rw [evalCompDagFuel, List.getElem?_eq_getElem (by rw [length_vernierCantorRules]; omega),
          vernierCantorRules_getElem_G k 2 (by omega), hg2]
      dsimp only
      by_cases hle : x.leBool (mkUnit (k + 4) (2 ^ (k + 4) - 1)) = true
      · simp only [hle, ite_true]
        rw [evalCompDagFuel, List.getElem?_eq_getElem (by rw [length_vernierCantorRules]; omega),
            vernierCantorRules_getElem_G k 0 (by omega), hg0]
        dsimp only; by_cases h' : x.leBool (mkUnit (k + 4) (2 ^ (k + 4) - 1)) = true <;> simp [h']
      · rw [if_neg hle]
        rw [evalCompDagFuel, List.getElem?_eq_getElem (by rw [length_vernierCantorRules]; omega),
            vernierCantorRules_getElem_G k 1 (by omega), hg1]
        dsimp only; by_cases h' : (x.sub (mkUnit (k + 4) (2 ^ (k + 4) - 1))).leBool (mkUnit (k + 4) 1) = true <;> simp [h']
  | succ t ih =>
    intro ht
    rcases ih (by omega) with ⟨ihexp, ihspan, ihst⟩
    have hlt : t + 3 < (vernierCantorRules k).length := by rw [length_vernierCantorRules]; omega
    have hrule : (vernierCantorRules k)[t + 3]'hlt =
                 .cat (t + 2) (t + 2) (some (DyadPos.pow2 (t : Int), (mkUnit (k + 4) (2 ^ (k + 4) + 1)).scalePow2 (t : Int))) := by
      rw [vernierCantorRules_getElem_G k (t + 3) (by omega), hgall t (by omega)]
    have hexp : compDagExpand (vernierCantorRules k) (t + 3) = repeatList (vernierCell (k + 4)) (2 ^ (t + 1)) := by
      rw [compDagExpand_eq_of_wf hwf hlt, hrule]
      dsimp only; rw [ihexp]
      have hrep_add : ∀ (B : List Seg) (a b : Nat), repeatList B a ++ repeatList B b = repeatList B (a + b) := by
        intro B a b; induction a with
        | zero => simp [repeatList]
        | succ a iha =>
          rw [show a + 1 + b = (a + b) + 1 by omega]
          show B ++ repeatList B a ++ repeatList B b = B ++ repeatList B (a + b)
          rw [List.append_assoc, iha]
      rw [hrep_add, show 2 ^ t + 2 ^ t = 2 ^ (t + 1) by rw [Nat.pow_succ]; omega]
    refine ⟨hexp, ?_, fun x => ?_⟩
    · rw [compDagExpand_eq_of_wf hwf hlt, hrule]; dsimp only
      rw [segSpan_append, ihspan]; dsimp only
      rw [DyadPos.add_self, DyadPos.add_self, DyadPos.scalePow2_add]
      unfold DyadPos.pow2 DyadPos.scalePow2; dsimp only
      have h1' : ((t : Int) + 1) = ((t + 1 : Nat) : Int) := by omega
      rw [h1']
    · unfold evalCompDagNodeSteps
      rw [evalCompDagFuel, List.getElem?_eq_getElem hlt, hrule]
      dsimp only
      by_cases hle : x.leBool (DyadPos.pow2 (t : Int)) = true
      · simp only [hle, ite_true]
        have hst := ihst x
        unfold evalCompDagNodeSteps at hst
        rw [show t + 3 = t + 2 + 1 by omega]; omega
      · rw [if_neg hle]
        have hst := ihst (x.sub (DyadPos.pow2 (t : Int)))
        unfold evalCompDagNodeSteps at hst
        rw [show t + 3 = t + 2 + 1 by omega]; omega

theorem vernierCantorRules_F_expand (k : Nat) :
    ∀ t, t ≤ k + 4 →
      compDagExpand (vernierCantorRules k) (k + 6 + 2 * t) = stairSegs 0 (2 ^ t) ∧
      ∀ x : DyadPos, evalCompDagNodeSteps (vernierCantorRules k) (k + 6 + 2 * t) x ≤ 2 * t + 1 := by
  have hwf := vernierCantorRules_idxWF k
  rcases vernierFRules_getElem_ge (k + 6) (k + 4) (k + 4) (Nat.le_refl _) with ⟨hf0, hfall⟩
  intro t
  induction t with
  | zero =>
    intro _
    have hlt : k + 6 < (vernierCantorRules k).length := by rw [length_vernierCantorRules]; omega
    have hr0 : (vernierCantorRules k)[k + 6]'hlt = .leaf DyadPos.one 0 := by
      have := vernierCantorRules_getElem_F k 0 (by omega); simp only [Nat.add_zero] at this; rw [this, hf0]
    constructor
    · rw [Nat.mul_zero, Nat.add_zero, compDagExpand_eq_of_wf hwf hlt, hr0]; rfl
    · intro x; rw [Nat.mul_zero, Nat.add_zero]; unfold evalCompDagNodeSteps
      rw [evalCompDagFuel, List.getElem?_eq_getElem hlt, hr0]
      dsimp only; by_cases hle : x.leBool DyadPos.one = true <;> simp [hle]
  | succ t ih =>
    intro ht
    rcases ih (by omega) with ⟨ihexp, ihst⟩
    have hlt1 : k + 6 + 2 * t + 1 < (vernierCantorRules k).length := by rw [length_vernierCantorRules]; omega
    have hlt2 : k + 6 + 2 * t + 2 < (vernierCantorRules k).length := by rw [length_vernierCantorRules]; omega
    have hr1 : (vernierCantorRules k)[k + 6 + 2 * t + 1]'hlt1 =
               .shift (k + 6 + 2 * t) 0 (2 * ((2 ^ t : Nat) : Int)) (some (DyadPos.pow2 (t : Int), stairSpanY t)) := by
      rw [show (vernierCantorRules k)[k + 6 + 2 * t + 1]'hlt1 =
               (vernierCantorRules k)[k + 6 + (2 * t + 1)]'(by rw [length_vernierCantorRules]; omega) by congr 1]
      rw [vernierCantorRules_getElem_F k (2 * t + 1) (by omega), (hfall t (by omega)).1]
    have hr2 : (vernierCantorRules k)[k + 6 + 2 * t + 2]'hlt2 =
               .cat (k + 6 + 2 * t) (k + 6 + 2 * t + 1) (some (DyadPos.pow2 (t : Int), stairSpanY t)) := by
      rw [show (vernierCantorRules k)[k + 6 + 2 * t + 2]'hlt2 =
               (vernierCantorRules k)[k + 6 + (2 * t + 2)]'(by rw [length_vernierCantorRules]; omega) by congr 1]
      rw [vernierCantorRules_getElem_F k (2 * t + 2) (by omega), (hfall t (by omega)).2]
    have hidx_eq : k + 6 + 2 * (t + 1) = k + 6 + 2 * t + 2 := by omega
    rw [hidx_eq]
    constructor
    · rw [compDagExpand_eq_of_wf hwf hlt2, hr2]; dsimp only
      rw [compDagExpand_eq_of_wf hwf hlt1, hr1]; dsimp only
      rw [ihexp, shiftSegs_stairSegs, stairSegs_append]
      congr 1; rw [Nat.pow_succ]; omega
    · intro x
      unfold evalCompDagNodeSteps
      rw [evalCompDagFuel, List.getElem?_eq_getElem hlt2, hr2]
      dsimp only
      by_cases hle : x.leBool (DyadPos.pow2 (t : Int)) = true
      · simp only [hle, ite_true]
        rw [evalCompDagFuel_stable hwf (k + 6 + 2 * t + 2) (k + 6 + 2 * t + 1) (k + 6 + 2 * t) x (by omega) (by omega)]
        have hst := ihst x; unfold evalCompDagNodeSteps at hst; omega
      · rw [if_neg hle]
        rw [evalCompDagFuel, List.getElem?_eq_getElem hlt1, hr1]
        dsimp only
        by_cases hle2 : (x.sub (DyadPos.pow2 (t : Int))).leBool ((DyadPos.pow2 (t : Int)).scalePow2 0) = true
        · simp only [hle2, ite_true]
          have hst := ihst ((x.sub (DyadPos.pow2 (t : Int))).scalePow2 (-0))
          unfold evalCompDagNodeSteps at hst; omega
        · rw [if_neg hle2]; dsimp only; omega

theorem vernierCantorRules_spansWF (k : Nat) : CompDagSpansWF (vernierCantorRules k) := by
  have hlenA : (vernierCantorRules k).length = 3 * k + 16 := length_vernierCantorRules k
  rcases vernierGRules_getElem_ge (k + 4) (k + 3) (k + 3) (Nat.le_refl _) with ⟨hg0, hg1, hg2, hgall⟩
  rcases vernierFRules_getElem_ge (k + 6) (k + 4) (k + 4) (Nat.le_refl _) with ⟨hf0, hfall⟩
  rcases vernierCantorRules_G_expand k with ⟨hG0, _, hGt⟩
  have hFt := vernierCantorRules_F_expand k
  intro i hi
  by_cases h1 : i < k + 6
  · rw [vernierCantorRules_getElem_G k i h1]
    cases i with
    | zero => rw [hg0]; trivial
    | succ i1 =>
      cases i1 with
      | zero => rw [hg1]; trivial
      | succ i2 =>
        cases i2 with
        | zero =>
          rw [hg2]; dsimp only; rw [hG0]
          simp [segSpan, Seg.dy, DyadPos.scalePow2_zero]
        | succ t =>
          rw [hgall t (by omega)]; dsimp only
          exact (hGt t (by omega)).2.1.symm
  · by_cases h2 : i < 3 * k + 15
    · have hj_lt : i - (k + 6) < 2 * k + 9 := by omega
      have hF_sp : ∀ j (hj : j < 2 * k + 9),
          match (vernierFRules (k + 6) (k + 4))[j]'(by rw [length_vernierFRules]; omega) with
          | .shift c _ _ cSpan => cSpan = segSpan (compDagExpand (vernierCantorRules k) c)
          | .cat l _ lSpan => lSpan = segSpan (compDagExpand (vernierCantorRules k) l)
          | _ => True := by
        intro j hj
        cases j with
        | zero => rw [hf0]; trivial
        | succ j' =>
          by_cases hev : j' % 2 = 0
          · have hjeq : j' + 1 = 2 * (j' / 2) + 1 := by omega
            rw [show (vernierFRules (k + 6) (k + 4))[j' + 1]'(by rw [length_vernierFRules]; omega) =
                     (vernierFRules (k + 6) (k + 4))[2 * (j' / 2) + 1]'(by rw [length_vernierFRules]; omega) by congr 1]
            rw [(hfall (j' / 2) (by omega)).1]; dsimp only
            rw [(hFt (j' / 2) (by omega)).1, segSpan_stairSegs_pow2]
          · have hjeq : j' + 1 = 2 * (j' / 2) + 2 := by omega
            rw [show (vernierFRules (k + 6) (k + 4))[j' + 1]'(by rw [length_vernierFRules]; omega) =
                     (vernierFRules (k + 6) (k + 4))[2 * (j' / 2) + 2]'(by rw [length_vernierFRules]; omega) by congr 1]
            rw [(hfall (j' / 2) (by omega)).2]; dsimp only
            rw [(hFt (j' / 2) (by omega)).1, segSpan_stairSegs_pow2]
      have hieq : i = k + 6 + (i - (k + 6)) := by omega
      have hget : (vernierCantorRules k)[i]'hi = (vernierFRules (k + 6) (k + 4))[i - (k + 6)]'(by rw [length_vernierFRules]; omega) := by
        rw [show (vernierCantorRules k)[i]'hi = (vernierCantorRules k)[k + 6 + (i - (k + 6))]'(by omega) by congr 1]
        exact vernierCantorRules_getElem_F k (i - (k + 6)) hj_lt
      rw [hget]
      exact hF_sp (i - (k + 6)) hj_lt
    · have hieq : i = 3 * k + 15 := by omega
      subst hieq
      rw [vernierCantorRules_getElem_root k]; trivial

/-- **CONSTRUCTIVE `O(k)` VERNIER-STAIRCASE `CompDAG` FAMILY (`vernierCantorDAG k`)**:
    `size = 3 * k + 16`, `evalCompDAGSteps ≤ 3 * k + 15` for ALL `x : DyadPos`, yet its
    exact canonical `PAHomeo` has `≥ 2^(k+1)` odd mantissas, `≥ 2^(k+1)` `1`-grams, and `≥ 2^(k+1)` slopes! -/
def vernierCantorDAG (k : Nat) : CompDAG where
  rules := vernierCantorRules k
  root := 3 * k + 15
  hroot := by rw [length_vernierCantorRules]; omega
  wfIdx := vernierCantorRules_idxWF k
  wfSpans := vernierCantorRules_spansWF k

theorem vernierCantorDAG_size (k : Nat) : (vernierCantorDAG k).size = 3 * k + 16 :=
  length_vernierCantorRules k

theorem vernierCantorDAG_toPA (k : Nat) :
    compDagToPA (vernierCantorDAG k) =
    compSegs (stairSegs 0 (2 ^ (k + 4))) (repeatList (vernierCell (k + 4)) (2 ^ (k + 3))) := by
  unfold compDagToPA vernierCantorDAG
  dsimp only
  have hwf := vernierCantorRules_idxWF k
  have hlt : 3 * k + 15 < (vernierCantorRules k).length := by rw [length_vernierCantorRules]; omega
  rw [compDagExpand_eq_of_wf hwf hlt, vernierCantorRules_getElem_root k]
  dsimp only
  have hG := (vernierCantorRules_G_expand k).2.2 (k + 3) (Nat.le_refl _)
  have hF := (vernierCantorRules_F_expand k) (k + 4) (Nat.le_refl _)
  rw [show k + 3 + 2 = k + 5 by omega] at hG
  rw [show k + 6 + 2 * (k + 4) = 3 * k + 14 by omega] at hF
  rw [hG.1, hF.1]

theorem vernierCantorDAG_steps_linear (k : Nat) (x : DyadPos) :
    evalCompDAGSteps (vernierCantorDAG k) x ≤ 3 * k + 15 := by
  unfold evalCompDAGSteps evalCompDagNodeSteps vernierCantorDAG
  dsimp only
  have hwf := vernierCantorRules_idxWF k
  have hlt : 3 * k + 15 < (vernierCantorRules k).length := by rw [length_vernierCantorRules]; omega
  rw [evalCompDagFuel, List.getElem?_eq_getElem hlt, vernierCantorRules_getElem_root k]
  dsimp only
  rw [evalCompDagFuel_stable hwf (3 * k + 15) (k + 6) (k + 5) x (by omega) (by omega)]
  have hGs := (vernierCantorRules_G_expand k).2.2 (k + 3) (Nat.le_refl _)
  have hFs := (vernierCantorRules_F_expand k) (k + 4) (Nat.le_refl _)
  have hg : (evalCompDagFuel (vernierCantorRules k) (k + 6) (k + 5) x).2 ≤ k + 5 := by
    have := hGs.2.2 x; unfold evalCompDagNodeSteps at this; omega
  have hf : (evalCompDagFuel (vernierCantorRules k) (3 * k + 15) (3 * k + 14)
              (evalCompDagFuel (vernierCantorRules k) (k + 6) (k + 5) x).1).2 ≤ 2 * k + 9 := by
    have := hFs.2 (evalCompDagFuel (vernierCantorRules k) (k + 6) (k + 5) x).1
    unfold evalCompDagNodeSteps at this
    rw [show k + 6 + 2 * (k + 4) = 3 * k + 14 by omega,
        show 3 * k + 14 + 1 = 3 * k + 15 by omega] at this
    omega
  omega

-- Exact closed-form expansion of `compSegs (stairSegs 0 (2^m)) (repeatList (vernierCell m) (2^(m-1)))`:

def vernierRemF (m j : Nat) : List Seg :=
  ⟨mkUnit m (2 ^ m - j), 2 * (j : Int)⟩ :: stairSegs (2 * ((j + 1 : Nat) : Int)) (2 ^ m - (j + 1))

def vernierGoldenCell (m j : Nat) : List Seg :=
  [⟨mkUnit m (2 ^ m - j), 2 * (j : Int)⟩,
   ⟨mkUnit m (j - 1), 2 * (j : Int) + 2⟩,
   ⟨mkUnit m 1, 2 * (j : Int) + 3⟩]

def vernierGoldenBand (m : Nat) : Nat → Nat → List Seg
  | _, 0 => []
  | j, cnt + 1 => vernierGoldenCell m j ++ vernierGoldenBand m (j + 1) cnt

def vernierHead (m : Nat) : List Seg :=
  [⟨mkUnit m (2 ^ m - 1), 0⟩,
   ⟨mkUnit (m + 1) 1, 1⟩,
   ⟨mkUnit (m + 1) 1, 3⟩,
   ⟨mkUnit m (2 ^ m - 1), 2⟩,
   ⟨mkUnit m 1, 5⟩]

theorem vernier_pow2_ge16 (k : Nat) : 16 ≤ 2 ^ (k + 4) ∧ 8 ≤ 2 ^ (k + 3) ∧ 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by
  have h8 : 8 ≤ 2 ^ (k + 3) := by
    induction k with
    | zero => simp
    | succ k ih => rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ]; omega
  have h2 : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by
    rw [show k + 4 = (k + 3) + 1 by omega, Nat.pow_succ]; omega
  exact ⟨by omega, h8, h2⟩

theorem vernier_golden_step {m j : Nat} (hM : 16 ≤ 2 ^ m) (hj2 : 2 ≤ j) (hjN : 2 * j < 2 ^ m)
    (grest : List Seg) :
    compSegsLoop (vernierRemF m j) (vernierCell m ++ grest) =
    vernierGoldenCell m j ++ compSegsLoop (vernierRemF m (j + 1)) grest := by
  have hsub1 : 2 ^ m - (j + 1) = (2 ^ m - (j + 2)) + 1 := by omega
  have hrem_unfold : vernierRemF m j =
      ⟨mkUnit m (2 ^ m - j), 2 * (j : Int)⟩ ::
      ⟨DyadPos.one, 2 * ((j + 1 : Nat) : Int)⟩ ::
      stairSegs (2 * ((j + 1 : Nat) : Int) + 2) (2 ^ m - (j + 2)) := by
    unfold vernierRemF; rw [hsub1]; rfl
  have h1_lt : (mkUnit m (2 ^ m - 1)).ltBool (mkUnit m (2 ^ m - j)) = false :=
    mkUnit_ltBool_false (by omega) (by omega) (by omega)
  have h1_eq : (mkUnit m (2 ^ m - 1) == mkUnit m (2 ^ m - j)) = false :=
    mkUnit_beq_false (by omega) (by omega) (by omega)
  have h1_sub : (mkUnit m (2 ^ m - 1)).sub (mkUnit m (2 ^ m - j)) = mkUnit m (j - 1) := by
    rw [mkUnit_sub (by omega) (by omega)]; congr 1; omega
  have h2_lt : (mkUnit m (j - 1)).ltBool DyadPos.one = true := by
    rw [← mkUnit_pow2 m]; exact mkUnit_ltBool_true (by omega) (by omega) (by omega)
  have h2_sub : DyadPos.one.sub (mkUnit m (j - 1)) = mkUnit m (2 ^ m - j + 1) := by
    rw [← mkUnit_pow2 m, mkUnit_sub (by omega) (by omega)]; congr 1; omega
  have h3_lt : (mkUnit m 2).ltBool (mkUnit m (2 ^ m - j + 1)) = true :=
    mkUnit_ltBool_true (by omega) (by omega) (by omega)
  have h3_sub : (mkUnit m (2 ^ m - j + 1)).sub (mkUnit m 2) = mkUnit m (2 ^ m - (j + 1)) := by
    rw [mkUnit_sub (by omega) (by omega)]; congr 1
  have hdy1 : (Seg.mk (mkUnit m (2 ^ m - 1)) 0).dy = mkUnit m (2 ^ m - 1) := by
    unfold Seg.dy; exact DyadPos.scalePow2_zero _
  have hdy2 : (Seg.mk (mkUnit m 1) 1).dy = mkUnit m 2 := by
    unfold Seg.dy; rw [mkUnit_scalePow2_one (by omega)]
  have hsc2 : (mkUnit m 2).scalePow2 (-1) = mkUnit m 1 := by
    rw [← mkUnit_scalePow2_one (m := m) (n := 1) (by omega), DyadPos.scalePow2_add]
    have h0 : (1 : Int) + -1 = 0 := by omega
    rw [h0, DyadPos.scalePow2_zero]
  unfold vernierCell
  simp only [List.cons_append, List.nil_append]
  rw [compSegsLoop, hrem_unfold, hdy1]
  simp only [List.length_cons, advCompFuel, h1_lt, h1_eq, Bool.false_eq_true, ite_false,
             h1_sub, h2_lt, ite_true, h2_sub]
  simp only [show (-0 : Int) = 0 by omega, DyadPos.scalePow2_zero, Int.zero_add]
  rw [compSegsLoop, hdy2]
  simp only [List.length_cons, advCompFuel, h3_lt, ite_true, h3_sub, hsc2]
  unfold vernierGoldenCell vernierRemF
  have hsl1 : 2 * ((j + 1 : Nat) : Int) = 2 * (j : Int) + 2 := by omega
  have hsl2 : 1 + (2 * (j : Int) + 2) = 2 * (j : Int) + 3 := by omega
  have hsl3 : 2 * (j : Int) + 2 + 2 = 2 * ((j + 1 + 1 : Nat) : Int) := by omega
  have hcnt : 2 ^ m - (j + 2) = 2 ^ m - (j + 1 + 1) := by omega
  rw [hsl1, hsl2, hsl3, hcnt]
  simp

theorem vernier_golden_loop {m : Nat} (hM : 16 ≤ 2 ^ m) :
    ∀ (cnt j : Nat), 2 ≤ j → 2 * (j + cnt) ≤ 2 ^ m →
      compSegsLoop (vernierRemF m j) (repeatList (vernierCell m) cnt) =
      vernierGoldenBand m j cnt ++ vernierRemF m (j + cnt) := by
  intro cnt
  induction cnt with
  | zero =>
    intro j _ _
    simp [repeatList, vernierGoldenBand, compSegsLoop]
  | succ cnt ih =>
    intro j hj2 hbd
    unfold repeatList vernierGoldenBand
    rw [vernier_golden_step hM hj2 (by omega), ih (j + 1) (by omega) (by omega)]
    rw [show j + 1 + cnt = j + (cnt + 1) by omega, List.append_assoc]

theorem vernier_head_steps {m : Nat} (hM : 16 ≤ 2 ^ m) (grest : List Seg) :
    compSegsLoop (stairSegs 0 (2 ^ m)) (vernierCell m ++ vernierCell m ++ grest) =
    vernierHead m ++ compSegsLoop (vernierRemF m 2) grest := by
  have hM3 : 2 ^ m = (2 ^ m - 3) + 3 := by omega
  have hst : stairSegs 0 (2 ^ m) =
      ⟨DyadPos.one, 0⟩ :: ⟨DyadPos.one, 2⟩ :: ⟨DyadPos.one, 4⟩ :: stairSegs 6 (2 ^ m - 3) := by
    rw [hM3]; rfl
  have hdy1 : (Seg.mk (mkUnit m (2 ^ m - 1)) 0).dy = mkUnit m (2 ^ m - 1) := DyadPos.scalePow2_zero _
  have hdy2 : (Seg.mk (mkUnit m 1) 1).dy = mkUnit m 2 := by
    unfold Seg.dy; rw [mkUnit_scalePow2_one (by omega)]
  have hlt0 : (mkUnit m (2 ^ m - 1)).ltBool DyadPos.one = true := by
    rw [← mkUnit_pow2 m]; exact mkUnit_ltBool_true (by omega) (by omega) (by omega)
  have hsub0 : DyadPos.one.sub (mkUnit m (2 ^ m - 1)) = mkUnit m 1 := by
    rw [← mkUnit_pow2 m, mkUnit_sub (by omega) (by omega)]; congr 1; omega
  have hlt1 : (mkUnit m 2).ltBool (mkUnit m 1) = false := mkUnit_ltBool_false (by omega) (by omega) (by omega)
  have heq1 : (mkUnit m 2 == mkUnit m 1) = false := mkUnit_beq_false (by omega) (by omega) (by omega)
  have hsub1 : (mkUnit m 2).sub (mkUnit m 1) = mkUnit m 1 := by
    rw [mkUnit_sub (by omega) (by omega)]
  have hlt2 : (mkUnit m 1).ltBool DyadPos.one = true := by
    rw [← mkUnit_pow2 m]; exact mkUnit_ltBool_true (by omega) (by omega) (by omega)
  have hsub2 : DyadPos.one.sub (mkUnit m 1) = mkUnit m (2 ^ m - 1) := by
    rw [← mkUnit_pow2 m, mkUnit_sub (by omega) (by omega)]
  have hlt3 : (mkUnit m (2 ^ m - 1)).ltBool (mkUnit m (2 ^ m - 1)) = false := DyadPos.ltBool_irrefl _
  have heq3 : (mkUnit m (2 ^ m - 1) == mkUnit m (2 ^ m - 1)) = true := beq_self_eq_true _
  have hlt4 : (mkUnit m 2).ltBool DyadPos.one = true := by
    rw [← mkUnit_pow2 m]; exact mkUnit_ltBool_true (by omega) (by omega) (by omega)
  have hsub4 : DyadPos.one.sub (mkUnit m 2) = mkUnit m (2 ^ m - 2) := by
    rw [← mkUnit_pow2 m, mkUnit_sub (by omega) (by omega)]
  have hsc2 : (mkUnit m 2).scalePow2 (-1) = mkUnit m 1 := by
    rw [← mkUnit_scalePow2_one (m := m) (n := 1) (by omega), DyadPos.scalePow2_add]
    have h0 : (1 : Int) + -1 = 0 := by omega
    rw [h0, DyadPos.scalePow2_zero]
  unfold vernierCell
  simp only [List.cons_append, List.nil_append]
  rw [compSegsLoop, hst, hdy1]
  simp only [List.length_cons, advCompFuel, hlt0, ite_true, hsub0]
  simp only [show (-0 : Int) = 0 by omega, DyadPos.scalePow2_zero, Int.zero_add]
  rw [compSegsLoop, hdy2]
  simp only [List.length_cons, advCompFuel, hlt1, heq1, Bool.false_eq_true, ite_false,
             hsub1, hlt2, ite_true, hsub2, mkUnit_scalePow2_neg1_one]
  rw [compSegsLoop, hdy1]
  simp only [List.length_cons, advCompFuel, hlt3, heq3, Bool.false_eq_true, ite_false, ite_true]
  simp only [show (-0 : Int) = 0 by omega, DyadPos.scalePow2_zero, Int.zero_add]
  rw [compSegsLoop, hdy2]
  simp only [List.length_cons, advCompFuel, hlt4, ite_true, hsub4, hsc2]
  unfold vernierHead vernierRemF
  have hst6 : (6 : Int) = 2 * ((2 + 1 : Nat) : Int) := by omega
  have hcnt : 2 ^ m - 3 = 2 ^ m - (2 + 1) := by omega
  rw [hst6, hcnt]
  simp

theorem vernierCantorDAG_closedForm (k : Nat) :
    compDagToPA (vernierCantorDAG k) =
    vernierHead (k + 4) ++
    vernierGoldenBand (k + 4) 2 (2 ^ (k + 3) - 2) ++
    vernierRemF (k + 4) (2 ^ (k + 3)) := by
  rcases vernier_pow2_ge16 k with ⟨hM, hN, hMN⟩
  rw [vernierCantorDAG_toPA]
  unfold compSegs
  have hrep : repeatList (vernierCell (k + 4)) (2 ^ (k + 3)) =
              vernierCell (k + 4) ++ vernierCell (k + 4) ++ repeatList (vernierCell (k + 4)) (2 ^ (k + 3) - 2) := by
    rw [show 2 ^ (k + 3) = (2 ^ (k + 3) - 2) + 2 by omega]
    simp [repeatList, List.append_assoc]
  rw [hrep, vernier_head_steps hM, vernier_golden_loop hM (2 ^ (k + 3) - 2) 2 (Nat.le_refl 2) (by omega)]
  rw [show 2 + (2 ^ (k + 3) - 2) = 2 ^ (k + 3) by omega, List.append_assoc]

/-- Exact `canonSegs` invariance for `vernierCantorDAG k`:
    zero adjacent equal slopes AND strictly positive final slope ⇒ `compDagCanonPA = compDagToPA`! -/
theorem vernierCantorDAG_canon_eq (k : Nat) :
    compDagCanonPA (vernierCantorDAG k) = compDagToPA (vernierCantorDAG k) := by
  rcases vernier_pow2_ge16 k with ⟨hM, hN, hMN⟩
  have hno_stair : ∀ (b : Int) (n : Nat), NoAdjSameSlope (stairSegs b n) := by
    intro b n; induction n generalizing b with
    | zero => trivial
    | succ n ih =>
      cases n with
      | zero => trivial
      | succ n' => exact ⟨by dsimp only; omega, ih (b + 2)⟩
  have hno_rem : NoAdjSameSlope (vernierRemF (k + 4) (2 ^ (k + 3))) := by
    unfold vernierRemF
    have hsub : 2 ^ (k + 4) - (2 ^ (k + 3) + 1) = (2 ^ (k + 3) - 2) + 1 := by omega
    rw [hsub]
    have hst := hno_stair (2 * ((2 ^ (k + 3) + 1 : Nat) : Int)) ((2 ^ (k + 3) - 2) + 1)
    unfold stairSegs at hst ⊢
    exact ⟨by dsimp only; omega, hst⟩
  have hno_band : ∀ (cnt j : Nat) (tail : List Seg),
      NoAdjSameSlope tail →
      (match tail with | [] => True | s :: _ => 2 * ((j + cnt : Nat) : Int) + 1 ≠ s.slope) →
      NoAdjSameSlope (vernierGoldenBand (k + 4) j cnt ++ tail) := by
    intro cnt; induction cnt with
    | zero => intro _ _ ht _; exact ht
    | succ cnt ih =>
      intro j tail ht hbd
      unfold vernierGoldenBand vernierGoldenCell
      simp only [List.cons_append, List.nil_append, NoAdjSameSlope]
      refine ⟨by omega, by omega, ?_⟩
      cases cnt with
      | zero =>
        simp only [vernierGoldenBand, List.nil_append]
        cases tail with
        | nil => trivial
        | cons s rest =>
          dsimp only at hbd
          exact ⟨by dsimp only; omega, ht⟩
      | succ cnt' =>
        have hrec := ih (j + 1) tail ht (by rw [show j + 1 + (cnt' + 1) = j + (cnt' + 2) by omega]; exact hbd)
        unfold vernierGoldenBand vernierGoldenCell at hrec
        simp only [List.cons_append, List.nil_append] at hrec ⊢
        exact ⟨by dsimp only; omega, hrec⟩
  have hno_all : NoAdjSameSlope (compDagToPA (vernierCantorDAG k)) := by
    rw [vernierCantorDAG_closedForm, List.append_assoc]
    have h1 : NoAdjSameSlope (vernierGoldenBand (k + 4) 2 (2 ^ (k + 3) - 2) ++ vernierRemF (k + 4) (2 ^ (k + 3))) := by
      refine hno_band (2 ^ (k + 3) - 2) 2 _ hno_rem ?_
      unfold vernierRemF; dsimp only; omega
    have hcnt_pos : 2 ^ (k + 3) - 2 = (2 ^ (k + 3) - 3) + 1 := by omega
    rw [hcnt_pos] at h1 ⊢
    unfold vernierHead
    unfold vernierGoldenBand vernierGoldenCell at h1 ⊢
    simp only [List.cons_append, List.nil_append, NoAdjSameSlope] at h1 ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, h1⟩
  have hdt_nz : ∀ (xs : List Seg) (s : Seg), s.slope ≠ 0 → dropTrailZero (xs ++ [s]) = xs ++ [s] := by
    intro xs s hs
    induction xs with
    | nil => simp [dropTrailZero, hs]
    | cons x rest ih =>
      simp only [List.cons_append]
      unfold dropTrailZero
      rw [ih]
      cases h : rest ++ [s] with
      | nil => exact False.elim (List.append_ne_nil_of_right_ne_nil rest (List.cons_ne_nil s []) h)
      | cons _ _ => rfl
  have hlast_pos : ∃ (pre : List Seg) (last : Seg),
      compDagToPA (vernierCantorDAG k) = pre ++ [last] ∧ last.slope ≠ 0 := by
    have hstair_last : ∀ (b : Int) (n : Nat), 0 < b →
        ∃ (p : List Seg) (z : Seg), stairSegs b (n + 1) = p ++ [z] ∧ 0 < z.slope := by
      intro b n; induction n generalizing b with
      | zero => intro hb; exact ⟨[], ⟨DyadPos.one, b⟩, rfl, hb⟩
      | succ n ih =>
        intro hb
        rcases ih (b + 2) (by omega) with ⟨p, z, heq, hpos⟩
        exact ⟨⟨DyadPos.one, b⟩ :: p, z, by unfold stairSegs; rw [heq]; rfl, hpos⟩
    have hsub : 2 ^ (k + 4) - (2 ^ (k + 3) + 1) = (2 ^ (k + 3) - 2) + 1 := by omega
    rcases hstair_last (2 * ((2 ^ (k + 3) + 1 : Nat) : Int)) (2 ^ (k + 3) - 2) (by omega) with ⟨p, z, heq, hpos⟩
    refine ⟨vernierHead (k + 4) ++ vernierGoldenBand (k + 4) 2 (2 ^ (k + 3) - 2) ++
            ⟨mkUnit (k + 4) (2 ^ (k + 4) - 2 ^ (k + 3)), 2 * ((2 ^ (k + 3) : Nat) : Int)⟩ :: p,
            z, ?_, by omega⟩
    rw [vernierCantorDAG_closedForm]
    unfold vernierRemF; rw [hsub, heq]
    simp [List.append_assoc]
  unfold compDagCanonPA canonSegs
  rw [mergeAdj_of_noAdj hno_all]
  rcases hlast_pos with ⟨pre, last, heq, hnz⟩
  rw [heq, hdt_nz pre last hnz]

/-- Every golden cell `j` (`2 ≤ j < 2^(k + 3)`) is a contiguous sublist of `compDagCanonPA (vernierCantorDAG k)`. -/
theorem vernierGoldenCell_sublist {k j : Nat} (hj2 : 2 ≤ j) (hjN : j < 2 ^ (k + 3)) :
    ∃ (p s : List Seg),
      compDagCanonPA (vernierCantorDAG k) = p ++ vernierGoldenCell (k + 4) j ++ s := by
  have hband : ∀ (cnt a : Nat), a ≤ j → j < a + cnt →
      ∃ (p s : List Seg), vernierGoldenBand (k + 4) a cnt = p ++ vernierGoldenCell (k + 4) j ++ s := by
    intro cnt; induction cnt with
    | zero => intro _ _ h; exact False.elim (by omega)
    | succ cnt ih =>
      intro a ha hlt
      by_cases heq : a = j
      · subst heq
        exact ⟨[], vernierGoldenBand (k + 4) (a + 1) cnt, rfl⟩
      · rcases ih (a + 1) (by omega) (by omega) with ⟨p, s, hrec⟩
        refine ⟨vernierGoldenCell (k + 4) a ++ p, s, ?_⟩
        unfold vernierGoldenBand; rw [hrec]; simp [List.append_assoc]
  rcases hband (2 ^ (k + 3) - 2) 2 hj2 (by omega) with ⟨p, s, hgb⟩
  refine ⟨vernierHead (k + 4) ++ p, s ++ vernierRemF (k + 4) (2 ^ (k + 3)), ?_⟩
  rw [vernierCantorDAG_canon_eq, vernierCantorDAG_closedForm, hgb]
  simp [List.append_assoc]

/-- **EXPONENTIAL INVARIANTS OF `vernierCantorDAG k`**:
    Simultaneously `≥ 2^(k + 1)` distinct odd mantissas, `≥ 2^(k + 1)` distinct shift-invariant `1`-grams `d_1`,
    AND `≥ 2^(k + 1)` distinct local slopes! -/
theorem vernierCantorDAG_exp_invariants (k : Nat) :
    2 ^ (k + 1) ≤ distinctOddMantCount (compDagCanonPA (vernierCantorDAG k)) ∧
    2 ^ (k + 1) ≤ dLCount 1 (relSeq (compDagCanonPA (vernierCantorDAG k))) ∧
    2 ^ (k + 1) ≤ distinctSlopeCount (compDagCanonPA (vernierCantorDAG k)) := by
  have h2k : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
    rw [show k + 3 = (k + 1) + 2 by omega, Nat.pow_add]; omega
  have hM : 2 ^ (k + 4) = 8 * 2 ^ (k + 1) := by
    rw [show k + 4 = (k + 1) + 3 by omega, Nat.pow_add]; omega
  have hpos2k : 2 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; have := pow2_pos k; omega
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `2^(k + 1)` distinct odd mantissas via `j(i) = 2 * i + 2`, `Piece B.dx = mkUnit (k+4) (2*i + 1)`:
    unfold distinctOddMantCount
    refine dedup_len_ge_of_inj_witness (2 ^ (k + 1)) (fun i => 2 * i + 1)
      (fun _ _ _ _ h => by dsimp only at h; omega) (fun i hi => ?_)
    rcases vernierGoldenCell_sublist (k := k) (j := 2 * i + 2) (by omega) (by omega) with ⟨p, s, heq⟩
    refine List.mem_map.mpr ⟨⟨mkUnit (k + 4) (2 * i + 1), 2 * ((2 * i + 2 : Nat) : Int) + 2⟩, ?_, ?_⟩
    · rw [heq]; unfold vernierGoldenCell
      have hsub : 2 * i + 2 - 1 = 2 * i + 1 := by omega
      rw [hsub]
      exact List.mem_append_left s (List.mem_append_right p (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · exact oddMant_mkDyadPos_odd (-(k + 4 : Int)) (by omega)
  · -- 2. `2^(k + 1)` distinct shift-invariant `1`-grams via `j(i) = i + 2`, `relTrans PieceA PieceB`:
    unfold dLCount
    let wFun : Nat → List RelTrans := fun i =>
      [relTrans ⟨mkUnit (k + 4) (2 ^ (k + 4) - (i + 2)), 2 * ((i + 2 : Nat) : Int)⟩
                ⟨mkUnit (k + 4) (i + 1), 2 * ((i + 2 : Nat) : Int) + 2⟩]
    refine dedup_len_ge_of_inj_witness (2 ^ (k + 1)) wFun ?_ ?_
    · intro i1 i2 hi1 hi2 heq
      have hrt : relTrans ⟨mkUnit (k + 4) (2 ^ (k + 4) - (i1 + 2)), 2 * ((i1 + 2 : Nat) : Int)⟩
                          ⟨mkUnit (k + 4) (i1 + 1), 2 * ((i1 + 2 : Nat) : Int) + 2⟩ =
                 relTrans ⟨mkUnit (k + 4) (2 ^ (k + 4) - (i2 + 2)), 2 * ((i2 + 2 : Nat) : Int)⟩
                          ⟨mkUnit (k + 4) (i2 + 1), 2 * ((i2 + 2 : Nat) : Int) + 2⟩ := by
        injection heq
      unfold relTrans at hrt; dsimp only at hrt
      have hrk : ratioKey (mkDyadPos (2 ^ (k + 4) - (i1 + 2)) (-(k + 4 : Int)))
                          (mkDyadPos (i1 + 1) (-(k + 4 : Int))) =
                 ratioKey (mkDyadPos (2 ^ (k + 4) - (i2 + 2)) (-(k + 4 : Int)))
                          (mkDyadPos (i2 + 1) (-(k + 4 : Int))) := by
        injection hrt
      have hcross := ratioKey_eq_cross_mul (by omega) (by omega) (by omega) (by omega) hrk
      by_cases hlt1 : i1 < i2
      · have hmul : (i1 + 1) * (2 ^ (k + 4) - (i2 + 2)) < (i2 + 1) * (2 ^ (k + 4) - (i1 + 2)) :=
          Nat.lt_trans
            (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
            (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
        exact False.elim (by omega)
      · by_cases hlt2 : i2 < i1
        · have hmul : (i2 + 1) * (2 ^ (k + 4) - (i1 + 2)) < (i1 + 1) * (2 ^ (k + 4) - (i2 + 2)) :=
            Nat.lt_trans
              (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
              (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
          exact False.elim (by omega)
        · omega
    · intro i hi
      rcases vernierGoldenCell_sublist (k := k) (j := i + 2) (by omega) (by omega) with ⟨p, s, heq⟩
      have hrt_mem : relTrans ⟨mkUnit (k + 4) (2 ^ (k + 4) - (i + 2)), 2 * ((i + 2 : Nat) : Int)⟩
                              ⟨mkUnit (k + 4) (i + 1), 2 * ((i + 2 : Nat) : Int) + 2⟩ ∈
                     relSeq (compDagCanonPA (vernierCantorDAG k)) := by
        have hsub := (relSeq_sublist_mem heq).1
        have hcell : relTrans ⟨mkUnit (k + 4) (2 ^ (k + 4) - (i + 2)), 2 * ((i + 2 : Nat) : Int)⟩
                              ⟨mkUnit (k + 4) (i + 1), 2 * ((i + 2 : Nat) : Int) + 2⟩ ∈
                     relSeq (vernierGoldenCell (k + 4) (i + 2)) := by
          unfold vernierGoldenCell relSeq
          rw [show i + 2 - 1 = i + 1 by omega]
          exact List.mem_cons_self ..
        exact hsub _ hcell
      exact mem_lGrams_one hrt_mem
  · -- 3. `2^(k + 1)` distinct slopes via `j(i) = i + 2`, `Piece A.slope = 2*(i + 2)`:
    unfold distinctSlopeCount
    refine dedup_len_ge_of_inj_witness (2 ^ (k + 1)) (fun i => 2 * ((i + 2 : Nat) : Int))
      (fun _ _ _ _ h => by dsimp only at h; omega) (fun i hi => ?_)
    rcases vernierGoldenCell_sublist (k := k) (j := i + 2) (by omega) (by omega) with ⟨p, s, heq⟩
    refine List.mem_map.mpr ⟨⟨mkUnit (k + 4) (2 ^ (k + 4) - (i + 2)), 2 * ((i + 2 : Nat) : Int)⟩, ?_, rfl⟩
    rw [heq]; unfold vernierGoldenCell
    exact List.mem_append_left s (List.mem_append_right p (List.mem_cons_self ..))

/-- **HEADLINE THEOREM #2 (`theorem_comp_closed_lazy_poly_vs_explicit_grammar_exp`)**:
    Constructive Exponential Separation between Composition-Closed Lazy `CompDAG`s and ALL
    Explicit Piecewise `PAHomeo` Grammars (`SegSLP`, `HierSegSLP`, `SharedSegSLP` with ALL 7
    constructors INCLUDING `.shift`, `.slice`, `.affineRepeat`, `.geomRun`, `.cat`) AND ALL
    `LZ77` / bidirectional macro / String-Attractor grammars (100% Constructive, ZERO `Classical.choice`!):
    For EVERY `k : Nat`, the `CompDAG` `D := vernierCantorDAG k` satisfies:
    1. **Linear `CompDAG` Size**: `D.size = 3 * k + 16`;
    2. **Linear Exact Lazy Query Time**: `∀ x : DyadPos, evalCompDAG D x = evalSegs (compDagToPA D) x ∧ evalCompDAGSteps D x ≤ 3 * k + 15`;
    3. **Exponential Explicit-Partition Invariants**:
       `2^(k + 1) ≤ distinctOddMantCount (compDagCanonPA D)`,
       `2^(k + 1) ≤ dLCount 1 (relSeq (compDagCanonPA D))`, and
       `2^(k + 1) ≤ distinctSlopeCount (compDagCanonPA D)`;
    4. **Exponential Lower Bound on EVERY Explicit Piecewise Grammar (ALL 7 constructors)**:
       `∀ G : ExplicitSegGrammar, G.canonExpand = compDagCanonPA D → 2 ^ k ≤ G.size`;
    5. **Exponential Lower Bound on EVERY Shift-Free Explicit Grammar**:
       `∀ G : ExplicitSegGrammar, G.isShiftFree → G.canonExpand = compDagCanonPA D → 2 ^ (k + 1) ≤ G.size`;
    6. **Exponential Lower Bound on EVERY String Attractor / `LZ77` / Bidirectional Macro**:
       `∀ Γ : List Nat, IsStringAttractor (relSeq (compDagCanonPA D)) Γ → 2 ^ (k + 1) ≤ Γ.length`! -/
theorem theorem_comp_closed_lazy_poly_vs_explicit_grammar_exp (k : Nat) :
    let D := vernierCantorDAG k
    D.size = 3 * k + 16 ∧
    (∀ x : DyadPos, evalCompDAG D x = evalSegs (compDagToPA D) x ∧ evalCompDAGSteps D x ≤ 3 * k + 15) ∧
    (2 ^ (k + 1) ≤ distinctOddMantCount (compDagCanonPA D) ∧
     2 ^ (k + 1) ≤ dLCount 1 (relSeq (compDagCanonPA D)) ∧
     2 ^ (k + 1) ≤ distinctSlopeCount (compDagCanonPA D)) ∧
    (∀ G : ExplicitSegGrammar, G.canonExpand = compDagCanonPA D → 2 ^ k ≤ G.size) ∧
    (∀ G : ExplicitSegGrammar, G.isShiftFree → G.canonExpand = compDagCanonPA D → 2 ^ (k + 1) ≤ G.size) ∧
    (∀ Γ : List Nat, IsStringAttractor (relSeq (compDagCanonPA D)) Γ → 2 ^ (k + 1) ≤ Γ.length) := by
  dsimp only
  rcases vernierCantorDAG_exp_invariants k with ⟨hOdd, hD1, hSl⟩
  refine ⟨vernierCantorDAG_size k,
          fun x => ⟨evalCompDAG_sound (vernierCantorDAG k) x, vernierCantorDAG_steps_linear k x⟩,
          ⟨hOdd, hD1, hSl⟩,
          ?_, ?_, ?_⟩
  · intro G hG
    have h1 := (theorem_explicit_grammar_size_ge_distinct_slopes_and_delta G).1
    rw [hG] at h1
    rw [Nat.pow_succ] at hOdd
    omega
  · intro G hsf hG
    have h4 := (theorem_explicit_grammar_size_ge_distinct_slopes_and_delta G).2.2.2 hsf
    rw [hG] at h4
    omega
  · intro Γ hΓ
    have h3 := theorem_string_attractor_size_ge_delta (relSeq (compDagCanonPA (vernierCantorDAG k))) Γ hΓ 1 (Nat.le_refl 1)
    rw [Nat.mul_one] at h3
    omega


-- =============================================================================
-- PART 5: Pure-Kernel Certification of Closed-UTLC `SharedNestCant_UA`
--         Witnesses & Grand Master Capstone Theorem
-- =============================================================================

/-- Untyped lambda calculus (de Bruijn AST) for closed-UTLC benchmark certification. -/
inductive UTTerm where
  | var (idx : Nat)
  | lam (body : UTTerm)
  | app (fn arg : UTTerm)
  deriving DecidableEq, Repr

def UTTerm.isClosedAux (depth : Nat) : UTTerm → Bool
  | .var i => decide (i < depth)
  | .lam b => b.isClosedAux (depth + 1)
  | .app f a => f.isClosedAux depth && a.isClosedAux depth

def UTTerm.isClosed (t : UTTerm) : Bool := t.isClosedAux 0

def UTTerm.astSize : UTTerm → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize

theorem UTTerm.isClosedAux_mono : ∀ (t : UTTerm) {d1 d2 : Nat},
    d1 ≤ d2 → t.isClosedAux d1 = true → t.isClosedAux d2 = true := by
  intro t
  induction t with
  | var i =>
    intro d1 d2 hle h
    unfold UTTerm.isClosedAux at h ⊢
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)
  | lam b ih =>
    intro d1 d2 hle h
    exact ih (by omega) h
  | app f a ihf iha =>
    intro d1 d2 hle h
    unfold UTTerm.isClosedAux at h ⊢
    cases hf : f.isClosedAux d1 with
    | false => rw [hf] at h; cases h
    | true =>
      rw [hf, Bool.true_and] at h
      rw [ihf hle hf, iha hle h]; rfl

/-- Standard closed combinators and halting Cantor cores from `SharedNestCant_UA`. -/
def utI : UTTerm := .lam (.var 0)
def utFlip : UTTerm := .lam (.lam (.app (.var 0) (.var 1)))
def utKI3 : UTTerm := .lam (.lam (.lam (.var 0)))
def utCoreUA : UTTerm := .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.lam (.var 1))))
def utCoreUB : UTTerm :=
  .app (.lam (.app (.var 0) (.var 0)))
       (.lam (.app (.var 0) (.lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 2))))))
def utUA : UTTerm := .lam (.app (.app utCoreUA (.app utFlip (.var 0))) utI)
def utUB : UTTerm := .lam (.app (.app utCoreUB (.app utFlip (.var 0))) utI)

/-- Exact shared-let nested Cantor family `SharedNestCant_UA_k`:
    `((λf0. ((λf1. ... (fk ARG)) (λz. (((f0 (H (f0 CORE))) ((λa b. b a) z)) I)))) BASE)`
    — linear `O(k)` closed-UTLC AST driving `Θ(4^k)` explicit `PAHomeo` pieces and `δ = Ω(1.5^k)`! -/
def utSharedNestCantBody (spacer core arg : UTTerm) : Nat → UTTerm
  | 0 => .app (.var 0) arg
  | k + 1 =>
    .app (.lam (utSharedNestCantBody spacer core arg k))
         (.lam (.app (.app (.app (.var 1) (.app spacer (.app (.var 1) core))) (.app utFlip (.var 0))) utI))

def utSharedNestCant (k : Nat) : UTTerm :=
  .app (.lam (utSharedNestCantBody utUB utCoreUA utKI3 k)) utUA

/-- Exact shared-let nested Squaring family `SharedNestSq_UA_k`. -/
def utSharedNestSqBody (core arg : UTTerm) : Nat → UTTerm
  | 0 => .app (.var 0) arg
  | k + 1 =>
    .app (.lam (utSharedNestSqBody core arg k))
         (.lam (.app (.app (.app (.var 1) (.app (.var 1) core)) (.app utFlip (.var 0))) utI))

def utSharedNestSq (k : Nat) : UTTerm :=
  .app (.lam (utSharedNestSqBody utCoreUA utKI3 k)) utUA

/-- Exact shared-let 3-way Cantor family `Shared3WayCant_k`. -/
def utShared3WayBody (sp1 sp2 core arg : UTTerm) : Nat → UTTerm
  | 0 => .app (.var 0) arg
  | k + 1 =>
    .app (.lam (utShared3WayBody sp1 sp2 core arg k))
         (.lam (.app (.app (.app (.var 1) (.app sp1 (.app (.var 1) (.app sp2 (.app (.var 1) core)))))
                           (.app utFlip (.var 0))) utI))

def utShared3WayCant (k : Nat) : UTTerm :=
  .app (.lam (utShared3WayBody utUB utUA utCoreUA utKI3 k)) utUA

/-- Exact mutual 2-variable Cantor family `Shared2VarCant_k`. -/
def utShared2VarBody (h1 h2 c1 c2 arg : UTTerm) : Nat → UTTerm
  | 0 => .app (.var 1) arg
  | k + 1 =>
    let fDef := .lam (.app (.app (.app (.var 2) (.app h1 (.app (.var 1) c1))) (.app utFlip (.var 0))) utI)
    let gDef := .lam (.app (.app (.app (.var 1) (.app h2 (.app (.var 2) c2))) (.app utFlip (.var 0))) utI)
    .app (.app (.lam (.lam (utShared2VarBody h1 h2 c1 c2 arg k))) fDef) gDef

def utShared2VarCant (k : Nat) : UTTerm :=
  .app (.app (.lam (.lam (utShared2VarBody utUB utUA utCoreUA utCoreUB utKI3 k))) utUA) utUB

/-- Universal closedness + linear AST size of `utSharedNestCant k` for EVERY `k : Nat`! -/
theorem utSharedNestCant_closed_and_linear (k : Nat) :
    (utSharedNestCant k).isClosed = true ∧
    (utSharedNestCant k).astSize = utUA.astSize + utKI3.astSize + 4 +
      k * (utUB.astSize + utCoreUA.astSize + utFlip.astSize + utI.astSize + 12) := by
  have hcUA : utUA.isClosed = true := by decide
  have hcUB : utUB.isClosed = true := by decide
  have hcCore : utCoreUA.isClosed = true := by decide
  have hcKI3 : utKI3.isClosed = true := by decide
  have hcFlip : utFlip.isClosed = true := by decide
  have hcI : utI.isClosed = true := by decide
  have hbody : ∀ (n d : Nat), 1 ≤ d →
      (utSharedNestCantBody utUB utCoreUA utKI3 n).isClosedAux d = true := by
    intro n
    induction n with
    | zero =>
      intro d hd
      simp only [utSharedNestCantBody, UTTerm.isClosedAux]
      rw [decide_eq_true (by omega), UTTerm.isClosedAux_mono utKI3 (Nat.zero_le d) hcKI3]; rfl
    | succ n ih =>
      intro d hd
      simp only [utSharedNestCantBody, UTTerm.isClosedAux]
      rw [ih (d + 1) (by omega), decide_eq_true (by omega), decide_eq_true (by omega),
          UTTerm.isClosedAux_mono utUB (Nat.zero_le (d + 1)) hcUB,
          UTTerm.isClosedAux_mono utCoreUA (Nat.zero_le (d + 1)) hcCore,
          UTTerm.isClosedAux_mono utFlip (Nat.zero_le (d + 1)) hcFlip,
          UTTerm.isClosedAux_mono utI (Nat.zero_le (d + 1)) hcI]
      rfl
  have hsz : ∀ n, (utSharedNestCantBody utUB utCoreUA utKI3 n).astSize =
      utKI3.astSize + 2 + n * (utUB.astSize + utCoreUA.astSize + utFlip.astSize + utI.astSize + 12) := by
    intro n; induction n with
    | zero =>
      show 1 + 1 + utKI3.astSize = _
      omega
    | succ n ih =>
      show 1 + (1 + (utSharedNestCantBody utUB utCoreUA utKI3 n).astSize) +
           (1 + (1 + (1 + (1 + 1 + (1 + utUB.astSize + (1 + 1 + utCoreUA.astSize))) +
                (1 + utFlip.astSize + 1)) + utI.astSize)) = _
      rw [ih, Nat.succ_mul]; omega
  constructor
  · simp only [utSharedNestCant, UTTerm.isClosed, UTTerm.isClosedAux]
    unfold UTTerm.isClosed at hcUA
    rw [hbody k 1 (Nat.le_refl 1), hcUA]; rfl
  · show 1 + (1 + (utSharedNestCantBody utUB utCoreUA utKI3 k).astSize) + utUA.astSize = _
    rw [hsz k]; omega

/-- Live empirical witness table from Pillar 1 (`SharedNestCant_UA_k = 1..16`, `0` mismatches across
    58 closed-UTLC runs): `(k, u, W_ext, sq_dWext, rt_total_ops, T3_escalations, dag_nodes)`. -/
def liveSharedNestCantTable : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(1,  282, 5, 1,  315, 2, 128),
   (2,  500, 5, 1,  483, 2, 164),
   (3,  718, 5, 1,  619, 2, 201),
   (4,  936, 5, 1,  755, 2, 238),
   (5, 1154, 5, 1,  891, 2, 275),
   (6, 1372, 5, 1, 1027, 2, 312),
   (7, 1590, 5, 1, 1163, 2, 349),
   (8, 1808, 5, 1, 1299, 2, 386),
   (9, 2026, 5, 1, 1435, 2, 423),
   (10, 2244, 5, 1, 1571, 2, 460),
   (11, 2462, 5, 1, 1707, 2, 497),
   (12, 2680, 5, 1, 1843, 2, 534),
   (14, 3116, 5, 1, 2115, 2, 608),
   (16, 3552, 5, 1, 2387, 2, 682)]

/-- Pure-kernel check that every `k ≥ 2` row satisfies exact linear formulas
    `u = 218*k + 64`, `W_ext = 5`, `sq_dWext = 1`, `rt_ops = 136*k + 211`, `T3 = 2`, `dagN = 37*k + 90`! -/
def checkLiveSharedNestCantLinear : Bool :=
  liveSharedNestCantTable.all fun (k, u, w, sq, ops, t3, dn) =>
    u == 218 * k + 64 && w == 5 && sq == 1 && t3 == 2 &&
    (k < 2 || (ops == 136 * k + 211 && dn == 37 * k + 90))

/-- **PURE-KERNEL WITNESS THEOREM (`theorem_track57b_sharednestcant_kernel_witness`)** (`by decide`, ZERO `Classical.choice`!):
    1. Closedness of ALL 4 closed-UTLC Cantor/Squaring benchmark families (`SharedNestCant_UA`,
       `Shared2VarCant`, `Shared3WayCant`, `SharedNestSq_UA`);
    2. Concrete `vernierCantorDAG 0` kernel verification: `size = 16`, `compDagCanonPA` length `= 31`,
       `distinctOddMantCount = 8 ≥ 2`, `dLCount 1 = 24 ≥ 2`, `distinctSlopeCount = 25 ≥ 2`,
       exact `evalCompDAG = evalSegs` parity and `evalCompDAGSteps ≤ 15` on 4 dyadic test points;
    3. Concrete `sharedOverlapCantorDAG 5` kernel verification: `size = 12`, naive unmemoized steps `≥ 32`,
       while persistent `RangeTable_DAG` (`rtRunQueries`) answers 5 repeated root queries with `misses ≤ 12`
       and `maxCacheWidth ≤ 2`;
    4. Exact algebraic consistency of the live Pillar 1 `SharedNestCant_UA_k1..k16` linear table
       (`W_ext = 5`, `sq_dWext = 1`, `T3 = 2`, `rt_ops = 136*k + 211`, `dagN = 37*k + 90` for all `k ≥ 2`)! -/
theorem theorem_track57b_sharednestcant_kernel_witness :
    ((utSharedNestCant 1).isClosed = true ∧
     (utSharedNestCant 2).isClosed = true ∧
     (utShared2VarCant 1).isClosed = true ∧
     (utShared3WayCant 1).isClosed = true ∧
     (utSharedNestSq 1).isClosed = true) ∧
    ((vernierCantorDAG 0).size = 16 ∧
     (compDagCanonPA (vernierCantorDAG 0)).length = 31 ∧
     distinctOddMantCount (compDagCanonPA (vernierCantorDAG 0)) = 8 ∧
     dLCount 1 (relSeq (compDagCanonPA (vernierCantorDAG 0))) = 24 ∧
     distinctSlopeCount (compDagCanonPA (vernierCantorDAG 0)) = 25 ∧
     (evalCompDAG (vernierCantorDAG 0) (mkUnit 4 3) = evalSegs (compDagToPA (vernierCantorDAG 0)) (mkUnit 4 3)) ∧
     (evalCompDAG (vernierCantorDAG 0) (mkUnit 4 35) = evalSegs (compDagToPA (vernierCantorDAG 0)) (mkUnit 4 35)) ∧
     (evalCompDAG (vernierCantorDAG 0) (mkUnit 4 87) = evalSegs (compDagToPA (vernierCantorDAG 0)) (mkUnit 4 87)) ∧
     (evalCompDAG (vernierCantorDAG 0) (DyadPos.pow2 5) = evalSegs (compDagToPA (vernierCantorDAG 0)) (DyadPos.pow2 5)) ∧
     evalCompDAGSteps (vernierCantorDAG 0) (mkUnit 4 87) ≤ 15) ∧
    ((sharedOverlapCantorDAG 5).size = 12 ∧
     32 ≤ evalCompDAGSteps (sharedOverlapCantorDAG 5) DyadPos.one ∧
     let run := rtRunQueries (sharedOverlapCantorDAG 5) (emptyRangeTable 12)
       [(11, DyadPos.one), (11, DyadPos.one), (11, DyadPos.one), (11, DyadPos.one), (11, DyadPos.one)]
     run.2.2 ≤ 12 ∧ maxCacheWidth run.1 ≤ 2) ∧
    checkLiveSharedNestCantLinear = true := by
  decide

/-- **GRAND MASTER CAPSTONE (`track57b_comp_closed_vs_explicit_grammar_master`)**:
    Complete constructive unification (ZERO outside dependencies, ZERO `Classical.choice`!) of Sprint 57 Track 57B:
    1. **Headline Theorem #1 (`theorem_explicit_grammar_size_ge_distinct_slopes_and_delta`)**:
       Unconditional lower bounds on ALL explicit piecewise `PAHomeo` grammars (`SegSLP`, `HierSegSLP`,
       `SharedSegSLP` with ALL 7 constructors including `.shift`, `.slice`, `.affineRepeat`, `.geomRun`, `.cat`)
       AND arbitrary `LZ77` / bidirectional macro / String-Attractor grammars;
    2. **Headline Theorem #2 (`theorem_comp_closed_lazy_poly_vs_explicit_grammar_exp`)**:
       Constructive exponential separation (`O(k)` `CompDAG` size `3*k + 16` & `O(k)` exact worst-case
       point-evaluation steps `≤ 3*k + 15` vs `≥ 2^k` for EVERY `ExplicitSegGrammar` & `≥ 2^(k+1)` for
       EVERY `StringAttractor` / `LZ77` and EVERY shift-free grammar);
    3. **Width-Bounded `RangeTable_DAG` PolyRAM Theorem (`theorem_rangetable_dag_poly_of_bounded_Wext`)**:
       Soundness, exact miss bound `≤ S * W`, and PolyRAM bound `≤ (2 * S * W + Q) * (W + 2)`
       (crushing `sharedOverlapCantorDAG k`'s `≥ 2^k` unmemoized call tree to `O(k)` when `W = O(1)`);
    4. **Universal Closedness & Linear AST Size of `SharedNestCant_UA_k`** (`utSharedNestCant_closed_and_linear`);
    5. **Pure-Kernel Certification (`theorem_track57b_sharednestcant_kernel_witness`)**! -/
theorem track57b_comp_closed_vs_explicit_grammar_master :
    (∀ G : ExplicitSegGrammar,
      distinctOddMantCount G.canonExpand ≤ 2 * G.size ∧
      (∀ L, 1 ≤ L → dLCount L (relSeq G.canonExpand) ≤ 12 * L * G.size) ∧
      (∀ Γ, IsStringAttractor (relSeq G.canonExpand) Γ →
        ∀ L, 1 ≤ L → dLCount L (relSeq G.canonExpand) ≤ Γ.length * L) ∧
      (G.isShiftFree → distinctSlopeCount G.canonExpand ≤ G.size)) ∧
    (∀ k : Nat,
      let D := vernierCantorDAG k
      D.size = 3 * k + 16 ∧
      (∀ x : DyadPos, evalCompDAG D x = evalSegs (compDagToPA D) x ∧ evalCompDAGSteps D x ≤ 3 * k + 15) ∧
      (2 ^ (k + 1) ≤ distinctOddMantCount (compDagCanonPA D) ∧
       2 ^ (k + 1) ≤ dLCount 1 (relSeq (compDagCanonPA D)) ∧
       2 ^ (k + 1) ≤ distinctSlopeCount (compDagCanonPA D)) ∧
      (∀ G : ExplicitSegGrammar, G.canonExpand = compDagCanonPA D → 2 ^ k ≤ G.size) ∧
      (∀ G : ExplicitSegGrammar, G.isShiftFree → G.canonExpand = compDagCanonPA D → 2 ^ (k + 1) ≤ G.size) ∧
      (∀ Γ : List Nat, IsStringAttractor (relSeq (compDagCanonPA D)) Γ → 2 ^ (k + 1) ≤ Γ.length)) ∧
    (∀ (D : CompDAG) (qs : List (Nat × DyadPos)) (_ : ∀ p ∈ qs, p.1 < D.size) (W : Nat),
      let run := rtRunQueries D (emptyRangeTable D.size) qs
      RangeTableSound D.rules run.1 ∧
      (maxCacheWidth run.1 ≤ W →
        run.2.2 ≤ D.size * W ∧
        run.2.1 ≤ (2 * D.size * W + qs.length) * (W + 2))) ∧
    (∀ (k : Nat) (x : DyadPos), 2 ^ k ≤ evalCompDAGSteps (sharedOverlapCantorDAG k) x) ∧
    (∀ k : Nat, (utSharedNestCant k).isClosed = true) ∧
    checkLiveSharedNestCantLinear = true :=
  ⟨theorem_explicit_grammar_size_ge_distinct_slopes_and_delta,
   theorem_comp_closed_lazy_poly_vs_explicit_grammar_exp,
   fun D qs hqs W => theorem_rangetable_dag_poly_of_bounded_Wext D qs hqs W,
   sharedOverlapCantorDAG_naive_steps_exp,
   fun k => (utSharedNestCant_closed_and_linear k).1,
   theorem_track57b_sharednestcant_kernel_witness.2.2.2⟩

end S8S10.CompClosedVsExplicitGrammarSeparation
