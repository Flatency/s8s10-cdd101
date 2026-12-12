import PatriciaBitAltRank

/-!
# Compressed-Trie Branch-Skeleton Alternation Ceiling & Copy-Index Parametricity
# (`BranchSkeletonF2Bound.lean` — Module 11: Sprint 16D Theorems F2 & F4)

Self-contained, `Init`-only, zero-`sorry`, zero-custom-axiom Lean 4.24.0 formalization of
Sprint 16D's **Theorem F2** (Strictly Stronger Branch-Skeleton Alternation Ceiling) and
**Theorem F4** (Copy-Index Unread-Tail Bijection Equivariance & Zero-`dup_comm` Collapse),
building directly on Module 8 (`S8S10.PatriciaBitAltRank`):

1. **Branch-Skeleton Extraction (`skeleton` & `skeletonLeaves`):**
   - Contracts every non-branching compressed edge label `e_slp` to `[]`, preserving
     `branchRank`, `leafCount`, and `trieDepth` verbatim.
   - `skeletonLeaves t` records ONLY the root-to-leaf binary branching decision bits
     (`false` for left child, `true` for right child), matching `(skeleton t).leaves`.
   - Every skeleton leaf `β(ℓ)` is a subsequence (`Subseq`) of its corresponding raw leaf
     `pop(ℓ)`, and `bitAlt` is monotone under subsequences (`bitAltFrom_subseq`, `bitAlt_subseq`).
2. **Theorem F2 (Strictly Stronger Branch-Skeleton Alternation Ceiling):**
   - Exact computable `f2Bound (t : PatTrie) : Nat` and raw `e2Bound (t : PatTrie) : Nat`.
   - **Soundness (`theorem_F2_le_branchRank`):** `t.branchRank ≤ f2Bound t` for EVERY `PatTrie`
     (including arbitrary non-empty root compressed edges `e_slp`).
   - **Strict Dominance over Theorem E2 (`theorem_F2_le_E2`):** `f2Bound t ≤ e2Bound t` for
     EVERY `PatTrie`, giving the full chain `t.branchRank ≤ f2Bound t ≤ e2Bound t`.
   - **Exact Tightness Witness (`f2TightTrie`, `theorem_F2_tight`):** For EVERY `(a0, a1) : Nat × Nat`
     (and any root edge `e`), constructs a `PatTrie` attaining exact `A0_skel = a0`, `A1_skel = a1`,
     and `branchRank = f2Bound = max a0 a1 + (if a0 = a1 then 1 else 0)`.
   - **Arbitrary-Factor Separation Witness (`gapWitness N`, `theorem_F2_unbounded_gap`):**
     Models Sprint 16D's `evo16_10_SW0G0G0` refutation: for EVERY `N : Nat`, constructs a
     3-leaf `PatTrie` with periodic compressed edge `(01)^(N+1)` whose raw `e2Bound ≥ 2 * N + 2 ≥ N`,
     while `branchRank = 1` AND `f2Bound = 1` EXACT — proving `f2Bound` sharpens `e2Bound` by
     an unbounded factor!
3. **Theorem F4 (Copy-Index Unread-Tail Bijection Equivariance & Zero-`dc` Collapse):**
   - Payload-bearing compressed Patricia trie `EvalPatTrie` with exact prefix-matching
     evaluation semantics `evalPatTrie : EvalPatTrie → List Bool → Option (Nat × List Bool)`
     and forgetful projection `toPatTrie : EvalPatTrie → PatTrie`.
   - **Exact Leaf Characterization (`evalPatTrie_leaf_exact`, `evalPatTrie_some_iff`).**
   - **Theorem F4 (`theorem_F4_unread_tail_equivariance` & `theorem_F4_bijection_equivariance`):**
     For EVERY function (and in particular every bijection `π : Bijection (List Bool)`),
     whenever `evalPatTrie t (pop ++ w) = some (s_out, push ++ w)` via leaf `(pop, s_out, push)`,
     we have `evalPatTrie t (pop ++ π w) = some (s_out, push ++ π w)`.
   - **Theorem F1b Divergence Necessity (`theorem_F1b_divergence_necessary`)** and
     **Zero-`dc` Collapse Corollary (`theorem_F4_zero_dc_collapse`, `theorem_F4_single_leaf_collapse`)**:
     when all queries hit a single leaf (no upstream divergence witness, e.g. `dc = 0`),
     `branchRank = 0` AND `f2Bound = 0`.
-/

namespace S8S10.BranchSkeletonF2Bound

open S8S10.PatriciaBitAltRank

/-! ## 1. Subsequences & Bit-Alternation Monotonicity -/

/-- Standard subsequence relation on bitstrings: `Subseq u v` means `u` is obtained
    from `v` by deleting zero or more bits. -/
inductive Subseq : List Bool → List Bool → Prop where
  | nil : Subseq [] []
  | skip (b : Bool) {u v : List Bool} (h : Subseq u v) : Subseq u (b :: v)
  | cons (b : Bool) {u v : List Bool} (h : Subseq u v) : Subseq (b :: u) (b :: v)

theorem Subseq.refl (u : List Bool) : Subseq u u := by
  induction u with
  | nil => exact .nil
  | cons b rest ih => exact .cons b ih

theorem Subseq.nil_left (v : List Bool) : Subseq [] v := by
  induction v with
  | nil => exact .nil
  | cons b rest ih => exact .skip b ih

theorem Subseq.append_left (e : List Bool) {u v : List Bool} (h : Subseq u v) :
    Subseq u (e ++ v) := by
  induction e with
  | nil => exact h
  | cons b rest ih => exact .skip b ih

/-- Triangle inequality for boolean inequality indicators:
    `[a ≠ c] ≤ [a ≠ b] + [b ≠ c]`. -/
theorem bne_indicator_triangle (a b c : Bool) :
    (if a != c then 1 else 0) ≤ (if a != b then 1 else 0) + (if b != c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Changing the preceding bit `prev` to `b` can increase `bitAltFrom` by at most `[prev ≠ b]`. -/
theorem bitAltFrom_change_prev (prev b : Bool) (u : List Bool) :
    bitAltFrom prev u ≤ (if prev != b then 1 else 0) + bitAltFrom b u := by
  cases u with
  | nil => simp [bitAltFrom]
  | cons c rest =>
    simp only [bitAltFrom]
    have htri := bne_indicator_triangle prev b c
    omega

/-- **Subsequence Monotonicity of `bitAltFrom`:**
    Deleting bits from a word can never increase `bitAltFrom prev`. -/
theorem bitAltFrom_subseq (prev : Bool) {u v : List Bool} (h : Subseq u v) :
    bitAltFrom prev u ≤ bitAltFrom prev v := by
  induction h generalizing prev with
  | nil => exact Nat.le_refl 0
  | @skip b u' _ _ ih =>
    simp only [bitAltFrom]
    have hch := bitAltFrom_change_prev prev b u'
    have hih := ih b
    omega
  | cons b _ ih =>
    simp only [bitAltFrom]
    have hih := ih b
    omega

/-- Adding a prefix bit can never decrease `bitAlt`. -/
theorem bitAlt_le_bitAltFrom (prev : Bool) (u : List Bool) :
    bitAlt u ≤ bitAltFrom prev u := by
  cases u with
  | nil => simp [bitAlt, bitAltFrom]
  | cons b rest =>
    rw [bitAlt_cons]
    simp only [bitAltFrom]
    omega

/-- **Subsequence Monotonicity of `bitAlt`:**
    For any subsequence `u` of `v`, `bitAlt u ≤ bitAlt v`. -/
theorem bitAlt_subseq {u v : List Bool} (h : Subseq u v) :
    bitAlt u ≤ bitAlt v := by
  induction h with
  | nil => exact Nat.le_refl 0
  | skip b hsub ih =>
    rw [bitAlt_cons]
    exact Nat.le_trans (bitAlt_le_bitAltFrom b _) (bitAltFrom_subseq b hsub)
  | cons b hsub _ =>
    rw [bitAlt_cons, bitAlt_cons]
    exact bitAltFrom_subseq b hsub

/-! ## 2. Branch-Skeleton Extraction on `PatTrie` -/

/-- Contract every non-branching compressed edge `e_slp` to `[]`, yielding the
    pure branch-skeleton binary tree of `t`. -/
def skeleton : PatTrie → PatTrie
  | .leaf _ => .leaf []
  | .branch _ l r => .branch [] (skeleton l) (skeleton r)

/-- Branch-skeleton leaves `β(ℓ)`: records ONLY the root-to-leaf binary branching
    decision bits (`false` for left branch, `true` for right branch), contracting every
    compressed edge label `e_slp` to empty. -/
def skeletonLeaves : PatTrie → List (List Bool)
  | .leaf _ => [[]]
  | .branch _ l r =>
    (skeletonLeaves l).map (false :: ·) ++
    (skeletonLeaves r).map (true :: ·)

theorem skeletonLeaves_eq_skeleton_leaves (t : PatTrie) :
    skeletonLeaves t = (skeleton t).leaves := by
  induction t with
  | leaf _ => rfl
  | branch _ l r ihl ihr =>
    simp [skeletonLeaves, skeleton, PatTrie.leaves, ihl, ihr]

@[simp] theorem skeleton_idempotent (t : PatTrie) :
    skeleton (skeleton t) = skeleton t := by
  induction t with
  | leaf _ => rfl
  | branch _ l r ihl ihr => simp [skeleton, ihl, ihr]

/-- **Topology Invariance:** Contracting compressed edges preserves `branchRank`,
    `leafCount`, and `trieDepth` verbatim. -/
@[simp] theorem skeleton_branchRank (t : PatTrie) :
    (skeleton t).branchRank = t.branchRank := by
  induction t with
  | leaf _ => rfl
  | branch _ l r ihl ihr => simp [skeleton, PatTrie.branchRank, ihl, ihr]

@[simp] theorem skeleton_leafCount (t : PatTrie) :
    (skeleton t).leafCount = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | branch _ l r ihl ihr => simp [skeleton, PatTrie.leafCount, ihl, ihr]

@[simp] theorem skeleton_trieDepth (t : PatTrie) :
    (skeleton t).trieDepth = t.trieDepth := by
  induction t with
  | leaf _ => rfl
  | branch _ l r ihl ihr => simp [skeleton, PatTrie.trieDepth, ihl, ihr]

theorem skeletonLeaves_length (t : PatTrie) :
    (skeletonLeaves t).length = t.leafCount := by
  rw [skeletonLeaves_eq_skeleton_leaves, PatTrie.leaves_length, skeleton_leafCount]

/-- Every skeleton leaf `w_s ∈ skeletonLeaves t` is a subsequence of some raw leaf `w ∈ t.leaves`. -/
theorem skeletonLeaves_subseq_raw (t : PatTrie) :
    ∀ w_s ∈ skeletonLeaves t, ∃ w ∈ t.leaves, Subseq w_s w := by
  induction t with
  | leaf e =>
    intro w_s hw
    simp only [skeletonLeaves, List.mem_singleton] at hw
    subst hw
    exact ⟨e, by simp [PatTrie.leaves], Subseq.nil_left e⟩
  | branch e l r ihl ihr =>
    intro w_s hw
    simp only [skeletonLeaves, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u_s, hu_s, rfl⟩ | ⟨u_s, hu_s, rfl⟩
    · rcases ihl u_s hu_s with ⟨u, hu, hsub⟩
      refine ⟨e ++ false :: u, ?_, Subseq.append_left e (Subseq.cons false hsub)⟩
      simp only [PatTrie.leaves, List.mem_append, List.mem_map]
      exact Or.inl ⟨u, hu, rfl⟩
    · rcases ihr u_s hu_s with ⟨u, hu, hsub⟩
      refine ⟨e ++ true :: u, ?_, Subseq.append_left e (Subseq.cons true hsub)⟩
      simp only [PatTrie.leaves, List.mem_append, List.mem_map]
      exact Or.inr ⟨u, hu, rfl⟩

/-- Contracting compressed edges can never increase `maxAltFrom prev`. -/
theorem skeleton_maxAltFrom_le (t : PatTrie) (prev : Bool) :
    (skeleton t).maxAltFrom prev ≤ t.maxAltFrom prev := by
  apply ((skeleton t).maxAltFrom_le_iff prev (t.maxAltFrom prev)).mpr
  intro w_s hw_s
  rw [← skeletonLeaves_eq_skeleton_leaves] at hw_s
  rcases skeletonLeaves_subseq_raw t w_s hw_s with ⟨w, hw, hsub⟩
  have hle_raw : bitAltFrom prev w ≤ t.maxAltFrom prev :=
    (t.maxAltFrom_le_iff prev (t.maxAltFrom prev)).mp (Nat.le_refl _) w hw
  exact Nat.le_trans (bitAltFrom_subseq prev hsub) hle_raw

/-! ## 3. Theorem F2: Strictly Stronger Branch-Skeleton Alternation Ceiling -/

/-- Exact Horton–Strahler / Theorem E2 / Theorem F2 combination operator:
    `combineAlt a0 a1 = max a0 a1 + (if a0 == a1 then 1 else 0)`. -/
def combineAlt (a0 a1 : Nat) : Nat :=
  max a0 a1 + if a0 == a1 then 1 else 0

theorem combineAlt_eq_ite (a0 a1 : Nat) :
    combineAlt a0 a1 = max a0 a1 + if a0 = a1 then 1 else 0 := by
  unfold combineAlt
  by_cases h : a0 = a1 <;> simp [h]

theorem combineAlt_mono {a0 a1 b0 b1 : Nat} (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) :
    combineAlt a0 a1 ≤ combineAlt b0 b1 := by
  rw [combineAlt_eq_ite, combineAlt_eq_ite]
  split <;> split <;> omega

/-- Left branch-skeleton alternation `A0_skel` (max `bitAlt` over `false`-branch skeleton leaves). -/
def skelAlt0 : PatTrie → Nat
  | .leaf _ => 0
  | .branch _ l _ => (skeleton l).maxAltFrom false

/-- Right branch-skeleton alternation `A1_skel` (max `bitAlt` over `true`-branch skeleton leaves). -/
def skelAlt1 : PatTrie → Nat
  | .leaf _ => 0
  | .branch _ _ r => (skeleton r).maxAltFrom true

/-- Exact characterization of `skelAlt0` over all `false`-prefixed `skeletonLeaves`. -/
theorem skelAlt0_le_iff (e : List Bool) (l r : PatTrie) (a : Nat) :
    skelAlt0 (.branch e l r) ≤ a ↔
      ∀ rest, false :: rest ∈ skeletonLeaves (.branch e l r) → bitAlt (false :: rest) ≤ a := by
  simp only [skelAlt0, PatTrie.maxAltFrom_le_iff, ← skeletonLeaves_eq_skeleton_leaves]
  constructor
  · intro h rest hmem
    simp only [skeletonLeaves, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨u, hu, heq⟩ | ⟨u, _, heq⟩
    · injection heq with _ hu'
      subst hu'
      rw [bitAlt_cons]
      exact h u hu
    · injection heq with hfb _
      cases hfb
  · intro h u hu
    have hmem : false :: u ∈ skeletonLeaves (.branch e l r) := by
      simp only [skeletonLeaves, List.mem_append, List.mem_map]
      exact Or.inl ⟨u, hu, rfl⟩
    have ha := h u hmem
    rw [bitAlt_cons] at ha
    exact ha

/-- Exact characterization of `skelAlt1` over all `true`-prefixed `skeletonLeaves`. -/
theorem skelAlt1_le_iff (e : List Bool) (l r : PatTrie) (a : Nat) :
    skelAlt1 (.branch e l r) ≤ a ↔
      ∀ rest, true :: rest ∈ skeletonLeaves (.branch e l r) → bitAlt (true :: rest) ≤ a := by
  simp only [skelAlt1, PatTrie.maxAltFrom_le_iff, ← skeletonLeaves_eq_skeleton_leaves]
  constructor
  · intro h rest hmem
    simp only [skeletonLeaves, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨u, _, heq⟩ | ⟨u, hu, heq⟩
    · injection heq with hfb _
      cases hfb
    · injection heq with _ hu'
      subst hu'
      rw [bitAlt_cons]
      exact h u hu
  · intro h u hu
    have hmem : true :: u ∈ skeletonLeaves (.branch e l r) := by
      simp only [skeletonLeaves, List.mem_append, List.mem_map]
      exact Or.inr ⟨u, hu, rfl⟩
    have ha := h u hmem
    rw [bitAlt_cons] at ha
    exact ha

/-- **Theorem F2 Branch-Skeleton Alternation Bound (`f2Bound`):**
    - `0` for a single-leaf trie (`leaf e`),
    - `max A0_skel A1_skel + (if A0_skel == A1_skel then 1 else 0)` for `branch e l r`. -/
def f2Bound : PatTrie → Nat
  | .leaf _ => 0
  | .branch _ l r => combineAlt ((skeleton l).maxAltFrom false) ((skeleton r).maxAltFrom true)

/-- **Theorem E2 Raw Bit-Alternation Bound (`e2Bound`):**
    - `bitAlt e` for a single-leaf trie (`leaf e`),
    - `combineAlt (l.maxAltFrom false) (r.maxAltFrom true)` when root edge `e = []` (both initial bits),
    - `(branch (b :: e') l r).maxAltFrom b` when root edge `e = b :: e'` (single initial bit `b`). -/
def e2Bound : PatTrie → Nat
  | .leaf e => bitAlt e
  | .branch [] l r => combineAlt (l.maxAltFrom false) (r.maxAltFrom true)
  | .branch (b :: e') l r => (PatTrie.branch (b :: e') l r).maxAltFrom b

/-- **Theorem F2 (Part 1 — Unconditional Soundness):**
    For EVERY compressed binary Patricia trie `t` (with arbitrary compressed edges,
    including non-empty root edge `e_slp`),
      `t.branchRank ≤ f2Bound t`. -/
theorem theorem_F2_le_branchRank (t : PatTrie) :
    t.branchRank ≤ f2Bound t := by
  cases t with
  | leaf _ =>
    simp [PatTrie.branchRank, f2Bound]
  | branch e l r =>
    have hl : l.branchRank ≤ (skeleton l).maxAltFrom false := by
      rw [← skeleton_branchRank l]
      exact branchRank_le_maxAltFrom (skeleton l) false
    have hr : r.branchRank ≤ (skeleton r).maxAltFrom true := by
      rw [← skeleton_branchRank r]
      exact branchRank_le_maxAltFrom (skeleton r) true
    simp only [PatTrie.branchRank, f2Bound]
    have hcomb : (if l.branchRank = r.branchRank then l.branchRank + 1 else max l.branchRank r.branchRank) =
        combineAlt l.branchRank r.branchRank := by
      rw [combineAlt_eq_ite]
      split <;> omega
    rw [hcomb]
    exact combineAlt_mono hl hr

/-- **Theorem F2 (Part 2 — Strict Dominance over Theorem E2):**
    For EVERY compressed binary Patricia trie `t`,
      `f2Bound t ≤ e2Bound t`. -/
theorem theorem_F2_le_E2 (t : PatTrie) :
    f2Bound t ≤ e2Bound t := by
  cases t with
  | leaf e =>
    simp [f2Bound, e2Bound]
  | branch e l r =>
    have hl : (skeleton l).maxAltFrom false ≤ l.maxAltFrom false :=
      skeleton_maxAltFrom_le l false
    have hr : (skeleton r).maxAltFrom true ≤ r.maxAltFrom true :=
      skeleton_maxAltFrom_le r true
    cases e with
    | nil =>
      simp only [f2Bound, e2Bound]
      exact combineAlt_mono hl hr
    | cons b e' =>
      simp only [f2Bound, e2Bound, PatTrie.maxAltFrom, bitAltFrom, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add, lastBit]
      rw [combineAlt_eq_ite]
      by_cases hp : lastBit b e' = false
      · simp only [hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          Bool.bne_true, Bool.not_false, Nat.zero_add]
        split <;> omega
      · have hpt : lastBit b e' = true := by cases h : lastBit b e' <;> simp_all
        simp only [hpt, Bool.bne_false, ↓reduceIte, bne_self_eq_false,
          Bool.false_eq_true, Nat.zero_add]
        split <;> omega

/-- **Theorem F2 (Full Sandwich Chain):**
    For EVERY `PatTrie` `t`, `t.branchRank ≤ f2Bound t ≤ e2Bound t`. -/
theorem theorem_F2_chain (t : PatTrie) :
    t.branchRank ≤ f2Bound t ∧ f2Bound t ≤ e2Bound t :=
  ⟨theorem_F2_le_branchRank t, theorem_F2_le_E2 t⟩

/-! ### Constructive Exact Tightness Witness for Theorem F2 (`f2TightTrie`) -/

theorem completeTrie_skeleton (a : Nat) : skeleton (completeTrie a) = completeTrie a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [completeTrie, skeleton, ih]

theorem completeTrie_maxAltFrom (a : Nat) (prev : Bool) :
    (completeTrie a).maxAltFrom prev = a := by
  induction a generalizing prev with
  | zero => simp [completeTrie, PatTrie.maxAltFrom, bitAltFrom]
  | succ a ih =>
    simp only [completeTrie, PatTrie.maxAltFrom, bitAltFrom, lastBit, Nat.zero_add, ih]
    cases prev <;> simp <;> omega

/-- Constructive exact tightness witness for Theorem F2 for EVERY `(a0, a1) : Nat × Nat`
    (with arbitrary root compressed edge `e`, defaulting to `[]`). -/
def f2TightTrie (a0 a1 : Nat) : PatTrie :=
  .branch [] (completeTrie a0) (completeTrie a1)

/-- **Theorem F2 (Part 3 — Exact Constructive Tightness):**
    For EVERY `(a0, a1) : Nat × Nat`, `f2TightTrie a0 a1` attains:
    - exact `skelAlt0 = a0` and `skelAlt1 = a1`,
    - exact `f2Bound = max a0 a1 + (if a0 == a1 then 1 else 0)`,
    - exact `branchRank = f2Bound`! -/
theorem theorem_F2_tight (a0 a1 : Nat) :
    skelAlt0 (f2TightTrie a0 a1) = a0 ∧
    skelAlt1 (f2TightTrie a0 a1) = a1 ∧
    f2Bound (f2TightTrie a0 a1) = combineAlt a0 a1 ∧
    (f2TightTrie a0 a1).branchRank = f2Bound (f2TightTrie a0 a1) := by
  have h0 : (skeleton (completeTrie a0)).maxAltFrom false = a0 := by
    rw [completeTrie_skeleton]; exact completeTrie_maxAltFrom a0 false
  have h1 : (skeleton (completeTrie a1)).maxAltFrom true = a1 := by
    rw [completeTrie_skeleton]; exact completeTrie_maxAltFrom a1 true
  refine ⟨h0, h1, ?_, ?_⟩
  · simp [f2TightTrie, f2Bound, h0, h1]
  · simp only [f2TightTrie, PatTrie.branchRank, f2Bound, h0, h1, completeTrie_branchRank]
    rw [combineAlt_eq_ite]
    split <;> omega

/-! ### Arbitrary-Factor Separation Witness (`evo16_10_SW0G0G0` Theorem!) -/

/-- Periodic alternating bitstring `(01)^n` of length `2 * n`. -/
def rep01 : Nat → List Bool
  | 0 => []
  | n + 1 => false :: true :: rep01 n

theorem bitAltFrom_true_rep01 (n : Nat) :
    bitAltFrom true (rep01 n) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep01, bitAltFrom, Bool.bne_false, ↓reduceIte, Bool.bne_true, Bool.not_false]
    omega

theorem lastBit_true_rep01 (n : Nat) :
    lastBit true (rep01 n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rep01, lastBit, ih]

/-- **Arbitrary-Factor Separation Witness (`gapWitness N` — `evo16_10_SW0G0G0` Family):**
    A 3-leaf compressed Patricia trie whose root compressed edge is the periodic alternating
    word `(01)^(N+1)`:
    - `leafCount = 3` (fixed constant!),
    - `branchRank = 1` EXACT,
    - `f2Bound = 1` EXACT,
    - `e2Bound = 2 * N + 2 ≥ N` (unbounded in `N`!). -/
def gapWitness (N : Nat) : PatTrie :=
  .branch (rep01 (N + 1)) (.leaf []) (.branch [] (.leaf []) (.leaf []))

/-- **Theorem F2 (Part 4 — Unbounded Separation over Theorem E2 / `evo16_10_SW0G0G0` Theorem):**
    For EVERY `N : Nat`, `gapWitness N` is a 3-leaf `PatTrie` achieving:
    - `leafCount = 3`,
    - `branchRank = 1` EXACT,
    - `f2Bound = 1` EXACT,
    - `e2Bound = 2 * N + 2` (hence `e2Bound ≥ N`),
    proving `f2Bound` sharpens `e2Bound` by an unbounded factor! -/
theorem theorem_F2_unbounded_gap (N : Nat) :
    (gapWitness N).leafCount = 3 ∧
    (gapWitness N).branchRank = 1 ∧
    f2Bound (gapWitness N) = 1 ∧
    e2Bound (gapWitness N) = 2 * N + 2 ∧
    N ≤ e2Bound (gapWitness N) := by
  have he2 : e2Bound (gapWitness N) = 2 * N + 2 := by
    simp only [gapWitness, rep01, e2Bound, PatTrie.maxAltFrom, bitAltFrom, lastBit,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.bne_true, Bool.not_false,
      Bool.bne_false, Nat.zero_add, bitAltFrom_true_rep01, lastBit_true_rep01]
    omega
  refine ⟨rfl, rfl, rfl, he2, by omega⟩

/-! ## 4. Theorem F4: Copy-Index Unread-Tail Bijection Equivariance & Zero-`dc` Collapse -/

/-- Exact prefix stripping on bitstrings: `stripPrefix pre input = some tail` iff
    `input = pre ++ tail`. -/
def stripPrefix : List Bool → List Bool → Option (List Bool)
  | [], w => some w
  | _ :: _, [] => none
  | a :: as, b :: bs => if a = b then stripPrefix as bs else none

theorem stripPrefix_append (pre w : List Bool) :
    stripPrefix pre (pre ++ w) = some w := by
  induction pre with
  | nil => rfl
  | cons b rest ih => simp [stripPrefix, ih]

theorem stripPrefix_some_iff (pre input tail : List Bool) :
    stripPrefix pre input = some tail ↔ input = pre ++ tail := by
  induction pre generalizing input with
  | nil =>
    simp [stripPrefix]
  | cons a as ih =>
    cases input with
    | nil => simp [stripPrefix]
    | cons b bs =>
      simp only [stripPrefix, List.cons_append]
      split
      · next hab =>
        subst hab
        rw [ih bs]
        constructor
        · intro h; rw [h]
        · intro h; injection h
      · next hne =>
        constructor
        · intro h; cases h
        · intro h; injection h with hab _; exact absurd hab.symm hne

/-- Payload-bearing compressed binary Patricia trie storing `(s_out, push)` at each leaf.
    Every `EvalPatTrie` projects to an underlying topology `PatTrie` via `toPatTrie`. -/
inductive EvalPatTrie where
  | leaf (edge : List Bool) (s_out : Nat) (push : List Bool)
  | branch (edge : List Bool) (left right : EvalPatTrie)
  deriving Repr, DecidableEq

/-- Forgetful projection to the underlying `PatTrie` topology. -/
def EvalPatTrie.toPatTrie : EvalPatTrie → PatTrie
  | .leaf e _ _ => .leaf e
  | .branch e l r => .branch e l.toPatTrie r.toPatTrie

/-- All leaf entries `(pop, s_out, push)` of an `EvalPatTrie`. -/
def EvalPatTrie.entries : EvalPatTrie → List (List Bool × Nat × List Bool)
  | .leaf e s_out push => [(e, s_out, push)]
  | .branch e l r =>
    (l.entries.map (fun ent => (e ++ false :: ent.1, ent.2.1, ent.2.2))) ++
    (r.entries.map (fun ent => (e ++ true :: ent.1, ent.2.1, ent.2.2)))

theorem EvalPatTrie.entries_pops_eq_leaves (t : EvalPatTrie) :
    t.entries.map Prod.fst = t.toPatTrie.leaves := by
  induction t with
  | leaf e s_out push => rfl
  | branch e l r ihl ihr =>
    simp only [EvalPatTrie.entries, EvalPatTrie.toPatTrie, PatTrie.leaves,
      List.map_append, List.map_map, Function.comp_def]
    rw [← ihl, ← ihr]
    simp [List.map_map, Function.comp_def]

/-- **Compressed Patricia Trie Evaluation Semantics (`evalPatTrie`):**
    Matches a leaf prefix `pop`, replaces it with `push`, and preserves the unread tail `w`
    verbatim without ever inspecting `w`. -/
def evalPatTrie : EvalPatTrie → List Bool → Option (Nat × List Bool)
  | .leaf edge s_out push, input =>
    match stripPrefix edge input with
    | some tail => some (s_out, push ++ tail)
    | none => none
  | .branch edge l r, input =>
    match stripPrefix edge input with
    | some (false :: rest) => evalPatTrie l rest
    | some (true :: rest) => evalPatTrie r rest
    | _ => none

/-- **Exact Leaf Evaluation Lemma:**
    For EVERY leaf entry `(pop, s_out, push) ∈ t.entries` and EVERY unread tail `w`,
    `evalPatTrie t (pop ++ w) = some (s_out, push ++ w)`. -/
theorem evalPatTrie_leaf_exact (t : EvalPatTrie) {pop : List Bool} {s_out : Nat}
    {push : List Bool} (hmem : (pop, s_out, push) ∈ t.entries) (w : List Bool) :
    evalPatTrie t (pop ++ w) = some (s_out, push ++ w) := by
  induction t generalizing pop with
  | leaf e s p =>
    simp only [EvalPatTrie.entries, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    simp [evalPatTrie, stripPrefix_append]
  | branch e l r ihl ihr =>
    simp only [EvalPatTrie.entries, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨⟨u, s', p'⟩, hu, heq⟩ | ⟨⟨u, s', p'⟩, hu, heq⟩
    · injection heq with hpop hrest
      injection hrest with hs hp
      subst hpop; subst hs; subst hp
      simp only [evalPatTrie, List.append_assoc, List.cons_append, stripPrefix_append]
      exact ihl hu
    · injection heq with hpop hrest
      injection hrest with hs hp
      subst hpop; subst hs; subst hp
      simp only [evalPatTrie, List.append_assoc, List.cons_append, stripPrefix_append]
      exact ihr hu

/-- **Exact Soundness & Completeness Characterization of `evalPatTrie`:**
    `evalPatTrie t input = some (s_out, out)` if and only if there exists a leaf
    `(pop, s_out, push) ∈ t.entries` and an unread tail `w` such that
    `input = pop ++ w` and `out = push ++ w`. -/
theorem evalPatTrie_some_iff (t : EvalPatTrie) (input : List Bool) (s_out : Nat) (out : List Bool) :
    evalPatTrie t input = some (s_out, out) ↔
      ∃ pop push w, (pop, s_out, push) ∈ t.entries ∧ input = pop ++ w ∧ out = push ++ w := by
  constructor
  · intro h
    induction t generalizing input with
    | leaf e s p =>
      simp only [evalPatTrie] at h
      cases hsp : stripPrefix e input with
      | none => rw [hsp] at h; cases h
      | some tail =>
        rw [hsp] at h
        injection h with hpair
        injection hpair with hs hout
        subst hs; subst hout
        refine ⟨e, p, tail, by simp [EvalPatTrie.entries], ?_, rfl⟩
        exact (stripPrefix_some_iff e input tail).mp hsp
    | branch e l r ihl ihr =>
      simp only [evalPatTrie] at h
      cases hsp : stripPrefix e input with
      | none => rw [hsp] at h; cases h
      | some rem =>
        rw [hsp] at h
        have hin : input = e ++ rem := (stripPrefix_some_iff e input rem).mp hsp
        cases rem with
        | nil => cases h
        | cons b rest =>
          cases b
          · rcases ihl rest h with ⟨pop', push', w, hmem, hrest, hout⟩
            refine ⟨e ++ false :: pop', push', w, ?_, ?_, hout⟩
            · simp only [EvalPatTrie.entries, List.mem_append, List.mem_map]
              exact Or.inl ⟨(pop', s_out, push'), hmem, rfl⟩
            · rw [hin, hrest, List.append_assoc, List.cons_append]
          · rcases ihr rest h with ⟨pop', push', w, hmem, hrest, hout⟩
            refine ⟨e ++ true :: pop', push', w, ?_, ?_, hout⟩
            · simp only [EvalPatTrie.entries, List.mem_append, List.mem_map]
              exact Or.inr ⟨(pop', s_out, push'), hmem, rfl⟩
            · rw [hin, hrest, List.append_assoc, List.cons_append]
  · rintro ⟨pop, push, w, hmem, rfl, rfl⟩
    exact evalPatTrie_leaf_exact t hmem w

/-- Explicit bijection structure `Bijection α` (modeling `π ∈ Sym({0, 1}^*)`). -/
structure Bijection (α : Type) where
  toFun : α → α
  invFun : α → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- **Theorem F4 (Copy-Index Unread-Tail Equivariance — General Function Form):**
    For EVERY compressed trie `t : EvalPatTrie`, EVERY transformation `π : List Bool → List Bool`,
    EVERY leaf `(pop, s_out, push) ∈ t.entries`, and EVERY unread tail `w : List Bool`:
    whenever `evalPatTrie t (pop ++ w) = some (s_out, push ++ w)` via leaf `(pop, s_out, push)`,
    we have:
      `evalPatTrie t (pop ++ π w) = some (s_out, push ++ π w)`. -/
theorem theorem_F4_unread_tail_equivariance
    (t : EvalPatTrie) (pi : List Bool → List Bool)
    (pop push w : List Bool) (s_out : Nat)
    (hleaf : (pop, s_out, push) ∈ t.entries)
    (_heval : evalPatTrie t (pop ++ w) = some (s_out, push ++ w)) :
    evalPatTrie t (pop ++ pi w) = some (s_out, push ++ pi w) :=
  evalPatTrie_leaf_exact t hleaf (pi w)

/-- **Theorem F4 (Bijection Equivariance over `Sym({0, 1}^*)`):**
    Equivariance holds for every bijection `π : Bijection (List Bool)`, and recovers
    the unique leaf payload directly from any single evaluation trace. -/
theorem theorem_F4_bijection_equivariance
    (t : EvalPatTrie) (pi : Bijection (List Bool))
    (pop push w : List Bool) (s_out : Nat)
    (hleaf : (pop, s_out, push) ∈ t.entries) :
    evalPatTrie t (pop ++ w) = some (s_out, push ++ w) ∧
    evalPatTrie t (pop ++ pi.toFun w) = some (s_out, push ++ pi.toFun w) ∧
    evalPatTrie t (pop ++ pi.invFun (pi.toFun w)) = some (s_out, push ++ w) := by
  refine ⟨evalPatTrie_leaf_exact t hleaf w, evalPatTrie_leaf_exact t hleaf (pi.toFun w), ?_⟩
  rw [pi.left_inv]
  exact evalPatTrie_leaf_exact t hleaf w

/-! ### Theorem F1b Divergence Necessity & Zero-`dc` Collapse Corollary -/

/-- Longest common prefix length of two bitstrings. -/
def lcpLen : List Bool → List Bool → Nat
  | a :: as, b :: bs => if a = b then 1 + lcpLen as bs else 0
  | _, _ => 0

theorem lcpLen_append_left (e u v : List Bool) :
    lcpLen (e ++ u) (e ++ v) = e.length + lcpLen u v := by
  induction e with
  | nil => simp
  | cons b rest ih =>
    simp only [List.cons_append, lcpLen, ↓reduceIte, ih, List.length_cons]
    omega

/-- **Theorem F1b (Divergence Necessity):**
    Every `PatTrie` with `leafCount ≥ 2` (in particular any trie with `branchRank ≥ 1`)
    admits two distinct leaves `u, v ∈ t.leaves` whose divergence position satisfies
    `lcpLen u v < min u.length v.length` (an upstream polarity-reversal witness!). -/
theorem theorem_F1b_divergence_necessary (t : PatTrie) (hge : 2 ≤ t.leafCount) :
    ∃ u ∈ t.leaves, ∃ v ∈ t.leaves, u ≠ v ∧ lcpLen u v < min u.length v.length := by
  cases t with
  | leaf e =>
    simp [PatTrie.leafCount] at hge
  | branch e l r =>
    have ⟨u', hu'⟩ : ∃ x, x ∈ l.leaves := by
      cases hl : l.leaves with
      | nil => exact absurd hl l.leaves_nonempty
      | cons x _ => exact ⟨x, by simp⟩
    have ⟨v', hv'⟩ : ∃ x, x ∈ r.leaves := by
      cases hr : r.leaves with
      | nil => exact absurd hr r.leaves_nonempty
      | cons x _ => exact ⟨x, by simp⟩
    refine ⟨e ++ false :: u', ?_, e ++ true :: v', ?_, ?_, ?_⟩
    · simp only [PatTrie.leaves, List.mem_append, List.mem_map]
      exact Or.inl ⟨u', hu', rfl⟩
    · simp only [PatTrie.leaves, List.mem_append, List.mem_map]
      exact Or.inr ⟨v', hv', rfl⟩
    · intro heq
      have htail := List.append_cancel_left heq
      injection htail with hfb _
      cases hfb
    · rw [lcpLen_append_left]
      simp only [lcpLen, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons]
      omega

/-- **Theorem F4 (Zero-`dc` / Single-Leaf Collapse Corollary):**
    Whenever a compressed Patricia trie has at most one leaf (`leafCount ≤ 1`) — or
    equivalently whenever all leaves are identical (all queries hit a single leaf, as in
    every `dup_comm = 0` reduction) — BOTH `branchRank = 0` AND `f2Bound = 0`! -/
theorem theorem_F4_zero_dc_collapse (t : PatTrie)
    (hsingle : ∀ u ∈ t.leaves, ∀ v ∈ t.leaves, u = v) :
    t.leafCount = 1 ∧ t.branchRank = 0 ∧ f2Bound t = 0 := by
  cases t with
  | leaf e =>
    exact ⟨rfl, rfl, rfl⟩
  | branch e l r =>
    exfalso
    have hge : 2 ≤ (PatTrie.branch e l r).leafCount := by
      have hl := l.leafCount_pos
      have hr := r.leafCount_pos
      simp [PatTrie.leafCount]
      omega
    rcases theorem_F1b_divergence_necessary (.branch e l r) hge with ⟨u, hu, v, hv, hne, _⟩
    exact hne (hsingle u hu v hv)

/-- Corollary for `EvalPatTrie`: if every successful query on `t` resolves to the same
    leaf entry `(pop, s_out, push)`, then `t.toPatTrie` collapses to `branchRank = 0` and
    `f2Bound = 0`. -/
theorem theorem_F4_single_leaf_eval_collapse (t : EvalPatTrie)
    (hsingle : ∀ input1 input2 s1 out1 s2 out2,
      evalPatTrie t input1 = some (s1, out1) →
      evalPatTrie t input2 = some (s2, out2) →
      ∀ p1 p2, (p1, s1, out1) ∈ t.entries → (p2, s2, out2) ∈ t.entries → p1 = p2) :
    t.toPatTrie.leafCount = 1 ∧
    t.toPatTrie.branchRank = 0 ∧
    f2Bound t.toPatTrie = 0 := by
  apply theorem_F4_zero_dc_collapse
  intro u hu v hv
  rw [← t.entries_pops_eq_leaves, List.mem_map] at hu hv
  rcases hu with ⟨⟨p1, s1, push1⟩, hmem1, rfl⟩
  rcases hv with ⟨⟨p2, s2, push2⟩, hmem2, rfl⟩
  have he1 := evalPatTrie_leaf_exact t hmem1 []
  have he2 := evalPatTrie_leaf_exact t hmem2 []
  simp only [List.append_nil] at he1 he2
  exact hsingle p1 p2 s1 push1 s2 push2 he1 he2 p1 p2 hmem1 hmem2

end S8S10.BranchSkeletonF2Bound
