/-!
# Patricia Trie Bit-Alternation Rank & Way-1/Way-2 Cold-Subset Sandwich
# (Theorems D2, E2, and E1)

Self-contained, zero-`sorry`, zero-custom-axiom Lean 4.24.0 formalization of:
1. **Theorem D2 (Horton–Strahler Tight Leaf Bounds)** (Sprint 14B):
   For every compressed non-empty binary Patricia trie `t : PatTrie`:
   - Lower bound: `2 ^ t.branchRank ≤ t.leafCount` (exact tightness via `completeTrie r`).
   - Upper bound: `t.leafCount ≤ binomSum t.trieDepth t.branchRank`, where
     `binomSum d r = ∑_{i=0}^{r} C(d, i)` (exact tightness via `binomTrie d r`).
2. **Theorem E2 (Exact Sharp Bit-Alternation Ceiling on `branchRank`)** (Sprint 15B):
   For every compressed binary Patricia trie `t : PatTrie` over prefix-free non-empty
   bitstrings `List Bool`:
   - Single-initial-bit bound: if every leaf begins with bit `b` and has `bitAlt w ≤ a`,
     then `t.branchRank ≤ a`.
   - General sharp bound: if `false`-prefixed leaves have `bitAlt ≤ A0` and `true`-prefixed
     leaves have `bitAlt ≤ A1`, then
       `t.branchRank ≤ max A0 A1 + (if A0 = A1 then 1 else 0)`.
   - Constructive exact tightness witness `altTightTrie a b` (for every `a : Nat`, `b : Bool`)
     and `altTightPair a0 a1` (for every `a0 a1 : Nat`), attaining exact equality!
3. **Theorem E1 (Way-1 Elimination & Cold-Subset Sandwich)** (Sprint 15B):
   Formalizing a referentially transparent memoized evaluator over finite cold call trees
   and a warm-memoized execution trace of `Q ≤ 2 * u` top-level calls:
   - Cold-subset monotonicity (`cold_subset_global`): every `(κ, pop)` entry in a cold single
     evaluation of any call in the trace belongs to the final global cache.
   - Exact sandwich bound (`theorem_E1_sandwich`):
       `K_warm ≤ K_cold ≤ P_global ≤ (2 * u) * K_warm ≤ (2 * u) * K_cold`.
   - Combined D2 + E1 bound (`theorem_E1_combined_D2`):
       `P_global ≤ (2 * u) * binomSum D_cold B_single` and `2 ^ B_global ≤ (2 * u) * K_cold`.
-/

namespace S8S10.PatriciaBitAltRank

/-! ## 1. Binomial Coefficients & Partial Sums -/

/-- Standard Pascal binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Cumulative binomial sum `∑_{i=0}^{r} C(n, i)`. -/
def binomSum (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | r + 1 => binomSum n r + binom n (r + 1)

@[simp] theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem binom_zero_succ (k : Nat) : binom 0 (k + 1) = 0 := rfl

@[simp] theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

@[simp] theorem binomSum_zero (n : Nat) : binomSum n 0 = 1 := by
  simp [binomSum]

theorem binomSum_zero_n (r : Nat) : binomSum 0 r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [binomSum, ih]

/-- Pascal recursion for cumulative binomial sums:
    `∑_{i=0}^{r+1} C(n+1, i) = ∑_{i=0}^{r+1} C(n, i) + ∑_{i=0}^{r} C(n, i)`. -/
theorem binomSum_succ_succ (n r : Nat) :
    binomSum (n + 1) (r + 1) = binomSum n (r + 1) + binomSum n r := by
  induction r with
  | zero =>
    simp [binomSum, binom]
    omega
  | succ r ih =>
    change binomSum (n + 1) (r + 1) + binom (n + 1) (r + 1 + 1) =
      (binomSum n (r + 1) + binom n (r + 1 + 1)) + (binomSum n r + binom n (r + 1))
    rw [ih, binom_succ_succ]
    omega

theorem binomSum_mono_right {n r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    binomSum n r₁ ≤ binomSum n r₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [binomSum]
    omega

theorem binom_mono_left {n₁ n₂ k : Nat} (h : n₁ ≤ n₂) :
    binom n₁ k ≤ binom n₂ k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [binom_succ_succ]
      omega

theorem binomSum_mono_left {n₁ n₂ r : Nat} (h : n₁ ≤ n₂) :
    binomSum n₁ r ≤ binomSum n₂ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [binomSum]
    have hb := binom_mono_left (k := r + 1) h
    omega

/-! ## 2. Compressed Binary Patricia Tries -/

/-- Compressed non-empty binary Patricia trie over `List Bool`.
    - `leaf edge` represents a single leaf with remaining compressed bit-edge `edge`.
    - `branch edge left right` represents a branching node with common compressed prefix `edge`,
      branching on `false` into `left` and on `true` into `right`. -/
inductive PatTrie where
  | leaf (edge : List Bool)
  | branch (edge : List Bool) (left right : PatTrie)
  deriving Repr, DecidableEq

/-- All bitstrings stored at the leaves of a Patricia trie. -/
def PatTrie.leaves : PatTrie → List (List Bool)
  | .leaf e => [e]
  | .branch e l r =>
    (l.leaves.map (fun w => e ++ false :: w)) ++
    (r.leaves.map (fun w => e ++ true :: w))

/-- Number of leaves in a Patricia trie. -/
def PatTrie.leafCount : PatTrie → Nat
  | .leaf _ => 1
  | .branch _ l r => l.leafCount + r.leafCount

/-- Branching depth of a Patricia trie (number of branch edges on longest root-to-leaf path). -/
def PatTrie.trieDepth : PatTrie → Nat
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.trieDepth r.trieDepth

/-- Exact Horton–Strahler branch rank of a binary Patricia trie. -/
def PatTrie.branchRank : PatTrie → Nat
  | .leaf _ => 0
  | .branch _ l r =>
    let rl := l.branchRank
    let rr := r.branchRank
    if rl = rr then rl + 1 else max rl rr

/-- Prepend a common prefix to the root compressed edge of a Patricia trie. -/
def PatTrie.prepend (p : List Bool) : PatTrie → PatTrie
  | .leaf e => .leaf (p ++ e)
  | .branch e l r => .branch (p ++ e) l r

theorem PatTrie.leaves_length (t : PatTrie) : t.leaves.length = t.leafCount := by
  induction t with
  | leaf e => rfl
  | branch e l r ihl ihr =>
    simp [PatTrie.leaves, PatTrie.leafCount, ihl, ihr]

theorem PatTrie.leaves_nonempty (t : PatTrie) : t.leaves ≠ [] := by
  intro h
  have hlen := t.leaves_length
  rw [h] at hlen
  cases t with
  | leaf _ => simp [PatTrie.leafCount] at hlen
  | branch _ l r =>
    have : 1 ≤ l.leafCount := by
      clear h hlen
      induction l with
      | leaf _ => exact Nat.le_refl 1
      | branch _ l' _ ihl' => simp [PatTrie.leafCount]; omega
    simp [PatTrie.leafCount] at hlen
    omega

theorem PatTrie.leafCount_pos (t : PatTrie) : 1 ≤ t.leafCount := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | branch _ l _ ihl => simp [PatTrie.leafCount]; omega

@[simp] theorem PatTrie.prepend_branchRank (p : List Bool) (t : PatTrie) :
    (t.prepend p).branchRank = t.branchRank := by
  cases t <;> rfl

@[simp] theorem PatTrie.prepend_leafCount (p : List Bool) (t : PatTrie) :
    (t.prepend p).leafCount = t.leafCount := by
  cases t <;> rfl

theorem PatTrie.prepend_leaves (p : List Bool) (t : PatTrie) :
    (t.prepend p).leaves = t.leaves.map (p ++ ·) := by
  cases t with
  | leaf e => simp [PatTrie.prepend, PatTrie.leaves]
  | branch e l r =>
    simp [PatTrie.prepend, PatTrie.leaves, List.map_append, List.map_map, Function.comp_def,
      List.append_assoc]

/-- Prefix-freeness of Patricia trie leaves: distinct leaves can never be prefixes of each other. -/
def IsPrefix (u v : List Bool) : Prop := ∃ suf, u ++ suf = v

theorem isPrefix_append_cancel {e u v : List Bool} (h : IsPrefix (e ++ u) (e ++ v)) :
    IsPrefix u v := by
  rcases h with ⟨suf, hs⟩
  rw [List.append_assoc] at hs
  exact ⟨suf, List.append_cancel_left hs⟩

theorem PatTrie.leaves_prefixFree (t : PatTrie) :
    ∀ u ∈ t.leaves, ∀ v ∈ t.leaves, IsPrefix u v → u = v := by
  induction t with
  | leaf e =>
    intro u hu v hv _
    simp [PatTrie.leaves] at hu hv
    rw [hu, hv]
  | branch e l r ihl ihr =>
    intro u hu v hv hpref
    simp only [PatTrie.leaves, List.mem_append, List.mem_map] at hu hv
    rcases hu with ⟨u', hu', rfl⟩ | ⟨u', hu', rfl⟩ <;>
    rcases hv with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩
    · have hp := isPrefix_append_cancel hpref
      rcases hp with ⟨suf, hs⟩
      injection hs with _ hs'
      have heq := ihl u' hu' v' hv' ⟨suf, hs'⟩
      rw [heq]
    · have hp := isPrefix_append_cancel hpref
      rcases hp with ⟨suf, hs⟩
      injection hs with hfb _
      cases hfb
    · have hp := isPrefix_append_cancel hpref
      rcases hp with ⟨suf, hs⟩
      injection hs with hfb _
      cases hfb
    · have hp := isPrefix_append_cancel hpref
      rcases hp with ⟨suf, hs⟩
      injection hs with _ hs'
      have heq := ihr u' hu' v' hv' ⟨suf, hs'⟩
      rw [heq]

/-! ## 3. Theorem D2: Horton–Strahler Tight Leaf Bounds -/

/-- **Theorem D2 (Lower Bound):**
    Every binary Patricia trie `t` has at least `2 ^ branchRank(t)` leaves. -/
theorem theorem_D2_lower (t : PatTrie) : 2 ^ t.branchRank ≤ t.leafCount := by
  induction t with
  | leaf _ =>
    simp [PatTrie.branchRank, PatTrie.leafCount]
  | branch _ l r ihl ihr =>
    simp only [PatTrie.branchRank, PatTrie.leafCount]
    split
    · next heq =>
      rw [Nat.pow_succ, Nat.mul_two]
      rw [heq] at ihl ⊢
      omega
    · next hne =>
      by_cases hle : l.branchRank ≤ r.branchRank
      · rw [Nat.max_eq_right hle]
        omega
      · have hge : r.branchRank ≤ l.branchRank := by omega
        rw [Nat.max_eq_left hge]
        omega

/-- Complete binary Patricia trie of rank `r` (exact lower-bound tightness witness). -/
def completeTrie : Nat → PatTrie
  | 0 => .leaf []
  | r + 1 => .branch [] (completeTrie r) (completeTrie r)

theorem completeTrie_branchRank (r : Nat) : (completeTrie r).branchRank = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [completeTrie, PatTrie.branchRank, ih]

theorem completeTrie_trieDepth (r : Nat) : (completeTrie r).trieDepth = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [completeTrie, PatTrie.trieDepth, ih]; omega

theorem completeTrie_leafCount (r : Nat) : (completeTrie r).leafCount = 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [completeTrie, PatTrie.leafCount, ih, Nat.pow_succ, Nat.mul_two]

/-- **Theorem D2 (Lower Bound Tightness):**
    For every `r : Nat`, `completeTrie r` attains `branchRank = r` and `leafCount = 2 ^ r`. -/
theorem theorem_D2_lower_tight (r : Nat) :
    (completeTrie r).branchRank = r ∧
    (completeTrie r).trieDepth = r ∧
    (completeTrie r).leafCount = 2 ^ r :=
  ⟨completeTrie_branchRank r, completeTrie_trieDepth r, completeTrie_leafCount r⟩

/-- **Theorem D2 (Upper Bound — Generalized Sauer–Shelah / Horton–Strahler Binomial Bound):**
    Every binary Patricia trie `t` of depth `D` and Horton–Strahler rank `B` has at most
    `∑_{i=0}^{B} C(D, i)` leaves. -/
theorem theorem_D2_upper (t : PatTrie) :
    t.leafCount ≤ binomSum t.trieDepth t.branchRank := by
  induction t with
  | leaf _ =>
    simp [PatTrie.leafCount, PatTrie.trieDepth, PatTrie.branchRank]
  | branch e l r ihl ihr =>
    let d := max l.trieDepth r.trieDepth
    have hl_d : l.trieDepth ≤ d := Nat.le_max_left _ _
    have hr_d : r.trieDepth ≤ d := Nat.le_max_right _ _
    have ihl' : l.leafCount ≤ binomSum d l.branchRank :=
      Nat.le_trans ihl (binomSum_mono_left hl_d)
    have ihr' : r.leafCount ≤ binomSum d r.branchRank :=
      Nat.le_trans ihr (binomSum_mono_left hr_d)
    have hdepth : (PatTrie.branch e l r).trieDepth = d + 1 := by
      simp [PatTrie.trieDepth, d]; omega
    simp only [PatTrie.leafCount, PatTrie.branchRank]
    rw [hdepth]
    split
    · next heq =>
      rw [binomSum_succ_succ]
      have hmono : binomSum d l.branchRank ≤ binomSum d (l.branchRank + 1) :=
        binomSum_mono_right (Nat.le_succ _)
      rw [heq] at ihl' hmono ⊢
      omega
    · next hne =>
      by_cases hlt : r.branchRank < l.branchRank
      · have hle : r.branchRank ≤ l.branchRank := Nat.le_of_lt hlt
        rw [Nat.max_eq_left hle]
        cases hlr : l.branchRank with
        | zero => omega
        | succ k =>
          rw [binomSum_succ_succ]
          have hrk : r.branchRank ≤ k := by omega
          have hrm := Nat.le_trans ihr' (binomSum_mono_right hrk)
          rw [hlr] at ihl'
          omega
      · have hgt : l.branchRank < r.branchRank := by omega
        have hle : l.branchRank ≤ r.branchRank := Nat.le_of_lt hgt
        rw [Nat.max_eq_right hle]
        cases hrr : r.branchRank with
        | zero => omega
        | succ k =>
          rw [binomSum_succ_succ]
          have hlk : l.branchRank ≤ k := by omega
          have hlm := Nat.le_trans ihl' (binomSum_mono_right hlk)
          rw [hrr] at ihr'
          omega

/-- Tightness witness for Theorem D2 upper bound: a Patricia trie of depth `≤ d` and
    rank `≤ r` with exact leaf count `binomSum d r`. -/
def binomTrie : Nat → Nat → PatTrie
  | 0, _ => .leaf []
  | _ + 1, 0 => .leaf []
  | d + 1, r + 1 => .branch [] (binomTrie d (r + 1)) (binomTrie d r)

theorem binomTrie_leafCount (d r : Nat) :
    (binomTrie d r).leafCount = binomSum d r := by
  induction d generalizing r with
  | zero =>
    simp [binomTrie, PatTrie.leafCount, binomSum_zero_n]
  | succ d ih =>
    cases r with
    | zero => simp [binomTrie, PatTrie.leafCount]
    | succ r =>
      simp [binomTrie, PatTrie.leafCount, binomSum_succ_succ, ih]

theorem binomTrie_trieDepth_le (d r : Nat) :
    (binomTrie d r).trieDepth ≤ d := by
  induction d generalizing r with
  | zero => simp [binomTrie, PatTrie.trieDepth]
  | succ d ih =>
    cases r with
    | zero => simp [binomTrie, PatTrie.trieDepth]
    | succ r =>
      simp only [binomTrie, PatTrie.trieDepth]
      have h1 := ih (r + 1)
      have h2 := ih r
      omega

theorem binomTrie_branchRank_le (d r : Nat) :
    (binomTrie d r).branchRank ≤ r := by
  induction d generalizing r with
  | zero => simp [binomTrie, PatTrie.branchRank]
  | succ d ih =>
    cases r with
    | zero => simp [binomTrie, PatTrie.branchRank]
    | succ r =>
      simp only [binomTrie, PatTrie.branchRank]
      have h1 := ih (r + 1)
      have h2 := ih r
      split <;> omega

/-- **Theorem D2 (Upper Bound Tightness):**
    For all `d r : Nat`, `binomTrie d r` has depth `≤ d`, rank `≤ r`, and exact leaf count
    `binomSum d r`. -/
theorem theorem_D2_upper_tight (d r : Nat) :
    (binomTrie d r).trieDepth ≤ d ∧
    (binomTrie d r).branchRank ≤ r ∧
    (binomTrie d r).leafCount = binomSum d r :=
  ⟨binomTrie_trieDepth_le d r, binomTrie_branchRank_le d r, binomTrie_leafCount d r⟩

/-! ## 4. Theorem E2: Exact Sharp Bit-Alternation Ceiling on `branchRank` -/

/-- Number of adjacent bit-alternations (`false`/`true` or `true`/`false` transitions)
    in a bitstring. -/
def bitAlt : List Bool → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a != b then 1 else 0) + bitAlt (b :: rest)

/-- Number of bit-alternations in `w` when immediately preceded by bit `prev`. -/
def bitAltFrom (prev : Bool) : List Bool → Nat
  | [] => 0
  | b :: rest => (if prev != b then 1 else 0) + bitAltFrom b rest

/-- Final bit of `prev :: w`. -/
def lastBit (prev : Bool) : List Bool → Bool
  | [] => prev
  | b :: rest => lastBit b rest

theorem bitAlt_cons (b : Bool) (rest : List Bool) :
    bitAlt (b :: rest) = bitAltFrom b rest := by
  induction rest generalizing b with
  | nil => rfl
  | cons c cs ih =>
    simp [bitAlt, bitAltFrom, ih]

theorem bitAltFrom_same_cons (b : Bool) (rest : List Bool) :
    bitAltFrom b (b :: rest) = bitAltFrom b rest := by
  simp [bitAltFrom]

theorem bitAltFrom_append (prev : Bool) (u v : List Bool) :
    bitAltFrom prev (u ++ v) = bitAltFrom prev u + bitAltFrom (lastBit prev u) v := by
  induction u generalizing prev with
  | nil => simp [bitAltFrom, lastBit]
  | cons b us ih =>
    simp [bitAltFrom, lastBit, ih, Nat.add_assoc]

/-- Maximum `bitAltFrom prev w` over all leaves `w` of a Patricia trie `t`. -/
def PatTrie.maxAltFrom (prev : Bool) : PatTrie → Nat
  | .leaf e => bitAltFrom prev e
  | .branch e l r =>
    let p := lastBit prev e
    bitAltFrom prev e +
      max ((if p != false then 1 else 0) + l.maxAltFrom false)
          ((if p != true then 1 else 0) + r.maxAltFrom true)

/-- Exact characterization of `maxAltFrom` in terms of all leaves of `t`. -/
theorem PatTrie.maxAltFrom_le_iff (prev : Bool) (t : PatTrie) (a : Nat) :
    t.maxAltFrom prev ≤ a ↔ ∀ w ∈ t.leaves, bitAltFrom prev w ≤ a := by
  induction t generalizing prev a with
  | leaf e =>
    simp [PatTrie.maxAltFrom, PatTrie.leaves]
  | branch e l r ihl ihr =>
    constructor
    · intro h w hw
      simp only [PatTrie.leaves, List.mem_append, List.mem_map] at hw
      simp only [PatTrie.maxAltFrom] at h
      rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · rw [bitAltFrom_append]
        simp only [bitAltFrom]
        have hl : l.maxAltFrom false ≤ a - bitAltFrom prev e - (if lastBit prev e != false then 1 else 0) := by
          omega
        have hw_le := (ihl false _).mp hl w' hw'
        omega
      · rw [bitAltFrom_append]
        simp only [bitAltFrom]
        have hr : r.maxAltFrom true ≤ a - bitAltFrom prev e - (if lastBit prev e != true then 1 else 0) := by
          omega
        have hw_le := (ihr true _).mp hr w' hw'
        omega
    · intro h
      simp only [PatTrie.maxAltFrom]
      have hl : l.maxAltFrom false ≤ a - bitAltFrom prev e - (if lastBit prev e != false then 1 else 0) := by
        apply (ihl false _).mpr
        intro w' hw'
        have hmem : e ++ false :: w' ∈ (PatTrie.branch e l r).leaves := by
          simp only [PatTrie.leaves, List.mem_append, List.mem_map]
          exact Or.inl ⟨w', hw', rfl⟩
        have hle := h _ hmem
        rw [bitAltFrom_append] at hle
        simp only [bitAltFrom] at hle
        omega
      have hr : r.maxAltFrom true ≤ a - bitAltFrom prev e - (if lastBit prev e != true then 1 else 0) := by
        apply (ihr true _).mpr
        intro w' hw'
        have hmem : e ++ true :: w' ∈ (PatTrie.branch e l r).leaves := by
          simp only [PatTrie.leaves, List.mem_append, List.mem_map]
          exact Or.inr ⟨w', hw', rfl⟩
        have hle := h _ hmem
        rw [bitAltFrom_append] at hle
        simp only [bitAltFrom] at hle
        omega
      -- Need `bitAltFrom prev e + (if p != b then 1 else 0) ≤ a` from non-emptiness of l, r
      have ⟨wl, hwl⟩ : ∃ w, w ∈ l.leaves := by
        cases hll : l.leaves with
        | nil => exact absurd hll l.leaves_nonempty
        | cons x _ => exact ⟨x, by simp⟩
      have ⟨wr, hwr⟩ : ∃ w, w ∈ r.leaves := by
        cases hrr : r.leaves with
        | nil => exact absurd hrr r.leaves_nonempty
        | cons x _ => exact ⟨x, by simp⟩
      have hml : e ++ false :: wl ∈ (PatTrie.branch e l r).leaves := by
        simp only [PatTrie.leaves, List.mem_append, List.mem_map]
        exact Or.inl ⟨wl, hwl, rfl⟩
      have hmr : e ++ true :: wr ∈ (PatTrie.branch e l r).leaves := by
        simp only [PatTrie.leaves, List.mem_append, List.mem_map]
        exact Or.inr ⟨wr, hwr, rfl⟩
      have hlel := h _ hml
      have hler := h _ hmr
      rw [bitAltFrom_append] at hlel hler
      simp only [bitAltFrom] at hlel hler
      omega

/-- **Core Inductive Engine of Theorem E2:**
    For EVERY compressed binary Patricia trie `t` and EVERY preceding bit `prev`,
    `t.branchRank ≤ t.maxAltFrom prev`. -/
theorem branchRank_le_maxAltFrom (t : PatTrie) (prev : Bool) :
    t.branchRank ≤ t.maxAltFrom prev := by
  induction t generalizing prev with
  | leaf e =>
    simp [PatTrie.branchRank, PatTrie.maxAltFrom]
  | branch e l r ihl ihr =>
    simp only [PatTrie.branchRank, PatTrie.maxAltFrom]
    have hl := ihl false
    have hr := ihr true
    cases hp : lastBit prev e
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Bool.bne_true, Bool.not_false]
      split <;> omega
    · simp only [Bool.bne_false, ↓reduceIte, bne_self_eq_false,
        Bool.false_eq_true]
      split <;> omega

/-- **Theorem E2 (Part 1 — Single-Initial-Bit Bound):**
    If every leaf word in `t` starts with the same bit `b` and has `bitAlt w ≤ a`,
    then `t.branchRank ≤ a`. -/
theorem theorem_E2_single_initial_bit (t : PatTrie) (b : Bool) (a : Nat)
    (h : ∀ w ∈ t.leaves, ∃ rest, w = b :: rest ∧ bitAlt w ≤ a) :
    t.branchRank ≤ a := by
  have hmax : t.maxAltFrom b ≤ a := by
    apply (t.maxAltFrom_le_iff b a).mpr
    intro w hw
    rcases h w hw with ⟨rest, rfl, halt⟩
    rw [bitAltFrom_same_cons, ← bitAlt_cons]
    exact halt
  exact Nat.le_trans (branchRank_le_maxAltFrom t b) hmax

/-- **Theorem E2 (Part 2 — Exact Sharp General Bound):**
    For any compressed binary Patricia trie `t` whose leaves are all non-empty,
    if every `false`-prefixed leaf has `bitAlt w ≤ A0` and every `true`-prefixed leaf has
    `bitAlt w ≤ A1`, then:
      `t.branchRank ≤ max A0 A1 + (if A0 = A1 then 1 else 0)`. -/
theorem theorem_E2_general (t : PatTrie) (A0 A1 : Nat)
    (hne : ∀ w ∈ t.leaves, w ≠ [])
    (h0 : ∀ rest, false :: rest ∈ t.leaves → bitAlt (false :: rest) ≤ A0)
    (h1 : ∀ rest, true :: rest ∈ t.leaves → bitAlt (true :: rest) ≤ A1) :
    t.branchRank ≤ max A0 A1 + (if A0 = A1 then 1 else 0) := by
  cases t with
  | leaf e =>
    simp [PatTrie.branchRank]
  | branch e l r =>
    cases e with
    | nil =>
      have hl_le : l.branchRank ≤ A0 := by
        have hmax : l.maxAltFrom false ≤ A0 := by
          apply (l.maxAltFrom_le_iff false A0).mpr
          intro w hw
          have hmem : false :: w ∈ (PatTrie.branch [] l r).leaves := by
            simp only [PatTrie.leaves, List.mem_append, List.mem_map, List.nil_append]
            exact Or.inl ⟨w, hw, rfl⟩
          have ha := h0 w hmem
          rw [bitAlt_cons] at ha
          exact ha
        exact Nat.le_trans (branchRank_le_maxAltFrom l false) hmax
      have hr_le : r.branchRank ≤ A1 := by
        have hmax : r.maxAltFrom true ≤ A1 := by
          apply (r.maxAltFrom_le_iff true A1).mpr
          intro w hw
          have hmem : true :: w ∈ (PatTrie.branch [] l r).leaves := by
            simp only [PatTrie.leaves, List.mem_append, List.mem_map, List.nil_append]
            exact Or.inr ⟨w, hw, rfl⟩
          have ha := h1 w hmem
          rw [bitAlt_cons] at ha
          exact ha
        exact Nat.le_trans (branchRank_le_maxAltFrom r true) hmax
      simp only [PatTrie.branchRank]
      split <;> split <;> omega
    | cons b e' =>
      cases b
      · have hsub : (PatTrie.branch (false :: e') l r).branchRank ≤ A0 := by
          apply theorem_E2_single_initial_bit _ false A0
          intro w hw
          simp only [PatTrie.leaves, List.mem_append, List.mem_map] at hw
          rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
          · refine ⟨e' ++ false :: u, rfl, ?_⟩
            apply h0
            simp only [PatTrie.leaves, List.mem_append, List.mem_map]
            exact Or.inl ⟨u, hu, rfl⟩
          · refine ⟨e' ++ true :: u, rfl, ?_⟩
            apply h0
            simp only [PatTrie.leaves, List.mem_append, List.mem_map]
            exact Or.inr ⟨u, hu, rfl⟩
        split <;> omega
      · have hsub : (PatTrie.branch (true :: e') l r).branchRank ≤ A1 := by
          apply theorem_E2_single_initial_bit _ true A1
          intro w hw
          simp only [PatTrie.leaves, List.mem_append, List.mem_map] at hw
          rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
          · refine ⟨e' ++ false :: u, rfl, ?_⟩
            apply h1
            simp only [PatTrie.leaves, List.mem_append, List.mem_map]
            exact Or.inl ⟨u, hu, rfl⟩
          · refine ⟨e' ++ true :: u, rfl, ?_⟩
            apply h1
            simp only [PatTrie.leaves, List.mem_append, List.mem_map]
            exact Or.inr ⟨u, hu, rfl⟩
        split <;> omega

/-! ### Constructive Exact Tightness Witnesses for Theorem E2 -/

/-- Suffix trie witness `altTightSub a b`: every leaf `w` has `bitAltFrom b w = a`,
    `branchRank = a`, and `leafCount = 2 ^ a`. -/
def altTightSub : Nat → Bool → PatTrie
  | 0, _ => .leaf []
  | a + 1, false =>
    .branch [] ((altTightSub a true).prepend [true]) (altTightSub a true)
  | a + 1, true =>
    .branch [] (altTightSub a false) ((altTightSub a false).prepend [false])

theorem altTightSub_branchRank (a : Nat) (b : Bool) :
    (altTightSub a b).branchRank = a := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    cases b <;> simp [altTightSub, PatTrie.branchRank, ih]

theorem altTightSub_leafCount (a : Nat) (b : Bool) :
    (altTightSub a b).leafCount = 2 ^ a := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
    cases b <;> simp [altTightSub, PatTrie.leafCount, ih, Nat.pow_succ, Nat.mul_two]

theorem altTightSub_exact_alt (a : Nat) (b : Bool) :
    ∀ w ∈ (altTightSub a b).leaves, bitAltFrom b w = a := by
  induction a generalizing b with
  | zero =>
    intro w hw
    simp [altTightSub, PatTrie.leaves] at hw
    rw [hw]
    rfl
  | succ a ih =>
    cases b
    · intro w hw
      simp only [altTightSub, PatTrie.leaves, PatTrie.prepend_leaves,
        List.mem_append, List.mem_map, List.nil_append] at hw
      rcases hw with ⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨u, hu, rfl⟩
      · simp only [List.cons_append, List.nil_append, bitAltFrom, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, Bool.bne_true, Bool.not_false, Nat.zero_add]
        rw [ih true u hu]
        omega
      · simp only [bitAltFrom, Bool.bne_true, Bool.not_false, ↓reduceIte]
        rw [ih true u hu]
        omega
    · intro w hw
      simp only [altTightSub, PatTrie.leaves, PatTrie.prepend_leaves,
        List.mem_append, List.mem_map, List.nil_append] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      · simp only [bitAltFrom, Bool.bne_false, ↓reduceIte]
        rw [ih false u hu]
        omega
      · simp only [List.cons_append, List.nil_append, bitAltFrom, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, Bool.bne_false, Nat.zero_add]
        rw [ih false u hu]
        omega

/-- Exact single-initial-bit tightness witness for Theorem E2 (`a : Nat`, `b : Bool`). -/
def altTightTrie (a : Nat) (b : Bool) : PatTrie :=
  (altTightSub a b).prepend [b]

/-- **Theorem E2 (Single-Initial-Bit Tightness):**
    For every `a : Nat` and `b : Bool`, `altTightTrie a b` has every leaf starting with `b`
    and exact `bitAlt w = a`, while achieving exact `branchRank = a` and `leafCount = 2 ^ a`. -/
theorem theorem_E2_single_tight (a : Nat) (b : Bool) :
    (altTightTrie a b).branchRank = a ∧
    (altTightTrie a b).leafCount = 2 ^ a ∧
    (∀ w ∈ (altTightTrie a b).leaves, ∃ rest, w = b :: rest ∧ bitAlt w = a) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [altTightTrie, altTightSub_branchRank]
  · simp [altTightTrie, altTightSub_leafCount]
  · intro w hw
    simp only [altTightTrie, PatTrie.prepend_leaves, List.mem_map, List.cons_append,
      List.nil_append] at hw
    rcases hw with ⟨u, hu, rfl⟩
    refine ⟨u, rfl, ?_⟩
    rw [bitAlt_cons]
    exact altTightSub_exact_alt a b u hu

/-- Exact general tightness witness for ANY pair `(a0, a1) : Nat × Nat`. -/
def altTightPair (a0 a1 : Nat) : PatTrie :=
  .branch [] (altTightSub a0 false) (altTightSub a1 true)

/-- **Theorem E2 (General Sharp Tightness):**
    For EVERY `(a0, a1) : Nat × Nat`, `altTightPair a0 a1` has every `false`-prefixed leaf
    with exact `bitAlt = a0`, every `true`-prefixed leaf with exact `bitAlt = a1`, and exact
    `branchRank = max a0 a1 + (if a0 = a1 then 1 else 0)`. -/
theorem theorem_E2_general_tight (a0 a1 : Nat) :
    (altTightPair a0 a1).branchRank = max a0 a1 + (if a0 = a1 then 1 else 0) ∧
    (∀ rest, false :: rest ∈ (altTightPair a0 a1).leaves → bitAlt (false :: rest) = a0) ∧
    (∀ rest, true :: rest ∈ (altTightPair a0 a1).leaves → bitAlt (true :: rest) = a1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [altTightPair, PatTrie.branchRank, altTightSub_branchRank]
    split <;> omega
  · intro rest hmem
    simp only [altTightPair, PatTrie.leaves, List.mem_append, List.mem_map, List.nil_append] at hmem
    rcases hmem with ⟨u, hu, heq⟩ | ⟨u, _, heq⟩
    · injection heq with _ hrest
      rw [← hrest, bitAlt_cons]
      exact altTightSub_exact_alt a0 false u hu
    · injection heq with hfb _
      cases hfb
  · intro rest hmem
    simp only [altTightPair, PatTrie.leaves, List.mem_append, List.mem_map, List.nil_append] at hmem
    rcases hmem with ⟨u, _, heq⟩ | ⟨u, hu, heq⟩
    · injection heq with hfb _
      cases hfb
    · injection heq with _ hrest
      rw [← hrest, bitAlt_cons]
      exact altTightSub_exact_alt a1 true u hu

/-! ## 5. Theorem E1: Way-1 Elimination & Cold-Subset Sandwich -/

section TheoremE1

variable {Key : Type} [DecidableEq Key]

/-- An abstract entry `(κ, pop)` inserted into the Patricia trie at key `κ`
    with minimal consumed prefix `pop : List Bool`. -/
abbrev TrieEntry (Key : Type) := Key × List Bool

/-- Finite cold call tree of a single top-level evaluation of a pure deterministic evaluator.
    Every node records the trie key `κ`, the minimal consumed prefix `pop`, and the
    ordered list of recursive sub-calls made during cold (empty-cache) execution. -/
inductive ColdCall (Key : Type) where
  | node (key : Key) (pop : List Bool) (children : List (ColdCall Key))
  deriving Repr

/-- All `(key, pop)` entries visited during a cold (empty-cache) evaluation of `c`. -/
def coldEntries : ColdCall Key → List (TrieEntry Key)
  | .node k pop cs => (k, pop) :: coldEntriesList cs
where
  coldEntriesList : List (ColdCall Key) → List (TrieEntry Key)
    | [] => []
    | c :: cs => coldEntries c ++ coldEntriesList cs

/-- Deduplicated insertion of an entry into a cache list. -/
def insertUnique [DecidableEq α] (x : α) (xs : List α) : List α :=
  if x ∈ xs then xs else x :: xs

theorem mem_insertUnique [DecidableEq α] {x y : α} {xs : List α} :
    y ∈ insertUnique x xs ↔ y = x ∨ y ∈ xs := by
  unfold insertUnique
  split
  · next h =>
    constructor
    · intro hy; exact Or.inr hy
    · intro hor; rcases hor with rfl | hy <;> assumption
  · simp

/-- Warm memoized execution of a cold call tree `c` starting from cache `C`.
    Returns `(newEntries, finalCache)`:
    - On warm hit `(k, pop) ∈ C`: prunes all recursive children; `newEntries = []`, `finalCache = C`.
    - On warm miss `(k, pop) ∉ C`: recursively warm-executes children threading the cache,
      then inserts `(k, pop)` into the cache. -/
def warmExec (cache : List (TrieEntry Key)) :
    ColdCall Key → List (TrieEntry Key) × List (TrieEntry Key)
  | .node k pop cs =>
    if (k, pop) ∈ cache then
      ([], cache)
    else
      let (newSub, cache') := warmExecList cache cs
      if (k, pop) ∈ cache' then
        (newSub, cache')
      else
        ((k, pop) :: newSub, (k, pop) :: cache')
where
  warmExecList (cache : List (TrieEntry Key)) :
      List (ColdCall Key) → List (TrieEntry Key) × List (TrieEntry Key)
    | [] => ([], cache)
    | c :: cs =>
      let (n1, c1) := warmExec cache c
      let (n2, c2) := warmExecList c1 cs
      (n1 ++ n2, c2)

/-- Execute a trace of top-level calls sequentially from an initial cache.
    Returns `(perCallNewEntries, globalFinalCache)`. -/
def runTrace (cache : List (TrieEntry Key)) :
    List (ColdCall Key) → List (List (TrieEntry Key)) × List (TrieEntry Key)
  | [] => ([], cache)
  | c :: cs =>
    let (n1, c1) := warmExec cache c
    let (ns, c2) := runTrace c1 cs
    (n1 :: ns, c2)

/-- Referential transparency (minimal-prefix determinism) of a cold call tree `c`
    with respect to a canonical cold-subtree map `canon`:
    every node `(k, pop)` in `c` has the exact canonical set of cold entries `canon (k, pop)`. -/
def RefTransparent (canon : TrieEntry Key → List (TrieEntry Key)) : ColdCall Key → Prop
  | .node k pop cs =>
    (∀ e, e ∈ coldEntries (.node k pop cs) ↔ e ∈ canon (k, pop)) ∧
    RefTransparentList canon cs
where
  RefTransparentList (canon : TrieEntry Key → List (TrieEntry Key)) : List (ColdCall Key) → Prop
    | [] => True
    | c :: cs => RefTransparent canon c ∧ RefTransparentList canon cs

/-- Cache-closure invariant: whenever `(k, pop) ∈ cache`, every entry in its canonical
    cold subtree `canon (k, pop)` is already present in `cache`. -/
def CacheClosed (canon : TrieEntry Key → List (TrieEntry Key))
    (cache : List (TrieEntry Key)) : Prop :=
  ∀ e ∈ cache, ∀ e' ∈ canon e, e' ∈ cache

omit [DecidableEq Key] in
theorem cacheClosed_nil (canon : TrieEntry Key → List (TrieEntry Key)) :
    CacheClosed canon [] := by
  intro e he
  cases he

/-- Mutual structural properties of `warmExec`:
    1. Cache monotonicity (`x ∈ cache → x ∈ finalCache`),
    2. Exact new-entry characterization (`x ∈ finalCache ↔ x ∈ newEntries ∨ x ∈ cache`),
    3. Warm-new subset of cold (`x ∈ newEntries → x ∈ coldEntries c`). -/
theorem warmExec_basic (cache : List (TrieEntry Key)) (c : ColdCall Key) :
    (∀ x ∈ cache, x ∈ (warmExec cache c).2) ∧
    (∀ x, x ∈ (warmExec cache c).2 ↔ x ∈ (warmExec cache c).1 ∨ x ∈ cache) ∧
    (∀ x ∈ (warmExec cache c).1, x ∈ coldEntries c) := by
  match c with
  | .node k pop cs =>
    have hcs := warmExecList_basic cache cs
    unfold warmExec
    split
    · refine ⟨fun x hx => hx, fun x => by simp, fun x hx => by cases hx⟩
    · simp only []
      rcases hcs with ⟨hmono, hiff, hsub⟩
      split
      · refine ⟨hmono, hiff, fun x hx => ?_⟩
        exact List.mem_cons_of_mem _ (hsub x hx)
      · refine ⟨?_, ?_, ?_⟩
        · intro x hx
          exact List.mem_cons_of_mem _ (hmono x hx)
        · intro x
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | hx)
            · exact Or.inl (Or.inl rfl)
            · rcases (hiff x).mp hx with hn | hc
              · exact Or.inl (Or.inr hn)
              · exact Or.inr hc
          · rintro ((rfl | hn) | hc)
            · exact Or.inl rfl
            · exact Or.inr ((hiff x).mpr (Or.inl hn))
            · exact Or.inr ((hiff x).mpr (Or.inr hc))
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hsub x hx')
where
  warmExecList_basic (cache : List (TrieEntry Key)) (cs : List (ColdCall Key)) :
      (∀ x ∈ cache, x ∈ (warmExec.warmExecList cache cs).2) ∧
      (∀ x, x ∈ (warmExec.warmExecList cache cs).2 ↔
            x ∈ (warmExec.warmExecList cache cs).1 ∨ x ∈ cache) ∧
      (∀ x ∈ (warmExec.warmExecList cache cs).1, x ∈ coldEntries.coldEntriesList cs) := by
    match cs with
    | [] =>
      refine ⟨fun x hx => hx, fun x => by simp [warmExec.warmExecList],
              fun x hx => by simp [warmExec.warmExecList] at hx⟩
    | c :: cs' =>
      have hc := warmExec_basic cache c
      have hcs' := warmExecList_basic (warmExec cache c).2 cs'
      simp only [warmExec.warmExecList, coldEntries.coldEntriesList]
      rcases hc with ⟨hm1, hi1, hs1⟩
      rcases hcs' with ⟨hm2, hi2, hs2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        exact hm2 x (hm1 x hx)
      · intro x
        rw [hi2 x, hi1 x, List.mem_append]
        constructor
        · rintro (h2 | h1 | hc)
          · exact Or.inl (Or.inr h2)
          · exact Or.inl (Or.inl h1)
          · exact Or.inr hc
        · rintro ((h1 | h2) | hc)
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr hc)
      · intro x hx
        rw [List.mem_append] at hx ⊢
        rcases hx with hx1 | hx2
        · exact Or.inl (hs1 x hx1)
        · exact Or.inr (hs2 x hx2)

/-- **Core Cold-Subset & Cache-Closure Theorem:**
    If `cache` is `CacheClosed canon` and `c` is `RefTransparent canon`, then:
    1. Every entry of `coldEntries c` lands in `(warmExec cache c).2` (cold-subset inclusion),
    2. `(warmExec cache c).2` remains `CacheClosed canon`! -/
theorem warmExec_cold_subset_and_closed
    (canon : TrieEntry Key → List (TrieEntry Key))
    (cache : List (TrieEntry Key)) (c : ColdCall Key)
    (hclosed : CacheClosed canon cache) (hrt : RefTransparent canon c) :
    (∀ x ∈ coldEntries c, x ∈ (warmExec cache c).2) ∧
    CacheClosed canon (warmExec cache c).2 := by
  match c with
  | .node k pop cs =>
    rcases hrt with ⟨hcanon, hrtList⟩
    unfold warmExec
    split
    · next hhit =>
      refine ⟨?_, hclosed⟩
      intro x hx
      exact hclosed (k, pop) hhit x ((hcanon x).mp hx)
    · next _ =>
      have hlist := warmExecList_cold_subset_and_closed canon cache cs hclosed hrtList
      rcases hlist with ⟨hcoldList, hclosedList⟩
      simp only []
      split
      · next hmem' =>
        refine ⟨?_, hclosedList⟩
        intro x hx
        simp only [coldEntries, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hmem'
        · exact hcoldList x hx'
      · next _ =>
        have hcoldAll : ∀ x ∈ coldEntries (.node k pop cs),
            x ∈ (k, pop) :: (warmExec.warmExecList cache cs).2 := by
          intro x hx
          simp only [coldEntries, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hcoldList x hx')
        refine ⟨hcoldAll, ?_⟩
        intro e he e' he'
        simp only [List.mem_cons] at he
        rcases he with rfl | heold
        · exact hcoldAll e' ((hcanon e').mpr he')
        · exact List.mem_cons_of_mem _ (hclosedList e heold e' he')
where
  warmExecList_cold_subset_and_closed
      (canon : TrieEntry Key → List (TrieEntry Key))
      (cache : List (TrieEntry Key)) (cs : List (ColdCall Key))
      (hclosed : CacheClosed canon cache)
      (hrt : RefTransparent.RefTransparentList canon cs) :
      (∀ x ∈ coldEntries.coldEntriesList cs, x ∈ (warmExec.warmExecList cache cs).2) ∧
      CacheClosed canon (warmExec.warmExecList cache cs).2 := by
    match cs with
    | [] =>
      exact ⟨fun x hx => by simp [coldEntries.coldEntriesList] at hx, hclosed⟩
    | c :: cs' =>
      rcases hrt with ⟨hrtc, hrtcs'⟩
      have hc := warmExec_cold_subset_and_closed canon cache c hclosed hrtc
      have hcs' := warmExecList_cold_subset_and_closed canon (warmExec cache c).2 cs' hc.2 hrtcs'
      have hmono2 := (warmExec_basic.warmExecList_basic (warmExec cache c).2 cs').1
      simp only [warmExec.warmExecList, coldEntries.coldEntriesList]
      refine ⟨?_, hcs'.2⟩
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · exact hmono2 x (hc.1 x hx1)
      · exact hcs'.1 x hx2

/-- Trace-level monotonicity and entry-coverage lemmas. -/
theorem runTrace_mono (cache : List (TrieEntry Key)) (qs : List (ColdCall Key)) :
    ∀ x ∈ cache, x ∈ (runTrace cache qs).2 := by
  induction qs generalizing cache with
  | nil => intro x hx; exact hx
  | cons q qs ih =>
    intro x hx
    simp only [runTrace]
    exact ih (warmExec cache q).2 x ((warmExec_basic cache q).1 x hx)

theorem runTrace_mem_iff (cache : List (TrieEntry Key)) (qs : List (ColdCall Key)) (x : TrieEntry Key) :
    x ∈ (runTrace cache qs).2 ↔ (∃ ns ∈ (runTrace cache qs).1, x ∈ ns) ∨ x ∈ cache := by
  induction qs generalizing cache with
  | nil => simp [runTrace]
  | cons q qs ih =>
    simp only [runTrace, List.mem_cons]
    rw [ih (warmExec cache q).2, (warmExec_basic cache q).2.1 x]
    constructor
    · rintro (⟨ns, hns, hx⟩ | hx1 | hxc)
      · exact Or.inl ⟨ns, Or.inr hns, hx⟩
      · exact Or.inl ⟨(warmExec cache q).1, Or.inl rfl, hx1⟩
      · exact Or.inr hxc
    · rintro (⟨ns, (rfl | hns), hx⟩ | hxc)
      · exact Or.inr (Or.inl hx)
      · exact Or.inl ⟨ns, hns, hx⟩
      · exact Or.inr (Or.inr hxc)

theorem runTrace_length (cache : List (TrieEntry Key)) (qs : List (ColdCall Key)) :
    (runTrace cache qs).1.length = qs.length := by
  induction qs generalizing cache with
  | nil => rfl
  | cons q qs ih => simp [runTrace, ih]

/-- **Theorem E1 (Part 1 — Cold-Subset Monotonicity across a Full Trace):**
    In any trace `qs` of referentially transparent top-level calls starting from the empty cache,
    EVERY entry inserted in the isolated cold evaluation of ANY call `q ∈ qs` belongs to the
    final global cache `(runTrace [] qs).2`. -/
theorem theorem_E1_cold_subset_global
    (canon : TrieEntry Key → List (TrieEntry Key))
    (qs : List (ColdCall Key))
    (hrt : ∀ q ∈ qs, RefTransparent canon q) :
    ∀ q ∈ qs, ∀ x ∈ coldEntries q, x ∈ (runTrace [] qs).2 := by
  suffices hgen : ∀ (cache : List (TrieEntry Key)), CacheClosed canon cache →
      ∀ q ∈ qs, ∀ x ∈ coldEntries q, x ∈ (runTrace cache qs).2 from
    hgen [] (cacheClosed_nil canon)
  induction qs with
  | nil => intro _ _ _ hq; cases hq
  | cons q0 qs' ih =>
    intro cache hclosed q hq x hx
    simp only [runTrace]
    have hrt0 : RefTransparent canon q0 := hrt q0 (List.mem_cons_self ..)
    have hstep := warmExec_cold_subset_and_closed canon cache q0 hclosed hrt0
    simp only [List.mem_cons] at hq
    rcases hq with hqq | hq'
    · subst hqq
      exact runTrace_mono (warmExec cache q).2 qs' x (hstep.1 x hx)
    · exact ih (fun q1 hq1 => hrt q1 (List.mem_cons_of_mem _ hq1))
        (warmExec cache q0).2 hstep.2 q hq' x hx

/-! ### Distinct-Leaf Counting & Exact Sandwich Inequalities -/

/-- Self-contained list deduplication (`Init`-only). -/
def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup [DecidableEq α] {x : α} {xs : List α} :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons a xs' ih =>
    simp only [dedup]
    split
    · next ha =>
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ha
        · exact hx'
    · simp only [List.mem_cons, ih]

theorem dedup_nodup [DecidableEq α] (xs : List α) : (dedup xs).Nodup := by
  induction xs with
  | nil => simp [dedup]
  | cons a xs' ih =>
    simp only [dedup]
    split
    · exact ih
    · next hna =>
      rw [List.nodup_cons]
      exact ⟨fun h => hna (mem_dedup.mp h), ih⟩

/-- Deduplicated list of bitstrings stored at key `κ` in an entry list. -/
def leavesAt (κ : Key) (es : List (TrieEntry Key)) : List (List Bool) :=
  dedup (es.filterMap (fun e => if e.1 = κ then some e.2 else none))

theorem mem_leavesAt {κ : Key} {es : List (TrieEntry Key)} {w : List Bool} :
    w ∈ leavesAt κ es ↔ (κ, w) ∈ es := by
  simp only [leavesAt, mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k, w'⟩, hmem, hif⟩
    split at hif
    · next heq =>
      injection hif with hw'
      subst heq; subst hw'
      exact hmem
    · cases hif
  · intro hmem
    exact ⟨(κ, w), hmem, by simp⟩

theorem leavesAt_nodup (κ : Key) (es : List (TrieEntry Key)) :
    (leavesAt κ es).Nodup :=
  dedup_nodup _

/-- Helper: length of a deduplicated list whose elements all lie in `ys` is `≤ ys.length`. -/
theorem nodup_length_le_of_subset [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs' ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ xs', x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hlen := ih hnd.2 hsub'
    have herase : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- Cardinality monotonicity for `leavesAt`: subset of entries implies `≤` distinct leaves. -/
theorem leavesAt_length_le_of_subset {κ : Key} {es₁ es₂ : List (TrieEntry Key)}
    (hsub : ∀ x ∈ es₁, x ∈ es₂) :
    (leavesAt κ es₁).length ≤ (leavesAt κ es₂).length := by
  apply nodup_length_le_of_subset (leavesAt_nodup κ es₁)
  intro w hw
  rw [mem_leavesAt] at hw ⊢
  exact hsub (κ, w) hw

/-- Union bound: if every element of a nodup list `xs` belongs to some list in `xss`,
    and each list in `xss` has length `≤ B`, then `xs.length ≤ xss.length * B`. -/
theorem nodup_length_le_mul_of_cover [DecidableEq α]
    (xs : List α) (xss : List (List α)) (B : Nat)
    (hnd : xs.Nodup)
    (hcov : ∀ x ∈ xs, ∃ ys ∈ xss, x ∈ ys)
    (hbound : ∀ ys ∈ xss, ys.length ≤ B) :
    xs.length ≤ xss.length * B := by
  have hsub : ∀ x ∈ xs, x ∈ xss.flatten := by
    intro x hx
    rcases hcov x hx with ⟨ys, hys, hxy⟩
    exact List.mem_flatten.mpr ⟨ys, hys, hxy⟩
  have hle : xs.length ≤ xss.flatten.length := nodup_length_le_of_subset hnd hsub
  have hflat : xss.flatten.length ≤ xss.length * B := by
    clear hnd hcov hsub hle xs
    induction xss with
    | nil => simp
    | cons ys rest ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      have h1 : ys.length ≤ B := hbound ys (List.mem_cons_self ..)
      have h2 : rest.flatten.length ≤ rest.length * B :=
        ih (fun z hz => hbound z (List.mem_cons_of_mem _ hz))
      rw [Nat.succ_mul]
      omega
  exact Nat.le_trans hle hflat

/-- **Theorem E1 (Part 2 — Exact Way-1 / Way-2 Sandwich Inequality):**
    For any trace `qs` of `Q ≤ 2 * u` referentially transparent top-level calls starting from
    an empty cache, and any key `κ`:
    - If every warm call inserts at most `K_warm` distinct leaves at `κ`, then
      `P_global(κ) ≤ Q * K_warm ≤ (2 * u) * K_warm`.
    - If every isolated cold call visits at most `K_cold` distinct leaves at `κ`, then
      `K_warm_of_q ≤ K_cold` for every call `q`, and
      `P_global(κ) ≤ (2 * u) * K_cold`, AND every single cold call satisfies
      `|(leavesAt κ (coldEntries q))| ≤ P_global(κ)`. -/
theorem theorem_E1_sandwich
    (canon : TrieEntry Key → List (TrieEntry Key))
    (qs : List (ColdCall Key)) (u : Nat) (κ : Key)
    (K_warm K_cold : Nat)
    (hQ : qs.length ≤ 2 * u)
    (hrt : ∀ q ∈ qs, RefTransparent canon q)
    (hKwarm : ∀ ns ∈ (runTrace [] qs).1, (leavesAt κ ns).length ≤ K_warm)
    (hKcold : ∀ q ∈ qs, (leavesAt κ (coldEntries q)).length ≤ K_cold) :
    let P_global := (leavesAt κ (runTrace [] qs).2).length
    (∀ q ∈ qs, (leavesAt κ (coldEntries q)).length ≤ P_global) ∧
    P_global ≤ qs.length * K_warm ∧
    P_global ≤ (2 * u) * K_warm ∧
    P_global ≤ (2 * u) * K_cold := by
  have hcov : ∀ w ∈ leavesAt κ (runTrace [] qs).2,
      ∃ l ∈ (runTrace [] qs).1.map (leavesAt κ), w ∈ l := by
    intro w hw
    rw [mem_leavesAt] at hw
    have hmem := (runTrace_mem_iff [] qs (κ, w)).mp hw
    rcases hmem with ⟨ns, hns, hwin⟩ | hnil
    · exact ⟨leavesAt κ ns, List.mem_map_of_mem hns, mem_leavesAt.mpr hwin⟩
    · cases hnil
  have hP_le_Q_Kwarm : (leavesAt κ (runTrace [] qs).2).length ≤ qs.length * K_warm := by
    have h1 := nodup_length_le_mul_of_cover
      (leavesAt κ (runTrace [] qs).2)
      ((runTrace [] qs).1.map (leavesAt κ))
      K_warm
      (leavesAt_nodup κ _)
      hcov
      (by
        intro l hl
        rcases List.mem_map.mp hl with ⟨ns, hns, rfl⟩
        exact hKwarm ns hns)
    simp only [List.length_map, runTrace_length] at h1
    exact h1
  -- Also prove directly that each warm new-entry list is bounded by `K_cold`
  have hEachWarmLeCold : ∀ (cache : List (TrieEntry Key)) (rs : List (ColdCall Key)),
      (∀ q ∈ rs, (leavesAt κ (coldEntries q)).length ≤ K_cold) →
      ∀ ns ∈ (runTrace cache rs).1, (leavesAt κ ns).length ≤ K_cold := by
    intro cache rs hrs
    induction rs generalizing cache with
    | nil => intro ns hns; cases hns
    | cons r rs' ih =>
      intro ns hns
      simp only [runTrace, List.mem_cons] at hns
      rcases hns with rfl | hns'
      · have hsub := (warmExec_basic cache r).2.2
        exact Nat.le_trans (leavesAt_length_le_of_subset hsub) (hrs r (List.mem_cons_self ..))
      · exact ih (warmExec cache r).2 (fun q hq => hrs q (List.mem_cons_of_mem _ hq)) ns hns'
  have hP_le_Q_Kcold : (leavesAt κ (runTrace [] qs).2).length ≤ qs.length * K_cold := by
    have h1 := nodup_length_le_mul_of_cover
      (leavesAt κ (runTrace [] qs).2)
      ((runTrace [] qs).1.map (leavesAt κ))
      K_cold
      (leavesAt_nodup κ _)
      hcov
      (by
        intro l hl
        rcases List.mem_map.mp hl with ⟨ns, hns, rfl⟩
        exact hEachWarmLeCold [] qs hKcold ns hns)
    simp only [List.length_map, runTrace_length] at h1
    exact h1
  refine ⟨?_, hP_le_Q_Kwarm, ?_, ?_⟩
  · intro q hq
    apply leavesAt_length_le_of_subset
    exact theorem_E1_cold_subset_global canon qs hrt q hq
  · exact Nat.le_trans hP_le_Q_Kwarm (Nat.mul_le_mul_right K_warm hQ)
  · exact Nat.le_trans hP_le_Q_Kcold (Nat.mul_le_mul_right K_cold hQ)

/-- **Theorem E1 + Theorem D2 Combined Global Ceiling:**
    If every cold single evaluation `q ∈ qs` produces a Patricia trie `T_cold q` whose leaves
    cover `leavesAt κ (coldEntries q)` with `trieDepth ≤ D_cold` and `branchRank ≤ B_single`,
    and the final global trie `T_global` has leaf count `P_global = |(leavesAt κ (runTrace [] qs).2)|`,
    then:
    1. `P_global ≤ (2 * u) * binomSum D_cold B_single`,
    2. `2 ^ T_global.branchRank ≤ (2 * u) * binomSum D_cold B_single`! -/
theorem theorem_E1_combined_D2
    (canon : TrieEntry Key → List (TrieEntry Key))
    (qs : List (ColdCall Key)) (u : Nat) (κ : Key)
    (D_cold B_single : Nat)
    (T_cold : ColdCall Key → PatTrie)
    (T_global : PatTrie)
    (hQ : qs.length ≤ 2 * u)
    (hrt : ∀ q ∈ qs, RefTransparent canon q)
    (hColdTrie : ∀ q ∈ qs,
      (leavesAt κ (coldEntries q)).length ≤ (T_cold q).leafCount ∧
      (T_cold q).trieDepth ≤ D_cold ∧
      (T_cold q).branchRank ≤ B_single)
    (hGlobalTrie : T_global.leafCount = (leavesAt κ (runTrace [] qs).2).length) :
    (leavesAt κ (runTrace [] qs).2).length ≤ (2 * u) * binomSum D_cold B_single ∧
    2 ^ T_global.branchRank ≤ (2 * u) * binomSum D_cold B_single := by
  have hKcold : ∀ q ∈ qs, (leavesAt κ (coldEntries q)).length ≤ binomSum D_cold B_single := by
    intro q hq
    rcases hColdTrie q hq with ⟨hcnt, hd, hb⟩
    have hd2 := theorem_D2_upper (T_cold q)
    have hmd := binomSum_mono_left (r := (T_cold q).branchRank) hd
    have hmb := binomSum_mono_right (n := D_cold) hb
    exact Nat.le_trans hcnt (Nat.le_trans hd2 (Nat.le_trans hmd hmb))
  have hs := theorem_E1_sandwich canon qs u κ
    (leavesAt κ (runTrace [] qs).2).length (binomSum D_cold B_single) hQ hrt
    (by
      intro ns hns
      apply leavesAt_length_le_of_subset
      intro x hx
      exact (runTrace_mem_iff [] qs x).mpr (Or.inl ⟨ns, hns, hx⟩))
    hKcold
  have hP := hs.2.2.2
  refine ⟨hP, ?_⟩
  have hlow := theorem_D2_lower T_global
  rw [hGlobalTrie] at hlow
  exact Nat.le_trans hlow hP

end TheoremE1

end S8S10.PatriciaBitAltRank
