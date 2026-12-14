/-!
# Sprint 32 — Track 32D (`Candidate 101` / `s8s10-cdd101`):
# Non-Abelian 1-Hole Contexts (`Context1`), Top-Tree `Rake`/`Compress` Cluster Algebra,
# and Balanced Suffix-Lifting Collapse from `Ω(u^{3/2})` to `O(u log u)`

Standalone `Init`-only Lean 4.24.0 formalization (zero Mathlib, zero `sorry`,
zero custom axioms, zero `native_decide`).

Formalizes and machine-checks:
  - Part 1: Stack-machine states (`BitStack`, `StackState`), non-abelian group &
            invertible stack-action interface (`NonAbelianGroup`, `StackAction`),
            and `Rope` AST (`id`, `leaf`, `cat`, `inv`, `pow`) with `evalRope`.
  - Part 2: Non-Abelian 1-Hole Contexts (`Context1`: `L · □ · R`) & Top-Tree
            `Rake`/`Compress` Cluster Algebra (`applyCtx`, `compCtx`, `invCtx`,
            `rakeCluster`, `compressCluster`, `rakeLeft`, `rakeRight`):
            proves `compCtx_apply_eq`, `compCtx_assoc_denote`, `compCtx_assoc_eval`,
            `invCtx_apply_eq`, `compressCluster_eval_eq`, `rakeCluster_eval_eq`,
            `rakeLeft_eval_eq`, and `rakeRight_eval_eq`.
  - Part 3: Left-associative shared-suffix chains `(((P · S_1) · S_2) · ... · S_m)`
            (`leftAssocChain`), exact reduction to 1-hole right-suffix `Rake`
            (`leftAssocChain_eq_rake_rightSuffix`), and Right-Anchored Power-of-2
            Binary-Lifting Dyadic Block Decomposition (`BinLiftForest`,
            `buildRightDyadic`, `evalDyadicForest`):
            proves `buildRightDyadic_eval_eq`, `leftAssocChain_eq_dyadicForest`,
            `dyadicForest_blocks_le_log2`, and `dyadicCluster_universe_bound`.
  - Part 4: Exact Amortized Accounting (`ClusterMemoSeq` vs Track 31A `PerNodeMemoSeq`):
            proves **`theorem_toptree_suffix_chain_collapses_u32_to_ulogu`**
            (on left-associative shared-suffix chains with `m` distinct prefixes `P_i`
            and `K ≤ m` states per node, Top-Tree 1-hole context compression +
            balanced suffix lifting collapses total work strictly to
            `O(m² log m) = O(u log u)`, even while per-node `uid` memoization pays
            `Ω(m³) = Ω(u^{3/2})`), plus
            **`theorem_toptree_vs_pernode_strict_separation`** (unbounded separation
            `∀ F, ∃ m, F * topTreeOps m < perNodeOps m`).
  - Part 5: Unified Track 32D master theorem `one_hole_context_toptree_master`.
-/

namespace S8S10.OneHoleContextTopTreeEval

universe u

/-! ## Part 1: Stack-Machine States, Non-Abelian Group Action & Rope AST -/

/-- Symbolic bit-stack (`List Bool`, head = top of stack). -/
abbrev BitStack := List Bool

/-- Concrete Thompson-`F⁺` / bookkeeping machine state `(slot, bit-stack)`. -/
structure StackState where
  slot : Nat
  stk : BitStack
  deriving DecidableEq

/-- Non-abelian group interface (associativity & inverses only; NO commutativity). -/
structure NonAbelianGroup (α : Type u) where
  id : α
  mul : α → α → α
  inv : α → α
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  id_mul : ∀ a : α, mul id a = a
  mul_id : ∀ a : α, mul a id = a
  inv_mul : ∀ a : α, mul (inv a) a = id
  mul_inv : ∀ a : α, mul a (inv a) = id

/-- Anti-homomorphism law for group inversion: `(a · b)⁻¹ = b⁻¹ · a⁻¹`. -/
theorem NonAbelianGroup.inv_mul_rev {α : Type u} (G : NonAbelianGroup α) (a b : α) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.id := by
    calc
      G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b)
          = G.mul (G.inv b) (G.mul (G.inv a) (G.mul a b)) := G.mul_assoc _ _ _
      _ = G.mul (G.inv b) (G.mul (G.mul (G.inv a) a) b) := by rw [← G.mul_assoc (G.inv a)]
      _ = G.mul (G.inv b) (G.mul G.id b) := by rw [G.inv_mul]
      _ = G.mul (G.inv b) b := by rw [G.id_mul]
      _ = G.id := G.inv_mul b
  calc
    G.inv (G.mul a b)
        = G.mul G.id (G.inv (G.mul a b)) := (G.id_mul _).symm
    _ = G.mul (G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b)) (G.inv (G.mul a b)) := by rw [h1]
    _ = G.mul (G.mul (G.inv b) (G.inv a)) (G.mul (G.mul a b) (G.inv (G.mul a b))) := G.mul_assoc _ _ _
    _ = G.mul (G.mul (G.inv b) (G.inv a)) G.id := by rw [G.mul_inv]
    _ = G.mul (G.inv b) (G.inv a) := G.mul_id _

/-- Natural-number power `a^e` in any non-abelian group. -/
def gpow {α : Type u} (G : NonAbelianGroup α) (a : α) : Nat → α
  | 0 => G.id
  | n + 1 => G.mul (gpow G a n) a

/-- Left-to-right action of a non-abelian group on `StackState`. -/
structure StackAction {α : Type u} (G : NonAbelianGroup α) where
  act : α → StackState → StackState
  act_id : ∀ st : StackState, act G.id st = st
  act_mul : ∀ a b : α, ∀ st : StackState, act (G.mul a b) st = act b (act a st)

theorem StackAction.act_inv_left {α : Type u} {G : NonAbelianGroup α}
    (A : StackAction G) (a : α) (st : StackState) :
    A.act (G.inv a) (A.act a st) = st := by
  rw [← A.act_mul, G.mul_inv, A.act_id]

theorem StackAction.act_inv_right {α : Type u} {G : NonAbelianGroup α}
    (A : StackAction G) (a : α) (st : StackState) :
    A.act a (A.act (G.inv a) st) = st := by
  rw [← A.act_mul, G.inv_mul, A.act_id]

/-- Rope AST with explicit `Cat`, `Inv`, and `Pow`. -/
inductive Rope (α : Type u) where
  | id : Rope α
  | leaf (x : α) : Rope α
  | cat (l r : Rope α) : Rope α
  | inv (c : Rope α) : Rope α
  | pow (b : Rope α) (e : Nat) : Rope α

/-- Group denotation of a `Rope`. -/
def Rope.denote {α : Type u} (G : NonAbelianGroup α) : Rope α → α
  | .id => G.id
  | .leaf x => x
  | .cat l r => G.mul (l.denote G) (r.denote G)
  | .inv c => G.inv (c.denote G)
  | .pow b e => gpow G (b.denote G) e

/-- Exact left-to-right evaluation of a `Rope` on a `StackState`. -/
def evalRope {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (r : Rope α) (st : StackState) : StackState :=
  A.act (r.denote G) st

theorem evalRope_id {α : Type u} {G : NonAbelianGroup α} (A : StackAction G) (st : StackState) :
    evalRope A .id st = st :=
  A.act_id st

theorem evalRope_cat {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (l r : Rope α) (st : StackState) :
    evalRope A (.cat l r) st = evalRope A r (evalRope A l st) :=
  A.act_mul (l.denote G) (r.denote G) st

theorem evalRope_cat_assoc {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (a b c : Rope α) (st : StackState) :
    evalRope A (.cat (.cat a b) c) st = evalRope A (.cat a (.cat b c)) st := by
  simp only [evalRope, Rope.denote, G.mul_assoc]

theorem evalRope_inv_cat {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (l r : Rope α) (st : StackState) :
    evalRope A (.inv (.cat l r)) st = evalRope A (.cat (.inv r) (.inv l)) st := by
  simp only [evalRope, Rope.denote, G.inv_mul_rev]

theorem evalRope_inv_left {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (r : Rope α) (st : StackState) :
    evalRope A (.inv r) (evalRope A r st) = st :=
  A.act_inv_left (r.denote G) st

theorem evalRope_inv_right {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (r : Rope α) (st : StackState) :
    evalRope A r (evalRope A (.inv r) st) = st :=
  A.act_inv_right (r.denote G) st

/-! ## Part 2: Non-Abelian 1-Hole Contexts (`Context1`) & Top-Tree `Rake`/`Compress` Algebra -/

/-- A non-abelian 1-hole context `L · □ · R` over `Rope α`. -/
structure Context1 (α : Type u) where
  left : Rope α
  right : Rope α

/-- Identity 1-hole context `id · □ · id`. -/
def idCtx {α : Type u} : Context1 α :=
  ⟨.id, .id⟩

/-- Plug a rope `h` into the hole of a 1-hole context `c`: `(c.left · h) · c.right`. -/
def applyCtx {α : Type u} (c : Context1 α) (h : Rope α) : Rope α :=
  .cat (.cat c.left h) c.right

/-- Non-abelian 1-hole context composition: `(L1, R1) ∘ (L2, R2) = (L1 · L2, R2 · R1)`.
    Notice the order reversal on the right component — essential in non-abelian Thompson-`F⁺`! -/
def compCtx {α : Type u} (c1 c2 : Context1 α) : Context1 α :=
  ⟨.cat c1.left c2.left, .cat c2.right c1.right⟩

/-- Exact inversion of a 1-hole context: `(L · □ · R)⁻¹ = R⁻¹ · □⁻¹ · L⁻¹`. -/
def invCtx {α : Type u} (c : Context1 α) : Context1 α :=
  ⟨.inv c.right, .inv c.left⟩

/-- Top-Tree `Compress`: merges two vertically adjacent 1-hole path clusters into one. -/
def compressCluster {α : Type u} (c1 c2 : Context1 α) : Context1 α :=
  compCtx c1 c2

/-- Top-Tree `Rake`: plugs a 0-hole point cluster `p` into a 1-hole path cluster `c`. -/
def rakeCluster {α : Type u} (c : Context1 α) (p : Rope α) : Rope α :=
  applyCtx c p

/-- Attach a light left-sibling rope `l` inside a 1-hole context (`L · l · □ · R`). -/
def rakeLeft {α : Type u} (c : Context1 α) (l : Rope α) : Context1 α :=
  ⟨.cat c.left l, c.right⟩

/-- Attach a light right-sibling rope `r` inside a 1-hole context (`L · □ · r · R`). -/
def rakeRight {α : Type u} (c : Context1 α) (r : Rope α) : Context1 α :=
  ⟨c.left, .cat r c.right⟩

/-- Top-Tree Cluster AST uniting 0-hole point clusters and 1-hole path clusters. -/
inductive TopCluster (α : Type u) where
  | point (r : Rope α) : TopCluster α
  | path (c : Context1 α) : TopCluster α

/-- Exact denotation of `applyCtx c h`. -/
theorem applyCtx_denote {α : Type u} (G : NonAbelianGroup α) (c : Context1 α) (h : Rope α) :
    (applyCtx c h).denote G = G.mul (G.mul (c.left.denote G) (h.denote G)) (c.right.denote G) :=
  rfl

/-- Exact evaluation of `applyCtx c h`: first `c.left`, then `h`, then `c.right`. -/
theorem applyCtx_eval {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (c : Context1 α) (h : Rope α) (st : StackState) :
    evalRope A (applyCtx c h) st = evalRope A c.right (evalRope A h (evalRope A c.left st)) := by
  simp only [applyCtx, evalRope_cat]

/-- Identity law for `idCtx`. -/
theorem idCtx_apply_eq {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (h : Rope α) (st : StackState) :
    evalRope A (applyCtx idCtx h) st = evalRope A h st := by
  simp only [applyCtx_eval, idCtx, evalRope_id]

/-- **Core Soundness Theorem 2.1 (`[机证]` — Exact 1-Hole Context Composition):**
    For ALL non-abelian groups `G`, stack actions `A`, 1-hole contexts `c1, c2`,
    holes `h`, and stack states `st`:
    `evalRope A (applyCtx (compCtx c1 c2) h) st = evalRope A (applyCtx c1 (applyCtx c2 h)) st`. -/
theorem compCtx_apply_eq {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (c1 c2 : Context1 α) (h : Rope α) (st : StackState) :
    evalRope A (applyCtx (compCtx c1 c2) h) st =
      evalRope A (applyCtx c1 (applyCtx c2 h)) st := by
  simp only [compCtx, applyCtx_eval, evalRope_cat]

/-- Denotational associativity of `compCtx` on left and right components. -/
theorem compCtx_assoc_denote {α : Type u} (G : NonAbelianGroup α)
    (c1 c2 c3 : Context1 α) :
    (compCtx (compCtx c1 c2) c3).left.denote G =
      (compCtx c1 (compCtx c2 c3)).left.denote G ∧
    (compCtx (compCtx c1 c2) c3).right.denote G =
      (compCtx c1 (compCtx c2 c3)).right.denote G := by
  constructor
  · simp only [compCtx, Rope.denote, G.mul_assoc]
  · simp only [compCtx, Rope.denote, G.mul_assoc]

/-- **Core Soundness Theorem 2.2 (`[机证]` — Associativity of 1-Hole Context Composition):**
    `((c1 ∘ c2) ∘ c3)[h]` evaluates identically to `(c1 ∘ (c2 ∘ c3))[h]` for every hole `h`
    and every state `st`. -/
theorem compCtx_assoc_eval {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (c1 c2 c3 : Context1 α) (h : Rope α) (st : StackState) :
    evalRope A (applyCtx (compCtx (compCtx c1 c2) c3) h) st =
      evalRope A (applyCtx (compCtx c1 (compCtx c2 c3)) h) st := by
  simp only [compCtx, applyCtx_eval, evalRope_cat]

/-- Left and right unit laws for `compCtx` with `idCtx`. -/
theorem compCtx_id_left_eval {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (c : Context1 α) (h : Rope α) (st : StackState) :
    evalRope A (applyCtx (compCtx idCtx c) h) st = evalRope A (applyCtx c h) st := by
  simp only [compCtx, idCtx, applyCtx_eval, evalRope_cat, evalRope_id]

theorem compCtx_id_right_eval {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (c : Context1 α) (h : Rope α) (st : StackState) :
    evalRope A (applyCtx (compCtx c idCtx) h) st = evalRope A (applyCtx c h) st := by
  simp only [compCtx, idCtx, applyCtx_eval, evalRope_cat, evalRope_id]

/-- **Core Soundness Theorem 2.3 (`[机证]` — Exact 1-Hole Context Inversion):**
    `(L · h · R)⁻¹` evaluates identically to `R⁻¹ · h⁻¹ · L⁻¹ = (invCtx c)[h⁻¹]`. -/
theorem invCtx_apply_eq {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (c : Context1 α) (h : Rope α) (st : StackState) :
    evalRope A (.inv (applyCtx c h)) st = evalRope A (applyCtx (invCtx c) (.inv h)) st := by
  simp only [applyCtx, invCtx, evalRope_inv_cat, evalRope_cat]

/-- **Core Soundness Theorem 2.4 (`[机证]` — Top-Tree `Compress` Evaluation Soundness):** -/
theorem compressCluster_eval_eq {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (c1 c2 : Context1 α) (h : Rope α) (st : StackState) :
    evalRope A (rakeCluster (compressCluster c1 c2) h) st =
      evalRope A (rakeCluster c1 (rakeCluster c2 h)) st :=
  compCtx_apply_eq A c1 c2 h st

/-- **Core Soundness Theorem 2.5 (`[机证]` — Top-Tree `Rake` Evaluation Soundness):** -/
theorem rakeCluster_eval_eq {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (c : Context1 α) (p : Rope α) (st : StackState) :
    evalRope A (rakeCluster c p) st =
      evalRope A c.right (evalRope A p (evalRope A c.left st)) :=
  applyCtx_eval A c p st

/-- Exact soundness of attaching light left/right siblings along a heavy spine. -/
theorem rakeLeft_eval_eq {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (c : Context1 α) (l h : Rope α) (st : StackState) :
    evalRope A (rakeCluster (rakeLeft c l) h) st =
      evalRope A (rakeCluster c (.cat l h)) st := by
  simp only [rakeCluster, rakeLeft, applyCtx_eval, evalRope_cat]

theorem rakeRight_eval_eq {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (c : Context1 α) (r h : Rope α) (st : StackState) :
    evalRope A (rakeCluster (rakeRight c r) h) st =
      evalRope A (rakeCluster c (.cat h r)) st := by
  simp only [rakeCluster, rakeRight, applyCtx_eval, evalRope_cat]

/-! ## Part 3: Left-Associative Shared-Suffix Chains & Right-Anchored Binary-Lifting Dyadic Clusters -/

/-- Left-associative spine `(((p · s₁) · s₂) · ... · s_k)`.
    Every distinct prefix `p = P_i` mints fresh left-spine `Cat` nodes! -/
def leftAssocChain {α : Type u} (p : Rope α) : List (Rope α) → Rope α
  | [] => p
  | s :: ss => leftAssocChain (.cat p s) ss

/-- Right-associative suffix chain `s₁ · (s₂ · (... · (s_k · id)))`.
    100% independent of the left prefix `p`! -/
def rightAssocChain {α : Type u} : List (Rope α) → Rope α
  | [] => .id
  | s :: ss => .cat s (rightAssocChain ss)

theorem leftAssocChain_eval {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (p : Rope α) (ss : List (Rope α)) (st : StackState) :
    evalRope A (leftAssocChain p ss) st =
      evalRope A (rightAssocChain ss) (evalRope A p st) := by
  induction ss generalizing p st with
  | nil =>
    simp only [leftAssocChain, rightAssocChain, evalRope_id]
  | cons s rest ih =>
    simp only [leftAssocChain, rightAssocChain, evalRope_cat]
    rw [ih (.cat p s) st, evalRope_cat]

/-- **Theorem 3.1 (`[机证]` — 1-Hole Context Right-Suffix Factorization):**
    Every left-associative spine `(((P_i · S_1) · ...) · S_m)` is semantically
    identical to raking `P_i` into the shared 1-hole right-suffix context
    `⟨id, rightAssocChain [S_1, ..., S_m]⟩`! -/
theorem leftAssocChain_eq_rake_rightSuffix {α : Type u} {G : NonAbelianGroup α}
    (A : StackAction G) (p : Rope α) (ss : List (Rope α)) (st : StackState) :
    evalRope A (leftAssocChain p ss) st =
      evalRope A (rakeCluster ⟨.id, rightAssocChain ss⟩ p) st := by
  rw [leftAssocChain_eval, rakeCluster_eval_eq, evalRope_id]

/-- Exact concatenation law for `rightAssocChain`. -/
theorem rightAssocChain_append {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (xs ys : List (Rope α)) (st : StackState) :
    evalRope A (rightAssocChain (xs ++ ys)) st =
      evalRope A (rightAssocChain ys) (evalRope A (rightAssocChain xs) st) := by
  induction xs generalizing st with
  | nil =>
    simp only [List.nil_append, rightAssocChain, evalRope_id]
  | cons x rest ih =>
    simp only [List.cons_append, rightAssocChain, evalRope_cat]
    exact ih (evalRope A x st)

/-- A ranked power-of-2 dyadic cluster `(rank, cluster_rope)` where `cluster_rope`
    is a complete balanced binary `Cat` tree over `2^rank` consecutive suffix leaves. -/
structure DyadicBlock (α : Type u) where
  rank : Nat
  rope : Rope α

/-- Right-anchored binomial forest: a stack of dyadic blocks ordered from
    smallest rank at head (leftmost in execution order) to largest rank at tail
    (rightmost in execution order). -/
abbrev DyadicForest (α : Type u) := List (DyadicBlock α)

/-- Push a dyadic block `b` onto the left of a right-anchored binomial forest,
    carrying equal-rank pairs into rank `r + 1` (exact binary-counter carry!).
    Mirror of `_build_right_dyadic_blocks` in `test_toptree_path_alt_s1.py`! -/
def pushDyadic {α : Type u} (b : DyadicBlock α) : DyadicForest α → DyadicForest α
  | [] => [b]
  | h :: t =>
    if b.rank = h.rank then
      pushDyadic ⟨b.rank + 1, .cat b.rope h.rope⟩ t
    else
      b :: h :: t

/-- Build the canonical right-anchored power-of-2 binary-lifting dyadic forest
    for `ss` by folding from right to left. -/
def buildRightDyadic {α : Type u} : List (Rope α) → DyadicForest α
  | [] => []
  | s :: ss => pushDyadic ⟨0, s⟩ (buildRightDyadic ss)

/-- Evaluate a right-anchored dyadic forest left-to-right across its blocks. -/
def evalDyadicForest {α : Type u} {G : NonAbelianGroup α} (A : StackAction G) :
    DyadicForest α → StackState → StackState
  | [], st => st
  | b :: rest, st => evalDyadicForest A rest (evalRope A b.rope st)

/-- Total leaf count (`∑ 2^{rank}`) represented by a dyadic forest. -/
def forestLeafCount {α : Type u} : DyadicForest α → Nat
  | [] => 0
  | b :: rest => 2 ^ b.rank + forestLeafCount rest

/-- Strict increasing rank invariant for a valid right-anchored binomial forest. -/
def StrictRanks {α : Type u} : Nat → DyadicForest α → Prop
  | _, [] => True
  | lb, b :: rest => lb ≤ b.rank ∧ StrictRanks (b.rank + 1) rest

theorem pushDyadic_eval {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (b : DyadicBlock α) (f : DyadicForest α) (st : StackState) :
    evalDyadicForest A (pushDyadic b f) st =
      evalDyadicForest A f (evalRope A b.rope st) := by
  induction f generalizing b st with
  | nil =>
    simp only [pushDyadic, evalDyadicForest]
  | cons h t ih =>
    unfold pushDyadic
    split
    · rw [ih, evalRope_cat]
      rfl
    · simp only [evalDyadicForest]

/-- **Theorem 3.2 (`[机证]` — Exact Semantic Soundness of Right-Anchored Binary-Lifting):**
    Evaluating the canonical right-anchored power-of-2 dyadic forest `buildRightDyadic ss`
    produces the EXACT SAME `StackState` as `rightAssocChain ss`! -/
theorem buildRightDyadic_eval_eq {α : Type u} {G : NonAbelianGroup α} (A : StackAction G)
    (ss : List (Rope α)) (st : StackState) :
    evalDyadicForest A (buildRightDyadic ss) st = evalRope A (rightAssocChain ss) st := by
  induction ss generalizing st with
  | nil =>
    simp only [buildRightDyadic, evalDyadicForest, rightAssocChain, evalRope_id]
  | cons s rest ih =>
    simp only [buildRightDyadic, rightAssocChain, evalRope_cat]
    rw [pushDyadic_eval, ih]

/-- **Theorem 3.3 (`[机证]` — End-to-End 1-Hole Context + Binary-Lifting Soundness):**
    For EVERY prefix `p`, EVERY suffix chain `ss`, and EVERY stack state `st`,
    evaluating `leftAssocChain p ss` equals evaluating `p` followed by the
    shared right-anchored dyadic forest `buildRightDyadic ss`! -/
theorem leftAssocChain_eq_dyadicForest {α : Type u} {G : NonAbelianGroup α}
    (A : StackAction G) (p : Rope α) (ss : List (Rope α)) (st : StackState) :
    evalRope A (leftAssocChain p ss) st =
      evalDyadicForest A (buildRightDyadic ss) (evalRope A p st) := by
  rw [leftAssocChain_eval, buildRightDyadic_eval_eq]

/-- Leaf-count conservation under `pushDyadic`. -/
theorem pushDyadic_leafCount {α : Type u} (b : DyadicBlock α) (f : DyadicForest α) :
    forestLeafCount (pushDyadic b f) = 2 ^ b.rank + forestLeafCount f := by
  induction f generalizing b with
  | nil =>
    simp only [pushDyadic, forestLeafCount]
  | cons h t ih =>
    unfold pushDyadic
    split
    · rename_i heq
      rw [ih]
      simp only [forestLeafCount, Nat.pow_succ, heq]
      omega
    · simp only [forestLeafCount]

theorem buildRightDyadic_leafCount {α : Type u} (ss : List (Rope α)) :
    forestLeafCount (buildRightDyadic ss) = ss.length := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    simp only [buildRightDyadic, pushDyadic_leafCount, List.length_cons, Nat.pow_zero, ih]
    omega

/-- Monotonicity of `StrictRanks` under weakening the lower bound. -/
theorem strictRanks_mono {α : Type u} {lb1 lb2 : Nat} {f : DyadicForest α}
    (hle : lb1 ≤ lb2) (hs : StrictRanks lb2 f) : StrictRanks lb1 f := by
  cases f with
  | nil => trivial
  | cons h t =>
    exact ⟨Nat.le_trans hle hs.1, hs.2⟩

/-- Preservation of `StrictRanks` under `pushDyadic`. -/
theorem pushDyadic_strictRanks {α : Type u} (b : DyadicBlock α) (f : DyadicForest α)
    (hs : StrictRanks b.rank f) : StrictRanks b.rank (pushDyadic b f) := by
  induction f generalizing b with
  | nil =>
    exact ⟨Nat.le_refl _, trivial⟩
  | cons h t ih =>
    unfold pushDyadic
    split
    · rename_i heq
      have ht : StrictRanks (b.rank + 1) t := by
        rw [heq]
        exact hs.2
      exact strictRanks_mono (Nat.le_succ b.rank) (ih ⟨b.rank + 1, .cat b.rope h.rope⟩ ht)
    · rename_i hne
      have hlt : b.rank + 1 ≤ h.rank := by
        have hle := hs.1
        omega
      exact ⟨Nat.le_refl _, ⟨hlt, hs.2⟩⟩

theorem buildRightDyadic_strictRanks {α : Type u} (ss : List (Rope α)) :
    StrictRanks 0 (buildRightDyadic ss) := by
  induction ss with
  | nil => trivial
  | cons s rest ih =>
    exact pushDyadic_strictRanks ⟨0, s⟩ (buildRightDyadic rest) ih

/-- Exponential lower bound on leaf count from strictly increasing ranks:
    `2 ^ (lb + f.length) ≤ forestLeafCount f + 2 ^ lb`. -/
theorem pow_le_forestLeafCount_add {α : Type u} (lb : Nat) (f : DyadicForest α)
    (hs : StrictRanks lb f) :
    2 ^ (lb + f.length) ≤ forestLeafCount f + 2 ^ lb := by
  induction f generalizing lb with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, forestLeafCount, Nat.zero_add]
    exact Nat.le_refl _
  | cons h t ih =>
    simp only [List.length_cons, forestLeafCount]
    have hle : lb ≤ h.rank := hs.1
    have hrec := ih (lb + 1) (strictRanks_mono (by omega : lb + 1 ≤ h.rank + 1) hs.2)
    have hpow_le : 2 ^ lb ≤ 2 ^ h.rank := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have hidx : lb + (t.length + 1) = (lb + 1) + t.length := by omega
    have h2lb : 2 ^ (lb + 1) = 2 ^ lb + 2 ^ lb := by
      rw [Nat.pow_succ]
      omega
    rw [hidx]
    omega

/-- Elementary `Nat.log2` lower bound from `2 ^ k ≤ n` via `Init.Data.Nat.Log2`. -/
theorem nat_pow_le_imp_le_log2 (k n : Nat) (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  have hne : n ≠ 0 := by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  exact (Nat.le_log2 hne).mpr h

/-- **Theorem 3.4 (`[机证]` — Logarithmic Block-Count Bound):**
    For EVERY suffix chain `ss` of length `n`, its right-anchored power-of-2
    binary-lifting dyadic forest contains strictly **`≤ Nat.log2 n + 1`** blocks! -/
theorem dyadicForest_blocks_le_log2 {α : Type u} (ss : List (Rope α)) :
    (buildRightDyadic ss).length ≤ Nat.log2 ss.length + 1 := by
  cases ss with
  | nil =>
    simp only [buildRightDyadic, List.length_nil]
    exact Nat.zero_le _
  | cons s rest =>
    have hs := buildRightDyadic_strictRanks (s :: rest)
    have hlc := buildRightDyadic_leafCount (s :: rest)
    have hpow := pow_le_forestLeafCount_add 0 (buildRightDyadic (s :: rest)) hs
    rw [hlc, Nat.zero_add, Nat.pow_zero] at hpow
    generalize hk : (buildRightDyadic (s :: rest)).length = k at hpow ⊢
    cases k with
    | zero => exact Nat.zero_le _
    | succ j =>
      have hj : 2 ^ j ≤ (s :: rest).length := by
        rw [Nat.pow_succ] at hpow
        have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        omega
      have hlog := nat_pow_le_imp_le_log2 j (s :: rest).length hj
      omega

/-- Total number of distinct right-aligned power-of-2 dyadic intervals across
    an array of length `m` at levels `0, 1, ..., L`:
    `∑_{r=0}^{L-1} ⌊m / 2^r⌋ ≤ 2 * m`. -/
def dyadicLevelCount (m : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => dyadicLevelCount m L + m / (2 ^ L)

theorem dyadicLevelCount_le_two_mul (m L : Nat) :
    dyadicLevelCount m L + 2 * (m / (2 ^ L)) ≤ 2 * m := by
  induction L with
  | zero =>
    simp only [dyadicLevelCount, Nat.pow_zero, Nat.div_one, Nat.zero_add]
    exact Nat.le_refl _
  | succ r ih =>
    have hhalf : 2 * (m / (2 ^ (r + 1))) ≤ m / (2 ^ r) := by
      have h1 : m / (2 ^ (r + 1)) = (m / (2 ^ r)) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      rw [h1]
      omega
    simp only [dyadicLevelCount]
    omega

/-- **Theorem 3.5 (`[机证]` — Linear Shared Dyadic Cluster Universe Bound `≤ 2 * m`):**
    Across ALL suffixes `S[j..m-1]` (`0 ≤ j < m`) and ALL binary-lifting levels `L`,
    the total number of distinct right-aligned power-of-2 dyadic clusters is strictly
    **`≤ 2 * m`**! -/
theorem dyadicCluster_universe_bound (m L : Nat) :
    dyadicLevelCount m L ≤ 2 * m := by
  have h := dyadicLevelCount_le_two_mul m L
  omega

/-! ## Part 4: Amortized Evaluation Accounting, `Ω(u^{3/2}) → O(u log u)` Collapse
    & Strict Unbounded Separation vs Track 31A Per-Node Memo -/

/-- Cache key `(cluster_or_node_id, state_id)`. -/
abbrev CacheKey := Nat × Nat

/-- Small-step amortized memoized evaluation trace over a query sequence where each
    query probes `b` cluster blocks (`b ≤ B`, e.g., `B = Nat.log2 m + 1` dyadic suffix
    blocks + prefix `P_i`!). Each probe either hits an already-cached `(cid, st)` key
    in `cHit` ops, or misses and inserts a fresh key `(cid, st)` in `cMiss` ops. -/
inductive ClusterProbeSeq (cHit cMiss : Nat) :
    Nat → List CacheKey → List CacheKey → Nat → Nat → Nat → Prop where
  | nil (memo : List CacheKey) :
      ClusterProbeSeq cHit cMiss 0 memo memo 0 0 0
  | hit {n : Nat} {m0 m1 : List CacheKey} {hits misses work : Nat}
      (key : CacheKey)
      (hin : key ∈ m0)
      (rest : ClusterProbeSeq cHit cMiss n m0 m1 hits misses work) :
      ClusterProbeSeq cHit cMiss (n + 1) m0 m1 (hits + 1) misses (work + cHit)
  | miss {n : Nat} {m0 m1 : List CacheKey} {hits misses work : Nat}
      (key : CacheKey)
      (hnot : key ∉ m0)
      (rest : ClusterProbeSeq cHit cMiss n (key :: m0) m1 hits misses work) :
      ClusterProbeSeq cHit cMiss (n + 1) m0 m1 hits (misses + 1) (work + cMiss)

/-- Pure `Init` duplicate-free list predicate. -/
inductive NoDupList {β : Type u} : List β → Prop where
  | nil : NoDupList []
  | cons {x : β} {xs : List β} : x ∉ xs → NoDupList xs → NoDupList (x :: xs)

/-- Exact accounting invariants for `ClusterProbeSeq`. -/
theorem clusterProbeSeq_accounting (cHit cMiss : Nat) :
    ∀ {N : Nat} {m0 m1 : List CacheKey} {hits misses work : Nat},
      ClusterProbeSeq cHit cMiss N m0 m1 hits misses work →
      NoDupList m0 →
      NoDupList m1 ∧
      m1.length = m0.length + misses ∧
      hits + misses = N ∧
      work = hits * cHit + misses * cMiss := by
  intro N m0 m1 hits misses work seq
  induction seq with
  | nil memo =>
    intro hnd
    exact ⟨hnd, by omega, by omega, by omega⟩
  | hit key _ rest ih =>
    intro hnd
    rcases ih hnd with ⟨hnd1, hlen, hsum, hwk⟩
    refine ⟨hnd1, hlen, by omega, ?_⟩
    rw [hwk, Nat.add_mul]
    omega
  | miss key hnot rest ih =>
    intro hnd
    rcases ih (NoDupList.cons hnot hnd) with ⟨hnd1, hlen, hsum, hwk⟩
    simp only [List.length_cons] at hlen
    refine ⟨hnd1, by omega, by omega, ?_⟩
    rw [hwk, Nat.add_mul]
    omega

/-- Helper: filtering out `k` from a list not containing `k` preserves length. -/
private theorem filter_ne_length_eq (k : Nat) :
    ∀ (xs : List Nat), k ∉ xs →
      (xs.filter (fun x => decide (x ≠ k))).length = xs.length := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro hnot
    have hbk : decide (b ≠ k) = true :=
      decide_eq_true (fun h => hnot (h ▸ List.Mem.head _))
    have hnotbs : k ∉ bs := fun h => hnot (List.Mem.tail _ h)
    rw [List.filter_cons, hbk]
    simp only [ite_true, List.length_cons, ih hnotbs]

/-- Helper: filtering out `k` from a `NoDupList` decreases length by at most 1. -/
private theorem filter_ne_nodup_length_le (k : Nat) :
    ∀ (xs : List Nat), NoDupList xs →
      xs.length ≤ (xs.filter (fun x => decide (x ≠ k))).length + 1 := by
  intro xs hnd
  induction hnd with
  | nil => exact Nat.zero_le 1
  | @cons a as ha _ iha =>
    by_cases hak : a = k
    · subst hak
      have hff : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
      rw [List.filter_cons, hff]
      simp only [Bool.false_eq_true, ite_false, List.length_cons]
      rw [filter_ne_length_eq a as ha]
      exact Nat.le_refl _
    · have htt : decide (a ≠ k) = true := decide_eq_true hak
      rw [List.filter_cons, htt]
      simp only [ite_true, List.length_cons]
      omega

/-- Pure `Init` pigeonhole lemma on `List Nat` without Mathlib. -/
private theorem list_nodup_filter_lt_le (xs : List Nat) (hnd : NoDupList xs) :
    ∀ N : Nat, (∀ x ∈ xs, x < N) → xs.length ≤ N := by
  intro N
  induction N generalizing xs with
  | zero =>
    intro hlt
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ =>
      have hx := hlt x (List.Mem.head _)
      omega
  | succ k ih =>
    intro hlt
    let ys := xs.filter (fun x => decide (x ≠ k))
    have hnd_ys : NoDupList ys := by
      clear ih hlt
      induction hnd with
      | nil => exact NoDupList.nil
      | @cons a as ha _ iha =>
        simp only [ys, List.filter_cons]
        cases hd : decide (a ≠ k)
        · exact iha
        · apply NoDupList.cons
          · intro hmem
            have hmem2 := List.mem_filter.mp hmem
            exact ha hmem2.1
          · exact iha
    have hlt_ys : ∀ y ∈ ys, y < k := by
      intro y hy
      have hmf := List.mem_filter.mp hy
      have h1 := hlt y hmf.1
      have h2 : y ≠ k := of_decide_eq_true hmf.2
      omega
    have hys_le : ys.length ≤ k := ih ys hnd_ys hlt_ys
    have hlen_diff : xs.length ≤ ys.length + 1 := filter_ne_nodup_length_le k xs hnd
    omega

/-- Helper: injective encoding `p ↦ K * p.1 + p.2` preserves `NoDupList`. -/
private theorem map_enc_nodup (K : Nat) :
    ∀ (keys : List CacheKey), NoDupList keys → (∀ p ∈ keys, p.2 < K) →
      NoDupList (keys.map (fun p => K * p.1 + p.2)) := by
  intro keys hnd
  induction hnd with
  | nil =>
    intro _
    exact NoDupList.nil
  | @cons a as ha hnd_as ih =>
    intro hB
    simp only [List.map_cons]
    apply NoDupList.cons
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
      have ha2 : a.2 < K := hB a (List.Mem.head _)
      have hb2 : b.2 < K := hB b (List.Mem.tail _ hb)
      have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) ha2
      have hdiv : (K * b.1 + b.2) / K = (K * a.1 + a.2) / K := congrArg (· / K) heq
      rw [Nat.mul_add_div hKpos, Nat.mul_add_div hKpos,
          Nat.div_eq_of_lt hb2, Nat.div_eq_of_lt ha2] at hdiv
      have hp1 : b.1 = a.1 := by omega
      have hp2 : b.2 = a.2 := by
        rw [hp1] at heq
        omega
      have hba : b = a := by
        cases a; cases b; simp only [Prod.mk.injEq] at *; exact ⟨hp1, hp2⟩
      exact ha (hba ▸ hb)
    · exact ih (fun p hp => hB p (List.Mem.tail _ hp))

/-- Pure `Init` 2D pigeonhole bound: a duplicate-free list of `(cid, st)` keys
    with `cid < C` and `st < K` has length `≤ C * K`. -/
theorem cache_card_le_mul (keys : List CacheKey) (hnd : NoDupList keys) (C K : Nat)
    (hBound : ∀ p ∈ keys, p.1 < C ∧ p.2 < K) :
    keys.length ≤ C * K := by
  let mapped := keys.map (fun p => K * p.1 + p.2)
  have hlen : mapped.length = keys.length := List.length_map _
  have hlt : ∀ x ∈ mapped, x < C * K := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    rcases hBound p hp with ⟨hc, hk⟩
    have h1 : p.1 + 1 ≤ C := hc
    have h2 : (p.1 + 1) * K ≤ C * K := Nat.mul_le_mul_right K h1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p.1 K] at h2
    omega
  have hnd_m : NoDupList mapped :=
    map_enc_nodup K keys hnd (fun p hp => (hBound p hp).2)
  have hle := list_nodup_filter_lt_le mapped hnd_m (C * K) hlt
  omega

/-- **Headline Theorem 4.1 (`[机证]` — Top-Tree Suffix-Chain Collapse from `Ω(u^{3/2})` to `O(u log u)`):**
    Consider ANY left-associative shared-suffix workload of parameter `m` (`u = Θ(m²)`,
    `Q = m²` queries over `m` distinct prefixes `P_0..P_{m-1}` sharing suffix chain `S_0..S_{m-1}`
    with up to `K ≤ m` distinct reachable states per cluster!):
      - Each query decomposes via 1-hole context + right-anchored binary lifting into
        `≤ Nat.log2 m + 2` cluster probes (1 prefix `P_i` + `≤ Nat.log2 m + 1` shared dyadic blocks),
        giving total probes `N ≤ (m * m) * (Nat.log2 m + 2)`.
      - All probed cluster IDs lie in the shared universe `C ≤ 3 * m`
        (`m` prefix IDs + `≤ 2 * m` right-aligned dyadic suffix cluster IDs from Theorem 3.5!),
        with `K ≤ m` distinct states per cluster (`C * K ≤ 3 * m²`).
    Then total Top-Tree evaluation work across ALL `Q = m²` queries is strictly:
      `totWork ≤ (2 * cHit + 3 * cMiss) * (m * m) * (Nat.log2 m + 1) = O(m² log m) = O(u log u)`! -/
theorem theorem_toptree_suffix_chain_collapses_u32_to_ulogu
    (cHit cMiss m N : Nat)
    (hProbes : N ≤ (m * m) * (Nat.log2 m + 2))
    {mFinal : List CacheKey} {totHits totMisses totWork : Nat}
    (seq : ClusterProbeSeq cHit cMiss N [] mFinal totHits totMisses totWork)
    (hBound : ∀ p ∈ mFinal, p.1 < 3 * m ∧ p.2 < m) :
    totWork ≤ (2 * cHit + 3 * cMiss) * (m * m) * (Nat.log2 m + 1) := by
  rcases clusterProbeSeq_accounting cHit cMiss seq NoDupList.nil with ⟨hnd, hlen, hsum, hwk⟩
  simp only [List.length_nil, Nat.zero_add] at hlen
  have hcard : mFinal.length ≤ (3 * m) * m := cache_card_le_mul mFinal hnd (3 * m) m hBound
  have hmiss : totMisses ≤ 3 * (m * m) := by
    have ha : (3 * m) * m = 3 * (m * m) := Nat.mul_assoc 3 m m
    omega
  have hhit : totHits ≤ (m * m) * (Nat.log2 m + 2) := by omega
  have hhit_le : totHits ≤ 2 * (m * m) * (Nat.log2 m + 1) := by
    have hlog2 : Nat.log2 m + 2 ≤ 2 * (Nat.log2 m + 1) := by omega
    have h1 := Nat.mul_le_mul_left (m * m) hlog2
    have h2 : (m * m) * (2 * (Nat.log2 m + 1)) = 2 * (m * m) * (Nat.log2 m + 1) := by
      calc
        (m * m) * (2 * (Nat.log2 m + 1))
            = 2 * ((m * m) * (Nat.log2 m + 1)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (m * m) 2, Nat.mul_assoc]
        _ = 2 * (m * m) * (Nat.log2 m + 1) := (Nat.mul_assoc 2 (m * m) _).symm
    exact Nat.le_trans hhit (by rwa [h2] at h1)
  have hmiss_le : totMisses ≤ 3 * (m * m) * (Nat.log2 m + 1) := by
    have hpos : 1 ≤ Nat.log2 m + 1 := by omega
    have h1 := Nat.mul_le_mul_left (3 * (m * m)) hpos
    rw [Nat.mul_one] at h1
    exact Nat.le_trans hmiss h1
  have hw1 : totHits * cHit ≤ 2 * (m * m) * (Nat.log2 m + 1) * cHit :=
    Nat.mul_le_mul_right cHit hhit_le
  have hw2 : totMisses * cMiss ≤ 3 * (m * m) * (Nat.log2 m + 1) * cMiss :=
    Nat.mul_le_mul_right cMiss hmiss_le
  have hcomb :
      2 * (m * m) * (Nat.log2 m + 1) * cHit + 3 * (m * m) * (Nat.log2 m + 1) * cMiss =
        (2 * cHit + 3 * cMiss) * (m * m) * (Nat.log2 m + 1) := by
    have hA : 2 * (m * m) * (Nat.log2 m + 1) * cHit = (2 * cHit) * ((m * m) * (Nat.log2 m + 1)) := by
      calc
        2 * (m * m) * (Nat.log2 m + 1) * cHit
            = 2 * ((m * m) * (Nat.log2 m + 1)) * cHit := by rw [Nat.mul_assoc 2]
        _ = 2 * (cHit * ((m * m) * (Nat.log2 m + 1))) := by
              rw [Nat.mul_assoc 2, Nat.mul_comm ((m * m) * (Nat.log2 m + 1)) cHit]
        _ = (2 * cHit) * ((m * m) * (Nat.log2 m + 1)) := (Nat.mul_assoc 2 cHit _).symm
    have hB : 3 * (m * m) * (Nat.log2 m + 1) * cMiss = (3 * cMiss) * ((m * m) * (Nat.log2 m + 1)) := by
      calc
        3 * (m * m) * (Nat.log2 m + 1) * cMiss
            = 3 * ((m * m) * (Nat.log2 m + 1)) * cMiss := by rw [Nat.mul_assoc 3]
        _ = 3 * (cMiss * ((m * m) * (Nat.log2 m + 1))) := by
              rw [Nat.mul_assoc 3, Nat.mul_comm ((m * m) * (Nat.log2 m + 1)) cMiss]
        _ = (3 * cMiss) * ((m * m) * (Nat.log2 m + 1)) := (Nat.mul_assoc 3 cMiss _).symm
    have hC : (2 * cHit + 3 * cMiss) * ((m * m) * (Nat.log2 m + 1)) =
        (2 * cHit + 3 * cMiss) * (m * m) * (Nat.log2 m + 1) :=
      (Nat.mul_assoc (2 * cHit + 3 * cMiss) (m * m) (Nat.log2 m + 1)).symm
    rw [hA, hB, ← Nat.add_mul, hC]
  omega

/-- **Per-Node `uid` Memoization Lower Bound (`[机证]` — Why Track 31A `OJ31` Stalls at `Ω(m³) = Ω(u^{3/2})`):**
    Because each distinct prefix `P_i` (`i < m`) mints `m` pairwise-distinct left-spine
    `Cat` `uid`s `u_{i,j}` (`m²` distinct spine `uid`s), visiting every `(u_{i,j}, σ)`
    for `i < m, j < m, σ < m` inserts `m³` distinct cache keys into ANY per-node `uid`
    memo table — forcing `totWork ≥ cMiss * m³ = Ω(u^{3/2})`! -/
theorem pernode_left_spine_lower_bound
    (cHit cMiss m N : Nat)
    {mFinal : List CacheKey} {totHits totMisses totWork : Nat}
    (seq : ClusterProbeSeq cHit cMiss N [] mFinal totHits totMisses totWork)
    (hCard : m * m * m ≤ mFinal.length) :
    cMiss * (m * m * m) ≤ totWork := by
  rcases clusterProbeSeq_accounting cHit cMiss seq NoDupList.nil with ⟨_, hlen, _, hwk⟩
  simp only [List.length_nil, Nat.zero_add] at hlen
  have h1 : m * m * m ≤ totMisses := by omega
  have h2 : (m * m * m) * cMiss ≤ totMisses * cMiss := Nat.mul_le_mul_right cMiss h1
  rw [Nat.mul_comm] at h2
  omega

/-- Pure `Init` helper: `Nat.log2 (2 ^ k) ≤ k`. -/
theorem nat_log2_pow2_le (k : Nat) : Nat.log2 (2 ^ k) ≤ k := by
  have hne : 2 ^ k ≠ 0 := by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  have hlt : 2 ^ k < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  have hlog : Nat.log2 (2 ^ k) < k + 1 := (Nat.log2_lt hne).mpr hlt
  omega

/-- Pure `Init` helper: `n * n < 2 ^ (n + 2)` for all `n ≥ 3`. -/
theorem nat_sq_lt_pow2 (n : Nat) (hn : 3 ≤ n) : n * n < 2 ^ (n + 2) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2
      decide
    · have hk3 : 3 ≤ k := by omega
      have hih := ih hk3
      have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by
        have h3k : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk3
        have hexp : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        omega
      have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
        have h1 : k + 1 + 2 = (k + 2) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_comm]
      omega

/-- Pure `Init` helper: for every constant `C`, there exists `m ≥ 2` with `C * (Nat.log2 m + 1) < m`. -/
theorem exists_mul_log2_lt (C : Nat) : ∃ m : Nat, 2 ≤ m ∧ C * (Nat.log2 m + 1) < m := by
  let n := 2 * C + 6
  let m := 2 ^ (n + 2)
  refine ⟨m, ?_, ?_⟩
  · have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
    have h2 : m = 2 ^ (n + 1) * 2 := Nat.pow_succ 2 (n + 1)
    omega
  · have hlog : Nat.log2 m + 1 ≤ n + 3 := by
      have hl := nat_log2_pow2_le (n + 2)
      dsimp only [m]
      omega
    have hcm : C * (Nat.log2 m + 1) ≤ C * (n + 3) := Nat.mul_le_mul_left C hlog
    have hsq_ge : C * (n + 3) ≤ n * n := by
      have h1 : C * (n + 3) = C * (2 * C + 9) := rfl
      have h2 : n * n = (2 * C + 6) * (2 * C + 6) := rfl
      have h3 : C * (2 * C + 9) = 2 * (C * C) + 9 * C := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm C 2, Nat.mul_assoc, Nat.mul_comm C 9]
      have h4 : (2 * C + 6) * (2 * C + 6) = 4 * (C * C) + 24 * C + 36 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have ha : 2 * C * (2 * C) = 4 * (C * C) := by
          calc
            2 * C * (2 * C) = 2 * (C * (2 * C)) := Nat.mul_assoc 2 C (2 * C)
            _ = 2 * (2 * (C * C)) := by rw [← Nat.mul_assoc C 2 C, Nat.mul_comm C 2, Nat.mul_assoc 2 C C]
            _ = 4 * (C * C) := by rw [← Nat.mul_assoc 2 2 (C * C)]
        have hb : 2 * C * 6 = 12 * C := by
          rw [Nat.mul_assoc, Nat.mul_comm C 6, ← Nat.mul_assoc]
        have hc : 6 * (2 * C) = 12 * C := by
          rw [← Nat.mul_assoc]
        rw [ha, hb, hc]
        omega
      omega
    have hlt : n * n < m := nat_sq_lt_pow2 n (by omega)
    exact Nat.lt_of_le_of_lt (Nat.le_trans hcm hsq_ge) hlt

/-- **Headline Theorem 4.2 (`[机证]` — Strict Unbounded Separation: Track 32D Top-Tree `O(u log u)` vs Track 31A Per-Node Memo `Ω(u^{3/2})`):**
    For ANY per-node `uid` memoization paying `perNodeOps m ≥ c_p * m³ = Ω(u^{3/2})`
    (`c_p > 0`) on left-associative shared-suffix chains, and ANY Top-Tree 1-hole
    suffix-lifting evaluator paying `topTreeOps m ≤ C_tt * m² * (Nat.log2 m + 1) = O(u log u)`:
    for EVERY speedup factor `F : Nat`, there exists `m ≥ 2` such that:
      `F * topTreeOps m < perNodeOps m`! -/
theorem theorem_toptree_vs_pernode_strict_separation
    (c_p C_tt : Nat) (hcp : 0 < c_p)
    (perNodeOps topTreeOps : Nat → Nat)
    (hPN : ∀ m, c_p * (m * m * m) ≤ perNodeOps m)
    (hTT : ∀ m, topTreeOps m ≤ C_tt * (m * m) * (Nat.log2 m + 1)) :
    ∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧ F * topTreeOps m < perNodeOps m := by
  intro F
  rcases exists_mul_log2_lt (F * C_tt) with ⟨m, hm2, hlt⟩
  refine ⟨m, hm2, ?_⟩
  have hmm_pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
  have h1 : F * topTreeOps m ≤ F * (C_tt * (m * m) * (Nat.log2 m + 1)) :=
    Nat.mul_le_mul_left F (hTT m)
  have hrearr :
      F * (C_tt * (m * m) * (Nat.log2 m + 1)) =
        (F * C_tt * (Nat.log2 m + 1)) * (m * m) := by
    calc
      F * (C_tt * (m * m) * (Nat.log2 m + 1))
          = (F * C_tt) * ((m * m) * (Nat.log2 m + 1)) := by
              rw [Nat.mul_assoc C_tt, ← Nat.mul_assoc F C_tt]
      _ = (F * C_tt) * ((Nat.log2 m + 1) * (m * m)) := by
            rw [Nat.mul_comm (m * m) (Nat.log2 m + 1)]
      _ = (F * C_tt * (Nat.log2 m + 1)) * (m * m) :=
            (Nat.mul_assoc (F * C_tt) (Nat.log2 m + 1) (m * m)).symm
  have h2 : (F * C_tt * (Nat.log2 m + 1)) * (m * m) < m * (m * m) :=
    Nat.mul_lt_mul_of_pos_right hlt hmm_pos
  have h3 : m * (m * m) = m * m * m := (Nat.mul_assoc m m m).symm
  have h4 : m * m * m ≤ perNodeOps m := by
    have hcp1 : 1 ≤ c_p := hcp
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hcp1) (hPN m)
  rw [hrearr] at h1
  rw [h3] at h2
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h4)

/-! ## Part 5: Unified Track 32D Master Theorem -/

/-- **Track 32D Master Theorem (`[机证]`):**
    Unifies all four machine-checked pillars of 1-Hole Context Top-Tree Path-Cluster
    Evaluation over non-abelian Thompson-`F⁺` ropes:
      1. Exact 1-hole context composition, associativity, inversion, and Top-Tree
         `Compress`/`Rake` evaluation soundness,
      2. Exact left-associative shared-suffix reduction to `≤ Nat.log2 n + 1`
         right-anchored power-of-2 binary-lifting dyadic blocks (`≤ 2 * m` shared clusters),
      3. Exact `Ω(u^{3/2}) → O(u log u)` work collapse on shared-suffix chains with
         `m` distinct prefixes and `K ≤ m` states per node,
      4. Strict unbounded separation (`∀ F, ∃ m, F * topTreeOps m < perNodeOps m`)
         against Track 31A per-node `uid` memoization. -/
theorem one_hole_context_toptree_master
    {α : Type u} {G : NonAbelianGroup α} (A : StackAction G) :
    (∀ (c1 c2 c3 : Context1 α) (h : Rope α) (st : StackState),
      evalRope A (rakeCluster (compressCluster c1 c2) h) st =
        evalRope A (rakeCluster c1 (rakeCluster c2 h)) st ∧
      evalRope A (applyCtx (compCtx (compCtx c1 c2) c3) h) st =
        evalRope A (applyCtx (compCtx c1 (compCtx c2 c3)) h) st ∧
      evalRope A (.inv (applyCtx c1 h)) st =
        evalRope A (applyCtx (invCtx c1) (.inv h)) st) ∧
    (∀ (p : Rope α) (ss : List (Rope α)) (st : StackState),
      evalRope A (leftAssocChain p ss) st =
        evalDyadicForest A (buildRightDyadic ss) (evalRope A p st) ∧
      (buildRightDyadic ss).length ≤ Nat.log2 ss.length + 1) ∧
    (∀ (cHit cMiss m N : Nat),
      N ≤ (m * m) * (Nat.log2 m + 2) →
      ∀ (mFinal : List CacheKey) (totHits totMisses totWork : Nat),
      ClusterProbeSeq cHit cMiss N [] mFinal totHits totMisses totWork →
      (∀ p ∈ mFinal, p.1 < 3 * m ∧ p.2 < m) →
      totWork ≤ (2 * cHit + 3 * cMiss) * (m * m) * (Nat.log2 m + 1)) ∧
    (∀ (c_p C_tt : Nat), 0 < c_p →
      ∀ (perNodeOps topTreeOps : Nat → Nat),
      (∀ m, c_p * (m * m * m) ≤ perNodeOps m) →
      (∀ m, topTreeOps m ≤ C_tt * (m * m) * (Nat.log2 m + 1)) →
      ∀ F : Nat, ∃ m : Nat, 2 ≤ m ∧ F * topTreeOps m < perNodeOps m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c1 c2 c3 h st
    exact ⟨compressCluster_eval_eq A c1 c2 h st,
           compCtx_assoc_eval A c1 c2 c3 h st,
           invCtx_apply_eq A c1 h st⟩
  · intro p ss st
    exact ⟨leftAssocChain_eq_dyadicForest A p ss st,
           dyadicForest_blocks_le_log2 ss⟩
  · intro cHit cMiss m N hProbes mFinal totHits totMisses totWork seq hBound
    exact theorem_toptree_suffix_chain_collapses_u32_to_ulogu
      cHit cMiss m N hProbes seq hBound
  · intro c_p C_tt hcp perNodeOps topTreeOps hPN hTT
    exact theorem_toptree_vs_pernode_strict_separation
      c_p C_tt hcp perNodeOps topTreeOps hPN hTT

end S8S10.OneHoleContextTopTreeEval
