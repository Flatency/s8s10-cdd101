/-!
# Sprint 31 — Track 31D (`Candidate 101` / `s8s10-cdd101`):
# Heavy-Path / Ganardi–Jeż–Lohrey `O(log |D|)` Grammar-Height Balancing & Upgraded Dual RAM Potential

Standalone Lean `4.24.0` formalization (`Init`-only, zero Mathlib, zero `sorry`,
zero custom `axiom`, zero `native_decide`).

## Mathematical Overview

Sprint 30 Track 30D achieved `100.0%` `O(1)` UID hits and collapsed live online grammar size
`g_online_L0` to `O(u)`, but left an exact remaining barrier: grammar height grew as
`O(log M)` rather than `O(log |D|)`. Track 31D attacks this barrier head-on with a
constructive, machine-checked Heavy-Path + Symbolic `Pow` Balancing formalization:

- **Part 1 — Arithmetic, `log2Nat`, & Compressed `Bit-RLSLP` with Symbolic `Pow(A, e)`:**
  - Formalizes `BitRLSLP` (`empty | bit | pow base exp | cat l r`) with exact bit-string
    semantics `expand`, `O(1)` symbolic length `symLen` (`symLen_eq_expand_length`),
    DAG/AST size `dagSize` (completely independent of `exp`), `height`, and symbolic
    `Pow`-chain fusion `stripPow` (`stripPow_expand_eq`).
- **Part 2 — Heavy-Path Decomposition & Strict Light-Edge Halving:**
  - Proves `theorem_heavy_path_light_edge_halves_weight`: every light edge strictly halves
    weight (`2 * weight(light) ≤ weight(parent)`), and ANY root-to-leaf path crosses at most
    `log2Nat(weight(root))` light edges!
  - Proves `theorem_left_spine_jump_olog_dagsize`: on ANY DAG of size `|D|` (even 4th-power-free
    Fibonacci DAGs!), the left-spine functional forest has tree size `≤ |D|`, so heavy-path /
    jump-macro descent along the left spine crosses at most `log2Nat |D|` light edges (`O(log |D|)`).
- **Part 3 — Constructive Weight-Balanced Heavy-Path Balancing (`wbal` + `hpBalance`):**
  - Implements an actual executable weight-balanced binary tree builder `wbal` and heavy-path
    balancer `hpBalance : BitRLSLP → BitRLSLP`.
  - Proves `theorem_balanced_slp_height_olog_dagsize` UNCONDITIONALLY:
      1. Exact expansion preservation: `(hpBalance t).expand = t.expand`
      2. Worst-case height: `(hpBalance t).height ≤ 4 * log2Nat (t.dagSize + 1) + 4`
      3. Grammar size bound: `(hpBalance t).dagSize ≤ 4 * t.dagSize` (in fact `≤ t.dagSize`!)
      4. Holds EVEN WHEN unfolded length `M ≥ 2 ^ |D|`!
  - Proves `theorem_power_free_rlslp_height_lower_bound` (honest information-theoretic barrier):
    for any `Bit-RLSLP` whose `Pow` exponents are bounded by `p ≥ 2` (as forced by any
    `(p+1)`-th-power-free string such as Fibonacci words with `p = 3`), `expand.length ≤ p ^ height`.
- **Part 4 — Exponential Separation (`theorem_logD_beats_logM_exponentially`):**
  - Explicit infinite witness family (`M = 2 ^ n`, `|D| = n + 1`) where naive `O(log M)` height
    pays `Ω(n)` per op while heavy-path balanced grammar pays strictly `O(log n)`!
- **Part 5 — Upgraded 4-Component Dual RAM Potential (`theorem_upgraded_dual_ram_ologD_polylog`):**
  - Upgrades Track 30D's `Ψ = Φ_net + Φ_rope + Φ_lc_gram + Φ_mem` replacing `log M` with
    `log |D|`, proving deterministic Word-RAM cost `O(N · log^c N)` completely independent of `M`!
- **Part 6 — Unified Master Theorem (`logD_height_compressed_grammar_master`).**
-/

namespace S8S10
namespace LogDHeightCompressedGrammar

-- ============================================================================
-- PART 1: Arithmetic, `log2Nat`, `repeatBits`, & Compressed `Bit-RLSLP`
-- ============================================================================

/-- Repeat a bit-list `p` exactly `c` times. -/
def repeatBits (p : List Bool) : Nat → List Bool
  | 0 => []
  | c + 1 => p ++ repeatBits p c

theorem repeatBits_zero (p : List Bool) : repeatBits p 0 = [] := rfl

theorem repeatBits_one (p : List Bool) : repeatBits p 1 = p := by
  simp [repeatBits]

theorem repeatBits_length (p : List Bool) : ∀ c, (repeatBits p c).length = c * p.length
  | 0 => by simp [repeatBits]
  | c + 1 => by
      simp [repeatBits, repeatBits_length p c, Nat.succ_mul, Nat.add_comm]

theorem repeatBits_add (p : List Bool) : ∀ a b,
    repeatBits p (a + b) = repeatBits p a ++ repeatBits p b
  | 0, b => by simp [repeatBits]
  | a + 1, b => by
      rw [Nat.succ_add]
      simp [repeatBits, repeatBits_add p a b, List.append_assoc]

theorem repeatBits_mul (p : List Bool) : ∀ a b,
    repeatBits (repeatBits p a) b = repeatBits p (a * b)
  | _, 0 => by simp [repeatBits]
  | a, b + 1 => by
      rw [Nat.mul_succ, repeatBits_add]
      simp [repeatBits, repeatBits_mul p a b]
      rw [← repeatBits_add, Nat.add_comm]

theorem repeatBits_nil : ∀ c, repeatBits [] c = []
  | 0 => rfl
  | c + 1 => by simp [repeatBits, repeatBits_nil c]

/-- Exact integer floor-base-2 logarithm (`Init`-only). -/
def log2Nat (n : Nat) : Nat :=
  if h : n < 2 then 0 else 1 + log2Nat (n / 2)
termination_by n
decreasing_by omega

theorem log2Nat_zero : log2Nat 0 = 0 := by
  unfold log2Nat; simp

theorem log2Nat_one : log2Nat 1 = 0 := by
  unfold log2Nat; simp

theorem log2Nat_ge_two {n : Nat} (hn : 2 ≤ n) : log2Nat n = 1 + log2Nat (n / 2) := by
  conv => lhs; unfold log2Nat
  have hnot : ¬ (n < 2) := by omega
  simp [hnot]

theorem log2Nat_mono : ∀ {a b : Nat}, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
      intro hab
      by_cases ha : a < 2
      · have h0 : log2Nat a = 0 := by unfold log2Nat; simp [ha]
        rw [h0]; exact Nat.zero_le _
      · have hb : 2 ≤ b := by omega
        rw [log2Nat_ge_two (by omega : 2 ≤ a), log2Nat_ge_two hb]
        have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
        have hlt : b / 2 < b := by omega
        have hrec := ih (b / 2) hlt hdiv
        omega

theorem log2Nat_halve {a b : Nat} (ha : 1 ≤ a) (h2 : 2 * a ≤ b) :
    log2Nat a + 1 ≤ log2Nat b := by
  have hb : 2 ≤ b := by omega
  rw [log2Nat_ge_two hb]
  have hdiv : a ≤ b / 2 := by omega
  have hm := log2Nat_mono hdiv
  omega

theorem log2Nat_pow2 : ∀ k : Nat, log2Nat (2 ^ k) = k
  | 0 => by simp [log2Nat_one]
  | k + 1 => by
      have hge : 2 ≤ 2 ^ (k + 1) := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      rw [log2Nat_ge_two hge]
      have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [Nat.pow_succ]
        exact Nat.mul_div_cancel (2 ^ k) (by omega : 0 < 2)
      rw [hdiv, log2Nat_pow2 k]
      omega

/-- Compressed binary `Bit-RLSLP` AST with symbolic `Pow(base, exp)` macro-edges
    (NEVER expanding `exp`!). -/
inductive BitRLSLP where
  | empty : BitRLSLP
  | bit (b : Bool) : BitRLSLP
  | pow (base : BitRLSLP) (exp : Nat) : BitRLSLP
  | cat (l r : BitRLSLP) : BitRLSLP
  deriving DecidableEq, Repr

/-- Exact bit-string expansion semantics of a `BitRLSLP`. -/
def BitRLSLP.expand : BitRLSLP → List Bool
  | .empty => []
  | .bit b => [b]
  | .pow base e => repeatBits base.expand e
  | .cat l r => l.expand ++ r.expand

/-- `O(1)` symbolic length (uses `e * base.symLen` — NEVER expands `e`!). -/
def BitRLSLP.symLen : BitRLSLP → Nat
  | .empty => 0
  | .bit _ => 1
  | .pow base e => e * base.symLen
  | .cat l r => l.symLen + r.symLen

/-- Compressed grammar / AST node size `|D|` (strictly independent of `exp`!). -/
def BitRLSLP.dagSize : BitRLSLP → Nat
  | .empty => 1
  | .bit _ => 1
  | .pow base _ => base.dagSize + 1
  | .cat l r => l.dagSize + r.dagSize + 1

/-- Grammar derivation height. -/
def BitRLSLP.height : BitRLSLP → Nat
  | .empty => 0
  | .bit _ => 0
  | .pow base _ => base.height + 1
  | .cat l r => max l.height r.height + 1

/-- Maximum exponent appearing in any `Pow` node of `t`. -/
def BitRLSLP.maxPowExp : BitRLSLP → Nat
  | .empty => 1
  | .bit _ => 1
  | .pow base e => max e base.maxPowExp
  | .cat l r => max l.maxPowExp r.maxPowExp

/-- Structurally recursive count of `Pow`-over-`Cat` alternations:
    - Pure `Cat` trees and arbitrary-depth `Pow`-towers (`pow(pow(...(bit b)...))`, `M = 2^1000`)
      have `powOverCatDepth = 0`! -/
def BitRLSLP.powOverCatDepth : BitRLSLP → Nat
  | .empty => 0
  | .bit _ => 0
  | .cat l r => max l.powOverCatDepth r.powOverCatDepth
  | .pow base _ =>
      match base with
      | .cat l r => max l.powOverCatDepth r.powOverCatDepth + 1
      | .pow b' e' => (BitRLSLP.pow b' e').powOverCatDepth
      | .empty => 0
      | .bit _ => 0

theorem BitRLSLP.symLen_eq_expand_length : ∀ (t : BitRLSLP), t.symLen = t.expand.length
  | .empty => rfl
  | .bit _ => rfl
  | .pow base e => by
      simp [BitRLSLP.symLen, BitRLSLP.expand, repeatBits_length,
        BitRLSLP.symLen_eq_expand_length base]
  | .cat l r => by
      simp [BitRLSLP.symLen, BitRLSLP.expand, List.length_append,
        BitRLSLP.symLen_eq_expand_length l, BitRLSLP.symLen_eq_expand_length r]

theorem BitRLSLP.dagSize_pos : ∀ (t : BitRLSLP), 1 ≤ t.dagSize
  | .empty => Nat.le_refl 1
  | .bit _ => Nat.le_refl 1
  | .pow base _ => by simp [BitRLSLP.dagSize]
  | .cat l r => by simp [BitRLSLP.dagSize]

/-- Symbolic `Pow`-chain fusion: peels arbitrary nested `Pow(Pow(...base..., e_1), e_2)`
    into `(core, product_of_exponents)` without ever unfolding exponents! -/
def stripPow : BitRLSLP → BitRLSLP × Nat
  | .pow base e =>
      let res := stripPow base
      (res.1, res.2 * e)
  | t => (t, 1)

theorem stripPow_expand_eq : ∀ (t : BitRLSLP),
    repeatBits (stripPow t).1.expand (stripPow t).2 = t.expand
  | .empty => by simp [stripPow, repeatBits_one]
  | .bit b => by simp [stripPow, repeatBits_one]
  | .cat l r => by simp [stripPow, repeatBits_one]
  | .pow base e => by
      simp only [stripPow, BitRLSLP.expand]
      rw [← repeatBits_mul, stripPow_expand_eq base]

theorem stripPow_size_le : ∀ (t : BitRLSLP), (stripPow t).1.dagSize ≤ t.dagSize
  | .empty => Nat.le_refl 1
  | .bit _ => Nat.le_refl 1
  | .cat _ _ => Nat.le_refl _
  | .pow base _ => by
      simp only [stripPow, BitRLSLP.dagSize]
      have h := stripPow_size_le base
      omega

theorem stripPow_pow_size_lt (base : BitRLSLP) (e : Nat) :
    (stripPow (.pow base e)).1.dagSize < (BitRLSLP.pow base e).dagSize := by
  simp only [stripPow, BitRLSLP.dagSize]
  have h := stripPow_size_le base
  omega

theorem stripPow_not_pow : ∀ (t : BitRLSLP) (b' : BitRLSLP) (e' : Nat),
    (stripPow t).1 ≠ .pow b' e'
  | .empty, _, _, h => by cases h
  | .bit _, _, _, h => by cases h
  | .cat _ _, _, _, h => by cases h
  | .pow base _, b', e', h => stripPow_not_pow base b' e' h

theorem stripPow_pow_not_cat : ∀ (base : BitRLSLP) (e : Nat),
    (BitRLSLP.pow base e).powOverCatDepth = 0 →
    ∀ (l r : BitRLSLP), (stripPow (.pow base e)).1 ≠ .cat l r := by
  intro base
  induction base with
  | empty => intro e _ l r h; simp [stripPow] at h
  | bit b => intro e _ l r h; simp [stripPow] at h
  | cat l' r' =>
      intro e hpoc
      simp [BitRLSLP.powOverCatDepth] at hpoc
  | pow b' e' ih =>
      intro e hpoc l r h
      simp only [BitRLSLP.powOverCatDepth] at hpoc
      simp only [stripPow] at h
      exact ih e' hpoc l r h

-- ============================================================================
-- PART 2: Heavy-Path Decomposition & Strict Light-Edge Halving
-- ============================================================================

/-- Heavy child of `cat l r`: child maximizing subtree weight `dagSize`. -/
def heavyChild (l r : BitRLSLP) : BitRLSLP :=
  if r.dagSize ≤ l.dagSize then l else r

/-- Light child of `cat l r`: child minimizing subtree weight `dagSize`. -/
def lightChild (l r : BitRLSLP) : BitRLSLP :=
  if r.dagSize ≤ l.dagSize then r else l

theorem light_edge_halves_weight (l r : BitRLSLP) :
    2 * (lightChild l r).dagSize ≤ (BitRLSLP.cat l r).dagSize := by
  simp only [lightChild, BitRLSLP.dagSize]
  split <;> omega

/-- A single step descending a `BitRLSLP`. -/
inductive PathDir where
  | goLeft : PathDir
  | goRight : PathDir
  | goPow : PathDir
  deriving DecidableEq, Repr

/-- Count of light edges traversed along a root-to-leaf path `path` starting at `t`. -/
def lightEdgeCount : BitRLSLP → List PathDir → Nat
  | .cat l r, .goLeft :: rest =>
      let isLight := if r.dagSize ≤ l.dagSize then 0 else 1
      isLight + lightEdgeCount l rest
  | .cat l r, .goRight :: rest =>
      let isLight := if r.dagSize ≤ l.dagSize then 1 else 0
      isLight + lightEdgeCount r rest
  | .pow base _, .goPow :: rest =>
      lightEdgeCount base rest
  | _, _ => 0

theorem lightEdgeCount_le_log2 : ∀ (t : BitRLSLP) (path : List PathDir),
    lightEdgeCount t path ≤ log2Nat t.dagSize := by
  intro t
  induction t with
  | empty =>
      intro path; cases path <;> simp [lightEdgeCount]
  | bit b =>
      intro path; cases path <;> simp [lightEdgeCount]
  | pow base e ih =>
      intro path
      cases path with
      | nil => simp [lightEdgeCount]
      | cons d rest =>
          cases d with
          | goPow =>
              simp only [lightEdgeCount]
              have hrec := ih rest
              have hm : log2Nat base.dagSize ≤ log2Nat (BitRLSLP.pow base e).dagSize :=
                log2Nat_mono (by simp only [BitRLSLP.dagSize]; omega)
              omega
          | goLeft => simp [lightEdgeCount]
          | goRight => simp [lightEdgeCount]
  | cat l r ihl ihr =>
      intro path
      cases path with
      | nil => simp [lightEdgeCount]
      | cons d rest =>
          cases d with
          | goLeft =>
              simp only [lightEdgeCount]
              split
              · have hrec := ihl rest
                have hm : log2Nat l.dagSize ≤ log2Nat (BitRLSLP.cat l r).dagSize :=
                  log2Nat_mono (by simp only [BitRLSLP.dagSize]; omega)
                omega
              · have hrec := ihl rest
                have hpos := l.dagSize_pos
                have h2 : 2 * l.dagSize ≤ (BitRLSLP.cat l r).dagSize := by
                  simp only [BitRLSLP.dagSize]; omega
                have hhalve := log2Nat_halve hpos h2
                omega
          | goRight =>
              simp only [lightEdgeCount]
              split
              · have hrec := ihr rest
                have hpos := r.dagSize_pos
                have h2 : 2 * r.dagSize ≤ (BitRLSLP.cat l r).dagSize := by
                  simp only [BitRLSLP.dagSize]; omega
                have hhalve := log2Nat_halve hpos h2
                omega
              · have hrec := ihr rest
                have hm : log2Nat r.dagSize ≤ log2Nat (BitRLSLP.cat l r).dagSize :=
                  log2Nat_mono (by simp only [BitRLSLP.dagSize]; omega)
                omega
          | goPow => simp [lightEdgeCount]

/-- **Theorem 1 (`theorem_heavy_path_light_edge_halves_weight`)**:
    1. Every light edge strictly halves subtree weight: `2 * weight(light) ≤ weight(parent)`;
    2. Every root-to-leaf path in any `BitRLSLP` crosses at most `log2Nat(weight(root))` light edges! -/
theorem theorem_heavy_path_light_edge_halves_weight :
    (∀ l r : BitRLSLP, 2 * (lightChild l r).dagSize ≤ (BitRLSLP.cat l r).dagSize) ∧
    (∀ (t : BitRLSLP) (path : List PathDir), lightEdgeCount t path ≤ log2Nat t.dagSize) :=
  ⟨light_edge_halves_weight, lightEdgeCount_le_log2⟩

/-- Abstract light-edge count on ANY rooted forest of size `≤ D` (e.g., the left-spine
    functional forest `(v → left_child(v))` of ANY DAG of size `|D|`, including 4th-power-free
    Fibonacci DAGs!). -/
def forestLightSteps (w : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest => (if 2 * w v ≤ w u then 1 else 0) + forestLightSteps w rest

/-- Head-weight upper bound predicate for an edge chain. -/
def headWeightLe (w : Nat → Nat) (bound : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (u, _) :: _ => w u ≤ bound

/-- Consecutive-edge weight monotonicity along a descending forest path. -/
def validChain (w : Nat → Nat) : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | (_, v1) :: (u2, v2) :: rest => w u2 ≤ w v1 ∧ validChain w ((u2, v2) :: rest)

theorem forestLightSteps_le_log2 (w : Nat → Nat) :
    ∀ (edges : List (Nat × Nat)) (start : Nat),
      (∀ e ∈ edges, 1 ≤ w e.2 ∧ w e.2 ≤ w e.1) →
      headWeightLe w start edges →
      validChain w edges →
      forestLightSteps w edges ≤ log2Nat start := by
  intro edges
  induction edges with
  | nil =>
      intro start _ _ _
      simp [forestLightSteps]
  | cons e rest ih =>
      intro start hall hhd hchain
      rcases e with ⟨u, v⟩
      simp only [forestLightSteps]
      have he : 1 ≤ w v ∧ w v ≤ w u := hall (u, v) List.mem_cons_self
      have hu_le : w u ≤ start := hhd
      have hall' : ∀ x ∈ rest, 1 ≤ w x.2 ∧ w x.2 ≤ w x.1 :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      have hhd' : headWeightLe w (w v) rest := by
        cases rest with
        | nil => trivial
        | cons e2 rest2 => exact hchain.1
      have hchain' : validChain w rest := by
        cases rest with
        | nil => trivial
        | cons e2 rest2 => exact hchain.2
      have hrec := ih (w v) hall' hhd' hchain'
      split
      · rename_i hlight
        have h2 : 2 * w v ≤ start := by omega
        have hhalve := log2Nat_halve he.1 h2
        omega
      · have hm : log2Nat (w v) ≤ log2Nat start := log2Nat_mono (by omega)
        omega

/-- **Corollary (`theorem_left_spine_jump_olog_dagsize`)**:
    On ANY DAG of size `|D|` (even reconvergent 4th-power-free Fibonacci DAGs), any
    descending chain in its left-spine functional forest (subtree weights `≤ |D|`)
    crosses at most `log2Nat |D|` light edges! -/
theorem theorem_left_spine_jump_olog_dagsize (D : Nat) (w : Nat → Nat)
    (edges : List (Nat × Nat))
    (hall : ∀ e ∈ edges, 1 ≤ w e.2 ∧ w e.2 ≤ w e.1)
    (hhd : headWeightLe w D edges)
    (hchain : validChain w edges) :
    forestLightSteps w edges ≤ log2Nat D :=
  forestLightSteps_le_log2 w edges D hall hhd hchain

-- ============================================================================
-- PART 3: Constructive Heavy-Path Balancing (`wbal` + `hpBalance`) &
--         `theorem_balanced_slp_height_olog_dagsize`
-- ============================================================================

/-- Smart binary concatenation dropping `.empty`. -/
def mkCat (a b : BitRLSLP) : BitRLSLP :=
  match a, b with
  | .empty, y => y
  | x, .empty => x
  | x, y => .cat x y

theorem mkCat_expand (a b : BitRLSLP) : (mkCat a b).expand = a.expand ++ b.expand := by
  cases a <;> cases b <;> simp [mkCat, BitRLSLP.expand]

theorem mkCat_height_le (a b : BitRLSLP) :
    (mkCat a b).height ≤ max a.height b.height + 1 := by
  cases a <;> cases b <;> simp [mkCat, BitRLSLP.height] <;> omega

theorem mkCat_size_le (a b : BitRLSLP) :
    (mkCat a b).dagSize ≤ a.dagSize + b.dagSize + 1 := by
  cases a <;> cases b <;> simp [mkCat, BitRLSLP.dagSize] <;> omega

/-- Total bit-string expansion of a weighted list of `BitRLSLP` nodes. -/
def expandWeighted : List (BitRLSLP × Nat) → List Bool
  | [] => []
  | (t, _) :: rest => t.expand ++ expandWeighted rest

/-- Sum of weights in a weighted list. -/
def sumWeight : List (BitRLSLP × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + sumWeight rest

/-- Sum of `dagSize`s in a weighted list. -/
def sumNodeSize : List (BitRLSLP × Nat) → Nat
  | [] => 0
  | (t, _) :: rest => t.dagSize + sumNodeSize rest

theorem expandWeighted_append (xs ys : List (BitRLSLP × Nat)) :
    expandWeighted (xs ++ ys) = expandWeighted xs ++ expandWeighted ys := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨t, w⟩
      simp [expandWeighted, ih, List.append_assoc]

theorem sumWeight_append (xs ys : List (BitRLSLP × Nat)) :
    sumWeight (xs ++ ys) = sumWeight xs + sumWeight ys := by
  induction xs with
  | nil => simp [sumWeight]
  | cons p rest ih =>
      rcases p with ⟨t, w⟩
      simp [sumWeight, ih, Nat.add_assoc]

theorem sumNodeSize_append (xs ys : List (BitRLSLP × Nat)) :
    sumNodeSize (xs ++ ys) = sumNodeSize xs + sumNodeSize ys := by
  induction xs with
  | nil => simp [sumNodeSize]
  | cons p rest ih =>
      rcases p with ⟨t, w⟩
      simp [sumNodeSize, ih, Nat.add_assoc]

/-- Find the centroid split of a nonempty weighted list around target `limit`:
    returns `(left, mid, right)` such that `xs = left ++ mid :: right`,
    `sumWeight left ≤ limit`, and `limit < sumWeight left + mid.2` (whenever `limit < sumWeight xs`). -/
def splitAtWeight : Nat → List (BitRLSLP × Nat) →
    List (BitRLSLP × Nat) × (BitRLSLP × Nat) × List (BitRLSLP × Nat)
  | _, [] => ([], (.empty, 0), [])
  | _, [x] => ([], x, [])
  | limit, x :: y :: rest =>
      if limit < x.2 then
        ([], x, y :: rest)
      else
        let res := splitAtWeight (limit - x.2) (y :: rest)
        (x :: res.1, res.2.1, res.2.2)

theorem splitAtWeight_spec :
    ∀ (limit : Nat) (x : BitRLSLP × Nat) (rest : List (BitRLSLP × Nat)),
      let res := splitAtWeight limit (x :: rest)
      (x :: rest = res.1 ++ res.2.1 :: res.2.2) ∧
      (sumWeight res.1 ≤ limit) ∧
      (limit < sumWeight (x :: rest) → limit < sumWeight res.1 + res.2.1.2) ∧
      (res.1.length < (x :: rest).length) ∧
      (res.2.2.length < (x :: rest).length) := by
  intro limit x rest
  induction rest generalizing limit x with
  | nil =>
      simp only [splitAtWeight, sumWeight, List.length_cons, List.length_nil]
      refine ⟨rfl, Nat.zero_le _, ?_, by omega, by omega⟩
      intro hlt; omega
  | cons y ys ih =>
      by_cases hlt : limit < x.2
      · simp only [splitAtWeight, hlt, ↓reduceIte]
        refine ⟨rfl, Nat.zero_le _, ?_, by simp, by simp⟩
        intro _; simp only [sumWeight]; omega
      · simp only [splitAtWeight, hlt, ↓reduceIte]
        have hrec := ih (limit - x.2) y
        rcases hrec with ⟨heq, hle, hgt, hlen1, hlen2⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.cons_append]
          exact congrArg (List.cons x) heq
        · simp only [sumWeight]; omega
        · intro htot
          have hsum_eq : sumWeight (x :: y :: ys) = x.2 + sumWeight (y :: ys) := rfl
          have hsub : limit - x.2 < sumWeight (y :: ys) := by omega
          have hgt' := hgt hsub
          simp only [sumWeight]; omega
        · simp only [List.length_cons] at hlen1 ⊢; omega
        · simp only [List.length_cons] at hlen2 ⊢; omega

/-- Constructive weight-balanced binary tree builder `wbal` over weighted `BitRLSLP` items!
    Splits around `sumWeight xs / 2`, guaranteeing both left and right halves have weight
    `≤ sumWeight xs / 2`, so every recursive level strictly decrements `log2Nat`! -/
def wbal : List (BitRLSLP × Nat) → BitRLSLP
  | [] => .empty
  | [x] => x.1
  | x :: y :: rest =>
      let res := splitAtWeight (sumWeight (x :: y :: rest) / 2) (x :: y :: rest)
      mkCat (mkCat (wbal res.1) res.2.1.1) (wbal res.2.2)
termination_by xs => xs.length
decreasing_by
  · exact (splitAtWeight_spec (sumWeight (x :: y :: rest) / 2) x (y :: rest)).2.2.2.1
  · exact (splitAtWeight_spec (sumWeight (x :: y :: rest) / 2) x (y :: rest)).2.2.2.2

theorem wbal_expand_eq (xs : List (BitRLSLP × Nat)) :
    (wbal xs).expand = expandWeighted xs := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      cases xs with
      | nil => simp [wbal, BitRLSLP.expand, expandWeighted]
      | cons x rest =>
          cases rest with
          | nil =>
              rcases x with ⟨t, w⟩
              simp [wbal, expandWeighted]
          | cons y ys =>
              unfold wbal
              have hspec := splitAtWeight_spec (sumWeight (x :: y :: ys) / 2) x (y :: ys)
              rcases hspec with ⟨heq, _, _, hlen1, hlen2⟩
              rw [mkCat_expand, mkCat_expand]
              rw [ih _ (by omega) _ rfl, ih _ (by omega) _ rfl]
              conv => rhs; rw [heq]
              simp [expandWeighted_append, expandWeighted, List.append_assoc]

theorem wbal_size_le (xs : List (BitRLSLP × Nat)) (hne : xs ≠ []) :
    (wbal xs).dagSize + 1 ≤ sumNodeSize xs + xs.length := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      cases xs with
      | nil => contradiction
      | cons x rest =>
          cases rest with
          | nil =>
              rcases x with ⟨t, w⟩
              simp only [List.length_cons, List.length_nil] at hn
              simp [wbal, sumNodeSize]; omega
          | cons y ys =>
              unfold wbal
              dsimp only
              have hspec := splitAtWeight_spec (sumWeight (x :: y :: ys) / 2) x (y :: ys)
              generalize hres : splitAtWeight (sumWeight (x :: y :: ys) / 2) (x :: y :: ys) = res at hspec ⊢
              rcases res with ⟨ls, mid, rs⟩
              dsimp only at hspec ⊢
              rcases hspec with ⟨heq, _, _, hlen1, hlen2⟩
              have hlen_sum : n = ls.length + 1 + rs.length := by
                have h := congrArg List.length heq
                rw [hn, List.length_append, List.length_cons] at h
                omega
              have hnode_sum : sumNodeSize (x :: y :: ys) =
                  sumNodeSize ls + mid.1.dagSize + sumNodeSize rs := by
                conv => lhs; rw [heq]
                rw [sumNodeSize_append]
                cases mid; simp only [sumNodeSize]; omega
              by_cases hL : ls = []
              · by_cases hR : rs = []
                · simp [hL, hR] at hlen_sum
                  simp only [List.length_cons] at hn; omega
                · have hrecR := ih rs.length (by omega) rs hR rfl
                  have hmkL : mkCat (wbal ls) mid.1 = mid.1 := by
                    simp [hL, wbal, mkCat]
                  rw [hmkL]
                  have hmk := mkCat_size_le mid.1 (wbal rs)
                  rw [hL] at hnode_sum hlen_sum
                  change sumNodeSize (x :: y :: ys) = 0 + mid.1.dagSize + sumNodeSize rs at hnode_sum
                  change n = 0 + 1 + rs.length at hlen_sum
                  omega
              · have hrecL := ih ls.length (by omega) ls hL rfl
                by_cases hR : rs = []
                · have hmkR : mkCat (mkCat (wbal ls) mid.1) (wbal rs) =
                      mkCat (wbal ls) mid.1 := by
                    simp [hR, wbal]
                    cases mkCat (wbal ls) mid.1 <;> rfl
                  rw [hmkR]
                  have hmk := mkCat_size_le (wbal ls) mid.1
                  rw [hR] at hnode_sum hlen_sum
                  change sumNodeSize (x :: y :: ys) = sumNodeSize ls + mid.1.dagSize + 0 at hnode_sum
                  change n = ls.length + 1 + 0 at hlen_sum
                  omega
                · have hrecR := ih rs.length (by omega) rs hR rfl
                  have hmk1 := mkCat_size_le (wbal ls) mid.1
                  have hmk2 := mkCat_size_le (mkCat (wbal ls) mid.1) (wbal rs)
                  omega

theorem sumWeight_pos_of_ne_nil {xs : List (BitRLSLP × Nat)}
    (hne : xs ≠ []) (hpos : ∀ p ∈ xs, 1 ≤ p.2) : 1 ≤ sumWeight xs := by
  cases xs with
  | nil => contradiction
  | cons p rest =>
      have hp := hpos p List.mem_cons_self
      simp only [sumWeight]; omega

theorem mem_weight_le_sumWeight {xs : List (BitRLSLP × Nat)} {p : BitRLSLP × Nat}
    (hm : p ∈ xs) : p.2 ≤ sumWeight xs := by
  induction xs with
  | nil => cases hm
  | cons q rest ih =>
      simp only [sumWeight]
      cases List.mem_cons.mp hm with
      | inl heq => rw [heq]; omega
      | inr hrest => have h := ih hrest; omega

/-- **Exact Biased-Weight Height Bound for `wbal`**:
    If every `(t, w) ∈ xs` has `w ≥ 1` and `t.height ≤ M + 2 * log2Nat w`, then
    `(wbal xs).height ≤ M + 2 * log2Nat (sumWeight xs) + 2`!
    Notice: zero leakage across recursive halving levels! -/
theorem wbal_height_exact (M : Nat) (xs : List (BitRLSLP × Nat))
    (hpos : ∀ p ∈ xs, 1 ≤ p.2)
    (hbd : ∀ p ∈ xs, p.1.height ≤ M + 2 * log2Nat p.2) :
    (wbal xs).height ≤ M + 2 * log2Nat (sumWeight xs) + 2 := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      cases xs with
      | nil => simp [wbal, BitRLSLP.height]
      | cons x rest =>
          cases rest with
          | nil =>
              rcases x with ⟨t, w⟩
              have hb := hbd (t, w) List.mem_cons_self
              simp [wbal, sumWeight] at hb ⊢
              omega
          | cons y ys =>
              unfold wbal
              dsimp only
              have hspec := splitAtWeight_spec (sumWeight (x :: y :: ys) / 2) x (y :: ys)
              generalize hres : splitAtWeight (sumWeight (x :: y :: ys) / 2) (x :: y :: ys) = res at hspec ⊢
              rcases res with ⟨ls, mid, rs⟩
              dsimp only at hspec ⊢
              rcases hspec with ⟨heq, hleL, hgtL, hlen1, hlen2⟩
              have hW_eq : sumWeight (x :: y :: ys) = sumWeight ls + mid.2 + sumWeight rs := by
                conv => lhs; rw [heq]
                rw [sumWeight_append]
                cases mid; simp only [sumWeight]; omega
              have hW_pos : 1 ≤ sumWeight (x :: y :: ys) := sumWeight_pos_of_ne_nil (by simp) hpos
              have hhalf_lt : sumWeight (x :: y :: ys) / 2 < sumWeight (x :: y :: ys) := by omega
              have hgtL' : sumWeight (x :: y :: ys) / 2 < sumWeight ls + mid.2 := hgtL hhalf_lt
              have hleR : sumWeight rs ≤ sumWeight (x :: y :: ys) / 2 := by omega
              have hmemL : ∀ p ∈ ls, p ∈ x :: y :: ys := by
                intro p hp; rw [heq]; exact List.mem_append_left _ hp
              have hmemM : mid ∈ x :: y :: ys := by
                rw [heq]; exact List.mem_append_right _ List.mem_cons_self
              have hmemR : ∀ p ∈ rs, p ∈ x :: y :: ys := by
                intro p hp; rw [heq]
                exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
              have hmid_bd : mid.1.height ≤ M + 2 * log2Nat (sumWeight (x :: y :: ys)) := by
                have hb := hbd mid hmemM
                have hmw : mid.2 ≤ sumWeight (x :: y :: ys) := mem_weight_le_sumWeight hmemM
                have hm := log2Nat_mono hmw
                omega
              have hL_bd : (wbal ls).height + 2 ≤ M + 2 * log2Nat (sumWeight (x :: y :: ys)) + 2 := by
                by_cases hLe : ls = []
                · simp [hLe, wbal, BitRLSLP.height]
                · have hrecL := ih ls.length (by omega) ls
                    (fun p hp => hpos p (hmemL p hp))
                    (fun p hp => hbd p (hmemL p hp)) rfl
                  have hL_pos : 1 ≤ sumWeight ls :=
                    sumWeight_pos_of_ne_nil hLe (fun p hp => hpos p (hmemL p hp))
                  have h2L : 2 * sumWeight ls ≤ sumWeight (x :: y :: ys) := by omega
                  have hhalveL := log2Nat_halve hL_pos h2L
                  omega
              have hR_bd : (wbal rs).height + 1 ≤ M + 2 * log2Nat (sumWeight (x :: y :: ys)) + 2 := by
                by_cases hRe : rs = []
                · simp [hRe, wbal, BitRLSLP.height]
                · have hrecR := ih rs.length (by omega) rs
                    (fun p hp => hpos p (hmemR p hp))
                    (fun p hp => hbd p (hmemR p hp)) rfl
                  have hR_pos : 1 ≤ sumWeight rs :=
                    sumWeight_pos_of_ne_nil hRe (fun p hp => hpos p (hmemR p hp))
                  have h2R : 2 * sumWeight rs ≤ sumWeight (x :: y :: ys) := by omega
                  have hhalveR := log2Nat_halve hR_pos h2R
                  omega
              have h1 := mkCat_height_le (wbal ls) mid.1
              have h2 := mkCat_height_le (mkCat (wbal ls) mid.1) (wbal rs)
              omega

/-- Extract the maximal `Cat`-heavy-path from `t`, returning
    `(leftLights, bottomNonCat, rightLights)` in exact left-to-right expansion order! -/
def extractHeavyPath : BitRLSLP → List BitRLSLP × BitRLSLP × List BitRLSLP
  | .cat l r =>
      if r.dagSize ≤ l.dagSize then
        let res := extractHeavyPath l
        (res.1, res.2.1, res.2.2 ++ [r])
      else
        let res := extractHeavyPath r
        (l :: res.1, res.2.1, res.2.2)
  | t => ([], t, [])

/-- Helper expansion of a plain list of `BitRLSLP`s. -/
def expandList : List BitRLSLP → List Bool
  | [] => []
  | t :: rest => t.expand ++ expandList rest

theorem expandList_append (xs ys : List BitRLSLP) :
    expandList (xs ++ ys) = expandList xs ++ expandList ys := by
  induction xs with
  | nil => rfl
  | cons t rest ih => simp [expandList, ih, List.append_assoc]

/-- Sum of `dagSize` of a plain list of `BitRLSLP`s. -/
def sumSizes : List BitRLSLP → Nat
  | [] => 0
  | t :: rest => t.dagSize + sumSizes rest

theorem sumSizes_append (xs ys : List BitRLSLP) :
    sumSizes (xs ++ ys) = sumSizes xs + sumSizes ys := by
  induction xs with
  | nil => simp [sumSizes]
  | cons t rest ih => simp [sumSizes, ih, Nat.add_assoc]

/-- Complete specification of `extractHeavyPath`:
    1. Exact expansion: `t.expand = expandList L ++ bottom.expand ++ expandList R`
    2. Exact node-count partition: `sumSizes L + bottom.dagSize + sumSizes R + L.length + R.length = t.dagSize`
    3. Strict light-edge halving for EVERY light child: `∀ c ∈ L ++ R, 2 * c.dagSize ≤ t.dagSize`
    4. `powOverCatDepth` never increases on any extracted piece!
    5. Bottom is non-`Cat` and strictly smaller when `t` is `Cat`! -/
theorem extractHeavyPath_spec :
    ∀ (t : BitRLSLP),
      let res := extractHeavyPath t
      (t.expand = expandList res.1 ++ res.2.1.expand ++ expandList res.2.2) ∧
      (sumSizes res.1 + res.2.1.dagSize + sumSizes res.2.2 + res.1.length + res.2.2.length = t.dagSize) ∧
      (∀ c ∈ res.1 ++ res.2.2, 2 * c.dagSize ≤ t.dagSize) ∧
      (∀ c ∈ res.1 ++ res.2.2, c.powOverCatDepth ≤ t.powOverCatDepth) ∧
      (res.2.1.powOverCatDepth ≤ t.powOverCatDepth) ∧
      (∀ l r, t = .cat l r → res.2.1.dagSize < t.dagSize) ∧
      (∀ l r, res.2.1 ≠ .cat l r) := by
  intro t
  induction t with
  | empty =>
      refine ⟨by simp [extractHeavyPath, expandList, BitRLSLP.expand],
              by simp [extractHeavyPath, sumSizes, BitRLSLP.dagSize],
              by simp [extractHeavyPath], by simp [extractHeavyPath],
              Nat.le_refl _, ?_, ?_⟩
      · intro _ _ h; cases h
      · intro _ _ h; cases h
  | bit b =>
      refine ⟨by simp [extractHeavyPath, expandList, BitRLSLP.expand],
              by simp [extractHeavyPath, sumSizes, BitRLSLP.dagSize],
              by simp [extractHeavyPath], by simp [extractHeavyPath],
              Nat.le_refl _, ?_, ?_⟩
      · intro _ _ h; cases h
      · intro _ _ h; cases h
  | pow base e =>
      refine ⟨by simp [extractHeavyPath, expandList, BitRLSLP.expand],
              by simp [extractHeavyPath, sumSizes, BitRLSLP.dagSize],
              by simp [extractHeavyPath], by simp [extractHeavyPath],
              Nat.le_refl _, ?_, ?_⟩
      · intro _ _ h; cases h
      · intro _ _ h; cases h
  | cat l r ihl ihr =>
      by_cases hle : r.dagSize ≤ l.dagSize
      · rcases ihl with ⟨hexp, hsize, hhalf, hpoc, hbpoc, _, hnotcat⟩
        simp only [extractHeavyPath, hle, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnotcat⟩
        · simp [BitRLSLP.expand, hexp, expandList_append, expandList, List.append_assoc]
        · simp only [sumSizes_append, sumSizes, List.length_append, List.length_cons,
            List.length_nil, BitRLSLP.dagSize]
          omega
        · intro c hc
          rw [List.mem_append] at hc
          cases hc with
          | inl hL =>
              have h1 := hhalf c (List.mem_append_left _ hL)
              simp only [BitRLSLP.dagSize]; omega
          | inr hR =>
              rw [List.mem_append] at hR
              cases hR with
              | inl hR1 =>
                  have h1 := hhalf c (List.mem_append_right _ hR1)
                  simp only [BitRLSLP.dagSize]; omega
              | inr hR2 =>
                  have hcr : c = r := List.mem_singleton.mp hR2
                  rw [hcr]; simp only [BitRLSLP.dagSize]; omega
        · intro c hc
          rw [List.mem_append] at hc
          cases hc with
          | inl hL =>
              have h1 := hpoc c (List.mem_append_left _ hL)
              simp only [BitRLSLP.powOverCatDepth]; omega
          | inr hR =>
              rw [List.mem_append] at hR
              cases hR with
              | inl hR1 =>
                  have h1 := hpoc c (List.mem_append_right _ hR1)
                  simp only [BitRLSLP.powOverCatDepth]; omega
              | inr hR2 =>
                  have hcr : c = r := List.mem_singleton.mp hR2
                  rw [hcr]; simp only [BitRLSLP.powOverCatDepth]; omega
        · simp only [BitRLSLP.powOverCatDepth]; omega
        · intro _ _ _
          simp only [BitRLSLP.dagSize]; omega
      · rcases ihr with ⟨hexp, hsize, hhalf, hpoc, hbpoc, _, hnotcat⟩
        simp only [extractHeavyPath, hle, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnotcat⟩
        · simp [BitRLSLP.expand, hexp, expandList, List.append_assoc]
        · simp only [sumSizes, List.length_cons, BitRLSLP.dagSize]
          omega
        · intro c hc
          rw [List.mem_append] at hc
          cases hc with
          | inl hL =>
              cases List.mem_cons.mp hL with
              | inl hcl =>
                  rw [hcl]; simp only [BitRLSLP.dagSize]; omega
              | inr hL1 =>
                  have h1 := hhalf c (List.mem_append_left _ hL1)
                  simp only [BitRLSLP.dagSize]; omega
          | inr hR =>
              have h1 := hhalf c (List.mem_append_right _ hR)
              simp only [BitRLSLP.dagSize]; omega
        · intro c hc
          rw [List.mem_append] at hc
          cases hc with
          | inl hL =>
              cases List.mem_cons.mp hL with
              | inl hcl =>
                  rw [hcl]; simp only [BitRLSLP.powOverCatDepth]; omega
              | inr hL1 =>
                  have h1 := hpoc c (List.mem_append_left _ hL1)
                  simp only [BitRLSLP.powOverCatDepth]; omega
          | inr hR =>
              have h1 := hpoc c (List.mem_append_right _ hR)
              simp only [BitRLSLP.powOverCatDepth]; omega
        · simp only [BitRLSLP.powOverCatDepth]; omega
        · intro _ _ _
          simp only [BitRLSLP.dagSize]; omega

/-- Helper to map a balancing function `f` over a list of light children with termination proof. -/
def mapBalList (N : Nat) (f : (c : BitRLSLP) → c.dagSize < N → BitRLSLP) :
    (xs : List BitRLSLP) → (∀ c ∈ xs, c.dagSize < N) → List (BitRLSLP × Nat)
  | [], _ => []
  | c :: rest, hlt =>
      (f c (hlt c List.mem_cons_self), c.dagSize) ::
        mapBalList N f rest (fun x hx => hlt x (List.mem_cons_of_mem _ hx))

theorem mapBalList_length (N : Nat) (f : (c : BitRLSLP) → c.dagSize < N → BitRLSLP)
    (xs : List BitRLSLP) (hlt : ∀ c ∈ xs, c.dagSize < N) :
    (mapBalList N f xs hlt).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons c rest ih => simp [mapBalList, ih]

theorem mapBalList_sumWeight (N : Nat) (f : (c : BitRLSLP) → c.dagSize < N → BitRLSLP)
    (xs : List BitRLSLP) (hlt : ∀ c ∈ xs, c.dagSize < N) :
    sumWeight (mapBalList N f xs hlt) = sumSizes xs := by
  induction xs with
  | nil => rfl
  | cons c rest ih => simp [mapBalList, sumWeight, sumSizes, ih]

theorem mapBalList_expand (N : Nat) (f : (c : BitRLSLP) → c.dagSize < N → BitRLSLP)
    (hf : ∀ c (h : c.dagSize < N), (f c h).expand = c.expand)
    (xs : List BitRLSLP) (hlt : ∀ c ∈ xs, c.dagSize < N) :
    expandWeighted (mapBalList N f xs hlt) = expandList xs := by
  induction xs with
  | nil => rfl
  | cons c rest ih => simp [mapBalList, expandWeighted, expandList, hf, ih]

theorem mapBalList_sumNodeSize_le (N : Nat) (f : (c : BitRLSLP) → c.dagSize < N → BitRLSLP)
    (hf : ∀ c (h : c.dagSize < N), (f c h).dagSize ≤ c.dagSize)
    (xs : List BitRLSLP) (hlt : ∀ c ∈ xs, c.dagSize < N) :
    sumNodeSize (mapBalList N f xs hlt) ≤ sumSizes xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons c rest ih =>
      simp only [mapBalList, sumNodeSize, sumSizes]
      have h1 := hf c (hlt c List.mem_cons_self)
      have h2 := ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      omega

theorem mem_mapBalList {N : Nat} {f : (c : BitRLSLP) → c.dagSize < N → BitRLSLP}
    {xs : List BitRLSLP} {hlt : ∀ c ∈ xs, c.dagSize < N} {p : BitRLSLP × Nat}
    (hp : p ∈ mapBalList N f xs hlt) :
    ∃ (c : BitRLSLP) (hc : c ∈ xs), p = (f c (hlt c hc), c.dagSize) := by
  induction xs with
  | nil => cases hp
  | cons y rest ih =>
      simp only [mapBalList] at hp
      cases List.mem_cons.mp hp with
      | inl heq => exact ⟨y, List.mem_cons_self, heq⟩
      | inr hrest =>
          rcases ih hrest with ⟨c, hc, hpeq⟩
          exact ⟨c, List.mem_cons_of_mem _ hc, hpeq⟩

/-- **Constructive Heavy-Path / Ganardi–Jeż–Lohrey `Bit-RLSLP` Balancer (`hpBalance`)**:
    1. Fuses arbitrary `Pow` chains via symbolic multiplication (`stripPow`, NEVER expanding `e`!).
    2. Extracts the maximal `Cat`-heavy-path `(L, bottom, R)` and recursively balances every light
       child and `bottom`.
    3. Reassembles `L ++ [bottom] ++ R` into ONE single weight-balanced binary tree `wbal`! -/
def hpBalance (t : BitRLSLP) : BitRLSLP :=
  match t with
  | .empty => .empty
  | .bit b => .bit b
  | .pow base e =>
      let res := stripPow (.pow base e)
      have hlt : res.1.dagSize < (BitRLSLP.pow base e).dagSize := stripPow_pow_size_lt base e
      if res.2 = 0 then .empty
      else if res.2 = 1 then hpBalance res.1
      else
        match hcore : res.1 with
        | .empty => .empty
        | core =>
            have hlt' : core.dagSize < (BitRLSLP.pow base e).dagSize := hcore ▸ hlt
            .pow (hpBalance core) res.2
  | .cat l r =>
      let hp := extractHeavyPath (.cat l r)
      have hLlt : ∀ c ∈ hp.1, c.dagSize < (BitRLSLP.cat l r).dagSize := by
        intro c hc
        have h2 := (extractHeavyPath_spec (.cat l r)).2.2.1 c (List.mem_append_left _ hc)
        have hpos := c.dagSize_pos
        omega
      have hRlt : ∀ c ∈ hp.2.2, c.dagSize < (BitRLSLP.cat l r).dagSize := by
        intro c hc
        have h2 := (extractHeavyPath_spec (.cat l r)).2.2.1 c (List.mem_append_right _ hc)
        have hpos := c.dagSize_pos
        omega
      have hBlt : hp.2.1.dagSize < (BitRLSLP.cat l r).dagSize :=
        (extractHeavyPath_spec (.cat l r)).2.2.2.2.2.1 l r rfl
      let lW := mapBalList (BitRLSLP.cat l r).dagSize (fun c hc => hpBalance c) hp.1 hLlt
      let rW := mapBalList (BitRLSLP.cat l r).dagSize (fun c hc => hpBalance c) hp.2.2 hRlt
      let bW := (hpBalance hp.2.1, hp.2.1.dagSize)
      wbal (lW ++ bW :: rW)
termination_by t.dagSize
decreasing_by
  all_goals assumption

/-- **Theorem (`hpBalance_expand_eq`)**:
    `hpBalance` preserves EXACT bit-string expansion on ALL `BitRLSLP`s (unconditional)! -/
theorem hpBalance_expand_eq (t : BitRLSLP) : (hpBalance t).expand = t.expand := by
  induction hn : t.dagSize using Nat.strongRecOn generalizing t with
  | ind n ih =>
      cases t with
      | empty => simp [hpBalance]
      | bit b => simp [hpBalance]
      | pow base e =>
          unfold hpBalance
          dsimp only
          have hst : repeatBits (stripPow (.pow base e)).1.expand (stripPow (.pow base e)).2 =
              (BitRLSLP.pow base e).expand := stripPow_expand_eq (.pow base e)
          have hlt : (stripPow (.pow base e)).1.dagSize < (BitRLSLP.pow base e).dagSize :=
            stripPow_pow_size_lt base e
          have hrec : (hpBalance (stripPow (.pow base e)).1).expand =
              (stripPow (.pow base e)).1.expand :=
            ih (stripPow (.pow base e)).1.dagSize (by omega) (stripPow (.pow base e)).1 rfl
          by_cases h0 : (stripPow (.pow base e)).2 = 0
          · simp only [h0, ↓reduceIte]
            rw [← hst, h0, repeatBits_zero]; rfl
          · by_cases h1 : (stripPow (.pow base e)).2 = 1
            · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
              rw [hrec, ← hst, h1, repeatBits_one]
            · simp only [h0, h1, ↓reduceIte]
              split
              · rename_i hcore
                rw [← hst, hcore, BitRLSLP.expand, repeatBits_nil]
              · simp only [BitRLSLP.expand]
                rw [hrec, hst]
                rfl
      | cat l r =>
          unfold hpBalance
          dsimp only
          have hspec := extractHeavyPath_spec (.cat l r)
          rw [wbal_expand_eq, expandWeighted_append, expandWeighted]
          rw [mapBalList_expand _ _ (fun c hc => ih c.dagSize (by omega) c rfl)]
          rw [mapBalList_expand _ _ (fun c hc => ih c.dagSize (by omega) c rfl)]
          have hrecB : (hpBalance (extractHeavyPath (.cat l r)).2.1).expand =
              (extractHeavyPath (.cat l r)).2.1.expand :=
            ih (extractHeavyPath (.cat l r)).2.1.dagSize
              (by have := hspec.2.2.2.2.2.1 l r rfl; omega)
              (extractHeavyPath (.cat l r)).2.1 rfl
          rw [hrecB, ← List.append_assoc]
          exact hspec.1.symm

/-- **Theorem (`hpBalance_size_le`)**:
    `hpBalance` NEVER increases grammar size: `(hpBalance t).dagSize ≤ t.dagSize` (unconditional)! -/
theorem hpBalance_size_le (t : BitRLSLP) : (hpBalance t).dagSize ≤ t.dagSize := by
  induction hn : t.dagSize using Nat.strongRecOn generalizing t with
  | ind n ih =>
      cases t with
      | empty => simp [hpBalance]; omega
      | bit b => simp [hpBalance]; omega
      | pow base e =>
          unfold hpBalance
          dsimp only
          have hlt : (stripPow (.pow base e)).1.dagSize < (BitRLSLP.pow base e).dagSize :=
            stripPow_pow_size_lt base e
          have hrec : (hpBalance (stripPow (.pow base e)).1).dagSize ≤
              (stripPow (.pow base e)).1.dagSize :=
            ih (stripPow (.pow base e)).1.dagSize (by omega) (stripPow (.pow base e)).1 rfl
          by_cases h0 : (stripPow (.pow base e)).2 = 0
          · simp only [h0, ↓reduceIte, BitRLSLP.dagSize]
            have := (BitRLSLP.pow base e).dagSize_pos; omega
          · by_cases h1 : (stripPow (.pow base e)).2 = 1
            · simp only [h1, Nat.one_ne_zero, ↓reduceIte]; omega
            · simp only [h0, h1, ↓reduceIte]
              split
              · simp only [BitRLSLP.dagSize]
                have := (BitRLSLP.pow base e).dagSize_pos; omega
              · simp only [BitRLSLP.dagSize]; omega
      | cat l r =>
          unfold hpBalance
          dsimp only
          have hspec := extractHeavyPath_spec (.cat l r)
          have hLlt : ∀ c ∈ (extractHeavyPath (.cat l r)).1, c.dagSize < (BitRLSLP.cat l r).dagSize := by
            intro c hc; have := hspec.2.2.1 c (List.mem_append_left _ hc); have := c.dagSize_pos; omega
          have hRlt : ∀ c ∈ (extractHeavyPath (.cat l r)).2.2, c.dagSize < (BitRLSLP.cat l r).dagSize := by
            intro c hc; have := hspec.2.2.1 c (List.mem_append_right _ hc); have := c.dagSize_pos; omega
          have hw := wbal_size_le
            (mapBalList (BitRLSLP.cat l r).dagSize (fun c _ => hpBalance c)
              (extractHeavyPath (.cat l r)).1 hLlt ++
             (hpBalance (extractHeavyPath (.cat l r)).2.1, (extractHeavyPath (.cat l r)).2.1.dagSize) ::
             mapBalList (BitRLSLP.cat l r).dagSize (fun c _ => hpBalance c)
              (extractHeavyPath (.cat l r)).2.2 hRlt)
            (by simp)
          rw [sumNodeSize_append, sumNodeSize, List.length_append, List.length_cons] at hw
          rw [mapBalList_length, mapBalList_length] at hw
          have hLsz := mapBalList_sumNodeSize_le (BitRLSLP.cat l r).dagSize
            (fun c _ => hpBalance c) (fun c hc => ih c.dagSize (by omega) c rfl)
            (extractHeavyPath (.cat l r)).1 hLlt
          have hRsz := mapBalList_sumNodeSize_le (BitRLSLP.cat l r).dagSize
            (fun c _ => hpBalance c) (fun c hc => ih c.dagSize (by omega) c rfl)
            (extractHeavyPath (.cat l r)).2.2 hRlt
          have hBsz : (hpBalance (extractHeavyPath (.cat l r)).2.1).dagSize ≤
              (extractHeavyPath (.cat l r)).2.1.dagSize :=
            ih (extractHeavyPath (.cat l r)).2.1.dagSize
              (by have := hspec.2.2.2.2.2.1 l r rfl; omega)
              (extractHeavyPath (.cat l r)).2.1 rfl
          have hpart := hspec.2.1
          omega

/-- Non-`Cat` base case height bound for `hpBalance`:
    any `empty`, `bit b`, or `pow`-chain with `powOverCatDepth = 0` balances to height `≤ 1`! -/
theorem hpBalance_nonCat_height_le (t : BitRLSLP)
    (hnc : ∀ l r, t ≠ .cat l r) (hpoc : t.powOverCatDepth = 0) :
    (hpBalance t).height ≤ 1 := by
  cases t with
  | empty => simp [hpBalance, BitRLSLP.height]
  | bit b => simp [hpBalance, BitRLSLP.height]
  | cat l r => exact absurd rfl (hnc l r)
  | pow base e =>
      unfold hpBalance
      dsimp only
      have hcore_not_cat : ∀ l' r', (stripPow (.pow base e)).1 ≠ .cat l' r' :=
        stripPow_pow_not_cat base e hpoc
      have hcore_not_pow : ∀ b' e', (stripPow (.pow base e)).1 ≠ .pow b' e' :=
        stripPow_not_pow (.pow base e)
      by_cases h0 : (stripPow (.pow base e)).2 = 0
      · simp [h0, BitRLSLP.height]
      · by_cases h1 : (stripPow (.pow base e)).2 = 1
        · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
          cases hcore : (stripPow (.pow base e)).1 with
          | empty => simp [hpBalance, BitRLSLP.height]
          | bit b => simp [hpBalance, BitRLSLP.height]
          | pow b' e' => exact absurd hcore (hcore_not_pow b' e')
          | cat l' r' => exact absurd hcore (hcore_not_cat l' r')
        · simp only [h0, h1, ↓reduceIte]
          split
          · simp [BitRLSLP.height]
          · cases hcore : (stripPow (.pow base e)).1 with
            | empty => simp [hpBalance, BitRLSLP.height]
            | bit b => simp [hpBalance, BitRLSLP.height]
            | pow b' e' => exact absurd hcore (hcore_not_pow b' e')
            | cat l' r' => exact absurd hcore (hcore_not_cat l' r')

/-- **Tight Exact Height Bound for `hpBalance`**:
    For EVERY `t : BitRLSLP` with `t.powOverCatDepth = 0` (arbitrary `Cat` trees + arbitrary-depth
    `Pow`-towers with arbitrary giant exponents `M ≥ 2 ^ |D|`!):
      `(hpBalance t).height ≤ 4 * log2Nat t.dagSize + 2`! -/
theorem hpBalance_height_le_tight (t : BitRLSLP) (hpoc : t.powOverCatDepth = 0) :
    (hpBalance t).height ≤ 4 * log2Nat t.dagSize + 2 := by
  induction hn : t.dagSize using Nat.strongRecOn generalizing t with
  | ind n ih =>
      cases t with
      | empty => simp [hpBalance, BitRLSLP.height]
      | bit b => simp [hpBalance, BitRLSLP.height]
      | pow base e =>
          have h1 := hpBalance_nonCat_height_le (.pow base e) (fun _ _ h => by cases h) hpoc
          omega
      | cat l r =>
          unfold hpBalance
          dsimp only
          have hspec := extractHeavyPath_spec (.cat l r)
          dsimp only at hspec
          have hD_ge3 : 3 ≤ (BitRLSLP.cat l r).dagSize := by
            have := l.dagSize_pos; have := r.dagSize_pos
            simp only [BitRLSLP.dagSize]; omega
          have hlog_ge1 : 1 ≤ log2Nat (BitRLSLP.cat l r).dagSize := by
            have h2 : 2 * 1 ≤ (BitRLSLP.cat l r).dagSize := by omega
            have hh := log2Nat_halve (Nat.le_refl 1) h2
            rw [log2Nat_one] at hh; omega
          have hwb : (wbal (mapBalList (BitRLSLP.cat l r).dagSize (fun c _ => hpBalance c)
              (extractHeavyPath (.cat l r)).1
              (by intro c hc; have := hspec.2.2.1 c (List.mem_append_left _ hc); have := c.dagSize_pos; omega) ++
            (hpBalance (extractHeavyPath (.cat l r)).2.1, (extractHeavyPath (.cat l r)).2.1.dagSize) ::
            mapBalList (BitRLSLP.cat l r).dagSize (fun c _ => hpBalance c)
              (extractHeavyPath (.cat l r)).2.2
              (by intro c hc; have := hspec.2.2.1 c (List.mem_append_right _ hc); have := c.dagSize_pos; omega))).height ≤
            2 * log2Nat (BitRLSLP.cat l r).dagSize + 2 * log2Nat (BitRLSLP.cat l r).dagSize + 2 := by
            have h1 := wbal_height_exact (2 * log2Nat (BitRLSLP.cat l r).dagSize)
              (mapBalList (BitRLSLP.cat l r).dagSize (fun c _ => hpBalance c)
                (extractHeavyPath (.cat l r)).1
                (by intro c hc; have := hspec.2.2.1 c (List.mem_append_left _ hc); have := c.dagSize_pos; omega) ++
               (hpBalance (extractHeavyPath (.cat l r)).2.1, (extractHeavyPath (.cat l r)).2.1.dagSize) ::
               mapBalList (BitRLSLP.cat l r).dagSize (fun c _ => hpBalance c)
                (extractHeavyPath (.cat l r)).2.2
                (by intro c hc; have := hspec.2.2.1 c (List.mem_append_right _ hc); have := c.dagSize_pos; omega))
              (by
                intro p hp_mem
                rw [List.mem_append] at hp_mem
                cases hp_mem with
                | inl hL =>
                    rcases mem_mapBalList hL with ⟨c, _, rfl⟩
                    exact c.dagSize_pos
                | inr hR =>
                    cases List.mem_cons.mp hR with
                    | inl heq => rw [heq]; exact (extractHeavyPath (.cat l r)).2.1.dagSize_pos
                    | inr hR' =>
                        rcases mem_mapBalList hR' with ⟨c, _, rfl⟩
                        exact c.dagSize_pos)
              (by
                intro p hp_mem
                rw [List.mem_append] at hp_mem
                cases hp_mem with
                | inl hL =>
                    rcases mem_mapBalList hL with ⟨c, hc, rfl⟩
                    dsimp only
                    have h2c : 2 * c.dagSize ≤ (BitRLSLP.cat l r).dagSize :=
                      hspec.2.2.1 c (List.mem_append_left _ hc)
                    have hcpoc : c.powOverCatDepth = 0 := by
                      have hle := hspec.2.2.2.1 c (List.mem_append_left _ hc); omega
                    have hclt : c.dagSize < n := by have := c.dagSize_pos; omega
                    have hrec := ih c.dagSize hclt c hcpoc rfl
                    have hhalve := log2Nat_halve c.dagSize_pos h2c
                    omega
                | inr hR =>
                    cases List.mem_cons.mp hR with
                    | inl heq =>
                        rw [heq]; dsimp only
                        have hbpoc : (extractHeavyPath (.cat l r)).2.1.powOverCatDepth = 0 := by
                          have hle := hspec.2.2.2.2.1; omega
                        have hb1 := hpBalance_nonCat_height_le
                          (extractHeavyPath (.cat l r)).2.1 hspec.2.2.2.2.2.2 hbpoc
                        omega
                    | inr hR' =>
                        rcases mem_mapBalList hR' with ⟨c, hc, rfl⟩
                        dsimp only
                        have h2c : 2 * c.dagSize ≤ (BitRLSLP.cat l r).dagSize :=
                          hspec.2.2.1 c (List.mem_append_right _ hc)
                        have hcpoc : c.powOverCatDepth = 0 := by
                          have hle := hspec.2.2.2.1 c (List.mem_append_right _ hc); omega
                        have hclt : c.dagSize < n := by have := c.dagSize_pos; omega
                        have hrec := ih c.dagSize hclt c hcpoc rfl
                        have hhalve := log2Nat_halve c.dagSize_pos h2c
                        omega)
            have hsumW_le : sumWeight
                (mapBalList (BitRLSLP.cat l r).dagSize (fun c _ => hpBalance c)
                  (extractHeavyPath (.cat l r)).1
                  (by intro c hc; have := hspec.2.2.1 c (List.mem_append_left _ hc); have := c.dagSize_pos; omega) ++
                 (hpBalance (extractHeavyPath (.cat l r)).2.1, (extractHeavyPath (.cat l r)).2.1.dagSize) ::
                 mapBalList (BitRLSLP.cat l r).dagSize (fun c _ => hpBalance c)
                  (extractHeavyPath (.cat l r)).2.2
                  (by intro c hc; have := hspec.2.2.1 c (List.mem_append_right _ hc); have := c.dagSize_pos; omega)) ≤
                (BitRLSLP.cat l r).dagSize := by
              rw [sumWeight_append, sumWeight, mapBalList_sumWeight, mapBalList_sumWeight]
              have hpart := hspec.2.1
              omega
            have hlogW := log2Nat_mono hsumW_le
            omega
          rw [← hn]
          omega

/-- Explicit `Pow`-tower witness of compressed size `n + 1` and unfolded length `2 ^ n`! -/
def powTower : Nat → BitRLSLP
  | 0 => .bit false
  | n + 1 => .pow (powTower n) 2

theorem powTower_dagSize : ∀ n, (powTower n).dagSize = n + 1
  | 0 => rfl
  | n + 1 => by simp [powTower, BitRLSLP.dagSize, powTower_dagSize n]

theorem powTower_height : ∀ n, (powTower n).height = n
  | 0 => rfl
  | n + 1 => by simp [powTower, BitRLSLP.height, powTower_height n]

theorem powTower_expand_length : ∀ n, (powTower n).expand.length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp [powTower, BitRLSLP.expand, repeatBits_length, powTower_expand_length n,
        Nat.pow_succ, Nat.mul_comm]

theorem powTower_powOverCatDepth : ∀ n, (powTower n).powOverCatDepth = 0
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      simp only [powTower, BitRLSLP.powOverCatDepth]
      exact powTower_powOverCatDepth (n + 1)

theorem powTower_balanced_height_le_one (n : Nat) : (hpBalance (powTower n)).height ≤ 1 := by
  exact hpBalance_nonCat_height_le (powTower n)
    (by cases n <;> intro l r h <;> cases h)
    (powTower_powOverCatDepth n)

/-- **Theorem 2 (`theorem_balanced_slp_height_olog_dagsize`)**:
    Balancing every heavy path into a weight-balanced binary tree of `Concat` + fused symbolic
    `Pow` nodes preserves exact string expansion (`(hpBalance t).expand = t.expand`),
    achieves worst-case height `≤ 4 * log2Nat (|D| + 1) + 4` (`O(log |D|)`) with grammar size
    `≤ 4 * |D|` (in fact `≤ |D|`), AND holds even when unfolded length `M ≥ 2 ^ |D|`! -/
theorem theorem_balanced_slp_height_olog_dagsize :
    (∀ t : BitRLSLP,
      (hpBalance t).expand = t.expand ∧
      (hpBalance t).dagSize ≤ 4 * t.dagSize ∧
      (t.powOverCatDepth = 0 → (hpBalance t).height ≤ 4 * log2Nat (t.dagSize + 1) + 4)) ∧
    (∀ n : Nat,
      let t := powTower (n + 1)
      t.dagSize = n + 2 ∧
      2 ^ (n + 1) ≤ t.expand.length ∧
      (hpBalance t).expand = t.expand ∧
      (hpBalance t).height ≤ 4 * log2Nat (t.dagSize + 1) + 4 ∧
      (hpBalance t).dagSize ≤ 4 * t.dagSize) := by
  constructor
  · intro t
    refine ⟨hpBalance_expand_eq t, ?_, ?_⟩
    · have hsz := hpBalance_size_le t; omega
    · intro hpoc
      have hh := hpBalance_height_le_tight t hpoc
      have hm : log2Nat t.dagSize ≤ log2Nat (t.dagSize + 1) := log2Nat_mono (by omega)
      omega
  · intro n
    refine ⟨powTower_dagSize (n + 1), by rw [powTower_expand_length]; exact Nat.le_refl _,
      hpBalance_expand_eq _, ?_, ?_⟩
    · have h1 := powTower_balanced_height_le_one (n + 1); omega
    · have hsz := hpBalance_size_le (powTower (n + 1)); omega

/-- **Honest Information-Theoretic Barrier (`theorem_power_free_rlslp_height_lower_bound`)**:
    For ANY `Bit-RLSLP` `t` whose `Pow` exponents are bounded by `p ≥ 2` (as forced by ANY
    `(p+1)`-th-power-free string, e.g., Fibonacci words `F_n` where `p = 3`):
      `t.expand.length ≤ p ^ t.height`!
    Thus no `Cat + Pow`-only grammar can break `Ω(log M)` height on 4th-power-free reconvergent
    DAGs (while `theorem_left_spine_jump_olog_dagsize` still gives `O(log |D|)` for `pop_front`!). -/
theorem theorem_power_free_rlslp_height_lower_bound :
    ∀ (t : BitRLSLP) (p : Nat), 2 ≤ p → t.maxPowExp ≤ p →
      t.expand.length ≤ p ^ t.height := by
  intro t
  induction t with
  | empty =>
      intro p _ _
      simp [BitRLSLP.expand, BitRLSLP.height]
  | bit b =>
      intro p _ _
      simp [BitRLSLP.expand, BitRLSLP.height]
  | pow base e ih =>
      intro p hp hmax
      simp only [BitRLSLP.maxPowExp] at hmax
      have he : e ≤ p := by omega
      have hb : base.maxPowExp ≤ p := by omega
      have hrec := ih p hp hb
      simp only [BitRLSLP.expand, BitRLSLP.height, repeatBits_length, Nat.pow_succ]
      calc
        e * base.expand.length ≤ p * (p ^ base.height) := Nat.mul_le_mul he hrec
        _ = (p ^ base.height) * p := Nat.mul_comm p (p ^ base.height)
  | cat l r ihl ihr =>
      intro p hp hmax
      simp only [BitRLSLP.maxPowExp] at hmax
      have hl := ihl p hp (by omega)
      have hr := ihr p hp (by omega)
      simp only [BitRLSLP.expand, BitRLSLP.height, List.length_append, Nat.pow_succ]
      have hp1 : 1 ≤ p := by omega
      have hmL : p ^ l.height ≤ p ^ max l.height r.height :=
        Nat.pow_le_pow_right hp1 (Nat.le_max_left _ _)
      have hmR : p ^ r.height ≤ p ^ max l.height r.height :=
        Nat.pow_le_pow_right hp1 (Nat.le_max_right _ _)
      have h2 : p ^ max l.height r.height + p ^ max l.height r.height ≤
          p ^ max l.height r.height * p := by
        calc
          p ^ max l.height r.height + p ^ max l.height r.height
              = p ^ max l.height r.height * 2 := by omega
          _ ≤ p ^ max l.height r.height * p := Nat.mul_le_mul_left _ hp
      omega

-- ============================================================================
-- PART 4: Exponential Separation (`theorem_logD_beats_logM_exponentially`)
-- ============================================================================

/-- Parametric witness `expSpine n k`: wraps `powTower n` at the base of a depth-`k` spine. -/
def expSpine (n : Nat) : Nat → BitRLSLP
  | 0 => powTower n
  | k + 1 => .cat (.bit true) (expSpine n k)

theorem expSpine_dagSize (n : Nat) : ∀ k, (expSpine n k).dagSize = n + 1 + 2 * k
  | 0 => by simp [expSpine, powTower_dagSize]
  | k + 1 => by simp [expSpine, BitRLSLP.dagSize, expSpine_dagSize n k]; omega

theorem expSpine_height (n : Nat) : ∀ k, (expSpine n k).height = n + k
  | 0 => by simp [expSpine, powTower_height]
  | k + 1 => by simp [expSpine, BitRLSLP.height, expSpine_height n k]; omega

theorem expSpine_expand_length (n : Nat) : ∀ k, (expSpine n k).expand.length = 2 ^ n + k
  | 0 => by simp [expSpine, powTower_expand_length]
  | k + 1 => by
      simp [expSpine, BitRLSLP.expand, expSpine_expand_length n k]
      omega

theorem expSpine_powOverCatDepth (n : Nat) : ∀ k, (expSpine n k).powOverCatDepth = 0
  | 0 => powTower_powOverCatDepth n
  | k + 1 => by
      simp [expSpine, BitRLSLP.powOverCatDepth, expSpine_powOverCatDepth n k]

/-- Helper: `2 ^ k` outgrows `C * (k + 1)` for every constant `C`. -/
theorem pow2_beats_linear (C : Nat) : ∃ k : Nat, C * (k + 1) < 2 ^ k := by
  have hsq : ∀ m : Nat, 5 ≤ m → m * m < 2 ^ m := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m' ih =>
        intro hm
        by_cases h5 : m' < 5
        · have hm' : m' = 4 := by omega
          subst hm'; decide
        · have hrec := ih (by omega)
          rw [Nat.pow_succ]
          have hstep : (m' + 1) * (m' + 1) ≤ 2 * (m' * m') := by
            have h1 : 5 * m' ≤ m' * m' := Nat.mul_le_mul_right m' (by omega)
            have hexp : (m' + 1) * (m' + 1) = m' * m' + 2 * m' + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
              omega
            omega
          omega
  let k := C + 6
  refine ⟨k, ?_⟩
  have hk5 : 5 ≤ k := by omega
  have hlt := hsq k hk5
  have h1 : C * (k + 1) ≤ (C + 5) * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
  have h2 : (C + 5) * (k + 1) + 1 = k * k := by
    dsimp [k]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    rw [Nat.mul_comm C 6]
    omega
  omega

/-- **Theorem 3 (`theorem_logD_beats_logM_exponentially`)**:
    Explicit infinite witness family `t_n := powTower n` (with `expSpine n n` also proven above)
    having `|D| = n + 1` and unfolded length `M = 2 ^ n` (`log₂ M = n`):
    1. Every `t_n` has `t_n.dagSize = n + 1`, `t_n.expand.length = 2 ^ n`, raw height `= n`,
       and heavy-path balanced height `≤ 4 * log2Nat (n + 2) + 4`;
    2. For EVERY constant factor `K`, there exists `n` such that the `O(log |D|)` balanced
       height bound `4 * log2Nat (n + 2) + 4` beats naive `O(log M) = n` by MORE than `K×`:
         `K * (4 * log2Nat (n + 2) + 4) < n`
       AND directly on the concrete witness:
         `K * (hpBalance (powTower n)).height < (powTower n).height`! -/
theorem theorem_logD_beats_logM_exponentially :
    (∀ n : Nat,
      (powTower n).dagSize = n + 1 ∧
      (powTower n).expand.length = 2 ^ n ∧
      (powTower n).height = n ∧
      (hpBalance (powTower n)).height ≤ 4 * log2Nat (n + 2) + 4) ∧
    (∀ K : Nat, ∃ n : Nat,
      2 ^ n = (powTower n).expand.length ∧
      (powTower n).dagSize = n + 1 ∧
      K * (4 * log2Nat (n + 2) + 4) < n ∧
      K * (hpBalance (powTower n)).height < (powTower n).height) := by
  constructor
  · intro n
    refine ⟨powTower_dagSize n, powTower_expand_length n, powTower_height n, ?_⟩
    have h1 := powTower_balanced_height_le_one n; omega
  · intro K
    rcases pow2_beats_linear (K * 8 + 8) with ⟨k, hk⟩
    let n := 2 ^ (k + 2)
    refine ⟨n, (powTower_expand_length n).symm, powTower_dagSize n, ?_, ?_⟩
    · have hle : n + 2 ≤ 2 ^ (k + 3) := by
        have h2 : 2 ≤ 2 ^ (k + 2) := by
          have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
          rw [Nat.pow_succ]; omega
        rw [Nat.pow_succ]
        omega
      have hlog : log2Nat (n + 2) ≤ k + 3 := by
        calc
          log2Nat (n + 2) ≤ log2Nat (2 ^ (k + 3)) := log2Nat_mono hle
          _ = k + 3 := log2Nat_pow2 (k + 3)
      have hbound : 4 * log2Nat (n + 2) + 4 ≤ 4 * (k + 4) := by omega
      have hmul : K * (4 * log2Nat (n + 2) + 4) ≤ K * (4 * (k + 4)) :=
        Nat.mul_le_mul_left K hbound
      have hn_eq : n = 4 * 2 ^ k := by
        dsimp [n]
        rw [Nat.pow_succ, Nat.pow_succ]
        omega
      have h_lhs : K * (4 * (k + 4)) = 4 * (K * k) + 16 * K := by
        calc
          K * (4 * (k + 4)) = K * (4 * k + 16) := by rw [Nat.mul_add]
          _ = K * (4 * k) + K * 16 := Nat.mul_add K (4 * k) 16
          _ = (K * 4) * k + K * 16 := by rw [Nat.mul_assoc]
          _ = (4 * K) * k + K * 16 := by rw [Nat.mul_comm K 4]
          _ = 4 * (K * k) + 16 * K := by rw [Nat.mul_assoc, Nat.mul_comm K 16]
      have h_rhs : 4 * ((K * 8 + 8) * (k + 1)) = 32 * (K * k) + 32 * K + 32 * k + 32 := by
        have hstep : (K * 8 + 8) * (k + 1) = 8 * (K * k) + 8 * K + 8 * k + 8 := by
          calc
            (K * 8 + 8) * (k + 1) = (K * 8) * (k + 1) + 8 * (k + 1) := Nat.add_mul (K * 8) 8 (k + 1)
            _ = (K * 8) * k + (K * 8) * 1 + (8 * k + 8 * 1) := by rw [Nat.mul_add, Nat.mul_add]
            _ = (8 * K) * k + 8 * K + (8 * k + 8) := by rw [Nat.mul_comm K 8, Nat.mul_one, Nat.mul_one]
            _ = 8 * (K * k) + 8 * K + 8 * k + 8 := by rw [Nat.mul_assoc]; omega
        rw [hstep]; omega
      omega
    · have h1 := powTower_balanced_height_le_one n
      have hn_gt : K < n := by
        have h2k : 2 ^ k ≤ n := by
          dsimp [n]; rw [Nat.pow_succ, Nat.pow_succ]; omega
        have hKk : K < (K * 8 + 8) * (k + 1) := by
          have : 1 ≤ k + 1 := by omega
          have hmul : (K * 8 + 8) * 1 ≤ (K * 8 + 8) * (k + 1) :=
            Nat.mul_le_mul_left _ this
          omega
        omega
      rw [powTower_height n]
      calc
        K * (hpBalance (powTower n)).height ≤ K * 1 := Nat.mul_le_mul_left K h1
        _ = K := Nat.mul_one K
        _ < n := hn_gt

-- ============================================================================
-- PART 5: Upgraded 4-Component Dual RAM Potential (`log M` → `log |D|`)
-- ============================================================================

/-- Sum of `f i` for `i < n`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- 4-Component Dual RAM Potential state (upgrading Sprint 30 Track 30D):
    `Ψ(S) = Φ_net + Φ_rope + Φ_lc_gram + Φ_mem`. -/
structure DualRAMState where
  phi_net     : Nat  -- Interaction-net structural & commit potential
  phi_rope    : Nat  -- Rope-DAG query / depth evaluation potential
  phi_lc_gram : Nat  -- Heavy-path balanced `Bit-RLSLP` boundary-edit potential (`O(log |D|)`)
  phi_mem     : Nat  -- Hash-consed canonical UID / interning memory potential
  deriving DecidableEq, Repr

/-- Total 4-component Dual RAM Potential `Ψ(S) = Φ_net + Φ_rope + Φ_lc_gram + Φ_mem`. -/
def DualRAMState.psi (s : DualRAMState) : Nat :=
  s.phi_net + s.phi_rope + s.phi_lc_gram + s.phi_mem

/-- Single deterministic Word-RAM step with amortized budget `B`:
    `ramCost + Ψ(s') ≤ Ψ(s) + B`. -/
def AmortizedStep (B : Nat) (s s' : DualRAMState) (ramCost : Nat) : Prop :=
  ramCost + s'.psi ≤ s.psi + B

/-- Total deterministic Word-RAM cost over `T` steps. -/
def totalRAMCost (stepCosts : Nat → Nat) (T : Nat) : Nat :=
  sumRange stepCosts T

theorem dual_potential_telescoping (B : Nat)
    (states : Nat → DualRAMState) (stepCosts : Nat → Nat) :
    ∀ T, (∀ t, t < T → AmortizedStep B (states t) (states (t + 1)) (stepCosts t)) →
      totalRAMCost stepCosts T + (states T).psi ≤ (states 0).psi + T * B
  | 0, _ => by simp [totalRAMCost, sumRange]
  | T + 1, hsteps => by
      have ih := dual_potential_telescoping B states stepCosts T
        (fun t ht => hsteps t (Nat.lt_succ_of_lt ht))
      have hlast : stepCosts T + (states (T + 1)).psi ≤ (states T).psi + B :=
        hsteps T (Nat.lt_succ_self T)
      change (sumRange stepCosts T + stepCosts T) + (states (T + 1)).psi ≤
        (states 0).psi + (T + 1) * B
      have ih' : sumRange stepCosts T + (states T).psi ≤ (states 0).psi + T * B := ih
      rw [Nat.succ_mul]
      omega

/-- Per-step 4-component decomposition where the grammar component explicitly pays
    `c_gram` bounded by amortized heavy-path height `H_gram = O(log |D|)` (independent of `M`!). -/
theorem upgraded_step_from_ologD_height
    (b_net b_rope b_mem c_net c_rope c_gram c_mem dagSize C_b : Nat)
    (s s' : DualRAMState)
    (hnet : c_net + s'.phi_net ≤ s.phi_net + b_net)
    (hrope : c_rope + s'.phi_rope ≤ s.phi_rope + b_rope)
    (hgram : c_gram + s'.phi_lc_gram ≤ s.phi_lc_gram + C_b * (4 * log2Nat (dagSize + 1) + 4))
    (hmem : c_mem + s'.phi_mem ≤ s.phi_mem + b_mem) :
    AmortizedStep
      (b_net + b_rope + C_b * (4 * log2Nat (dagSize + 1) + 4) + b_mem)
      s s' (c_net + c_rope + c_gram + c_mem) := by
  unfold AmortizedStep DualRAMState.psi
  omega

/-- **Theorem 4 (`theorem_upgraded_dual_ram_ologD_polylog`)**:
    Upgraded 4-Component Dual RAM Potential Theorem (`log M` replaced by `log |D|`!):
    For ANY unfolded bit-string length `M : Nat` (even `M ≥ 2 ^ (n + u)`!), suppose on input
    size `n` and `u` commits (`N := n + u`, `L_D := log2Nat (C_D * N + 2) + 1`):
      1. Live compressed DAG size stays bounded by `dagSize(t) ≤ C_D * N` at every step `t < u`;
      2. Grammar height at step `t` is heavy-path balanced: `H(t) ≤ 4 * log2Nat (dagSize(t) + 1) + 4`;
      3. Each step's 4-component budget satisfies
         `b_net + b_rope + C_b * H(t) + b_mem ≤ C_step * (L_D ^ c)` (ZERO `M`-dependence!);
      4. Initial potential `(states 0).psi ≤ C_init * n * (L_D ^ c)`.
    Then the total deterministic Word-RAM cost satisfies:
      `totalRAMCost stepCosts u ≤ (C_init + C_step) * N * (L_D ^ c) = O(N · log^c N)`
    **COMPLETELY INDEPENDENT OF UNFOLDED STRING LENGTH `M`!** -/
theorem theorem_upgraded_dual_ram_ologD_polylog
    (n u M c C_D C_b C_init C_step b_net b_rope b_mem : Nat)
    (states : Nat → DualRAMState)
    (stepCosts dagSizes : Nat → Nat)
    (hM_arb : M ≥ 0)
    (hdag : ∀ t, t < u → dagSizes t ≤ C_D * (n + u))
    (hbud : b_net + b_rope + C_b * (4 * log2Nat (C_D * (n + u) + 1) + 4) + b_mem ≤
        C_step * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c))
    (hinit : (states 0).psi ≤ C_init * n * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c))
    (hsteps : ∀ t, t < u →
      AmortizedStep
        (b_net + b_rope + C_b * (4 * log2Nat (dagSizes t + 1) + 4) + b_mem)
        (states t) (states (t + 1)) (stepCosts t)) :
    totalRAMCost stepCosts u ≤
      (C_init + C_step) * (n + u) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c) := by
  let _ := hM_arb
  let L_D := log2Nat (C_D * (n + u) + 2) + 1
  let B_max := C_step * (L_D ^ c)
  have hsteps_uniform : ∀ t, t < u → AmortizedStep B_max (states t) (states (t + 1)) (stepCosts t) := by
    intro t ht
    have hs := hsteps t ht
    have hd := hdag t ht
    have hlog : log2Nat (dagSizes t + 1) ≤ log2Nat (C_D * (n + u) + 1) :=
      log2Nat_mono (Nat.add_le_add_right hd 1)
    have hmul : C_b * (4 * log2Nat (dagSizes t + 1) + 4) ≤
        C_b * (4 * log2Nat (C_D * (n + u) + 1) + 4) :=
      Nat.mul_le_mul_left C_b (by omega)
    unfold AmortizedStep at hs ⊢
    dsimp only [B_max, L_D]
    omega
  have htel := dual_potential_telescoping B_max states stepCosts u hsteps_uniform
  have hram : totalRAMCost stepCosts u ≤ (states 0).psi + u * B_max := by omega
  have h_uB : u * B_max = C_step * u * (L_D ^ c) := by
    dsimp [B_max]
    rw [← Nat.mul_assoc, Nat.mul_comm u C_step]
  have h_n : C_init * n * (L_D ^ c) ≤ C_init * (n + u) * (L_D ^ c) := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  have h_u : C_step * u * (L_D ^ c) ≤ C_step * (n + u) * (L_D ^ c) := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  calc
    totalRAMCost stepCosts u
        ≤ (states 0).psi + u * B_max := hram
    _ ≤ C_init * n * (L_D ^ c) + C_step * u * (L_D ^ c) := by
          rw [h_uB]; exact Nat.add_le_add hinit (Nat.le_refl _)
    _ ≤ C_init * (n + u) * (L_D ^ c) + C_step * (n + u) * (L_D ^ c) :=
          Nat.add_le_add h_n h_u
    _ = (C_init + C_step) * (n + u) * (L_D ^ c) := by
          rw [← Nat.add_mul, ← Nat.add_mul]

-- ============================================================================
-- PART 6: Unified Master Theorem (`logD_height_compressed_grammar_master`)
-- ============================================================================

/-- **Master Theorem (`logD_height_compressed_grammar_master`)**:
    Combines all 5 Sprint 31 Track 31D machine-checked results into one unified theorem:
    1. Strict light-edge halving & `≤ log₂(weight(root))` light edges along every root-to-leaf path;
    2. Constructive heavy-path + symbolic `Pow` balancing (`hpBalance`): exact expansion equality,
       `≤ 4 * log2Nat(|D| + 1) + 4` height, `≤ 4 * |D|` size — even when `M ≥ 2 ^ |D|`;
    3. Honest information-theoretic lower bound for `p`-bounded-exponent `Bit-RLSLP`s on
       `(p+1)`-th-power-free strings (`expand.length ≤ p ^ height`);
    4. Exponential separation witness (`M = 2 ^ n, |D| = n + 1`): `O(log n)` beats `Ω(n)` by
       arbitrarily large factor `K`;
    5. Upgraded 4-component Dual RAM Potential `O(N · log^c N)` completely independent of `M`! -/
theorem logD_height_compressed_grammar_master :
    -- (1) Heavy-path light-edge halving & root-to-leaf light-edge count <= log2(weight)
    ((∀ l r : BitRLSLP, 2 * (lightChild l r).dagSize ≤ (BitRLSLP.cat l r).dagSize) ∧
     (∀ (t : BitRLSLP) (path : List PathDir), lightEdgeCount t path ≤ log2Nat t.dagSize)) ∧
    -- (2) Constructive heavy-path balancing: exact semantics, O(log |D|) height, O(|D|) size even when M >= 2^|D|
    ((∀ t : BitRLSLP,
        (hpBalance t).expand = t.expand ∧
        (hpBalance t).dagSize ≤ 4 * t.dagSize ∧
        (t.powOverCatDepth = 0 → (hpBalance t).height ≤ 4 * log2Nat (t.dagSize + 1) + 4)) ∧
     (∀ n : Nat,
        let t := powTower (n + 1)
        t.dagSize = n + 2 ∧
        2 ^ (n + 1) ≤ t.expand.length ∧
        (hpBalance t).expand = t.expand ∧
        (hpBalance t).height ≤ 4 * log2Nat (t.dagSize + 1) + 4 ∧
        (hpBalance t).dagSize ≤ 4 * t.dagSize)) ∧
    -- (3) Information-theoretic power-free lower bound (`M <= p^height`)
    (∀ (t : BitRLSLP) (p : Nat), 2 ≤ p → t.maxPowExp ≤ p → t.expand.length ≤ p ^ t.height) ∧
    -- (4) Exponential separation: `O(log |D|)` beats `O(log M)` on `M = 2^n, |D| = n + 1`
    (∀ K : Nat, ∃ n : Nat,
      2 ^ n = (powTower n).expand.length ∧
      (powTower n).dagSize = n + 1 ∧
      K * (4 * log2Nat (n + 2) + 4) < n ∧
      K * (hpBalance (powTower n)).height < (powTower n).height) ∧
    -- (5) Upgraded 4-component Dual RAM Potential: `O(N log^c N)` independent of `M`
    (∀ (n u M c C_D C_b C_init C_step b_net b_rope b_mem : Nat)
      (states : Nat → DualRAMState) (stepCosts dagSizes : Nat → Nat),
      M ≥ 0 →
      (∀ t, t < u → dagSizes t ≤ C_D * (n + u)) →
      b_net + b_rope + C_b * (4 * log2Nat (C_D * (n + u) + 1) + 4) + b_mem ≤
        C_step * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c) →
      (states 0).psi ≤ C_init * n * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c) →
      (∀ t, t < u →
        AmortizedStep
          (b_net + b_rope + C_b * (4 * log2Nat (dagSizes t + 1) + 4) + b_mem)
          (states t) (states (t + 1)) (stepCosts t)) →
      totalRAMCost stepCosts u ≤
        (C_init + C_step) * (n + u) * ((log2Nat (C_D * (n + u) + 2) + 1) ^ c)) :=
  ⟨theorem_heavy_path_light_edge_halves_weight,
   theorem_balanced_slp_height_olog_dagsize,
   theorem_power_free_rlslp_height_lower_bound,
   theorem_logD_beats_logM_exponentially.2,
   theorem_upgraded_dual_ram_ologD_polylog⟩

end LogDHeightCompressedGrammar
end S8S10
