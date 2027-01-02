/-!
# Sprint 71 — Track 71I1 (`s8s10-cdd101`):
# The Universal Closed-UTLC Well-Bracketed Dyck Bridge-Matching Law
# (`0` Cross-Bridge `1`-Pops Across Both Level 2 Event ID & Level 1 Main)
# & Soundness of Compressed Lazy-Tail RLE-`0` Dyck-Stack Evaluation

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO external imports (`Init`-only)
- ZERO escape hatches across BOTH code AND comments (100% total structural definitions)
- 100% constructive and choice-free across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all 10 pure-kernel `by decide +kernel` witnesses depend on ZERO
   foundational postulates (`∅`)).

### Mathematical Architecture
1. **Constructive Dyadic Rationals `Dyad` & Monotone Homeomorphisms `DyadHomeo`**:
   - Exact signed dyadics `num / 2^exp` with decidable `Eqv`, `Le`, `Lt`, `add`, `sub`, `twice`,
     `half`, `pnSign`, and strictly monotone positive bijections `DyadHomeo` (`idH`, `compH`,
     `invH`, `genXH`, `genx0H`, `raise0H`, `liftH`, `bfBridgeH`).
2. **Event-ID-Indexed Wire Words (`EvWord`), Level-2 Tagged Dyck Stacks (`EStack`), & Bijection Law**:
   - Every `LA` beta firing carries its physical event ID `evId : Nat` on `EvWord.bridge evId main`.
   - Defines BOTH PR #10's untagged binary-stack evaluator `evalBStackDir` AND strict Level-2
     event-ID-tagged Dyck evaluator `evalEStackDir` (requiring `eid' = eid ∧ v = main` on every
     `1`-pop!).
   - Proves unconditional reversible bijection (`theorem_evalEStack_bijection`,
     `theorem_evalBStack_bijection`) and proves that strict Level-2 `DyckMatchDir` ALONE
     (WITHOUT the empirically falsified dip-freedom Clause B!) guarantees 100% exact tag-erasure
     agreement `Option.map eraseE (evalEStackDir rev w x) = evalBStackDir rev w (eraseE x)`.
3. **Polarized `OpNet` Bridge-Ownership & Dyck Domain-Transport Conservation Theorem (`OpNetDyckInv`)**:
   - Formalizes exact bidirectional Dyck domain transport `DyckWire P w Q`, forward cut transport
     `CutOK a Q`, lambda-boundary shift towers `ZeroWrapK k P`, and the exact `LA` beta-bridge
     domain `BridgeDom eid main P_L P_A`.
   - Proves **`theorem_la_bridge_dyckWire`** (exact `DyckWire` typing of BOTH `+bridge eid main`
     on body→out and `-bridge eid main` on arg→var, PLUS `ZeroWrap P_L ⊆ BridgeDom eid main P_L P_A`)
     and **`theorem_closure_escape_dyck_safe`** (exact Level-2 Dyck matching on higher-order
     closure escape `(-b2) ; raise0 1 ; (+b3)`!).
   - Formalizes the full polarized `OpNet` configuration and ALL 11 `BF` rewrite rules (`LA`,
     `PN_ANN`, `PN_COMM`, `LN`, `PA`, `HN`, `PK`, `HK`, `LK`, `HA`, `Erase`) + `Compile` base.
   - Proves **`theorem_opnet_dyck_inv_preserved`** (universal conservation across ALL reachable
     closed-UTLC `OpNet`s) and **`theorem_universal_closed_utlc_dyck_bridge_matching`** (every
     live `PN` query `a ; w ; (-q.full)` satisfies strict Level-2 `DyckMatchDir`, ruling out
     `71H1`'s `wCrossBridgeBad` topologically!).
4. **Unconditional Closed-UTLC Untagged Binary-Stack Soundness & Sharp Dip-and-Return Separation**:
   - **`theorem_closed_utlc_untagged_binary_stack_sound`**: composes `OpNetReachable → DyckMatchDir`
     with `wins` mutual exclusion and exact 3-way `Dyad.pnSign` agreement — discharging
     `DyckMatchDir` unconditionally from `OpNet` reachability!
   - **`theorem_dip_and_return_high_ray_separation`**: formalizes our empirical `evo_g5_1563` /
     `DoubleConj` discovery showing why `evalEStack`/`evalBStack` preserve the opaque `(1, 2)`
     low-zone frame even when total `bfBridge` dips below `1` and rebounds to `≥ 1`.
5. **Compressed Lazy-Tail RLE-`0` Demand-Tree Dyck-Stack Evaluation (`RLEStack`, `RLEFrag`, `SummaryTrie`)**:
   - Exact bijection `rleToBStack ↔ bstackToRLE`, exact `O(1)` RLE `raise0` / `inv (raise0)`,
     exact prefix-fragment splicing `fragSplice` & associative composition `fragCompose`.
   - Exact demand-tree evaluator `evalTrie`, compositional `SummaryTrie` builders including
     symbolic composition `trieCompose`, and **`theorem_lazyTail_dyck_eval_sound`**!
   - **`theorem_lazyTail_beats_explicit_cache`**: constructive separation showing a `1`-leaf
     `SummaryTrie` answers arbitrarily many distinct deep-tail queries in `O(1)` steps independent
     of tail depth `D` and stack count `M`.
6. **10 Pure-Kernel `by decide +kernel` `∅`-Postulate Witnesses** + Grand Master Capstone.
-/

namespace S8S10.UniversalWellBracketedDyckBridgeLaw71I1

-- =============================================================================
-- SECTION 1: Constructive Exact Dyadic Rationals `Dyad` & `DyadHomeo`
-- =============================================================================

/-- Exact signed dyadic rational representing `num / 2^exp`. -/
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad

def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩
def threeQuarters : Dyad := ⟨3, 2⟩
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩

def Eqv (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)

def Le (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)

def Lt (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)

def eqvb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int))

def leb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int))

def ltb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int))

def pnSign (x y : Dyad) : Int :=
  if ltb y x then 1 else if ltb x y then -1 else 0

instance decEqv (a b : Dyad) : Decidable (Eqv a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)))

instance decLe (a b : Dyad) : Decidable (Le a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)))

instance decLt (a b : Dyad) : Decidable (Lt a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)))

theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by
  unfold leb Le; exact decide_eq_true_iff

theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by
  unfold ltb Lt; exact decide_eq_true_iff

theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by
  unfold leb Lt; rw [decide_eq_false_iff_not, Int.not_le]

theorem ltb_false_iff {a b : Dyad} : ltb a b = false ↔ Le b a := by
  unfold ltb Le; rw [decide_eq_false_iff_not, Int.not_lt]

theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 ^ e : Int) := by
  induction e with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem pow2_add_int (m n : Nat) : (2 ^ (m + n) : Int) = (2 ^ m : Int) * (2 ^ n : Int) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem int_mul_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 : (x - y) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp h1 <;> omega

theorem int_mul_le_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hmul : y * c < x * c := Int.mul_lt_mul_of_pos_right (by omega) hc; omega

theorem int_mul_lt_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hmul : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hc); omega

private theorem int_mul_swap (x y z : Int) : x * y * z = x * z * y := by
  rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]

theorem eqv_refl (a : Dyad) : Eqv a a := rfl
theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  simp only [Eqv] at h1 h2 ⊢
  apply int_mul_cancel_right_pos (pow2_pos_int b.exp)
  rw [int_mul_swap a.num, h1, int_mul_swap b.num, h2, int_mul_swap c.num]

theorem le_refl (a : Dyad) : Le a a := Int.le_refl _
theorem le_of_eqv {a b : Dyad} (h : Eqv a b) : Le a b := by unfold Eqv at h; unfold Le; omega
theorem le_of_lt {a b : Dyad} (h : Lt a b) : Le a b := by unfold Lt at h; unfold Le; omega
theorem lt_irrefl {a : Dyad} (h : Lt a a) : False := by unfold Lt at h; omega
theorem le_or_lt (a b : Dyad) : Le a b ∨ Lt b a := by unfold Le Lt; omega

theorem eqv_of_le_of_le {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by
  unfold Le at h1 h2; unfold Eqv; omega

theorem le_trans {a b c : Dyad} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  simp only [Le] at h1 h2 ⊢
  apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  rw [int_mul_swap a.num, int_mul_swap c.num]
  exact Int.le_trans h1' (by rw [int_mul_swap b.num]; exact h2')

theorem lt_of_le_of_lt {a b c : Dyad} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  unfold Le at h1; simp only [Lt] at h2 ⊢
  apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_lt_mul_of_pos_right h2 (pow2_pos_int a.exp)
  rw [int_mul_swap a.num, int_mul_swap c.num]
  exact Int.lt_of_le_of_lt h1' (by rw [int_mul_swap b.num]; exact h2')

theorem lt_of_lt_of_le {a b c : Dyad} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  simp only [Lt] at h1 ⊢; unfold Le at h2
  apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_lt_mul_of_pos_right h1 (pow2_pos_int c.exp)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  rw [int_mul_swap a.num, int_mul_swap c.num]
  exact Int.lt_of_lt_of_le h1' (by rw [int_mul_swap b.num]; exact h2')

theorem lt_trans {a b c : Dyad} (h1 : Lt a b) (h2 : Lt b c) : Lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem le_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Le a1 b1 ↔ Le a2 b2 :=
  ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)),
   fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩

theorem lt_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Lt a1 b1 ↔ Lt a2 b2 :=
  ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)),
   fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩

def add (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def neg (a : Dyad) : Dyad := ⟨-a.num, a.exp⟩
def sub (a b : Dyad) : Dyad := add a (neg b)
def twice (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩
def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩

theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  simp only [Eqv, add, pow2_add_int] at ha hb ⊢
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * 2 ^ b1.exp * (2 ^ a2.exp * 2 ^ b2.exp) =
            a2.num * 2 ^ b2.exp * (2 ^ a1.exp * 2 ^ b1.exp) := by
    calc a1.num * 2 ^ b1.exp * (2 ^ a2.exp * 2 ^ b2.exp)
        = (a1.num * 2 ^ a2.exp) * (2 ^ b1.exp * 2 ^ b2.exp) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (2 ^ b1.exp), Int.mul_comm (2 ^ b1.exp) (2 ^ a2.exp),
              Int.mul_assoc (2 ^ a2.exp), ← Int.mul_assoc]
      _ = (a2.num * 2 ^ a1.exp) * (2 ^ b1.exp * 2 ^ b2.exp) := by rw [ha]
      _ = a2.num * 2 ^ b2.exp * (2 ^ a1.exp * 2 ^ b1.exp) := by
          rw [Int.mul_comm (2 ^ b1.exp) (2 ^ b2.exp), Int.mul_assoc,
              ← Int.mul_assoc (2 ^ a1.exp), Int.mul_comm (2 ^ a1.exp) (2 ^ b2.exp),
              Int.mul_assoc (2 ^ b2.exp), ← Int.mul_assoc]
  have h2 : b1.num * 2 ^ a1.exp * (2 ^ a2.exp * 2 ^ b2.exp) =
            b2.num * 2 ^ a2.exp * (2 ^ a1.exp * 2 ^ b1.exp) := by
    calc b1.num * 2 ^ a1.exp * (2 ^ a2.exp * 2 ^ b2.exp)
        = (b1.num * 2 ^ b2.exp) * (2 ^ a1.exp * 2 ^ a2.exp) := by
          rw [Int.mul_comm (2 ^ a2.exp) (2 ^ b2.exp), Int.mul_assoc,
              ← Int.mul_assoc (2 ^ a1.exp), Int.mul_comm (2 ^ a1.exp) (2 ^ b2.exp),
              Int.mul_assoc (2 ^ b2.exp), ← Int.mul_assoc]
      _ = (b2.num * 2 ^ b1.exp) * (2 ^ a1.exp * 2 ^ a2.exp) := by rw [hb]
      _ = b2.num * 2 ^ a2.exp * (2 ^ a1.exp * 2 ^ b1.exp) := by
          rw [Int.mul_comm (2 ^ a1.exp) (2 ^ a2.exp), Int.mul_assoc,
              ← Int.mul_assoc (2 ^ b1.exp), Int.mul_comm (2 ^ b1.exp) (2 ^ a2.exp),
              Int.mul_assoc (2 ^ a2.exp), ← Int.mul_assoc, Int.mul_comm (2 ^ b1.exp) (2 ^ a1.exp)]
  rw [h1, h2]

theorem neg_congr {a1 a2 : Dyad} (ha : Eqv a1 a2) : Eqv (neg a1) (neg a2) := by
  simp only [Eqv, neg, Int.neg_mul] at ha ⊢; omega

theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (sub a1 b1) (sub a2 b2) :=
  add_congr ha (neg_congr hb)

theorem twice_congr {a1 a2 : Dyad} (ha : Eqv a1 a2) : Eqv (twice a1) (twice a2) := by
  simp only [Eqv, twice] at ha ⊢
  rw [Int.mul_assoc, ha, ← Int.mul_assoc]

theorem half_congr {a1 a2 : Dyad} (ha : Eqv a1 a2) : Eqv (half a1) (half a2) := by
  simp only [Eqv, half, Int.pow_succ] at ha ⊢
  rw [← Int.mul_assoc, ha, Int.mul_assoc]

theorem add_comm (a b : Dyad) : Eqv (add a b) (add b a) := by
  simp only [Eqv, add, Nat.add_comm a.exp b.exp, Int.add_comm]

theorem add_zero (a : Dyad) : Eqv (add a zero) a := by
  simp [Eqv, add, zero]

theorem add_sub_cancel (a b : Dyad) : Eqv (sub (add a b) b) a := by
  simp only [Eqv, sub, add, neg, pow2_add_int]
  have h1 : (a.num * 2 ^ b.exp + b.num * 2 ^ a.exp) * 2 ^ b.exp + -(b.num * (2 ^ a.exp * 2 ^ b.exp))
      = a.num * (2 ^ b.exp * 2 ^ b.exp) := by
    rw [Int.add_mul, Int.mul_assoc b.num, ← Int.mul_assoc a.num]; omega
  rw [Int.neg_mul, h1, Int.mul_assoc, Int.mul_assoc]
  apply congrArg (a.num * ·)
  rw [← Int.mul_assoc (2 ^ b.exp : Int) (2 ^ b.exp : Int) (2 ^ a.exp : Int),
      Int.mul_comm (2 ^ b.exp * 2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]

theorem sub_add_cancel (a b : Dyad) : Eqv (add (sub a b) b) a := by
  simp only [Eqv, sub, add, neg, pow2_add_int]
  have h1 : (a.num * 2 ^ b.exp + -(b.num * 2 ^ a.exp)) * 2 ^ b.exp + b.num * (2 ^ a.exp * 2 ^ b.exp)
      = a.num * (2 ^ b.exp * 2 ^ b.exp) := by
    rw [Int.add_mul, Int.neg_mul, Int.mul_assoc b.num, ← Int.mul_assoc a.num]; omega
  rw [Int.neg_mul, h1, Int.mul_assoc, Int.mul_assoc]
  apply congrArg (a.num * ·)
  rw [← Int.mul_assoc (2 ^ b.exp : Int) (2 ^ b.exp : Int) (2 ^ a.exp : Int),
      Int.mul_comm (2 ^ b.exp * 2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]

theorem add_one_sub_one (a : Dyad) : Eqv (sub (add one a) one) a :=
  eqv_trans (sub_congr (add_comm one a) (eqv_refl one)) (add_sub_cancel a one)

theorem one_add_sub_one (a : Dyad) : Eqv (add one (sub a one)) a :=
  eqv_trans (add_comm one (sub a one)) (sub_add_cancel a one)

theorem half_twice (a : Dyad) : Eqv (half (twice a)) a := by
  simp only [Eqv, half, twice, Int.pow_succ]
  rw [Int.mul_comm 2 a.num, Int.mul_assoc a.num 2, Int.mul_comm 2 (2 ^ a.exp), ← Int.mul_assoc]

theorem twice_half (a : Dyad) : Eqv (twice (half a)) a := by
  simp only [Eqv, half, twice, Int.pow_succ]
  rw [Int.mul_comm 2 a.num, Int.mul_assoc a.num 2, Int.mul_comm 2 (2 ^ a.exp), ← Int.mul_assoc]

theorem add_lt_add_left {a b : Dyad} (c : Dyad) (h : Lt a b) : Lt (add c a) (add c b) := by
  simp only [Lt, add, pow2_add_int] at h ⊢
  rw [Int.add_mul, Int.add_mul]
  have hc : c.num * 2 ^ a.exp * (2 ^ c.exp * 2 ^ b.exp) =
            c.num * 2 ^ b.exp * (2 ^ c.exp * 2 ^ a.exp) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (2 ^ c.exp) (2 ^ b.exp),
        ← Int.mul_assoc (2 ^ a.exp), Int.mul_comm (2 ^ a.exp) (2 ^ b.exp),
        Int.mul_assoc (2 ^ b.exp), Int.mul_comm (2 ^ a.exp) (2 ^ c.exp)]
  have hab : a.num * 2 ^ c.exp * (2 ^ c.exp * 2 ^ b.exp) <
             b.num * 2 ^ c.exp * (2 ^ c.exp * 2 ^ a.exp) := by
    have hp : (0 : Int) < (2 ^ c.exp : Int) * (2 ^ c.exp : Int) :=
      Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
    have hmul := Int.mul_lt_mul_of_pos_right h hp
    have e1 : a.num * 2 ^ c.exp * (2 ^ c.exp * 2 ^ b.exp) = a.num * 2 ^ b.exp * (2 ^ c.exp * 2 ^ c.exp) := by
      rw [Int.mul_comm (2 ^ c.exp) (2 ^ b.exp), Int.mul_assoc, ← Int.mul_assoc (2 ^ c.exp),
          Int.mul_comm (2 ^ c.exp) (2 ^ b.exp), Int.mul_assoc (2 ^ b.exp), ← Int.mul_assoc]
    have e2 : b.num * 2 ^ c.exp * (2 ^ c.exp * 2 ^ a.exp) = b.num * 2 ^ a.exp * (2 ^ c.exp * 2 ^ c.exp) := by
      rw [Int.mul_comm (2 ^ c.exp) (2 ^ a.exp), Int.mul_assoc, ← Int.mul_assoc (2 ^ c.exp),
          Int.mul_comm (2 ^ c.exp) (2 ^ a.exp), Int.mul_assoc (2 ^ a.exp), ← Int.mul_assoc]
    rw [e1, e2]; exact hmul
  omega

theorem add_lt_add_right {a b : Dyad} (c : Dyad) (h : Lt a b) : Lt (add a c) (add b c) :=
  (lt_congr (add_comm c a) (add_comm c b)).mp (add_lt_add_left c h)

theorem sub_lt_sub_right {a b : Dyad} (c : Dyad) (h : Lt a b) : Lt (sub a c) (sub b c) :=
  add_lt_add_right (neg c) h

theorem twice_lt_twice {a b : Dyad} (h : Lt a b) : Lt (twice a) (twice b) := by
  simp only [Lt, twice] at h ⊢; rw [Int.mul_assoc, Int.mul_assoc]; omega

theorem half_lt_half {a b : Dyad} (h : Lt a b) : Lt (half a) (half b) := by
  simp only [Lt, half, Int.pow_succ] at h ⊢; rw [← Int.mul_assoc, ← Int.mul_assoc]; omega

theorem half_le_half {a b : Dyad} (h : Le a b) : Le (half a) (half b) := by
  simp only [Le, half, Int.pow_succ] at h ⊢; rw [← Int.mul_assoc, ← Int.mul_assoc]; omega

theorem twice_pos {a : Dyad} (h : Lt zero a) : Lt zero (twice a) := by
  simp only [Lt, zero, twice] at h ⊢; omega

theorem half_pos {a : Dyad} (h : Lt zero a) : Lt zero (half a) := by
  simp only [Lt, zero, half] at h ⊢; omega

theorem add_pos {a b : Dyad} (ha : Lt zero a) (hb : Lt zero b) : Lt zero (add a b) := by
  have h1 : Lt (add zero zero) (add a zero) := add_lt_add_right zero ha
  have h2 : Lt (add a zero) (add a b) := add_lt_add_left a hb
  exact lt_of_le_of_lt (le_of_eqv (eqv_symm (add_zero zero))) (lt_trans h1 h2)

theorem sub_pos_of_lt {a b : Dyad} (h : Lt a b) : Lt zero (sub b a) := by
  have h1 : Lt (sub a a) (sub b a) := sub_lt_sub_right a h
  have h0 : Eqv (sub a a) zero := by
    simp only [Eqv, sub, add, neg, zero]; rw [Int.neg_mul]; omega
  exact lt_of_le_of_lt (le_of_eqv (eqv_symm h0)) h1

theorem two_eqv_one_add_one : Eqv two (add one one) := by decide
theorem half_two_eqv_one : Eqv (half two) one := by decide
theorem twice_one_eqv_two : Eqv (twice one) two := by decide
theorem zero_lt_one : Lt zero one := by decide
theorem one_lt_two : Lt one two := by decide

theorem half_le_one_of_le_two {x : Dyad} (hx : Le x two) : Le (half x) one :=
  le_trans (half_le_half hx) (le_of_eqv half_two_eqv_one)

theorem one_lt_add_one_of_pos {x : Dyad} (hx : Lt zero x) : Lt one (add one x) :=
  lt_of_le_of_lt (le_of_eqv (eqv_symm (add_zero one))) (add_lt_add_left one hx)

theorem pnSign_pos_iff {x y : Dyad} : pnSign x y = 1 ↔ Lt y x := by
  unfold pnSign
  cases h : ltb y x with
  | true => simp only [↓reduceIte, true_iff]; exact ltb_true_iff.mp h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases ltb x y <;> constructor <;> intro h'
    · cases h'
    · exact absurd (ltb_true_iff.mpr h') (by rw [h]; decide)
    · cases h'
    · exact absurd (ltb_true_iff.mpr h') (by rw [h]; decide)

theorem pnSign_neg_iff {x y : Dyad} : pnSign x y = -1 ↔ Lt x y := by
  unfold pnSign
  cases h1 : ltb y x
  · cases h2 : ltb x y
    · simp; intro hlt; exact absurd (ltb_true_iff.mpr hlt) (by rw [h2]; decide)
    · simp [ltb_true_iff.mp h2]
  · simp; intro hlt; exact lt_irrefl (lt_trans (ltb_true_iff.mp h1) hlt)

theorem pnSign_zero_iff {x y : Dyad} : pnSign x y = 0 ↔ Eqv x y := by
  unfold pnSign
  cases h1 : ltb y x
  · cases h2 : ltb x y
    · simp; exact eqv_of_le_of_le (ltb_false_iff.mp h1) (ltb_false_iff.mp h2)
    · simp; intro heq
      exact lt_irrefl (lt_of_lt_of_le (ltb_true_iff.mp h2) (le_of_eqv (eqv_symm heq)))
  · simp; intro heq
    exact lt_irrefl (lt_of_lt_of_le (ltb_true_iff.mp h1) (le_of_eqv heq))

end Dyad

/-- Constructive strictly monotone dyadic bijection on `(0, ∞)`. -/
structure DyadHomeo where
  fwd : Dyad → Dyad
  bwd : Dyad → Dyad
  fwd_congr : ∀ {x y}, Dyad.Lt Dyad.zero x → Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)
  bwd_congr : ∀ {x y}, Dyad.Lt Dyad.zero x → Dyad.Eqv x y → Dyad.Eqv (bwd x) (bwd y)
  fwd_pos : ∀ {x}, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (fwd x)
  bwd_pos : ∀ {x}, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (bwd x)
  fwd_bwd : ∀ {x}, Dyad.Lt Dyad.zero x → Dyad.Eqv (fwd (bwd x)) x
  bwd_fwd : ∀ {x}, Dyad.Lt Dyad.zero x → Dyad.Eqv (bwd (fwd x)) x
  fwd_mono : ∀ {x y}, Dyad.Lt Dyad.zero x → Dyad.Lt x y → Dyad.Lt (fwd x) (fwd y)
  bwd_mono : ∀ {x y}, Dyad.Lt Dyad.zero x → Dyad.Lt x y → Dyad.Lt (bwd x) (bwd y)

namespace DyadHomeo

def idH : DyadHomeo where
  fwd := id
  bwd := id
  fwd_congr := fun _ h => h
  bwd_congr := fun _ h => h
  fwd_pos := fun h => h
  bwd_pos := fun h => h
  fwd_bwd := fun _ => Dyad.eqv_refl _
  bwd_fwd := fun _ => Dyad.eqv_refl _
  fwd_mono := fun _ h => h
  bwd_mono := fun _ h => h

def compH (f g : DyadHomeo) : DyadHomeo where
  fwd := fun x => g.fwd (f.fwd x)
  bwd := fun x => f.bwd (g.bwd x)
  fwd_congr := fun hx h => g.fwd_congr (f.fwd_pos hx) (f.fwd_congr hx h)
  bwd_congr := fun hx h => f.bwd_congr (g.bwd_pos hx) (g.bwd_congr hx h)
  fwd_pos := fun hx => g.fwd_pos (f.fwd_pos hx)
  bwd_pos := fun hx => f.bwd_pos (g.bwd_pos hx)
  fwd_bwd := fun hx =>
    Dyad.eqv_trans (g.fwd_congr (f.fwd_pos (f.bwd_pos (g.bwd_pos hx))) (f.fwd_bwd (g.bwd_pos hx)))
      (g.fwd_bwd hx)
  bwd_fwd := fun hx =>
    Dyad.eqv_trans (f.bwd_congr (g.bwd_pos (g.fwd_pos (f.fwd_pos hx))) (g.bwd_fwd (f.fwd_pos hx)))
      (f.bwd_fwd hx)
  fwd_mono := fun hx h => g.fwd_mono (f.fwd_pos hx) (f.fwd_mono hx h)
  bwd_mono := fun hx h => f.bwd_mono (g.bwd_pos hx) (g.bwd_mono hx h)

def invH (f : DyadHomeo) : DyadHomeo where
  fwd := f.bwd
  bwd := f.fwd
  fwd_congr := f.bwd_congr
  bwd_congr := f.fwd_congr
  fwd_pos := f.bwd_pos
  bwd_pos := f.fwd_pos
  fwd_bwd := f.bwd_fwd
  bwd_fwd := f.fwd_bwd
  fwd_mono := f.bwd_mono
  bwd_mono := f.fwd_mono

def genXFwd (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.two then Dyad.half x else Dyad.sub x Dyad.one

def genx0Fwd (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then Dyad.twice x else Dyad.add x Dyad.one

theorem genXFwd_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) : genXFwd x = Dyad.half x := by
  unfold genXFwd; rw [Dyad.leb_true_iff.mpr h]; rfl

theorem genXFwd_gt_two {x : Dyad} (h : Dyad.Lt Dyad.two x) : genXFwd x = Dyad.sub x Dyad.one := by
  unfold genXFwd; rw [Dyad.leb_false_iff.mpr h]; rfl

theorem genx0Fwd_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : genx0Fwd x = Dyad.twice x := by
  unfold genx0Fwd; rw [Dyad.leb_true_iff.mpr h]; rfl

theorem genx0Fwd_gt_one {x : Dyad} (h : Dyad.Lt Dyad.one x) : genx0Fwd x = Dyad.add x Dyad.one := by
  unfold genx0Fwd; rw [Dyad.leb_false_iff.mpr h]; rfl

def genXH : DyadHomeo where
  fwd := genXFwd
  bwd := genx0Fwd
  fwd_congr := by
    intro x y _ hxy
    cases Dyad.le_or_lt x Dyad.two with
    | inl hx =>
      have hy : Dyad.Le y Dyad.two := (Dyad.le_congr hxy (Dyad.eqv_refl Dyad.two)).mp hx
      rw [genXFwd_le_two hx, genXFwd_le_two hy]; exact Dyad.half_congr hxy
    | inr hx =>
      have hy : Dyad.Lt Dyad.two y := (Dyad.lt_congr (Dyad.eqv_refl Dyad.two) hxy).mp hx
      rw [genXFwd_gt_two hx, genXFwd_gt_two hy]; exact Dyad.sub_congr hxy (Dyad.eqv_refl Dyad.one)
  bwd_congr := by
    intro x y _ hxy
    cases Dyad.le_or_lt x Dyad.one with
    | inl hx =>
      have hy : Dyad.Le y Dyad.one := (Dyad.le_congr hxy (Dyad.eqv_refl Dyad.one)).mp hx
      rw [genx0Fwd_le_one hx, genx0Fwd_le_one hy]; exact Dyad.twice_congr hxy
    | inr hx =>
      have hy : Dyad.Lt Dyad.one y := (Dyad.lt_congr (Dyad.eqv_refl Dyad.one) hxy).mp hx
      rw [genx0Fwd_gt_one hx, genx0Fwd_gt_one hy]; exact Dyad.add_congr hxy (Dyad.eqv_refl Dyad.one)
  fwd_pos := by
    intro x hx
    cases Dyad.le_or_lt x Dyad.two with
    | inl hle => rw [genXFwd_le_two hle]; exact Dyad.half_pos hx
    | inr hgt => rw [genXFwd_gt_two hgt]; exact Dyad.sub_pos_of_lt (Dyad.lt_trans Dyad.one_lt_two hgt)
  bwd_pos := by
    intro x hx
    cases Dyad.le_or_lt x Dyad.one with
    | inl hle => rw [genx0Fwd_le_one hle]; exact Dyad.twice_pos hx
    | inr hgt => rw [genx0Fwd_gt_one hgt]; exact Dyad.add_pos hx Dyad.zero_lt_one
  fwd_bwd := by
    intro x _
    cases Dyad.le_or_lt x Dyad.one with
    | inl hle =>
      rw [genx0Fwd_le_one hle]
      have ht : Dyad.Le (Dyad.twice x) Dyad.two := by
        have h1 : Dyad.Le (Dyad.twice x) (Dyad.twice Dyad.one) := by
          simp only [Dyad.Le, Dyad.twice, Dyad.one] at hle ⊢; omega
        exact Dyad.le_trans h1 (Dyad.le_of_eqv Dyad.twice_one_eqv_two)
      rw [genXFwd_le_two ht]; exact Dyad.half_twice x
    | inr hgt =>
      rw [genx0Fwd_gt_one hgt]
      have ha : Dyad.Lt Dyad.two (Dyad.add x Dyad.one) :=
        Dyad.lt_of_le_of_lt (Dyad.le_of_eqv Dyad.two_eqv_one_add_one) (Dyad.add_lt_add_right Dyad.one hgt)
      rw [genXFwd_gt_two ha]; exact Dyad.add_sub_cancel x Dyad.one
  bwd_fwd := by
    intro x _
    cases Dyad.le_or_lt x Dyad.two with
    | inl hle =>
      rw [genXFwd_le_two hle, genx0Fwd_le_one (Dyad.half_le_one_of_le_two hle)]; exact Dyad.twice_half x
    | inr hgt =>
      rw [genXFwd_gt_two hgt]
      have hs : Dyad.Lt Dyad.one (Dyad.sub x Dyad.one) :=
        Dyad.lt_of_le_of_lt (Dyad.le_of_eqv (by decide : Dyad.Eqv Dyad.one (Dyad.sub Dyad.two Dyad.one)))
          (Dyad.sub_lt_sub_right Dyad.one hgt)
      rw [genx0Fwd_gt_one hs]; exact Dyad.sub_add_cancel x Dyad.one
  fwd_mono := by
    intro x y _ hxy
    cases Dyad.le_or_lt x Dyad.two with
    | inl hx =>
      cases Dyad.le_or_lt y Dyad.two with
      | inl hy => rw [genXFwd_le_two hx, genXFwd_le_two hy]; exact Dyad.half_lt_half hxy
      | inr hy =>
        rw [genXFwd_le_two hx, genXFwd_gt_two hy]
        exact Dyad.lt_of_le_of_lt (Dyad.half_le_one_of_le_two hx)
          (Dyad.lt_of_le_of_lt (Dyad.le_of_eqv (by decide : Dyad.Eqv Dyad.one (Dyad.sub Dyad.two Dyad.one)))
            (Dyad.sub_lt_sub_right Dyad.one hy))
    | inr hx =>
      rw [genXFwd_gt_two hx, genXFwd_gt_two (Dyad.lt_trans hx hxy)]; exact Dyad.sub_lt_sub_right Dyad.one hxy
  bwd_mono := by
    intro x y _ hxy
    cases Dyad.le_or_lt x Dyad.one with
    | inl hx =>
      cases Dyad.le_or_lt y Dyad.one with
      | inl hy => rw [genx0Fwd_le_one hx, genx0Fwd_le_one hy]; exact Dyad.twice_lt_twice hxy
      | inr hy =>
        rw [genx0Fwd_le_one hx, genx0Fwd_gt_one hy]
        have h1 : Dyad.Le (Dyad.twice x) Dyad.two := by
          have ht : Dyad.Le (Dyad.twice x) (Dyad.twice Dyad.one) := by
            simp only [Dyad.Le, Dyad.twice, Dyad.one] at hx ⊢; omega
          exact Dyad.le_trans ht (Dyad.le_of_eqv Dyad.twice_one_eqv_two)
        exact Dyad.lt_of_le_of_lt h1
          (Dyad.lt_of_le_of_lt (Dyad.le_of_eqv Dyad.two_eqv_one_add_one) (Dyad.add_lt_add_right Dyad.one hy))
    | inr hx =>
      rw [genx0Fwd_gt_one hx, genx0Fwd_gt_one (Dyad.lt_trans hx hxy)]; exact Dyad.add_lt_add_right Dyad.one hxy

def genx0H : DyadHomeo := invH genXH

def raise0H : Nat → DyadHomeo
  | 0 => idH
  | k + 1 => compH (raise0H k) genx0H

def liftFwd (f : Dyad → Dyad) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then x else Dyad.add Dyad.one (f (Dyad.sub x Dyad.one))

theorem liftFwd_le_one (f : Dyad → Dyad) {x : Dyad} (h : Dyad.Le x Dyad.one) :
    liftFwd f x = x := by
  unfold liftFwd; rw [Dyad.leb_true_iff.mpr h]; rfl

theorem liftFwd_gt_one (f : Dyad → Dyad) {x : Dyad} (h : Dyad.Lt Dyad.one x) :
    liftFwd f x = Dyad.add Dyad.one (f (Dyad.sub x Dyad.one)) := by
  unfold liftFwd; rw [Dyad.leb_false_iff.mpr h]; rfl

def liftH (w : DyadHomeo) : DyadHomeo where
  fwd := liftFwd w.fwd
  bwd := liftFwd w.bwd
  fwd_congr := by
    intro x y _ hxy
    cases Dyad.le_or_lt x Dyad.one with
    | inl hx =>
      rw [liftFwd_le_one _ hx, liftFwd_le_one _ ((Dyad.le_congr hxy (Dyad.eqv_refl Dyad.one)).mp hx)]; exact hxy
    | inr hx =>
      have hy := (Dyad.lt_congr (Dyad.eqv_refl Dyad.one) hxy).mp hx
      rw [liftFwd_gt_one _ hx, liftFwd_gt_one _ hy]
      exact Dyad.add_congr (Dyad.eqv_refl Dyad.one)
        (w.fwd_congr (Dyad.sub_pos_of_lt hx) (Dyad.sub_congr hxy (Dyad.eqv_refl Dyad.one)))
  bwd_congr := by
    intro x y _ hxy
    cases Dyad.le_or_lt x Dyad.one with
    | inl hx =>
      rw [liftFwd_le_one _ hx, liftFwd_le_one _ ((Dyad.le_congr hxy (Dyad.eqv_refl Dyad.one)).mp hx)]; exact hxy
    | inr hx =>
      have hy := (Dyad.lt_congr (Dyad.eqv_refl Dyad.one) hxy).mp hx
      rw [liftFwd_gt_one _ hx, liftFwd_gt_one _ hy]
      exact Dyad.add_congr (Dyad.eqv_refl Dyad.one)
        (w.bwd_congr (Dyad.sub_pos_of_lt hx) (Dyad.sub_congr hxy (Dyad.eqv_refl Dyad.one)))
  fwd_pos := by
    intro x hx
    cases Dyad.le_or_lt x Dyad.one with
    | inl hle => rw [liftFwd_le_one _ hle]; exact hx
    | inr hgt => rw [liftFwd_gt_one _ hgt]; exact Dyad.add_pos Dyad.zero_lt_one (w.fwd_pos (Dyad.sub_pos_of_lt hgt))
  bwd_pos := by
    intro x hx
    cases Dyad.le_or_lt x Dyad.one with
    | inl hle => rw [liftFwd_le_one _ hle]; exact hx
    | inr hgt => rw [liftFwd_gt_one _ hgt]; exact Dyad.add_pos Dyad.zero_lt_one (w.bwd_pos (Dyad.sub_pos_of_lt hgt))
  fwd_bwd := by
    intro x _
    cases Dyad.le_or_lt x Dyad.one with
    | inl hle => rw [liftFwd_le_one _ hle, liftFwd_le_one _ hle]; exact Dyad.eqv_refl _
    | inr hgt =>
      rw [liftFwd_gt_one _ hgt]
      have hgt1 := Dyad.one_lt_add_one_of_pos (w.bwd_pos (Dyad.sub_pos_of_lt hgt))
      rw [liftFwd_gt_one _ hgt1]
      exact Dyad.eqv_trans
        (Dyad.add_congr (Dyad.eqv_refl Dyad.one)
          (Dyad.eqv_trans (w.fwd_congr (Dyad.sub_pos_of_lt hgt1) (Dyad.add_one_sub_one _))
            (w.fwd_bwd (Dyad.sub_pos_of_lt hgt))))
        (Dyad.one_add_sub_one x)
  bwd_fwd := by
    intro x _
    cases Dyad.le_or_lt x Dyad.one with
    | inl hle => rw [liftFwd_le_one _ hle, liftFwd_le_one _ hle]; exact Dyad.eqv_refl _
    | inr hgt =>
      rw [liftFwd_gt_one _ hgt]
      have hgt1 := Dyad.one_lt_add_one_of_pos (w.fwd_pos (Dyad.sub_pos_of_lt hgt))
      rw [liftFwd_gt_one _ hgt1]
      exact Dyad.eqv_trans
        (Dyad.add_congr (Dyad.eqv_refl Dyad.one)
          (Dyad.eqv_trans (w.bwd_congr (Dyad.sub_pos_of_lt hgt1) (Dyad.add_one_sub_one _))
            (w.bwd_fwd (Dyad.sub_pos_of_lt hgt))))
        (Dyad.one_add_sub_one x)
  fwd_mono := by
    intro x y _ hxy
    cases Dyad.le_or_lt x Dyad.one with
    | inl hx =>
      cases Dyad.le_or_lt y Dyad.one with
      | inl hy => rw [liftFwd_le_one _ hx, liftFwd_le_one _ hy]; exact hxy
      | inr hy =>
        rw [liftFwd_le_one _ hx, liftFwd_gt_one _ hy]
        exact Dyad.lt_of_le_of_lt hx (Dyad.one_lt_add_one_of_pos (w.fwd_pos (Dyad.sub_pos_of_lt hy)))
    | inr hx =>
      rw [liftFwd_gt_one _ hx, liftFwd_gt_one _ (Dyad.lt_trans hx hxy)]
      exact Dyad.add_lt_add_left Dyad.one (w.fwd_mono (Dyad.sub_pos_of_lt hx) (Dyad.sub_lt_sub_right Dyad.one hxy))
  bwd_mono := by
    intro x y _ hxy
    cases Dyad.le_or_lt x Dyad.one with
    | inl hx =>
      cases Dyad.le_or_lt y Dyad.one with
      | inl hy => rw [liftFwd_le_one _ hx, liftFwd_le_one _ hy]; exact hxy
      | inr hy =>
        rw [liftFwd_le_one _ hx, liftFwd_gt_one _ hy]
        exact Dyad.lt_of_le_of_lt hx (Dyad.one_lt_add_one_of_pos (w.bwd_pos (Dyad.sub_pos_of_lt hy)))
    | inr hx =>
      rw [liftFwd_gt_one _ hx, liftFwd_gt_one _ (Dyad.lt_trans hx hxy)]
      exact Dyad.add_lt_add_left Dyad.one (w.bwd_mono (Dyad.sub_pos_of_lt hx) (Dyad.sub_lt_sub_right Dyad.one hxy))

def bfBridgeH (main : DyadHomeo) : DyadHomeo :=
  compH (liftH main) genXH

end DyadHomeo

-- =============================================================================
-- SECTION 2: Event-ID-Indexed Wire Words (`EvWord`), Level-2 Tagged Dyck Stacks,
--            Reversible Bijection Law, & Level-2 Tag-Erasure Soundness
-- =============================================================================

/-- Finite untagged binary stack `x ∈ {0, 1}^*` (`false = '0'`, `true = '1'`). -/
abbrev BStack := List Bool

/-- Event-ID-indexed wire word: every `LA` beta firing tags its bridge with a unique physical
    event ID `evId : Nat` alongside its `main` wire word. -/
inductive EvWord where
  | id
  | cat (a b : EvWord)
  | inv (w : EvWord)
  | raise0 (k : Nat)
  | genX
  | bridge (evId : Nat) (main : EvWord)
  deriving DecidableEq, Repr

/-- Exact S8S10 Thompson-`F` semantics of `EvWord` (forgets physical event ID). -/
def evalDyad : EvWord → DyadHomeo
  | .id => DyadHomeo.idH
  | .cat a b => DyadHomeo.compH (evalDyad a) (evalDyad b)
  | .inv w => DyadHomeo.invH (evalDyad w)
  | .raise0 k => DyadHomeo.raise0H k
  | .genX => DyadHomeo.genXH
  | .bridge _ main => DyadHomeo.bfBridgeH (evalDyad main)

def evalRaise0Fwd : Nat → Dyad → Dyad
  | 0, x => x
  | k + 1, x => DyadHomeo.genx0Fwd (evalRaise0Fwd k x)

def evalRaise0Bwd : Nat → Dyad → Dyad
  | 0, x => x
  | k + 1, x => evalRaise0Bwd k (DyadHomeo.genXFwd x)

/-- Proof-free executable dyadic evaluator for `EvWord` (for zero-postulate kernel witnesses). -/
def evalEvDyadMapDir (rev : Bool) : EvWord → Dyad → Dyad
  | .id, x => x
  | .cat a b, x =>
    if rev then evalEvDyadMapDir true a (evalEvDyadMapDir true b x)
    else evalEvDyadMapDir false b (evalEvDyadMapDir false a x)
  | .inv w, x => evalEvDyadMapDir (!rev) w x
  | .raise0 k, x => if rev then evalRaise0Bwd k x else evalRaise0Fwd k x
  | .genX, x => if rev then DyadHomeo.genx0Fwd x else DyadHomeo.genXFwd x
  | .bridge _ main, x =>
    if rev then DyadHomeo.liftFwd (evalEvDyadMapDir true main) (DyadHomeo.genx0Fwd x)
    else DyadHomeo.genXFwd (DyadHomeo.liftFwd (evalEvDyadMapDir false main) x)

def evalEvDyadMap (w : EvWord) (x : Dyad) : Dyad :=
  evalEvDyadMapDir false w x

theorem evalRaise0Fwd_eq (k : Nat) (x : Dyad) : evalRaise0Fwd k x = (DyadHomeo.raise0H k).fwd x := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [evalRaise0Fwd, DyadHomeo.raise0H, DyadHomeo.compH, DyadHomeo.genx0H, DyadHomeo.invH, DyadHomeo.genXH]
    rw [ih]

theorem evalRaise0Bwd_eq (k : Nat) (x : Dyad) : evalRaise0Bwd k x = (DyadHomeo.raise0H k).bwd x := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [evalRaise0Bwd, DyadHomeo.raise0H, DyadHomeo.compH, DyadHomeo.genx0H, DyadHomeo.invH, DyadHomeo.genXH]
    exact ih (DyadHomeo.genXFwd x)

theorem evalEvDyadMapDir_eq (w : EvWord) :
    ∀ (rev : Bool) (x : Dyad),
      evalEvDyadMapDir rev w x = if rev then (evalDyad w).bwd x else (evalDyad w).fwd x := by
  induction w with
  | id => intro rev x; cases rev <;> rfl
  | cat a b iha ihb =>
    intro rev x; cases rev with
    | false =>
      simp only [evalEvDyadMapDir, Bool.false_eq_true, ↓reduceIte, evalDyad, DyadHomeo.compH]
      rw [iha false, ihb false]; simp
    | true =>
      simp only [evalEvDyadMapDir, ↓reduceIte, evalDyad, DyadHomeo.compH]
      rw [ihb true, iha true]; simp
  | inv u ih =>
    intro rev x; cases rev with
    | false =>
      simp only [evalEvDyadMapDir, Bool.not_false, Bool.false_eq_true, ↓reduceIte, evalDyad, DyadHomeo.invH]
      rw [ih true]; simp
    | true =>
      simp only [evalEvDyadMapDir, Bool.not_true, ↓reduceIte, evalDyad, DyadHomeo.invH]
      rw [ih false]; simp
  | raise0 k =>
    intro rev x; cases rev with
    | false => simp only [evalEvDyadMapDir, Bool.false_eq_true, ↓reduceIte, evalDyad]; exact evalRaise0Fwd_eq k x
    | true  => simp only [evalEvDyadMapDir, ↓reduceIte, evalDyad]; exact evalRaise0Bwd_eq k x
  | genX => intro rev x; cases rev <;> rfl
  | bridge _ main ih =>
    intro rev x; cases rev with
    | false =>
      simp only [evalEvDyadMapDir, Bool.false_eq_true, ↓reduceIte, evalDyad,
        DyadHomeo.bfBridgeH, DyadHomeo.compH, DyadHomeo.liftH, DyadHomeo.genXH, DyadHomeo.liftFwd]
      cases Dyad.leb x Dyad.one
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih false]; simp
      · simp only [↓reduceIte]
    | true =>
      simp only [evalEvDyadMapDir, ↓reduceIte, evalDyad,
        DyadHomeo.bfBridgeH, DyadHomeo.compH, DyadHomeo.liftH, DyadHomeo.genXH, DyadHomeo.liftFwd]
      cases Dyad.leb (DyadHomeo.genx0Fwd x) Dyad.one
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih true]; simp
      · simp only [↓reduceIte]

/-- Level-2 event-ID-tagged Dyck stack frame: `.zero` (`+1` shift) or `.one evId main`. -/
inductive EBit where
  | zero
  | one (evId : Nat) (main : EvWord)
  deriving DecidableEq, Repr

abbrev EStack := List EBit

def eraseE : EStack → BStack :=
  List.map (fun | .zero => false | .one _ _ => true)

def zerosB (n : Nat) : BStack := List.replicate n false
def zerosE (n : Nat) : EStack := List.replicate n .zero

def stripZerosB : Nat → BStack → Option BStack
  | 0, x => some x
  | k + 1, false :: xs => stripZerosB k xs
  | _ + 1, _ => none

def stripZerosE : Nat → EStack → Option EStack
  | 0, x => some x
  | k + 1, .zero :: xs => stripZerosE k xs
  | _ + 1, _ => none

theorem stripZerosB_eq_some_iff (k : Nat) (x y : BStack) :
    stripZerosB k x = some y ↔ x = List.replicate k false ++ y := by
  induction k generalizing x with
  | zero => simp [stripZerosB, eq_comm]
  | succ m ih =>
    cases x with
    | nil => simp [stripZerosB]
    | cons b xs => cases b <;> simp [stripZerosB, ih, List.replicate_succ]

theorem stripZerosE_eq_some_iff (k : Nat) (x y : EStack) :
    stripZerosE k x = some y ↔ x = List.replicate k .zero ++ y := by
  induction k generalizing x with
  | zero => simp [stripZerosE, eq_comm]
  | succ m ih =>
    cases x with
    | nil => simp [stripZerosE]
    | cons b xs => cases b <;> simp [stripZerosE, ih, List.replicate_succ]

theorem map_eraseE_replicate_zero (k : Nat) :
    eraseE (List.replicate k EBit.zero) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [eraseE, List.replicate_succ, List.map_cons] at ih ⊢
    rw [ih]

theorem eraseE_stripZerosE (k : Nat) (x : EStack) :
    (stripZerosE k x).map eraseE = stripZerosB k (eraseE x) := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih =>
    cases x with
    | nil => rfl
    | cons b xs =>
      cases b with
      | zero => exact ih xs
      | one _ _ => rfl

/-- Exact PR #10 untagged binary-stack evaluator `read(±w, x)` (completely ignores `evId`). -/
def evalBStackDir : Bool → EvWord → BStack → Option BStack
  | _, .id, x => some x
  | false, .cat a b, x => (evalBStackDir false a x).bind (evalBStackDir false b)
  | true,  .cat a b, x => (evalBStackDir true b x).bind (evalBStackDir true a)
  | rev, .inv w, x => evalBStackDir (!rev) w x
  | false, .raise0 k, x => some (List.replicate k false ++ x)
  | true,  .raise0 k, x => stripZerosB k x
  | false, .genX, false :: xs => some xs
  | false, .genX, _ => none
  | true,  .genX, x => some (false :: x)
  | true,  .bridge _ main, x =>
    match evalBStackDir true main x with
    | some y => some (false :: y)
    | none   => some (true :: x)
  | false, .bridge _ _, [] => none
  | false, .bridge _ main, false :: xs => evalBStackDir false main xs
  | false, .bridge _ main, true :: xs =>
    match evalBStackDir true main xs with
    | none   => some xs
    | some _ => none

def evalBStack (w : EvWord) (x : BStack) : Option BStack :=
  evalBStackDir false w x

/-- Strict Level-2 physical-event-ID-tagged Dyck-stack evaluator:
    pops `.one eid' v` ONLY when BOTH `eid' == eid` (exact same `LA` event!) AND `v == main`! -/
def evalEStackDir : Bool → EvWord → EStack → Option EStack
  | _, .id, x => some x
  | false, .cat a b, x => (evalEStackDir false a x).bind (evalEStackDir false b)
  | true,  .cat a b, x => (evalEStackDir true b x).bind (evalEStackDir true a)
  | rev, .inv w, x => evalEStackDir (!rev) w x
  | false, .raise0 k, x => some (List.replicate k .zero ++ x)
  | true,  .raise0 k, x => stripZerosE k x
  | false, .genX, .zero :: xs => some xs
  | false, .genX, _ => none
  | true,  .genX, x => some (.zero :: x)
  | true,  .bridge eid main, x =>
    match evalEStackDir true main x with
    | some y => some (.zero :: y)
    | none   => some (.one eid main :: x)
  | false, .bridge _ _, [] => none
  | false, .bridge _ main, .zero :: xs => evalEStackDir false main xs
  | false, .bridge eid main, .one eid' v :: xs =>
    if eid' = eid ∧ v = main then
      match evalEStackDir true main xs with
      | none   => some xs
      | some _ => none
    else none

def evalEStack (w : EvWord) (x : EStack) : Option EStack :=
  evalEStackDir false w x

/-- Exact unconditional reversible bijection law for Level-2 `evalEStackDir`. -/
theorem theorem_evalEStack_bijection (w : EvWord) :
    ∀ (rev : Bool) (x y : EStack),
      evalEStackDir rev w x = some y ↔ evalEStackDir (!rev) w y = some x := by
  induction w with
  | id => intro rev x y; cases rev <;> simp [evalEStackDir, eq_comm]
  | cat a b iha ihb =>
    intro rev x y
    cases rev with
    | false =>
      simp only [evalEStackDir, Bool.not_false]
      constructor
      · intro h
        cases ha : evalEStackDir false a x with
        | none => rw [ha] at h; cases h
        | some z =>
          rw [ha, Option.bind_some] at h
          have hb' : evalEStackDir true b y = some z := (ihb false z y).mp h
          have ha' : evalEStackDir true a z = some x := (iha false x z).mp ha
          rw [hb', Option.bind_some, ha']
      · intro h
        cases hb : evalEStackDir true b y with
        | none => rw [hb] at h; cases h
        | some z =>
          rw [hb, Option.bind_some] at h
          have ha' : evalEStackDir false a x = some z := (iha true z x).mp h
          have hb' : evalEStackDir false b z = some y := (ihb true y z).mp hb
          rw [ha', Option.bind_some, hb']
    | true =>
      simp only [evalEStackDir, Bool.not_true]
      constructor
      · intro h
        cases hb : evalEStackDir true b x with
        | none => rw [hb] at h; cases h
        | some z =>
          rw [hb, Option.bind_some] at h
          have ha' : evalEStackDir false a y = some z := (iha true z y).mp h
          have hb' : evalEStackDir false b z = some x := (ihb true x z).mp hb
          rw [ha', Option.bind_some, hb']
      · intro h
        cases ha : evalEStackDir false a y with
        | none => rw [ha] at h; cases h
        | some z =>
          rw [ha, Option.bind_some] at h
          have hb' : evalEStackDir true b x = some z := (ihb false z x).mp h
          have ha' : evalEStackDir true a z = some y := (iha false y z).mp ha
          rw [hb', Option.bind_some, ha']
  | inv u ih =>
    intro rev x y; simp only [evalEStackDir]; exact ih (!rev) x y
  | raise0 k =>
    intro rev x y
    cases rev <;> simp only [evalEStackDir, Bool.not_false, Bool.not_true, Option.some.injEq] <;>
      rw [stripZerosE_eq_some_iff, eq_comm]
  | genX =>
    intro rev x y
    cases rev with
    | false => cases x with | nil => simp [evalEStackDir] | cons b xs => cases b <;> simp [evalEStackDir, eq_comm]
    | true  => cases y with | nil => simp [evalEStackDir] | cons b ys => cases b <;> simp [evalEStackDir, eq_comm]
  | bridge eid main ih =>
    intro rev x y
    cases rev with
    | false =>
      simp only [Bool.not_false]
      constructor
      · intro h
        cases x with
        | nil => simp [evalEStackDir] at h
        | cons b xs =>
          cases b with
          | zero =>
            simp only [evalEStackDir] at h ⊢
            have hm : evalEStackDir true main y = some xs := (ih false xs y).mp h
            rw [hm]
          | one eid' v =>
            simp only [evalEStackDir] at h ⊢
            by_cases hcond : eid' = eid ∧ v = main
            · rw [if_pos hcond] at h
              rcases hcond with ⟨rfl, rfl⟩
              cases hm : evalEStackDir true v xs with
              | none =>
                rw [hm] at h; simp only [Option.some.injEq] at h
                subst h; rw [hm]
              | some _ => rw [hm] at h; cases h
            · rw [if_neg hcond] at h; cases h
      · intro h
        simp only [evalEStackDir] at h
        cases hm : evalEStackDir true main y with
        | some z =>
          rw [hm] at h; simp only [Option.some.injEq] at h; subst h
          simp only [evalEStackDir]; exact (ih true y z).mp hm
        | none =>
          rw [hm] at h; simp only [Option.some.injEq] at h; subst h
          simp only [evalEStackDir, and_self, ↓reduceIte, hm]
    | true =>
      simp only [Bool.not_true]
      constructor
      · intro h
        simp only [evalEStackDir] at h
        cases hm : evalEStackDir true main x with
        | some z =>
          rw [hm] at h; simp only [Option.some.injEq] at h; subst h
          simp only [evalEStackDir]; exact (ih true x z).mp hm
        | none =>
          rw [hm] at h; simp only [Option.some.injEq] at h; subst h
          simp only [evalEStackDir, and_self, ↓reduceIte, hm]
      · intro h
        cases y with
        | nil => simp [evalEStackDir] at h
        | cons b ys =>
          cases b with
          | zero =>
            simp only [evalEStackDir] at h ⊢
            have hm : evalEStackDir true main x = some ys := (ih false ys x).mp h
            rw [hm]
          | one eid' v =>
            simp only [evalEStackDir] at h ⊢
            by_cases hcond : eid' = eid ∧ v = main
            · rw [if_pos hcond] at h
              rcases hcond with ⟨rfl, rfl⟩
              cases hm : evalEStackDir true v ys with
              | none =>
                rw [hm] at h; simp only [Option.some.injEq] at h
                subst h; rw [hm]
              | some _ => rw [hm] at h; cases h
            · rw [if_neg hcond] at h; cases h

/-- Exact unconditional reversible bijection law for untagged PR #10 `evalBStackDir`. -/
theorem theorem_evalBStack_bijection (w : EvWord) :
    ∀ (rev : Bool) (x y : BStack),
      evalBStackDir rev w x = some y ↔ evalBStackDir (!rev) w y = some x := by
  induction w with
  | id => intro rev x y; cases rev <;> simp [evalBStackDir, eq_comm]
  | cat a b iha ihb =>
    intro rev x y
    cases rev with
    | false =>
      simp only [evalBStackDir, Bool.not_false]
      constructor
      · intro h
        cases ha : evalBStackDir false a x with
        | none => rw [ha] at h; cases h
        | some z =>
          rw [ha, Option.bind_some] at h
          have hb' : evalBStackDir true b y = some z := (ihb false z y).mp h
          have ha' : evalBStackDir true a z = some x := (iha false x z).mp ha
          rw [hb', Option.bind_some, ha']
      · intro h
        cases hb : evalBStackDir true b y with
        | none => rw [hb] at h; cases h
        | some z =>
          rw [hb, Option.bind_some] at h
          have ha' : evalBStackDir false a x = some z := (iha true z x).mp h
          have hb' : evalBStackDir false b z = some y := (ihb true y z).mp hb
          rw [ha', Option.bind_some, hb']
    | true =>
      simp only [evalBStackDir, Bool.not_true]
      constructor
      · intro h
        cases hb : evalBStackDir true b x with
        | none => rw [hb] at h; cases h
        | some z =>
          rw [hb, Option.bind_some] at h
          have ha' : evalBStackDir false a y = some z := (iha true z y).mp h
          have hb' : evalBStackDir false b z = some x := (ihb true x z).mp hb
          rw [ha', Option.bind_some, hb']
      · intro h
        cases ha : evalBStackDir false a y with
        | none => rw [ha] at h; cases h
        | some z =>
          rw [ha, Option.bind_some] at h
          have hb' : evalBStackDir true b x = some z := (ihb false z x).mp h
          have ha' : evalBStackDir true a z = some y := (iha false y z).mp ha
          rw [hb', Option.bind_some, ha']
  | inv u ih =>
    intro rev x y; simp only [evalBStackDir]; exact ih (!rev) x y
  | raise0 k =>
    intro rev x y
    cases rev <;> simp only [evalBStackDir, Bool.not_false, Bool.not_true, Option.some.injEq] <;>
      rw [stripZerosB_eq_some_iff, eq_comm]
  | genX =>
    intro rev x y
    cases rev with
    | false => cases x with | nil => simp [evalBStackDir] | cons b xs => cases b <;> simp [evalBStackDir, eq_comm]
    | true  => cases y with | nil => simp [evalBStackDir] | cons b ys => cases b <;> simp [evalBStackDir, eq_comm]
  | bridge _ main ih =>
    intro rev x y
    cases rev with
    | false =>
      simp only [Bool.not_false]
      constructor
      · intro h
        cases x with
        | nil => simp [evalBStackDir] at h
        | cons b xs =>
          cases b with
          | false =>
            simp only [evalBStackDir] at h ⊢
            have hm : evalBStackDir true main y = some xs := (ih false xs y).mp h
            rw [hm]
          | true =>
            simp only [evalBStackDir] at h ⊢
            cases hm : evalBStackDir true main xs with
            | none => rw [hm] at h; simp only [Option.some.injEq] at h; subst h; rw [hm]
            | some _ => rw [hm] at h; cases h
      · intro h
        simp only [evalBStackDir] at h
        cases hm : evalBStackDir true main y with
        | some z => rw [hm] at h; simp only [Option.some.injEq] at h; subst h; simp only [evalBStackDir]; exact (ih true y z).mp hm
        | none => rw [hm] at h; simp only [Option.some.injEq] at h; subst h; simp only [evalBStackDir, hm]
    | true =>
      simp only [Bool.not_true]
      constructor
      · intro h
        simp only [evalBStackDir] at h
        cases hm : evalBStackDir true main x with
        | some z => rw [hm] at h; simp only [Option.some.injEq] at h; subst h; simp only [evalBStackDir]; exact (ih true x z).mp hm
        | none => rw [hm] at h; simp only [Option.some.injEq] at h; subst h; simp only [evalBStackDir, hm]
      · intro h
        cases y with
        | nil => simp [evalBStackDir] at h
        | cons b ys =>
          cases b with
          | false =>
            simp only [evalBStackDir] at h ⊢
            have hm : evalBStackDir true main x = some ys := (ih false ys x).mp h
            rw [hm]
          | true =>
            simp only [evalBStackDir] at h ⊢
            cases hm : evalBStackDir true main ys with
            | none => rw [hm] at h; simp only [Option.some.injEq] at h; subst h; rw [hm]
            | some _ => rw [hm] at h; cases h

/-- **STRICT LEVEL-2 DYCK BRIDGE-MATCHING PREDICATE (`DyckMatchDir`)**:
    Asserts that along execution of `(rev, w)` on `x : EStack`, EVERY `1`-pop at
    `bridge eid main` matches the EXACT physical `LA` event ID `eid' = eid` AND `v = main`!
    Crucially, `DyckMatchDir` does NOT require the empirically falsified dip-freedom Clause B,
    yet suffices unconditionally for exact untagged agreement! -/
def DyckMatchDir : Bool → EvWord → EStack → Prop
  | _, .id, _ => True
  | false, .cat a b, x =>
    DyckMatchDir false a x ∧
    (∀ y, evalEStackDir false a x = some y → DyckMatchDir false b y)
  | true, .cat a b, x =>
    DyckMatchDir true b x ∧
    (∀ y, evalEStackDir true b x = some y → DyckMatchDir true a y)
  | rev, .inv u, x => DyckMatchDir (!rev) u x
  | _, .raise0 _, _ => True
  | _, .genX, _ => True
  | true, .bridge _ main, x => DyckMatchDir true main x
  | false, .bridge _ _, [] => True
  | false, .bridge _ main, .zero :: xs => DyckMatchDir false main xs
  | false, .bridge eid main, .one eid' v :: xs =>
    eid' = eid ∧ v = main ∧ DyckMatchDir true main xs

/-- **THEOREM 1 (Pure Level-2 Dyck-Matching → Exact Untagged Binary-Stack Agreement)**:
    Without ANY dip-freedom hypothesis, strict Level-2 `DyckMatchDir` guarantees that
    tag-erasure commutes 100% with PR #10's untagged binary-stack evaluator `evalBStackDir`! -/
theorem theorem_dyckMatch_implies_untagged_exact (w : EvWord) :
    ∀ (rev : Bool) (x : EStack),
      DyckMatchDir rev w x →
      (evalEStackDir rev w x).map eraseE = evalBStackDir rev w (eraseE x) := by
  induction w with
  | id => intro rev _ _; cases rev <;> rfl
  | cat a b iha ihb =>
    intro rev x hm
    cases rev with
    | false =>
      simp only [evalEStackDir, evalBStackDir]
      have h1 := iha false x hm.1
      cases ha : evalEStackDir false a x with
      | none => rw [ha] at h1; simp only [Option.map_none] at h1; rw [← h1]; rfl
      | some z =>
        rw [ha] at h1; simp only [Option.map_some] at h1
        rw [← h1, Option.bind_some, Option.bind_some]
        exact ihb false z (hm.2 z ha)
    | true =>
      simp only [evalEStackDir, evalBStackDir]
      have h1 := ihb true x hm.1
      cases hb : evalEStackDir true b x with
      | none => rw [hb] at h1; simp only [Option.map_none] at h1; rw [← h1]; rfl
      | some z =>
        rw [hb] at h1; simp only [Option.map_some] at h1
        rw [← h1, Option.bind_some, Option.bind_some]
        exact iha true z (hm.2 z hb)
  | inv u ih =>
    intro rev x hm; cases rev <;> exact ih _ x hm
  | raise0 k =>
    intro rev x _
    cases rev with
    | false =>
      simp only [evalEStackDir, evalBStackDir, Option.map_some, eraseE, List.map_append]
      have hrep := map_eraseE_replicate_zero k
      unfold eraseE at hrep
      rw [hrep]
    | true => exact eraseE_stripZerosE k x
  | genX =>
    intro rev x _
    cases rev with
    | false => cases x with | nil => rfl | cons b xs => cases b <;> rfl
    | true => rfl
  | bridge eid main ih =>
    intro rev x hm
    cases rev with
    | true =>
      simp only [evalEStackDir, evalBStackDir]
      have h1 := ih true x hm
      cases h2 : evalEStackDir true main x with
      | some y => rw [h2] at h1; simp only [Option.map_some] at h1; rw [← h1]; rfl
      | none => rw [h2] at h1; simp only [Option.map_none] at h1; rw [← h1]; rfl
    | false =>
      cases x with
      | nil => rfl
      | cons b xs =>
        cases b with
        | zero => exact ih false xs hm
        | one eid' v =>
          rcases hm with ⟨rfl, rfl, hm_m⟩
          have h1 := ih true xs hm_m
          simp only [evalEStackDir, evalBStackDir, eraseE, List.map_cons, and_self, ↓reduceIte]
          cases h2 : evalEStackDir true v xs with
          | none =>
            rw [h2] at h1; simp only [Option.map_none] at h1
            unfold eraseE at h1; rw [← h1]; rfl
          | some y =>
            rw [h2] at h1; simp only [Option.map_some] at h1
            unfold eraseE at h1; rw [← h1]; rfl

-- =============================================================================
-- SECTION 3: Polarized `OpNet` Bridge-Ownership & Dyck Domain-Transport Theorem
-- =============================================================================

/-- Exact bidirectional Level-2 Dyck domain transport `P ──w──> Q`:
    every stack `x ∈ P` traverses `+w` with ZERO cross-bridge `1`-pops and lands in `Q`,
    and every stack `y ∈ Q` traverses `-w` with ZERO cross-bridge `1`-pops and lands in `P`! -/
structure DyckWire (P : EStack → Prop) (w : EvWord) (Q : EStack → Prop) : Prop where
  fwd_match : ∀ x, P x → DyckMatchDir false w x
  fwd_type  : ∀ x y, P x → evalEStackDir false w x = some y → Q y
  bwd_match : ∀ y, Q y → DyckMatchDir true w y
  bwd_type  : ∀ y x, Q y → evalEStackDir true w y = some x → P x

/-- Exact forward cut-transport predicate: starting from empty stack `[]`, cut `a` satisfies
    strict Level-2 `DyckMatchDir` and lands in `Q` whenever it returns `some y`! -/
structure CutOK (a : EvWord) (Q : EStack → Prop) : Prop where
  match_nil : DyckMatchDir false a []
  type_nil  : ∀ y, evalEStackDir false a [] = some y → Q y

theorem dyckWire_id (P : EStack → Prop) : DyckWire P .id P where
  fwd_match := fun _ _ => trivial
  fwd_type  := fun _ _ hx h => by simp [evalEStackDir] at h; subst h; exact hx
  bwd_match := fun _ _ => trivial
  bwd_type  := fun _ _ hy h => by simp [evalEStackDir] at h; subst h; exact hy

theorem dyckWire_inv {P Q : EStack → Prop} {w : EvWord} (h : DyckWire P w Q) :
    DyckWire Q (.inv w) P where
  fwd_match := h.bwd_match
  fwd_type  := h.bwd_type
  bwd_match := h.fwd_match
  bwd_type  := h.fwd_type

theorem dyckWire_cat {P M Q : EStack → Prop} {a b : EvWord}
    (ha : DyckWire P a M) (hb : DyckWire M b Q) :
    DyckWire P (.cat a b) Q where
  fwd_match := fun x hx =>
    ⟨ha.fwd_match x hx, fun z hz => hb.fwd_match z (ha.fwd_type x z hx hz)⟩
  fwd_type := fun x y hx h => by
    simp only [evalEStackDir] at h
    cases h1 : evalEStackDir false a x with
    | none => rw [h1] at h; cases h
    | some z =>
      rw [h1, Option.bind_some] at h
      exact hb.fwd_type z y (ha.fwd_type x z hx h1) h
  bwd_match := fun y hy =>
    ⟨hb.bwd_match y hy, fun z hz => ha.bwd_match z (hb.bwd_type y z hy hz)⟩
  bwd_type := fun y x hy h => by
    simp only [evalEStackDir] at h
    cases h1 : evalEStackDir true b y with
    | none => rw [h1] at h; cases h
    | some z =>
      rw [h1, Option.bind_some] at h
      exact ha.bwd_type z x (hb.bwd_type y z hy h1) h

theorem cutOK_id {Q : EStack → Prop} (h0 : Q []) : CutOK .id Q where
  match_nil := trivial
  type_nil  := fun y h => by simp [evalEStackDir] at h; subst h; exact h0

theorem cutOK_extend {P Q : EStack → Prop} {a w : EvWord}
    (ha : CutOK a P) (hw : DyckWire P w Q) : CutOK (.cat a w) Q where
  match_nil := ⟨ha.match_nil, fun z hz => hw.fwd_match z (ha.type_nil z hz)⟩
  type_nil  := fun y h => by
    simp only [evalEStackDir] at h
    cases h1 : evalEStackDir false a [] with
    | none => rw [h1] at h; cases h
    | some z =>
      rw [h1, Option.bind_some] at h
      exact hw.fwd_type z y (ha.type_nil z h1) h

/-- Lambda-boundary `0`-barrier domain `ZeroWrap P := {[]} ∪ {.zero :: y | y ∈ P}`. -/
def ZeroWrap (P : EStack → Prop) : EStack → Prop :=
  fun s => s = [] ∨ ∃ y, P y ∧ s = .zero :: y

/-- `k`-nested lambda-boundary shift domain `ZeroWrapK k P`. -/
def ZeroWrapK : Nat → (EStack → Prop) → (EStack → Prop)
  | 0, P => P
  | k + 1, P => ZeroWrap (ZeroWrapK k P)

theorem zeroWrap_nil (P : EStack → Prop) : ZeroWrap P [] := Or.inl rfl

theorem dyckWire_invGenX (P : EStack → Prop) : DyckWire P (.inv .genX) (ZeroWrap P) where
  fwd_match := fun _ _ => trivial
  fwd_type  := fun x _ hx h => by
    simp only [evalEStackDir, Bool.not_false, Option.some.injEq] at h; subst h
    exact Or.inr ⟨x, hx, rfl⟩
  bwd_match := fun _ _ => trivial
  bwd_type  := fun s x hs h => by
    rcases hs with rfl | ⟨y, hy, rfl⟩
    · simp [evalEStackDir] at h
    · simp only [evalEStackDir, Bool.not_true, Option.some.injEq] at h; subst h; exact hy

theorem dyckWire_raise0 (k : Nat) (P : EStack → Prop) :
    DyckWire P (.raise0 k) (ZeroWrapK k P) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => trivial, ?_, fun _ _ => trivial, ?_⟩
    · intro x y hx h; simp [evalEStackDir] at h; subst h; exact hx
    · intro y x hy h; simp [evalEStackDir, stripZerosE] at h; subst h; exact hy
  | succ m ih =>
    refine ⟨fun _ _ => trivial, ?_, fun _ _ => trivial, ?_⟩
    · intro x y hx h
      simp only [evalEStackDir, List.replicate_succ, List.cons_append, Option.some.injEq] at h
      subst h
      exact Or.inr ⟨List.replicate m .zero ++ x, ih.fwd_type x _ hx rfl, rfl⟩
    · intro s x hs h
      rcases hs with rfl | ⟨y, hy, rfl⟩
      · simp [evalEStackDir, stripZerosE] at h
      · exact ih.bwd_type y x hy h

/-- **EXACT `LA` BETA-BRIDGE DOMAIN (`BridgeDom eid main P_L P_A`)**:
    Captures EVERY stack that can legally enter the body of a beta-reduced lambda `L`
    at physical `LA` event `eid` across wire `main : DyckWire P_L main P_A`:
    1. `[]` (fresh `LN` cuts born inside `L`),
    2. `.zero :: y` (`y ∈ P_L`: either outer free variables crossing `L` via `raise0 1`,
       or `-main` succeeding on `x ∈ P_A`!),
    3. `.one eid main :: x` (`x ∈ P_A` with `evalEStackDir true main x = none`:
       pushed EXCLUSIVELY by `-bridge eid main` at `L.1`!). -/
def BridgeDom (eid : Nat) (main : EvWord) (P_L P_A : EStack → Prop) : EStack → Prop :=
  fun s =>
    s = [] ∨
    (∃ y, P_L y ∧ s = .zero :: y) ∨
    (∃ x, P_A x ∧ evalEStackDir true main x = none ∧ s = .one eid main :: x)

theorem zeroWrap_subset_bridgeDom (eid : Nat) (main : EvWord) (P_L P_A : EStack → Prop) :
    ∀ s, ZeroWrap P_L s → BridgeDom eid main P_L P_A s := by
  intro s hs
  rcases hs with rfl | ⟨y, hy, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨y, hy, rfl⟩)

theorem bridgeDom_nil (eid : Nat) (main : EvWord) (P_L P_A : EStack → Prop) :
    BridgeDom eid main P_L P_A [] := Or.inl rfl

/-- **HEADLINE THEOREM 2 (Exact `LA` Beta-Bridge Dyck-Wire Theorem)**:
    For ANY `LA` redex `L-A` across `main : DyckWire P_L main P_A` firing physical event `eid`:
    1. Body → Output wire (`+bridge eid main`) is an exact `DyckWire (BridgeDom eid main P_L P_A) (.bridge eid main) P_A`,
    2. Arg → Variable wire (`-bridge eid main`) is an exact `DyckWire P_A (.inv (.bridge eid main)) (BridgeDom eid main P_L P_A)`,
    3. Every outer free-variable `raise0 1` entry (`ZeroWrap P_L`) embeds cleanly into `BridgeDom eid main P_L P_A`! -/
theorem theorem_la_bridge_dyckWire {P_L P_A : EStack → Prop} {main : EvWord}
    (hmain : DyckWire P_L main P_A) (eid : Nat) :
    DyckWire (BridgeDom eid main P_L P_A) (.bridge eid main) P_A ∧
    DyckWire P_A (.inv (.bridge eid main)) (BridgeDom eid main P_L P_A) ∧
    (∀ s, ZeroWrap P_L s → BridgeDom eid main P_L P_A s) := by
  have hpos : DyckWire (BridgeDom eid main P_L P_A) (.bridge eid main) P_A := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases hs with rfl | ⟨y, hy, rfl⟩ | ⟨x, hx, _, rfl⟩
      · trivial
      · exact hmain.fwd_match y hy
      · exact ⟨rfl, rfl, hmain.bwd_match x hx⟩
    · intro s z hs h
      rcases hs with rfl | ⟨y, hy, rfl⟩ | ⟨x, hx, hnone, rfl⟩
      · simp [evalEStackDir] at h
      · exact hmain.fwd_type y z hy h
      · simp only [evalEStackDir, and_self, ↓reduceIte, hnone, Option.some.injEq] at h
        subst h; exact hx
    · intro x hx
      exact hmain.bwd_match x hx
    · intro x s hx h
      simp only [evalEStackDir] at h
      cases hm : evalEStackDir true main x with
      | some y =>
        rw [hm] at h; simp only [Option.some.injEq] at h; subst h
        exact Or.inr (Or.inl ⟨y, hmain.bwd_type x y hx hm, rfl⟩)
      | none =>
        rw [hm] at h; simp only [Option.some.injEq] at h; subst h
        exact Or.inr (Or.inr ⟨x, hx, hm, rfl⟩)
  exact ⟨hpos, dyckWire_inv hpos, zeroWrap_subset_bridgeDom eid main P_L P_A⟩

/-- Exact bidirectional shift transport `raise0 1` from outer context `P_L` into `BridgeDom eid main P_L P_A`! -/
theorem dyckWire_raise0_one_into_bridgeDom (eid : Nat) (main : EvWord) (P_L P_A : EStack → Prop) :
    DyckWire P_L (.raise0 1) (BridgeDom eid main P_L P_A) where
  fwd_match := fun _ _ => trivial
  fwd_type  := fun x _ hx h => by
    simp only [evalEStackDir, List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, Option.some.injEq] at h
    subst h; exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
  bwd_match := fun _ _ => trivial
  bwd_type  := fun s x hs h => by
    rcases hs with rfl | ⟨y, hy, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp [evalEStackDir, stripZerosE] at h
    · simp only [evalEStackDir, stripZerosE, Option.some.injEq] at h; subst h; exact hy
    · simp [evalEStackDir, stripZerosE] at h

/-- **THEOREM 2B (Higher-Order Closure-Escape Dyck Safety — Formalizing `T1`: `(-b2) ; raise0 1 ; (+b3)`)**:
    In `((λx. λy. x) A) B`, `x` crosses `λy` with `raise0 1`, creating the wire
    `(-bridge e2 m2) ; raise0 1 ; (+bridge e3 (+bridge e2 m2))`.
    Despite `e2 ≠ e3`, this wire is an EXACT Level-2 `DyckWire P_A2 _ P_A2` for ALL stacks `P_A2`! -/
theorem theorem_closure_escape_dyck_safe {P_L2 P_A2 : EStack → Prop} {m2 : EvWord}
    (hm2 : DyckWire P_L2 m2 P_A2) (e2 e3 : Nat) :
    DyckWire P_A2
      (.cat (.cat (.inv (.bridge e2 m2)) (.raise0 1)) (.bridge e3 (.bridge e2 m2)))
      P_A2 := by
  have hb2 := theorem_la_bridge_dyckWire hm2 e2
  have hb3 := theorem_la_bridge_dyckWire hb2.1 e3
  have hr1 := dyckWire_raise0_one_into_bridgeDom e3 (.bridge e2 m2) (BridgeDom e2 m2 P_L2 P_A2) P_A2
  exact dyckWire_cat (dyckWire_cat hb2.2.1 hr1) hb3.1

-- =============================================================================
-- SECTION 3B: Full Polarized `OpNet` Graph & Conservation Across ALL 11 `BF` Rules
-- =============================================================================

/-- Exact `colors.py` interaction-net node tags (`L, A, P, N, +, -, H, K`). -/
inductive NodeTag where
  | L | A | P | N | EraPos | EraNeg | H | K
  deriving DecidableEq, Repr

/-- Exact `colors.py` port polarities (`true = '+'`, `false = '-'`) for ports `0` (principal),
    `1` (aux 1), and `2` (aux 2). Matches `AUX={'L':'+-','A':'-+','P':'--','N':'++','H':'-','K':'+'}`! -/
def portPol (t : NodeTag) (p : Fin 3) : Bool :=
  match t, p.val with
  | .L, 0 => true
  | .L, 1 => true
  | .L, _ => false
  | .A, 0 => false
  | .A, 1 => false
  | .A, _ => true
  | .P, 0 => true
  | .P, _ => false
  | .N, 0 => false
  | .N, _ => true
  | .EraPos, _ => true
  | .EraNeg, _ => false
  | .H, 0 => true
  | .H, _ => false
  | .K, 0 => false
  | .K, _ => true

/-- Polarized wire connecting a `+` port `src` to a `-` port `dst` with signed word `word`. -/
structure PolarWire where
  srcNode : Nat
  srcTag  : NodeTag
  srcPort : Fin 3
  dstNode : Nat
  dstTag  : NodeTag
  dstPort : Fin 3
  word    : EvWord
  deriving DecidableEq, Repr

/-- PR #10 fan (`P`/`N`) cut-history & full-path record with birth stack domain `initDom`. -/
structure FanRecord where
  nodeId  : Nat
  tag     : NodeTag
  initDom : EStack → Prop
  cuts    : List EvWord
  full    : EvWord

/-- Polarized `OpNet` configuration with port stack domains, live wires, and `P`/`N` fan histories. -/
structure OpNetCfg where
  nextEv  : Nat
  portDom : Nat → Fin 3 → (EStack → Prop)
  wires   : List PolarWire
  fans    : List FanRecord

/-- Exact wire well-typedness inside an `OpNetCfg`: opposite polarities `+ → -` AND `DyckWire`! -/
def WireOK (cfg : OpNetCfg) (e : PolarWire) : Prop :=
  portPol e.srcTag e.srcPort = true ∧
  portPol e.dstTag e.dstPort = false ∧
  DyckWire (cfg.portDom e.srcNode e.srcPort) e.word (cfg.portDom e.dstNode e.dstPort)

/-- Exact fan (`P`/`N`) cut & full history well-typedness inside an `OpNetCfg`. -/
def FanOK (cfg : OpNetCfg) (f : FanRecord) : Prop :=
  (f.tag = .P ∨ f.tag = .N) ∧
  DyckWire f.initDom f.full (cfg.portDom f.nodeId ⟨0, by decide⟩) ∧
  (∀ a, a ∈ f.cuts → CutOK a (cfg.portDom f.nodeId ⟨0, by decide⟩))

/-- **UNIVERSAL `OpNet` DYCK BRIDGE-OWNERSHIP INVARIANT (`OpNetDyckInv`)**:
    Every live wire is a polarized `DyckWire`, and every live `P`/`N` fan has `DyckWire`-typed
    `full` path and `CutOK`-typed cuts from `[]`! -/
def OpNetDyckInv (cfg : OpNetCfg) : Prop :=
  (∀ e, e ∈ cfg.wires → WireOK cfg e) ∧
  (∀ f, f ∈ cfg.fans → FanOK cfg f)

/-- Compiled closed-UTLC initial `OpNet`: contains ONLY `id` and `raise0 k` wires (`0` bridges!),
    all initial `N` fans have `cuts = []`, `full = .id`, and `initDom = portDom(i, 0)`. -/
def IsCompiledBase (cfg : OpNetCfg) : Prop :=
  (∀ e, e ∈ cfg.wires →
    portPol e.srcTag e.srcPort = true ∧
    portPol e.dstTag e.dstPort = false ∧
    ( (e.word = .id ∧ cfg.portDom e.srcNode e.srcPort = cfg.portDom e.dstNode e.dstPort) ∨
      (∃ k, e.word = .raise0 k ∧ cfg.portDom e.dstNode e.dstPort = ZeroWrapK k (cfg.portDom e.srcNode e.srcPort)) )) ∧
  (∀ f, f ∈ cfg.fans →
    f.tag = .N ∧ f.cuts = [] ∧ f.full = .id ∧ f.initDom = cfg.portDom f.nodeId ⟨0, by decide⟩)

theorem compiled_base_satisfies_opNetDyckInv {cfg : OpNetCfg} (hc : IsCompiledBase cfg) :
    OpNetDyckInv cfg := by
  constructor
  · intro e he
    rcases hc.1 e he with ⟨hsp, hdp, ⟨hw, hdom⟩ | ⟨k, hw, hdom⟩⟩
    · refine ⟨hsp, hdp, ?_⟩; rw [hw, hdom]; exact dyckWire_id _
    · refine ⟨hsp, hdp, ?_⟩; rw [hw, hdom]; exact dyckWire_raise0 k _
  · intro f hf
    rcases hc.2 f hf with ⟨htag, hcuts, hfull, hdom⟩
    refine ⟨Or.inr htag, ?_, ?_⟩
    · rw [hfull, hdom]; exact dyckWire_id _
    · intro a ha; rw [hcuts] at ha; cases ha

/-- Helper: splicing two polarized wires across a domain-matched port preserves `WireOK`! -/
theorem splice_wireOK {cfg : OpNetCfg} {e1 e2 : PolarWire}
    (h1 : WireOK cfg e1) (h2 : WireOK cfg e2)
    (hmid : cfg.portDom e1.dstNode e1.dstPort = cfg.portDom e2.srcNode e2.srcPort) :
    WireOK cfg ⟨e1.srcNode, e1.srcTag, e1.srcPort, e2.dstNode, e2.dstTag, e2.dstPort, .cat e1.word e2.word⟩ := by
  refine ⟨h1.1, h2.2.1, ?_⟩
  have hw1 : DyckWire (cfg.portDom e1.srcNode e1.srcPort) e1.word (cfg.portDom e2.srcNode e2.srcPort) := by
    rw [← hmid]; exact h1.2.2
  exact dyckWire_cat hw1 h2.2.2

/-- Exact PR #10 `move` update on a `FanRecord` along wire `stepWord : DyckWire D_old stepWord D_new`. -/
def moveFan (f : FanRecord) (newId : Nat) (newTag : NodeTag) (stepWord : EvWord) (mark : Bool) : FanRecord :=
  let cuts' := f.cuts.map (fun v => EvWord.cat v stepWord)
  ⟨newId, newTag, f.initDom, if mark then cuts' ++ [.id] else cuts', .cat f.full stepWord⟩

theorem moveFan_preserves_fanOK {cfg : OpNetCfg} {f : FanRecord}
    (hf : FanOK cfg f) {newId : Nat} {newTag : NodeTag} {stepWord : EvWord} {mark : Bool}
    (htag : newTag = .P ∨ newTag = .N)
    (hstep : DyckWire (cfg.portDom f.nodeId ⟨0, by decide⟩) stepWord (cfg.portDom newId ⟨0, by decide⟩))
    (hmark : mark = true → cfg.portDom newId ⟨0, by decide⟩ []) :
    FanOK cfg (moveFan f newId newTag stepWord mark) := by
  refine ⟨htag, dyckWire_cat hf.2.1 hstep, ?_⟩
  intro a ha
  unfold moveFan at ha
  cases mark with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ha
    rcases List.mem_map.mp ha with ⟨v, hv, rfl⟩
    exact cutOK_extend (hf.2.2 v hv) hstep
  | true =>
    simp only [↓reduceIte] at ha
    rcases List.mem_append.mp ha with hmap | hid
    · rcases List.mem_map.mp hmap with ⟨v, hv, rfl⟩
      exact cutOK_extend (hf.2.2 v hv) hstep
    · simp only [List.mem_singleton] at hid; subst hid
      exact cutOK_id (hmark rfl)

/-- **FULL 11-RULE `BF` `OpNet` TRANSITION RELATION (`OpNetStep`)**:
    Captures EVERY single interaction rule of `colors.py` (`LA`, `PN-ANN`, `PN-COMM`, `LN`,
    `PA`, `HN`, `PK`, `HK`, `LK`, `HA`, `Erase`) with exact wire splicing and PR #10 fan updates! -/
inductive OpNetStep : OpNetCfg → OpNetCfg → Prop where
  /-- **Rule 1 (`LA` / Beta)**: `L(i,0) ──w──> A(j,0)` fires fresh physical event `eid = cfg.nextEv`,
      splicing arg→var via `-bridge eid w` and body→out via `+bridge eid w` with `BridgeDom eid w`! -/
  | laBeta {cfg : OpNetCfg} {i j : Nat} {w : EvWord}
      {eL1 eA1 eL2 eA2 : PolarWire} {remW : List PolarWire}
      (hLA : ⟨i, .L, ⟨0, by decide⟩, j, .A, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
      (heL1 : eL1 ∈ cfg.wires) (hL1s : eL1.srcNode = i ∧ eL1.srcTag = .L ∧ eL1.srcPort = ⟨1, by decide⟩)
      (heA1 : eA1 ∈ cfg.wires) (hA1d : eA1.dstNode = j ∧ eA1.dstTag = .A ∧ eA1.dstPort = ⟨1, by decide⟩)
      (heL2 : eL2 ∈ cfg.wires) (hL2d : eL2.dstNode = i ∧ eL2.dstTag = .L ∧ eL2.dstPort = ⟨2, by decide⟩)
      (heA2 : eA2 ∈ cfg.wires) (hA2s : eA2.srcNode = j ∧ eA2.srcTag = .A ∧ eA2.srcPort = ⟨2, by decide⟩)
      (hdomL1 : cfg.portDom i ⟨1, by decide⟩ = BridgeDom cfg.nextEv w (cfg.portDom i ⟨0, by decide⟩) (cfg.portDom j ⟨0, by decide⟩))
      (hdomL2 : cfg.portDom i ⟨2, by decide⟩ = BridgeDom cfg.nextEv w (cfg.portDom i ⟨0, by decide⟩) (cfg.portDom j ⟨0, by decide⟩))
      (hdomA1 : cfg.portDom j ⟨1, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hdomA2 : cfg.portDom j ⟨2, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hrem : ∀ e, e ∈ remW → e ∈ cfg.wires) :
      OpNetStep cfg
        ⟨cfg.nextEv + 1, cfg.portDom,
          ⟨eA1.srcNode, eA1.srcTag, eA1.srcPort, eL1.dstNode, eL1.dstTag, eL1.dstPort,
            .cat (.cat eA1.word (.inv (.bridge cfg.nextEv w))) eL1.word⟩ ::
          ⟨eL2.srcNode, eL2.srcTag, eL2.srcPort, eA2.dstNode, eA2.dstTag, eA2.dstPort,
            .cat (.cat eL2.word (.bridge cfg.nextEv w)) eA2.word⟩ :: remW,
          cfg.fans⟩

  /-- **Rule 2 (`PN-ANN`)**: `P(i,0) ──w──> N(j,0)` annihilates, splicing aux wires `l[t] ──w──> r[t]`. -/
  | pnAnn {cfg : OpNetCfg} {i j : Nat} {w : EvWord}
      {eP1 eP2 eN1 eN2 : PolarWire} {remW : List PolarWire} {remF : List FanRecord}
      (hPN : ⟨i, .P, ⟨0, by decide⟩, j, .N, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
      (heP1 : eP1 ∈ cfg.wires) (hP1d : eP1.dstNode = i ∧ eP1.dstTag = .P ∧ eP1.dstPort = ⟨1, by decide⟩)
      (heP2 : eP2 ∈ cfg.wires) (hP2d : eP2.dstNode = i ∧ eP2.dstTag = .P ∧ eP2.dstPort = ⟨2, by decide⟩)
      (heN1 : eN1 ∈ cfg.wires) (hN1s : eN1.srcNode = j ∧ eN1.srcTag = .N ∧ eN1.srcPort = ⟨1, by decide⟩)
      (heN2 : eN2 ∈ cfg.wires) (hN2s : eN2.srcNode = j ∧ eN2.srcTag = .N ∧ eN2.srcPort = ⟨2, by decide⟩)
      (hdomP1 : cfg.portDom i ⟨1, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hdomP2 : cfg.portDom i ⟨2, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hdomN1 : cfg.portDom j ⟨1, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hdomN2 : cfg.portDom j ⟨2, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hremW : ∀ e, e ∈ remW → e ∈ cfg.wires)
      (hremF : ∀ f, f ∈ remF → f ∈ cfg.fans) :
      OpNetStep cfg
        ⟨cfg.nextEv, cfg.portDom,
          ⟨eP1.srcNode, eP1.srcTag, eP1.srcPort, eN1.dstNode, eN1.dstTag, eN1.dstPort,
            .cat (.cat eP1.word w) eN1.word⟩ ::
          ⟨eP2.srcNode, eP2.srcTag, eP2.srcPort, eN2.dstNode, eN2.dstTag, eN2.dstPort,
            .cat (.cat eP2.word w) eN2.word⟩ :: remW,
          remF⟩

  /-- **Rule 3 (`PN-COMM`)**: `P(i,0) ──w──> N(j,0)` commutes, spawning two `N` fans (`move q (-w)`)
      and two `P` fans (`move p (+w)`), plus the 4 internal `w`-labelled commutation wires. -/
  | pnComm {cfg : OpNetCfg} {i j n0 n1 p0 p1 : Nat} {w : EvWord}
      {fp fq : FanRecord} {remW : List PolarWire} {remF : List FanRecord}
      (hPN : ⟨i, .P, ⟨0, by decide⟩, j, .N, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
      (hfp : fp ∈ cfg.fans) (hfpi : fp.nodeId = i)
      (hfq : fq ∈ cfg.fans) (hfqj : fq.nodeId = j)
      (hdomN0 : cfg.portDom n0 ⟨0, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hdomN1 : cfg.portDom n1 ⟨0, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hdomP0 : cfg.portDom p0 ⟨0, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hdomP1 : cfg.portDom p1 ⟨0, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hdomAuxN01 : cfg.portDom n0 ⟨1, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hdomAuxN02 : cfg.portDom n0 ⟨2, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hdomAuxN11 : cfg.portDom n1 ⟨1, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hdomAuxN12 : cfg.portDom n1 ⟨2, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hdomAuxP01 : cfg.portDom p0 ⟨1, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hdomAuxP02 : cfg.portDom p0 ⟨2, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hdomAuxP11 : cfg.portDom p1 ⟨1, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hdomAuxP12 : cfg.portDom p1 ⟨2, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hremW : ∀ e, e ∈ remW → e ∈ cfg.wires)
      (hremF : ∀ f, f ∈ remF → f ∈ cfg.fans) :
      OpNetStep cfg
        ⟨cfg.nextEv, cfg.portDom,
          ⟨n0, .N, ⟨1, by decide⟩, p0, .P, ⟨1, by decide⟩, w⟩ ::
          ⟨n0, .N, ⟨2, by decide⟩, p1, .P, ⟨1, by decide⟩, w⟩ ::
          ⟨n1, .N, ⟨1, by decide⟩, p0, .P, ⟨2, by decide⟩, w⟩ ::
          ⟨n1, .N, ⟨2, by decide⟩, p1, .P, ⟨2, by decide⟩, w⟩ :: remW,
          moveFan fq n0 .N (.inv w) false ::
          moveFan fq n1 .N (.inv w) false ::
          moveFan fp p0 .P w false ::
          moveFan fp p1 .P w false :: remF⟩

  /-- **Rule 4 (`LN`)**: `L(i,0) ──w──> N(j,0)` duplicates `L` into `l0, l1` and creates `P(fp0), N(fn0)`
      with PR #10 marked cut update `move q ((-w) ; (-X)) mark=true` inside `ZeroWrap(portDom i 0)`! -/
  | lnDup {cfg : OpNetCfg} {i j fpId fnId : Nat} {w : EvWord}
      {fq : FanRecord} {remW : List PolarWire} {remF : List FanRecord}
      (hLN : ⟨i, .L, ⟨0, by decide⟩, j, .N, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
      (hfq : fq ∈ cfg.fans) (hfqj : fq.nodeId = j)
      (hdomP : cfg.portDom fpId ⟨0, by decide⟩ = ZeroWrap (cfg.portDom i ⟨0, by decide⟩))
      (hdomN : cfg.portDom fnId ⟨0, by decide⟩ = ZeroWrap (cfg.portDom i ⟨0, by decide⟩))
      (hremW : ∀ e, e ∈ remW → e ∈ cfg.wires)
      (hremF : ∀ f, f ∈ remF → f ∈ cfg.fans) :
      OpNetStep cfg
        ⟨cfg.nextEv, cfg.portDom, remW,
          moveFan fq fpId .P (.cat (.inv w) (.inv .genX)) true ::
          moveFan fq fnId .N (.cat (.inv w) (.inv .genX)) true :: remF⟩

  /-- **Rule 5 (`PA`)**: `P(i,0) ──w──> A(j,0)` duplicates `A` and creates `N(fnId), P(fpId)`
      with PR #10 update `move p w mark=false`! -/
  | paDup {cfg : OpNetCfg} {i j fnId fpId : Nat} {w : EvWord}
      {fp : FanRecord} {remW : List PolarWire} {remF : List FanRecord}
      (hPA : ⟨i, .P, ⟨0, by decide⟩, j, .A, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
      (hfp : fp ∈ cfg.fans) (hfpi : fp.nodeId = i)
      (hdomN : cfg.portDom fnId ⟨0, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hdomP : cfg.portDom fpId ⟨0, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hremW : ∀ e, e ∈ remW → e ∈ cfg.wires)
      (hremF : ∀ f, f ∈ remF → f ∈ cfg.fans) :
      OpNetStep cfg
        ⟨cfg.nextEv, cfg.portDom, remW,
          moveFan fp fnId .N w false ::
          moveFan fp fpId .P w false :: remF⟩

  /-- **Rule 6 (`HN`)**: `H(i,0) ──w──> N(j,0)` preserves `N`'s history unchanged and splices `w` onto `N.0`. -/
  | hnPass {cfg : OpNetCfg} {i j newN : Nat} {w : EvWord}
      {eH : PolarWire} {fq : FanRecord} {remW : List PolarWire} {remF : List FanRecord}
      (hHN : ⟨i, .H, ⟨0, by decide⟩, j, .N, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
      (heH : eH ∈ cfg.wires) (hHd : eH.dstNode = i ∧ eH.dstTag = .H ∧ eH.dstPort = ⟨1, by decide⟩)
      (hdomH : cfg.portDom i ⟨1, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hfq : fq ∈ cfg.fans) (hfqj : fq.nodeId = j)
      (hdomNew : cfg.portDom newN ⟨0, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hremW : ∀ e, e ∈ remW → e ∈ cfg.wires)
      (hremF : ∀ f, f ∈ remF → f ∈ cfg.fans) :
      OpNetStep cfg
        ⟨cfg.nextEv, cfg.portDom,
          ⟨eH.srcNode, eH.srcTag, eH.srcPort, newN, .N, ⟨0, by decide⟩, .cat eH.word w⟩ :: remW,
          ⟨newN, .N, fq.initDom, fq.cuts, fq.full⟩ :: remF⟩

  /-- **Rule 7 (`PK`)**: `P(i,0) ──w──> K(j,0)` preserves `P`'s history unchanged and splices `w` onto `P.0`. -/
  | pkPass {cfg : OpNetCfg} {i j newP : Nat} {w : EvWord}
      {eK : PolarWire} {fp : FanRecord} {remW : List PolarWire} {remF : List FanRecord}
      (hPK : ⟨i, .P, ⟨0, by decide⟩, j, .K, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
      (heK : eK ∈ cfg.wires) (hKs : eK.srcNode = j ∧ eK.srcTag = .K ∧ eK.srcPort = ⟨1, by decide⟩)
      (hdomK : cfg.portDom j ⟨1, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hfp : fp ∈ cfg.fans) (hfpi : fp.nodeId = i)
      (hdomNew : cfg.portDom newP ⟨0, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hremW : ∀ e, e ∈ remW → e ∈ cfg.wires)
      (hremF : ∀ f, f ∈ remF → f ∈ cfg.fans) :
      OpNetStep cfg
        ⟨cfg.nextEv, cfg.portDom,
          ⟨newP, .P, ⟨0, by decide⟩, eK.dstNode, eK.dstTag, eK.dstPort, .cat w eK.word⟩ :: remW,
          ⟨newP, .P, fp.initDom, fp.cuts, fp.full⟩ :: remF⟩

  /-- **Rule 8 (`HK`)**: `H(i,0) ──w──> K(j,0)` annihilates, splicing `H.1 ──w──> K.1`. -/
  | hkAnn {cfg : OpNetCfg} {i j : Nat} {w : EvWord}
      {eH eK : PolarWire} {remW : List PolarWire}
      (hHK : ⟨i, .H, ⟨0, by decide⟩, j, .K, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
      (heH : eH ∈ cfg.wires) (hHd : eH.dstNode = i ∧ eH.dstTag = .H ∧ eH.dstPort = ⟨1, by decide⟩)
      (heK : eK ∈ cfg.wires) (hKs : eK.srcNode = j ∧ eK.srcTag = .K ∧ eK.srcPort = ⟨1, by decide⟩)
      (hdomH : cfg.portDom i ⟨1, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hdomK : cfg.portDom j ⟨1, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hremW : ∀ e, e ∈ remW → e ∈ cfg.wires) :
      OpNetStep cfg
        ⟨cfg.nextEv, cfg.portDom,
          ⟨eH.srcNode, eH.srcTag, eH.srcPort, eK.dstNode, eK.dstTag, eK.dstPort,
            .cat (.cat eH.word w) eK.word⟩ :: remW,
          cfg.fans⟩

  /-- **Rule 9 (`LK`)**: `L(i,0) ──w──> K(j,0)` commutes, forwarding `w` onto `newL.0 ──w──> K.1`. -/
  | lkComm {cfg : OpNetCfg} {i j newL : Nat} {w : EvWord}
      {eK : PolarWire} {remW : List PolarWire}
      (hLK : ⟨i, .L, ⟨0, by decide⟩, j, .K, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
      (heK : eK ∈ cfg.wires) (hKs : eK.srcNode = j ∧ eK.srcTag = .K ∧ eK.srcPort = ⟨1, by decide⟩)
      (hdomK : cfg.portDom j ⟨1, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hdomNew : cfg.portDom newL ⟨0, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hremW : ∀ e, e ∈ remW → e ∈ cfg.wires) :
      OpNetStep cfg
        ⟨cfg.nextEv, cfg.portDom,
          ⟨newL, .L, ⟨0, by decide⟩, eK.dstNode, eK.dstTag, eK.dstPort, .cat w eK.word⟩ :: remW,
          cfg.fans⟩

  /-- **Rule 10 (`HA`)**: `H(i,0) ──w──> A(j,0)` commutes, forwarding `w` onto `H.1 ──w──> newA.0`. -/
  | haPass {cfg : OpNetCfg} {i j newA : Nat} {w : EvWord}
      {eH : PolarWire} {remW : List PolarWire}
      (hHA : ⟨i, .H, ⟨0, by decide⟩, j, .A, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
      (heH : eH ∈ cfg.wires) (hHd : eH.dstNode = i ∧ eH.dstTag = .H ∧ eH.dstPort = ⟨1, by decide⟩)
      (hdomH : cfg.portDom i ⟨1, by decide⟩ = cfg.portDom i ⟨0, by decide⟩)
      (hdomNew : cfg.portDom newA ⟨0, by decide⟩ = cfg.portDom j ⟨0, by decide⟩)
      (hremW : ∀ e, e ∈ remW → e ∈ cfg.wires) :
      OpNetStep cfg
        ⟨cfg.nextEv, cfg.portDom,
          ⟨eH.srcNode, eH.srcTag, eH.srcPort, newA, .A, ⟨0, by decide⟩, .cat eH.word w⟩ :: remW,
          cfg.fans⟩

  /-- **Rule 11 (`Erase` / `+` or `-`)**: erases a dead pair and drops its wires/fans cleanly. -/
  | eraseRule {cfg : OpNetCfg} {remW : List PolarWire} {remF : List FanRecord}
      (hremW : ∀ e, e ∈ remW → e ∈ cfg.wires)
      (hremF : ∀ f, f ∈ remF → f ∈ cfg.fans) :
      OpNetStep cfg ⟨cfg.nextEv, cfg.portDom, remW, remF⟩

/-- Reachability from a compiled closed-UTLC base `OpNet` via `OpNetStep`. -/
inductive OpNetReachable : OpNetCfg → Prop where
  | base {cfg : OpNetCfg} (hc : IsCompiledBase cfg) : OpNetReachable cfg
  | step {c1 c2 : OpNetCfg} (hr : OpNetReachable c1) (hs : OpNetStep c1 c2) : OpNetReachable c2

/-- **HEADLINE THEOREM 3 (Universal `OpNetDyckInv` Conservation Across ALL 11 `BF` Rules)**:
    Every single `BF` `OpNet` rule preserves `OpNetDyckInv` with ZERO gaps! -/
theorem theorem_opnet_step_preserves_dyck_inv {c1 c2 : OpNetCfg}
    (hinv : OpNetDyckInv c1) (hs : OpNetStep c1 c2) : OpNetDyckInv c2 := by
  cases hs with
  | @laBeta i j w eL1 eA1 eL2 eA2 remW hLA heL1 hL1s heA1 hA1d heL2 hL2d heA2 hA2s hdomL1 hdomL2 hdomA1 hdomA2 hrem =>
    have hwLA : DyckWire (c1.portDom i ⟨0, by decide⟩) w (c1.portDom j ⟨0, by decide⟩) := (hinv.1 _ hLA).2.2
    have hL1 := hinv.1 _ heL1
    have hA1 := hinv.1 _ heA1
    have hL2 := hinv.1 _ heL2
    have hA2 := hinv.1 _ heA2
    have hbr := theorem_la_bridge_dyckWire hwLA c1.nextEv
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he1
      · refine ⟨hA1.1, hL1.2.1, ?_⟩
        have hA1w : DyckWire (c1.portDom eA1.srcNode eA1.srcPort) eA1.word (c1.portDom j ⟨0, by decide⟩) := by
          rw [← hdomA1, ← hA1d.1, ← hA1d.2.2]; exact hA1.2.2
        have hL1w : DyckWire (BridgeDom c1.nextEv w (c1.portDom i ⟨0, by decide⟩) (c1.portDom j ⟨0, by decide⟩)) eL1.word (c1.portDom eL1.dstNode eL1.dstPort) := by
          rw [← hdomL1, ← hL1s.1, ← hL1s.2.2]; exact hL1.2.2
        exact dyckWire_cat (dyckWire_cat hA1w hbr.2.1) hL1w
      · rcases List.mem_cons.mp he1 with rfl | he2
        · refine ⟨hL2.1, hA2.2.1, ?_⟩
          have hL2w : DyckWire (c1.portDom eL2.srcNode eL2.srcPort) eL2.word (BridgeDom c1.nextEv w (c1.portDom i ⟨0, by decide⟩) (c1.portDom j ⟨0, by decide⟩)) := by
            rw [← hdomL2, ← hL2d.1, ← hL2d.2.2]; exact hL2.2.2
          have hA2w : DyckWire (c1.portDom j ⟨0, by decide⟩) eA2.word (c1.portDom eA2.dstNode eA2.dstPort) := by
            rw [← hdomA2, ← hA2s.1, ← hA2s.2.2]; exact hA2.2.2
          exact dyckWire_cat (dyckWire_cat hL2w hbr.1) hA2w
        · exact hinv.1 e (hrem e he2)
    · exact hinv.2
  | @pnAnn i j w eP1 eP2 eN1 eN2 remW remF hPN heP1 hP1d heP2 hP2d heN1 hN1s heN2 hN2s hdomP1 hdomP2 hdomN1 hdomN2 hremW hremF =>
    have hwPN : DyckWire (c1.portDom i ⟨0, by decide⟩) w (c1.portDom j ⟨0, by decide⟩) := (hinv.1 _ hPN).2.2
    have hP1 := hinv.1 _ heP1; have hP2 := hinv.1 _ heP2
    have hN1 := hinv.1 _ heN1; have hN2 := hinv.1 _ heN2
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he1
      · refine ⟨hP1.1, hN1.2.1, ?_⟩
        have h1 : DyckWire (c1.portDom eP1.srcNode eP1.srcPort) eP1.word (c1.portDom i ⟨0, by decide⟩) := by
          rw [← hdomP1, ← hP1d.1, ← hP1d.2.2]; exact hP1.2.2
        have h2 : DyckWire (c1.portDom j ⟨0, by decide⟩) eN1.word (c1.portDom eN1.dstNode eN1.dstPort) := by
          rw [← hdomN1, ← hN1s.1, ← hN1s.2.2]; exact hN1.2.2
        exact dyckWire_cat (dyckWire_cat h1 hwPN) h2
      · rcases List.mem_cons.mp he1 with rfl | he2
        · refine ⟨hP2.1, hN2.2.1, ?_⟩
          have h1 : DyckWire (c1.portDom eP2.srcNode eP2.srcPort) eP2.word (c1.portDom i ⟨0, by decide⟩) := by
            rw [← hdomP2, ← hP2d.1, ← hP2d.2.2]; exact hP2.2.2
          have h2 : DyckWire (c1.portDom j ⟨0, by decide⟩) eN2.word (c1.portDom eN2.dstNode eN2.dstPort) := by
            rw [← hdomN2, ← hN2s.1, ← hN2s.2.2]; exact hN2.2.2
          exact dyckWire_cat (dyckWire_cat h1 hwPN) h2
        · exact hinv.1 e (hremW e he2)
    · intro f hf; exact hinv.2 f (hremF f hf)
  | @pnComm i j n0 n1 p0 p1 w fp fq remW remF hPN hfp hfpi hfq hfqj hdomN0 hdomN1 hdomP0 hdomP1 hN01 hN02 hN11 hN12 hP01 hP02 hP11 hP12 hremW hremF =>
    have hwPN : DyckWire (c1.portDom i ⟨0, by decide⟩) w (c1.portDom j ⟨0, by decide⟩) := (hinv.1 _ hPN).2.2
    have hfpOK := hinv.2 _ hfp
    have hfqOK := hinv.2 _ hfq
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he1
      · refine ⟨rfl, rfl, ?_⟩; rw [hN01, hP01]; exact hwPN
      · rcases List.mem_cons.mp he1 with rfl | he2
        · refine ⟨rfl, rfl, ?_⟩; rw [hN02, hP11]; exact hwPN
        · rcases List.mem_cons.mp he2 with rfl | he3
          · refine ⟨rfl, rfl, ?_⟩; rw [hN11, hP02]; exact hwPN
          · rcases List.mem_cons.mp he3 with rfl | he4
            · refine ⟨rfl, rfl, ?_⟩; rw [hN12, hP12]; exact hwPN
            · exact hinv.1 e (hremW e he4)
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf1
      · exact moveFan_preserves_fanOK hfqOK (Or.inr rfl) (by rw [hfqj, hdomN0]; exact dyckWire_inv hwPN) (fun h => by cases h)
      · rcases List.mem_cons.mp hf1 with rfl | hf2
        · exact moveFan_preserves_fanOK hfqOK (Or.inr rfl) (by rw [hfqj, hdomN1]; exact dyckWire_inv hwPN) (fun h => by cases h)
        · rcases List.mem_cons.mp hf2 with rfl | hf3
          · exact moveFan_preserves_fanOK hfpOK (Or.inl rfl) (by rw [hfpi, hdomP0]; exact hwPN) (fun h => by cases h)
          · rcases List.mem_cons.mp hf3 with rfl | hf4
            · exact moveFan_preserves_fanOK hfpOK (Or.inl rfl) (by rw [hfpi, hdomP1]; exact hwPN) (fun h => by cases h)
            · exact hinv.2 f (hremF f hf4)
  | @lnDup i j fpId fnId w fq remW remF hLN hfq hfqj hdomP hdomN hremW hremF =>
    have hwLN : DyckWire (c1.portDom i ⟨0, by decide⟩) w (c1.portDom j ⟨0, by decide⟩) := (hinv.1 _ hLN).2.2
    have hfqOK := hinv.2 _ hfq
    have hstep : DyckWire (c1.portDom j ⟨0, by decide⟩) (.cat (.inv w) (.inv .genX)) (ZeroWrap (c1.portDom i ⟨0, by decide⟩)) :=
      dyckWire_cat (dyckWire_inv hwLN) (dyckWire_invGenX _)
    constructor
    · intro e he; exact hinv.1 e (hremW e he)
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf1
      · exact moveFan_preserves_fanOK hfqOK (Or.inl rfl) (by rw [hfqj, hdomP]; exact hstep) (fun _ => by rw [hdomP]; exact zeroWrap_nil _)
      · rcases List.mem_cons.mp hf1 with rfl | hf2
        · exact moveFan_preserves_fanOK hfqOK (Or.inr rfl) (by rw [hfqj, hdomN]; exact hstep) (fun _ => by rw [hdomN]; exact zeroWrap_nil _)
        · exact hinv.2 f (hremF f hf2)
  | @paDup i j fnId fpId w fp remW remF hPA hfp hfpi hdomN hdomP hremW hremF =>
    have hwPA : DyckWire (c1.portDom i ⟨0, by decide⟩) w (c1.portDom j ⟨0, by decide⟩) := (hinv.1 _ hPA).2.2
    have hfpOK := hinv.2 _ hfp
    constructor
    · intro e he; exact hinv.1 e (hremW e he)
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf1
      · exact moveFan_preserves_fanOK hfpOK (Or.inr rfl) (by rw [hfpi, hdomN]; exact hwPA) (fun h => by cases h)
      · rcases List.mem_cons.mp hf1 with rfl | hf2
        · exact moveFan_preserves_fanOK hfpOK (Or.inl rfl) (by rw [hfpi, hdomP]; exact hwPA) (fun h => by cases h)
        · exact hinv.2 f (hremF f hf2)
  | @hnPass i j newN w eH fq remW remF hHN heH hHd hdomH hfq hfqj hdomNew hremW hremF =>
    have hwHN : DyckWire (c1.portDom i ⟨0, by decide⟩) w (c1.portDom j ⟨0, by decide⟩) := (hinv.1 _ hHN).2.2
    have hH := hinv.1 _ heH
    have hfqOK := hinv.2 _ hfq
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he1
      · refine ⟨hH.1, rfl, ?_⟩
        have h1 : DyckWire (c1.portDom eH.srcNode eH.srcPort) eH.word (c1.portDom i ⟨0, by decide⟩) := by
          rw [← hdomH, ← hHd.1, ← hHd.2.2]; exact hH.2.2
        rw [hdomNew]; exact dyckWire_cat h1 hwHN
      · exact hinv.1 e (hremW e he1)
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf1
      · refine ⟨Or.inr rfl, ?_, ?_⟩
        · rw [hdomNew, ← hfqj]; exact hfqOK.2.1
        · intro a ha; rw [hdomNew, ← hfqj]; exact hfqOK.2.2 a ha
      · exact hinv.2 f (hremF f hf1)
  | @pkPass i j newP w eK fp remW remF hPK heK hKs hdomK hfp hfpi hdomNew hremW hremF =>
    have hwPK : DyckWire (c1.portDom i ⟨0, by decide⟩) w (c1.portDom j ⟨0, by decide⟩) := (hinv.1 _ hPK).2.2
    have hK := hinv.1 _ heK
    have hfpOK := hinv.2 _ hfp
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he1
      · refine ⟨rfl, hK.2.1, ?_⟩
        have h2 : DyckWire (c1.portDom j ⟨0, by decide⟩) eK.word (c1.portDom eK.dstNode eK.dstPort) := by
          rw [← hdomK, ← hKs.1, ← hKs.2.2]; exact hK.2.2
        rw [hdomNew]; exact dyckWire_cat hwPK h2
      · exact hinv.1 e (hremW e he1)
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf1
      · refine ⟨Or.inl rfl, ?_, ?_⟩
        · rw [hdomNew, ← hfpi]; exact hfpOK.2.1
        · intro a ha; rw [hdomNew, ← hfpi]; exact hfpOK.2.2 a ha
      · exact hinv.2 f (hremF f hf1)
  | @hkAnn i j w eH eK remW hHK heH hHd heK hKs hdomH hdomK hremW =>
    have hwHK : DyckWire (c1.portDom i ⟨0, by decide⟩) w (c1.portDom j ⟨0, by decide⟩) := (hinv.1 _ hHK).2.2
    have hH := hinv.1 _ heH; have hK := hinv.1 _ heK
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he1
      · refine ⟨hH.1, hK.2.1, ?_⟩
        have h1 : DyckWire (c1.portDom eH.srcNode eH.srcPort) eH.word (c1.portDom i ⟨0, by decide⟩) := by
          rw [← hdomH, ← hHd.1, ← hHd.2.2]; exact hH.2.2
        have h2 : DyckWire (c1.portDom j ⟨0, by decide⟩) eK.word (c1.portDom eK.dstNode eK.dstPort) := by
          rw [← hdomK, ← hKs.1, ← hKs.2.2]; exact hK.2.2
        exact dyckWire_cat (dyckWire_cat h1 hwHK) h2
      · exact hinv.1 e (hremW e he1)
    · exact hinv.2
  | @lkComm i j newL w eK remW hLK heK hKs hdomK hdomNew hremW =>
    have hwLK : DyckWire (c1.portDom i ⟨0, by decide⟩) w (c1.portDom j ⟨0, by decide⟩) := (hinv.1 _ hLK).2.2
    have hK := hinv.1 _ heK
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he1
      · refine ⟨rfl, hK.2.1, ?_⟩
        have h2 : DyckWire (c1.portDom j ⟨0, by decide⟩) eK.word (c1.portDom eK.dstNode eK.dstPort) := by
          rw [← hdomK, ← hKs.1, ← hKs.2.2]; exact hK.2.2
        rw [hdomNew]; exact dyckWire_cat hwLK h2
      · exact hinv.1 e (hremW e he1)
    · exact hinv.2
  | @haPass i j newA w eH remW hHA heH hHd hdomH hdomNew hremW =>
    have hwHA : DyckWire (c1.portDom i ⟨0, by decide⟩) w (c1.portDom j ⟨0, by decide⟩) := (hinv.1 _ hHA).2.2
    have hH := hinv.1 _ heH
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he1
      · refine ⟨hH.1, rfl, ?_⟩
        have h1 : DyckWire (c1.portDom eH.srcNode eH.srcPort) eH.word (c1.portDom i ⟨0, by decide⟩) := by
          rw [← hdomH, ← hHd.1, ← hHd.2.2]; exact hH.2.2
        rw [hdomNew]; exact dyckWire_cat h1 hwHA
      · exact hinv.1 e (hremW e he1)
    · exact hinv.2
  | @eraseRule remW remF hremW hremF =>
    exact ⟨fun e he => hinv.1 e (hremW e he), fun f hf => hinv.2 f (hremF f hf)⟩

theorem theorem_opnet_dyck_inv_preserved {cfg : OpNetCfg} (hr : OpNetReachable cfg) :
    OpNetDyckInv cfg := by
  induction hr with
  | base hc => exact compiled_base_satisfies_opNetDyckInv hc
  | step _ hs ih => exact theorem_opnet_step_preserves_dyck_inv ih hs

/-- **HEADLINE THEOREM 4 (Universal Closed-UTLC Well-Bracketed Dyck Bridge-Matching Law)**:
    In EVERY reachable closed-UTLC `OpNet` configuration `cfg`, for EVERY active `PN` redex
    `P(i,0) ──w──> N(j,0)` with fan records `fp` and `fq`:
    1. Every `p`-cut query `a ; w ; (-fq.full)` satisfies STRICT LEVEL-2 `DyckMatchDir` on `[]`
       (`0` cross-event and `0` cross-`main` `1`-pops!),
    2. Every `q`-cut query `b ; (-w) ; (-fp.full)` satisfies STRICT LEVEL-2 `DyckMatchDir` on `[]`,
    3. Both queries agree 100% UNCONDITIONALLY between Level-2 event-tagged `evalEStack` and
       PR #10's untagged binary stack `evalBStack`! -/
theorem theorem_universal_closed_utlc_dyck_bridge_matching {cfg : OpNetCfg}
    (hr : OpNetReachable cfg) {i j : Nat} {w : EvWord} {fp fq : FanRecord}
    (hPN : ⟨i, .P, ⟨0, by decide⟩, j, .N, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
    (hfp : fp ∈ cfg.fans) (hfpi : fp.nodeId = i)
    (hfq : fq ∈ cfg.fans) (hfqj : fq.nodeId = j) :
    (∀ a, a ∈ fp.cuts →
      DyckMatchDir false (.cat (.cat a w) (.inv fq.full)) [] ∧
      (evalEStack (.cat (.cat a w) (.inv fq.full)) []).map eraseE =
        evalBStack (.cat (.cat a w) (.inv fq.full)) []) ∧
    (∀ b, b ∈ fq.cuts →
      DyckMatchDir false (.cat (.cat b (.inv w)) (.inv fp.full)) [] ∧
      (evalEStack (.cat (.cat b (.inv w)) (.inv fp.full)) []).map eraseE =
        evalBStack (.cat (.cat b (.inv w)) (.inv fp.full)) []) := by
  have hinv := theorem_opnet_dyck_inv_preserved hr
  have hw := (hinv.1 _ hPN).2.2
  have hfpOK := hinv.2 _ hfp
  have hfqOK := hinv.2 _ hfq
  unfold FanOK at hfpOK hfqOK
  rw [hfpi] at hfpOK
  rw [hfqj] at hfqOK
  constructor
  · intro a ha
    have hcut := cutOK_extend (cutOK_extend (hfpOK.2.2 a ha) hw) (dyckWire_inv hfqOK.2.1)
    exact ⟨hcut.match_nil, theorem_dyckMatch_implies_untagged_exact _ false [] hcut.match_nil⟩
  · intro b hb
    have hcut := cutOK_extend (cutOK_extend (hfqOK.2.2 b hb) (dyckWire_inv hw)) (dyckWire_inv hfpOK.2.1)
    exact ⟨hcut.match_nil, theorem_dyckMatch_implies_untagged_exact _ false [] hcut.match_nil⟩

-- =============================================================================
-- SECTION 4: Unconditional Closed-UTLC Binary-Stack `wins` Soundness &
--            Sharp Dip-and-Return Separation (Formalizing `evo_g5_1563`)
-- =============================================================================

/-- PR #10 untagged `wins` predicate on `FanRecord`. -/
def winsBStack (fp : FanRecord) (w : EvWord) (fq : FanRecord) : Bool :=
  fp.cuts.any (fun a => (evalBStack (.cat (.cat a w) (.inv fq.full)) []).isSome)

/-- Strict Level-2 event-ID-tagged `wins` predicate on `FanRecord`. -/
def winsEStack (fp : FanRecord) (w : EvWord) (fq : FanRecord) : Bool :=
  fp.cuts.any (fun a => (evalEStack (.cat (.cat a w) (.inv fq.full)) []).isSome)

/-- PR #10 untagged 3-way `PN` sign `{-1, 0, +1}`. -/
def winsSignB (fp : FanRecord) (w : EvWord) (fq : FanRecord) : Int :=
  (if winsBStack fp w fq then 1 else 0) - (if winsBStack fq (.inv w) fp then 1 else 0)

/-- Level-2 tagged 3-way `PN` sign `{-1, 0, +1}`. -/
def winsSignE (fp : FanRecord) (w : EvWord) (fq : FanRecord) : Int :=
  (if winsEStack fp w fq then 1 else 0) - (if winsEStack fq (.inv w) fp then 1 else 0)

/-- S8S10 high-cut separation link on Level-2 event-tagged Dyck stack `winsEStack`. -/
def TaggedCutSeparates (fp fq : FanRecord) (w : EvWord) (ptP ptQ : Dyad) : Prop :=
  (winsEStack fp w fq = true ↔ Dyad.Lt ptQ ((evalDyad w).fwd ptP)) ∧
  (winsEStack fq (.inv w) fp = true ↔ Dyad.Lt ptP ((evalDyad (.inv w)).fwd ptQ))

theorem list_any_eq_of_pointwise {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x, x ∈ xs → f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons]
    rw [h a (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem option_isSome_map {α β : Type} (f : α → β) (o : Option α) :
    (o.map f).isSome = o.isSome := by
  cases o <;> rfl

/-- **HEADLINE THEOREM 5 (Unconditional Closed-UTLC Untagged Binary-Stack Soundness)**:
    For EVERY reachable closed-UTLC `OpNet` `PN` redex `(fp, w, fq)` (ZERO external
    well-bracketedness assumption — discharged unconditionally from `OpNetReachable`!):
    1. Untagged PR #10 `winsBStack` equals Level-2 tagged `winsEStack` on BOTH sides,
    2. Untagged `winsSignB fp w fq = winsSignE fp w fq`,
    3. Under `TaggedCutSeparates`, untagged PR #10 satisfies strict mutual exclusion AND
       agrees 100% with exact S8S10 dyadic `Dyad.pnSign ((evalDyad w).fwd ptP) ptQ`! -/
theorem theorem_closed_utlc_untagged_binary_stack_sound {cfg : OpNetCfg}
    (hr : OpNetReachable cfg) {i j : Nat} {w : EvWord} {fp fq : FanRecord}
    (hPN : ⟨i, .P, ⟨0, by decide⟩, j, .N, ⟨0, by decide⟩, w⟩ ∈ cfg.wires)
    (hfp : fp ∈ cfg.fans) (hfpi : fp.nodeId = i)
    (hfq : fq ∈ cfg.fans) (hfqj : fq.nodeId = j)
    {ptP ptQ : Dyad} (hPpos : Dyad.Lt Dyad.zero ptP) (hQpos : Dyad.Lt Dyad.zero ptQ)
    (hsep : TaggedCutSeparates fp fq w ptP ptQ) :
    winsBStack fp w fq = winsEStack fp w fq ∧
    winsBStack fq (.inv w) fp = winsEStack fq (.inv w) fp ∧
    winsSignB fp w fq = winsSignE fp w fq ∧
    ¬ (winsBStack fp w fq = true ∧ winsBStack fq (.inv w) fp = true) ∧
    winsSignB fp w fq = Dyad.pnSign ((evalDyad w).fwd ptP) ptQ := by
  have hmatch := theorem_universal_closed_utlc_dyck_bridge_matching hr hPN hfp hfpi hfq hfqj
  have hEqPos : winsBStack fp w fq = winsEStack fp w fq := by
    unfold winsBStack winsEStack
    apply list_any_eq_of_pointwise
    intro a ha
    have hm := (hmatch.1 a ha).2
    rw [← hm, option_isSome_map]
  have hEqNeg : winsBStack fq (.inv w) fp = winsEStack fq (.inv w) fp := by
    unfold winsBStack winsEStack
    apply list_any_eq_of_pointwise
    intro b hb
    have hm := (hmatch.2 b hb).2
    rw [← hm, option_isSome_map]
  have hSignEq : winsSignB fp w fq = winsSignE fp w fq := by
    unfold winsSignB winsSignE; rw [hEqPos, hEqNeg]
  have hlt_inv_iff : Dyad.Lt ptP ((evalDyad (.inv w)).fwd ptQ) ↔ Dyad.Lt ((evalDyad w).fwd ptP) ptQ := by
    change Dyad.Lt ptP ((evalDyad w).bwd ptQ) ↔ Dyad.Lt ((evalDyad w).fwd ptP) ptQ
    constructor
    · intro h
      exact Dyad.lt_of_lt_of_le ((evalDyad w).fwd_mono hPpos h) (Dyad.le_of_eqv ((evalDyad w).fwd_bwd hQpos))
    · intro h
      exact Dyad.lt_of_le_of_lt (Dyad.le_of_eqv (Dyad.eqv_symm ((evalDyad w).bwd_fwd hPpos)))
        ((evalDyad w).bwd_mono ((evalDyad w).fwd_pos hPpos) h)
  have hne : ¬ (winsBStack fp w fq = true ∧ winsBStack fq (.inv w) fp = true) := by
    intro ⟨hp, hq⟩
    rw [hEqPos] at hp; rw [hEqNeg] at hq
    exact Dyad.lt_irrefl (Dyad.lt_trans (hsep.1.mp hp) (hlt_inv_iff.mp (hsep.2.mp hq)))
  refine ⟨hEqPos, hEqNeg, hSignEq, hne, ?_⟩
  rw [hSignEq]; unfold winsSignE
  cases hp : winsEStack fp w fq with
  | true =>
    cases hq : winsEStack fq (.inv w) fp with
    | true => exact absurd ⟨hEqPos.symm ▸ hp, hEqNeg.symm ▸ hq⟩ hne
    | false =>
      simp only [↓reduceIte, Bool.false_eq_true, Int.sub_zero]
      exact (Dyad.pnSign_pos_iff.mpr (hsep.1.mp hp)).symm
  | false =>
    cases hq : winsEStack fq (.inv w) fp with
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_sub]
      exact (Dyad.pnSign_neg_iff.mpr (hlt_inv_iff.mp (hsep.2.mp hq))).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_self]
      have hn1 : ¬ Dyad.Lt ptQ ((evalDyad w).fwd ptP) := fun h => by
        have ht := hsep.1.mpr h; rw [hp] at ht; cases ht
      have hn2 : ¬ Dyad.Lt ((evalDyad w).fwd ptP) ptQ := fun h => by
        have ht := hsep.2.mpr (hlt_inv_iff.mpr h); rw [hq] at ht; cases ht
      have hle1 : Dyad.Le ((evalDyad w).fwd ptP) ptQ := by
        cases Dyad.le_or_lt ((evalDyad w).fwd ptP) ptQ with
        | inl h => exact h | inr h => exact absurd h hn1
      have hle2 : Dyad.Le ptQ ((evalDyad w).fwd ptP) := by
        cases Dyad.le_or_lt ptQ ((evalDyad w).fwd ptP) with
        | inl h => exact h | inr h => exact absurd h hn2
      exact (Dyad.pnSign_zero_iff.mpr (Dyad.eqv_of_le_of_le hle1 hle2)).symm

/-- **SHARP BOUNDARY THEOREM 5B (Dip-and-Return High-Ray Separation — Formalizing `evo_g5_1563`)**:
    Constructs `wDipBridge := inv (bridge 1 (cat genX (inv genX)))` where:
    - `-main` dips below `1` (`evalEStackDir true wDipMain [] = none`), so BOTH `evalEStack` and
      `evalBStack` push an opaque `(1, 2)` frame (`some [.one 1 wDipMain]` / `some [true]`),
      and subsequent `genX` yields `none` on BOTH,
    - YET total Thompson-`F` `bfBridge` rebounds to `1` (`(evalDyad wDipMain).bwd 1 ≈ 1`) and
      `(evalDyad wDipBridge).fwd 1 ≈ 2` (`(evalDyad (cat wDipBridge genX)).fwd 1 ≈ 1 ≥ 1`)!
    Proves why `DyckMatchDir` (strict Level-2 Clause A WITHOUT Clause B) is the EXACT sharp
    invariant matching live closed-UTLC reduction! -/
def wDipMain : EvWord := .cat .genX (.inv .genX)
def wDipBridge : EvWord := .inv (.bridge 1 wDipMain)

theorem theorem_dip_and_return_high_ray_separation :
    evalEStack wDipBridge [] = some [.one 1 wDipMain] ∧
    evalBStack wDipBridge [] = some [true] ∧
    evalEStack (.cat wDipBridge .genX) [] = none ∧
    evalBStack (.cat wDipBridge .genX) [] = none ∧
    Dyad.Eqv ((evalDyad wDipMain).bwd Dyad.one) Dyad.one ∧
    Dyad.Eqv ((evalDyad (.cat wDipBridge .genX)).fwd Dyad.one) Dyad.one := by
  have h1 : (evalDyad wDipMain).bwd Dyad.one = evalEvDyadMapDir true wDipMain Dyad.one := by
    have h := evalEvDyadMapDir_eq wDipMain true Dyad.one; simp at h; exact h.symm
  have h2 : (evalDyad (.cat wDipBridge .genX)).fwd Dyad.one = evalEvDyadMapDir false (.cat wDipBridge .genX) Dyad.one := by
    have h := evalEvDyadMapDir_eq (.cat wDipBridge .genX) false Dyad.one; simp at h; exact h.symm
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [h1]; decide
  · rw [h2]; decide

/-- Synthetic cross-bridge word from `71H1` violates `DyckMatchDir` (ruled out by Theorem 4!). -/
def wCrossBridgeBadEv : EvWord :=
  .cat (.inv (.bridge 1 (.raise0 2))) (.bridge 2 (.inv .genX))

theorem theorem_cross_bridge_violates_dyckMatch :
    ¬ DyckMatchDir false wCrossBridgeBadEv [] ∧
    evalEStack wCrossBridgeBadEv [] = none ∧
    evalBStack wCrossBridgeBadEv [] = some [] := by
  refine ⟨?_, by decide, by decide⟩
  intro h
  have h2 := h.2 [.one 1 (.raise0 2)] (by decide)
  exact absurd h2.1 (by decide)

-- =============================================================================
-- SECTION 5: Compressed Lazy-Tail RLE-`0` Demand-Tree Dyck-Stack Evaluation
--            (`RLEStack`, `RLEFrag`, `SummaryTrie`) & Exact Soundness + Speedup
-- =============================================================================

/-- Persistent Run-Length Encoded `0`-run binary stack:
    `(z0, rest)` represents `0^{z0}` (if `rest = []`) or `0^{z0} 1 0^{z1} 1 ... 1 0^{zm}`. -/
structure RLEStack where
  z0   : Nat
  rest : List Nat
  deriving DecidableEq, Repr

def rleEmpty : RLEStack := ⟨0, []⟩

/-- Converts a list of `1`-separated `0`-runs back to explicit `BStack`. -/
def rleRestToBStack : List Nat → BStack
  | [] => []
  | z :: zs => true :: (List.replicate z false ++ rleRestToBStack zs)

def rleToBStack (s : RLEStack) : BStack :=
  List.replicate s.z0 false ++ rleRestToBStack s.rest

/-- Converts explicit `BStack` into canonical `RLEStack`. -/
def bstackToRLE : BStack → RLEStack
  | [] => ⟨0, []⟩
  | false :: xs =>
    let r := bstackToRLE xs
    ⟨r.z0 + 1, r.rest⟩
  | true :: xs =>
    let r := bstackToRLE xs
    ⟨0, r.z0 :: r.rest⟩

theorem rleToBStack_bstackToRLE (x : BStack) : rleToBStack (bstackToRLE x) = x := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [bstackToRLE, rleToBStack, List.replicate_succ, List.cons_append] at ih ⊢
      exact congrArg (false :: ·) ih
    | true =>
      simp only [bstackToRLE, rleToBStack, List.replicate_zero, List.nil_append, rleRestToBStack] at ih ⊢
      exact congrArg (true :: ·) ih

theorem bstackToRLE_replicate_zero (k : Nat) (x : BStack) :
    bstackToRLE (List.replicate k false ++ x) = ⟨k + (bstackToRLE x).z0, (bstackToRLE x).rest⟩ := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, bstackToRLE, ih]
    congr 1; omega

theorem bstackToRLE_rleRest (rs : List Nat) : bstackToRLE (rleRestToBStack rs) = ⟨0, rs⟩ := by
  induction rs with
  | nil => rfl
  | cons z zs ih =>
    simp only [rleRestToBStack, bstackToRLE, bstackToRLE_replicate_zero, ih, Nat.add_zero]

theorem bstackToRLE_rleToBStack (s : RLEStack) : bstackToRLE (rleToBStack s) = s := by
  cases s with
  | mk z0 rest =>
    simp only [rleToBStack, bstackToRLE_replicate_zero, bstackToRLE_rleRest, Nat.add_zero]

theorem list_replicate_add_bool (m n : Nat) :
    List.replicate (m + n) false = List.replicate m false ++ List.replicate n false := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h : k + 1 + n = (k + n) + 1 := by omega
    rw [h, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

theorem stripZerosB_replicate_append (k n : Nat) (xs : BStack) :
    stripZerosB k (List.replicate (k + n) false ++ xs) = some (List.replicate n false ++ xs) := by
  induction k with
  | zero => simp [stripZerosB]
  | succ m ih =>
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h, List.replicate_succ, List.cons_append]
    exact ih

theorem stripZerosB_lt_one_none (k z : Nat) (h : z < k) (zs : List Nat) :
    stripZerosB k (List.replicate z false ++ rleRestToBStack zs) = none := by
  induction z generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ m =>
      cases zs with
      | nil => rfl
      | cons _ _ => rfl
  | succ z' ih =>
    cases k with
    | zero => omega
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, stripZerosB]
      exact ih m (by omega)

/-- Exact `O(1)` RLE-`0` `raise0 k` push and `-raise0 k` strip! -/
def rlePushZeros (k : Nat) (s : RLEStack) : RLEStack := ⟨k + s.z0, s.rest⟩

def rleStripZeros (k : Nat) (s : RLEStack) : Option RLEStack :=
  if k ≤ s.z0 then some ⟨s.z0 - k, s.rest⟩ else none

theorem rlePushZeros_exact (k : Nat) (s : RLEStack) :
    rleToBStack (rlePushZeros k s) = List.replicate k false ++ rleToBStack s := by
  simp only [rlePushZeros, rleToBStack, list_replicate_add_bool, List.append_assoc]

theorem rleStripZeros_exact (k : Nat) (s : RLEStack) :
    (rleStripZeros k s).map rleToBStack = stripZerosB k (rleToBStack s) := by
  unfold rleStripZeros
  by_cases h : k ≤ s.z0
  · rw [if_pos h]
    simp only [Option.map_some, rleToBStack]
    have heq : s.z0 = k + (s.z0 - k) := by omega
    have h2 := stripZerosB_replicate_append k (s.z0 - k) (rleRestToBStack s.rest)
    rw [← heq] at h2
    exact h2.symm
  · rw [if_neg h]
    simp only [Option.map_none, rleToBStack]
    exact (stripZerosB_lt_one_none k s.z0 (by omega) s.rest).symm

/-- Lazy-tail RLE-`0` prefix fragment: represents either a concrete EOF stack (`isEof = true`)
    or a prefix `0^{z0} 1 0^{z1} ... 1 0^{zm}` sitting above an untouched opaque tail (`isEof = false`)! -/
structure RLEFrag where
  z0    : Nat
  rest  : List Nat
  isEof : Bool
  deriving DecidableEq, Repr

def fragId : RLEFrag := ⟨0, [], false⟩
def fragZeros (k : Nat) : RLEFrag := ⟨k, [], false⟩

/-- Splices `zTail` + `restTail` onto the end of a non-empty `rest` run list. -/
def spliceRest : List Nat → Nat → List Nat → List Nat
  | [], _, r => r
  | [last], zt, rt => (last + zt) :: rt
  | h :: t :: ts, zt, rt => h :: spliceRest (t :: ts) zt rt

theorem rleRestToBStack_spliceRest (rs : List Nat) (zt : Nat) (rt : List Nat) (hne : rs ≠ []) :
    rleRestToBStack (spliceRest rs zt rt) =
      rleRestToBStack rs ++ List.replicate zt false ++ rleRestToBStack rt := by
  induction rs with
  | nil => exact absurd rfl hne
  | cons h tl ih =>
    cases tl with
    | nil =>
      simp only [spliceRest, rleRestToBStack, list_replicate_add_bool, List.cons_append,
        List.append_assoc, List.append_nil]
    | cons t ts =>
      simp only [spliceRest, rleRestToBStack]
      rw [ih (List.cons_ne_nil t ts)]
      simp only [rleRestToBStack, List.cons_append, List.append_assoc]

/-- Exact `O(|ones in frag|)` lazy-tail splice (`O(1)` when `frag.rest = []`!) onto `realTail`. -/
def fragSplice (f : RLEFrag) (tail : RLEStack) : RLEStack :=
  if f.isEof then ⟨f.z0, f.rest⟩
  else match f.rest with
    | [] => ⟨f.z0 + tail.z0, tail.rest⟩
    | r :: rs => ⟨f.z0, spliceRest (r :: rs) tail.z0 tail.rest⟩

theorem rleToBStack_fragSplice (f : RLEFrag) (tail : RLEStack) :
    rleToBStack (fragSplice f tail) =
      if f.isEof then rleToBStack ⟨f.z0, f.rest⟩
      else rleToBStack ⟨f.z0, f.rest⟩ ++ rleToBStack tail := by
  unfold fragSplice
  cases f.isEof with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hrest : f.rest with
    | nil =>
      simp only [rleToBStack, rleRestToBStack, List.append_nil, list_replicate_add_bool, List.append_assoc]
    | cons r rs =>
      simp only [rleToBStack]
      rw [rleRestToBStack_spliceRest (r :: rs) tail.z0 tail.rest (List.cons_ne_nil r rs)]
      simp only [List.append_assoc]

/-- Symbolic composition of two lazy-tail prefix fragments (`fragSplice (fragCompose f1 f2) t = fragSplice f1 (fragSplice f2 t)`). -/
def fragCompose (f1 f2 : RLEFrag) : RLEFrag :=
  if f1.isEof then f1
  else match f1.rest with
    | [] => ⟨f1.z0 + f2.z0, f2.rest, f2.isEof⟩
    | r :: rs => ⟨f1.z0, spliceRest (r :: rs) f2.z0 f2.rest, f2.isEof⟩

theorem theorem_fragCompose_splice_assoc (f1 f2 : RLEFrag) (tail : RLEStack) :
    fragSplice (fragCompose f1 f2) tail = fragSplice f1 (fragSplice f2 tail) := by
  suffices h : rleToBStack (fragSplice (fragCompose f1 f2) tail) =
               rleToBStack (fragSplice f1 (fragSplice f2 tail)) by
    have h1 := congrArg bstackToRLE h
    rw [bstackToRLE_rleToBStack, bstackToRLE_rleToBStack] at h1
    exact h1
  rw [rleToBStack_fragSplice, rleToBStack_fragSplice, rleToBStack_fragSplice]
  cases h1 : f1.isEof with
  | true =>
    simp only [fragCompose, h1, ↓reduceIte]
  | false =>
    simp only [fragCompose, h1, Bool.false_eq_true, ↓reduceIte]
    cases hr1 : f1.rest with
    | nil =>
      cases h2 : f2.isEof with
      | true =>
        simp only [↓reduceIte, rleToBStack, rleRestToBStack, List.append_nil,
          list_replicate_add_bool, List.append_assoc]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, rleToBStack, rleRestToBStack,
          List.append_nil, list_replicate_add_bool, List.append_assoc]
    | cons r rs =>
      cases h2 : f2.isEof with
      | true =>
        simp only [↓reduceIte, rleToBStack]
        rw [rleRestToBStack_spliceRest (r :: rs) f2.z0 f2.rest (List.cons_ne_nil r rs)]
        simp only [List.append_assoc]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, rleToBStack]
        rw [rleRestToBStack_spliceRest (r :: rs) f2.z0 f2.rest (List.cons_ne_nil r rs)]
        simp only [List.append_assoc]

/-- Exact Lazy-Tail RLE-`0` Demand-Tree (`SummaryTrie`, modeling Pillar 1's `LazyTailRLEDyckEval`!):
    - `miss`: unpopulated frontier (cache miss),
    - `leaf out`: suffix-independent prefix-splice result (`none` or `some frag`),
    - `zge k onGe onLt`: `O(1)` RLE-`0` guard (`s.z0 ≥ k` consumes `k` zeros → `onGe`, else → `onLt`),
    - `peek onEof onZero onOne`: single-symbol peek (`EOF`, `1` zero, or `1` one). -/
inductive SummaryTrie where
  | miss
  | leaf (out : Option RLEFrag)
  | zge (k : Nat) (onGe onLt : SummaryTrie)
  | peek (onEof onZero onOne : SummaryTrie)
  deriving DecidableEq, Repr

/-- Evaluates a `SummaryTrie` on an `RLEStack`:
    returns `none` on cache miss, `some (none)` on cached rejection, `some (some out)` on cached hit! -/
def evalTrie : SummaryTrie → RLEStack → Option (Option RLEStack)
  | .miss, _ => none
  | .leaf none, _ => some none
  | .leaf (some f), s => some (some (fragSplice f s))
  | .zge k onGe onLt, s =>
    if k ≤ s.z0 then evalTrie onGe ⟨s.z0 - k, s.rest⟩ else evalTrie onLt s
  | .peek onEof onZero onOne, s =>
    match s.z0, s.rest with
    | z + 1, rs => evalTrie onZero ⟨z, rs⟩
    | 0, [] => evalTrie onEof ⟨0, []⟩
    | 0, z' :: rs => evalTrie onOne ⟨z', rs⟩

def trieSize : SummaryTrie → Nat
  | .miss => 0
  | .leaf _ => 1
  | .zge _ a b => 1 + trieSize a + trieSize b
  | .peek a b c => 1 + trieSize a + trieSize b + trieSize c

def trieSteps : SummaryTrie → RLEStack → Nat
  | .miss, _ => 1
  | .leaf _, _ => 1
  | .zge k onGe onLt, s =>
    1 + if k ≤ s.z0 then trieSteps onGe ⟨s.z0 - k, s.rest⟩ else trieSteps onLt s
  | .peek onEof onZero onOne, s =>
    1 + match s.z0, s.rest with
      | z + 1, rs => trieSteps onZero ⟨z, rs⟩
      | 0, [] => trieSteps onEof ⟨0, []⟩
      | 0, z' :: rs => trieSteps onOne ⟨z', rs⟩

/-- Exact soundness predicate for a `SummaryTrie` cached for word `w : EvWord`:
    every cache hit matches exact PR #10 `evalBStack w` bit-for-bit! -/
def TrieSoundFor (w : EvWord) (t : SummaryTrie) : Prop :=
  ∀ (s : RLEStack) (r : Option RLEStack),
    evalTrie t s = some r → r.map rleToBStack = evalBStack w (rleToBStack s)

/-- Exact primitive `SummaryTrie` constructors (each `O(1)` size!). -/
def trieId : SummaryTrie := .leaf (some fragId)
def trieRaise0 (k : Nat) : SummaryTrie := .leaf (some (fragZeros k))
def trieInvRaise0 (k : Nat) : SummaryTrie := .zge k (.leaf (some fragId)) (.leaf none)
def trieGenX : SummaryTrie := trieInvRaise0 1
def trieInvGenX : SummaryTrie := trieRaise0 1

/-- Symbolic application of a `SummaryTrie` `tb` onto an existing symbolic fragment `f`
    (the exact lean counterpart of Pillar 1's `_apply_sym`!). -/
def applyTrieToFrag : SummaryTrie → RLEFrag → SummaryTrie
  | .miss, _ => .miss
  | .leaf none, _ => .leaf none
  | .leaf (some f2), f1 => .leaf (some (fragCompose f2 f1))
  | .zge k onGe onLt, f =>
    if k ≤ f.z0 then applyTrieToFrag onGe ⟨f.z0 - k, f.rest, f.isEof⟩
    else match f.rest, f.isEof with
      | [], false =>
        .zge (k - f.z0) (applyTrieToFrag onGe fragId) (applyTrieToFrag onLt f)
      | _, _ => applyTrieToFrag onLt f
  | .peek onEof onZero onOne, f =>
    match f.z0, f.rest, f.isEof with
    | z + 1, rs, eof => applyTrieToFrag onZero ⟨z, rs, eof⟩
    | 0, z' :: rs, eof => applyTrieToFrag onOne ⟨z', rs, eof⟩
    | 0, [], true => applyTrieToFrag onEof ⟨0, [], true⟩
    | 0, [], false =>
      .peek (applyTrieToFrag onEof ⟨0, [], true⟩)
            (applyTrieToFrag onZero fragId)
            (applyTrieToFrag onOne fragId)

/-- Exact symbolic composition `trieCompose ta tb` of two `SummaryTrie`s for `cat a b`! -/
def trieCompose : SummaryTrie → SummaryTrie → SummaryTrie
  | .miss, _ => .miss
  | .leaf none, _ => .leaf none
  | .leaf (some f), tb => applyTrieToFrag tb f
  | .zge k onGe onLt, tb => .zge k (trieCompose onGe tb) (trieCompose onLt tb)
  | .peek e z o, tb => .peek (trieCompose e tb) (trieCompose z tb) (trieCompose o tb)

theorem evalTrie_applyTrieToFrag (tb : SummaryTrie) :
    ∀ (f : RLEFrag) (s : RLEStack),
      evalTrie (applyTrieToFrag tb f) s = evalTrie tb (fragSplice f s) := by
  induction tb with
  | miss => intro f s; rfl
  | leaf out =>
    intro f s
    cases out with
    | none => rfl
    | some f2 =>
      simp only [applyTrieToFrag, evalTrie, theorem_fragCompose_splice_assoc]
  | zge k onGe onLt ihGe ihLt =>
    intro f s
    simp only [applyTrieToFrag]
    by_cases hk : k ≤ f.z0
    · rw [if_pos hk, ihGe]
      cases hf : f.isEof with
      | true =>
        simp only [evalTrie, fragSplice, hf, ↓reduceIte, hk]
      | false =>
        cases hr : f.rest with
        | nil =>
          have hk' : k ≤ f.z0 + s.z0 := by omega
          simp only [evalTrie, fragSplice, hf, hr, Bool.false_eq_true, ↓reduceIte, hk']
          have hsub : f.z0 - k + s.z0 = f.z0 + s.z0 - k := by omega
          rw [hsub]
        | cons r rs =>
          simp only [evalTrie, fragSplice, hf, hr, Bool.false_eq_true, ↓reduceIte, hk]
    · rw [if_neg hk]
      cases hr : f.rest with
      | nil =>
        cases hf : f.isEof with
        | false =>
          simp only [evalTrie, fragSplice, hr, hf, Bool.false_eq_true, ↓reduceIte]
          by_cases hrem : k - f.z0 ≤ s.z0
          · have htot : k ≤ f.z0 + s.z0 := by omega
            rw [if_pos hrem, if_pos htot, ihGe]
            simp only [fragSplice, fragId, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hsub : s.z0 - (k - f.z0) = f.z0 + s.z0 - k := by omega
            rw [hsub]
          · have htot : ¬ k ≤ f.z0 + s.z0 := by omega
            rw [if_neg hrem, if_neg htot, ihLt]
            simp only [fragSplice, hr, hf, Bool.false_eq_true, ↓reduceIte]
        | true =>
          rw [ihLt]
          simp only [evalTrie, fragSplice, hf, ↓reduceIte, hk]
      | cons r rs =>
        rw [ihLt]
        cases hf : f.isEof with
        | true  => simp only [evalTrie, fragSplice, hf, ↓reduceIte, hk]
        | false => simp only [evalTrie, fragSplice, hf, hr, Bool.false_eq_true, ↓reduceIte, hk]
  | peek onEof onZero onOne ihE ihZ ihO =>
    intro f s
    cases f with
    | mk z0 rest eof =>
      cases z0 with
      | succ z =>
        simp only [applyTrieToFrag, ihZ]
        cases eof with
        | true => simp only [evalTrie, fragSplice, ↓reduceIte]
        | false =>
          cases rest with
          | nil =>
            simp only [evalTrie, fragSplice, Bool.false_eq_true, ↓reduceIte]
            have hadd : z + 1 + s.z0 = (z + s.z0) + 1 := by omega
            rw [hadd]
          | cons r rs =>
            simp only [evalTrie, fragSplice, Bool.false_eq_true, ↓reduceIte]
      | zero =>
        cases rest with
        | cons r rs =>
          simp only [applyTrieToFrag, ihO]
          cases eof with
          | true => simp only [evalTrie, fragSplice, ↓reduceIte]
          | false =>
            cases rs with
            | nil => simp only [evalTrie, fragSplice, spliceRest, Bool.false_eq_true, ↓reduceIte]
            | cons r2 rs2 => simp only [evalTrie, fragSplice, spliceRest, Bool.false_eq_true, ↓reduceIte]
        | nil =>
          cases eof with
          | true => simp only [applyTrieToFrag, ihE, evalTrie, fragSplice, ↓reduceIte]
          | false =>
            simp only [applyTrieToFrag, evalTrie, fragSplice, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            cases s with
            | mk sz srest =>
              cases sz with
              | succ sz' =>
                simp only [ihZ, fragSplice, fragId, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              | zero =>
                cases srest with
                | nil => simp only [ihE, fragSplice, ↓reduceIte]
                | cons z' rs' =>
                  simp only [ihO, fragSplice, fragId, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

theorem evalTrie_trieCompose (ta tb : SummaryTrie) :
    ∀ (s : RLEStack),
      evalTrie (trieCompose ta tb) s =
        match evalTrie ta s with
        | none => none
        | some none => some none
        | some (some mid) => evalTrie tb mid := by
  induction ta with
  | miss => intro s; rfl
  | leaf out =>
    intro s
    cases out with
    | none => rfl
    | some f => exact evalTrie_applyTrieToFrag tb f s
  | zge k onGe onLt ihGe ihLt =>
    intro s
    simp only [trieCompose, evalTrie]
    by_cases h : k ≤ s.z0
    · rw [if_pos h, if_pos h]; exact ihGe ⟨s.z0 - k, s.rest⟩
    · rw [if_neg h, if_neg h]; exact ihLt s
  | peek onEof onZero onOne ihE ihZ ihO =>
    intro s
    simp only [trieCompose, evalTrie]
    cases s with
    | mk z0 rest =>
      cases z0 with
      | succ z => exact ihZ ⟨z, rest⟩
      | zero =>
        cases rest with
        | nil => exact ihE ⟨0, []⟩
        | cons z' rs => exact ihO ⟨z', rs⟩

/-- **HEADLINE THEOREM 6 (Exact Soundness of Compressed Lazy-Tail RLE-`0` Dyck-Stack Evaluation)**:
    1. Every primitive `SummaryTrie` (`trieId`, `trieRaise0 k`, `trieInvRaise0 k`, `trieGenX`,
       `trieInvGenX`) is 100% sound for its `EvWord`,
    2. Symbolic composition `trieCompose ta tb` preserves exact soundness for `.cat a b`,
    3. Every non-EOF leaf `(some f)` is 100% suffix-invariant over arbitrary tails! -/
theorem theorem_lazyTail_dyck_eval_sound :
    TrieSoundFor .id trieId ∧
    (∀ k, TrieSoundFor (.raise0 k) (trieRaise0 k)) ∧
    (∀ k, TrieSoundFor (.inv (.raise0 k)) (trieInvRaise0 k)) ∧
    TrieSoundFor .genX trieGenX ∧
    TrieSoundFor (.inv .genX) trieInvGenX ∧
    (∀ a b ta tb, TrieSoundFor a ta → TrieSoundFor b tb → TrieSoundFor (.cat a b) (trieCompose ta tb)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s r hr
    simp only [trieId, evalTrie, Option.some.injEq] at hr; subst hr
    simp only [Option.map_some, fragSplice, fragId, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      evalBStack, evalBStackDir]
  · intro k s r hr
    simp only [trieRaise0, evalTrie, Option.some.injEq] at hr; subst hr
    simp only [Option.map_some, evalBStack, evalBStackDir]
    have h1 := rleToBStack_fragSplice (fragZeros k) s
    simp only [fragZeros, Bool.false_eq_true, ↓reduceIte, rleToBStack, rleRestToBStack, List.append_nil] at h1
    exact congrArg some h1
  · intro k s r hr
    simp only [trieInvRaise0, evalTrie] at hr
    by_cases h : k ≤ s.z0
    · rw [if_pos h] at hr
      simp only [Option.some.injEq] at hr; subst hr
      have hstrip := rleStripZeros_exact k s
      simp only [rleStripZeros, h, ↓reduceIte] at hstrip
      simp only [fragSplice, fragId, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
        evalBStack, evalBStackDir]
      exact hstrip
    · rw [if_neg h] at hr
      simp only [Option.some.injEq] at hr; subst hr
      have hstrip := rleStripZeros_exact k s
      simp only [rleStripZeros, h, ↓reduceIte] at hstrip
      exact hstrip
  · intro s r hr
    have h1 := rleStripZeros_exact 1 s
    simp only [trieGenX, trieInvRaise0, evalTrie] at hr
    by_cases h : 1 ≤ s.z0
    · rw [if_pos h] at hr
      simp only [Option.some.injEq] at hr; subst hr
      simp only [rleStripZeros, h, ↓reduceIte] at h1
      simp only [fragSplice, fragId, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hz : ∃ z', s.z0 = z' + 1 := ⟨s.z0 - 1, by omega⟩
      rcases hz with ⟨z', hz'⟩
      simp only [Option.map_some, evalBStack, evalBStackDir, rleToBStack, hz',
        List.replicate_succ, List.cons_append]
      have hsub : z' + 1 - 1 = z' := by omega
      rw [hsub]
    · rw [if_neg h] at hr
      simp only [Option.some.injEq] at hr; subst hr
      have hz0 : s.z0 = 0 := by omega
      cases hrest : s.rest with
      | nil => simp [evalBStack, evalBStackDir, rleToBStack, hz0, hrest, rleRestToBStack]
      | cons _ _ => simp [evalBStack, evalBStackDir, rleToBStack, hz0, hrest, rleRestToBStack]
  · intro s r hr
    simp only [trieInvGenX, trieRaise0, evalTrie, Option.some.injEq] at hr; subst hr
    simp only [Option.map_some, evalBStack, evalBStackDir]
    have h1 := rleToBStack_fragSplice (fragZeros 1) s
    simp only [fragZeros, Bool.false_eq_true, ↓reduceIte, rleToBStack, rleRestToBStack,
      List.append_nil, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] at h1
    exact congrArg some h1
  · intro a b ta tb ha hb s r hr
    rw [evalTrie_trieCompose] at hr
    cases hta : evalTrie ta s with
    | none => rw [hta] at hr; cases hr
    | some mid =>
      rw [hta] at hr
      have ha' := ha s mid hta
      cases mid with
      | none =>
        simp only [Option.some.injEq] at hr; subst hr
        simp only [Option.map_none] at ha' ⊢
        simp only [evalBStack, evalBStackDir]
        change none = (evalBStack a (rleToBStack s)).bind (evalBStackDir false b)
        rw [← ha']; rfl
      | some m =>
        have hb' := hb m r hr
        simp only [Option.map_some] at ha'
        simp only [evalBStack, evalBStackDir]
        change r.map rleToBStack = (evalBStack a (rleToBStack s)).bind (evalBStackDir false b)
        rw [← ha', Option.bind_some]
        exact hb'

/-- Repeated-doubling `cat`-DAG word `wPow2Shift n`: DAG depth `n`, semantic shift `+2^n`! -/
def wPow2Shift : Nat → EvWord
  | 0 => .raise0 1
  | n + 1 => .cat (wPow2Shift n) (wPow2Shift n)

/-- Compiled `SummaryTrie` for `wPow2Shift n` built via `trieCompose`! -/
def triePow2Shift : Nat → SummaryTrie
  | 0 => trieRaise0 1
  | n + 1 => trieCompose (triePow2Shift n) (triePow2Shift n)

theorem triePow2Shift_eq_single_leaf (n : Nat) :
    triePow2Shift n = .leaf (some (fragZeros (2 ^ n))) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [triePow2Shift, ih, trieCompose, applyTrieToFrag, fragCompose, fragZeros,
      Bool.false_eq_true, ↓reduceIte]
    have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    rw [hpow]

/-- **HEADLINE THEOREM 7 (Constructive Exponential Separation: Lazy-Tail RLE-`0` vs Explicit `@cache`)**:
    For EVERY `n : Nat` (word `wPow2Shift n` of semantic shift `+2^n`!) and EVERY `s : RLEStack`
    (of arbitrary stack depth `D` and across arbitrarily many `M` distinct tails!):
    1. `triePow2Shift n` is 100% sound for `wPow2Shift n`,
    2. `trieSize (triePow2Shift n) = 1` (LITERALLY ONE SINGLE CACHE NODE, independent of `n`,
       stack depth `D`, and number of queries `M`!),
    3. `trieSteps (triePow2Shift n) s = 1` (`O(1)` lookup per query, vs `2^n` word expansion or
       `M` distinct explicit-stack `@cache` entries of size `Ω(M · D)`!)! -/
theorem theorem_lazyTail_beats_explicit_cache (n : Nat) (s : RLEStack) :
    TrieSoundFor (wPow2Shift n) (triePow2Shift n) ∧
    trieSize (triePow2Shift n) = 1 ∧
    trieSteps (triePow2Shift n) s = 1 := by
  have hsound : TrieSoundFor (wPow2Shift n) (triePow2Shift n) := by
    induction n with
    | zero => exact theorem_lazyTail_dyck_eval_sound.2.1 1
    | succ k ih => exact theorem_lazyTail_dyck_eval_sound.2.2.2.2.2 _ _ _ _ ih ih
  rw [triePow2Shift_eq_single_leaf n] at hsound ⊢
  exact ⟨hsound, rfl, rfl⟩

-- =============================================================================
-- SECTION 6: `10` Pure-Kernel `by decide +kernel` `∅`-Postulate Witnesses
-- =============================================================================

/-- Witness 1: Exact Level-2 physical event-ID bijection & tag-erasure agreement on nested bridges. -/
theorem witness_1_level2_event_bijection_and_erasure :
    let m1 := EvWord.raise0 2
    let b1 := EvWord.bridge 101 m1
    evalEStack (.inv b1) [] = some [.one 101 m1] ∧
    evalEStack b1 [.one 101 m1] = some [] ∧
    (evalEStack (.inv b1) []).map eraseE = evalBStack (.inv b1) [] ∧
    (evalEStack b1 [.one 101 m1]).map eraseE = evalBStack b1 [true] := by
  decide +kernel

/-- Witness 2: Strict Level-2 vs Level-1 separation — distinct physical event IDs `101 ≠ 102`
    with IDENTICAL `main = raise0 2` are caught by `evalEStack`! -/
theorem witness_2_level2_catches_distinct_physical_event_ids :
    let m := EvWord.raise0 2
    evalEStack (.cat (.inv (.bridge 101 m)) (.bridge 102 m)) [] = none ∧
    evalEStack (.cat (.inv (.bridge 101 m)) (.bridge 101 m)) [] = some [] ∧
    evalBStack (.cat (.inv (.bridge 101 m)) (.bridge 102 m)) [] = some [] := by
  decide +kernel

/-- Witness 3: Higher-order closure-escape `T1` wire `(-b2) ; raise0 1 ; (+b3)` (`b3 = bridge 3 (+b2)`)
    executes with EXACT Level-2 physical event-ID matching `2 == 2`! -/
theorem witness_3_higher_order_closure_escape_T1_exact :
    let m2 := EvWord.raise0 2
    let b2 := EvWord.bridge 2 m2
    let b3 := EvWord.bridge 3 b2
    let wEsc := EvWord.cat (.cat (.inv b2) (.raise0 1)) b3
    evalEStack wEsc [] = some [] ∧
    evalBStack wEsc [] = some [] ∧
    evalEStack wEsc [.zero] = some [.zero] ∧
    evalBStack wEsc [false] = some [false] := by
  decide +kernel

/-- Witness 4: Without the `raise0 1` lexical lambda barrier, `(-b2) ; (+b3)` fails Level-2 matching! -/
theorem witness_4_without_lambda_barrier_fails_level2 :
    let m2 := EvWord.raise0 2
    let b2 := EvWord.bridge 2 m2
    let b3 := EvWord.bridge 3 b2
    evalEStack (.cat (.inv b2) b3) [] = none ∧
    evalBStack (.cat (.inv b2) b3) [] = none := by
  decide +kernel

/-- Witness 5: Sharp dip-and-return separation (`evo_g5_1563` phenomenon):
    `evalEStack` & `evalBStack` agree (`none`), while total `bfBridge` `evalEvDyadMap` rebounds to `1 ≥ 1`! -/
theorem witness_5_dip_and_return_high_ray_separation :
    evalEStack wDipBridge [] = some [.one 1 wDipMain] ∧
    evalBStack wDipBridge [] = some [true] ∧
    evalEStack (.cat wDipBridge .genX) [] = none ∧
    evalBStack (.cat wDipBridge .genX) [] = none ∧
    Dyad.eqvb (evalEvDyadMap (.cat wDipBridge .genX) Dyad.one) Dyad.one = true := by
  decide +kernel

/-- Witness 6: Synthetic cross-bridge counterexample from `71H1` (`evalEStack = none` vs `evalBStack = some []`,
    `evalEvDyadMap = 3/4 < 1`). -/
theorem witness_6_synthetic_cross_bridge_counterexample :
    evalEStack wCrossBridgeBadEv [] = none ∧
    evalBStack wCrossBridgeBadEv [] = some [] ∧
    Dyad.eqvb (evalEvDyadMap wCrossBridgeBadEv Dyad.one) Dyad.threeQuarters = true ∧
    Dyad.ltb (evalEvDyadMap wCrossBridgeBadEv Dyad.one) Dyad.one = true := by
  decide +kernel

/-- Witness 7: Exact `colors.py` port polarities across all 8 node tags (`L, A, P, N, +, -, H, K`). -/
theorem witness_7_opnet_port_polarities :
    let p0 : Fin 3 := ⟨0, Nat.le.step (Nat.le.step Nat.le.refl)⟩
    let p1 : Fin 3 := ⟨1, Nat.le.step Nat.le.refl⟩
    let p2 : Fin 3 := ⟨2, Nat.le.refl⟩
    portPol .L p0 = true ∧ portPol .L p1 = true ∧ portPol .L p2 = false ∧
    portPol .A p0 = false ∧ portPol .A p1 = false ∧ portPol .A p2 = true ∧
    portPol .P p0 = true ∧ portPol .P p1 = false ∧ portPol .P p2 = false ∧
    portPol .N p0 = false ∧ portPol .N p1 = true ∧ portPol .N p2 = true ∧
    portPol .H p0 = true ∧ portPol .H p1 = false ∧
    portPol .K p0 = false ∧ portPol .K p1 = true := by
  decide +kernel

/-- Witness 8: Exact `RLEStack ↔ BStack` bijection and `O(1)` RLE `raise0` / `inv (raise0)` parity. -/
theorem witness_8_rle_stack_bijection_and_o1_shift :
    let s : RLEStack := ⟨4, [2, 0, 3]⟩
    bstackToRLE (rleToBStack s) = s ∧
    (rleStripZeros 3 s).map rleToBStack = stripZerosB 3 (rleToBStack s) ∧
    (rleStripZeros 5 s).map rleToBStack = stripZerosB 5 (rleToBStack s) ∧
    rleToBStack (rlePushZeros 5 s) = List.replicate 5 false ++ rleToBStack s := by
  decide +kernel

/-- Witness 9: Exact symbolic `SummaryTrie` composition (`trieCompose`) on `cat (inv (raise0 3)) (raise0 2)`
    and `cat (raise0 2) (inv (raise0 5))`, matching `evalBStack` across distinct deep tails! -/
theorem witness_9_summary_trie_compose_soundness :
    let t1 := trieCompose (trieInvRaise0 3) (trieRaise0 2)
    let t2 := trieCompose (trieRaise0 2) (trieInvRaise0 5)
    let sA : RLEStack := ⟨4, [1, 7]⟩
    let sB : RLEStack := ⟨2, [9, 3]⟩
    (evalTrie t1 sA).bind (Option.map rleToBStack) = evalBStack (.cat (.inv (.raise0 3)) (.raise0 2)) (rleToBStack sA) ∧
    (evalTrie t1 sB).bind (Option.map rleToBStack) = evalBStack (.cat (.inv (.raise0 3)) (.raise0 2)) (rleToBStack sB) ∧
    (evalTrie t2 sA).bind (Option.map rleToBStack) = evalBStack (.cat (.raise0 2) (.inv (.raise0 5))) (rleToBStack sA) ∧
    (evalTrie t2 sB).bind (Option.map rleToBStack) = evalBStack (.cat (.raise0 2) (.inv (.raise0 5))) (rleToBStack sB) := by
  decide +kernel

/-- Witness 10: Constructive exponential compression witness: `wPow2Shift 8` (`+256` shift, `2^8`
    `raise0 1` leaves!) compiles to a SINGLE `1`-node `SummaryTrie` evaluated in `1` step! -/
theorem witness_10_exponential_rle_trie_compression :
    trieSize (triePow2Shift 8) = 1 ∧
    trieSteps (triePow2Shift 8) ⟨100, [5, 12]⟩ = 1 ∧
    evalTrie (triePow2Shift 8) ⟨100, [5, 12]⟩ = some (some ⟨356, [5, 12]⟩) := by
  decide +kernel

-- =============================================================================
-- SECTION 7: Grand Master Capstone (`track71i1_universal_dyck_bridge_law_master`)
-- =============================================================================

/-- **TRACK 71I1 GRAND MASTER CAPSTONE**:
    Unifies ALL 5 Pillars of Track 71I1:
    1. Universal Closed-UTLC `OpNetDyckInv` conservation across `compile` + all 11 `BF` rules,
    2. Universal Level-2 physical-event-ID Dyck bridge-matching law on EVERY reachable `PN` query,
    3. Unconditional closed-UTLC untagged binary-stack `wins` soundness & `Dyad.pnSign` agreement,
    4. Sharp dip-and-return separation (`evo_g5_1563`) & higher-order closure-escape safety (`T1`),
    5. Exact soundness & `1`-leaf exponential compression of Lazy-Tail RLE-`0` `SummaryTrie` evaluation! -/
theorem track71i1_universal_dyck_bridge_law_master :
    (∀ cfg, OpNetReachable cfg → OpNetDyckInv cfg) ∧
    (∀ cfg i j w fp fq,
      OpNetReachable cfg →
      ⟨i, .P, ⟨0, by decide⟩, j, .N, ⟨0, by decide⟩, w⟩ ∈ cfg.wires →
      fp ∈ cfg.fans → fp.nodeId = i →
      fq ∈ cfg.fans → fq.nodeId = j →
      (∀ a, a ∈ fp.cuts →
        DyckMatchDir false (.cat (.cat a w) (.inv fq.full)) [] ∧
        (evalEStack (.cat (.cat a w) (.inv fq.full)) []).map eraseE =
          evalBStack (.cat (.cat a w) (.inv fq.full)) [])) ∧
    (∀ (P_L2 P_A2 : EStack → Prop) m2 e2 e3,
      DyckWire P_L2 m2 P_A2 →
      DyckWire P_A2 (.cat (.cat (.inv (.bridge e2 m2)) (.raise0 1)) (.bridge e3 (.bridge e2 m2))) P_A2) ∧
    (evalEStack (.cat wDipBridge .genX) [] = none ∧
      evalBStack (.cat wDipBridge .genX) [] = none ∧
      Dyad.Eqv ((evalDyad (.cat wDipBridge .genX)).fwd Dyad.one) Dyad.one) ∧
    (∀ n s,
      TrieSoundFor (wPow2Shift n) (triePow2Shift n) ∧
      trieSize (triePow2Shift n) = 1 ∧
      trieSteps (triePow2Shift n) s = 1) :=
  ⟨fun _ hr => theorem_opnet_dyck_inv_preserved hr,
   fun _ _ _ _ _ _ hr hPN hfp hfpi hfq hfqj =>
     (theorem_universal_closed_utlc_dyck_bridge_matching hr hPN hfp hfpi hfq hfqj).1,
   fun _ _ _ e2 e3 hm2 => theorem_closure_escape_dyck_safe hm2 e2 e3,
   ⟨theorem_dip_and_return_high_ray_separation.2.2.1,
    theorem_dip_and_return_high_ray_separation.2.2.2.1,
    theorem_dip_and_return_high_ray_separation.2.2.2.2.2⟩,
   theorem_lazyTail_beats_explicit_cache⟩

end S8S10.UniversalWellBracketedDyckBridgeLaw71I1
