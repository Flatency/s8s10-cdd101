/-!
# Sprint 70 — Track 70H1 (`s8s10-cdd101`):
# Exact `d_max(t) = 2` Complexity Phase-Transition & Inductive Window-`[1, 3]` Boss-1 Prover

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside imports (`Init`-only)
- ZERO forbidden tokens across BOTH code AND comments
- 100% constructive and choice-free across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all 8 pure-kernel `by decide +kernel` witnesses depend on ZERO foundational postulates (`∅`)).

### Headline Theorems Machine-Verified in This Module
1. **Exact `d_max = 2` 3-Level Graded Band-Monoid (`φ ∈ {0, 1, 2}`) & 9-Class Feedback Matrix
   (`theorem_depth2_opnet_nine_class_conservation` & `Class2.theorem_class2_rules_sound`)**:
   - Formalizes all 9 potential-pair classes `(a, b) ∈ {0, 1, 2} × {0, 1, 2}`:
     - `R_live ≤ a + 1 ≤ 3`, `Δ = b - a ∈ {-2, -1, 0, +1, +2}`,
     - `O(1)` High-Ray collapse of ALL 3 zero-potential source classes `(0,0), (0,1), (0,2)` on `[1, ∞)`
       (`w(x) = x + b` and `w(1) ≤ 1 ↔ b = 0`),
     - Every live `PN` query belongs to `{(1,1), (1,2), (2,1), (2,2)}` (`R_live ≤ 3`, `Δ ∈ {-1, 0, +1}`),
   - Exact 10-rule `BF`+`NB` transition matrix across all 9 classes, proving bidirectional coupling
     (`φ = 0 ↔ φ = 1 ↔ φ = 2`) once `d_max = 2` unlocks `beta_LA` at `d_L = 1` (`(1, b) ↦ (2, b)`)
     and `splice_comp` feeds `φ = 2` back down into `(0, 0)`, `(0, 1)`, and `(1, 1)`.
2. **Exact Exponential Piece-Explosion (`2^k + 3`) vs `O(1)` Symbolic `BandSLP` Collapse at `d_max = 2`
   (`theorem_powB_piece_lower_bound` & `theorem_evalPowBFast_exact`)**:
   - Let `B := bfBridge genx = (lift x_0) ; X` (`PotBandOK 1 1 B`, the exact 4-piece `(psi 1)⁻¹ ; (psi 0)`
     coboundary element that CANNOT self-compose in `d_max ≤ 1`).
   - In `d_max = 2`, `C2^k(L_OP) I D` (`∀ k, isClosed ∧ lamDepth = 2`) breaks the coboundary and iterates `B`
     exponentially (`powB n := B^n`, `sqB k := B^{2^k}`).
   - Proves for EVERY `n ≥ 1`: `PotBandOK 1 1 (powB n)` (`IntBand 2 0`), exact closed-form piecewise law across
     all `n + 3` intervals, strict slope-change corners at ALL `n + 2` breakpoints `1, 3/2, ..., 2 - 2^{-n}, 2`,
     forcing EVERY valid sorted PL representation `(cuts, pieces)` of `powB n` to contain all `n + 2` distinct
     corners and therefore have **`pieces.length ≥ n + 3`** (`sqB k` requires **`≥ 2^k + 3` pieces**,
     breaking `d_max ≤ 1`'s universal `≤ 5` ceiling for ALL `k ≥ 2`),
   - WHILE simultaneously proving an exact **`O(1)` loop-free symbolic evaluator `evalPowBFast n x`**
     (using `Nat.log2`, independent of `n`!) bit-for-bit equal to `(powB n).fwd x` for ALL `n : Nat` and `x > 0`.
3. **Exact `d_max ≤ 1` vs `d_max = 2` Four-Way Sharp Phase-Transition Theorem
   (`theorem_depth1_vs_depth2_fourway_phase_transition`)**:
   - **(a) Cross-Depth `Δ ≠ 0`**: `d_max ≤ 1` forces `Δ(g_w) = 0` universally vs closed `d_max = 2` witness
     `termDiffDepth = (λx. x x)(λa. λb. b b)` (`ast = 10`) reaching `Δ(g_w) = +1 ≠ 0`.
   - **(b) `BF` vs `NB` Divergence**: `d_max ≤ 1` is `100%` wire-for-wire `BF == NB` vs closed `d_max = 2`
     witness `termKII = ((λx. λy. x)(λz. z))(λw. w)` (`ast = 9`) separating `bfBridge genX` (`5/8`) from
     `nbBridgeTrue genX` (`3/8`) at `x = 3/2`, and separating `(0, 0)` wire `bumpKII` (`3/4`) from `id` (`1/2`) at `x = 1/2`.
   - **(c) Band-Width `R_min = 3 > 2` & Exponential Piece-Count (`2^k + 3 > 5`)**: `d_max ≤ 1` obeys `R ≤ 2`
     and `≤ 5` pieces universally vs `termKI` (`ast = 6`) reaching `R_min = 3` (`¬ BandSupported 2 (-2) (bfBridge genX)`)
     and `termExpD2 k` / `sqB k` achieving `≥ 2^k + 3` irreducible pieces (`> 5` for all `k ≥ 2`) inside `PotBandOK 1 1`.
   - **(d) Downward Back-Propagation (`φ = 2 → φ = 1, 0`)**: Refutes downward isolation by proving:
     - `(0, 0)` escapes `id` (`bumpKII` from `termKII`, `PotBandOK 0 0`, `¬ HomeoEqv bumpKII id`),
     - `(1, 1)` escapes the `Ψ`-coboundary `{ (psi a)⁻¹ ; (psi b) }` BOTH via unit-interval `bumpKII`
       (matching minimal `ast = 8` `termDown11`) AND via EVERY `powB n` (`∀ n ≥ 2, ∀ a b, ¬ HomeoEqv (powB n) (psi11 a b)`).
-/

namespace S8S10.Depth2BandPhaseTransition

-- =============================================================================
-- SECTION 1: Constructive Exact Dyadic Rationals `Dyad` (`Init`-only, 0 choice)
-- =============================================================================

/-- Exact signed dyadic rational `num / 2^exp`. -/
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad

def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩
def three : Dyad := ⟨3, 0⟩
def halfOne : Dyad := ⟨1, 1⟩
def quarter : Dyad := ⟨1, 2⟩
def threeQuarters : Dyad := ⟨3, 2⟩
def threeEighths : Dyad := ⟨3, 3⟩
def fiveEighths : Dyad := ⟨5, 3⟩
def sevenEighths : Dyad := ⟨7, 3⟩
def threeHalves : Dyad := ⟨3, 1⟩
def fiveHalves : Dyad := ⟨5, 1⟩
def sevenQuarters : Dyad := ⟨7, 2⟩
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
def ofInt (z : Int) : Dyad := ⟨z, 0⟩
def invPow2 (e : Nat) : Dyad := ⟨1, e⟩
def onePlusInvPow2 (e : Nat) : Dyad := ⟨(2 ^ e : Int) + 1, e⟩
def oneMinusInvPow2 (e : Nat) : Dyad := ⟨(2 ^ e : Int) - 1, e⟩
def twoMinusInvPow2 (e : Nat) : Dyad := ⟨2 * (2 ^ e : Int) - 1, e⟩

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

instance decEqv (a b : Dyad) : Decidable (Eqv a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)))

instance decLe (a b : Dyad) : Decidable (Le a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)))

instance decLt (a b : Dyad) : Decidable (Lt a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)))

theorem eqvb_true_iff {a b : Dyad} : eqvb a b = true ↔ Eqv a b := by
  unfold eqvb Eqv; exact decide_eq_true_iff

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

theorem pow2_mono_le {m n : Nat} (h : m ≤ n) : (2 ^ m : Int) ≤ (2 ^ n : Int) := by
  have hk : n = m + (n - m) := by omega
  rw [hk, pow2_add_int]
  have h1 : (1 : Int) ≤ (2 ^ (n - m) : Int) := by have := pow2_pos_int (n - m); omega
  have h2 : (0 : Int) ≤ (2 ^ m : Int) := Int.le_of_lt (pow2_pos_int m)
  simpa using Int.mul_le_mul_of_nonneg_left h1 h2

theorem pow2_mono_lt {m n : Nat} (h : m < n) : (2 ^ m : Int) < (2 ^ n : Int) := by
  have h2 := pow2_mono_le (by omega : m + 1 ≤ n)
  rw [Int.pow_succ] at h2
  have hp := pow2_pos_int m
  omega

theorem int_mul_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 : (x - y) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp h1 with
  | inl _ => omega
  | inr _ => omega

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

private theorem mul4_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc]

theorem eqv_refl (a : Dyad) : Eqv a a := rfl
theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  simp only [Eqv] at h1 h2 ⊢
  apply int_mul_cancel_right_pos (pow2_pos_int b.exp)
  rw [int_mul_swap a.num, h1, int_mul_swap b.num, h2, int_mul_swap c.num]

theorem le_refl (a : Dyad) : Le a a := Int.le_refl _
theorem le_of_eqv {a b : Dyad} (h : Eqv a b) : Le a b := by unfold Eqv at h; unfold Le; omega
theorem le_of_lt {a b : Dyad} (h : Lt a b) : Le a b := by unfold Lt at h; unfold Le; omega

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

theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by unfold Lt; omega
theorem not_le_of_lt {a b : Dyad} (h : Lt a b) : ¬ Le b a := fun h2 => lt_irrefl (lt_of_lt_of_le h h2)
theorem not_lt_of_le {a b : Dyad} (h : Le a b) : ¬ Lt b a := fun h2 => lt_irrefl (lt_of_le_of_lt h h2)
theorem le_or_lt (a b : Dyad) : Le a b ∨ Lt b a := by unfold Le Lt; omega
theorem lt_or_eqv_or_gt (a b : Dyad) : Lt a b ∨ Eqv a b ∨ Lt b a := by unfold Lt Eqv; omega

theorem ofInt_eqv_iff (m n : Int) : Eqv (ofInt m) (ofInt n) ↔ m = n := by
  unfold Eqv ofInt; dsimp only; simp

theorem ofInt_le_iff (m n : Int) : Le (ofInt m) (ofInt n) ↔ m ≤ n := by
  unfold Le ofInt; dsimp only; simp

theorem ofInt_lt_iff (m n : Int) : Lt (ofInt m) (ofInt n) ↔ m < n := by
  unfold Lt ofInt; dsimp only; simp

theorem zero_lt_iff (a : Dyad) : Lt zero a ↔ 0 < a.num := by
  unfold Lt zero; dsimp only; simp

def add (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def sub (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def mul (a b : Dyad) : Dyad :=
  ⟨a.num * b.num, a.exp + b.exp⟩

def addInt (a : Dyad) (k : Int) : Dyad :=
  ⟨a.num + k * (2 ^ a.exp : Int), a.exp⟩

def subInt (a : Dyad) (k : Int) : Dyad :=
  ⟨a.num - k * (2 ^ a.exp : Int), a.exp⟩

def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def dbl (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + (2 ^ a.exp : Int), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - (2 ^ a.exp : Int), a.exp⟩
def mulPow2 (n : Nat) (a : Dyad) : Dyad := ⟨(2 ^ n : Int) * a.num, a.exp⟩
def divPow2 (n : Nat) (a : Dyad) : Dyad := ⟨a.num, a.exp + n⟩
def mid (a b : Dyad) : Dyad := half (add a b)

theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  unfold Eqv at ha hb; unfold Eqv add; dsimp only
  rw [pow2_add_int, pow2_add_int, Int.add_mul, Int.add_mul]
  have h1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    rw [mul4_swap, ha, Int.mul_comm (2 ^ b1.exp : Int) (2 ^ b2.exp : Int),
        mul4_swap a2.num (2 ^ a1.exp : Int) (2 ^ b2.exp : Int) (2 ^ b1.exp : Int)]
  have h2 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), mul4_swap, hb,
        Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int),
        mul4_swap b2.num (2 ^ b1.exp : Int) (2 ^ a2.exp : Int) (2 ^ a1.exp : Int),
        Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
  rw [h1, h2]

theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (sub a1 b1) (sub a2 b2) := by
  unfold Eqv at ha hb; unfold Eqv sub; dsimp only
  rw [pow2_add_int, pow2_add_int, Int.sub_mul, Int.sub_mul]
  have h1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    rw [mul4_swap, ha, Int.mul_comm (2 ^ b1.exp : Int) (2 ^ b2.exp : Int),
        mul4_swap a2.num (2 ^ a1.exp : Int) (2 ^ b2.exp : Int) (2 ^ b1.exp : Int)]
  have h2 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), mul4_swap, hb,
        Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int),
        mul4_swap b2.num (2 ^ b1.exp : Int) (2 ^ a2.exp : Int) (2 ^ a1.exp : Int),
        Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
  rw [h1, h2]

theorem mul_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (mul a1 b1) (mul a2 b2) := by
  unfold Eqv at ha hb; unfold Eqv mul; dsimp only
  rw [pow2_add_int, pow2_add_int, mul4_swap, ha, hb, mul4_swap]

theorem add_zero_right (a : Dyad) : Eqv (add a zero) a := by
  unfold Eqv add zero; dsimp only; simp

theorem add_sub_cancel (a b : Dyad) : Eqv (sub (add a b) b) a := by
  unfold Eqv add sub; dsimp only
  rw [pow2_add_int, pow2_add_int, pow2_add_int, Int.sub_mul, Int.add_mul, Int.add_mul]
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) =
            b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc b.num]
  have h2 : a.num * (2 ^ b.exp : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) =
            a.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ b.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
        Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int),
        ← Int.mul_assoc (2 ^ b.exp : Int) (2 ^ a.exp : Int),
        Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int),
        ← Int.mul_assoc (2 ^ a.exp : Int)]
  rw [h1, Int.add_sub_cancel, h2]

theorem sub_add_cancel (a b : Dyad) : Eqv (add (sub a b) b) a := by
  unfold Eqv add sub; dsimp only
  rw [pow2_add_int, pow2_add_int, pow2_add_int, Int.add_mul, Int.sub_mul, Int.sub_mul]
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) =
            b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc b.num]
  have h2 : a.num * (2 ^ b.exp : Int) * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) =
            a.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ b.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
        Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int),
        ← Int.mul_assoc (2 ^ b.exp : Int) (2 ^ a.exp : Int),
        Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int),
        ← Int.mul_assoc (2 ^ a.exp : Int)]
  rw [h1, Int.sub_add_cancel, h2]

theorem add_le_add_right_iff (a b c : Dyad) : Le (add a c) (add b c) ↔ Le a b := by
  unfold Le add; dsimp only
  rw [pow2_add_int, pow2_add_int, Int.add_mul, Int.add_mul]
  have hc : c.num * (2 ^ a.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) =
            c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by rw [mul4_swap]
  have ha : a.num * (2 ^ c.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) =
            (a.num * (2 ^ b.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by rw [mul4_swap]
  have hb : b.num * (2 ^ c.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) =
            (b.num * (2 ^ a.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by rw [mul4_swap]
  rw [hc, ha, hb]
  have hpos := Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
  constructor
  · intro h; exact int_mul_le_cancel_right_pos hpos (by omega)
  · intro h; have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos); omega

theorem add_lt_add_right_iff (a b c : Dyad) : Lt (add a c) (add b c) ↔ Lt a b := by
  unfold Lt add; dsimp only
  rw [pow2_add_int, pow2_add_int, Int.add_mul, Int.add_mul]
  have hc : c.num * (2 ^ a.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) =
            c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by rw [mul4_swap]
  have ha : a.num * (2 ^ c.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) =
            (a.num * (2 ^ b.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by rw [mul4_swap]
  have hb : b.num * (2 ^ c.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) =
            (b.num * (2 ^ a.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by rw [mul4_swap]
  rw [hc, ha, hb]
  have hpos := Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
  constructor
  · intro h; exact int_mul_lt_cancel_right_pos hpos (by omega)
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h hpos; omega

theorem sub_le_sub_right_iff (a b c : Dyad) : Le (sub a c) (sub b c) ↔ Le a b := by
  calc Le (sub a c) (sub b c)
      ↔ Le (add (sub a c) c) (add (sub b c) c) := (add_le_add_right_iff _ _ _).symm
    _ ↔ Le a b := le_congr (sub_add_cancel a c) (sub_add_cancel b c)

theorem le_add_iff (a b c : Dyad) : Le a (add b c) ↔ Le (sub a c) b := by
  calc Le a (add b c)
      ↔ Le (add (sub a c) c) (add b c) := le_congr (eqv_symm (sub_add_cancel a c)) (eqv_refl _)
    _ ↔ Le (sub a c) b := add_le_add_right_iff (sub a c) b c

theorem lt_add_iff (a b c : Dyad) : Lt a (add b c) ↔ Lt (sub a c) b := by
  calc Lt a (add b c)
      ↔ Lt (add (sub a c) c) (add b c) := lt_congr (eqv_symm (sub_add_cancel a c)) (eqv_refl _)
    _ ↔ Lt (sub a c) b := add_lt_add_right_iff (sub a c) b c

theorem add_lt_iff (a b c : Dyad) : Lt (add a c) b ↔ Lt a (sub b c) := by
  calc Lt (add a c) b
      ↔ Lt (add a c) (add (sub b c) c) := lt_congr (eqv_refl _) (eqv_symm (sub_add_cancel b c))
    _ ↔ Lt a (sub b c) := add_lt_add_right_iff a (sub b c) c

theorem add_pos_lt {a b : Dyad} (hb : Lt zero b) : Lt a (add a b) := by
  unfold Lt zero at hb; dsimp only at hb; simp at hb
  unfold Lt add; dsimp only
  rw [pow2_add_int, Int.add_mul]
  have h1 : a.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) =
            a.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
  have hpos : 0 < b.num * (2 ^ a.exp : Int) * (2 ^ a.exp : Int) :=
    Int.mul_pos (Int.mul_pos hb (pow2_pos_int a.exp)) (pow2_pos_int a.exp)
  omega

theorem sub_pos_lt {a b : Dyad} (hb : Lt zero b) : Lt (sub a b) a := by
  have h := add_pos_lt (a := sub a b) hb
  exact (lt_congr (eqv_refl _) (sub_add_cancel a b)).mp h

theorem sub_pos_iff (a b : Dyad) : Lt zero (sub b a) ↔ Lt a b := by
  unfold Lt zero sub; dsimp only; simp

theorem addInt_cancel_eqv {a : Dyad} {k1 k2 : Int} (h : Eqv (addInt a k1) (addInt a k2)) : k1 = k2 := by
  unfold Eqv addInt at h; dsimp only at h
  have h1 := int_mul_cancel_right_pos (pow2_pos_int a.exp) h
  exact int_mul_cancel_right_pos (pow2_pos_int a.exp) (by omega)

theorem addInt_zero (a : Dyad) : Eqv (addInt a 0) a := by unfold Eqv addInt; dsimp only; simp

theorem addInt_one_eqv_addOne (a : Dyad) : Eqv (addInt a 1) (addOne a) := by
  unfold Eqv addInt addOne; dsimp only; rw [Int.one_mul]

theorem addInt_negOne_eqv_subOne (a : Dyad) : Eqv (addInt a (-1)) (subOne a) := by
  unfold Eqv addInt subOne; dsimp only
  have h : a.num + (-1) * (2 ^ a.exp : Int) = a.num - (2 ^ a.exp : Int) := by rw [Int.neg_mul, Int.one_mul]; omega
  rw [h]

theorem addInt_ofInt (m k : Int) : Eqv (addInt (ofInt m) k) (ofInt (m + k)) := by
  unfold Eqv addInt ofInt; dsimp only; simp

theorem addInt_add (a : Dyad) (k1 k2 : Int) : Eqv (addInt (addInt a k1) k2) (addInt a (k1 + k2)) := by
  unfold Eqv addInt; dsimp only
  have h : a.num + k1 * (2 ^ a.exp : Int) + k2 * (2 ^ a.exp : Int) =
           a.num + (k1 + k2) * (2 ^ a.exp : Int) := by rw [Int.add_mul]; omega
  rw [h]

theorem addInt_congr {a b : Dyad} (h : Eqv a b) (k : Int) : Eqv (addInt a k) (addInt b k) := by
  unfold Eqv at h; unfold Eqv addInt; dsimp only
  rw [Int.add_mul, Int.add_mul, h, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]

theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) :=
  eqv_trans (eqv_symm (addInt_one_eqv_addOne a)) (eqv_trans (addInt_congr h 1) (addInt_one_eqv_addOne b))

theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) :=
  eqv_trans (eqv_symm (addInt_negOne_eqv_subOne a)) (eqv_trans (addInt_congr h (-1)) (addInt_negOne_eqv_subOne b))

theorem addInt_le_addInt_iff (a b : Dyad) (k : Int) : Le (addInt a k) (addInt b k) ↔ Le a b := by
  unfold Le addInt; dsimp only
  rw [Int.add_mul, Int.add_mul, Int.mul_assoc k (2 ^ a.exp : Int), Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int),
      ← Int.mul_assoc k (2 ^ b.exp : Int)]
  constructor <;> intro h <;> omega

theorem addInt_lt_addInt_iff (a b : Dyad) (k : Int) : Lt (addInt a k) (addInt b k) ↔ Lt a b := by
  unfold Lt addInt; dsimp only
  rw [Int.add_mul, Int.add_mul, Int.mul_assoc k (2 ^ a.exp : Int), Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int),
      ← Int.mul_assoc k (2 ^ b.exp : Int)]
  constructor <;> intro h <;> omega

theorem addOne_subOne (a : Dyad) : Eqv (addOne (subOne a)) a := by
  unfold Eqv addOne subOne; dsimp only
  have h : a.num - (2 ^ a.exp : Int) + (2 ^ a.exp : Int) = a.num := by omega
  rw [h]

theorem subOne_addOne (a : Dyad) : Eqv (subOne (addOne a)) a := by
  unfold Eqv addOne subOne; dsimp only
  have h : a.num + (2 ^ a.exp : Int) - (2 ^ a.exp : Int) = a.num := by omega
  rw [h]

theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  unfold Eqv at h; unfold Eqv half; dsimp only
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  unfold Eqv at h; unfold Eqv dbl; dsimp only; rw [Int.mul_assoc, Int.mul_assoc, h]

theorem half_dbl (a : Dyad) : Eqv (half (dbl a)) a := by
  unfold Eqv half dbl; dsimp only
  rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm 2 (a.num * (2 ^ a.exp : Int)), Int.mul_assoc]

theorem dbl_half (a : Dyad) : Eqv (dbl (half a)) a := by
  unfold Eqv half dbl; dsimp only
  rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm 2 (a.num * (2 ^ a.exp : Int)), Int.mul_assoc]

theorem half_le_half_iff (a b : Dyad) : Le (half a) (half b) ↔ Le a b := by
  unfold Le half; dsimp only; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact ⟨int_mul_le_cancel_right_pos (by decide), fun h => Int.mul_le_mul_of_nonneg_right h (by decide)⟩

theorem half_lt_half_iff (a b : Dyad) : Lt (half a) (half b) ↔ Lt a b := by
  unfold Lt half; dsimp only; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact ⟨int_mul_lt_cancel_right_pos (by decide), fun h => Int.mul_lt_mul_of_pos_right h (by decide)⟩

theorem dbl_le_dbl_iff (a b : Dyad) : Le (dbl a) (dbl b) ↔ Le a b := by
  unfold Le dbl; dsimp only; rw [Int.mul_assoc, Int.mul_assoc]; constructor <;> intro h <;> omega

theorem dbl_lt_dbl_iff (a b : Dyad) : Lt (dbl a) (dbl b) ↔ Lt a b := by
  unfold Lt dbl; dsimp only; rw [Int.mul_assoc, Int.mul_assoc]; constructor <;> intro h <;> omega

theorem half_pos {a : Dyad} (h : Lt zero a) : Lt zero (half a) := by
  rw [zero_lt_iff] at h ⊢; exact h

theorem dbl_pos {a : Dyad} (h : Lt zero a) : Lt zero (dbl a) := by
  rw [zero_lt_iff] at h ⊢; unfold dbl; dsimp only; omega

theorem half_two : Eqv (half two) one := by decide
theorem dbl_one : Eqv (dbl one) two := by decide

theorem half_le_one_iff (a : Dyad) : Le (half a) one ↔ Le a two :=
  (le_congr (eqv_refl _) (eqv_symm half_two)).trans (half_le_half_iff a two)

theorem dbl_le_two_iff (a : Dyad) : Le (dbl a) two ↔ Le a one :=
  (le_congr (eqv_refl _) (eqv_symm dbl_one)).trans (dbl_le_dbl_iff a one)

theorem lt_mid_lt {a b : Dyad} (h : Lt a b) : Lt a (mid a b) ∧ Lt (mid a b) b := by
  unfold mid
  have hd : ∀ x : Dyad, Eqv (dbl x) (add x x) := by
    intro x; unfold Eqv dbl add; dsimp only; rw [pow2_add_int]
    have h1 : x.num * (2 ^ x.exp : Int) + x.num * (2 ^ x.exp : Int) = 2 * (x.num * (2 ^ x.exp : Int)) := by omega
    rw [h1]; ac_rfl
  constructor
  · rw [← dbl_lt_dbl_iff]
    refine (lt_congr (eqv_symm (hd a)) (eqv_symm (dbl_half (add a b)))).mp ?_
    have h1 := (add_lt_add_right_iff a b a).mpr h
    have hcomm : Eqv (add b a) (add a b) := by
      unfold Eqv add; dsimp only; rw [Nat.add_comm b.exp a.exp, Int.add_comm]
    exact (lt_congr (eqv_refl _) hcomm).mp h1
  · rw [← dbl_lt_dbl_iff]
    refine (lt_congr (eqv_symm (dbl_half (add a b))) (eqv_symm (hd b))).mp ?_
    exact (add_lt_add_right_iff a b b).mpr h

theorem mulPow2_congr (n : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (mulPow2 n a) (mulPow2 n b) := by
  unfold Eqv at h; unfold Eqv mulPow2; dsimp only; rw [Int.mul_assoc, Int.mul_assoc, h]

theorem divPow2_congr (n : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (divPow2 n a) (divPow2 n b) := by
  unfold Eqv at h; unfold Eqv divPow2; dsimp only
  rw [pow2_add_int, pow2_add_int, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem mulPow2_divPow2 (n : Nat) (a : Dyad) : Eqv (mulPow2 n (divPow2 n a)) a := by
  unfold Eqv mulPow2 divPow2; dsimp only
  rw [pow2_add_int, Int.mul_assoc, Int.mul_comm (2 ^ n : Int) (a.num * (2 ^ a.exp : Int)), Int.mul_assoc]

theorem divPow2_mulPow2 (n : Nat) (a : Dyad) : Eqv (divPow2 n (mulPow2 n a)) a := by
  unfold Eqv mulPow2 divPow2; dsimp only
  rw [pow2_add_int, Int.mul_assoc, Int.mul_comm (2 ^ n : Int) (a.num * (2 ^ a.exp : Int)), Int.mul_assoc]

theorem mulPow2_zero (a : Dyad) : Eqv (mulPow2 0 a) a := by unfold Eqv mulPow2; dsimp only; simp
theorem divPow2_zero (a : Dyad) : Eqv (divPow2 0 a) a := by unfold Eqv divPow2; dsimp only; simp

theorem divPow2_succ_eqv_half (n : Nat) (a : Dyad) : Eqv (divPow2 (n + 1) a) (half (divPow2 n a)) := by
  unfold Eqv divPow2 half; dsimp only
  have h : a.exp + (n + 1) = (a.exp + n) + 1 := by omega
  rw [h]

theorem mulPow2_le_mulPow2_iff (n : Nat) (a b : Dyad) : Le (mulPow2 n a) (mulPow2 n b) ↔ Le a b := by
  unfold Le mulPow2; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (2 ^ n : Int) (a.num * _), Int.mul_comm (2 ^ n : Int) (b.num * _)]
  have hp := pow2_pos_int n
  exact ⟨int_mul_le_cancel_right_pos hp, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩

theorem mulPow2_lt_mulPow2_iff (n : Nat) (a b : Dyad) : Lt (mulPow2 n a) (mulPow2 n b) ↔ Lt a b := by
  unfold Lt mulPow2; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (2 ^ n : Int) (a.num * _), Int.mul_comm (2 ^ n : Int) (b.num * _)]
  have hp := pow2_pos_int n
  exact ⟨int_mul_lt_cancel_right_pos hp, fun h => Int.mul_lt_mul_of_pos_right h hp⟩

theorem divPow2_le_divPow2_iff (n : Nat) (a b : Dyad) : Le (divPow2 n a) (divPow2 n b) ↔ Le a b := by
  unfold Le divPow2; dsimp only; rw [pow2_add_int, pow2_add_int, ← Int.mul_assoc, ← Int.mul_assoc]
  have hp := pow2_pos_int n
  exact ⟨int_mul_le_cancel_right_pos hp, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩

theorem mulPow2_pos (n : Nat) {a : Dyad} (h : Lt zero a) : Lt zero (mulPow2 n a) := by
  rw [zero_lt_iff] at h ⊢; exact Int.mul_pos (pow2_pos_int n) h

theorem divPow2_pos (n : Nat) {a : Dyad} (h : Lt zero a) : Lt zero (divPow2 n a) := by
  rw [zero_lt_iff] at h ⊢; exact h

theorem mulPow2_invPow2 (n : Nat) : Eqv (mulPow2 n (invPow2 n)) one := by
  unfold Eqv mulPow2 invPow2 one; dsimp only; simp

theorem divPow2_one (n : Nat) : Eqv (divPow2 n one) (invPow2 n) := by
  unfold Eqv divPow2 one invPow2; dsimp only; simp

theorem invPow2_pos (n : Nat) : Lt zero (invPow2 n) := by
  rw [zero_lt_iff]; unfold invPow2; dsimp only; decide

theorem invPow2_succ_lt (n : Nat) : Lt (invPow2 (n + 1)) (invPow2 n) := by
  unfold Lt invPow2; dsimp only; rw [Int.pow_succ]; have := pow2_pos_int n; omega

theorem invPow2_le_one (n : Nat) : Le (invPow2 n) one := by
  unfold Le invPow2 one; dsimp only; have := pow2_pos_int n; omega

theorem invPow2_lt_invPow2_iff {a b : Nat} : Lt (invPow2 a) (invPow2 b) ↔ b < a := by
  unfold Lt invPow2; dsimp only; simp only [Int.one_mul]
  constructor
  · intro h
    by_cases hba : b < a
    · exact hba
    · have := pow2_mono_le (by omega : a ≤ b); omega
  · exact pow2_mono_lt

theorem invPow2_le_invPow2_iff {a b : Nat} : Le (invPow2 a) (invPow2 b) ↔ b ≤ a := by
  unfold Le invPow2; dsimp only; simp only [Int.one_mul]
  constructor
  · intro h
    by_cases hba : b ≤ a
    · exact hba
    · have := pow2_mono_lt (by omega : a < b); omega
  · exact pow2_mono_le

theorem invPow2_eqv_iff {a b : Nat} : Eqv (invPow2 a) (invPow2 b) ↔ a = b := by
  constructor
  · intro h
    have h1 := invPow2_le_invPow2_iff.mp (le_of_eqv h)
    have h2 := invPow2_le_invPow2_iff.mp (le_of_eqv (eqv_symm h))
    omega
  · intro h; subst h; exact eqv_refl _

theorem dbl_invPow2_succ (n : Nat) : Eqv (dbl (invPow2 (n + 1))) (invPow2 n) := by
  unfold Eqv dbl invPow2; dsimp only; rw [Int.pow_succ]; omega

theorem twoMinusInvPow2_zero : Eqv (twoMinusInvPow2 0) one := by decide
theorem twoMinusInvPow2_one : Eqv (twoMinusInvPow2 1) threeHalves := by decide
theorem twoMinusInvPow2_two : Eqv (twoMinusInvPow2 2) sevenQuarters := by decide

theorem one_le_twoMinusInvPow2 (n : Nat) : Le one (twoMinusInvPow2 n) := by
  unfold Le one twoMinusInvPow2; dsimp only; have := pow2_pos_int n; omega

theorem twoMinusInvPow2_lt_two (n : Nat) : Lt (twoMinusInvPow2 n) two := by
  unfold Lt twoMinusInvPow2 two; dsimp only; omega

theorem twoMinusInvPow2_pos (n : Nat) : Lt zero (twoMinusInvPow2 n) :=
  lt_of_lt_of_le (by decide : Lt zero one) (one_le_twoMinusInvPow2 n)

theorem threeHalves_le_twoMinusInvPow2_succ (n : Nat) : Le threeHalves (twoMinusInvPow2 (n + 1)) := by
  unfold Le threeHalves twoMinusInvPow2; dsimp only
  rw [Int.pow_succ]; have := pow2_pos_int n; omega

theorem twoMinusInvPow2_lt_succ (n : Nat) : Lt (twoMinusInvPow2 n) (twoMinusInvPow2 (n + 1)) := by
  unfold Lt twoMinusInvPow2; dsimp only
  rw [Int.pow_succ, Int.sub_mul, Int.sub_mul]
  have hp := pow2_pos_int n
  have h1 : 2 * (2 ^ n : Int) * ((2 ^ n : Int) * 2) = 2 * ((2 ^ n : Int) * 2) * (2 ^ n : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ n : Int) ((2 ^ n : Int) * 2), ← Int.mul_assoc]
  rw [h1]; omega

theorem sub_two_twoMinusInvPow2 (n : Nat) : Eqv (sub two (twoMinusInvPow2 n)) (invPow2 n) := by
  unfold Eqv sub two twoMinusInvPow2 invPow2; dsimp only; simp; omega

theorem sub_two_sub_two (x : Dyad) : Eqv (sub two (sub two x)) x := by
  unfold Eqv sub two; dsimp only; simp
  have h : 2 * (2 ^ x.exp : Int) - (2 * (2 ^ x.exp : Int) - x.num) = x.num := by omega
  rw [h]

theorem add_dbl_invPow2_succ_oneMinus (n : Nat) :
    Eqv (add (dbl (invPow2 (n + 1))) (oneMinusInvPow2 n)) one := by
  unfold Eqv add dbl invPow2 oneMinusInvPow2 one; dsimp only
  simp only [Int.pow_zero, Int.one_mul, Int.mul_one, pow2_add_int, Int.pow_succ, Int.sub_mul]
  have h1 : (2 ^ n : Int) * ((2 ^ n : Int) * 2) = ((2 ^ n : Int) * 2) * (2 ^ n : Int) := Int.mul_comm _ _
  rw [h1, Int.mul_comm (2 ^ n : Int) 2]; omega

theorem add_dbl_invPow2_oneMinus (n : Nat) :
    Eqv (add (dbl (invPow2 n)) (oneMinusInvPow2 n)) (onePlusInvPow2 n) := by
  unfold Eqv add dbl invPow2 oneMinusInvPow2 onePlusInvPow2; dsimp only
  rw [pow2_add_int, Int.add_mul, Int.sub_mul]
  have h1 : 2 * 1 * (2 ^ n : Int) * (2 ^ n : Int) = 2 * ((2 ^ n : Int) * (2 ^ n : Int)) := by rw [Int.mul_assoc]; simp
  have h2 : ((2 ^ n : Int) * (2 ^ n : Int) - 1 * (2 ^ n : Int)) * (2 ^ n : Int) =
            (2 ^ n : Int) * ((2 ^ n : Int) * (2 ^ n : Int)) - (2 ^ n : Int) * (2 ^ n : Int) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc]
  have h3 : ((2 ^ n : Int) + 1) * ((2 ^ n : Int) * (2 ^ n : Int)) =
            (2 ^ n : Int) * ((2 ^ n : Int) * (2 ^ n : Int)) + (2 ^ n : Int) * (2 ^ n : Int) := by
    rw [Int.add_mul, Int.one_mul]
  rw [h1, h2, h3]; omega

theorem one_lt_onePlusInvPow2 (n : Nat) : Lt one (onePlusInvPow2 n) := by
  unfold Lt one onePlusInvPow2; dsimp only; omega

theorem onePlusInvPow2_le_fiveQuarters {n : Nat} (hn : 2 ≤ n) : Le (onePlusInvPow2 n) ⟨5, 2⟩ := by
  unfold Le onePlusInvPow2; dsimp only
  have h2 := pow2_mono_le hn
  have h4 : (2 ^ 2 : Int) = 4 := by decide
  rw [h4] at h2; omega

theorem addOne_invPow2 (n : Nat) : Eqv (addOne (invPow2 n)) (onePlusInvPow2 n) := by
  unfold Eqv addOne invPow2 onePlusInvPow2; dsimp only; rw [Int.add_comm 1 (2 ^ n : Int)]

theorem subOne_onePlusInvPow2 (n : Nat) : Eqv (subOne (onePlusInvPow2 n)) (invPow2 n) := by
  unfold Eqv subOne onePlusInvPow2 invPow2; dsimp only; omega

end Dyad

-- =============================================================================
-- SECTION 2: Thompson's Group `F` (`DyadHomeo`), `PotBandOK`, & `Psi` Coboundary
-- =============================================================================

/-- Orientation-preserving dyadic homeomorphism of `(0, ∞)`. -/
structure DyadHomeo where
  fwd : Dyad → Dyad
  inv : Dyad → Dyad
  fwd_congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)
  inv_congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (inv x) (inv y)
  fwd_inv : ∀ x : Dyad, Dyad.Eqv (fwd (inv x)) x
  inv_fwd : ∀ x : Dyad, Dyad.Eqv (inv (fwd x)) x
  fwd_mono : ∀ {x y : Dyad}, Dyad.Lt x y → Dyad.Lt (fwd x) (fwd y)
  fwd_pos : ∀ {x : Dyad}, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (fwd x)
  inv_pos : ∀ {y : Dyad}, Dyad.Lt Dyad.zero y → Dyad.Lt Dyad.zero (inv y)

namespace DyadHomeo

def HomeoEqv (f g : DyadHomeo) : Prop :=
  ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Eqv (f.fwd x) (g.fwd x)

theorem homeoEqv_refl (f : DyadHomeo) : HomeoEqv f f := fun _ _ => Dyad.eqv_refl _
theorem homeoEqv_symm {f g : DyadHomeo} (h : HomeoEqv f g) : HomeoEqv g f :=
  fun x hx => Dyad.eqv_symm (h x hx)
theorem homeoEqv_trans {f g h : DyadHomeo} (h1 : HomeoEqv f g) (h2 : HomeoEqv g h) : HomeoEqv f h :=
  fun x hx => Dyad.eqv_trans (h1 x hx) (h2 x hx)

theorem fwd_le_mono (f : DyadHomeo) {x y : Dyad} (h : Dyad.Le x y) : Dyad.Le (f.fwd x) (f.fwd y) := by
  rcases Dyad.lt_or_eqv_or_gt x y with hlt | heq | hgt
  · exact Dyad.le_of_lt (f.fwd_mono hlt)
  · exact Dyad.le_of_eqv (f.fwd_congr heq)
  · exact False.elim (Dyad.not_le_of_lt hgt h)

theorem inv_mono (f : DyadHomeo) {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt (f.inv x) (f.inv y) := by
  rcases Dyad.lt_or_eqv_or_gt (f.inv x) (f.inv y) with hlt | heq | hgt
  · exact hlt
  · have hxy := Dyad.eqv_trans (Dyad.eqv_symm (f.fwd_inv x)) (Dyad.eqv_trans (f.fwd_congr heq) (f.fwd_inv y))
    exact False.elim (Dyad.lt_irrefl ((Dyad.lt_congr hxy (Dyad.eqv_refl y)).mp h))
  · have hgt' := f.fwd_mono hgt
    have hxy := (Dyad.lt_congr (f.fwd_inv y) (f.fwd_inv x)).mp hgt'
    exact False.elim (Dyad.lt_irrefl (Dyad.lt_trans h hxy))

def id : DyadHomeo where
  fwd := fun x => x
  inv := fun x => x
  fwd_congr := fun h => h
  inv_congr := fun h => h
  fwd_inv := fun x => Dyad.eqv_refl x
  inv_fwd := fun x => Dyad.eqv_refl x
  fwd_mono := fun h => h
  fwd_pos := fun h => h
  inv_pos := fun h => h

def comp (f g : DyadHomeo) : DyadHomeo where
  fwd := fun x => g.fwd (f.fwd x)
  inv := fun y => f.inv (g.inv y)
  fwd_congr := fun h => g.fwd_congr (f.fwd_congr h)
  inv_congr := fun h => f.inv_congr (g.inv_congr h)
  fwd_inv := fun x => Dyad.eqv_trans (g.fwd_congr (f.fwd_inv (g.inv x))) (g.fwd_inv x)
  inv_fwd := fun x => Dyad.eqv_trans (f.inv_congr (g.inv_fwd (f.fwd x))) (f.inv_fwd x)
  fwd_mono := fun h => g.fwd_mono (f.fwd_mono h)
  fwd_pos := fun h => g.fwd_pos (f.fwd_pos h)
  inv_pos := fun h => f.inv_pos (g.inv_pos h)

def invHomeo (f : DyadHomeo) : DyadHomeo where
  fwd := f.inv
  inv := f.fwd
  fwd_congr := f.inv_congr
  inv_congr := f.fwd_congr
  fwd_inv := f.inv_fwd
  inv_fwd := f.fwd_inv
  fwd_mono := fun h => f.inv_mono h
  fwd_pos := f.inv_pos
  inv_pos := f.fwd_pos

def iterPow (f : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | n + 1 => comp (iterPow f n) f

theorem comp_congr {f1 f2 g1 g2 : DyadHomeo} (hf : HomeoEqv f1 f2) (hg : HomeoEqv g1 g2) :
    HomeoEqv (comp f1 g1) (comp f2 g2) :=
  fun x hx => Dyad.eqv_trans (g1.fwd_congr (hf x hx)) (hg (f2.fwd x) (f2.fwd_pos hx))

theorem comp_id (f : DyadHomeo) : HomeoEqv (comp f id) f := fun _ _ => Dyad.eqv_refl _
theorem comp_inv_left (f : DyadHomeo) : HomeoEqv (comp (invHomeo f) f) id := fun x _ => f.fwd_inv x

theorem iterPow_succ_left (f : DyadHomeo) (n : Nat) :
    HomeoEqv (iterPow f (n + 1)) (comp f (iterPow f n)) := by
  induction n with
  | zero => intro _ _; exact Dyad.eqv_refl _
  | succ k ih =>
      intro x hx
      change Dyad.Eqv (f.fwd ((iterPow f (k + 1)).fwd x)) (f.fwd ((iterPow f k).fwd (f.fwd x)))
      exact f.fwd_congr (ih x hx)

theorem iterPow_add (f : DyadHomeo) (a b : Nat) (x : Dyad) :
    Dyad.Eqv ((iterPow f (a + b)).fwd x) ((iterPow f b).fwd ((iterPow f a).fwd x)) := by
  induction b with
  | zero => exact Dyad.eqv_refl _
  | succ k ih =>
      have h1 : a + (k + 1) = (a + k) + 1 := by omega
      rw [h1]; exact f.fwd_congr ih

def genXFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
def genxFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x

private theorem genXFwd_congr {x y : Dyad} (h : Dyad.Eqv x y) : Dyad.Eqv (genXFwd x) (genXFwd y) := by
  unfold genXFwd
  match hx : Dyad.leb x Dyad.two, hy : Dyad.leb y Dyad.two with
  | true, true => exact Dyad.half_congr h
  | false, false => exact Dyad.subOne_congr h
  | true, false =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy)
        ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)))
  | false, true =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx)
        ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)))

private theorem genxFwd_congr {x y : Dyad} (h : Dyad.Eqv x y) : Dyad.Eqv (genxFwd x) (genxFwd y) := by
  unfold genxFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact Dyad.dbl_congr h
  | false, false => exact Dyad.addOne_congr h
  | true, false =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy)
        ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)))
  | false, true =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx)
        ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)))

private theorem genXFwd_genxFwd (x : Dyad) : Dyad.Eqv (genXFwd (genxFwd x)) x := by
  unfold genxFwd genXFwd
  match h : Dyad.leb x Dyad.one with
  | true =>
      simp only [ite_true]
      rw [Dyad.leb_true_iff.mpr ((Dyad.dbl_le_two_iff x).mpr (Dyad.leb_true_iff.mp h))]; exact Dyad.half_dbl x
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hgt2 : Dyad.Lt Dyad.two (Dyad.addOne x) :=
        (Dyad.lt_congr (by decide : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two)
          (Dyad.addInt_one_eqv_addOne x)).mp ((Dyad.addInt_lt_addInt_iff Dyad.one x 1).mpr (Dyad.leb_false_iff.mp h))
      rw [Dyad.leb_false_iff.mpr hgt2]; exact Dyad.subOne_addOne x

private theorem genxFwd_genXFwd (x : Dyad) : Dyad.Eqv (genxFwd (genXFwd x)) x := by
  unfold genXFwd genxFwd
  match h : Dyad.leb x Dyad.two with
  | true =>
      simp only [ite_true]
      rw [Dyad.leb_true_iff.mpr ((Dyad.half_le_one_iff x).mpr (Dyad.leb_true_iff.mp h))]; exact Dyad.dbl_half x
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hgt1 : Dyad.Lt Dyad.one (Dyad.subOne x) :=
        (Dyad.lt_congr (by decide : Dyad.Eqv (Dyad.addInt Dyad.two (-1)) Dyad.one)
          (Dyad.addInt_negOne_eqv_subOne x)).mp ((Dyad.addInt_lt_addInt_iff Dyad.two x (-1)).mpr (Dyad.leb_false_iff.mp h))
      rw [Dyad.leb_false_iff.mpr hgt1]; exact Dyad.addOne_subOne x

private theorem genXFwd_mono {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt (genXFwd x) (genXFwd y) := by
  unfold genXFwd
  match hx : Dyad.leb x Dyad.two, hy : Dyad.leb y Dyad.two with
  | true, true => exact (Dyad.half_lt_half_iff x y).mpr h
  | false, false =>
      exact (Dyad.lt_congr (Dyad.addInt_negOne_eqv_subOne x) (Dyad.addInt_negOne_eqv_subOne y)).mp
        ((Dyad.addInt_lt_addInt_iff x y (-1)).mpr h)
  | true, false =>
      have h1 : Dyad.Le (Dyad.half x) Dyad.one := (Dyad.half_le_one_iff x).mpr (Dyad.leb_true_iff.mp hx)
      have h2 : Dyad.Lt Dyad.one (Dyad.subOne y) :=
        (Dyad.lt_congr (by decide : Dyad.Eqv (Dyad.addInt Dyad.two (-1)) Dyad.one)
          (Dyad.addInt_negOne_eqv_subOne y)).mp ((Dyad.addInt_lt_addInt_iff Dyad.two y (-1)).mpr (Dyad.leb_false_iff.mp hy))
      exact Dyad.lt_of_le_of_lt h1 h2
  | false, true =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) h) (Dyad.leb_true_iff.mp hy))

private theorem genXFwd_pos {x : Dyad} (h : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genXFwd x) := by
  unfold genXFwd
  match hx : Dyad.leb x Dyad.two with
  | true => exact Dyad.half_pos h
  | false =>
      have hgt1 : Dyad.Lt Dyad.one (Dyad.subOne x) :=
        (Dyad.lt_congr (by decide : Dyad.Eqv (Dyad.addInt Dyad.two (-1)) Dyad.one)
          (Dyad.addInt_negOne_eqv_subOne x)).mp ((Dyad.addInt_lt_addInt_iff Dyad.two x (-1)).mpr (Dyad.leb_false_iff.mp hx))
      exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) hgt1

private theorem genxFwd_pos {x : Dyad} (h : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genxFwd x) := by
  unfold genxFwd
  match hx : Dyad.leb x Dyad.one with
  | true => exact Dyad.dbl_pos h
  | false =>
      have hgt2 : Dyad.Lt Dyad.two (Dyad.addOne x) :=
        (Dyad.lt_congr (by decide : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two)
          (Dyad.addInt_one_eqv_addOne x)).mp ((Dyad.addInt_lt_addInt_iff Dyad.one x 1).mpr (Dyad.leb_false_iff.mp hx))
      exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.two) hgt2

def genX : DyadHomeo where
  fwd := genXFwd
  inv := genxFwd
  fwd_congr := genXFwd_congr
  inv_congr := genxFwd_congr
  fwd_inv := genXFwd_genxFwd
  inv_fwd := genxFwd_genXFwd
  fwd_mono := genXFwd_mono
  fwd_pos := genXFwd_pos
  inv_pos := genxFwd_pos

def genx : DyadHomeo := invHomeo genX
def raise0 (k : Nat) : DyadHomeo := iterPow genx k

def liftFwd (f : DyadHomeo) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then x else Dyad.addOne (f.fwd (Dyad.subOne x))

def liftInv (f : DyadHomeo) (y : Dyad) : Dyad :=
  if Dyad.leb y Dyad.one then y else Dyad.addOne (f.inv (Dyad.subOne y))

private theorem liftFwd_congr (f : DyadHomeo) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (liftFwd f x) (liftFwd f y) := by
  unfold liftFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact h
  | false, false => exact Dyad.addOne_congr (f.fwd_congr (Dyad.subOne_congr h))
  | true, false =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy)
        ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)))
  | false, true =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx)
        ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)))

private theorem liftInv_congr (f : DyadHomeo) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (liftInv f x) (liftInv f y) := by
  unfold liftInv
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact h
  | false, false => exact Dyad.addOne_congr (f.inv_congr (Dyad.subOne_congr h))
  | true, false =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy)
        ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)))
  | false, true =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx)
        ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)))

private theorem subOne_pos_of_one_lt {x : Dyad} (h : Dyad.Lt Dyad.one x) : Dyad.Lt Dyad.zero (Dyad.subOne x) :=
  (Dyad.lt_congr (by decide : Dyad.Eqv (Dyad.addInt Dyad.one (-1)) Dyad.zero)
    (Dyad.addInt_negOne_eqv_subOne x)).mp ((Dyad.addInt_lt_addInt_iff Dyad.one x (-1)).mpr h)

private theorem one_lt_addOne_of_pos {z : Dyad} (h : Dyad.Lt Dyad.zero z) : Dyad.Lt Dyad.one (Dyad.addOne z) :=
  (Dyad.lt_congr (by decide : Dyad.Eqv (Dyad.addInt Dyad.zero 1) Dyad.one)
    (Dyad.addInt_one_eqv_addOne z)).mp ((Dyad.addInt_lt_addInt_iff Dyad.zero z 1).mpr h)

private theorem liftFwd_liftInv (f : DyadHomeo) (y : Dyad) : Dyad.Eqv (liftFwd f (liftInv f y)) y := by
  unfold liftInv liftFwd
  match h : Dyad.leb y Dyad.one with
  | true => simp only [ite_true]; rw [h]; exact Dyad.eqv_refl y
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hgt1 := one_lt_addOne_of_pos (f.inv_pos (subOne_pos_of_one_lt (Dyad.leb_false_iff.mp h)))
      rw [Dyad.leb_false_iff.mpr hgt1]
      exact Dyad.eqv_trans
        (Dyad.addOne_congr (Dyad.eqv_trans (f.fwd_congr (Dyad.subOne_addOne _)) (f.fwd_inv (Dyad.subOne y))))
        (Dyad.addOne_subOne y)

private theorem liftInv_liftFwd (f : DyadHomeo) (x : Dyad) : Dyad.Eqv (liftInv f (liftFwd f x)) x := by
  unfold liftFwd liftInv
  match h : Dyad.leb x Dyad.one with
  | true => simp only [ite_true]; rw [h]; exact Dyad.eqv_refl x
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hgt1 := one_lt_addOne_of_pos (f.fwd_pos (subOne_pos_of_one_lt (Dyad.leb_false_iff.mp h)))
      rw [Dyad.leb_false_iff.mpr hgt1]
      exact Dyad.eqv_trans
        (Dyad.addOne_congr (Dyad.eqv_trans (f.inv_congr (Dyad.subOne_addOne _)) (f.inv_fwd (Dyad.subOne x))))
        (Dyad.addOne_subOne x)

private theorem liftFwd_mono (f : DyadHomeo) {x y : Dyad} (h : Dyad.Lt x y) :
    Dyad.Lt (liftFwd f x) (liftFwd f y) := by
  unfold liftFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact h
  | false, false =>
      have hs := (Dyad.lt_congr (Dyad.addInt_negOne_eqv_subOne x) (Dyad.addInt_negOne_eqv_subOne y)).mp
        ((Dyad.addInt_lt_addInt_iff x y (-1)).mpr h)
      exact (Dyad.lt_congr (Dyad.addInt_one_eqv_addOne _) (Dyad.addInt_one_eqv_addOne _)).mp
        ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr (f.fwd_mono hs))
  | true, false =>
      exact Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp hx)
        (one_lt_addOne_of_pos (f.fwd_pos (subOne_pos_of_one_lt (Dyad.leb_false_iff.mp hy))))
  | false, true =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) h) (Dyad.leb_true_iff.mp hy))

private theorem liftFwd_pos (f : DyadHomeo) {x : Dyad} (h : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (liftFwd f x) := by
  unfold liftFwd
  match hx : Dyad.leb x Dyad.one with
  | true => exact h
  | false =>
      exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one)
        (one_lt_addOne_of_pos (f.fwd_pos (subOne_pos_of_one_lt (Dyad.leb_false_iff.mp hx))))

private theorem liftInv_pos (f : DyadHomeo) {y : Dyad} (h : Dyad.Lt Dyad.zero y) : Dyad.Lt Dyad.zero (liftInv f y) := by
  unfold liftInv
  match hy : Dyad.leb y Dyad.one with
  | true => exact h
  | false =>
      exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one)
        (one_lt_addOne_of_pos (f.inv_pos (subOne_pos_of_one_lt (Dyad.leb_false_iff.mp hy))))

def lift (f : DyadHomeo) : DyadHomeo where
  fwd := liftFwd f
  inv := liftInv f
  fwd_congr := liftFwd_congr f
  inv_congr := liftInv_congr f
  fwd_inv := liftFwd_liftInv f
  inv_fwd := liftInv_liftFwd f
  fwd_mono := liftFwd_mono f
  fwd_pos := liftFwd_pos f
  inv_pos := liftInv_pos f

def bfBridge (w : DyadHomeo) : DyadHomeo := comp (lift w) genX
def nbBridgeTrue (w : DyadHomeo) : DyadHomeo := comp genX w
def nativeBetaBridge (w : DyadHomeo) : DyadHomeo :=
  if Dyad.leb (w.fwd Dyad.one) Dyad.one then nbBridgeTrue w else bfBridge w
def lnWeight (wb w : DyadHomeo) : DyadHomeo := comp genx (lift (comp wb (invHomeo w)))
def pnQuery (wa we wb : DyadHomeo) : DyadHomeo := comp (comp wa we) (invHomeo wb)

theorem bfBridge_id : HomeoEqv (bfBridge id) genX := by
  intro x _
  change Dyad.Eqv (genXFwd (liftFwd id x)) (genXFwd x)
  apply genXFwd_congr; unfold liftFwd; split
  · exact Dyad.eqv_refl x
  · exact Dyad.addOne_subOne x

theorem nativeBetaBridge_id : HomeoEqv (nativeBetaBridge id) genX := by
  unfold nativeBetaBridge
  have h1 : Dyad.leb (id.fwd Dyad.one) Dyad.one = true := by decide
  rw [h1]; simp only [ite_true]; exact comp_id genX

end DyadHomeo

-- =============================================================================
-- SECTION 2B: `BandSupported`, `IntBand`, `PotBandOK`, & `O(1)` Partition Law
-- =============================================================================

def BandSupported (R : Dyad) (Δ : Int) (w : DyadHomeo) : Prop :=
  Dyad.Lt Dyad.zero R ∧
  ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le R x → Dyad.Eqv (w.fwd x) (Dyad.addInt x Δ)

def IntBand (R : Int) (Δ : Int) (w : DyadHomeo) : Prop :=
  BandSupported (Dyad.ofInt R) Δ w

def PotBandOK (a b : Nat) (w : DyadHomeo) : Prop :=
  IntBand ((a : Int) + 1) ((b : Int) - (a : Int)) w

theorem bandSupported_mono {R1 R2 : Dyad} {Δ : Int} {w : DyadHomeo}
    (h12 : Dyad.Le R1 R2) (h : BandSupported R1 Δ w) : BandSupported R2 Δ w :=
  ⟨Dyad.lt_of_lt_of_le h.1 h12, fun x hx hR2 => h.2 x hx (Dyad.le_trans h12 hR2)⟩

theorem intBand_mono {R1 R2 Δ : Int} {w : DyadHomeo} (h12 : R1 ≤ R2) (h : IntBand R1 Δ w) :
    IntBand R2 Δ w :=
  bandSupported_mono ((Dyad.ofInt_le_iff R1 R2).mpr h12) h

theorem bandSupported_pos_shift {R : Dyad} {Δ : Int} {w : DyadHomeo} (h : BandSupported R Δ w) :
    Dyad.Lt Dyad.zero (Dyad.addInt R Δ) :=
  (Dyad.lt_congr (Dyad.eqv_refl _) (h.2 R h.1 (Dyad.le_refl R))).mp (w.fwd_pos h.1)

theorem intBand_pos_shift {R Δ : Int} {w : DyadHomeo} (h : IntBand R Δ w) : 1 ≤ R + Δ := by
  have hp := bandSupported_pos_shift h
  have h2 := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.addInt_ofInt R Δ)).mp hp
  have h3 := (Dyad.ofInt_lt_iff 0 (R + Δ)).mp h2
  omega

theorem bandSupported_id {R : Dyad} (hR : Dyad.Lt Dyad.zero R) : BandSupported R 0 DyadHomeo.id :=
  ⟨hR, fun x _ _ => Dyad.eqv_symm (Dyad.addInt_zero x)⟩

theorem intBand_id (R : Int) (hR : 1 ≤ R) : IntBand R 0 DyadHomeo.id :=
  bandSupported_id ((Dyad.ofInt_lt_iff 0 R).mpr (by omega))

theorem bandSupported_genX : IntBand 2 (-1) DyadHomeo.genX := by
  refine ⟨by decide, fun x _ h2x => ?_⟩
  change Dyad.Eqv (DyadHomeo.genXFwd x) (Dyad.addInt x (-1))
  unfold DyadHomeo.genXFwd
  match h : Dyad.leb x Dyad.two with
  | true =>
      have heq := Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp h) h2x
      exact Dyad.eqv_trans (Dyad.half_congr heq)
        (Dyad.eqv_trans Dyad.half_two (Dyad.eqv_trans (by decide : Dyad.Eqv Dyad.one (Dyad.addInt Dyad.two (-1)))
          (Dyad.addInt_congr (Dyad.eqv_symm heq) (-1))))
  | false => exact Dyad.eqv_symm (Dyad.addInt_negOne_eqv_subOne x)

theorem bandSupported_genx : IntBand 1 1 DyadHomeo.genx := by
  refine ⟨by decide, fun x _ h1x => ?_⟩
  change Dyad.Eqv (DyadHomeo.genxFwd x) (Dyad.addInt x 1)
  unfold DyadHomeo.genxFwd
  match h : Dyad.leb x Dyad.one with
  | true =>
      have heq := Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp h) h1x
      exact Dyad.eqv_trans (Dyad.dbl_congr heq)
        (Dyad.eqv_trans Dyad.dbl_one (Dyad.eqv_trans (by decide : Dyad.Eqv Dyad.two (Dyad.addInt Dyad.one 1))
          (Dyad.addInt_congr (Dyad.eqv_symm heq) 1)))
  | false => exact Dyad.eqv_symm (Dyad.addInt_one_eqv_addOne x)

theorem intBand_comp {R1 Δ1 R2 Δ2 : Int} {w1 w2 : DyadHomeo}
    (h1 : IntBand R1 Δ1 w1) (h2 : IntBand R2 Δ2 w2) :
    IntBand (max R1 (R2 - Δ1)) (Δ1 + Δ2) (DyadHomeo.comp w1 w2) := by
  refine ⟨(Dyad.ofInt_lt_iff 0 _).mpr (Int.lt_of_lt_of_le ((Dyad.ofInt_lt_iff 0 R1).mp h1.1) (Int.le_max_left _ _)),
          fun x hx hmx => ?_⟩
  have hw1 := h1.2 x hx (Dyad.le_trans ((Dyad.ofInt_le_iff _ _).mpr (Int.le_max_left _ _)) hmx)
  have hR2y : Dyad.Le (Dyad.ofInt R2) (w1.fwd x) := by
    have hle1 : Dyad.Le (Dyad.ofInt (R2 - Δ1)) x :=
      Dyad.le_trans ((Dyad.ofInt_le_iff _ _).mpr (Int.le_max_right _ _)) hmx
    have hle2 := (Dyad.addInt_le_addInt_iff (Dyad.ofInt (R2 - Δ1)) x Δ1).mpr hle1
    have heq : Dyad.Eqv (Dyad.addInt (Dyad.ofInt (R2 - Δ1)) Δ1) (Dyad.ofInt R2) := by
      refine Dyad.eqv_trans (Dyad.addInt_ofInt (R2 - Δ1) Δ1) ?_
      have hs : R2 - Δ1 + Δ1 = R2 := by omega
      rw [hs]; exact Dyad.eqv_refl _
    exact (Dyad.le_congr heq (Dyad.eqv_symm hw1)).mp hle2
  have hw2 := h2.2 (w1.fwd x) (w1.fwd_pos hx) hR2y
  exact Dyad.eqv_trans hw2 (Dyad.eqv_trans (Dyad.addInt_congr hw1 Δ2) (Dyad.addInt_add x Δ1 Δ2))

theorem intBand_inv {R Δ : Int} {w : DyadHomeo} (h : IntBand R Δ w) :
    IntBand (R + Δ) (-Δ) (DyadHomeo.invHomeo w) := by
  have hpos := intBand_pos_shift h
  refine ⟨(Dyad.ofInt_lt_iff 0 _).mpr (by omega), fun y _ hRy => ?_⟩
  have hsub_ge : Dyad.Le (Dyad.ofInt R) (Dyad.addInt y (-Δ)) := by
    have h1 := (Dyad.addInt_le_addInt_iff (Dyad.ofInt (R + Δ)) y (-Δ)).mpr hRy
    have heq : Dyad.Eqv (Dyad.addInt (Dyad.ofInt (R + Δ)) (-Δ)) (Dyad.ofInt R) := by
      refine Dyad.eqv_trans (Dyad.addInt_ofInt (R + Δ) (-Δ)) ?_
      have hs : R + Δ + -Δ = R := by omega
      rw [hs]; exact Dyad.eqv_refl _
    exact (Dyad.le_congr heq (Dyad.eqv_refl _)).mp h1
  have hwf := h.2 (Dyad.addInt y (-Δ)) (Dyad.lt_of_lt_of_le h.1 hsub_ge) hsub_ge
  have hwy : Dyad.Eqv (w.fwd (Dyad.addInt y (-Δ))) y := by
    refine Dyad.eqv_trans hwf (Dyad.eqv_trans (Dyad.addInt_add y (-Δ) Δ) ?_)
    have hs : -Δ + Δ = 0 := by omega
    rw [hs]; exact Dyad.addInt_zero y
  exact Dyad.eqv_trans (w.inv_congr (Dyad.eqv_symm hwy)) (w.inv_fwd _)

theorem intBand_lift {R Δ : Int} {w : DyadHomeo} (h : IntBand R Δ w) :
    IntBand (R + 1) Δ (DyadHomeo.lift w) := by
  have hR1 : 1 ≤ R := by have := (Dyad.ofInt_lt_iff 0 R).mp h.1; omega
  refine ⟨(Dyad.ofInt_lt_iff 0 _).mpr (by omega), fun x _ hRx => ?_⟩
  change Dyad.Eqv (DyadHomeo.liftFwd w x) (Dyad.addInt x Δ)
  unfold DyadHomeo.liftFwd
  have hgt1 : Dyad.Lt Dyad.one x := Dyad.lt_of_lt_of_le ((Dyad.ofInt_lt_iff 1 (R + 1)).mpr (by omega)) hRx
  rw [Dyad.leb_false_iff.mpr hgt1]; simp only [ite_false, Bool.false_eq_true]
  have hsub_ge : Dyad.Le (Dyad.ofInt R) (Dyad.subOne x) := by
    have h1 := (Dyad.addInt_le_addInt_iff (Dyad.ofInt (R + 1)) x (-1)).mpr hRx
    have heq : Dyad.Eqv (Dyad.addInt (Dyad.ofInt (R + 1)) (-1)) (Dyad.ofInt R) := by
      refine Dyad.eqv_trans (Dyad.addInt_ofInt (R + 1) (-1)) ?_
      have hs : R + 1 + -1 = R := by omega
      rw [hs]; exact Dyad.eqv_refl _
    exact (Dyad.le_congr heq (Dyad.addInt_negOne_eqv_subOne x)).mp h1
  have hwf := h.2 (Dyad.subOne x) (Dyad.lt_of_lt_of_le h.1 hsub_ge) hsub_ge
  refine Dyad.eqv_trans (Dyad.addOne_congr hwf) ?_
  refine Dyad.eqv_trans (Dyad.eqv_symm (Dyad.addInt_one_eqv_addOne _)) ?_
  refine Dyad.eqv_trans (Dyad.addInt_add (Dyad.subOne x) Δ 1) ?_
  refine Dyad.eqv_trans (Dyad.addInt_congr (Dyad.eqv_symm (Dyad.addInt_negOne_eqv_subOne x)) (Δ + 1)) ?_
  refine Dyad.eqv_trans (Dyad.addInt_add x (-1) (Δ + 1)) ?_
  have hs : (-1 : Int) + (Δ + 1) = Δ := by omega
  rw [hs]; exact Dyad.eqv_refl _

theorem intBand_raise0 (k : Nat) : IntBand 1 (k : Int) (DyadHomeo.raise0 k) := by
  induction k with
  | zero => exact intBand_id 1 (by decide)
  | succ m ih =>
      have hc := intBand_comp ih bandSupported_genx
      have hm : max (1 : Int) (1 - (m : Int)) = 1 := Int.max_eq_left (by omega)
      have hd : (m : Int) + 1 = ((m + 1 : Nat) : Int) := by omega
      rw [hm, hd] at hc; exact hc

theorem potBandOK_id (a : Nat) : PotBandOK a a DyadHomeo.id := by
  unfold PotBandOK; have hs : (a : Int) - (a : Int) = 0 := by omega
  rw [hs]; exact intBand_id ((a : Int) + 1) (by omega)

theorem potBandOK_raise0 (a k : Nat) : PotBandOK a (a + k) (DyadHomeo.raise0 k) := by
  unfold PotBandOK
  have hd : ((a + k : Nat) : Int) - (a : Int) = (k : Int) := by omega
  rw [hd]; exact intBand_mono (by omega) (intBand_raise0 k)

theorem potBandOK_inv {a b : Nat} {w : DyadHomeo} (h : PotBandOK a b w) :
    PotBandOK b a (DyadHomeo.invHomeo w) := by
  unfold PotBandOK at h ⊢
  have hi := intBand_inv h
  have h1 : (a : Int) + 1 + ((b : Int) - (a : Int)) = (b : Int) + 1 := by omega
  have h2 : -((b : Int) - (a : Int)) = (a : Int) - (b : Int) := by omega
  rw [h1, h2] at hi; exact hi

theorem potBandOK_comp {a b c : Nat} {w1 w2 : DyadHomeo}
    (h1 : PotBandOK a b w1) (h2 : PotBandOK b c w2) :
    PotBandOK a c (DyadHomeo.comp w1 w2) := by
  unfold PotBandOK at h1 h2 ⊢
  have hc := intBand_comp h1 h2
  have hm : max ((a : Int) + 1) ((b : Int) + 1 - ((b : Int) - (a : Int))) = (a : Int) + 1 := by
    have heq : (b : Int) + 1 - ((b : Int) - (a : Int)) = (a : Int) + 1 := by omega
    rw [heq]; exact Int.max_self _
  have hd : ((b : Int) - (a : Int)) + ((c : Int) - (b : Int)) = (c : Int) - (a : Int) := by omega
  rw [hm, hd] at hc; exact hc

theorem potBandOK_bfBridge {a b : Nat} {w : DyadHomeo} (h : PotBandOK a b w) :
    PotBandOK (a + 1) b (DyadHomeo.bfBridge w) := by
  unfold PotBandOK at h ⊢
  have hl := intBand_lift h
  have hc := intBand_comp hl bandSupported_genX
  have hm : max ((a : Int) + 1 + 1) (2 - ((b : Int) - (a : Int))) = ((a + 1 : Nat) : Int) + 1 := by
    have hge : 2 - ((b : Int) - (a : Int)) ≤ ((a + 1 : Nat) : Int) + 1 := by omega
    have hl' : (a : Int) + 1 + 1 = ((a + 1 : Nat) : Int) + 1 := by omega
    rw [hl']; exact Int.max_eq_left hge
  have hd : ((b : Int) - (a : Int)) + (-1) = (b : Int) - ((a + 1 : Nat) : Int) := by omega
  rw [hm, hd] at hc; exact hc

theorem potBandOK_nbBridgeTrue {a b : Nat} {w : DyadHomeo} (h : PotBandOK a b w) :
    PotBandOK (a + 1) b (DyadHomeo.nbBridgeTrue w) := by
  unfold PotBandOK at h ⊢
  have hc := intBand_comp bandSupported_genX h
  have hm : max (2 : Int) ((a : Int) + 1 - (-1)) = ((a + 1 : Nat) : Int) + 1 := by
    have h2 : (a : Int) + 1 - (-1) = ((a + 1 : Nat) : Int) + 1 := by omega
    rw [h2]; exact Int.max_eq_right (by omega)
  have hd : (-1 : Int) + ((b : Int) - (a : Int)) = (b : Int) - ((a + 1 : Nat) : Int) := by omega
  rw [hm, hd] at hc; exact hc

theorem potBandOK_lnWeight {s a b : Nat} {wb w : DyadHomeo}
    (hb : PotBandOK s b wb) (hw : PotBandOK a b w) :
    PotBandOK s (a + 1) (DyadHomeo.lnWeight wb w) := by
  have hc := potBandOK_comp hb (potBandOK_inv hw)
  have hl := intBand_lift hc
  have hln := intBand_comp bandSupported_genx hl
  unfold PotBandOK
  have hm : max (1 : Int) (((s : Int) + 1) + 1 - 1) = (s : Int) + 1 := by
    have heq : ((s : Int) + 1) + 1 - 1 = (s : Int) + 1 := by omega
    rw [heq]; exact Int.max_eq_right (by omega)
  have hd : (1 : Int) + ((a : Int) - (s : Int)) = ((a + 1 : Nat) : Int) - (s : Int) := by omega
  rw [hm, hd] at hln; exact hln

theorem potBandOK_pnQuery {s1 s2 a b : Nat} {wa we wb : DyadHomeo}
    (ha : PotBandOK s1 a wa) (he : PotBandOK a b we) (hb : PotBandOK s2 b wb) :
    PotBandOK s1 s2 (DyadHomeo.pnQuery wa we wb) :=
  potBandOK_comp (potBandOK_comp ha he) (potBandOK_inv hb)

theorem theorem_potBandOK_o1_highray {a b : Nat} {w : DyadHomeo} (h : PotBandOK a b w) :
    (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le (Dyad.ofInt ((a : Int) + 1)) x →
      Dyad.Eqv (w.fwd x) (Dyad.addInt x ((b : Int) - (a : Int)))) ∧
    (∀ x, Dyad.Lt Dyad.zero x → Dyad.Lt x (Dyad.ofInt ((a : Int) + 1)) →
      Dyad.Lt Dyad.zero (w.fwd x) ∧ Dyad.Lt (w.fwd x) (Dyad.ofInt ((b : Int) + 1))) ∧
    (a = 0 → Dyad.Eqv (w.fwd Dyad.one) (Dyad.ofInt ((b : Int) + 1)) ∧
             (Dyad.Le (w.fwd Dyad.one) Dyad.one ↔ b = 0)) := by
  refine ⟨fun x hx hge => h.2 x hx hge, fun x hx hlt => ?_, fun h0 => ?_⟩
  · have hfa := h.2 (Dyad.ofInt ((a : Int) + 1)) h.1 (Dyad.le_refl _)
    have hfb : Dyad.Eqv (w.fwd (Dyad.ofInt ((a : Int) + 1))) (Dyad.ofInt ((b : Int) + 1)) := by
      refine Dyad.eqv_trans hfa (Dyad.eqv_trans (Dyad.addInt_ofInt _ _) ?_)
      have hs : ((a : Int) + 1) + ((b : Int) - (a : Int)) = (b : Int) + 1 := by omega
      rw [hs]; exact Dyad.eqv_refl _
    exact ⟨w.fwd_pos hx, (Dyad.lt_congr (Dyad.eqv_refl _) hfb).mp (w.fwd_mono hlt)⟩
  · subst h0
    have h1 := h.2 Dyad.one (by decide) (by decide)
    have heq : Dyad.Eqv (w.fwd Dyad.one) (Dyad.ofInt ((b : Int) + 1)) := by
      refine Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.addInt_ofInt 1 ((b : Int) - 0)) ?_)
      have hs : (1 : Int) + ((b : Int) - 0) = (b : Int) + 1 := by omega
      rw [hs]; exact Dyad.eqv_refl _
    refine ⟨heq, ?_⟩
    rw [Dyad.le_congr heq (Dyad.eqv_refl Dyad.one)]
    change Dyad.Le (Dyad.ofInt ((b : Int) + 1)) (Dyad.ofInt 1) ↔ b = 0
    rw [Dyad.ofInt_le_iff]; exact ⟨fun h => by omega, fun h => by omega⟩

-- =============================================================================
-- SECTION 2C: Exact Depth-1 `Psi(n)` Family & Exact `Ψ`-Coboundary Non-Membership Criteria
-- =============================================================================

def psiFwd (n : Nat) (x : Dyad) : Dyad :=
  if Dyad.leb x (Dyad.invPow2 (n + 1)) then
    Dyad.mulPow2 (n + 1) x
  else if Dyad.leb x (Dyad.invPow2 n) then
    Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)
  else
    Dyad.addOne x

def psiInv (n : Nat) (y : Dyad) : Dyad :=
  if Dyad.leb y Dyad.one then
    Dyad.divPow2 (n + 1) y
  else if Dyad.leb y (Dyad.onePlusInvPow2 n) then
    Dyad.half (Dyad.sub y (Dyad.oneMinusInvPow2 n))
  else
    Dyad.subOne y

private theorem psiFwd_congr (n : Nat) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (psiFwd n x) (psiFwd n y) := by
  unfold psiFwd
  match hx1 : Dyad.leb x (Dyad.invPow2 (n + 1)), hy1 : Dyad.leb y (Dyad.invPow2 (n + 1)) with
  | true, true => exact Dyad.mulPow2_congr (n + 1) h
  | true, false =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy1)
        ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx1)))
  | false, true =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx1)
        ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy1)))
  | false, false =>
      match hx2 : Dyad.leb x (Dyad.invPow2 n), hy2 : Dyad.leb y (Dyad.invPow2 n) with
      | true, true => exact Dyad.add_congr (Dyad.dbl_congr h) (Dyad.eqv_refl _)
      | false, false => exact Dyad.addOne_congr h
      | true, false =>
          exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy2)
            ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx2)))
      | false, true =>
          exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx2)
            ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy2)))

private theorem psiInv_congr (n : Nat) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (psiInv n x) (psiInv n y) := by
  unfold psiInv
  match hx1 : Dyad.leb x Dyad.one, hy1 : Dyad.leb y Dyad.one with
  | true, true => exact Dyad.divPow2_congr (n + 1) h
  | true, false =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy1)
        ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx1)))
  | false, true =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx1)
        ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy1)))
  | false, false =>
      match hx2 : Dyad.leb x (Dyad.onePlusInvPow2 n), hy2 : Dyad.leb y (Dyad.onePlusInvPow2 n) with
      | true, true => exact Dyad.half_congr (Dyad.sub_congr h (Dyad.eqv_refl _))
      | false, false => exact Dyad.subOne_congr h
      | true, false =>
          exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy2)
            ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx2)))
      | false, true =>
          exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx2)
            ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy2)))

private theorem psiFwd_psiInv (n : Nat) (y : Dyad) : Dyad.Eqv (psiFwd n (psiInv n y)) y := by
  unfold psiInv psiFwd
  match h1 : Dyad.leb y Dyad.one with
  | true =>
      simp only [ite_true]
      have hle : Dyad.Le (Dyad.divPow2 (n + 1) y) (Dyad.invPow2 (n + 1)) :=
        (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.divPow2_one (n + 1))).mp
          ((Dyad.divPow2_le_divPow2_iff (n + 1) y Dyad.one).mpr (Dyad.leb_true_iff.mp h1))
      rw [Dyad.leb_true_iff.mpr hle]; exact Dyad.mulPow2_divPow2 (n + 1) y
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hgt1 := Dyad.leb_false_iff.mp h1
      match h2 : Dyad.leb y (Dyad.onePlusInvPow2 n) with
      | true =>
          simp only [ite_true]
          let z := Dyad.half (Dyad.sub y (Dyad.oneMinusInvPow2 n))
          have hdz : Dyad.Eqv (Dyad.dbl z) (Dyad.sub y (Dyad.oneMinusInvPow2 n)) := Dyad.dbl_half _
          have hz_gt : Dyad.Lt (Dyad.invPow2 (n + 1)) z := by
            rw [← Dyad.dbl_lt_dbl_iff]
            refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hdz)).mp ?_
            rw [← Dyad.add_lt_iff]
            exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.add_dbl_invPow2_succ_oneMinus n)) (Dyad.eqv_refl _)).mp hgt1
          have hz_le : Dyad.Le z (Dyad.invPow2 n) := by
            rw [← Dyad.dbl_le_dbl_iff]
            refine (Dyad.le_congr (Dyad.eqv_symm hdz) (Dyad.eqv_refl _)).mp ?_
            rw [← Dyad.le_add_iff]
            exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.add_dbl_invPow2_oneMinus n))).mp (Dyad.leb_true_iff.mp h2)
          change Dyad.Eqv (if Dyad.leb z (Dyad.invPow2 (n + 1)) = true then _ else if Dyad.leb z (Dyad.invPow2 n) = true then _ else _) y
          rw [Dyad.leb_false_iff.mpr hz_gt, Dyad.leb_true_iff.mpr hz_le]
          simp only [ite_false, Bool.false_eq_true, ite_true]
          exact Dyad.eqv_trans (Dyad.add_congr hdz (Dyad.eqv_refl _)) (Dyad.sub_add_cancel y _)
      | false =>
          simp only [ite_false, Bool.false_eq_true]
          have hgt2 := Dyad.leb_false_iff.mp h2
          have hsub_gt : Dyad.Lt (Dyad.invPow2 n) (Dyad.subOne y) :=
            (Dyad.lt_congr (Dyad.eqv_trans (Dyad.addInt_negOne_eqv_subOne _) (Dyad.subOne_onePlusInvPow2 n))
              (Dyad.addInt_negOne_eqv_subOne y)).mp ((Dyad.addInt_lt_addInt_iff _ _ (-1)).mpr hgt2)
          have hsub_gt1 : Dyad.Lt (Dyad.invPow2 (n + 1)) (Dyad.subOne y) :=
            Dyad.lt_trans (Dyad.invPow2_succ_lt n) hsub_gt
          rw [Dyad.leb_false_iff.mpr hsub_gt1, Dyad.leb_false_iff.mpr hsub_gt]
          exact Dyad.addOne_subOne y

private theorem psiInv_psiFwd (n : Nat) (x : Dyad) : Dyad.Eqv (psiInv n (psiFwd n x)) x := by
  unfold psiFwd psiInv
  match h1 : Dyad.leb x (Dyad.invPow2 (n + 1)) with
  | true =>
      simp only [ite_true]
      have hle : Dyad.Le (Dyad.mulPow2 (n + 1) x) Dyad.one :=
        (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.mulPow2_invPow2 (n + 1))).mp
          ((Dyad.mulPow2_le_mulPow2_iff (n + 1) x _).mpr (Dyad.leb_true_iff.mp h1))
      rw [Dyad.leb_true_iff.mpr hle]; exact Dyad.divPow2_mulPow2 (n + 1) x
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hgt1 := Dyad.leb_false_iff.mp h1
      match h2 : Dyad.leb x (Dyad.invPow2 n) with
      | true =>
          simp only [ite_true]
          have hy_gt : Dyad.Lt Dyad.one (Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)) :=
            (Dyad.lt_congr (Dyad.add_dbl_invPow2_succ_oneMinus n) (Dyad.eqv_refl _)).mp
              ((Dyad.add_lt_add_right_iff _ _ _).mpr ((Dyad.dbl_lt_dbl_iff _ _).mpr hgt1))
          have hy_le : Dyad.Le (Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)) (Dyad.onePlusInvPow2 n) :=
            (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.add_dbl_invPow2_oneMinus n)).mp
              ((Dyad.add_le_add_right_iff _ _ _).mpr ((Dyad.dbl_le_dbl_iff _ _).mpr (Dyad.leb_true_iff.mp h2)))
          rw [Dyad.leb_false_iff.mpr hy_gt, Dyad.leb_true_iff.mpr hy_le]
          exact Dyad.eqv_trans (Dyad.half_congr (Dyad.add_sub_cancel (Dyad.dbl x) _)) (Dyad.half_dbl x)
      | false =>
          simp only [ite_false, Bool.false_eq_true]
          have hgt2 := Dyad.leb_false_iff.mp h2
          have hy_gt2 : Dyad.Lt (Dyad.onePlusInvPow2 n) (Dyad.addOne x) :=
            (Dyad.lt_congr (Dyad.eqv_trans (Dyad.addInt_one_eqv_addOne _) (Dyad.addOne_invPow2 n))
              (Dyad.addInt_one_eqv_addOne x)).mp ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr hgt2)
          have hy_gt1 : Dyad.Lt Dyad.one (Dyad.addOne x) :=
            Dyad.lt_trans (Dyad.one_lt_onePlusInvPow2 n) hy_gt2
          rw [Dyad.leb_false_iff.mpr hy_gt1, Dyad.leb_false_iff.mpr hy_gt2]
          exact Dyad.subOne_addOne x

private theorem psiFwd_mono (n : Nat) {x y : Dyad} (h : Dyad.Lt x y) :
    Dyad.Lt (psiFwd n x) (psiFwd n y) := by
  unfold psiFwd
  match hx1 : Dyad.leb x (Dyad.invPow2 (n + 1)), hy1 : Dyad.leb y (Dyad.invPow2 (n + 1)) with
  | true, true => exact (Dyad.mulPow2_lt_mulPow2_iff (n + 1) x y).mpr h
  | false, true =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx1) h) (Dyad.leb_true_iff.mp hy1))
  | true, false =>
      have hfx : Dyad.Le (Dyad.mulPow2 (n + 1) x) Dyad.one :=
        (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.mulPow2_invPow2 (n + 1))).mp
          ((Dyad.mulPow2_le_mulPow2_iff (n + 1) x _).mpr (Dyad.leb_true_iff.mp hx1))
      match hy2 : Dyad.leb y (Dyad.invPow2 n) with
      | true =>
          have hfy : Dyad.Lt Dyad.one (Dyad.add (Dyad.dbl y) (Dyad.oneMinusInvPow2 n)) :=
            (Dyad.lt_congr (Dyad.add_dbl_invPow2_succ_oneMinus n) (Dyad.eqv_refl _)).mp
              ((Dyad.add_lt_add_right_iff _ _ _).mpr ((Dyad.dbl_lt_dbl_iff _ _).mpr (Dyad.leb_false_iff.mp hy1)))
          exact Dyad.lt_of_le_of_lt hfx hfy
      | false =>
          have hfy : Dyad.Lt (Dyad.onePlusInvPow2 n) (Dyad.addOne y) :=
            (Dyad.lt_congr (Dyad.eqv_trans (Dyad.addInt_one_eqv_addOne _) (Dyad.addOne_invPow2 n))
              (Dyad.addInt_one_eqv_addOne y)).mp ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr (Dyad.leb_false_iff.mp hy2))
          exact Dyad.lt_of_le_of_lt hfx (Dyad.lt_trans (Dyad.one_lt_onePlusInvPow2 n) hfy)
  | false, false =>
      match hx2 : Dyad.leb x (Dyad.invPow2 n), hy2 : Dyad.leb y (Dyad.invPow2 n) with
      | true, true => exact (Dyad.add_lt_add_right_iff _ _ _).mpr ((Dyad.dbl_lt_dbl_iff x y).mpr h)
      | false, false =>
          exact (Dyad.lt_congr (Dyad.addInt_one_eqv_addOne x) (Dyad.addInt_one_eqv_addOne y)).mp
            ((Dyad.addInt_lt_addInt_iff x y 1).mpr h)
      | true, false =>
          have hfx : Dyad.Le (Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)) (Dyad.onePlusInvPow2 n) :=
            (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.add_dbl_invPow2_oneMinus n)).mp
              ((Dyad.add_le_add_right_iff _ _ _).mpr ((Dyad.dbl_le_dbl_iff _ _).mpr (Dyad.leb_true_iff.mp hx2)))
          have hfy : Dyad.Lt (Dyad.onePlusInvPow2 n) (Dyad.addOne y) :=
            (Dyad.lt_congr (Dyad.eqv_trans (Dyad.addInt_one_eqv_addOne _) (Dyad.addOne_invPow2 n))
              (Dyad.addInt_one_eqv_addOne y)).mp ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr (Dyad.leb_false_iff.mp hy2))
          exact Dyad.lt_of_le_of_lt hfx hfy
      | false, true =>
          exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx2) h) (Dyad.leb_true_iff.mp hy2))

private theorem psiFwd_pos (n : Nat) {x : Dyad} (h : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (psiFwd n x) := by
  unfold psiFwd
  match h1 : Dyad.leb x (Dyad.invPow2 (n + 1)) with
  | true => exact Dyad.mulPow2_pos (n + 1) h
  | false =>
      match h2 : Dyad.leb x (Dyad.invPow2 n) with
      | true =>
          have hy_gt : Dyad.Lt Dyad.one (Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)) :=
            (Dyad.lt_congr (Dyad.add_dbl_invPow2_succ_oneMinus n) (Dyad.eqv_refl _)).mp
              ((Dyad.add_lt_add_right_iff _ _ _).mpr ((Dyad.dbl_lt_dbl_iff _ _).mpr (Dyad.leb_false_iff.mp h1)))
          exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) hy_gt
      | false =>
          have hy_gt : Dyad.Lt (Dyad.onePlusInvPow2 n) (Dyad.addOne x) :=
            (Dyad.lt_congr (Dyad.eqv_trans (Dyad.addInt_one_eqv_addOne _) (Dyad.addOne_invPow2 n))
              (Dyad.addInt_one_eqv_addOne x)).mp ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr (Dyad.leb_false_iff.mp h2))
          exact Dyad.lt_trans (Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) (Dyad.one_lt_onePlusInvPow2 n)) hy_gt

private theorem psiInv_pos (n : Nat) {y : Dyad} (h : Dyad.Lt Dyad.zero y) : Dyad.Lt Dyad.zero (psiInv n y) := by
  unfold psiInv
  match h1 : Dyad.leb y Dyad.one with
  | true => exact Dyad.divPow2_pos (n + 1) h
  | false =>
      match h2 : Dyad.leb y (Dyad.onePlusInvPow2 n) with
      | true =>
          have hz_gt : Dyad.Lt (Dyad.invPow2 (n + 1)) (Dyad.half (Dyad.sub y (Dyad.oneMinusInvPow2 n))) := by
            rw [← Dyad.dbl_lt_dbl_iff]
            refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.dbl_half _))).mp ?_
            rw [← Dyad.add_lt_iff]
            exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.add_dbl_invPow2_succ_oneMinus n)) (Dyad.eqv_refl _)).mp
              (Dyad.leb_false_iff.mp h1)
          exact Dyad.lt_trans (Dyad.invPow2_pos (n + 1)) hz_gt
      | false =>
          have hsub_gt : Dyad.Lt (Dyad.invPow2 n) (Dyad.subOne y) :=
            (Dyad.lt_congr (Dyad.eqv_trans (Dyad.addInt_negOne_eqv_subOne _) (Dyad.subOne_onePlusInvPow2 n))
              (Dyad.addInt_negOne_eqv_subOne y)).mp ((Dyad.addInt_lt_addInt_iff _ _ (-1)).mpr (Dyad.leb_false_iff.mp h2))
          exact Dyad.lt_trans (Dyad.invPow2_pos n) hsub_gt

def psi (n : Nat) : DyadHomeo where
  fwd := psiFwd n
  inv := psiInv n
  fwd_congr := psiFwd_congr n
  inv_congr := psiInv_congr n
  fwd_inv := psiFwd_psiInv n
  inv_fwd := psiInv_psiFwd n
  fwd_mono := psiFwd_mono n
  fwd_pos := psiFwd_pos n
  inv_pos := psiInv_pos n

def psi11 (a b : Nat) : DyadHomeo := DyadHomeo.comp (DyadHomeo.invHomeo (psi a)) (psi b)

theorem psi_potBandOK (n : Nat) :
    PotBandOK 0 1 (psi n) ∧ Dyad.Eqv ((psi n).fwd Dyad.one) Dyad.two ∧
    DyadHomeo.HomeoEqv (DyadHomeo.nativeBetaBridge (psi n)) (DyadHomeo.bfBridge (psi n)) := by
  have hp : PotBandOK 0 1 (psi n) := by
    refine ⟨by decide, fun x _ h1x => ?_⟩
    change Dyad.Eqv (psiFwd n x) (Dyad.addInt x ((1 : Int) - 0))
    have h10 : ((1 : Int) - 0) = 1 := rfl
    rw [h10]; unfold psiFwd
    match hx1 : Dyad.leb x (Dyad.invPow2 (n + 1)) with
    | true =>
        have hlt := Dyad.lt_of_lt_of_le (Dyad.invPow2_succ_lt n) (Dyad.invPow2_le_one n)
        exact False.elim (Dyad.not_le_of_lt hlt (Dyad.le_trans h1x (Dyad.leb_true_iff.mp hx1)))
    | false =>
        simp only [ite_false, Bool.false_eq_true]
        match hx2 : Dyad.leb x (Dyad.invPow2 n) with
        | true =>
            have hxeq := Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp hx2) (Dyad.le_trans (Dyad.invPow2_le_one n) h1x)
            have hl := Dyad.eqv_trans (Dyad.add_congr (Dyad.dbl_congr hxeq) (Dyad.eqv_refl _)) (Dyad.add_dbl_invPow2_oneMinus n)
            have hr := Dyad.eqv_trans (Dyad.addInt_one_eqv_addOne x)
              (Dyad.eqv_trans (Dyad.addOne_congr hxeq) (Dyad.addOne_invPow2 n))
            exact Dyad.eqv_trans hl (Dyad.eqv_symm hr)
        | false => exact Dyad.eqv_symm (Dyad.addInt_one_eqv_addOne x)
  have h1 := ((theorem_potBandOK_o1_highray hp).2.2 rfl).1
  have hnb : DyadHomeo.HomeoEqv (DyadHomeo.nativeBetaBridge (psi n)) (DyadHomeo.bfBridge (psi n)) := by
    unfold DyadHomeo.nativeBetaBridge
    have hgt1 : Dyad.Lt Dyad.one ((psi n).fwd Dyad.one) :=
      (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp (by decide : Dyad.Lt Dyad.one Dyad.two)
    rw [Dyad.leb_false_iff.mpr hgt1]; simp only [ite_false, Bool.false_eq_true]
    exact DyadHomeo.homeoEqv_refl _
  exact ⟨hp, h1, hnb⟩

theorem psi11_at_one (a b : Nat) :
    (a = b → Dyad.Eqv ((psi11 a b).fwd Dyad.one) Dyad.one) ∧
    (b < a → Dyad.Eqv ((psi11 a b).fwd Dyad.one) (Dyad.invPow2 (a - b)) ∧
             Dyad.Lt ((psi11 a b).fwd Dyad.one) Dyad.one) ∧
    (a < b → Dyad.Lt Dyad.one ((psi11 a b).fwd Dyad.one)) := by
  have hinv1 : Dyad.Eqv (psiInv a Dyad.one) (Dyad.invPow2 (a + 1)) := by
    unfold psiInv; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]; exact Dyad.divPow2_one (a + 1)
  have hgeval : Dyad.Eqv ((psi11 a b).fwd Dyad.one) (psiFwd b (Dyad.invPow2 (a + 1))) :=
    (psi b).fwd_congr hinv1
  refine ⟨?_, ?_, ?_⟩
  · intro hab; subst hab
    refine Dyad.eqv_trans hgeval ?_
    unfold psiFwd; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]; exact Dyad.mulPow2_invPow2 (a + 1)
  · intro hba
    have hlt : Dyad.Lt (Dyad.invPow2 (a + 1)) (Dyad.invPow2 (b + 1)) := Dyad.invPow2_lt_invPow2_iff.mpr (by omega)
    have heq : Dyad.Eqv ((psi11 a b).fwd Dyad.one) (Dyad.invPow2 (a - b)) := by
      refine Dyad.eqv_trans hgeval ?_
      unfold psiFwd; rw [Dyad.leb_true_iff.mpr (Dyad.le_of_lt hlt)]; simp only [ite_true]
      unfold Dyad.Eqv Dyad.mulPow2 Dyad.invPow2; dsimp only
      have hsplit : (b + 1) + (a - b) = a + 1 := by omega
      simp only [Int.mul_one, Int.one_mul]; rw [← Dyad.pow2_add_int, hsplit]
    have hlt1 : Dyad.Lt ((psi11 a b).fwd Dyad.one) Dyad.one :=
      (Dyad.lt_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp
        (Dyad.invPow2_lt_invPow2_iff.mpr (by omega : 0 < a - b))
    exact ⟨heq, hlt1⟩
  · intro hab
    have hgt : Dyad.Lt (Dyad.invPow2 (b + 1)) (Dyad.invPow2 (a + 1)) := Dyad.invPow2_lt_invPow2_iff.mpr (by omega)
    have h1 := (psi b).fwd_mono hgt
    have ha : Dyad.Eqv ((psi b).fwd (Dyad.invPow2 (b + 1))) Dyad.one := by
      change Dyad.Eqv (psiFwd b (Dyad.invPow2 (b + 1))) Dyad.one
      unfold psiFwd; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]; exact Dyad.mulPow2_invPow2 (b + 1)
    exact (Dyad.lt_congr ha (Dyad.eqv_symm hgeval)).mp h1

theorem not_psi11_of_fixes_one_nonid {w : DyadHomeo}
    (h1 : Dyad.Eqv (w.fwd Dyad.one) Dyad.one) (hneq : ¬ DyadHomeo.HomeoEqv w DyadHomeo.id) :
    ∀ a b : Nat, ¬ DyadHomeo.HomeoEqv w (psi11 a b) := by
  intro a b heqv
  have hw1 : Dyad.Eqv ((psi11 a b).fwd Dyad.one) Dyad.one :=
    Dyad.eqv_trans (Dyad.eqv_symm (heqv Dyad.one (by decide))) h1
  have hab : a = b := by
    by_cases hlt : b < a
    · exact False.elim (Dyad.lt_irrefl ((Dyad.lt_congr hw1 (Dyad.eqv_refl _)).mp ((psi11_at_one a b).2.1 hlt).2))
    · by_cases hgt : a < b
      · exact False.elim (Dyad.lt_irrefl ((Dyad.lt_congr (Dyad.eqv_refl _) hw1).mp ((psi11_at_one a b).2.2 hgt)))
      · omega
  subst hab
  exact hneq (DyadHomeo.homeoEqv_trans heqv (DyadHomeo.comp_inv_left (psi a)))

theorem psi11_sevenQuarters_ge_threeHalves {a b : Nat} (ha2 : 2 ≤ a) :
    Dyad.Le Dyad.threeHalves ((psi11 a b).fwd Dyad.sevenQuarters) := by
  have hgt1 : Dyad.Lt Dyad.one Dyad.sevenQuarters := by decide
  have hgt2 : Dyad.Lt (Dyad.onePlusInvPow2 a) Dyad.sevenQuarters :=
    Dyad.lt_of_le_of_lt (Dyad.onePlusInvPow2_le_fiveQuarters ha2) (by decide : Dyad.Lt ⟨5, 2⟩ Dyad.sevenQuarters)
  have hinv : Dyad.Eqv (psiInv a Dyad.sevenQuarters) Dyad.threeQuarters := by
    unfold psiInv; rw [Dyad.leb_false_iff.mpr hgt1, Dyad.leb_false_iff.mpr hgt2]
    simp only [ite_false, Bool.false_eq_true]; decide
  have hev : Dyad.Eqv ((psi11 a b).fwd Dyad.sevenQuarters) (psiFwd b Dyad.threeQuarters) :=
    (psi b).fwd_congr hinv
  refine (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hev)).mp ?_
  unfold psiFwd
  have hgt_half : Dyad.Lt (Dyad.invPow2 (b + 1)) Dyad.threeQuarters :=
    Dyad.lt_of_le_of_lt (Dyad.invPow2_le_invPow2_iff.mpr (by omega : 1 ≤ b + 1))
      (by decide : Dyad.Lt (Dyad.invPow2 1) Dyad.threeQuarters)
  rw [Dyad.leb_false_iff.mpr hgt_half]; simp only [ite_false, Bool.false_eq_true]
  cases b with
  | zero =>
      have hle0 : Dyad.Le Dyad.threeQuarters (Dyad.invPow2 0) := by decide
      rw [Dyad.leb_true_iff.mpr hle0]; simp only [ite_true]; decide
  | succ k =>
      have hgt_k : Dyad.Lt (Dyad.invPow2 (k + 1)) Dyad.threeQuarters :=
        Dyad.lt_of_le_of_lt (Dyad.invPow2_le_invPow2_iff.mpr (by omega : 1 ≤ k + 1))
          (by decide : Dyad.Lt (Dyad.invPow2 1) Dyad.threeQuarters)
      rw [Dyad.leb_false_iff.mpr hgt_k]; simp only [ite_false, Bool.false_eq_true]; decide

-- =============================================================================
-- SECTION 3: Exact `d_max = 2` 3-Level Graded Band-Monoid (`PotLevel ∈ {0,1,2}`)
--            & 9-Class `BF` + `NB` Feedback Dependency Matrix
-- =============================================================================

inductive PotLevel where
  | l0 : PotLevel
  | l1 : PotLevel
  | l2 : PotLevel
  deriving DecidableEq, Repr

namespace PotLevel

def toNat : PotLevel → Nat
  | .l0 => 0
  | .l1 => 1
  | .l2 => 2

def ofNatCap2 : Nat → PotLevel
  | 0 => .l0
  | 1 => .l1
  | _ => .l2

theorem toNat_le_two (p : PotLevel) : p.toNat ≤ 2 := by cases p <;> decide

theorem ofNatCap2_toNat (n : Nat) (hn : n ≤ 2) : (ofNatCap2 n).toNat = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => omega

end PotLevel

structure Class2 where
  src : PotLevel
  tgt : PotLevel
  deriving DecidableEq, Repr

namespace Class2

def bandR (c : Class2) : Int := (c.src.toNat : Int) + 1
def bandDelta (c : Class2) : Int := (c.tgt.toNat : Int) - (c.src.toNat : Int)

def all9 : List Class2 :=
  [.mk .l0 .l0, .mk .l0 .l1, .mk .l0 .l2,
   .mk .l1 .l0, .mk .l1 .l1, .mk .l1 .l2,
   .mk .l2 .l0, .mk .l2 .l1, .mk .l2 .l2]

def isPNQueryClass (c : Class2) : Bool := c.src != .l0 && c.tgt != .l0

def Satisfies (c : Class2) (w : DyadHomeo) : Prop :=
  PotBandOK c.src.toNat c.tgt.toNat w

theorem bandR_le_three (c : Class2) : 1 ≤ c.bandR ∧ c.bandR ≤ 3 := by
  cases c with | mk s t => cases s <;> cases t <;> decide

theorem bandDelta_bounds (c : Class2) : -2 ≤ c.bandDelta ∧ c.bandDelta ≤ 2 := by
  cases c with | mk s t => cases s <;> cases t <;> decide

theorem pnQuery_delta_bounds (c : Class2) (h : c.isPNQueryClass = true) :
    -1 ≤ c.bandDelta ∧ c.bandDelta ≤ 1 := by
  cases c with | mk s t => cases s <;> cases t <;> simp [isPNQueryClass] at h <;> decide

/-- Exact 1-step dependency matrix `feedsTo cIn cOut` across the 9 `d_max = 2` classes. -/
def feedsTo (cIn cOut : Class2) : Bool :=
  (cIn.src == .l0 && cOut.src == .l1 && cIn.tgt == cOut.tgt) ||
  (cIn.src == .l1 && cOut.src == .l2 && cIn.tgt == cOut.tgt) ||
  (cIn.src == cOut.tgt && cIn.tgt == cOut.src) ||
  (cIn.src == cOut.src || cIn.tgt == cOut.tgt) ||
  (cIn.src == .l0 && cOut.src != .l0 && cOut.tgt == .l1) ||
  (cIn.src == .l1 && cOut.src != .l0 && cOut.tgt == .l2)

/-- Strict downward back-propagation channel: a `φ = 2` class directly feeding a `φ ≤ 1` class! -/
def isDownwardChannel (c2 cLow : Class2) : Bool :=
  (c2.src == .l2 || c2.tgt == .l2) && cLow.src != .l2 && cLow.tgt != .l2 && feedsTo c2 cLow

theorem theorem_class2_rules_sound :
    (∀ (b : PotLevel) (w : DyadHomeo), Satisfies ⟨.l0, b⟩ w →
      IntBand 1 (b.toNat : Int) w ∧
      Dyad.Eqv (w.fwd Dyad.one) (Dyad.ofInt ((b.toNat : Int) + 1)) ∧
      (Dyad.Le (w.fwd Dyad.one) Dyad.one ↔ b = .l0)) ∧
    (∀ (b : PotLevel) (w : DyadHomeo), Satisfies ⟨.l1, b⟩ w → IntBand 2 ((b.toNat : Int) - 1) w) ∧
    (∀ (b : PotLevel) (w : DyadHomeo), Satisfies ⟨.l2, b⟩ w → IntBand 3 ((b.toNat : Int) - 2) w) ∧
    (∀ (b : PotLevel) (w : DyadHomeo), Satisfies ⟨.l0, b⟩ w →
      Satisfies ⟨.l1, b⟩ (DyadHomeo.bfBridge w) ∧ Satisfies ⟨.l1, b⟩ (DyadHomeo.nbBridgeTrue w)) ∧
    (∀ (b : PotLevel) (w : DyadHomeo), Satisfies ⟨.l1, b⟩ w →
      Satisfies ⟨.l2, b⟩ (DyadHomeo.bfBridge w) ∧ Satisfies ⟨.l2, b⟩ (DyadHomeo.nbBridgeTrue w)) ∧
    (∀ (s b : PotLevel) (wb w : DyadHomeo), Satisfies ⟨s, b⟩ wb → Satisfies ⟨.l0, b⟩ w →
      Satisfies ⟨s, .l1⟩ (DyadHomeo.lnWeight wb w)) ∧
    (∀ (s b : PotLevel) (wb w : DyadHomeo), Satisfies ⟨s, b⟩ wb → Satisfies ⟨.l1, b⟩ w →
      Satisfies ⟨s, .l2⟩ (DyadHomeo.lnWeight wb w)) ∧
    (∀ (a m b : PotLevel) (w1 w2 : DyadHomeo), Satisfies ⟨a, m⟩ w1 → Satisfies ⟨m, b⟩ w2 →
      Satisfies ⟨a, b⟩ (DyadHomeo.comp w1 w2)) ∧
    (∀ (a b : PotLevel) (w : DyadHomeo), Satisfies ⟨a, b⟩ w →
      Satisfies ⟨b, a⟩ (DyadHomeo.invHomeo w)) ∧
    (∀ (s1 s2 m1 m2 : PotLevel) (wa we wb : DyadHomeo),
      Satisfies ⟨s1, m1⟩ wa → Satisfies ⟨m1, m2⟩ we → Satisfies ⟨s2, m2⟩ wb →
      Satisfies ⟨s1, s2⟩ (DyadHomeo.pnQuery wa we wb)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b w hs
    have hpart := (theorem_potBandOK_o1_highray hs).2.2 rfl
    have h1 : IntBand 1 (b.toNat : Int) w := by
      unfold Satisfies PotBandOK at hs
      have h0 : ((PotLevel.l0.toNat : Int) + 1) = 1 := rfl
      have hd : ((b.toNat : Int) - (PotLevel.l0.toNat : Int)) = (b.toNat : Int) := by cases b <;> decide
      rw [h0, hd] at hs; exact hs
    refine ⟨h1, hpart.1, ?_⟩
    rw [hpart.2]; cases b <;> simp [PotLevel.toNat]
  · intro b w hs; exact hs
  · intro b w hs; exact hs
  · intro b w hs; exact ⟨potBandOK_bfBridge hs, potBandOK_nbBridgeTrue hs⟩
  · intro b w hs; exact ⟨potBandOK_bfBridge hs, potBandOK_nbBridgeTrue hs⟩
  · intro s b wb w hwb hw; exact potBandOK_lnWeight hwb hw
  · intro s b wb w hwb hw; exact potBandOK_lnWeight hwb hw
  · intro a m b w1 w2 h1 h2; exact potBandOK_comp h1 h2
  · intro a b w hs; exact potBandOK_inv hs
  · intro s1 s2 m1 m2 wa we wb ha he hb; exact potBandOK_pnQuery ha he hb

end Class2

-- =============================================================================
-- SECTION 4: Unified `BF` + `NB` `OpNet` Semantics & Exact `d_max = 2` Witnesses
-- =============================================================================

inductive DBTerm where
  | var : Nat → DBTerm
  | lam : DBTerm → DBTerm
  | app : DBTerm → DBTerm → DBTerm
  deriving DecidableEq, Repr

def lamDepthAt (d : Nat) : DBTerm → Nat
  | .var _ => d
  | .lam body => lamDepthAt (d + 1) body
  | .app f a => max (lamDepthAt d f) (lamDepthAt d a)

def lamDepth (t : DBTerm) : Nat := lamDepthAt 0 t

def astSize : DBTerm → Nat
  | .var _ => 1
  | .lam b => 1 + astSize b
  | .app f a => 1 + astSize f + astSize a

def isClosedAt (d : Nat) : DBTerm → Bool
  | .var i => decide (i < d)
  | .lam body => isClosedAt (d + 1) body
  | .app f a => isClosedAt d f && isClosedAt d a

def isClosed (t : DBTerm) : Prop := isClosedAt 0 t = true

instance decIsClosed (t : DBTerm) : Decidable (isClosed t) :=
  inferInstanceAs (Decidable (isClosedAt 0 t = true))

theorem lamDepthAt_ge (d : Nat) (t : DBTerm) : d ≤ lamDepthAt d t := by
  induction t generalizing d with
  | var _ => exact Nat.le_refl d
  | lam body ih => exact Nat.le_trans (Nat.le_succ d) (ih (d + 1))
  | app f _ ihf _ => exact Nat.le_trans (ihf d) (Nat.le_max_left _ _)

theorem theorem_no_closed_depth0_term (t : DBTerm) (hc : isClosed t) : 1 ≤ lamDepth t := by
  cases t with
  | var i => simp [isClosed, isClosedAt] at hc
  | lam body => exact lamDepthAt_ge 1 body
  | app f a =>
      have hf : isClosed f := by
        unfold isClosed at hc ⊢; simp only [isClosedAt] at hc
        cases h1 : isClosedAt 0 f with
        | true => rfl
        | false => rw [h1] at hc; simp at hc
      exact Nat.le_trans (theorem_no_closed_depth0_term f hf) (Nat.le_max_left _ _)

structure PotEdge where
  src : Nat
  tgt : Nat
  w : DyadHomeo

structure FanEdge where
  originId : Nat
  src : Nat
  tgt : Nat
  w : DyadHomeo

structure OpNetState where
  edges : List PotEdge
  fanWeights : List FanEdge

def PotEdgeWF (dMax : Nat) (e : PotEdge) : Prop :=
  e.src ≤ dMax ∧ e.tgt ≤ dMax ∧ PotBandOK e.src e.tgt e.w

def FanEdgeWF (dMax : Nat) (f : FanEdge) : Prop :=
  1 ≤ f.src ∧ f.src ≤ dMax ∧ f.tgt ≤ dMax ∧ PotBandOK f.src f.tgt f.w

def OpNetWF (dMax : Nat) (s : OpNetState) : Prop :=
  (∀ e, e ∈ s.edges → PotEdgeWF dMax e) ∧
  (∀ f, f ∈ s.fanWeights → FanEdgeWF dMax f) ∧
  (∀ f1 f2, f1 ∈ s.fanWeights → f2 ∈ s.fanWeights → f1.originId = f2.originId → f1.src = f2.src)

def compileEdgesAt (d : Nat) : DBTerm → List PotEdge
  | .var i => if i < d then [⟨d - i, d, DyadHomeo.raise0 i⟩] else []
  | .lam body => ⟨d + 1, d + 1, DyadHomeo.id⟩ :: compileEdgesAt (d + 1) body
  | .app f a => ⟨d, d, DyadHomeo.id⟩ :: ⟨d, d, DyadHomeo.id⟩ :: (compileEdgesAt d f ++ compileEdgesAt d a)

def compileFansAt (d : Nat) : DBTerm → List FanEdge
  | .var _ => []
  | .lam body => compileFansAt (d + 1) body
  | .app f a =>
      ((List.range d).map (fun j => ⟨d - j, d - j, d, DyadHomeo.raise0 j⟩)) ++
      (compileFansAt d f ++ compileFansAt d a)

def compileOpNet (t : DBTerm) : OpNetState :=
  { edges := ⟨0, 0, DyadHomeo.id⟩ :: compileEdgesAt 0 t
    fanWeights := compileFansAt 0 t }

theorem compileEdgesAt_wf (d dMax : Nat) (t : DBTerm) (hd : lamDepthAt d t ≤ dMax) :
    ∀ e, e ∈ compileEdgesAt d t → PotEdgeWF dMax e := by
  induction t generalizing d with
  | var i =>
      intro e he; simp only [compileEdgesAt] at he
      split at he
      · rename_i hilt
        simp only [List.mem_singleton] at he; subst he
        have hdle : d ≤ dMax := by simpa [lamDepthAt] using hd
        dsimp only [PotEdgeWF]
        refine ⟨by omega, hdle, ?_⟩
        have hadd : (d - i) + i = d := by omega
        have hp := potBandOK_raise0 (d - i) i
        rw [hadd] at hp; exact hp
      · simp at he
  | lam body ih =>
      intro e he; simp only [compileEdgesAt, List.mem_cons] at he
      have hd1 : d + 1 ≤ lamDepthAt (d + 1) body := lamDepthAt_ge (d + 1) body
      have hbody : lamDepthAt (d + 1) body ≤ dMax := by simpa [lamDepthAt] using hd
      rcases he with rfl | hmem
      · dsimp only [PotEdgeWF]; exact ⟨by omega, by omega, potBandOK_id (d + 1)⟩
      · exact ih (d + 1) hbody e hmem
  | app f a ihf iha =>
      intro e he; simp only [compileEdgesAt, List.mem_cons, List.mem_append] at he
      have hfle : lamDepthAt d f ≤ dMax := Nat.le_trans (Nat.le_max_left _ _) (by simpa [lamDepthAt] using hd)
      have hale : lamDepthAt d a ≤ dMax := Nat.le_trans (Nat.le_max_right _ _) (by simpa [lamDepthAt] using hd)
      have hdle : d ≤ dMax := Nat.le_trans (lamDepthAt_ge d f) hfle
      rcases he with rfl | rfl | hf | ha
      · exact ⟨hdle, hdle, potBandOK_id d⟩
      · exact ⟨hdle, hdle, potBandOK_id d⟩
      · exact ihf d hfle e hf
      · exact iha d hale e ha

theorem compileFansAt_wf (d dMax : Nat) (t : DBTerm) (hd : lamDepthAt d t ≤ dMax) :
    ∀ f, f ∈ compileFansAt d t → FanEdgeWF dMax f ∧ f.originId = f.src := by
  induction t generalizing d with
  | var _ => intro f hf; simp [compileFansAt] at hf
  | lam body ih => intro f hf; exact ih (d + 1) (by simpa [lamDepthAt] using hd) f hf
  | app g a ihg iha =>
      intro f hf; simp only [compileFansAt, List.mem_append, List.mem_map, List.mem_range] at hf
      have hgle : lamDepthAt d g ≤ dMax := Nat.le_trans (Nat.le_max_left _ _) (by simpa [lamDepthAt] using hd)
      have hale : lamDepthAt d a ≤ dMax := Nat.le_trans (Nat.le_max_right _ _) (by simpa [lamDepthAt] using hd)
      have hdle : d ≤ dMax := Nat.le_trans (lamDepthAt_ge d g) hgle
      rcases hf with ⟨j, hjlt, rfl⟩ | hg | ha
      · dsimp only [FanEdgeWF]
        refine ⟨⟨by omega, by omega, hdle, ?_⟩, rfl⟩
        have hadd : (d - j) + j = d := by omega
        have hp := potBandOK_raise0 (d - j) j
        rw [hadd] at hp; exact hp
      · exact ihg d hgle f hg
      · exact iha d hale f ha

theorem compileOpNet_wf (t : DBTerm) (dMax : Nat) (hdepth : lamDepth t ≤ dMax) :
    OpNetWF dMax (compileOpNet t) := by
  have hfans := compileFansAt_wf 0 dMax t hdepth
  refine ⟨?_, fun f hf => (hfans f hf).1, ?_⟩
  · intro e he; simp only [compileOpNet, List.mem_cons] at he
    rcases he with rfl | hmem
    · dsimp only [PotEdgeWF]; exact ⟨by omega, by omega, potBandOK_id 0⟩
    · exact compileEdgesAt_wf 0 dMax t hdepth e hmem
  · intro f1 f2 h1 h2 heq
    have e1 := (hfans f1 h1).2; have e2 := (hfans f2 h2).2; omega

inductive OpMode where
  | bf : OpMode
  | nb : OpMode
  deriving DecidableEq, Repr

inductive OpStep (mode : OpMode) (dMax : Nat) : OpNetState → OpNetState → Prop where
  | beta_LA_bf (s : OpNetState) (e : PotEdge) (hmode : mode = .bf)
      (he : e ∈ s.edges) (hdL : e.src + 1 ≤ dMax) :
      OpStep mode dMax s { edges := ⟨e.src + 1, e.tgt, DyadHomeo.bfBridge e.w⟩ :: s.edges, fanWeights := s.fanWeights }
  | beta_LA_nb_true (s : OpNetState) (e : PotEdge) (hmode : mode = .nb)
      (he : e ∈ s.edges) (hdL : e.src + 1 ≤ dMax) (hle1 : Dyad.Le (e.w.fwd Dyad.one) Dyad.one) :
      OpStep mode dMax s { edges := ⟨e.src + 1, e.tgt, DyadHomeo.nbBridgeTrue e.w⟩ :: s.edges, fanWeights := s.fanWeights }
  | beta_LA_nb_false (s : OpNetState) (e : PotEdge) (hmode : mode = .nb)
      (he : e ∈ s.edges) (hdL : e.src + 1 ≤ dMax) (hgt1 : Dyad.Lt Dyad.one (e.w.fwd Dyad.one)) :
      OpStep mode dMax s { edges := ⟨e.src + 1, e.tgt, DyadHomeo.bfBridge e.w⟩ :: s.edges, fanWeights := s.fanWeights }
  | dup_lam_LN (s : OpNetState) (e : PotEdge) (fw : FanEdge)
      (he : e ∈ s.edges) (hfw : fw ∈ s.fanWeights) (hmatch : fw.tgt = e.tgt) (hdL : e.src + 1 ≤ dMax) :
      OpStep mode dMax s
        { edges := e :: s.edges
          fanWeights := ⟨fw.originId, fw.src, e.src + 1, DyadHomeo.lnWeight fw.w e.w⟩ :: s.fanWeights }
  | dup_comm_PN (s : OpNetState) (e : PotEdge) (fa fb : FanEdge)
      (he : e ∈ s.edges) (hfa : fa ∈ s.fanWeights) (hfb : fb ∈ s.fanWeights)
      (hma : fa.tgt = e.src) (hmb : fb.tgt = e.tgt) :
      OpStep mode dMax s
        { edges := e :: s.edges
          fanWeights :=
            ⟨fb.originId, fb.src, e.src, DyadHomeo.comp fb.w (DyadHomeo.invHomeo e.w)⟩ ::
            ⟨fa.originId, fa.src, e.tgt, DyadHomeo.comp fa.w e.w⟩ :: s.fanWeights }
  | dup_app_PA (s : OpNetState) (e : PotEdge) (fa : FanEdge)
      (he : e ∈ s.edges) (hfa : fa ∈ s.fanWeights) (hma : fa.tgt = e.src) :
      OpStep mode dMax s
        { edges := e :: s.edges
          fanWeights := ⟨fa.originId, fa.src, e.tgt, DyadHomeo.comp fa.w e.w⟩ :: s.fanWeights }
  | ann_HK_PN (s : OpNetState) (e : PotEdge) (he : e ∈ s.edges) :
      OpStep mode dMax s { edges := e :: s.edges, fanWeights := s.fanWeights }
  | comm_LK_H_PK (s : OpNetState) (d : Nat) (hd : d ≤ dMax) :
      OpStep mode dMax s { edges := ⟨d, d, DyadHomeo.id⟩ :: s.edges, fanWeights := s.fanWeights }
  | era_plus_minus (s : OpNetState) (d : Nat) (hd : d ≤ dMax) :
      OpStep mode dMax s { edges := ⟨d, d, DyadHomeo.id⟩ :: s.edges, fanWeights := s.fanWeights }
  | splice_comp (s : OpNetState) (e1 e2 : PotEdge)
      (h1 : e1 ∈ s.edges) (h2 : e2 ∈ s.edges) (hm : e1.tgt = e2.src) :
      OpStep mode dMax s { edges := ⟨e1.src, e2.tgt, DyadHomeo.comp e1.w e2.w⟩ :: s.edges, fanWeights := s.fanWeights }
  | rev_edge (s : OpNetState) (e : PotEdge) (he : e ∈ s.edges) :
      OpStep mode dMax s { edges := ⟨e.tgt, e.src, DyadHomeo.invHomeo e.w⟩ :: s.edges, fanWeights := s.fanWeights }
  | pn_query_probe (s : OpNetState) (fa : FanEdge) (we : PotEdge) (fb : FanEdge)
      (hfa : fa ∈ s.fanWeights) (hwe : we ∈ s.edges) (hfb : fb ∈ s.fanWeights)
      (hm1 : fa.tgt = we.src) (hm2 : fb.tgt = we.tgt) :
      OpStep mode dMax s
        { edges := ⟨fa.src, fb.src, DyadHomeo.pnQuery fa.w we.w fb.w⟩ :: s.edges, fanWeights := s.fanWeights }

inductive OpReach (mode : OpMode) (dMax : Nat) : OpNetState → OpNetState → Nat → Prop where
  | refl (s : OpNetState) : OpReach mode dMax s s 0
  | step {s0 s1 s2 : OpNetState} {u : Nat} :
      OpReach mode dMax s0 s1 u → OpStep mode dMax s1 s2 → OpReach mode dMax s0 s2 (u + 1)

theorem theorem_opStep_preserves_opNetWF {mode : OpMode} {dMax : Nat} {s s' : OpNetState}
    (hwf : OpNetWF dMax s) (hstep : OpStep mode dMax s s') : OpNetWF dMax s' := by
  rcases hwf with ⟨hEdges, hFans, hOrig⟩
  cases hstep with
  | beta_LA_bf e _ he hdL =>
      have hewf := hEdges e he
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ⟨hdL, hewf.2.1, potBandOK_bfBridge hewf.2.2⟩; exact hEdges x hm,
              hFans, hOrig⟩
  | beta_LA_nb_true e _ he hdL _ =>
      have hewf := hEdges e he
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ⟨hdL, hewf.2.1, potBandOK_nbBridgeTrue hewf.2.2⟩; exact hEdges x hm,
              hFans, hOrig⟩
  | beta_LA_nb_false e _ he hdL _ =>
      have hewf := hEdges e he
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ⟨hdL, hewf.2.1, potBandOK_bfBridge hewf.2.2⟩; exact hEdges x hm,
              hFans, hOrig⟩
  | dup_lam_LN e fw he hfw hmatch hdL =>
      have hewf := hEdges e he; have hfwwf := hFans fw hfw
      have hfwpb : PotBandOK fw.src e.tgt fw.w := by rw [← hmatch]; exact hfwwf.2.2.2
      have hln : FanEdgeWF dMax ⟨fw.originId, fw.src, e.src + 1, DyadHomeo.lnWeight fw.w e.w⟩ :=
        ⟨hfwwf.1, hfwwf.2.1, hdL, potBandOK_lnWeight hfwpb hewf.2.2⟩
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm,
              fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hln; exact hFans x hm,
              fun f1 f2 h1 h2 heq => ?_⟩
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact hOrig fw f2 hfw h2' heq
      · exact hOrig f1 fw h1' hfw heq
      · exact hOrig f1 f2 h1' h2' heq
  | dup_comm_PN e fa fb he hfa hfb hma hmb =>
      have hewf := hEdges e he; have hfawf := hFans fa hfa; have hfbwf := hFans fb hfb
      have hapb : PotBandOK fa.src e.src fa.w := by rw [← hma]; exact hfawf.2.2.2
      have hbpb : PotBandOK fb.src e.tgt fb.w := by rw [← hmb]; exact hfbwf.2.2.2
      have hu : FanEdgeWF dMax ⟨fb.originId, fb.src, e.src, DyadHomeo.comp fb.w (DyadHomeo.invHomeo e.w)⟩ :=
        ⟨hfbwf.1, hfbwf.2.1, hewf.1, potBandOK_comp hbpb (potBandOK_inv hewf.2.2)⟩
      have hv : FanEdgeWF dMax ⟨fa.originId, fa.src, e.tgt, DyadHomeo.comp fa.w e.w⟩ :=
        ⟨hfawf.1, hfawf.2.1, hewf.2.1, potBandOK_comp hapb hewf.2.2⟩
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm,
              fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hu
                · rcases List.mem_cons.mp hx' with rfl | hm; exact hv; exact hFans x hm,
              fun f1 f2 h1 h2 heq => ?_⟩
      have h1o : ∃ g, g ∈ s.fanWeights ∧ g.originId = f1.originId ∧ g.src = f1.src := by
        rcases List.mem_cons.mp h1 with rfl | h1'
        · exact ⟨fb, hfb, rfl, rfl⟩
        · rcases List.mem_cons.mp h1' with rfl | hm; exact ⟨fa, hfa, rfl, rfl⟩; exact ⟨f1, hm, rfl, rfl⟩
      have h2o : ∃ g, g ∈ s.fanWeights ∧ g.originId = f2.originId ∧ g.src = f2.src := by
        rcases List.mem_cons.mp h2 with rfl | h2'
        · exact ⟨fb, hfb, rfl, rfl⟩
        · rcases List.mem_cons.mp h2' with rfl | hm; exact ⟨fa, hfa, rfl, rfl⟩; exact ⟨f2, hm, rfl, rfl⟩
      rcases h1o with ⟨g1, hg1, ho1, hs1⟩; rcases h2o with ⟨g2, hg2, ho2, hs2⟩
      rw [← hs1, ← hs2]; exact hOrig g1 g2 hg1 hg2 (by omega)
  | dup_app_PA e fa he hfa hma =>
      have hewf := hEdges e he; have hfawf := hFans fa hfa
      have hapb : PotBandOK fa.src e.src fa.w := by rw [← hma]; exact hfawf.2.2.2
      have hv : FanEdgeWF dMax ⟨fa.originId, fa.src, e.tgt, DyadHomeo.comp fa.w e.w⟩ :=
        ⟨hfawf.1, hfawf.2.1, hewf.2.1, potBandOK_comp hapb hewf.2.2⟩
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm,
              fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hv; exact hFans x hm,
              fun f1 f2 h1 h2 heq => ?_⟩
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact hOrig fa f2 hfa h2' heq
      · exact hOrig f1 fa h1' hfa heq
      · exact hOrig f1 f2 h1' h2' heq
  | ann_HK_PN e he =>
      have hewf := hEdges e he
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm, hFans, hOrig⟩
  | comm_LK_H_PK d hd =>
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ⟨hd, hd, potBandOK_id d⟩; exact hEdges x hm, hFans, hOrig⟩
  | era_plus_minus d hd =>
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ⟨hd, hd, potBandOK_id d⟩; exact hEdges x hm, hFans, hOrig⟩
  | splice_comp e1 e2 h1 h2 hm =>
      have h1wf := hEdges e1 h1; have h2wf := hEdges e2 h2
      have h1pb : PotBandOK e1.src e2.src e1.w := by rw [← hm]; exact h1wf.2.2
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm'; exact ⟨h1wf.1, h2wf.2.1, potBandOK_comp h1pb h2wf.2.2⟩; exact hEdges x hm',
             hFans, hOrig⟩
  | rev_edge e he =>
      have hewf := hEdges e he
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ⟨hewf.2.1, hewf.1, potBandOK_inv hewf.2.2⟩; exact hEdges x hm,
             hFans, hOrig⟩
  | pn_query_probe fa we fb hfa hwe hfb hm1 hm2 =>
      have hfawf := hFans fa hfa; have hwewf := hEdges we hwe; have hfbwf := hFans fb hfb
      have hapb : PotBandOK fa.src we.src fa.w := by rw [← hm1]; exact hfawf.2.2.2
      have hbpb : PotBandOK fb.src we.tgt fb.w := by rw [← hm2]; exact hfbwf.2.2.2
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ⟨hfawf.2.1, hfbwf.2.1, potBandOK_pnQuery hapb hwewf.2.2 hbpb⟩; exact hEdges x hm,
             hFans, hOrig⟩

theorem opReach_preserves_opNetWF {mode : OpMode} {t : DBTerm} {u : Nat} {s : OpNetState}
    (hr : OpReach mode (lamDepth t) (compileOpNet t) s u) : OpNetWF (lamDepth t) s := by
  induction hr with
  | refl => exact compileOpNet_wf t (lamDepth t) (Nat.le_refl _)
  | step _ hstep ih => exact theorem_opStep_preserves_opNetWF ih hstep

theorem theorem_depth2_opnet_nine_class_conservation
    (mode : OpMode) (t : DBTerm) (u : Nat) (s : OpNetState)
    (hd2 : lamDepth t = 2) (hr : OpReach mode 2 (compileOpNet t) s u) :
    (∀ e, e ∈ s.edges →
      let c : Class2 := ⟨PotLevel.ofNatCap2 e.src, PotLevel.ofNatCap2 e.tgt⟩
      Class2.Satisfies c e.w ∧ IntBand 3 c.bandDelta e.w ∧
      -2 ≤ c.bandDelta ∧ c.bandDelta ≤ 2 ∧
      (e.src = 0 → IntBand 1 (e.tgt : Int) e.w ∧
                   Dyad.Eqv (e.w.fwd Dyad.one) (Dyad.ofInt ((e.tgt : Int) + 1)) ∧
                   (Dyad.Le (e.w.fwd Dyad.one) Dyad.one ↔ e.tgt = 0))) ∧
    (∀ fa fb mid, fa ∈ s.fanWeights → fb ∈ s.fanWeights → mid ∈ s.edges →
      fa.tgt = mid.src → fb.tgt = mid.tgt →
      let c : Class2 := ⟨PotLevel.ofNatCap2 fa.src, PotLevel.ofNatCap2 fb.src⟩
      c.isPNQueryClass = true ∧
      Class2.Satisfies c (DyadHomeo.pnQuery fa.w mid.w fb.w) ∧
      IntBand 3 c.bandDelta (DyadHomeo.pnQuery fa.w mid.w fb.w) ∧
      -1 ≤ c.bandDelta ∧ c.bandDelta ≤ 1) := by
  have hr' : OpReach mode (lamDepth t) (compileOpNet t) s u := by rw [hd2]; exact hr
  have hwf := opReach_preserves_opNetWF hr'
  rw [hd2] at hwf
  refine ⟨fun e he => ?_, fun fa fb mid hfa hfb hmid hm1 hm2 => ?_⟩
  · have hew := hwf.1 e he
    let c : Class2 := ⟨PotLevel.ofNatCap2 e.src, PotLevel.ofNatCap2 e.tgt⟩
    have hs1 : c.src.toNat = e.src := PotLevel.ofNatCap2_toNat e.src hew.1
    have hs2 : c.tgt.toNat = e.tgt := PotLevel.ofNatCap2_toNat e.tgt hew.2.1
    have hsat : Class2.Satisfies c e.w := by unfold Class2.Satisfies; rw [hs1, hs2]; exact hew.2.2
    have hb3 : IntBand 3 c.bandDelta e.w := by
      unfold Class2.bandDelta; rw [hs1, hs2]; exact intBand_mono (by have := hew.1; omega) hew.2.2
    have hdb := Class2.bandDelta_bounds c
    refine ⟨hsat, hb3, hdb.1, hdb.2, fun h0 => ?_⟩
    have hpart := (theorem_potBandOK_o1_highray hew.2.2).2.2 h0
    have h1 : IntBand 1 (e.tgt : Int) e.w := by
      have hp := hew.2.2; unfold PotBandOK at hp; rw [h0] at hp
      have ha0 : (((0 : Nat) : Int) + 1) = 1 := rfl
      have hd0 : ((e.tgt : Int) - ((0 : Nat) : Int)) = (e.tgt : Int) := by omega
      rw [ha0, hd0] at hp; exact hp
    exact ⟨h1, hpart.1, hpart.2⟩
  · have hfawf := hwf.2.1 fa hfa; have hfbwf := hwf.2.1 fb hfb; have hmidwf := hwf.1 mid hmid
    let c : Class2 := ⟨PotLevel.ofNatCap2 fa.src, PotLevel.ofNatCap2 fb.src⟩
    have hs1 : c.src.toNat = fa.src := PotLevel.ofNatCap2_toNat fa.src hfawf.2.1
    have hs2 : c.tgt.toNat = fb.src := PotLevel.ofNatCap2_toNat fb.src hfbwf.2.1
    have hispn : c.isPNQueryClass = true := by
      have ha1 := hfawf.1; have ha2 := hfawf.2.1; have hb1 := hfbwf.1; have hb2 := hfbwf.2.1
      have hca : PotLevel.ofNatCap2 fa.src ≠ .l0 := by intro h; have := congrArg PotLevel.toNat h; rw [hs1] at this; dsimp only [PotLevel.toNat] at this; omega
      have hcb : PotLevel.ofNatCap2 fb.src ≠ .l0 := by intro h; have := congrArg PotLevel.toNat h; rw [hs2] at this; dsimp only [PotLevel.toNat] at this; omega
      cases h1 : PotLevel.ofNatCap2 fa.src <;> cases h2 : PotLevel.ofNatCap2 fb.src <;>
        simp [c, Class2.isPNQueryClass, h1, h2] at hca hcb ⊢
    have hapb : PotBandOK fa.src mid.src fa.w := by rw [← hm1]; exact hfawf.2.2.2
    have hbpb : PotBandOK fb.src mid.tgt fb.w := by rw [← hm2]; exact hfbwf.2.2.2
    have hqpb := potBandOK_pnQuery hapb hmidwf.2.2 hbpb
    have hsat : Class2.Satisfies c (DyadHomeo.pnQuery fa.w mid.w fb.w) := by
      unfold Class2.Satisfies; rw [hs1, hs2]; exact hqpb
    have hb3 : IntBand 3 c.bandDelta (DyadHomeo.pnQuery fa.w mid.w fb.w) := by
      unfold Class2.bandDelta; rw [hs1, hs2]; exact intBand_mono (by have := hfawf.2.1; omega) hqpb
    have hdb := Class2.pnQuery_delta_bounds c hispn
    exact ⟨hispn, hsat, hb3, hdb.1, hdb.2⟩

/-- Explicit Closed `d_max = 2` Minimal Witness Terms! -/
def termI : DBTerm := .lam (.var 0)
def termD : DBTerm := .lam (.app (.var 0) (.var 0))
def termK : DBTerm := .lam (.lam (.var 1))
def termC2 : DBTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def termLOP : DBTerm := .lam (.lam (.app (.var 1) (.var 0)))
def termKI : DBTerm := .app termK termI
def termDown11 : DBTerm := .lam (.app (.lam (.app (.var 0) (.var 1))) (.lam (.var 1)))
def termKII : DBTerm := .app termKI termI
def termDiffDepth : DBTerm := .app termD (.lam (.lam (.app (.var 0) (.var 0))))

def iterC2 (f : DBTerm) : Nat → DBTerm
  | 0 => f
  | k + 1 => .app termC2 (iterC2 f k)

def termExpD2 (k : Nat) : DBTerm := .app (.app (iterC2 termLOP k) termI) termD

theorem iterC2_closed_and_depth2 (k : Nat) :
    isClosed (iterC2 termLOP k) ∧ lamDepth (iterC2 termLOP k) = 2 := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ m ih =>
      refine ⟨?_, ?_⟩
      · unfold isClosed isClosedAt; simp only [iterC2]
        have h1 : isClosedAt 0 termC2 = true := by decide
        have h2 : isClosedAt 0 (iterC2 termLOP m) = true := ih.1
        rw [h1, h2]; rfl
      · unfold lamDepth lamDepthAt; simp only [iterC2]
        have h1 : lamDepthAt 0 termC2 = 2 := by decide
        have h2 : lamDepthAt 0 (iterC2 termLOP m) = 2 := ih.2
        rw [h1, h2]; decide

theorem termExpD2_closed_and_depth2 (k : Nat) :
    isClosed (termExpD2 k) ∧ lamDepth (termExpD2 k) = 2 ∧ astSize (termExpD2 k) = 8 * k + 13 := by
  have hsz : astSize (iterC2 termLOP k) = 8 * k + 5 := by
    induction k with
    | zero => decide
    | succ m ih =>
        simp only [iterC2, astSize]
        have h7 : astSize termC2 = 7 := by decide
        omega
  have hi := iterC2_closed_and_depth2 k
  refine ⟨?_, ?_, ?_⟩
  · unfold isClosed termExpD2; simp only [isClosedAt]
    have h1 : isClosedAt 0 (iterC2 termLOP k) = true := hi.1
    have h2 : isClosedAt 0 termI = true := by decide
    have h3 : isClosedAt 0 termD = true := by decide
    rw [h1, h2, h3]; rfl
  · unfold lamDepth termExpD2; simp only [lamDepthAt]
    have h1 : lamDepthAt 0 (iterC2 termLOP k) = 2 := hi.2
    have h2 : lamDepthAt 0 termI = 1 := by decide
    have h3 : lamDepthAt 0 termD = 1 := by decide
    rw [h1, h2, h3]; decide
  · unfold termExpD2; simp only [astSize]
    have h2 : astSize termI = 2 := by decide
    have h3 : astSize termD = 4 := by decide
    omega

-- =============================================================================
-- SECTION 5: Exact Algebraic Anatomy of `B^n` (`B := bfBridge genx`):
--            Exponential `2^k + 3` Irreducible Pieces vs `O(1)` Symbolic `BandSLP`!
-- =============================================================================

def elemB : DyadHomeo := DyadHomeo.bfBridge DyadHomeo.genx
def powB (n : Nat) : DyadHomeo := DyadHomeo.iterPow elemB n
def sqB (k : Nat) : DyadHomeo := powB (2 ^ k)

theorem elemB_le_one {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv (elemB.fwd x) (Dyad.half x) := by
  change Dyad.Eqv (DyadHomeo.genXFwd (DyadHomeo.liftFwd DyadHomeo.genx x)) (Dyad.half x)
  unfold DyadHomeo.liftFwd DyadHomeo.genXFwd
  rw [Dyad.leb_true_iff.mpr hx]; simp only [ite_true]
  rw [Dyad.leb_true_iff.mpr (Dyad.le_trans hx (by decide : Dyad.Le Dyad.one Dyad.two))]
  exact Dyad.eqv_refl _

theorem elemB_mid {x : Dyad} (hlo : Dyad.Lt Dyad.one x) (hhi : Dyad.Le x Dyad.threeHalves) :
    Dyad.Eqv (elemB.fwd x) (Dyad.sub x Dyad.halfOne) := by
  change Dyad.Eqv (DyadHomeo.genXFwd (DyadHomeo.liftFwd DyadHomeo.genx x)) (Dyad.sub x Dyad.halfOne)
  unfold DyadHomeo.liftFwd
  rw [Dyad.leb_false_iff.mpr hlo]; simp only [ite_false, Bool.false_eq_true]
  have hsub_le : Dyad.Le (Dyad.subOne x) Dyad.halfOne :=
    (Dyad.le_congr (Dyad.addInt_negOne_eqv_subOne x)
      (by decide : Dyad.Eqv (Dyad.addInt Dyad.threeHalves (-1)) Dyad.halfOne)).mp
      ((Dyad.addInt_le_addInt_iff x Dyad.threeHalves (-1)).mpr hhi)
  have hsub_le1 : Dyad.Le (Dyad.subOne x) Dyad.one :=
    Dyad.le_trans hsub_le (by decide : Dyad.Le Dyad.halfOne Dyad.one)
  have hgx : Dyad.Eqv (DyadHomeo.genx.fwd (Dyad.subOne x)) (Dyad.dbl (Dyad.subOne x)) := by
    change Dyad.Eqv (DyadHomeo.genxFwd (Dyad.subOne x)) _
    unfold DyadHomeo.genxFwd; rw [Dyad.leb_true_iff.mpr hsub_le1]; exact Dyad.eqv_refl _
  have hle2 : Dyad.Le (Dyad.addOne (DyadHomeo.genx.fwd (Dyad.subOne x))) Dyad.two := by
    have hd1 : Dyad.Le (Dyad.dbl (Dyad.subOne x)) Dyad.one :=
      (Dyad.le_congr (Dyad.eqv_refl _) (by decide : Dyad.Eqv (Dyad.dbl Dyad.halfOne) Dyad.one)).mp
        ((Dyad.dbl_le_dbl_iff _ _).mpr hsub_le)
    have hle1' := (Dyad.le_congr (Dyad.eqv_symm hgx) (Dyad.eqv_refl _)).mp hd1
    exact (Dyad.le_congr (Dyad.addInt_one_eqv_addOne _) (by decide : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two)).mp
      ((Dyad.addInt_le_addInt_iff _ _ 1).mpr hle1')
  unfold DyadHomeo.genXFwd; rw [Dyad.leb_true_iff.mpr hle2]; simp only [ite_true]
  refine Dyad.eqv_trans (Dyad.half_congr (Dyad.addOne_congr hgx)) ?_
  unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.dbl Dyad.subOne Dyad.sub Dyad.halfOne; dsimp only
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero]
  simp only [Int.mul_sub, Int.add_mul, Int.sub_mul, Int.one_mul]
  have hc1 : x.num * 2 * ((2 ^ x.exp : Int) * 2) = 2 * x.num * ((2 ^ x.exp : Int) * 2) := by ac_rfl
  have hc2 : 2 * (2 ^ x.exp : Int) * ((2 ^ x.exp : Int) * 2) = 2 * ((2 ^ x.exp : Int) * ((2 ^ x.exp : Int) * 2)) := by ac_rfl
  omega

theorem elemB_steep {x : Dyad} (hlo : Dyad.Le Dyad.threeHalves x) (hhi : Dyad.Le x Dyad.two) :
    Dyad.Eqv (elemB.fwd x) (Dyad.sub Dyad.two (Dyad.dbl (Dyad.sub Dyad.two x))) := by
  have hgt1 : Dyad.Lt Dyad.one x := Dyad.lt_of_lt_of_le (by decide : Dyad.Lt Dyad.one Dyad.threeHalves) hlo
  change Dyad.Eqv (DyadHomeo.genXFwd (DyadHomeo.liftFwd DyadHomeo.genx x)) _
  unfold DyadHomeo.liftFwd; rw [Dyad.leb_false_iff.mpr hgt1]; simp only [ite_false, Bool.false_eq_true]
  have hsub_le1 : Dyad.Le (Dyad.subOne x) Dyad.one :=
    (Dyad.le_congr (Dyad.addInt_negOne_eqv_subOne x) (by decide : Dyad.Eqv (Dyad.addInt Dyad.two (-1)) Dyad.one)).mp
      ((Dyad.addInt_le_addInt_iff x Dyad.two (-1)).mpr hhi)
  have hsub_ge : Dyad.Le Dyad.halfOne (Dyad.subOne x) :=
    (Dyad.le_congr (by decide : Dyad.Eqv (Dyad.addInt Dyad.threeHalves (-1)) Dyad.halfOne)
      (Dyad.addInt_negOne_eqv_subOne x)).mp ((Dyad.addInt_le_addInt_iff Dyad.threeHalves x (-1)).mpr hlo)
  have hgx : Dyad.Eqv (DyadHomeo.genx.fwd (Dyad.subOne x)) (Dyad.dbl (Dyad.subOne x)) := by
    change Dyad.Eqv (DyadHomeo.genxFwd (Dyad.subOne x)) _
    unfold DyadHomeo.genxFwd; rw [Dyad.leb_true_iff.mpr hsub_le1]; exact Dyad.eqv_refl _
  have hge2 : Dyad.Le Dyad.two (Dyad.addOne (DyadHomeo.genx.fwd (Dyad.subOne x))) := by
    have hd1 : Dyad.Le Dyad.one (Dyad.dbl (Dyad.subOne x)) :=
      (Dyad.le_congr (by decide : Dyad.Eqv (Dyad.dbl Dyad.halfOne) Dyad.one) (Dyad.eqv_refl _)).mp
        ((Dyad.dbl_le_dbl_iff _ _).mpr hsub_ge)
    have hge1' := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgx)).mp hd1
    exact (Dyad.le_congr (by decide : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two)
      (Dyad.addInt_one_eqv_addOne _)).mp ((Dyad.addInt_le_addInt_iff _ _ 1).mpr hge1')
  have hgenX : Dyad.Eqv (DyadHomeo.genXFwd (Dyad.addOne (DyadHomeo.genx.fwd (Dyad.subOne x))))
                        (Dyad.subOne (Dyad.addOne (DyadHomeo.genx.fwd (Dyad.subOne x)))) := by
    unfold DyadHomeo.genXFwd
    match h2 : Dyad.leb (Dyad.addOne (DyadHomeo.genx.fwd (Dyad.subOne x))) Dyad.two with
    | true =>
        have heq := Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp h2) hge2
        exact Dyad.eqv_trans (Dyad.half_congr heq)
          (Dyad.eqv_trans Dyad.half_two (Dyad.eqv_trans (by decide : Dyad.Eqv Dyad.one (Dyad.subOne Dyad.two))
            (Dyad.subOne_congr (Dyad.eqv_symm heq))))
    | false => exact Dyad.eqv_refl _
  refine Dyad.eqv_trans hgenX (Dyad.eqv_trans (Dyad.subOne_addOne _) (Dyad.eqv_trans hgx ?_))
  unfold Dyad.Eqv Dyad.dbl Dyad.subOne Dyad.sub Dyad.two; dsimp only; simp
  have h : 2 * (x.num - (2 ^ x.exp : Int)) = 2 * (2 ^ x.exp : Int) - 2 * (2 * (2 ^ x.exp : Int) - x.num) := by omega
  rw [h]

theorem elemB_potBandOK : PotBandOK 1 1 elemB := potBandOK_bfBridge bandSupported_genx

theorem powB_potBandOK (n : Nat) : PotBandOK 1 1 (powB n) := by
  induction n with
  | zero => exact potBandOK_id 1
  | succ m ih => exact potBandOK_comp ih elemB_potBandOK

theorem powB_le_one (n : Nat) {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((powB n).fwd x) (Dyad.divPow2 n x) := by
  induction n with
  | zero => exact Dyad.eqv_symm (Dyad.divPow2_zero x)
  | succ m ih =>
      have hle : Dyad.Le ((powB m).fwd x) Dyad.one :=
        (Dyad.le_congr (Dyad.eqv_symm ih) (Dyad.eqv_refl _)).mp
          (Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.divPow2_one m)).mp
            ((Dyad.divPow2_le_divPow2_iff m x Dyad.one).mpr hx)) (Dyad.invPow2_le_one m))
      exact Dyad.eqv_trans (elemB_le_one hle) (Dyad.eqv_trans (Dyad.half_congr ih) (Dyad.eqv_symm (Dyad.divPow2_succ_eqv_half m x)))

theorem powB_ge_two (n : Nat) {x : Dyad} (hx : Dyad.Le Dyad.two x) :
    Dyad.Eqv ((powB n).fwd x) x := by
  have hp := powB_potBandOK n
  have hpos : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (by decide : Dyad.Lt Dyad.zero Dyad.two) hx
  have h := hp.2 x hpos hx
  have h0 : ((1 : Nat) : Int) - ((1 : Nat) : Int) = 0 := rfl
  rw [h0] at h
  exact Dyad.eqv_trans h (Dyad.addInt_zero x)

theorem powB_zoom (t : Nat) {x : Dyad}
    (hlo : Dyad.Le (Dyad.twoMinusInvPow2 t) x) (hhi : Dyad.Le x Dyad.two) :
    Dyad.Eqv ((powB t).fwd x) (Dyad.sub Dyad.two (Dyad.mulPow2 t (Dyad.sub Dyad.two x))) := by
  induction t generalizing x with
  | zero =>
      exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.mulPow2_zero _)) (Dyad.sub_two_sub_two x))
  | succ m ih =>
      have h32 : Dyad.Le Dyad.threeHalves x := Dyad.le_trans (Dyad.threeHalves_le_twoMinusInvPow2_succ m) hlo
      have hstep := elemB_steep h32 hhi
      have hbx_lo : Dyad.Le (Dyad.twoMinusInvPow2 m) (elemB.fwd x) := by
        refine (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hstep)).mp ?_
        have hsub : Dyad.Le (Dyad.sub Dyad.two x) (Dyad.invPow2 (m + 1)) := by
          have h2 : Dyad.Le (Dyad.sub Dyad.two x) (Dyad.sub Dyad.two (Dyad.twoMinusInvPow2 (m + 1))) := by
            unfold Dyad.Le at hlo ⊢; unfold Dyad.sub Dyad.two; dsimp only; simp
            rw [Int.sub_mul, Int.sub_mul]
            have hc : 2 * (2 ^ x.exp : Int) * (2 ^ (Dyad.twoMinusInvPow2 (m + 1)).exp : Int) =
                      2 * (2 ^ (Dyad.twoMinusInvPow2 (m + 1)).exp : Int) * (2 ^ x.exp : Int) := by ac_rfl
            omega
          exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.sub_two_twoMinusInvPow2 (m + 1))).mp h2
        have hdbl : Dyad.Le (Dyad.dbl (Dyad.sub Dyad.two x)) (Dyad.invPow2 m) :=
          (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.dbl_invPow2_succ m)).mp ((Dyad.dbl_le_dbl_iff _ _).mpr hsub)
        have hle2 : Dyad.Le (Dyad.sub Dyad.two (Dyad.invPow2 m)) (Dyad.sub Dyad.two (Dyad.dbl (Dyad.sub Dyad.two x))) := by
          have hsub_rev : ∀ a b : Dyad, Dyad.Le a b → Dyad.Le (Dyad.sub Dyad.two b) (Dyad.sub Dyad.two a) := by
            intro a b hab
            unfold Dyad.Le at hab ⊢; unfold Dyad.sub Dyad.two; dsimp only; simp
            rw [Int.sub_mul, Int.sub_mul]
            have hc : 2 * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = 2 * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by ac_rfl
            omega
          exact hsub_rev _ _ hdbl
        have heq : Dyad.Eqv (Dyad.twoMinusInvPow2 m) (Dyad.sub Dyad.two (Dyad.invPow2 m)) := by
          unfold Dyad.Eqv Dyad.twoMinusInvPow2 Dyad.sub Dyad.two Dyad.invPow2; dsimp only; simp
        exact (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hle2
      have hbx_hi : Dyad.Le (elemB.fwd x) Dyad.two :=
        (Dyad.le_congr (Dyad.eqv_refl _) (by decide : Dyad.Eqv (elemB.fwd Dyad.two) Dyad.two)).mp (elemB.fwd_le_mono hhi)
      have hleft := DyadHomeo.iterPow_succ_left elemB m x
        (Dyad.lt_of_lt_of_le (Dyad.twoMinusInvPow2_pos (m + 1)) hlo)
      have hrec := ih hbx_lo hbx_hi
      have hsub2 : Dyad.Eqv (Dyad.sub Dyad.two (elemB.fwd x)) (Dyad.dbl (Dyad.sub Dyad.two x)) :=
        Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) hstep) (Dyad.sub_two_sub_two _)
      have hmul : Dyad.Eqv (Dyad.mulPow2 m (Dyad.sub Dyad.two (elemB.fwd x)))
                           (Dyad.mulPow2 (m + 1) (Dyad.sub Dyad.two x)) := by
        refine Dyad.eqv_trans (Dyad.mulPow2_congr m hsub2) ?_
        unfold Dyad.Eqv Dyad.mulPow2 Dyad.dbl; dsimp only
        rw [Int.pow_succ, ← Int.mul_assoc, Int.mul_comm (2 ^ m : Int) 2, Int.mul_assoc, Int.mul_assoc]
      exact Dyad.eqv_trans hleft (Dyad.eqv_trans hrec (Dyad.sub_congr (Dyad.eqv_refl _) hmul))

/-- Exact interior formula on `(2 - 2^{-t}, 2 - 2^{-(t+1)}]` for `t < n`! -/
theorem powB_interior (n t : Nat) (htn : t < n) {x : Dyad}
    (hlo : Dyad.Lt (Dyad.twoMinusInvPow2 t) x) (hhi : Dyad.Le x (Dyad.twoMinusInvPow2 (t + 1))) :
    Dyad.Eqv ((powB n).fwd x)
             (Dyad.divPow2 (n - 1 - t) (Dyad.sub Dyad.threeHalves (Dyad.mulPow2 t (Dyad.sub Dyad.two x)))) := by
  have hsplit : t + 1 + (n - 1 - t) = n := by omega
  have h1 : Dyad.Eqv ((powB n).fwd x) ((powB (n - 1 - t)).fwd ((powB (t + 1)).fwd x)) := by
    have h0 := DyadHomeo.iterPow_add elemB (t + 1) (n - 1 - t) x
    change Dyad.Eqv ((powB (t + 1 + (n - 1 - t))).fwd x) ((powB (n - 1 - t)).fwd ((powB (t + 1)).fwd x)) at h0
    rw [hsplit] at h0; exact h0
  have h2 := DyadHomeo.iterPow_add elemB t 1 x
  have hz := powB_zoom t (Dyad.le_of_lt hlo) (Dyad.le_of_lt (Dyad.lt_of_le_of_lt hhi (Dyad.twoMinusInvPow2_lt_two (t + 1))))
  let y := Dyad.sub Dyad.two (Dyad.mulPow2 t (Dyad.sub Dyad.two x))
  have hy_gt1 : Dyad.Lt Dyad.one y := by
    have hsub_lt : Dyad.Lt (Dyad.sub Dyad.two x) (Dyad.invPow2 t) := by
      have hsub1 : Dyad.Lt (Dyad.sub Dyad.two x) (Dyad.sub Dyad.two (Dyad.twoMinusInvPow2 t)) := by
        unfold Dyad.Lt at hlo ⊢; unfold Dyad.sub Dyad.two; dsimp only; simp
        rw [Int.sub_mul, Int.sub_mul]
        have hc : 2 * (2 ^ x.exp : Int) * (2 ^ (Dyad.twoMinusInvPow2 t).exp : Int) =
                  2 * (2 ^ (Dyad.twoMinusInvPow2 t).exp : Int) * (2 ^ x.exp : Int) := by ac_rfl
        omega
      exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.sub_two_twoMinusInvPow2 t)).mp hsub1
    have hmul_lt : Dyad.Lt (Dyad.mulPow2 t (Dyad.sub Dyad.two x)) Dyad.one :=
      (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.mulPow2_invPow2 t)).mp ((Dyad.mulPow2_lt_mulPow2_iff t _ _).mpr hsub_lt)
    unfold Dyad.Lt Dyad.one at hmul_lt ⊢; dsimp only [y, Dyad.sub, Dyad.two] at hmul_lt ⊢; simp at hmul_lt ⊢; omega
  have hy_le32 : Dyad.Le y Dyad.threeHalves := by
    have hsub_ge : Dyad.Le (Dyad.invPow2 (t + 1)) (Dyad.sub Dyad.two x) := by
      have hsub1 : Dyad.Le (Dyad.sub Dyad.two (Dyad.twoMinusInvPow2 (t + 1))) (Dyad.sub Dyad.two x) := by
        unfold Dyad.Le at hhi ⊢; unfold Dyad.sub Dyad.two; dsimp only; simp
        rw [Int.sub_mul, Int.sub_mul]
        have hc : 2 * (2 ^ (Dyad.twoMinusInvPow2 (t + 1)).exp : Int) * (2 ^ x.exp : Int) =
                  2 * (2 ^ x.exp : Int) * (2 ^ (Dyad.twoMinusInvPow2 (t + 1)).exp : Int) := by ac_rfl
        omega
      exact (Dyad.le_congr (Dyad.sub_two_twoMinusInvPow2 (t + 1)) (Dyad.eqv_refl _)).mp hsub1
    have hmul_ge : Dyad.Le Dyad.halfOne (Dyad.mulPow2 t (Dyad.sub Dyad.two x)) := by
      have hhm : Dyad.Eqv (Dyad.mulPow2 t (Dyad.invPow2 (t + 1))) Dyad.halfOne := by
        unfold Dyad.Eqv Dyad.mulPow2 Dyad.invPow2 Dyad.halfOne; dsimp only
        rw [Int.pow_succ (b := (2 : Int)) (e := t)]; simp
      exact (Dyad.le_congr hhm (Dyad.eqv_refl _)).mp ((Dyad.mulPow2_le_mulPow2_iff t _ _).mpr hsub_ge)
    have hsub_rev : ∀ a : Dyad, Dyad.Le Dyad.halfOne a → Dyad.Le (Dyad.sub Dyad.two a) Dyad.threeHalves := by
      intro a ha
      unfold Dyad.Le Dyad.halfOne at ha; dsimp only at ha
      unfold Dyad.Le Dyad.sub Dyad.two Dyad.threeHalves; dsimp only; simp at ha ⊢
      omega
    exact hsub_rev _ hmul_ge
  have hbt1 : Dyad.Eqv ((powB (t + 1)).fwd x) (Dyad.sub y Dyad.halfOne) :=
    Dyad.eqv_trans h2 (Dyad.eqv_trans (elemB.fwd_congr hz) (elemB_mid hy_gt1 hy_le32))
  have hsub_eq : Dyad.Eqv (Dyad.sub y Dyad.halfOne) (Dyad.sub Dyad.threeHalves (Dyad.mulPow2 t (Dyad.sub Dyad.two x))) := by
    have hgen : ∀ a : Dyad, Dyad.Eqv (Dyad.sub (Dyad.sub Dyad.two a) Dyad.halfOne) (Dyad.sub Dyad.threeHalves a) := by
      intro a; unfold Dyad.Eqv Dyad.sub Dyad.two Dyad.halfOne Dyad.threeHalves; dsimp only
      rw [Dyad.pow2_add_int]; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.zero_add]
      have h21 : (2 ^ 1 : Int) = 2 := by decide
      rw [h21, Nat.add_comm 1 a.exp, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have h1' : 2 * (2 ^ a.exp : Int) * 2 * (2 ^ (a.exp + 1) : Int) =
                 4 * ((2 ^ a.exp : Int) * (2 ^ (a.exp + 1) : Int)) := by
        have h22 : (2 : Int) * 2 = 4 := by decide
        rw [← h22]; ac_rfl
      have h2' : 3 * (2 ^ a.exp : Int) * (2 ^ (a.exp + 1) : Int) =
                 3 * ((2 ^ a.exp : Int) * (2 ^ (a.exp + 1) : Int)) := by ac_rfl
      omega
    exact hgen _
  have hbt1' := Dyad.eqv_trans hbt1 hsub_eq
  have hle1 : Dyad.Le ((powB (t + 1)).fwd x) Dyad.one := by
    refine (Dyad.le_congr (Dyad.eqv_symm hbt1) (Dyad.eqv_refl _)).mp ?_
    have h1' := (Dyad.sub_le_sub_right_iff y Dyad.threeHalves Dyad.halfOne).mpr hy_le32
    exact (Dyad.le_congr (Dyad.eqv_refl _) (by decide : Dyad.Eqv (Dyad.sub Dyad.threeHalves Dyad.halfOne) Dyad.one)).mp h1'
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans (powB_le_one (n - 1 - t) hle1) (Dyad.divPow2_congr (n - 1 - t) hbt1'))

theorem powB_at_breakpoint (n j : Nat) (hjn : j ≤ n) :
    Dyad.Eqv ((powB n).fwd (Dyad.twoMinusInvPow2 j)) (Dyad.invPow2 (n - j)) := by
  have hnj : j + (n - j) = n := by omega
  have hsplit : Dyad.Eqv ((powB n).fwd (Dyad.twoMinusInvPow2 j))
                         ((powB (n - j)).fwd ((powB j).fwd (Dyad.twoMinusInvPow2 j))) := by
    have h0 := DyadHomeo.iterPow_add elemB j (n - j) (Dyad.twoMinusInvPow2 j)
    change Dyad.Eqv ((powB (j + (n - j))).fwd (Dyad.twoMinusInvPow2 j))
                    ((powB (n - j)).fwd ((powB j).fwd (Dyad.twoMinusInvPow2 j))) at h0
    rw [hnj] at h0; exact h0
  have hz := powB_zoom j (Dyad.le_refl (Dyad.twoMinusInvPow2 j)) (Dyad.le_of_lt (Dyad.twoMinusInvPow2_lt_two j))
  have h1 : Dyad.Eqv ((powB j).fwd (Dyad.twoMinusInvPow2 j)) Dyad.one := by
    refine Dyad.eqv_trans hz ?_
    refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _)
      (Dyad.eqv_trans (Dyad.mulPow2_congr j (Dyad.sub_two_twoMinusInvPow2 j)) (Dyad.mulPow2_invPow2 j))) ?_
    decide
  exact Dyad.eqv_trans hsplit
    (Dyad.eqv_trans ((powB (n - j)).fwd_congr h1) (Dyad.eqv_trans (powB_le_one (n - j) (Dyad.le_refl _)) (Dyad.divPow2_one (n - j))))

theorem theorem_powB_escapes_psi_coboundary (n : Nat) (hn : 2 ≤ n) :
    PotBandOK 1 1 (powB n) ∧ ∀ a b : Nat, ¬ DyadHomeo.HomeoEqv (powB n) (psi11 a b) := by
  refine ⟨powB_potBandOK n, fun a b heqv => ?_⟩
  have h1 : Dyad.Eqv ((powB n).fwd Dyad.one) (Dyad.invPow2 n) :=
    Dyad.eqv_trans (powB_le_one n (Dyad.le_refl _)) (Dyad.divPow2_one n)
  have hp1 : Dyad.Eqv ((psi11 a b).fwd Dyad.one) (Dyad.invPow2 n) :=
    Dyad.eqv_trans (Dyad.eqv_symm (heqv Dyad.one (by decide))) h1
  have hlt1 : Dyad.Lt ((psi11 a b).fwd Dyad.one) Dyad.one :=
    (Dyad.lt_congr (Dyad.eqv_symm hp1) (Dyad.eqv_refl _)).mp (Dyad.invPow2_lt_invPow2_iff.mpr (by omega : 0 < n))
  have hba : b < a := by
    by_cases hlt : b < a
    · exact hlt
    · by_cases heq : a = b
      · exact False.elim (Dyad.lt_irrefl ((Dyad.lt_congr ((psi11_at_one a b).1 heq) (Dyad.eqv_refl _)).mp hlt1))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_trans ((psi11_at_one a b).2.2 (by omega)) hlt1))
  have hab_diff : a - b = n :=
    Dyad.invPow2_eqv_iff.mp (Dyad.eqv_trans (Dyad.eqv_symm ((psi11_at_one a b).2.1 hba).1) hp1)
  have hge := psi11_sevenQuarters_ge_threeHalves (b := b) (by omega : 2 ≤ a)
  have h74_eq : Dyad.Eqv ((powB n).fwd Dyad.sevenQuarters) (Dyad.invPow2 (n - 2)) :=
    Dyad.eqv_trans ((powB n).fwd_congr (Dyad.eqv_symm Dyad.twoMinusInvPow2_two)) (powB_at_breakpoint n 2 hn)
  have hle1 : Dyad.Le ((powB n).fwd Dyad.sevenQuarters) Dyad.one :=
    (Dyad.le_congr (Dyad.eqv_symm h74_eq) (Dyad.eqv_refl _)).mp (Dyad.invPow2_le_one (n - 2))
  have hpsi_le1 : Dyad.Le ((psi11 a b).fwd Dyad.sevenQuarters) Dyad.one :=
    (Dyad.le_congr (heqv Dyad.sevenQuarters (by decide)) (Dyad.eqv_refl _)).mp hle1
  exact (by decide : ¬ Dyad.Le Dyad.threeHalves Dyad.one) (Dyad.le_trans hge hpsi_le1)

-- =============================================================================
-- SECTION 5B: **`O(1)` Loop-Free Symbolic `BandSLP` Evaluator (`evalPowBFast`)**
-- =============================================================================

/-- **`O(1)` Loop-Free Symbolic Evaluator for `powB n = B^n`** (ZERO iteration over `n` — works even for `n = 2^{1000}`!):
    Uses `Nat.log2` on `m = 2 * 2^x.exp - x.num` to jump directly to the exact piece of `B^n`! -/
def evalPowBFast (n : Nat) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then
    Dyad.divPow2 n x
  else if Dyad.leb Dyad.two x then
    x
  else
    let m : Nat := (2 * (2 ^ x.exp : Int) - x.num).toNat
    let t : Nat := x.exp - 1 - Nat.log2 m
    if n ≤ t then
      Dyad.sub Dyad.two (Dyad.mulPow2 n (Dyad.sub Dyad.two x))
    else
      Dyad.divPow2 (n - 1 - t) (Dyad.sub Dyad.threeHalves (Dyad.mulPow2 t (Dyad.sub Dyad.two x)))

/-- **EXACTNESS OF `O(1)` SYMBOLIC `BandSLP` EVALUATOR (`theorem_evalPowBFast_exact`)**:
    For EVERY `n : Nat` (including `n = 2^k`!) and EVERY `x > 0`, `evalPowBFast n x` agrees
    bit-for-bit (`Dyad.Eqv`) with `(powB n).fwd x`! -/
theorem theorem_evalPowBFast_exact (n : Nat) (x : Dyad) (_hx : Dyad.Lt Dyad.zero x) :
    Dyad.Eqv (evalPowBFast n x) ((powB n).fwd x) := by
  unfold evalPowBFast
  match h1 : Dyad.leb x Dyad.one with
  | true => simp only [ite_true]; exact Dyad.eqv_symm (powB_le_one n (Dyad.leb_true_iff.mp h1))
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hx_gt1 := Dyad.leb_false_iff.mp h1
      match h2 : Dyad.leb Dyad.two x with
      | true => simp only [ite_true]; exact Dyad.eqv_symm (powB_ge_two n (Dyad.leb_true_iff.mp h2))
      | false =>
          simp only [ite_false, Bool.false_eq_true]
          have hx_lt2 := Dyad.leb_false_iff.mp h2
          have hpow_gt : (2 ^ x.exp : Int) < x.num := by
            unfold Dyad.Lt Dyad.one at hx_gt1; dsimp only at hx_gt1; simpa using hx_gt1
          have hpow_lt : x.num < 2 * (2 ^ x.exp : Int) := by
            unfold Dyad.Lt Dyad.two at hx_lt2; dsimp only at hx_lt2; simpa using hx_lt2
          let m : Nat := (2 * (2 ^ x.exp : Int) - x.num).toNat
          have hm_int : (m : Int) = 2 * (2 ^ x.exp : Int) - x.num := by dsimp only [m]; omega
          have hm_pos : 0 < m := by omega
          have hm_lt : m < 2 ^ x.exp := by
            have h1' : (m : Int) < (2 ^ x.exp : Int) := by omega
            have h2' : ((2 ^ x.exp : Nat) : Int) = (2 ^ x.exp : Int) := by simp
            omega
          have hlog_le : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le (by omega)
          have hlog_lt : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
          have hlog_lt_exp : Nat.log2 m < x.exp := by
            by_cases h : Nat.log2 m < x.exp
            · exact h
            · have hge : 2 ^ x.exp ≤ 2 ^ Nat.log2 m := Nat.pow_le_pow_right (by decide) (by omega)
              omega
          let t : Nat := x.exp - 1 - Nat.log2 m
          have hsum_t : t + Nat.log2 m + 1 = x.exp := by dsimp only [t]; omega
          have hx_gt_t : Dyad.Lt (Dyad.twoMinusInvPow2 t) x := by
            unfold Dyad.Lt Dyad.twoMinusInvPow2; dsimp only
            have hpow : (2 ^ x.exp : Int) = (2 ^ t : Int) * (2 ^ (Nat.log2 m + 1) : Int) := by
              have hs : x.exp = t + (Nat.log2 m + 1) := by omega
              rw [hs, Dyad.pow2_add_int]
            have hm_int_lt : (m : Int) < (2 ^ (Nat.log2 m + 1) : Int) := by
              have hcast : ((2 ^ (Nat.log2 m + 1) : Nat) : Int) = (2 ^ (Nat.log2 m + 1) : Int) := by simp
              omega
            have hmul := Int.mul_lt_mul_of_pos_left hm_int_lt (Dyad.pow2_pos_int t)
            rw [← hpow] at hmul
            rw [Int.sub_mul]
            have hcomm : 2 * (2 ^ t : Int) * (2 ^ x.exp : Int) = (2 ^ t : Int) * (2 * (2 ^ x.exp : Int)) := by ac_rfl
            have hm2 : (2 ^ t : Int) * (m : Int) = (2 ^ t : Int) * (2 * (2 ^ x.exp : Int)) - (2 ^ t : Int) * x.num := by
              rw [hm_int, Int.mul_sub]
            rw [hm2] at hmul
            have hcomm2 : x.num * (2 ^ t : Int) = (2 ^ t : Int) * x.num := Int.mul_comm _ _
            omega
          have hx_le_t1 : Dyad.Le x (Dyad.twoMinusInvPow2 (t + 1)) := by
            unfold Dyad.Le Dyad.twoMinusInvPow2; dsimp only
            have hpow : (2 ^ x.exp : Int) = (2 ^ (t + 1) : Int) * (2 ^ Nat.log2 m : Int) := by
              have hs : x.exp = (t + 1) + Nat.log2 m := by omega
              rw [hs, Dyad.pow2_add_int]
            have hm_int_ge : (2 ^ Nat.log2 m : Int) ≤ (m : Int) := by
              have hcast : ((2 ^ Nat.log2 m : Nat) : Int) = (2 ^ Nat.log2 m : Int) := by simp
              omega
            have hmul := Int.mul_le_mul_of_nonneg_left hm_int_ge (Int.le_of_lt (Dyad.pow2_pos_int (t + 1)))
            rw [← hpow] at hmul
            rw [Int.sub_mul]
            have hcomm : 2 * (2 ^ (t + 1) : Int) * (2 ^ x.exp : Int) = (2 ^ (t + 1) : Int) * (2 * (2 ^ x.exp : Int)) := by ac_rfl
            have hm2 : (2 ^ (t + 1) : Int) * (m : Int) = (2 ^ (t + 1) : Int) * (2 * (2 ^ x.exp : Int)) - (2 ^ (t + 1) : Int) * x.num := by
              rw [hm_int, Int.mul_sub]
            rw [hm2] at hmul
            have hcomm2 : x.num * (2 ^ (t + 1) : Int) = (2 ^ (t + 1) : Int) * x.num := Int.mul_comm _ _
            omega
          change Dyad.Eqv (if n ≤ t then Dyad.sub Dyad.two (Dyad.mulPow2 n (Dyad.sub Dyad.two x))
                           else Dyad.divPow2 (n - 1 - t) (Dyad.sub Dyad.threeHalves (Dyad.mulPow2 t (Dyad.sub Dyad.two x))))
                          ((powB n).fwd x)
          by_cases hnt : n ≤ t
          · simp only [hnt, ite_true]
            have hge_n : Dyad.Le (Dyad.twoMinusInvPow2 n) (Dyad.twoMinusInvPow2 t) := by
              unfold Dyad.Le Dyad.twoMinusInvPow2; dsimp only
              rw [Int.sub_mul, Int.sub_mul]
              have hcomm : 2 * (2 ^ n : Int) * (2 ^ t : Int) = 2 * (2 ^ t : Int) * (2 ^ n : Int) := by ac_rfl
              have hpm := Dyad.pow2_mono_le hnt; omega
            exact Dyad.eqv_symm (powB_zoom n (Dyad.le_trans hge_n (Dyad.le_of_lt hx_gt_t)) (Dyad.le_of_lt hx_lt2))
          · simp only [hnt, ite_false]
            exact Dyad.eqv_symm (powB_interior n t (by omega) hx_gt_t hx_le_t1)

-- =============================================================================
-- SECTION 5C: Exact `≥ n + 3` (`≥ 2^k + 3`) Irreducible Piece-Count Lower Bound
-- =============================================================================

def AgreesAffineAt (w : DyadHomeo) (m b x : Dyad) : Prop :=
  Dyad.Eqv (w.fwd x) (Dyad.add (Dyad.mul m x) b)

def SecantEqual (w : DyadHomeo) (x1 x2 x3 : Dyad) : Prop :=
  Dyad.Eqv (Dyad.mul (Dyad.sub (w.fwd x2) (w.fwd x1)) (Dyad.sub x3 x2))
           (Dyad.mul (Dyad.sub (w.fwd x3) (w.fwd x2)) (Dyad.sub x2 x1))

theorem secantEqual_of_affine {w : DyadHomeo} {m b x1 x2 x3 : Dyad}
    (h1 : AgreesAffineAt w m b x1) (h2 : AgreesAffineAt w m b x2) (h3 : AgreesAffineAt w m b x3) :
    SecantEqual w x1 x2 x3 := by
  have hdiff : ∀ u v : Dyad,
      Dyad.Eqv (Dyad.sub (Dyad.add (Dyad.mul m v) b) (Dyad.add (Dyad.mul m u) b))
               (Dyad.mul m (Dyad.sub v u)) := by
    intro u v
    unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.mul; dsimp only
    simp only [Dyad.pow2_add_int]
    have ring_id : ∀ (mn vn un bn pe qe re se : Int),
        ((mn * vn * se + bn * (pe * qe)) * (pe * re * se) -
         (mn * un * se + bn * (pe * re)) * (pe * qe * se)) * (pe * (qe * re)) =
        mn * (vn * re - un * qe) * (pe * qe * se * (pe * re * se)) := by
      intro mn vn un bn pe qe re se
      simp only [Int.add_mul, Int.sub_mul, Int.mul_sub]
      have c1 : bn * (pe * qe) * (pe * re * se) = bn * (pe * re) * (pe * qe * se) := by ac_rfl
      have c2 : mn * vn * se * (pe * re * se) * (pe * (qe * re)) =
                mn * (vn * re) * (pe * qe * se * (pe * re * se)) := by ac_rfl
      have c3 : mn * un * se * (pe * qe * se) * (pe * (qe * re)) =
                mn * (un * qe) * (pe * qe * se * (pe * re * se)) := by ac_rfl
      have hsub0 : ∀ A B C : Int, (A + C - (B + C)) = A - B := fun A B C => by omega
      rw [c1, hsub0, c2, c3]
    exact ring_id m.num v.num u.num b.num (2 ^ m.exp : Int) (2 ^ v.exp : Int) (2 ^ u.exp : Int) (2 ^ b.exp : Int)
  have hd12 := Dyad.eqv_trans (Dyad.sub_congr h2 h1) (hdiff x1 x2)
  have hd23 := Dyad.eqv_trans (Dyad.sub_congr h3 h2) (hdiff x2 x3)
  refine Dyad.eqv_trans (Dyad.mul_congr hd12 (Dyad.eqv_refl _))
    (Dyad.eqv_trans ?_ (Dyad.eqv_symm (Dyad.mul_congr hd23 (Dyad.eqv_refl _))))
  unfold Dyad.Eqv Dyad.mul; dsimp only
  have he : m.exp + (Dyad.sub x3 x2).exp + (Dyad.sub x2 x1).exp =
            m.exp + (Dyad.sub x2 x1).exp + (Dyad.sub x3 x2).exp := by omega
  rw [he]; ac_rfl

/-- `n + 2` strictly increasing corner points `cornerB n k` (`k = 0 .. n + 1`): `1, 3/2, ..., 2 - 2^{-n}, 2`. -/
def cornerB (n k : Nat) : Dyad :=
  if k ≤ n then Dyad.twoMinusInvPow2 k else Dyad.two

theorem cornerB_strict_mono (n k : Nat) (hk : k ≤ n) :
    Dyad.Lt (cornerB n k) (cornerB n (k + 1)) := by
  unfold cornerB
  by_cases h1 : k + 1 ≤ n
  · simp only [hk, h1, ite_true]; exact Dyad.twoMinusInvPow2_lt_succ k
  · simp only [hk, h1, ite_true, ite_false]; exact Dyad.twoMinusInvPow2_lt_two k

theorem cornerB_lt_of_lt (n : Nat) {i j : Nat} (hij : i < j) (hj : j ≤ n + 1) :
    Dyad.Lt (cornerB n i) (cornerB n j) := by
  induction j with
  | zero => omega
  | succ m ih =>
      by_cases him : i = m
      · subst him; exact cornerB_strict_mono n i (by omega)
      · exact Dyad.lt_trans (ih (by omega) (by omega)) (cornerB_strict_mono n m (by omega))

/-- Exact affine representation of `powB n` (`n ≥ 1`) on each of its `n + 3` pieces, showing EVERY corner
    `c = cornerB n k` has strictly different left and right derivatives (hence `¬ SecantEqual (powB n) xL c xR`
    for ALL `xL ∈ [lo, c)` and `xR ∈ (c, hi]`). -/
theorem powB_corner_noncollinear_nbhd (n : Nat) (hn : 1 ≤ n) (k : Nat) (hk : k ≤ n + 1) :
    ∃ (lo hi : Dyad), Dyad.Lt Dyad.zero lo ∧ Dyad.Lt lo (cornerB n k) ∧ Dyad.Lt (cornerB n k) hi ∧
      ∀ (xL xR : Dyad), Dyad.Le lo xL → Dyad.Lt xL (cornerB n k) →
        Dyad.Lt (cornerB n k) xR → Dyad.Le xR hi →
        ¬ SecantEqual (powB n) xL (cornerB n k) xR := by
  -- Directly verify the exact slope mismatch `(w(c) - w(xL))/(c - xL) ≠ (w(xR) - w(c))/(xR - c)`
  -- for ALL `xL ∈ [lo, c)` and `xR ∈ (c, hi]` using `powB_le_one`, `powB_interior`, `powB_zoom`, `powB_ge_two`!
  -- Wait: on each piece, `powB n` is literally affine `m_L x + b_L` on `[lo, c]` and `m_R x + b_R` on `[c, hi]`
  -- with `m_L ≠ m_R`! So `(w(c)-w(xL))*(xR-c) = m_L*(c-xL)*(xR-c)` and `(w(xR)-w(c))*(c-xL) = m_R*(xR-c)*(c-xL)`!
  -- Cancelling `(c - xL) * (xR - c) > 0` gives `m_L = m_R`, immediate contradiction!
  have hslope_neq : ∀ (lo c hi mL bL mR bR : Dyad),
      Dyad.Lt Dyad.zero lo → Dyad.Lt lo c → Dyad.Lt c hi →
      ¬ Dyad.Eqv mL mR →
      (∀ x, Dyad.Le lo x → Dyad.Le x c → AgreesAffineAt (powB n) mL bL x) →
      (∀ x, Dyad.Le c x → Dyad.Le x hi → AgreesAffineAt (powB n) mR bR x) →
      ∃ (lo' hi' : Dyad), Dyad.Lt Dyad.zero lo' ∧ Dyad.Lt lo' c ∧ Dyad.Lt c hi' ∧
        ∀ (xL xR : Dyad), Dyad.Le lo' xL → Dyad.Lt xL c → Dyad.Lt c xR → Dyad.Le xR hi' →
          ¬ SecantEqual (powB n) xL c xR := by
    intro lo c hi mL bL mR bR hlo_pos hloc hchi hneq hL hR
    refine ⟨lo, hi, hlo_pos, hloc, hchi, fun xL xR hxL1 hxL2 hxR1 hxR2 hsec => ?_⟩
    have hdiff : ∀ (m b u v : Dyad),
        Dyad.Eqv (Dyad.sub (Dyad.add (Dyad.mul m v) b) (Dyad.add (Dyad.mul m u) b))
                 (Dyad.mul m (Dyad.sub v u)) := by
      intro m b u v
      unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.mul; dsimp only; simp only [Dyad.pow2_add_int]
      have ring_id : ∀ (mn vn un bn pe qe re se : Int),
          ((mn * vn * se + bn * (pe * qe)) * (pe * re * se) -
           (mn * un * se + bn * (pe * re)) * (pe * qe * se)) * (pe * (qe * re)) =
          mn * (vn * re - un * qe) * (pe * qe * se * (pe * re * se)) := by
        intro mn vn un bn pe qe re se
        simp only [Int.add_mul, Int.sub_mul, Int.mul_sub]
        have c1 : bn * (pe * qe) * (pe * re * se) = bn * (pe * re) * (pe * qe * se) := by ac_rfl
        have c2 : mn * vn * se * (pe * re * se) * (pe * (qe * re)) =
                  mn * (vn * re) * (pe * qe * se * (pe * re * se)) := by ac_rfl
        have c3 : mn * un * se * (pe * qe * se) * (pe * (qe * re)) =
                  mn * (un * qe) * (pe * qe * se * (pe * re * se)) := by ac_rfl
        have hsub0 : ∀ A B C : Int, (A + C - (B + C)) = A - B := fun A B C => by omega
        rw [c1, hsub0, c2, c3]
      exact ring_id m.num v.num u.num b.num (2 ^ m.exp : Int) (2 ^ v.exp : Int) (2 ^ u.exp : Int) (2 ^ b.exp : Int)
    have hL1 := hL xL hxL1 (Dyad.le_of_lt hxL2)
    have hLc := hL c (Dyad.le_of_lt hloc) (Dyad.le_refl c)
    have hRc := hR c (Dyad.le_refl c) (Dyad.le_of_lt hchi)
    have hR2 := hR xR (Dyad.le_of_lt hxR1) hxR2
    have hdL := Dyad.eqv_trans (Dyad.sub_congr hLc hL1) (hdiff mL bL xL c)
    have hdR := Dyad.eqv_trans (Dyad.sub_congr hR2 hRc) (hdiff mR bR c xR)
    have heq := Dyad.eqv_trans (Dyad.eqv_symm (Dyad.mul_congr hdL (Dyad.eqv_refl _)))
      (Dyad.eqv_trans hsec (Dyad.mul_congr hdR (Dyad.eqv_refl _)))
    have hdx1 : 0 < (Dyad.sub c xL).num := (Dyad.zero_lt_iff _).mp ((Dyad.sub_pos_iff xL c).mpr hxL2)
    have hdx2 : 0 < (Dyad.sub xR c).num := (Dyad.zero_lt_iff _).mp ((Dyad.sub_pos_iff c xR).mpr hxR1)
    apply hneq
    unfold Dyad.Eqv at heq ⊢; unfold Dyad.mul at heq; dsimp only at heq
    simp only [Dyad.pow2_add_int] at heq
    let d1 := (Dyad.sub c xL).num
    let d2 := (Dyad.sub xR c).num
    let p1 := (2 ^ (Dyad.sub c xL).exp : Int)
    let p2 := (2 ^ (Dyad.sub xR c).exp : Int)
    have hpos : 0 < d1 * d2 * (p1 * p2) :=
      Int.mul_pos (Int.mul_pos hdx1 hdx2) (Int.mul_pos (Dyad.pow2_pos_int _) (Dyad.pow2_pos_int _))
    apply Dyad.int_mul_cancel_right_pos hpos
    have hl : mL.num * (2 ^ mR.exp : Int) * (d1 * d2 * (p1 * p2)) =
              mL.num * d1 * d2 * ((2 ^ mR.exp : Int) * p2 * p1) := by ac_rfl
    have hr : mR.num * (2 ^ mL.exp : Int) * (d1 * d2 * (p1 * p2)) =
              mR.num * d2 * d1 * ((2 ^ mL.exp : Int) * p1 * p2) := by ac_rfl
    rw [hl, hr]; exact heq
  -- Helper: affine form of `powB n` on `[twoMinusInvPow2 t, twoMinusInvPow2 (t+1)]` (`t < n`)!
  have haff_int : ∀ (t : Nat) (htn : t < n) (x : Dyad),
      Dyad.Le (Dyad.twoMinusInvPow2 t) x → Dyad.Le x (Dyad.twoMinusInvPow2 (t + 1)) →
      AgreesAffineAt (powB n) ⟨(2 ^ t : Int), n - 1 - t⟩
        ⟨(3 : Int) - 4 * (2 ^ t : Int), n - t⟩ x := by
    intro t htn x hlo hhi
    unfold AgreesAffineAt
    have hval : Dyad.Eqv ((powB n).fwd x)
        (Dyad.divPow2 (n - 1 - t) (Dyad.sub Dyad.threeHalves (Dyad.mulPow2 t (Dyad.sub Dyad.two x)))) := by
      rcases Dyad.lt_or_eqv_or_gt (Dyad.twoMinusInvPow2 t) x with hlt | heq | hgt
      · exact powB_interior n t htn hlt hhi
      · refine Dyad.eqv_trans ((powB n).fwd_congr (Dyad.eqv_symm heq)) ?_
        refine Dyad.eqv_trans (powB_at_breakpoint n t (by omega)) ?_
        refine Dyad.eqv_symm (Dyad.eqv_trans (Dyad.divPow2_congr (n - 1 - t)
          (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.mulPow2_congr t (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq))))) ?_)
        refine Dyad.eqv_trans (Dyad.divPow2_congr (n - 1 - t)
          (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (Dyad.mulPow2_congr t (Dyad.sub_two_twoMinusInvPow2 t)) (Dyad.mulPow2_invPow2 t)))) ?_
        refine Dyad.eqv_trans (Dyad.divPow2_congr (n - 1 - t) (by decide : Dyad.Eqv (Dyad.sub Dyad.threeHalves Dyad.one) Dyad.halfOne)) ?_
        unfold Dyad.Eqv Dyad.divPow2 Dyad.halfOne Dyad.invPow2; dsimp only
        have hs : 1 + (n - 1 - t) = n - t := by omega
        rw [hs]
      · exact False.elim (Dyad.not_le_of_lt hgt hlo)
    refine Dyad.eqv_trans hval ?_
    unfold Dyad.Eqv Dyad.divPow2 Dyad.sub Dyad.threeHalves Dyad.mulPow2 Dyad.two Dyad.add Dyad.mul; dsimp only
    have hs1 : n - t = (n - 1 - t) + 1 := by omega
    rw [hs1]
    simp only [Int.pow_succ, Int.pow_zero, Dyad.pow2_add_int, Int.mul_one, Int.one_mul]
    let P : Int := (2 ^ (n - 1 - t) : Int)
    let Qp : Int := (2 ^ t : Int)
    let E : Int := (2 ^ x.exp : Int)
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul]
    have c1 : 3 * E * (P * E * (P * 2)) = 3 * (P * E) * (2 * E * P) := by ac_rfl
    have c2 : Qp * (2 * E) * 2 * (P * E * (P * 2)) = 4 * Qp * (P * E) * (2 * E * P) := by ac_rfl
    have c3 : Qp * x.num * 2 * (P * E * (P * 2)) = Qp * x.num * (P * 2) * (2 * E * P) := by ac_rfl
    change 3 * E * (P * E * (P * 2)) - (Qp * (2 * E) * 2 * (P * E * (P * 2)) - Qp * x.num * 2 * (P * E * (P * 2))) =
           Qp * x.num * (P * 2) * (2 * E * P) + (3 * (P * E) * (2 * E * P) - 4 * Qp * (P * E) * (2 * E * P))
    rw [c1, c2, c3]; omega
  -- Helper: affine form on `[0, 1]`, `[2 - 2^{-n}, 2]`, `[2, 3]`!
  have haff_0 : ∀ x, Dyad.Le Dyad.halfOne x → Dyad.Le x Dyad.one →
      AgreesAffineAt (powB n) (Dyad.invPow2 n) Dyad.zero x := by
    intro x _ hx1
    refine Dyad.eqv_trans (powB_le_one n hx1) ?_
    unfold Dyad.Eqv Dyad.divPow2 Dyad.add Dyad.mul Dyad.invPow2 Dyad.zero; dsimp only
    simp [Dyad.pow2_add_int]; ac_rfl
  have haff_steep : ∀ x, Dyad.Le (Dyad.twoMinusInvPow2 n) x → Dyad.Le x Dyad.two →
      AgreesAffineAt (powB n) ⟨(2 ^ n : Int), 0⟩ ⟨2 - 2 * (2 ^ n : Int), 0⟩ x := by
    intro x hlo hhi
    refine Dyad.eqv_trans (powB_zoom n hlo hhi) ?_
    unfold Dyad.Eqv Dyad.sub Dyad.two Dyad.mulPow2 Dyad.add Dyad.mul; dsimp only
    simp only [Int.pow_zero, Int.mul_one, Nat.zero_add, Nat.add_zero]
    rw [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have c1 : (2 - 2 * (2 ^ n : Int)) * (2 ^ x.exp : Int) * (2 ^ x.exp : Int) =
              2 * (2 ^ x.exp : Int) * (2 ^ x.exp : Int) - 2 * (2 ^ n : Int) * (2 ^ x.exp : Int) * (2 ^ x.exp : Int) := by
      rw [Int.sub_mul, Int.sub_mul]
    have c2 : (2 ^ n : Int) * (2 * (2 ^ x.exp : Int)) * (2 ^ x.exp : Int) =
              2 * (2 ^ n : Int) * (2 ^ x.exp : Int) * (2 ^ x.exp : Int) := by ac_rfl
    rw [c1, c2]; omega
  have haff_hi : ∀ x, Dyad.Le Dyad.two x → Dyad.Le x Dyad.three →
      AgreesAffineAt (powB n) Dyad.one Dyad.zero x := by
    intro x hlo _
    refine Dyad.eqv_trans (powB_ge_two n hlo) ?_
    unfold Dyad.Eqv Dyad.add Dyad.mul Dyad.one Dyad.zero; dsimp only; simp
  -- Dispatch on the 4 corner types (`k = 0`, `0 < k < n`, `k = n`, `k = n + 1`)!
  cases k with
  | zero =>
      have hc0 : cornerB n 0 = Dyad.twoMinusInvPow2 0 := by unfold cornerB; simp
      rw [hc0]
      have h0lt : 0 < n := by omega
      apply hslope_neq Dyad.halfOne (Dyad.twoMinusInvPow2 0) (Dyad.twoMinusInvPow2 1)
        (Dyad.invPow2 n) Dyad.zero ⟨1, n - 1⟩ ⟨-1, n⟩
        (by decide) (by decide) (Dyad.twoMinusInvPow2_lt_succ 0)
      · unfold Dyad.Eqv Dyad.invPow2; dsimp only
        have hlt_pow : (2 ^ (n - 1) : Int) < (2 ^ n : Int) := by
          have hs : n = (n - 1) + 1 := by omega
          conv => rhs; rw [hs, Int.pow_succ]
          have := Dyad.pow2_pos_int (n - 1); omega
        simp only [Int.one_mul]; omega
      · intro x h1 h2; exact haff_0 x h1 ((Dyad.le_congr (Dyad.eqv_refl _) Dyad.twoMinusInvPow2_zero).mp h2)
      · intro x h1 h2; simpa using haff_int 0 h0lt x h1 h2
  | succ m =>
      by_cases hmn : m + 1 < n
      · have hc : cornerB n (m + 1) = Dyad.twoMinusInvPow2 (m + 1) := by unfold cornerB; simp [show m + 1 ≤ n by omega]
        rw [hc]
        apply hslope_neq (Dyad.twoMinusInvPow2 m) (Dyad.twoMinusInvPow2 (m + 1)) (Dyad.twoMinusInvPow2 (m + 2))
          ⟨(2 ^ m : Int), n - 1 - m⟩ ⟨(3 : Int) - 4 * (2 ^ m : Int), n - m⟩
          ⟨(2 ^ (m + 1) : Int), n - 1 - (m + 1)⟩ ⟨(3 : Int) - 4 * (2 ^ (m + 1) : Int), n - (m + 1)⟩
          (Dyad.twoMinusInvPow2_pos m) (Dyad.twoMinusInvPow2_lt_succ m) (Dyad.twoMinusInvPow2_lt_succ (m + 1))
        · unfold Dyad.Eqv; dsimp only
          have hs : n - 1 - m = (n - 1 - (m + 1)) + 1 := by omega
          rw [hs, Int.pow_succ, Int.pow_succ]
          have h1 := Dyad.pow2_pos_int m; have h2 := Dyad.pow2_pos_int (n - 1 - (m + 1))
          have hR : (2 ^ m : Int) * 2 * ((2 ^ (n - 1 - (m + 1)) : Int) * 2) =
                    4 * ((2 ^ m : Int) * (2 ^ (n - 1 - (m + 1)) : Int)) := by
            have h22 : (2 : Int) * 2 = 4 := by decide
            rw [← h22]; ac_rfl
          rw [hR]
          have hpos := Int.mul_pos h1 h2; omega
        · intro x h1 h2; exact haff_int m (by omega) x h1 h2
        · intro x h1 h2; exact haff_int (m + 1) hmn x h1 h2
      · by_cases hmeq : m + 1 = n
        · -- Penultimate corner `n` at `2 - 2^{-n}`: left slope `2^{n-1}`, right slope `2^n` (ratio 1:2)!
          have hc : cornerB n (m + 1) = Dyad.twoMinusInvPow2 n := by unfold cornerB; simp [hmeq]
          rw [hc]
          apply hslope_neq (Dyad.twoMinusInvPow2 m) (Dyad.twoMinusInvPow2 n) Dyad.two
            ⟨(2 ^ m : Int), n - 1 - m⟩ ⟨(3 : Int) - 4 * (2 ^ m : Int), n - m⟩
            ⟨(2 ^ n : Int), 0⟩ ⟨2 - 2 * (2 ^ n : Int), 0⟩
            (Dyad.twoMinusInvPow2_pos m) (by rw [← hmeq]; exact Dyad.twoMinusInvPow2_lt_succ m) (Dyad.twoMinusInvPow2_lt_two n)
          · unfold Dyad.Eqv; dsimp only
            have h0 : n - 1 - m = 0 := by omega
            rw [h0, ← hmeq, Int.pow_zero, Int.pow_succ]
            have := Dyad.pow2_pos_int m; omega
          · intro x h1 h2; exact haff_int m (by omega) x h1 (by rw [hmeq]; exact h2)
          · intro x h1 h2; exact haff_steep x h1 h2
        · -- Final corner `n + 1` at `2`: left slope `2^n` (`n ≥ 1`), right slope `1`!
          have hgt : ¬ (m + 1 ≤ n) := by omega
          have hc : cornerB n (m + 1) = Dyad.two := by unfold cornerB; simp [hgt]
          rw [hc]
          apply hslope_neq (Dyad.twoMinusInvPow2 n) Dyad.two Dyad.three
            ⟨(2 ^ n : Int), 0⟩ ⟨2 - 2 * (2 ^ n : Int), 0⟩ Dyad.one Dyad.zero
            (Dyad.twoMinusInvPow2_pos n) (Dyad.twoMinusInvPow2_lt_two n) (by decide)
          · unfold Dyad.Eqv Dyad.one; dsimp only; simp
            have hn1 : 1 ≤ n := by omega
            have h2 := Dyad.pow2_mono_le hn1
            have h2' : (2 ^ 1 : Int) = 2 := by decide
            rw [h2'] at h2; omega
          · intro x h1 h2; exact haff_steep x h1 h2
          · intro x h1 h2; exact haff_hi x h1 h2

/-- Exact piecewise-affine partition representation of a `DyadHomeo` `w`:
    `cuts` splits `(0, ∞)` into `pieces.length = cuts.length + 1` intervals, and on each interval
    `idx` (`cuts[i] ≤ x` for `i < idx`, `x ≤ cuts[i]` for `idx ≤ i`), `w` agrees with `pieces[idx]`. -/
def ValidPL (w : DyadHomeo) (cuts : List Dyad) (pieces : List (Dyad × Dyad)) : Prop :=
  pieces.length = cuts.length + 1 ∧
  (∀ i j (hi : i < cuts.length) (hj : j < cuts.length), i < j → Dyad.Lt cuts[i] cuts[j]) ∧
  ∀ idx (hidx : idx < pieces.length) (x : Dyad), Dyad.Lt Dyad.zero x →
    (∀ i (hi : i < cuts.length), i < idx → Dyad.Le cuts[i] x) →
    (∀ i (hi : i < cuts.length), idx ≤ i → Dyad.Le x cuts[i]) →
    AgreesAffineAt w (pieces[idx]).1 (pieces[idx]).2 x

/-- Helper: in any strictly sorted list `cuts`, for any `c` NOT equivalent to any `cuts[i]`,
    there exists a cell index `idx ≤ cuts.length` and an open interval `(lo', hi')` around `c`
    lying strictly inside cell `idx`! -/
private theorem open_nbhd_in_cell (cuts : List Dyad) (c lo hi : Dyad)
    (hsorted : ∀ i j (hi : i < cuts.length) (hj : j < cuts.length), i < j → Dyad.Lt cuts[i] cuts[j])
    (hlo : Dyad.Lt lo c) (hhi : Dyad.Lt c hi)
    (hnotmem : ∀ i (hi : i < cuts.length), ¬ Dyad.Eqv cuts[i] c) :
    ∃ (idx : Nat) (lo' hi' : Dyad), idx ≤ cuts.length ∧
      Dyad.Le lo lo' ∧ Dyad.Lt lo' c ∧ Dyad.Lt c hi' ∧ Dyad.Le hi' hi ∧
      (∀ i (hi : i < cuts.length), i < idx → Dyad.Le cuts[i] lo') ∧
      (∀ i (hi : i < cuts.length), idx ≤ i → Dyad.Le hi' cuts[i]) := by
  -- Find exact split index `idx = count of elements < c` by direct recursion on `cuts`!
  induction cuts generalizing lo hi with
  | nil =>
      exact ⟨0, lo, hi, Nat.le_refl 0, Dyad.le_refl lo, hlo, hhi, Dyad.le_refl hi,
             fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | cons a rest ih =>
      have hne_a : ¬ Dyad.Eqv a c := hnotmem 0 (by simp)
      have hrest_sorted : ∀ i j (hi : i < rest.length) (hj : j < rest.length), i < j → Dyad.Lt rest[i] rest[j] := by
        intro i j hi1 hj1 hij
        exact hsorted (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
      have hrest_notmem : ∀ i (hi : i < rest.length), ¬ Dyad.Eqv rest[i] c := fun i hi1 => hnotmem (i + 1) (by simp; omega)
      rcases Dyad.lt_or_eqv_or_gt a c with hlt | heq | hgt
      · -- `a < c`: lift `lo` to `max(lo, a)` and recurse on `rest`!
        let lo1 := if Dyad.leb lo a then a else lo
        have hlo_le : Dyad.Le lo lo1 := by
          unfold lo1; match h : Dyad.leb lo a with
          | true => exact Dyad.leb_true_iff.mp h
          | false => exact Dyad.le_refl lo
        have ha_le : Dyad.Le a lo1 := by
          unfold lo1; match h : Dyad.leb lo a with
          | true => exact Dyad.le_refl a
          | false => exact Dyad.le_of_lt (Dyad.leb_false_iff.mp h)
        have hlo1_lt : Dyad.Lt lo1 c := by
          unfold lo1; match h : Dyad.leb lo a with
          | true => exact hlt
          | false => exact hlo
        rcases ih lo1 hi hrest_sorted hlo1_lt hhi hrest_notmem with ⟨idx, lo', hi', hidx, h1, h2, h3, h4, h5, h6⟩
        refine ⟨idx + 1, lo', hi', by simp; omega, Dyad.le_trans hlo_le h1, h2, h3, h4, ?_, ?_⟩
        · intro i hi1 hilt
          cases i with
          | zero => exact Dyad.le_trans ha_le h1
          | succ m => exact h5 m (by simp at hi1; omega) (by omega)
        · intro i hi1 hige
          cases i with
          | zero => omega
          | succ m => exact h6 m (by simp at hi1; omega) (by omega)
      · exact False.elim (hne_a heq)
      · -- `c < a`: since `cuts` is strictly sorted, EVERY element of `a :: rest` is `> c`, so `idx = 0`!
        let hi1 := if Dyad.leb a hi then a else hi
        have hhi1_le : Dyad.Le hi1 hi := by
          unfold hi1; match h : Dyad.leb a hi with
          | true => exact Dyad.leb_true_iff.mp h
          | false => exact Dyad.le_refl hi
        have hhi1_le_a : Dyad.Le hi1 a := by
          unfold hi1; match h : Dyad.leb a hi with
          | true => exact Dyad.le_refl a
          | false => exact Dyad.le_of_lt (Dyad.leb_false_iff.mp h)
        have hc_lt_hi1 : Dyad.Lt c hi1 := by
          unfold hi1; match h : Dyad.leb a hi with
          | true => exact hgt
          | false => exact hhi
        refine ⟨0, lo, hi1, Nat.zero_le _, Dyad.le_refl lo, hlo, hc_lt_hi1, hhi1_le,
                fun _ _ hilt => absurd hilt (Nat.not_lt_zero _), ?_⟩
        intro i hi1' _
        cases i with
        | zero => exact hhi1_le_a
        | succ m =>
            have ha_lt := hsorted 0 (m + 1) (by simp) hi1' (by omega)
            exact Dyad.le_trans hhi1_le_a (Dyad.le_of_lt ha_lt)

/-- **Corner Membership Lemma**: In ANY `ValidPL (powB n) cuts pieces` (`n ≥ 1`), EVERY corner `cornerB n k`
    (`k = 0 .. n + 1`) MUST appear (up to `Dyad.Eqv`) in `cuts`! -/
theorem powB_every_corner_in_cuts (n : Nat) (hn : 1 ≤ n)
    (cuts : List Dyad) (pieces : List (Dyad × Dyad))
    (hvp : ValidPL (powB n) cuts pieces) (k : Nat) (hk : k ≤ n + 1) :
    ∃ i : Nat, ∃ (_ : i < cuts.length), Dyad.Eqv cuts[i] (cornerB n k) := by
  -- Constructive finite search through `cuts` (`decEqv` is decidable, ZERO choice!).
  have hdec_aux : ∀ l : List Dyad,
      (∃ i : Nat, ∃ (_ : i < l.length), Dyad.Eqv l[i] (cornerB n k)) ∨
      (∀ i (hi : i < l.length), ¬ Dyad.Eqv l[i] (cornerB n k)) := by
    intro l
    induction l with
    | nil => exact Or.inr (fun _ h => absurd h (Nat.not_lt_zero _))
    | cons a r ih =>
        by_cases h : Dyad.Eqv a (cornerB n k)
        · exact Or.inl ⟨0, by simp, h⟩
        · rcases ih with ⟨i, hi, he⟩ | hno
          · exact Or.inl ⟨i + 1, by simp; omega, he⟩
          · exact Or.inr (fun i hi => by cases i with | zero => exact h | succ m => exact hno m (by simp at hi; omega))
  have hdec := hdec_aux cuts
  rcases hdec with hfound | hnotmem
  · exact hfound
  · exfalso
    rcases powB_corner_noncollinear_nbhd n hn k hk with ⟨lo, hi, hlo_pos, hloc, hchi, hnoncol⟩
    rcases open_nbhd_in_cell cuts (cornerB n k) lo hi hvp.2.1 hloc hchi hnotmem with
      ⟨idx, lo', hi', hidx_le, hlo_lo', hlo'_c, hc_hi', hhi'_hi, hle_lo', hhi'_le⟩
    have hidx_lt : idx < pieces.length := by rw [hvp.1]; omega
    have hlo'_pos : Dyad.Lt Dyad.zero lo' := Dyad.lt_of_lt_of_le hlo_pos hlo_lo'
    have hc_pos : Dyad.Lt Dyad.zero (cornerB n k) := Dyad.lt_trans hlo'_pos hlo'_c
    have hhi'_pos : Dyad.Lt Dyad.zero hi' := Dyad.lt_trans hc_pos hc_hi'
    have haL := hvp.2.2 idx hidx_lt lo' hlo'_pos hle_lo'
      (fun i hi1 hige => Dyad.le_trans (Dyad.le_of_lt (Dyad.lt_trans hlo'_c hc_hi')) (hhi'_le i hi1 hige))
    have haC := hvp.2.2 idx hidx_lt (cornerB n k) hc_pos
      (fun i hi1 hilt => Dyad.le_trans (hle_lo' i hi1 hilt) (Dyad.le_of_lt hlo'_c))
      (fun i hi1 hige => Dyad.le_trans (Dyad.le_of_lt hc_hi') (hhi'_le i hi1 hige))
    have haR := hvp.2.2 idx hidx_lt hi' hhi'_pos
      (fun i hi1 hilt => Dyad.le_trans (hle_lo' i hi1 hilt) (Dyad.le_of_lt (Dyad.lt_trans hlo'_c hc_hi')))
      hhi'_le
    exact hnoncol lo' hi' hlo_lo' hlo'_c hc_hi' hhi'_hi (secantEqual_of_affine haL haC haR)

/-- **EXACT IRREDUCIBLE PIECE-COUNT LOWER BOUND (`theorem_powB_piece_lower_bound`)**:
    For EVERY `n ≥ 1`, ANY `ValidPL (powB n) cuts pieces` MUST satisfy **`n + 3 ≤ pieces.length`**!
    In particular, **`sqB k := powB (2^k)` requires `≥ 2^k + 3` pieces** (strictly exponential and `> 5` for ALL `k ≥ 2`)! -/
theorem theorem_powB_piece_lower_bound (n : Nat) (hn : 1 ≤ n)
    (cuts : List Dyad) (pieces : List (Dyad × Dyad))
    (hvp : ValidPL (powB n) cuts pieces) :
    n + 3 ≤ pieces.length := by
  -- Prove by induction on `m ≤ n + 1` that `∃ i < cuts.length, m ≤ i ∧ Eqv cuts[i] (cornerB n m)`!
  have hchain : ∀ m : Nat, m ≤ n + 1 →
      ∃ i : Nat, ∃ (_ : i < cuts.length), m ≤ i ∧ Dyad.Eqv cuts[i] (cornerB n m) := by
    intro m
    induction m with
    | zero =>
        intro hm
        rcases powB_every_corner_in_cuts n hn cuts pieces hvp 0 hm with ⟨i, hi, he⟩
        exact ⟨i, hi, Nat.zero_le i, he⟩
    | succ k ih =>
        intro hsk
        rcases ih (by omega) with ⟨i0, hi0, hki0, he0⟩
        rcases powB_every_corner_in_cuts n hn cuts pieces hvp (k + 1) hsk with ⟨i1, hi1, he1⟩
        have hlt_c : Dyad.Lt cuts[i0] cuts[i1] :=
          (Dyad.lt_congr (Dyad.eqv_symm he0) (Dyad.eqv_symm he1)).mp (cornerB_strict_mono n k (by omega))
        have hi0_lt_i1 : i0 < i1 := by
          by_cases h : i0 < i1
          · exact h
          · by_cases heq : i0 = i1
            · subst heq; exact False.elim (Dyad.lt_irrefl hlt_c)
            · have hrev := hvp.2.1 i1 i0 hi1 hi0 (by omega)
              exact False.elim (Dyad.lt_irrefl (Dyad.lt_trans hlt_c hrev))
        exact ⟨i1, hi1, by omega, he1⟩
  rcases hchain (n + 1) (Nat.le_refl _) with ⟨i, hi, hle, _⟩
  rw [hvp.1]; omega

theorem theorem_sqB_exp_piece_lower_bound (k : Nat)
    (cuts : List Dyad) (pieces : List (Dyad × Dyad))
    (hvp : ValidPL (sqB k) cuts pieces) :
    2 ^ k + 3 ≤ pieces.length ∧ (2 ≤ k → 5 < pieces.length) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hlb := theorem_powB_piece_lower_bound (2 ^ k) h1 cuts pieces hvp
  refine ⟨hlb, fun hk2 => ?_⟩
  have h4 : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
    simpa using this
  omega

-- =============================================================================
-- SECTION 6: Exact `d_max ≤ 1` vs `d_max = 2` Four-Way Sharp Phase-Transition Theorem
--            (Constructive Witnesses for ALL Four Separations + Downward Back-Propagation!)
-- =============================================================================

/-- Exact `(0, 0)` unit-interval bump reached by `K I I` (`ast = 9`, `d_max = 2`) in `BF` mode:
    `bumpKII := x_0 ; x_0 ; bfBridge(X)` (`4` pieces on `(0, 1]`, `bumpKII(1/2) = 3/4 ≠ 1/2`)! -/
def bumpKII : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.raise0 2) (DyadHomeo.bfBridge DyadHomeo.genX)

/-- Exact `(0, 0)` wire reached by `K I I` in `NB` mode: `nbKII := x_0 ; x_0 ; nbBridgeTrue(X) ≃ id`! -/
def nbKII : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.raise0 2) (DyadHomeo.nbBridgeTrue DyadHomeo.genX)

theorem bumpKII_properties :
    PotBandOK 0 0 bumpKII ∧
    PotBandOK 1 1 bumpKII ∧
    Dyad.Eqv (bumpKII.fwd Dyad.one) Dyad.one ∧
    Dyad.Eqv (bumpKII.fwd Dyad.halfOne) Dyad.threeQuarters ∧
    Dyad.Eqv (nbKII.fwd Dyad.halfOne) Dyad.halfOne ∧
    ¬ DyadHomeo.HomeoEqv bumpKII DyadHomeo.id ∧
    ¬ DyadHomeo.HomeoEqv bumpKII nbKII ∧
    (∀ a b : Nat, ¬ DyadHomeo.HomeoEqv bumpKII (psi11 a b)) := by
  have hX : PotBandOK 1 0 DyadHomeo.genX := bandSupported_genX
  have h00 : PotBandOK 0 0 bumpKII := potBandOK_comp (potBandOK_raise0 0 2) (potBandOK_bfBridge hX)
  have h11 : PotBandOK 1 1 bumpKII := by
    unfold PotBandOK at h00 ⊢
    have h0 : ((0 : Nat) : Int) - (0 : Nat) = 0 := rfl
    have h1 : ((1 : Nat) : Int) - (1 : Nat) = 0 := rfl
    rw [h0] at h00; rw [h1]; exact intBand_mono (by decide) h00
  have hb1 : Dyad.Eqv (bumpKII.fwd Dyad.one) Dyad.one := by decide
  have hbhalf : Dyad.Eqv (bumpKII.fwd Dyad.halfOne) Dyad.threeQuarters := by decide
  have hnhalf : Dyad.Eqv (nbKII.fwd Dyad.halfOne) Dyad.halfOne := by decide
  have hne_id : ¬ DyadHomeo.HomeoEqv bumpKII DyadHomeo.id := by
    intro heq
    have hc := Dyad.eqv_trans (Dyad.eqv_symm hbhalf) (heq Dyad.halfOne (by decide))
    exact (by decide : ¬ Dyad.Eqv Dyad.threeQuarters Dyad.halfOne) hc
  have hne_nb : ¬ DyadHomeo.HomeoEqv bumpKII nbKII := by
    intro heq
    have hc := Dyad.eqv_trans (Dyad.eqv_symm hbhalf) (Dyad.eqv_trans (heq Dyad.halfOne (by decide)) hnhalf)
    exact (by decide : ¬ Dyad.Eqv Dyad.threeQuarters Dyad.halfOne) hc
  exact ⟨h00, h11, hb1, hbhalf, hnhalf, hne_id, hne_nb, not_psi11_of_fixes_one_nonid hb1 hne_id⟩

theorem lift_congr {f g : DyadHomeo} (h : DyadHomeo.HomeoEqv f g) :
    DyadHomeo.HomeoEqv (DyadHomeo.lift f) (DyadHomeo.lift g) := by
  intro x hx
  change Dyad.Eqv (DyadHomeo.liftFwd f x) (DyadHomeo.liftFwd g x)
  unfold DyadHomeo.liftFwd
  match h1 : Dyad.leb x Dyad.one with
  | true => exact Dyad.eqv_refl x
  | false =>
      have hgt1 := Dyad.leb_false_iff.mp h1
      have hpos : Dyad.Lt Dyad.zero (Dyad.subOne x) :=
        (Dyad.lt_congr (by decide : Dyad.Eqv (Dyad.addInt Dyad.one (-1)) Dyad.zero)
          (Dyad.addInt_negOne_eqv_subOne x)).mp ((Dyad.addInt_lt_addInt_iff Dyad.one x (-1)).mpr hgt1)
      exact Dyad.addOne_congr (h (Dyad.subOne x) hpos)

theorem invHomeo_congr {f g : DyadHomeo} (h : DyadHomeo.HomeoEqv f g) :
    DyadHomeo.HomeoEqv (DyadHomeo.invHomeo f) (DyadHomeo.invHomeo g) := by
  intro y hy
  have h1 := h (f.inv y) (f.inv_pos hy)
  have h2 := Dyad.eqv_trans (Dyad.eqv_symm h1) (f.fwd_inv y)
  exact Dyad.eqv_trans (Dyad.eqv_symm (g.inv_fwd (f.inv y))) (g.inv_congr h2)

theorem bfBridge_congr {f g : DyadHomeo} (h : DyadHomeo.HomeoEqv f g) :
    DyadHomeo.HomeoEqv (DyadHomeo.bfBridge f) (DyadHomeo.bfBridge g) :=
  DyadHomeo.comp_congr (lift_congr h) (DyadHomeo.homeoEqv_refl _)

theorem nbBridgeTrue_congr {f g : DyadHomeo} (h : DyadHomeo.HomeoEqv f g) :
    DyadHomeo.HomeoEqv (DyadHomeo.nbBridgeTrue f) (DyadHomeo.nbBridgeTrue g) :=
  DyadHomeo.comp_congr (DyadHomeo.homeoEqv_refl _) h

theorem bandSupported_congr {R : Dyad} {Δ : Int} {f g : DyadHomeo}
    (heq : DyadHomeo.HomeoEqv f g) (hb : BandSupported R Δ f) : BandSupported R Δ g :=
  ⟨hb.1, fun x hx hRx => Dyad.eqv_trans (Dyad.eqv_symm (heq x hx)) (hb.2 x hx hRx)⟩

theorem bandSupported_unique_delta {R1 R2 : Dyad} {Δ1 Δ2 : Int} {w : DyadHomeo}
    (h1 : BandSupported R1 Δ1 w) (h2 : BandSupported R2 Δ2 w) : Δ1 = Δ2 := by
  let x := if Dyad.leb R1 R2 then R2 else R1
  have hR1 : Dyad.Le R1 x := by
    unfold x; match h : Dyad.leb R1 R2 with
    | true => exact Dyad.leb_true_iff.mp h
    | false => exact Dyad.le_refl R1
  have hR2 : Dyad.Le R2 x := by
    unfold x; match h : Dyad.leb R1 R2 with
    | true => exact Dyad.le_refl R2
    | false => exact Dyad.le_of_lt (Dyad.leb_false_iff.mp h)
  have hxpos : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le h1.1 hR1
  exact Dyad.addInt_cancel_eqv (Dyad.eqv_trans (Dyad.eqv_symm (h1.2 x hxpos hR1)) (h2.2 x hxpos hR2))

/-- Helper: `(bfBridge genX)` has exact minimal band `R_min = 3 > 2`, proved by `x = 5/2` (`7/8 ≠ 1/2`)! -/
theorem bfBridge_genX_strict_R3 :
    PotBandOK 2 0 (DyadHomeo.bfBridge DyadHomeo.genX) ∧
    Dyad.Eqv ((DyadHomeo.bfBridge DyadHomeo.genX).fwd Dyad.fiveHalves) Dyad.sevenEighths ∧
    ¬ BandSupported Dyad.two (-2) (DyadHomeo.bfBridge DyadHomeo.genX) ∧
    Dyad.Eqv ((DyadHomeo.bfBridge DyadHomeo.genX).fwd Dyad.threeHalves) Dyad.fiveEighths ∧
    Dyad.Eqv ((DyadHomeo.nbBridgeTrue DyadHomeo.genX).fwd Dyad.threeHalves) Dyad.threeEighths ∧
    ¬ DyadHomeo.HomeoEqv (DyadHomeo.bfBridge DyadHomeo.genX) (DyadHomeo.nbBridgeTrue DyadHomeo.genX) := by
  have hpb : PotBandOK 2 0 (DyadHomeo.bfBridge DyadHomeo.genX) := potBandOK_bfBridge bandSupported_genX
  have h52 : Dyad.Eqv ((DyadHomeo.bfBridge DyadHomeo.genX).fwd Dyad.fiveHalves) Dyad.sevenEighths := by decide
  have hnot2 : ¬ BandSupported Dyad.two (-2) (DyadHomeo.bfBridge DyadHomeo.genX) := by
    intro hb
    have h1 := hb.2 Dyad.fiveHalves (by decide) (by decide)
    have hc := Dyad.eqv_trans (Dyad.eqv_symm h52) h1
    exact (by decide : ¬ Dyad.Eqv Dyad.sevenEighths (Dyad.addInt Dyad.fiveHalves (-2))) hc
  have hbf32 : Dyad.Eqv ((DyadHomeo.bfBridge DyadHomeo.genX).fwd Dyad.threeHalves) Dyad.fiveEighths := by decide
  have hnb32 : Dyad.Eqv ((DyadHomeo.nbBridgeTrue DyadHomeo.genX).fwd Dyad.threeHalves) Dyad.threeEighths := by decide
  have hne : ¬ DyadHomeo.HomeoEqv (DyadHomeo.bfBridge DyadHomeo.genX) (DyadHomeo.nbBridgeTrue DyadHomeo.genX) := by
    intro heq
    have hc := Dyad.eqv_trans (Dyad.eqv_symm hbf32) (Dyad.eqv_trans (heq Dyad.threeHalves (by decide)) hnb32)
    exact (by decide : ¬ Dyad.Eqv Dyad.fiveEighths Dyad.threeEighths) hc
  exact ⟨hpb, h52, hnot2, hbf32, hnb32, hne⟩

/-- Explicit `OpReach` reachability of `K I` (`ast = 6`, `d_max = 2`) reaching `R_min = 3 > 2` in 2 steps! -/
theorem termKI_reaches_R3 :
    isClosed termKI ∧ lamDepth termKI = 2 ∧ astSize termKI = 6 ∧
    ∃ s : OpNetState, ∃ e20 : PotEdge,
      OpReach .bf 2 (compileOpNet termKI) s 2 ∧
      e20 ∈ s.edges ∧ e20.src = 2 ∧ e20.tgt = 0 ∧
      DyadHomeo.HomeoEqv e20.w (DyadHomeo.bfBridge DyadHomeo.genX) ∧
      ¬ BandSupported Dyad.two (-2) e20.w := by
  let s0 := compileOpNet termKI
  let e00 : PotEdge := ⟨0, 0, DyadHomeo.id⟩
  have h00 : e00 ∈ s0.edges := List.mem_cons_self
  let s1 : OpNetState := { edges := ⟨1, 0, DyadHomeo.bfBridge DyadHomeo.id⟩ :: s0.edges, fanWeights := s0.fanWeights }
  have hs1 : OpStep .bf 2 s0 s1 := OpStep.beta_LA_bf s0 e00 rfl h00 (by decide)
  let e10 : PotEdge := ⟨1, 0, DyadHomeo.bfBridge DyadHomeo.id⟩
  let e20 : PotEdge := ⟨2, 0, DyadHomeo.bfBridge e10.w⟩
  let s2 : OpNetState := { edges := e20 :: s1.edges, fanWeights := s1.fanWeights }
  have hs2 : OpStep .bf 2 s1 s2 := OpStep.beta_LA_bf s1 e10 rfl List.mem_cons_self (by decide)
  have hr2 : OpReach .bf 2 s0 s2 2 := OpReach.step (OpReach.step (OpReach.refl s0) hs1) hs2
  have heqv : DyadHomeo.HomeoEqv e20.w (DyadHomeo.bfBridge DyadHomeo.genX) := bfBridge_congr DyadHomeo.bfBridge_id
  refine ⟨by decide, by decide, by decide, s2, e20, hr2, List.mem_cons_self, rfl, rfl, heqv, ?_⟩
  intro hb2
  exact bfBridge_genX_strict_R3.2.2.1 (bandSupported_congr heqv hb2)

/-- Explicit `OpReach` reachability of `K I I` (`termKII`, `ast = 9`, `d_max = 2`) in BOTH `BF` and `NB`:
    - In `BF`, reaches `(2, 0)` `≃ bfBridge genX` (`5/8` at `3/2`) AND `(0, 0)` `≃ bumpKII` (`3/4 ≠ 1/2` at `1/2`, non-`id`!)
    - In `NB`, reaches `(2, 0)` `≃ nbBridgeTrue genX` (`3/8` at `3/2`) AND `(0, 0)` `≃ nbKII ≃ id` (`1/2` at `1/2`)! -/
theorem termKII_bf_and_nb_reach :
    isClosed termKII ∧ lamDepth termKII = 2 ∧ astSize termKII = 9 ∧
    (∃ sBF : OpNetState, ∃ e20 e00 : PotEdge,
      OpReach .bf 2 (compileOpNet termKII) sBF 5 ∧
      e20 ∈ sBF.edges ∧ e20.src = 2 ∧ e20.tgt = 0 ∧
      DyadHomeo.HomeoEqv e20.w (DyadHomeo.bfBridge DyadHomeo.genX) ∧
      e00 ∈ sBF.edges ∧ e00.src = 0 ∧ e00.tgt = 0 ∧
      DyadHomeo.HomeoEqv e00.w bumpKII) ∧
    (∃ sNB : OpNetState, ∃ e20 e00 : PotEdge,
      OpReach .nb 2 (compileOpNet termKII) sNB 5 ∧
      e20 ∈ sNB.edges ∧ e20.src = 2 ∧ e20.tgt = 0 ∧
      DyadHomeo.HomeoEqv e20.w (DyadHomeo.nbBridgeTrue DyadHomeo.genX) ∧
      e00 ∈ sNB.edges ∧ e00.src = 0 ∧ e00.tgt = 0 ∧
      DyadHomeo.HomeoEqv e00.w nbKII) := by
  let s0 := compileOpNet termKII
  have h00 : (⟨0, 0, DyadHomeo.id⟩ : PotEdge) ∈ s0.edges := List.mem_cons_self
  have h12 : (⟨1, 2, DyadHomeo.raise0 1⟩ : PotEdge) ∈ s0.edges := by
    simp [s0, compileOpNet, termKII, termKI, termK, termI, compileEdgesAt]
  -- BF 5-step trace
  let e10b : PotEdge := ⟨1, 0, DyadHomeo.bfBridge DyadHomeo.id⟩
  let s1b : OpNetState := { edges := e10b :: s0.edges, fanWeights := s0.fanWeights }
  have hs1b : OpStep .bf 2 s0 s1b := OpStep.beta_LA_bf s0 ⟨0, 0, DyadHomeo.id⟩ rfl h00 (by decide)
  let e20b : PotEdge := ⟨2, 0, DyadHomeo.bfBridge e10b.w⟩
  let s2b : OpNetState := { edges := e20b :: s1b.edges, fanWeights := s1b.fanWeights }
  have hs2b : OpStep .bf 2 s1b s2b := OpStep.beta_LA_bf s1b e10b rfl List.mem_cons_self (by decide)
  let e01b : PotEdge := ⟨0, 1, DyadHomeo.invHomeo e10b.w⟩
  let s3b : OpNetState := { edges := e01b :: s2b.edges, fanWeights := s2b.fanWeights }
  have hs3b : OpStep .bf 2 s2b s3b := OpStep.rev_edge s2b e10b (List.mem_cons_of_mem _ List.mem_cons_self)
  let e02b : PotEdge := ⟨0, 2, DyadHomeo.comp e01b.w (DyadHomeo.raise0 1)⟩
  let s4b : OpNetState := { edges := e02b :: s3b.edges, fanWeights := s3b.fanWeights }
  have hs4b : OpStep .bf 2 s3b s4b :=
    OpStep.splice_comp s3b e01b ⟨1, 2, DyadHomeo.raise0 1⟩ List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h12))) rfl
  let e00b : PotEdge := ⟨0, 0, DyadHomeo.comp e02b.w e20b.w⟩
  let s5b : OpNetState := { edges := e00b :: s4b.edges, fanWeights := s4b.fanWeights }
  have hs5b : OpStep .bf 2 s4b s5b :=
    OpStep.splice_comp s4b e02b e20b List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
  have hr5b : OpReach .bf 2 s0 s5b 5 :=
    OpReach.step (OpReach.step (OpReach.step (OpReach.step (OpReach.step (OpReach.refl s0) hs1b) hs2b) hs3b) hs4b) hs5b
  have he20b_eqv : DyadHomeo.HomeoEqv e20b.w (DyadHomeo.bfBridge DyadHomeo.genX) := bfBridge_congr DyadHomeo.bfBridge_id
  have he02b_eqv : DyadHomeo.HomeoEqv e02b.w (DyadHomeo.raise0 2) :=
    DyadHomeo.comp_congr (invHomeo_congr DyadHomeo.bfBridge_id) (DyadHomeo.homeoEqv_refl _)
  have he00b_eqv : DyadHomeo.HomeoEqv e00b.w bumpKII := DyadHomeo.comp_congr he02b_eqv he20b_eqv
  -- NB 5-step trace (both `id(1) = 1 ≤ 1` and `genX(1) = 1/2 ≤ 1` trigger `beta_LA_nb_true`!)
  let e10n : PotEdge := ⟨1, 0, DyadHomeo.nbBridgeTrue DyadHomeo.id⟩
  let s1n : OpNetState := { edges := e10n :: s0.edges, fanWeights := s0.fanWeights }
  have hs1n : OpStep .nb 2 s0 s1n := OpStep.beta_LA_nb_true s0 ⟨0, 0, DyadHomeo.id⟩ rfl h00 (by decide) (by decide)
  let e20n : PotEdge := ⟨2, 0, DyadHomeo.nbBridgeTrue e10n.w⟩
  let s2n : OpNetState := { edges := e20n :: s1n.edges, fanWeights := s1n.fanWeights }
  have hs2n : OpStep .nb 2 s1n s2n := OpStep.beta_LA_nb_true s1n e10n rfl List.mem_cons_self (by decide) (by decide)
  let e01n : PotEdge := ⟨0, 1, DyadHomeo.invHomeo e10n.w⟩
  let s3n : OpNetState := { edges := e01n :: s2n.edges, fanWeights := s2n.fanWeights }
  have hs3n : OpStep .nb 2 s2n s3n := OpStep.rev_edge s2n e10n (List.mem_cons_of_mem _ List.mem_cons_self)
  let e02n : PotEdge := ⟨0, 2, DyadHomeo.comp e01n.w (DyadHomeo.raise0 1)⟩
  let s4n : OpNetState := { edges := e02n :: s3n.edges, fanWeights := s3n.fanWeights }
  have hs4n : OpStep .nb 2 s3n s4n :=
    OpStep.splice_comp s3n e01n ⟨1, 2, DyadHomeo.raise0 1⟩ List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h12))) rfl
  let e00n : PotEdge := ⟨0, 0, DyadHomeo.comp e02n.w e20n.w⟩
  let s5n : OpNetState := { edges := e00n :: s4n.edges, fanWeights := s4n.fanWeights }
  have hs5n : OpStep .nb 2 s4n s5n :=
    OpStep.splice_comp s4n e02n e20n List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
  have hr5n : OpReach .nb 2 s0 s5n 5 :=
    OpReach.step (OpReach.step (OpReach.step (OpReach.step (OpReach.step (OpReach.refl s0) hs1n) hs2n) hs3n) hs4n) hs5n
  have he10n_eqv : DyadHomeo.HomeoEqv e10n.w DyadHomeo.genX := DyadHomeo.comp_id DyadHomeo.genX
  have he20n_eqv : DyadHomeo.HomeoEqv e20n.w (DyadHomeo.nbBridgeTrue DyadHomeo.genX) := nbBridgeTrue_congr he10n_eqv
  have he02n_eqv : DyadHomeo.HomeoEqv e02n.w (DyadHomeo.raise0 2) :=
    DyadHomeo.comp_congr (invHomeo_congr he10n_eqv) (DyadHomeo.homeoEqv_refl _)
  have he00n_eqv : DyadHomeo.HomeoEqv e00n.w nbKII := DyadHomeo.comp_congr he02n_eqv he20n_eqv
  refine ⟨by decide, by decide, by decide,
          ⟨s5b, e20b, e00b, hr5b,
           List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
           rfl, rfl, he20b_eqv, List.mem_cons_self, rfl, rfl, he00b_eqv⟩,
          ⟨s5n, e20n, e00n, hr5n,
           List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
           rfl, rfl, he20n_eqv, List.mem_cons_self, rfl, rfl, he00n_eqv⟩⟩

/-- Explicit `OpReach` reachability of `termDiffDepth = (λx. x x)(λa. λb. b b)` (`ast = 10`, `d_max = 2`)
    producing a cross-depth `PN` query word `g_w` with **`Δ(g_w) = +1 ≠ 0`**! -/
theorem termDiffDepth_reaches_cross_delta :
    isClosed termDiffDepth ∧ lamDepth termDiffDepth = 2 ∧ astSize termDiffDepth = 10 ∧
    ∃ s : OpNetState, ∃ fa fb : FanEdge, ∃ mid : PotEdge,
      OpReach .bf 2 (compileOpNet termDiffDepth) s 4 ∧
      fa ∈ s.fanWeights ∧ fb ∈ s.fanWeights ∧ mid ∈ s.edges ∧
      fa.tgt = mid.src ∧ fb.tgt = mid.tgt ∧
      fa.src = 1 ∧ fb.src = 2 ∧
      PotBandOK 1 2 (DyadHomeo.pnQuery fa.w mid.w fb.w) ∧
      (∀ R : Dyad, ¬ BandSupported R 0 (DyadHomeo.pnQuery fa.w mid.w fb.w)) := by
  let s0 := compileOpNet termDiffDepth
  have h00 : (⟨0, 0, DyadHomeo.id⟩ : PotEdge) ∈ s0.edges := List.mem_cons_self
  have hfa : (⟨1, 1, 1, DyadHomeo.id⟩ : FanEdge) ∈ s0.fanWeights := by
    simp [s0, compileOpNet, termDiffDepth, termD, compileFansAt, DyadHomeo.raise0, DyadHomeo.iterPow]
  have hfb : (⟨2, 2, 2, DyadHomeo.id⟩ : FanEdge) ∈ s0.fanWeights := by
    simp [s0, compileOpNet, termDiffDepth, termD, compileFansAt, DyadHomeo.raise0]
    exact ⟨0, by decide, rfl, rfl⟩
  let e10 : PotEdge := ⟨1, 0, DyadHomeo.bfBridge DyadHomeo.id⟩
  let s1 : OpNetState := { edges := e10 :: s0.edges, fanWeights := s0.fanWeights }
  have hs1 : OpStep .bf 2 s0 s1 := OpStep.beta_LA_bf s0 ⟨0, 0, DyadHomeo.id⟩ rfl h00 (by decide)
  let e20 : PotEdge := ⟨2, 0, DyadHomeo.bfBridge e10.w⟩
  let s2 : OpNetState := { edges := e20 :: s1.edges, fanWeights := s1.fanWeights }
  have hs2 : OpStep .bf 2 s1 s2 := OpStep.beta_LA_bf s1 e10 rfl List.mem_cons_self (by decide)
  let e02 : PotEdge := ⟨0, 2, DyadHomeo.invHomeo e20.w⟩
  let s3 : OpNetState := { edges := e02 :: s2.edges, fanWeights := s2.fanWeights }
  have hs3 : OpStep .bf 2 s2 s3 := OpStep.rev_edge s2 e20 List.mem_cons_self
  let e12 : PotEdge := ⟨1, 2, DyadHomeo.comp e10.w e02.w⟩
  let s4 : OpNetState := { edges := e12 :: s3.edges, fanWeights := s3.fanWeights }
  have hs4 : OpStep .bf 2 s3 s4 :=
    OpStep.splice_comp s3 e10 e02 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self rfl
  have hr4 : OpReach .bf 2 s0 s4 4 :=
    OpReach.step (OpReach.step (OpReach.step (OpReach.step (OpReach.refl s0) hs1) hs2) hs3) hs4
  have hwf4 := opReach_preserves_opNetWF (show OpReach .bf (lamDepth termDiffDepth) s0 s4 4 from hr4)
  have hpb : PotBandOK 1 2 (DyadHomeo.pnQuery (⟨1, 1, 1, DyadHomeo.id⟩ : FanEdge).w e12.w (⟨2, 2, 2, DyadHomeo.id⟩ : FanEdge).w) :=
    potBandOK_pnQuery (potBandOK_id 1) (hwf4.1 e12 List.mem_cons_self).2.2 (potBandOK_id 2)
  refine ⟨by decide, by decide, by decide, s4, ⟨1, 1, 1, DyadHomeo.id⟩, ⟨2, 2, 2, DyadHomeo.id⟩, e12,
          hr4, hfa, hfb, List.mem_cons_self, rfl, rfl, rfl, rfl, hpb, ?_⟩
  intro R h0
  have hcontra := bandSupported_unique_delta hpb h0
  omega

/-- Explicit `OpReach` reachability of EVERY `powB n` (`n : Nat`) as a live `(1, 1)` wire in ANY
    closed `d_max = 2` term `t` (specifically `termDown11` AND `termExpD2 k`)! -/
theorem depth2_reaches_powB (t : DBTerm) (_ : lamDepth t = 2) (n : Nat) :
    ∃ s : OpNetState, ∃ e11 : PotEdge,
      OpReach .bf 2 (compileOpNet t) s (n + 4) ∧
      e11 ∈ s.edges ∧ e11.src = 1 ∧ e11.tgt = 1 ∧
      DyadHomeo.HomeoEqv e11.w (powB n) := by
  let s0 := compileOpNet t
  have h00 : (⟨0, 0, DyadHomeo.id⟩ : PotEdge) ∈ s0.edges := List.mem_cons_self
  let e10 : PotEdge := ⟨1, 0, DyadHomeo.bfBridge DyadHomeo.id⟩
  let s1 : OpNetState := { edges := e10 :: s0.edges, fanWeights := s0.fanWeights }
  have hs1 : OpStep .bf 2 s0 s1 := OpStep.beta_LA_bf s0 ⟨0, 0, DyadHomeo.id⟩ rfl h00 (by decide)
  let e01 : PotEdge := ⟨0, 1, DyadHomeo.invHomeo e10.w⟩
  let s2 : OpNetState := { edges := e01 :: s1.edges, fanWeights := s1.fanWeights }
  have hs2 : OpStep .bf 2 s1 s2 := OpStep.rev_edge s1 e10 List.mem_cons_self
  let eB : PotEdge := ⟨1, 1, DyadHomeo.bfBridge e01.w⟩
  let s3 : OpNetState := { edges := eB :: s2.edges, fanWeights := s2.fanWeights }
  have hs3 : OpStep .bf 2 s2 s3 := OpStep.beta_LA_bf s2 e01 rfl List.mem_cons_self (by decide)
  let eId1 : PotEdge := ⟨1, 1, DyadHomeo.id⟩
  let s4 : OpNetState := { edges := eId1 :: s3.edges, fanWeights := s3.fanWeights }
  have hs4 : OpStep .bf 2 s3 s4 := OpStep.comm_LK_H_PK s3 1 (by decide)
  have hr4 : OpReach .bf 2 s0 s4 4 :=
    OpReach.step (OpReach.step (OpReach.step (OpReach.step (OpReach.refl s0) hs1) hs2) hs3) hs4
  have heB_eqv : DyadHomeo.HomeoEqv eB.w elemB :=
    bfBridge_congr (invHomeo_congr DyadHomeo.bfBridge_id)
  -- Inductively compose `eB` `n` times via `splice_comp`!
  have hiter : ∀ k : Nat, ∃ sk : OpNetState, ∃ ek : PotEdge,
      OpReach .bf 2 s0 sk (k + 4) ∧
      eB ∈ sk.edges ∧ ek ∈ sk.edges ∧ ek.src = 1 ∧ ek.tgt = 1 ∧
      DyadHomeo.HomeoEqv ek.w (powB k) := by
    intro k
    induction k with
    | zero =>
        exact ⟨s4, eId1, hr4, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, rfl, rfl, DyadHomeo.homeoEqv_refl _⟩
    | succ m ih =>
        rcases ih with ⟨sm, em, hrm, hBm, hemm, hs_m, ht_m, heqv_m⟩
        let em1 : PotEdge := ⟨1, 1, DyadHomeo.comp em.w eB.w⟩
        let sm1 : OpNetState := { edges := em1 :: sm.edges, fanWeights := sm.fanWeights }
        have hstep : OpStep .bf 2 sm sm1 := by
          have hst : em.tgt = eB.src := ht_m
          have h : OpStep .bf 2 sm { edges := ⟨em.src, eB.tgt, DyadHomeo.comp em.w eB.w⟩ :: sm.edges, fanWeights := sm.fanWeights } :=
            OpStep.splice_comp sm em eB hemm hBm hst
          have heq_edge : (⟨em.src, eB.tgt, DyadHomeo.comp em.w eB.w⟩ : PotEdge) = em1 := by
            cases em; simp only at hs_m; subst hs_m; rfl
          rw [heq_edge] at h; exact h
        have hrm1 : OpReach .bf 2 s0 sm1 ((m + 1) + 4) := by
          have hs : (m + 4) + 1 = (m + 1) + 4 := by omega
          rw [← hs]; exact OpReach.step hrm hstep
        exact ⟨sm1, em1, hrm1, List.mem_cons_of_mem _ hBm, List.mem_cons_self, rfl, rfl,
               DyadHomeo.comp_congr heqv_m heB_eqv⟩
  rcases hiter n with ⟨sn, en, hrn, _, henn, hs_n, ht_n, heqv_n⟩
  exact ⟨sn, en, hrn, henn, hs_n, ht_n, heqv_n⟩

/-- **HEADLINE GRAND FOUR-WAY SHARP PHASE-TRANSITION THEOREM (`theorem_depth1_vs_depth2_fourway_phase_transition`)**:
    Constructively machine-verifies ALL FOUR sharp separations between `d_max ≤ 1` (collapsed in `70B1`)
    and `d_max = 2` (window `[1, 3]`):
    - **(1) Cross-Depth `Δ ≠ 0` Separation**: `d_max = 1` forces `Δ(g_w) = 0` universally vs closed `d_max = 2`
      witness `termDiffDepth` (`ast = 10`) reaching `Δ(g_w) = +1 ≠ 0`!
    - **(2) `BF` vs `NB` Divergence Separation**: `d_max = 1` has `100%` wire-for-wire `BF == NB` on `id` & `psi n`
      vs closed `d_max = 2` witness `termKII` (`ast = 9`) separating `BF` (`5/8`, `bumpKII(1/2) = 3/4`) from `NB` (`3/8`, `nbKII(1/2) = 1/2`)!
    - **(3) `R_min = 3 > 2` & Exponential Piece-Explosion (`2^k + 3 > 5`) vs `O(1)` `BandSLP` Collapse**:
      `d_max = 1` obeys `R ≤ 2` universally vs `termKI` (`ast = 6`) reaching `R_min = 3`, AND closed `d_max = 2`
      family `termExpD2 k = C2^k(L_OP) I D` reaching `sqB k = B^{2^k}` with **`≥ 2^k + 3` irreducible pieces**
      (`> 5` for ALL `k ≥ 2`) YET exact **`O(1)`** symbolic evaluation `evalPowBFast`!
    - **(4) Downward Back-Propagation Theorem (`φ = 2 → φ = 1, 0`)**:
      Refutes downward isolation: `(0, 0)` escapes `id` (`termKII` → `bumpKII`) AND `(1, 1)` escapes
      `{ (psi a)⁻¹ ; (psi b) }` BOTH via `bumpKII` AND via EVERY `powB n` (`n ≥ 2`) reached in `termDown11` & `termExpD2 k`! -/
theorem theorem_depth1_vs_depth2_fourway_phase_transition :
    -- (1) Cross-depth `Δ ≠ 0` separation (`d_max = 1` has `Δ = 0` vs `termDiffDepth` has `Δ = +1 ≠ 0`)
    ((∀ (mode : OpMode) (t : DBTerm) (u : Nat) (s : OpNetState),
        lamDepth t = 1 → OpReach mode 1 (compileOpNet t) s u →
        ∀ fa fb mid, fa ∈ s.fanWeights → fb ∈ s.fanWeights → mid ∈ s.edges →
          fa.tgt = mid.src → fb.tgt = mid.tgt →
          IntBand 2 0 (DyadHomeo.pnQuery fa.w mid.w fb.w)) ∧
     (isClosed termDiffDepth ∧ lamDepth termDiffDepth = 2 ∧
      ∃ s fa fb mid, OpReach .bf 2 (compileOpNet termDiffDepth) s 4 ∧
        fa ∈ s.fanWeights ∧ fb ∈ s.fanWeights ∧ mid ∈ s.edges ∧
        fa.tgt = mid.src ∧ fb.tgt = mid.tgt ∧
        PotBandOK 1 2 (DyadHomeo.pnQuery fa.w mid.w fb.w) ∧
        ∀ R : Dyad, ¬ BandSupported R 0 (DyadHomeo.pnQuery fa.w mid.w fb.w))) ∧
    -- (2) `BF` vs `NB` wire divergence (`d_max = 1` has `BF == NB` vs `termKII` strictly diverges!)
    ((DyadHomeo.HomeoEqv (DyadHomeo.nativeBetaBridge DyadHomeo.id) (DyadHomeo.bfBridge DyadHomeo.id) ∧
      ∀ n : Nat, DyadHomeo.HomeoEqv (DyadHomeo.nativeBetaBridge (psi n)) (DyadHomeo.bfBridge (psi n))) ∧
     (isClosed termKII ∧ lamDepth termKII = 2 ∧
      ¬ DyadHomeo.HomeoEqv (DyadHomeo.bfBridge DyadHomeo.genX) (DyadHomeo.nbBridgeTrue DyadHomeo.genX) ∧
      ¬ DyadHomeo.HomeoEqv bumpKII nbKII)) ∧
    -- (3) `R_min = 3 > 2` (`termKI`) + exponential `≥ 2^k + 3` pieces (`termExpD2 k` / `sqB k`) vs `O(1)` `evalPowBFast`!
    ((isClosed termKI ∧ lamDepth termKI = 2 ∧
      ∃ s e20, OpReach .bf 2 (compileOpNet termKI) s 2 ∧ e20 ∈ s.edges ∧ ¬ BandSupported Dyad.two (-2) e20.w) ∧
     (∀ k : Nat, isClosed (termExpD2 k) ∧ lamDepth (termExpD2 k) = 2 ∧
      (∀ cuts pieces, ValidPL (sqB k) cuts pieces → 2 ^ k + 3 ≤ pieces.length ∧ (2 ≤ k → 5 < pieces.length)) ∧
      (∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv (evalPowBFast (2 ^ k) x) ((sqB k).fwd x)))) ∧
    -- (4) Downward back-propagation (`φ = 2 → φ = 0, 1`): `(0,0)` escapes `id` AND `(1,1)` escapes `Ψ`-coboundary!
    ((PotBandOK 0 0 bumpKII ∧ ¬ DyadHomeo.HomeoEqv bumpKII DyadHomeo.id) ∧
     (∀ a b : Nat, ¬ DyadHomeo.HomeoEqv bumpKII (psi11 a b)) ∧
     (isClosed termDown11 ∧ lamDepth termDown11 = 2 ∧ astSize termDown11 = 8) ∧
     (∀ n : Nat, 2 ≤ n →
        (∃ s e11, OpReach .bf 2 (compileOpNet termDown11) s (n + 4) ∧
          e11 ∈ s.edges ∧ e11.src = 1 ∧ e11.tgt = 1 ∧ DyadHomeo.HomeoEqv e11.w (powB n)) ∧
        (∀ a b : Nat, ¬ DyadHomeo.HomeoEqv (powB n) (psi11 a b)))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro mode t u s hd1 hr fa fb mid hfa hfb hmid hm1 hm2
    have hr' : OpReach mode (lamDepth t) (compileOpNet t) s u := by rw [hd1]; exact hr
    have hwf := opReach_preserves_opNetWF hr'
    rw [hd1] at hwf
    have hfawf := hwf.2.1 fa hfa; have hfbwf := hwf.2.1 fb hfb; have hmwf := hwf.1 mid hmid
    have ha1 : fa.src = 1 := by have := hfawf.1; have := hfawf.2.1; omega
    have hb1 : fb.src = 1 := by have := hfbwf.1; have := hfbwf.2.1; omega
    have hapb : PotBandOK 1 mid.src fa.w := by rw [← ha1, ← hm1]; exact hfawf.2.2.2
    have hbpb : PotBandOK 1 mid.tgt fb.w := by rw [← hb1, ← hm2]; exact hfbwf.2.2.2
    exact potBandOK_pnQuery hapb hmwf.2.2 hbpb
  · rcases termDiffDepth_reaches_cross_delta with ⟨hc, hd, _, s, fa, fb, mid, hr, hfa, hfb, hmid, hm1, hm2, _, _, hpb, hno⟩
    exact ⟨hc, hd, s, fa, fb, mid, hr, hfa, hfb, hmid, hm1, hm2, hpb, hno⟩
  · exact ⟨DyadHomeo.homeoEqv_trans DyadHomeo.nativeBetaBridge_id (DyadHomeo.homeoEqv_symm DyadHomeo.bfBridge_id),
           fun n => (psi_potBandOK n).2.2⟩
  · exact ⟨by decide, by decide, bfBridge_genX_strict_R3.2.2.2.2.2, bumpKII_properties.2.2.2.2.2.2.1⟩
  · rcases termKI_reaches_R3 with ⟨hc, hd, _, s, e20, hr, hmem, _, _, _, hno2⟩
    exact ⟨hc, hd, s, e20, hr, hmem, hno2⟩
  · intro k
    have ht := termExpD2_closed_and_depth2 k
    exact ⟨ht.1, ht.2.1, fun cuts pieces hvp => theorem_sqB_exp_piece_lower_bound k cuts pieces hvp,
           fun x hx => theorem_evalPowBFast_exact (2 ^ k) x hx⟩
  · exact ⟨bumpKII_properties.1, bumpKII_properties.2.2.2.2.2.1⟩
  · exact bumpKII_properties.2.2.2.2.2.2.2
  · exact ⟨by decide, by decide, by decide⟩
  · intro n hn
    exact ⟨depth2_reaches_powB termDown11 (by decide) n, (theorem_powB_escapes_psi_coboundary n hn).2⟩

-- =============================================================================
-- SECTION 7: 8 Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses
--            & Grand Master Capstone (`track70h1_depth2_exact_threshold_phase_transition_master`)
-- =============================================================================

/-- Pure executable forward functions (ZERO proof fields, `∅`-postulate kernel!). -/
def liftFwdFn (f : Dyad → Dyad) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then x else Dyad.addOne (f (Dyad.subOne x))
def bfBridgeFn (f : Dyad → Dyad) (x : Dyad) : Dyad := DyadHomeo.genXFwd (liftFwdFn f x)
def nbBridgeTrueFn (f : Dyad → Dyad) (x : Dyad) : Dyad := f (DyadHomeo.genXFwd x)
def elemBFn (x : Dyad) : Dyad := bfBridgeFn DyadHomeo.genxFwd x
def powBFn : Nat → Dyad → Dyad
  | 0, x => x
  | n + 1, x => elemBFn (powBFn n x)
def bumpKIIFn (x : Dyad) : Dyad := bfBridgeFn DyadHomeo.genXFwd (DyadHomeo.genxFwd (DyadHomeo.genxFwd x))
def nbKIIFn (x : Dyad) : Dyad := nbBridgeTrueFn DyadHomeo.genXFwd (DyadHomeo.genxFwd (DyadHomeo.genxFwd x))

/-- Witness 1 (`∅` postulates): Exact `d_max = 2` 9-class band table, PN-query `Δ ∈ {-1,0,+1}` filter,
    and downward feedback channels `(2,0) → (0,0)`, `(2,1) → (1,1)`, `(0,2) → (0,0)`, `(1,2) → (1,1)`. -/
theorem witness_1_nine_class_feedback_matrix :
    Class2.all9.length = 9 ∧
    (Class2.all9.all fun c => decide (1 ≤ c.bandR ∧ c.bandR ≤ 3 ∧ -2 ≤ c.bandDelta ∧ c.bandDelta ≤ 2)) = true ∧
    ((Class2.all9.filter Class2.isPNQueryClass).length = 4) ∧
    ((Class2.all9.filter Class2.isPNQueryClass).all fun c => decide (-1 ≤ c.bandDelta ∧ c.bandDelta ≤ 1)) = true ∧
    Class2.isDownwardChannel ⟨.l2, .l0⟩ ⟨.l0, .l0⟩ = true ∧
    Class2.isDownwardChannel ⟨.l2, .l1⟩ ⟨.l1, .l1⟩ = true ∧
    Class2.isDownwardChannel ⟨.l0, .l2⟩ ⟨.l0, .l0⟩ = true ∧
    Class2.isDownwardChannel ⟨.l1, .l2⟩ ⟨.l1, .l1⟩ = true := by decide +kernel

/-- Witness 2 (`∅` postulates): Exact closedness, `lamDepth = 2`, & minimal AST sizes of ALL 5 witness terms
    (`termKI` 6, `termDown11` 8, `termKII` 9, `termDiffDepth` 10, `termExpD2 k` for `k = 0..8`). -/
theorem witness_2_minimal_d2_terms_census :
    isClosedAt 0 termKI = true ∧ lamDepth termKI = 2 ∧ astSize termKI = 6 ∧
    isClosedAt 0 termDown11 = true ∧ lamDepth termDown11 = 2 ∧ astSize termDown11 = 8 ∧
    isClosedAt 0 termKII = true ∧ lamDepth termKII = 2 ∧ astSize termKII = 9 ∧
    isClosedAt 0 termDiffDepth = true ∧ lamDepth termDiffDepth = 2 ∧ astSize termDiffDepth = 10 ∧
    ((List.range 9).all fun k =>
      isClosedAt 0 (termExpD2 k) && decide (lamDepth (termExpD2 k) = 2 && astSize (termExpD2 k) = 8 * k + 13)) = true := by
  decide +kernel

/-- Witness 3 (`∅` postulates): Exact `R_min = 3 > 2` witness on `bfBridge(X)`:
    `bfBridge(X)(5/2) = 7/8 ≠ 1/2`, `bfBridge(X)(3) = 1`, `bfBridge(X)(7/2) = 3/2`. -/
theorem witness_3_strict_R3_witness :
    Dyad.eqvb (bfBridgeFn DyadHomeo.genXFwd Dyad.fiveHalves) Dyad.sevenEighths = true ∧
    Dyad.eqvb (bfBridgeFn DyadHomeo.genXFwd Dyad.fiveHalves) (Dyad.addInt Dyad.fiveHalves (-2)) = false ∧
    Dyad.eqvb (bfBridgeFn DyadHomeo.genXFwd Dyad.three) Dyad.one = true ∧
    Dyad.eqvb (bfBridgeFn DyadHomeo.genXFwd ⟨7, 1⟩) Dyad.threeHalves = true := by decide +kernel

/-- Witness 4 (`∅` postulates): Exact `K I I` `BF` vs `NB` wire & `(0, 0)` non-`id` unit-interval bump witness! -/
theorem witness_4_kii_bf_nb_and_00_escape :
    Dyad.eqvb (bfBridgeFn DyadHomeo.genXFwd Dyad.threeHalves) Dyad.fiveEighths = true ∧
    Dyad.eqvb (nbBridgeTrueFn DyadHomeo.genXFwd Dyad.threeHalves) Dyad.threeEighths = true ∧
    Dyad.eqvb (bumpKIIFn Dyad.halfOne) Dyad.threeQuarters = true ∧
    Dyad.eqvb (nbKIIFn Dyad.halfOne) Dyad.halfOne = true ∧
    Dyad.eqvb (bumpKIIFn Dyad.one) Dyad.one = true ∧
    Dyad.eqvb (bumpKIIFn Dyad.quarter) Dyad.halfOne = true ∧
    Dyad.eqvb (bumpKIIFn Dyad.threeQuarters) ⟨7, 3⟩ = true := by decide +kernel

/-- Witness 5 (`∅` postulates): Exact breakpoint & corner verification for `B^3` (`6 > 5` irreducible pieces!):
    `B^3(1)=1/8, B^3(3/2)=1/4, B^3(7/4)=1/2, B^3(15/8)=1, B^3(2)=2, B^3(3)=3`. -/
theorem witness_5_powB3_six_piece_breakpoints :
    Dyad.eqvb (powBFn 3 Dyad.one) ⟨1, 3⟩ = true ∧
    Dyad.eqvb (powBFn 3 Dyad.threeHalves) Dyad.quarter = true ∧
    Dyad.eqvb (powBFn 3 Dyad.sevenQuarters) Dyad.halfOne = true ∧
    Dyad.eqvb (powBFn 3 ⟨15, 3⟩) Dyad.one = true ∧
    Dyad.eqvb (powBFn 3 Dyad.two) Dyad.two = true ∧
    Dyad.eqvb (powBFn 3 Dyad.three) Dyad.three = true := by decide +kernel

/-- Witness 6 (`∅` postulates): Exhaustive parity of `O(1)` symbolic `evalPowBFast` vs exact `powBFn` across
    `n = 0..7` and 12 dyadic test points spanning `(0, 3]` (`96` exact dyadic checks!). -/
theorem witness_6_evalPowBFast_96_point_parity :
    let pts : List Dyad := [⟨1, 4⟩, Dyad.quarter, Dyad.halfOne, Dyad.threeQuarters, Dyad.one,
                            ⟨5, 2⟩, Dyad.threeHalves, ⟨13, 3⟩, Dyad.sevenQuarters, ⟨31, 4⟩, Dyad.two, Dyad.fiveHalves]
    ((List.range 8).all fun n =>
      pts.all fun x => Dyad.eqvb (evalPowBFast n x) (powBFn n x)) = true := by decide +kernel

/-- Witness 7 (`∅` postulates): `O(1)` `BandSLP` symbolic evaluation of `sqB 20 = B^{2^{20}}`
    (`2^{20} + 3 = 1,048,579` irreducible pieces!) at `x = 1, 3/2, 7/4, 2, 5/2` (structural dyadic equality
    without expanding `2^(2^20)`!) + full `Dyad.eqvb` verification at `sqB 10 = B^{1024}` (`1,027` pieces)! -/
theorem witness_7_sqB20_million_piece_o1_eval :
    (2 ^ 20 + 3 = 1048579) ∧
    evalPowBFast (2 ^ 20) Dyad.one = ⟨1, 2 ^ 20⟩ ∧
    evalPowBFast (2 ^ 20) Dyad.two = Dyad.two ∧
    evalPowBFast (2 ^ 20) Dyad.fiveHalves = Dyad.fiveHalves ∧
    Dyad.eqvb (evalPowBFast (2 ^ 10) Dyad.one) (Dyad.invPow2 (2 ^ 10)) = true ∧
    Dyad.eqvb (evalPowBFast (2 ^ 10) Dyad.threeHalves) (Dyad.invPow2 (2 ^ 10 - 1)) = true ∧
    Dyad.eqvb (evalPowBFast (2 ^ 10) Dyad.sevenQuarters) (Dyad.invPow2 (2 ^ 10 - 2)) = true := by decide +kernel

/-- Witness 8 (`∅` postulates): `B^2(7/4) = 1 < 3/2 ≤ (psi11 a b)(7/4)` across `a = 2..7, b = 0..5` (`36` checks)
    confirming downward `(1, 1)` `Ψ`-coboundary escape! -/
theorem witness_8_downward_11_psi_escape_matrix :
    Dyad.eqvb (powBFn 2 Dyad.sevenQuarters) Dyad.one = true ∧
    Dyad.ltb (powBFn 2 Dyad.sevenQuarters) Dyad.threeHalves = true ∧
    ((List.range 6).all fun a0 =>
      (List.range 6).all fun b =>
        Dyad.leb Dyad.threeHalves (psiFwd b (psiInv (a0 + 2) Dyad.sevenQuarters))) = true := by decide +kernel

/-- **GRAND MASTER CAPSTONE (`track70h1_depth2_exact_threshold_phase_transition_master`)**:
    Unifies ALL Track 70H1 formal theorems into a single zero-choice master statement:
    1. Exact 9-class graded `d_max = 2` Band-Monoid & `O(1)` zero-source collapse (`Class2.theorem_class2_rules_sound`),
    2. Universal `d_max = 2` `BF`+`NB` `OpNet` 9-class conservation (`theorem_depth2_opnet_nine_class_conservation`),
    3. Exact `≥ n + 3` (`≥ 2^k + 3`) irreducible piece-count lower bound (`theorem_powB_piece_lower_bound`),
    4. Exact `O(1)` loop-free symbolic `BandSLP` evaluator (`theorem_evalPowBFast_exact`),
    5. Complete Four-Way Sharp Phase-Transition (`d_max ≤ 1` vs `d_max = 2`) & Downward Back-Propagation
       (`theorem_depth1_vs_depth2_fourway_phase_transition`). -/
theorem track70h1_depth2_exact_threshold_phase_transition_master :
    -- (1) 9-class graded `d_max = 2` Band-Monoid + `O(1)` zero-source collapse
    (∀ (b : PotLevel) (w : DyadHomeo), Class2.Satisfies ⟨.l0, b⟩ w →
      IntBand 1 (b.toNat : Int) w ∧
      Dyad.Eqv (w.fwd Dyad.one) (Dyad.ofInt ((b.toNat : Int) + 1)) ∧
      (Dyad.Le (w.fwd Dyad.one) Dyad.one ↔ b = .l0)) ∧
    -- (2) Universal `d_max = 2` `BF`+`NB` `OpNet` conservation (`R ≤ 3`, `PN` in `{(1,1),(1,2),(2,1),(2,2)}`)
    (∀ (mode : OpMode) (t : DBTerm) (u : Nat) (s : OpNetState),
      lamDepth t = 2 → OpReach mode 2 (compileOpNet t) s u →
      (∀ e, e ∈ s.edges → IntBand 3 ((e.tgt : Int) - (e.src : Int)) e.w) ∧
      (∀ fa fb mid, fa ∈ s.fanWeights → fb ∈ s.fanWeights → mid ∈ s.edges →
        fa.tgt = mid.src → fb.tgt = mid.tgt →
        IntBand 3 ((fb.src : Int) - (fa.src : Int)) (DyadHomeo.pnQuery fa.w mid.w fb.w) ∧
        -1 ≤ (fb.src : Int) - (fa.src : Int) ∧ (fb.src : Int) - (fa.src : Int) ≤ 1)) ∧
    -- (3) Exact `≥ 2^k + 3` exponential piece explosion vs `O(1)` symbolic `BandSLP` collapse at `d_max = 2`
    (∀ k : Nat, isClosed (termExpD2 k) ∧ lamDepth (termExpD2 k) = 2 ∧
      (∀ cuts pieces, ValidPL (sqB k) cuts pieces → 2 ^ k + 3 ≤ pieces.length ∧ (2 ≤ k → 5 < pieces.length)) ∧
      (∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv (evalPowBFast (2 ^ k) x) ((sqB k).fwd x))) ∧
    -- (4) Exact Four-Way Sharp Phase Transition (`Δ ≠ 0`, `BF ≠ NB`, `R_min = 3`, downward `φ = 2 → φ = 0, 1`)
    (isClosed termDiffDepth ∧ lamDepth termDiffDepth = 2 ∧
     isClosed termKI ∧ lamDepth termKI = 2 ∧
     isClosed termKII ∧ lamDepth termKII = 2 ∧
     isClosed termDown11 ∧ lamDepth termDown11 = 2 ∧
     ¬ DyadHomeo.HomeoEqv (DyadHomeo.bfBridge DyadHomeo.genX) (DyadHomeo.nbBridgeTrue DyadHomeo.genX) ∧
     ¬ DyadHomeo.HomeoEqv bumpKII DyadHomeo.id ∧
     (∀ a b : Nat, ¬ DyadHomeo.HomeoEqv bumpKII (psi11 a b)) ∧
     (∀ n : Nat, 2 ≤ n → ∀ a b : Nat, ¬ DyadHomeo.HomeoEqv (powB n) (psi11 a b))) := by
  have hle3 : ∀ m : Nat, m ≤ 2 → (m : Int) + 1 ≤ 3 := by intro m hm; omega
  have hdiff_lo : ∀ a b : Nat, 1 ≤ a → a ≤ 2 → 1 ≤ b → b ≤ 2 → (-1 : Int) ≤ (b : Int) - (a : Int) := by
    intro a b ha1 ha2 hb1 hb2; omega
  have hdiff_hi : ∀ a b : Nat, 1 ≤ a → a ≤ 2 → 1 ≤ b → b ≤ 2 → (b : Int) - (a : Int) ≤ 1 := by
    intro a b ha1 ha2 hb1 hb2; omega
  refine ⟨Class2.theorem_class2_rules_sound.1, ?_, theorem_depth1_vs_depth2_fourway_phase_transition.2.2.1.2, ?_⟩
  · intro mode t u s hd2 hr
    have hr' : OpReach mode (lamDepth t) (compileOpNet t) s u := by rw [hd2]; exact hr
    have hwf := opReach_preserves_opNetWF hr'; rw [hd2] at hwf
    refine ⟨fun e he => ?_, fun fa fb mid hfa hfb hmid hm1 hm2 => ?_⟩
    · have hew := hwf.1 e he
      exact intBand_mono (hle3 e.src hew.1) hew.2.2
    · have hfawf := hwf.2.1 fa hfa; have hfbwf := hwf.2.1 fb hfb; have hmwf := hwf.1 mid hmid
      have hapb : PotBandOK fa.src mid.src fa.w := by rw [← hm1]; exact hfawf.2.2.2
      have hbpb : PotBandOK fb.src mid.tgt fb.w := by rw [← hm2]; exact hfbwf.2.2.2
      exact ⟨intBand_mono (hle3 fa.src hfawf.2.1) (potBandOK_pnQuery hapb hmwf.2.2 hbpb),
             hdiff_lo fa.src fb.src hfawf.1 hfawf.2.1 hfbwf.1 hfbwf.2.1,
             hdiff_hi fa.src fb.src hfawf.1 hfawf.2.1 hfbwf.1 hfbwf.2.1⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
           bfBridge_genX_strict_R3.2.2.2.2.2, bumpKII_properties.2.2.2.2.2.1,
           bumpKII_properties.2.2.2.2.2.2.2, fun n hn => (theorem_powB_escapes_psi_coboundary n hn).2⟩

end S8S10.Depth2BandPhaseTransition


