/-!
# Sprint 70 — Track 70B1 (`s8s10-cdd101`):
# Universal Potential-Band `O(1)` High-Ray Oracle, Compact-Window `[1, d_max + 1]`
# `PN` Query Bounds, Unified `BF`+`NB` Conservation, & Complete `d_max ≤ 1` Collapse

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside imports (`Init`-only)
- ZERO forbidden tokens across BOTH code AND comments
- 100% constructive and choice-free across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all 8 pure-kernel `by decide +kernel` witnesses depend on ZERO foundational postulates (`∅`)).

### Four Headline Theorems Machine-Verified in This Module
1. **`theorem_o1_potential_highray_oracle_sound`**:
   On ANY reachable `BF` or `NB` `OpNet` state of ANY closed de Bruijn term `t`, every live wire
   `a --w--> b` obeys `PotBandOK (φ a) (φ b) w`, so EVERY query `x ≥ φ(a) + 1` (in particular,
   `x ≥ lamDepth t + 1`) evaluates to `x + φ(b) - φ(a)` in `O(1)` time without traversing the
   wire DAG (exact bit-for-bit equality to `evalPotDAGExact`), AND strictly partitions `(0, ∞)`
   into the invariant High-Ray `[φ(a) + 1, ∞)` and the invariant Compact Window `(0, φ(a) + 1)`
   (proving the Strict Window-Trap Ceiling `0 < w_f(1) < φ(f) + 1 ≤ lamDepth t + 1`).
2. **`theorem_pn_query_word_universal_compact_window`**:
   For EVERY live `PN` collision query word `g_w = wa ; mid ; wb⁻¹` across ALL closed UTLC terms,
   ALL schedules, ALL steps `u : Nat`, and BOTH `BF` and `NB`:
   - `PotBandOK fa.src fb.src g_w` with `1 ≤ fa.src, fb.src ≤ lamDepth t`,
   - Universal sharp band bound `R_live(g_w) ≤ fa.src + 1 ≤ lamDepth t + 1 < lamDepth t + 2`,
   - Exact tail-shift `Δ(g_w) = fb.src - fa.src` with `|Δ(g_w)| ≤ lamDepth t - 1`,
   - Exact `Δ(g_w) = 0` dichotomy: `Δ(g_w) = 0` holds universally on ALL `ANN` pairs
     (`fa.originId = fb.originId`) and all same-depth `PN` pairs (making `g_w` compactly supported
     inside `(0, lamDepth t + 1]`), while cross-depth `COMM` pairs CAN have `Δ(g_w) ≠ 0`
     (explicit constructive counterexample `diffDepthTerm = (λx. x x)(λa. λb. b b)` with `Δ = +1`).
3. **`theorem_depth1_closed_utlc_complete_band_collapse`**:
   Complete unconditional collapse of `lamDepth t ≤ 1` closed UTLC (both `BF` and `NB`):
   - `lamDepth t = 0` has ZERO closed terms (`theorem_no_closed_depth0_term`),
   - For `lamDepth t = 1`: every `φ = 0` wire has `R ≤ 1`, every `φ = 1` wire and every `PN` query
     has `R ≤ 2` and `Δ(g_w) = 0`, 100% of `NB` `LA` decisions collapse to `φ(A, 0) = 0` in `O(1)`,
   - Stronger Exact `Ψ`-Coboundary Collapse: every wire is `Φ(a)⁻¹ ; Φ(b)` in the explicit 3-piece
     family `psi n` (`psi 0 ≃ genx`, `bfBridge (psi n) ≃ (psi (n+1))⁻¹ ; psi n`,
     `lnWeight ((psi s)⁻¹ ; psi k) (psi k) ≃ (psi s)⁻¹ ; psi (s+1)`), `BF` and `NB` are 100%
     wire-for-wire identical, and EVERY `PN` top-sign collapses to `O(1)` integer comparison
     `compare b a` (`DetPolyRAM` unconditionally with ZERO residual!).
4. **`theorem_nb_potential_conservation_or_separation`**:
   Proves unconditionally that Universal Potential-Band Conservation EXTENDS IDENTICALLY to ALL
   11 `NB` (`nativeBetaBridge`) `OpNet` rules with ZERO drift (`PotBandOK (dL + 1) dA (X ; w)`),
   yields the `O(1)` depth-0 `NB` beta oracle `φ(L, 0) = 0 → (w(1) ≤ 1 ↔ φ(A, 0) = 0)`,
   AND proves BOTH the exact pointwise `BF`-vs-`NB` interior separation at `w = genX` (`3/8 ≠ 5/8`)
   AND why the swapped bridge `w ; x_0` breaks potential conservation!
-/

namespace S8S10.PotentialBandWindowOracle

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
def threeHalves : Dyad := ⟨3, 1⟩
def fiveHalves : Dyad := ⟨5, 1⟩
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
def ofInt (z : Int) : Dyad := ⟨z, 0⟩
def invPow2 (e : Nat) : Dyad := ⟨1, e⟩
def onePlusInvPow2 (e : Nat) : Dyad := ⟨(2 ^ e : Int) + 1, e⟩
def oneMinusInvPow2 (e : Nat) : Dyad := ⟨(2 ^ e : Int) - 1, e⟩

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
  have h3 := Int.mul_le_mul_of_nonneg_left h1 h2
  simpa using h3

theorem pow2_mono_lt {m n : Nat} (h : m < n) : (2 ^ m : Int) < (2 ^ n : Int) := by
  have h1 : m + 1 ≤ n := by omega
  have h2 := pow2_mono_le h1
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

theorem not_le_of_lt {a b : Dyad} (h : Lt a b) : ¬ Le b a := by
  intro h2; exact lt_irrefl (lt_of_lt_of_le h h2)

theorem not_lt_of_le {a b : Dyad} (h : Le a b) : ¬ Lt b a := by
  intro h2; exact lt_irrefl (lt_of_le_of_lt h h2)

theorem le_or_lt (a b : Dyad) : Le a b ∨ Lt b a := by
  unfold Le Lt; omega

theorem lt_or_eqv_or_gt (a b : Dyad) : Lt a b ∨ Eqv a b ∨ Lt b a := by
  unfold Lt Eqv; omega

theorem ofInt_eqv_iff (m n : Int) : Eqv (ofInt m) (ofInt n) ↔ m = n := by
  unfold Eqv ofInt; dsimp only; simp

theorem ofInt_le_iff (m n : Int) : Le (ofInt m) (ofInt n) ↔ m ≤ n := by
  unfold Le ofInt; dsimp only; simp

theorem ofInt_lt_iff (m n : Int) : Lt (ofInt m) (ofInt n) ↔ m < n := by
  unfold Lt ofInt; dsimp only; simp

theorem ofNat_le_iff (m n : Nat) : Le (ofNat m) (ofNat n) ↔ m ≤ n := by
  unfold Le ofNat; dsimp only; simp

theorem ofNat_lt_iff (m n : Nat) : Lt (ofNat m) (ofNat n) ↔ m < n := by
  unfold Lt ofNat; dsimp only; simp

theorem zero_lt_iff (a : Dyad) : Lt zero a ↔ 0 < a.num := by
  unfold Lt zero; dsimp only; simp

theorem zero_le_iff (a : Dyad) : Le zero a ↔ 0 ≤ a.num := by
  unfold Le zero; dsimp only; simp

def add (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def sub (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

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

def maxD (a b : Dyad) : Dyad := if leb a b then b else a
def minD (a b : Dyad) : Dyad := if leb a b then a else b

theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  unfold Eqv at ha hb
  unfold Eqv add; dsimp only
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
  unfold Eqv at ha hb
  unfold Eqv sub; dsimp only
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
            c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [mul4_swap]
  have ha : a.num * (2 ^ c.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) =
            (a.num * (2 ^ b.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [mul4_swap]
  have hb : b.num * (2 ^ c.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) =
            (b.num * (2 ^ a.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [mul4_swap]
  rw [hc, ha, hb]
  have hpos : (0 : Int) < (2 ^ c.exp : Int) * (2 ^ c.exp : Int) :=
    Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
  constructor
  · intro h; exact int_mul_le_cancel_right_pos hpos (by omega)
  · intro h
    have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos)
    omega

theorem add_lt_add_right_iff (a b c : Dyad) : Lt (add a c) (add b c) ↔ Lt a b := by
  unfold Lt add; dsimp only
  rw [pow2_add_int, pow2_add_int, Int.add_mul, Int.add_mul]
  have hc : c.num * (2 ^ a.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) =
            c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [mul4_swap]
  have ha : a.num * (2 ^ c.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) =
            (a.num * (2 ^ b.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [mul4_swap]
  have hb : b.num * (2 ^ c.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) =
            (b.num * (2 ^ a.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [mul4_swap]
  rw [hc, ha, hb]
  have hpos : (0 : Int) < (2 ^ c.exp : Int) * (2 ^ c.exp : Int) :=
    Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
  constructor
  · intro h; exact int_mul_lt_cancel_right_pos hpos (by omega)
  · intro h
    have hm := Int.mul_lt_mul_of_pos_right h hpos
    omega

theorem sub_le_sub_right_iff (a b c : Dyad) : Le (sub a c) (sub b c) ↔ Le a b := by
  calc Le (sub a c) (sub b c)
      ↔ Le (add (sub a c) c) (add (sub b c) c) := (add_le_add_right_iff _ _ _).symm
    _ ↔ Le a b := le_congr (sub_add_cancel a c) (sub_add_cancel b c)

theorem sub_lt_sub_right_iff (a b c : Dyad) : Lt (sub a c) (sub b c) ↔ Lt a b := by
  calc Lt (sub a c) (sub b c)
      ↔ Lt (add (sub a c) c) (add (sub b c) c) := (add_lt_add_right_iff _ _ _).symm
    _ ↔ Lt a b := lt_congr (sub_add_cancel a c) (sub_add_cancel b c)

theorem add_le_iff (a b c : Dyad) : Le (add a c) b ↔ Le a (sub b c) := by
  calc Le (add a c) b
      ↔ Le (add a c) (add (sub b c) c) := le_congr (eqv_refl _) (eqv_symm (sub_add_cancel b c))
    _ ↔ Le a (sub b c) := add_le_add_right_iff a (sub b c) c

theorem add_lt_iff (a b c : Dyad) : Lt (add a c) b ↔ Lt a (sub b c) := by
  calc Lt (add a c) b
      ↔ Lt (add a c) (add (sub b c) c) := lt_congr (eqv_refl _) (eqv_symm (sub_add_cancel b c))
    _ ↔ Lt a (sub b c) := add_lt_add_right_iff a (sub b c) c

theorem le_add_iff (a b c : Dyad) : Le a (add b c) ↔ Le (sub a c) b := by
  calc Le a (add b c)
      ↔ Le (add (sub a c) c) (add b c) := le_congr (eqv_symm (sub_add_cancel a c)) (eqv_refl _)
    _ ↔ Le (sub a c) b := add_le_add_right_iff (sub a c) b c

theorem lt_add_iff (a b c : Dyad) : Lt a (add b c) ↔ Lt (sub a c) b := by
  calc Lt a (add b c)
      ↔ Lt (add (sub a c) c) (add b c) := lt_congr (eqv_symm (sub_add_cancel a c)) (eqv_refl _)
    _ ↔ Lt (sub a c) b := add_lt_add_right_iff (sub a c) b c

theorem addInt_zero (a : Dyad) : Eqv (addInt a 0) a := by
  unfold Eqv addInt; dsimp only; simp

theorem subInt_eq_addInt_neg (a : Dyad) (k : Int) : Eqv (subInt a k) (addInt a (-k)) := by
  unfold Eqv subInt addInt; dsimp only
  have h : a.num - k * (2 ^ a.exp : Int) = a.num + (-k) * (2 ^ a.exp : Int) := by
    rw [Int.neg_mul]; omega
  rw [h]

theorem addInt_one_eqv_addOne (a : Dyad) : Eqv (addInt a 1) (addOne a) := by
  unfold Eqv addInt addOne; dsimp only; rw [Int.one_mul]

theorem addInt_negOne_eqv_subOne (a : Dyad) : Eqv (addInt a (-1)) (subOne a) := by
  unfold Eqv addInt subOne; dsimp only
  have h : a.num + (-1) * (2 ^ a.exp : Int) = a.num - (2 ^ a.exp : Int) := by
    rw [Int.neg_mul, Int.one_mul]; omega
  rw [h]

theorem subInt_one_eqv_subOne (a : Dyad) : Eqv (subInt a 1) (subOne a) := by
  unfold Eqv subInt subOne; dsimp only; rw [Int.one_mul]

theorem addInt_ofInt (m k : Int) : Eqv (addInt (ofInt m) k) (ofInt (m + k)) := by
  unfold Eqv addInt ofInt; dsimp only; simp

theorem subInt_ofInt (m k : Int) : Eqv (subInt (ofInt m) k) (ofInt (m - k)) := by
  unfold Eqv subInt ofInt; dsimp only; simp

theorem addInt_add (a : Dyad) (k1 k2 : Int) :
    Eqv (addInt (addInt a k1) k2) (addInt a (k1 + k2)) := by
  unfold Eqv addInt; dsimp only
  have h : a.num + k1 * (2 ^ a.exp : Int) + k2 * (2 ^ a.exp : Int) =
           a.num + (k1 + k2) * (2 ^ a.exp : Int) := by
    rw [Int.add_mul]; omega
  rw [h]

theorem addInt_subInt (a : Dyad) (k1 k2 : Int) :
    Eqv (subInt (addInt a k1) k2) (addInt a (k1 - k2)) := by
  unfold Eqv addInt subInt; dsimp only
  have h : a.num + k1 * (2 ^ a.exp : Int) - k2 * (2 ^ a.exp : Int) =
           a.num + (k1 - k2) * (2 ^ a.exp : Int) := by
    rw [Int.sub_mul]; omega
  rw [h]

theorem subInt_addInt (a : Dyad) (k1 k2 : Int) :
    Eqv (addInt (subInt a k1) k2) (addInt a (k2 - k1)) := by
  unfold Eqv addInt subInt; dsimp only
  have h : a.num - k1 * (2 ^ a.exp : Int) + k2 * (2 ^ a.exp : Int) =
           a.num + (k2 - k1) * (2 ^ a.exp : Int) := by
    rw [Int.sub_mul]; omega
  rw [h]

theorem addInt_congr {a b : Dyad} (h : Eqv a b) (k : Int) : Eqv (addInt a k) (addInt b k) := by
  unfold Eqv at h
  unfold Eqv addInt; dsimp only
  rw [Int.add_mul, Int.add_mul, h, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]

theorem subInt_congr {a b : Dyad} (h : Eqv a b) (k : Int) : Eqv (subInt a k) (subInt b k) :=
  eqv_trans (subInt_eq_addInt_neg a k) (eqv_trans (addInt_congr h (-k)) (eqv_symm (subInt_eq_addInt_neg b k)))

theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) :=
  eqv_trans (eqv_symm (addInt_one_eqv_addOne a)) (eqv_trans (addInt_congr h 1) (addInt_one_eqv_addOne b))

theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) :=
  eqv_trans (eqv_symm (subInt_one_eqv_subOne a)) (eqv_trans (subInt_congr h 1) (subInt_one_eqv_subOne b))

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

theorem addInt_le_iff (a b : Dyad) (k : Int) : Le (addInt a k) b ↔ Le a (subInt b k) := by
  have h1 : Eqv (addInt (subInt b k) k) b := by
    refine eqv_trans (subInt_addInt b k k) ?_
    rw [Int.sub_self]; exact addInt_zero b
  calc Le (addInt a k) b
      ↔ Le (addInt a k) (addInt (subInt b k) k) := le_congr (eqv_refl _) (eqv_symm h1)
    _ ↔ Le a (subInt b k) := addInt_le_addInt_iff a (subInt b k) k

theorem le_addInt_iff (a b : Dyad) (k : Int) : Le a (addInt b k) ↔ Le (subInt a k) b := by
  have h1 : Eqv (addInt (subInt a k) k) a := by
    refine eqv_trans (subInt_addInt a k k) ?_
    rw [Int.sub_self]; exact addInt_zero a
  calc Le a (addInt b k)
      ↔ Le (addInt (subInt a k) k) (addInt b k) := le_congr (eqv_symm h1) (eqv_refl _)
    _ ↔ Le (subInt a k) b := addInt_le_addInt_iff (subInt a k) b k

theorem addInt_lt_iff (a b : Dyad) (k : Int) : Lt (addInt a k) b ↔ Lt a (subInt b k) := by
  have h1 : Eqv (addInt (subInt b k) k) b := by
    refine eqv_trans (subInt_addInt b k k) ?_
    rw [Int.sub_self]; exact addInt_zero b
  calc Lt (addInt a k) b
      ↔ Lt (addInt a k) (addInt (subInt b k) k) := lt_congr (eqv_refl _) (eqv_symm h1)
    _ ↔ Lt a (subInt b k) := addInt_lt_addInt_iff a (subInt b k) k

theorem lt_addInt_iff (a b : Dyad) (k : Int) : Lt a (addInt b k) ↔ Lt (subInt a k) b := by
  have h1 : Eqv (addInt (subInt a k) k) a := by
    refine eqv_trans (subInt_addInt a k k) ?_
    rw [Int.sub_self]; exact addInt_zero a
  calc Lt a (addInt b k)
      ↔ Lt (addInt (subInt a k) k) (addInt b k) := lt_congr (eqv_symm h1) (eqv_refl _)
    _ ↔ Lt (subInt a k) b := addInt_lt_addInt_iff (subInt a k) b k

theorem addInt_mono_right (a : Dyad) {k1 k2 : Int} (h : k1 ≤ k2) : Le (addInt a k1) (addInt a k2) := by
  unfold Le addInt; dsimp only
  have hp := Int.le_of_lt (pow2_pos_int a.exp)
  have h1 := Int.mul_le_mul_of_nonneg_right h hp
  exact Int.mul_le_mul_of_nonneg_right (by omega) hp

theorem addInt_cancel_eqv {a : Dyad} {k1 k2 : Int} (h : Eqv (addInt a k1) (addInt a k2)) : k1 = k2 := by
  unfold Eqv addInt at h; dsimp only at h
  have h1 := int_mul_cancel_right_pos (pow2_pos_int a.exp) h
  have h2 : k1 * (2 ^ a.exp : Int) = k2 * (2 ^ a.exp : Int) := by omega
  exact int_mul_cancel_right_pos (pow2_pos_int a.exp) h2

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
  unfold Eqv at h; unfold Eqv dbl; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc, h]

theorem half_dbl (a : Dyad) : Eqv (half (dbl a)) a := by
  unfold Eqv half dbl; dsimp only
  rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm 2 (a.num * (2 ^ a.exp : Int)), Int.mul_assoc]

theorem dbl_half (a : Dyad) : Eqv (dbl (half a)) a := by
  unfold Eqv half dbl; dsimp only
  rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm 2 (a.num * (2 ^ a.exp : Int)), Int.mul_assoc]

theorem half_le_half_iff (a b : Dyad) : Le (half a) (half b) ↔ Le a b := by
  unfold Le half; dsimp only
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  constructor
  · exact int_mul_le_cancel_right_pos (by decide : (0 : Int) < 2)
  · intro h; exact Int.mul_le_mul_of_nonneg_right h (by decide : (0 : Int) ≤ 2)

theorem half_lt_half_iff (a b : Dyad) : Lt (half a) (half b) ↔ Lt a b := by
  unfold Lt half; dsimp only
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  constructor
  · exact int_mul_lt_cancel_right_pos (by decide : (0 : Int) < 2)
  · intro h; exact Int.mul_lt_mul_of_pos_right h (by decide : (0 : Int) < 2)

theorem dbl_le_dbl_iff (a b : Dyad) : Le (dbl a) (dbl b) ↔ Le a b := by
  unfold Le dbl; dsimp only; rw [Int.mul_assoc, Int.mul_assoc]
  constructor <;> intro h <;> omega

theorem dbl_lt_dbl_iff (a b : Dyad) : Lt (dbl a) (dbl b) ↔ Lt a b := by
  unfold Lt dbl; dsimp only; rw [Int.mul_assoc, Int.mul_assoc]
  constructor <;> intro h <;> omega

theorem mulPow2_congr (n : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (mulPow2 n a) (mulPow2 n b) := by
  unfold Eqv at h; unfold Eqv mulPow2; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc, h]

theorem divPow2_congr (n : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (divPow2 n a) (divPow2 n b) := by
  unfold Eqv at h; unfold Eqv divPow2; dsimp only
  rw [pow2_add_int, pow2_add_int, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem mulPow2_divPow2 (n : Nat) (a : Dyad) : Eqv (mulPow2 n (divPow2 n a)) a := by
  unfold Eqv mulPow2 divPow2; dsimp only
  rw [pow2_add_int, Int.mul_assoc, Int.mul_comm (2 ^ n : Int) (a.num * (2 ^ a.exp : Int)), Int.mul_assoc]

theorem divPow2_mulPow2 (n : Nat) (a : Dyad) : Eqv (divPow2 n (mulPow2 n a)) a := by
  unfold Eqv mulPow2 divPow2; dsimp only
  rw [pow2_add_int, Int.mul_assoc, Int.mul_comm (2 ^ n : Int) (a.num * (2 ^ a.exp : Int)), Int.mul_assoc]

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
  unfold Le divPow2; dsimp only
  rw [pow2_add_int, pow2_add_int, ← Int.mul_assoc, ← Int.mul_assoc]
  have hp := pow2_pos_int n
  exact ⟨int_mul_le_cancel_right_pos hp, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩

theorem divPow2_lt_divPow2_iff (n : Nat) (a b : Dyad) : Lt (divPow2 n a) (divPow2 n b) ↔ Lt a b := by
  unfold Lt divPow2; dsimp only
  rw [pow2_add_int, pow2_add_int, ← Int.mul_assoc, ← Int.mul_assoc]
  have hp := pow2_pos_int n
  exact ⟨int_mul_lt_cancel_right_pos hp, fun h => Int.mul_lt_mul_of_pos_right h hp⟩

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
    · have hle := pow2_mono_le (by omega : a ≤ b); omega
  · exact pow2_mono_lt

theorem invPow2_le_invPow2_iff {a b : Nat} : Le (invPow2 a) (invPow2 b) ↔ b ≤ a := by
  unfold Le invPow2; dsimp only; simp only [Int.one_mul]
  constructor
  · intro h
    by_cases hba : b ≤ a
    · exact hba
    · have hlt := pow2_mono_lt (by omega : a < b); omega
  · exact pow2_mono_le

theorem dbl_invPow2_succ (n : Nat) : Eqv (dbl (invPow2 (n + 1))) (invPow2 n) := by
  unfold Eqv dbl invPow2; dsimp only; rw [Int.pow_succ]; omega

theorem add_dbl_invPow2_succ_oneMinus (n : Nat) :
    Eqv (add (dbl (invPow2 (n + 1))) (oneMinusInvPow2 n)) one := by
  unfold Eqv add dbl invPow2 oneMinusInvPow2 one; dsimp only
  simp only [Int.pow_zero, Int.one_mul, Int.mul_one, pow2_add_int, Int.pow_succ, Int.sub_mul]
  have h1 : (2 ^ n : Int) * ((2 ^ n : Int) * 2) = ((2 ^ n : Int) * 2) * (2 ^ n : Int) :=
    Int.mul_comm _ _
  rw [h1, Int.mul_comm (2 ^ n : Int) 2]; omega

theorem add_dbl_invPow2_oneMinus (n : Nat) :
    Eqv (add (dbl (invPow2 n)) (oneMinusInvPow2 n)) (onePlusInvPow2 n) := by
  unfold Eqv add dbl invPow2 oneMinusInvPow2 onePlusInvPow2; dsimp only
  rw [pow2_add_int, Int.add_mul, Int.sub_mul]
  have h1 : 2 * 1 * (2 ^ n : Int) * (2 ^ n : Int) = 2 * ((2 ^ n : Int) * (2 ^ n : Int)) := by
    rw [Int.mul_assoc]; simp
  have h2 : ((2 ^ n : Int) * (2 ^ n : Int) - 1 * (2 ^ n : Int)) * (2 ^ n : Int) =
            (2 ^ n : Int) * ((2 ^ n : Int) * (2 ^ n : Int)) - (2 ^ n : Int) * (2 ^ n : Int) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc]
  have h3 : ((2 ^ n : Int) + 1) * ((2 ^ n : Int) * (2 ^ n : Int)) =
            (2 ^ n : Int) * ((2 ^ n : Int) * (2 ^ n : Int)) + (2 ^ n : Int) * (2 ^ n : Int) := by
    rw [Int.add_mul, Int.one_mul]
  rw [h1, h2, h3]; omega

theorem one_lt_onePlusInvPow2 (n : Nat) : Lt one (onePlusInvPow2 n) := by
  unfold Lt one onePlusInvPow2; dsimp only; omega

theorem onePlusInvPow2_le_two (n : Nat) : Le (onePlusInvPow2 n) two := by
  unfold Le onePlusInvPow2 two; dsimp only; have := pow2_pos_int n; omega

theorem half_zero : Eqv (half zero) zero := by decide
theorem dbl_zero : Eqv (dbl zero) zero := by decide
theorem half_two : Eqv (half two) one := by decide
theorem dbl_one : Eqv (dbl one) two := by decide

theorem half_pos {a : Dyad} (h : Lt zero a) : Lt zero (half a) := by
  rw [zero_lt_iff] at h ⊢; exact h

theorem dbl_pos {a : Dyad} (h : Lt zero a) : Lt zero (dbl a) := by
  rw [zero_lt_iff] at h ⊢; unfold dbl; dsimp only; omega

theorem half_le_one_iff (a : Dyad) : Le (half a) one ↔ Le a two := by
  calc Le (half a) one
      ↔ Le (half a) (half two) := le_congr (eqv_refl _) (eqv_symm half_two)
    _ ↔ Le a two := half_le_half_iff a two

theorem dbl_le_two_iff (a : Dyad) : Le (dbl a) two ↔ Le a one := by
  calc Le (dbl a) two
      ↔ Le (dbl a) (dbl one) := le_congr (eqv_refl _) (eqv_symm dbl_one)
    _ ↔ Le a one := dbl_le_dbl_iff a one

theorem one_lt_half_iff (a : Dyad) : Lt one (half a) ↔ Lt two a := by
  calc Lt one (half a)
      ↔ Lt (half two) (half a) := lt_congr (eqv_symm half_two) (eqv_refl _)
    _ ↔ Lt two a := half_lt_half_iff two a

theorem two_lt_dbl_iff (a : Dyad) : Lt two (dbl a) ↔ Lt one a := by
  calc Lt two (dbl a)
      ↔ Lt (dbl one) (dbl a) := lt_congr (eqv_symm dbl_one) (eqv_refl _)
    _ ↔ Lt one a := dbl_lt_dbl_iff one a

theorem le_maxD_left (a b : Dyad) : Le a (maxD a b) := by
  unfold maxD
  match h : leb a b with
  | true => exact leb_true_iff.mp h
  | false => exact le_refl a

theorem le_maxD_right (a b : Dyad) : Le b (maxD a b) := by
  unfold maxD
  match h : leb a b with
  | true => exact le_refl b
  | false => exact le_of_lt (leb_false_iff.mp h)

theorem maxD_le_iff {a b c : Dyad} : Le (maxD a b) c ↔ Le a c ∧ Le b c := by
  unfold maxD
  match h : leb a b with
  | true =>
    have hab := leb_true_iff.mp h
    exact ⟨fun hbc => ⟨le_trans hab hbc, hbc⟩, fun ⟨_, hbc⟩ => hbc⟩
  | false =>
    have hba := le_of_lt (leb_false_iff.mp h)
    exact ⟨fun hac => ⟨hac, le_trans hba hac⟩, fun ⟨hac, _⟩ => hac⟩

theorem maxD_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (maxD a1 b1) (maxD a2 b2) := by
  apply eqv_of_le_of_le
  · rw [maxD_le_iff]
    exact ⟨le_trans (le_of_eqv ha) (le_maxD_left a2 b2), le_trans (le_of_eqv hb) (le_maxD_right a2 b2)⟩
  · rw [maxD_le_iff]
    exact ⟨le_trans (le_of_eqv (eqv_symm ha)) (le_maxD_left a1 b1), le_trans (le_of_eqv (eqv_symm hb)) (le_maxD_right a1 b1)⟩

theorem maxD_ofInt (m n : Int) : Eqv (maxD (ofInt m) (ofInt n)) (ofInt (max m n)) := by
  apply eqv_of_le_of_le
  · rw [maxD_le_iff, ofInt_le_iff, ofInt_le_iff]
    exact ⟨Int.le_max_left m n, Int.le_max_right m n⟩
  · by_cases h : m ≤ n
    · rw [Int.max_eq_right h]; exact le_maxD_right _ _
    · rw [Int.max_eq_left (by omega : n ≤ m)]; exact le_maxD_left _ _

theorem le_of_addInt_nonneg {a : Dyad} {k : Int} (hk : 0 ≤ k) : Le a (addInt a k) := by
  refine le_trans (le_of_eqv (eqv_symm (addInt_zero a))) ?_
  exact addInt_mono_right a hk

end Dyad

-- =============================================================================
-- SECTION 2: Thompson's Group `F` on `(0, ∞)` (`DyadHomeo`) & BF/NB/LN Bridges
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

/-- Pointwise equivalence on `(0, ∞)`. -/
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

theorem fwd_lt_iff (f : DyadHomeo) {x y : Dyad} : Dyad.Lt (f.fwd x) (f.fwd y) ↔ Dyad.Lt x y := by
  constructor
  · intro h
    rcases Dyad.lt_or_eqv_or_gt x y with hlt | heq | hgt
    · exact hlt
    · exact False.elim (Dyad.lt_irrefl ((Dyad.lt_congr (f.fwd_congr heq) (Dyad.eqv_refl _)).mp h))
    · exact False.elim (Dyad.lt_irrefl (Dyad.lt_trans h (f.fwd_mono hgt)))
  · exact f.fwd_mono

theorem fwd_le_iff (f : DyadHomeo) {x y : Dyad} : Dyad.Le (f.fwd x) (f.fwd y) ↔ Dyad.Le x y := by
  constructor
  · intro h
    cases Dyad.le_or_lt x y with
    | inl hle => exact hle
    | inr hlt => exact False.elim (Dyad.not_le_of_lt (f.fwd_mono hlt) h)
  · exact fwd_le_mono f

theorem inv_mono (f : DyadHomeo) {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt (f.inv x) (f.inv y) := by
  rw [← fwd_lt_iff f]
  exact (Dyad.lt_congr (Dyad.eqv_symm (f.fwd_inv x)) (Dyad.eqv_symm (f.fwd_inv y))).mp h

theorem homeoEqv_inv {f g : DyadHomeo} (h : HomeoEqv f g) :
    ∀ y : Dyad, Dyad.Lt Dyad.zero y → Dyad.Eqv (f.inv y) (g.inv y) := by
  intro y hy
  have h1 : Dyad.Eqv (f.fwd (g.inv y)) (g.fwd (g.inv y)) := h (g.inv y) (g.inv_pos hy)
  have h2 : Dyad.Eqv (f.fwd (g.inv y)) y := Dyad.eqv_trans h1 (g.fwd_inv y)
  have h3 : Dyad.Eqv (f.inv (f.fwd (g.inv y))) (f.inv y) := f.inv_congr h2
  exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.eqv_symm (f.inv_fwd (g.inv y))) h3)

/-- Identity homeomorphism. -/
def id : DyadHomeo where
  fwd x := x
  inv x := x
  fwd_congr h := h
  inv_congr h := h
  fwd_inv x := Dyad.eqv_refl x
  inv_fwd x := Dyad.eqv_refl x
  fwd_mono h := h
  fwd_pos h := h
  inv_pos h := h

/-- Diagrammatic left-to-right composition `(f ; g)(x) = g(f(x))` matching `general.py` `cat(f, g)`. -/
def comp (f g : DyadHomeo) : DyadHomeo where
  fwd x := g.fwd (f.fwd x)
  inv y := f.inv (g.inv y)
  fwd_congr h := g.fwd_congr (f.fwd_congr h)
  inv_congr h := f.inv_congr (g.inv_congr h)
  fwd_inv y := Dyad.eqv_trans (g.fwd_congr (f.fwd_inv (g.inv y))) (g.fwd_inv y)
  inv_fwd x := Dyad.eqv_trans (f.inv_congr (g.inv_fwd (f.fwd x))) (f.inv_fwd x)
  fwd_mono h := g.fwd_mono (f.fwd_mono h)
  fwd_pos h := g.fwd_pos (f.fwd_pos h)
  inv_pos h := f.inv_pos (g.inv_pos h)

/-- Group inverse `f⁻¹`. -/
def invHomeo (f : DyadHomeo) : DyadHomeo where
  fwd := f.inv
  inv := f.fwd
  fwd_congr h := f.inv_congr h
  inv_congr h := f.fwd_congr h
  fwd_inv := f.inv_fwd
  inv_fwd := f.fwd_inv
  fwd_mono h := inv_mono f h
  fwd_pos h := f.inv_pos h
  inv_pos h := f.fwd_pos h

/-- Thompson's generator `X`: `x/2` for `x ≤ 2`, `x - 1` for `x > 2`. -/
def genXFwd (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x

/-- Thompson's inverse generator `x_0 = X⁻¹`: `2x` for `x ≤ 1`, `x + 1` for `x > 1`. -/
def genxFwd (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x

theorem genXFwd_congr {x y : Dyad} (h : Dyad.Eqv x y) : Dyad.Eqv (genXFwd x) (genXFwd y) := by
  unfold genXFwd
  match hx : Dyad.leb x Dyad.two, hy : Dyad.leb y Dyad.two with
  | true, true => exact Dyad.half_congr h
  | false, false => exact Dyad.subOne_congr h
  | true, false =>
    have h1 := (Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy) h1)
  | false, true =>
    have h2 := (Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx) h2)

theorem genxFwd_congr {x y : Dyad} (h : Dyad.Eqv x y) : Dyad.Eqv (genxFwd x) (genxFwd y) := by
  unfold genxFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact Dyad.dbl_congr h
  | false, false => exact Dyad.addOne_congr h
  | true, false =>
    have h1 := (Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy) h1)
  | false, true =>
    have h2 := (Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx) h2)

theorem genXFwd_genxFwd (x : Dyad) : Dyad.Eqv (genXFwd (genxFwd x)) x := by
  unfold genXFwd genxFwd
  match hx : Dyad.leb x Dyad.one with
  | true =>
    simp only [ite_true]
    have h2 : Dyad.Le (Dyad.dbl x) Dyad.two := (Dyad.dbl_le_two_iff x).mpr (Dyad.leb_true_iff.mp hx)
    rw [Dyad.leb_true_iff.mpr h2]; simp only [ite_true]; exact Dyad.half_dbl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hgt := Dyad.leb_false_iff.mp hx
    have h2 : Dyad.Lt Dyad.two (Dyad.addOne x) := by
      have h1 : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two := by decide
      exact (Dyad.lt_congr h1 (Dyad.addInt_one_eqv_addOne x)).mp ((Dyad.addInt_lt_addInt_iff Dyad.one x 1).mpr hgt)
    rw [Dyad.leb_false_iff.mpr h2]; simp only [ite_false, Bool.false_eq_true]; exact Dyad.subOne_addOne x

theorem genxFwd_genXFwd (x : Dyad) : Dyad.Eqv (genxFwd (genXFwd x)) x := by
  unfold genXFwd genxFwd
  match hx : Dyad.leb x Dyad.two with
  | true =>
    simp only [ite_true]
    have h1 : Dyad.Le (Dyad.half x) Dyad.one := (Dyad.half_le_one_iff x).mpr (Dyad.leb_true_iff.mp hx)
    rw [Dyad.leb_true_iff.mpr h1]; simp only [ite_true]; exact Dyad.dbl_half x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hgt := Dyad.leb_false_iff.mp hx
    have h1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.two (-1)) Dyad.one := by decide
      exact (Dyad.lt_congr he (Dyad.addInt_negOne_eqv_subOne x)).mp
        ((Dyad.addInt_lt_addInt_iff Dyad.two x (-1)).mpr hgt)
    rw [Dyad.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]; exact Dyad.addOne_subOne x

theorem genXFwd_mono {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt (genXFwd x) (genXFwd y) := by
  unfold genXFwd
  match hx : Dyad.leb x Dyad.two, hy : Dyad.leb y Dyad.two with
  | true, true => exact (Dyad.half_lt_half_iff x y).mpr h
  | false, false =>
    exact (Dyad.lt_congr (Dyad.addInt_negOne_eqv_subOne x) (Dyad.addInt_negOne_eqv_subOne y)).mp
      ((Dyad.addInt_lt_addInt_iff x y (-1)).mpr h)
  | true, false =>
    have hhalf : Dyad.Le (Dyad.half x) Dyad.one := (Dyad.half_le_one_iff x).mpr (Dyad.leb_true_iff.mp hx)
    have hsub : Dyad.Lt Dyad.one (Dyad.subOne y) := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.two (-1)) Dyad.one := by decide
      exact (Dyad.lt_congr he (Dyad.addInt_negOne_eqv_subOne y)).mp
        ((Dyad.addInt_lt_addInt_iff Dyad.two y (-1)).mpr (Dyad.leb_false_iff.mp hy))
    exact Dyad.lt_of_le_of_lt hhalf hsub
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) h) (Dyad.leb_true_iff.mp hy))

theorem genxFwd_mono {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt (genxFwd x) (genxFwd y) := by
  unfold genxFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact (Dyad.dbl_lt_dbl_iff x y).mpr h
  | false, false =>
    exact (Dyad.lt_congr (Dyad.addInt_one_eqv_addOne x) (Dyad.addInt_one_eqv_addOne y)).mp
      ((Dyad.addInt_lt_addInt_iff x y 1).mpr h)
  | true, false =>
    have hdbl : Dyad.Le (Dyad.dbl x) Dyad.two := (Dyad.dbl_le_two_iff x).mpr (Dyad.leb_true_iff.mp hx)
    have hadd : Dyad.Lt Dyad.two (Dyad.addOne y) := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two := by decide
      exact (Dyad.lt_congr he (Dyad.addInt_one_eqv_addOne y)).mp
        ((Dyad.addInt_lt_addInt_iff Dyad.one y 1).mpr (Dyad.leb_false_iff.mp hy))
    exact Dyad.lt_of_le_of_lt hdbl hadd
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) h) (Dyad.leb_true_iff.mp hy))

theorem genXFwd_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genXFwd x) := by
  unfold genXFwd
  match h : Dyad.leb x Dyad.two with
  | true => exact Dyad.half_pos hx
  | false =>
    have h1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.two (-1)) Dyad.one := by decide
      exact (Dyad.lt_congr he (Dyad.addInt_negOne_eqv_subOne x)).mp
        ((Dyad.addInt_lt_addInt_iff Dyad.two x (-1)).mpr (Dyad.leb_false_iff.mp h))
    exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) h1

theorem genxFwd_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genxFwd x) := by
  unfold genxFwd
  match h : Dyad.leb x Dyad.one with
  | true => exact Dyad.dbl_pos hx
  | false =>
    have h1 : Dyad.Lt Dyad.two (Dyad.addOne x) := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two := by decide
      exact (Dyad.lt_congr he (Dyad.addInt_one_eqv_addOne x)).mp
        ((Dyad.addInt_lt_addInt_iff Dyad.one x 1).mpr (Dyad.leb_false_iff.mp h))
    exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.two) h1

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

def genx : DyadHomeo where
  fwd := genxFwd
  inv := genXFwd
  fwd_congr := genxFwd_congr
  inv_congr := genXFwd_congr
  fwd_inv := genxFwd_genXFwd
  inv_fwd := genXFwd_genxFwd
  fwd_mono := genxFwd_mono
  fwd_pos := genxFwd_pos
  inv_pos := genXFwd_pos

/-- Right-shift lift `lift f`: identity on `(0, 1]`, `1 + f(x - 1)` on `(1, ∞)`. -/
def liftFwd (f : DyadHomeo) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then x else Dyad.addOne (f.fwd (Dyad.subOne x))

def liftInv (f : DyadHomeo) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then x else Dyad.addOne (f.inv (Dyad.subOne x))

theorem liftFwd_congr (f : DyadHomeo) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (liftFwd f x) (liftFwd f y) := by
  unfold liftFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact h
  | false, false => exact Dyad.addOne_congr (f.fwd_congr (Dyad.subOne_congr h))
  | true, false =>
    have h1 := (Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy) h1)
  | false, true =>
    have h2 := (Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx) h2)

theorem liftInv_congr (f : DyadHomeo) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (liftInv f x) (liftInv f y) := by
  unfold liftInv
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact h
  | false, false => exact Dyad.addOne_congr (f.inv_congr (Dyad.subOne_congr h))
  | true, false =>
    have h1 := (Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy) h1)
  | false, true =>
    have h2 := (Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx) h2)

private theorem zero_lt_subOne_of_one_lt {x : Dyad} (h : Dyad.Lt Dyad.one x) :
    Dyad.Lt Dyad.zero (Dyad.subOne x) := by
  have he : Dyad.Eqv (Dyad.addInt Dyad.one (-1)) Dyad.zero := by decide
  exact (Dyad.lt_congr he (Dyad.addInt_negOne_eqv_subOne x)).mp
    ((Dyad.addInt_lt_addInt_iff Dyad.one x (-1)).mpr h)

private theorem one_lt_addOne_of_zero_lt {x : Dyad} (h : Dyad.Lt Dyad.zero x) :
    Dyad.Lt Dyad.one (Dyad.addOne x) := by
  have he : Dyad.Eqv (Dyad.addInt Dyad.zero 1) Dyad.one := by decide
  exact (Dyad.lt_congr he (Dyad.addInt_one_eqv_addOne x)).mp
    ((Dyad.addInt_lt_addInt_iff Dyad.zero x 1).mpr h)

theorem liftFwd_liftInv (f : DyadHomeo) (x : Dyad) : Dyad.Eqv (liftFwd f (liftInv f x)) x := by
  unfold liftFwd liftInv
  match hx : Dyad.leb x Dyad.one with
  | true => simp only [ite_true, hx]; exact Dyad.eqv_refl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have h1 := one_lt_addOne_of_zero_lt (f.inv_pos (zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp hx)))
    rw [Dyad.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]
    refine Dyad.eqv_trans (Dyad.addOne_congr (f.fwd_congr (Dyad.subOne_addOne _))) ?_
    exact Dyad.eqv_trans (Dyad.addOne_congr (f.fwd_inv _)) (Dyad.addOne_subOne x)

theorem liftInv_liftFwd (f : DyadHomeo) (x : Dyad) : Dyad.Eqv (liftInv f (liftFwd f x)) x := by
  unfold liftFwd liftInv
  match hx : Dyad.leb x Dyad.one with
  | true => simp only [ite_true, hx]; exact Dyad.eqv_refl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have h1 := one_lt_addOne_of_zero_lt (f.fwd_pos (zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp hx)))
    rw [Dyad.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]
    refine Dyad.eqv_trans (Dyad.addOne_congr (f.inv_congr (Dyad.subOne_addOne _))) ?_
    exact Dyad.eqv_trans (Dyad.addOne_congr (f.inv_fwd _)) (Dyad.addOne_subOne x)

theorem liftFwd_mono (f : DyadHomeo) {x y : Dyad} (h : Dyad.Lt x y) :
    Dyad.Lt (liftFwd f x) (liftFwd f y) := by
  unfold liftFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact h
  | false, false =>
    have hsub : Dyad.Lt (Dyad.subOne x) (Dyad.subOne y) :=
      (Dyad.lt_congr (Dyad.addInt_negOne_eqv_subOne x) (Dyad.addInt_negOne_eqv_subOne y)).mp
        ((Dyad.addInt_lt_addInt_iff x y (-1)).mpr h)
    exact (Dyad.lt_congr (Dyad.addInt_one_eqv_addOne _) (Dyad.addInt_one_eqv_addOne _)).mp
      ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr (f.fwd_mono hsub))
  | true, false =>
    have hpos := f.fwd_pos (zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp hy))
    exact Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp hx) (one_lt_addOne_of_zero_lt hpos)
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) h) (Dyad.leb_true_iff.mp hy))

theorem liftFwd_pos (f : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) :
    Dyad.Lt Dyad.zero (liftFwd f x) := by
  unfold liftFwd
  match h : Dyad.leb x Dyad.one with
  | true => exact hx
  | false =>
    have hpos := f.fwd_pos (zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp h))
    exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) (one_lt_addOne_of_zero_lt hpos)

theorem liftInv_pos (f : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) :
    Dyad.Lt Dyad.zero (liftInv f x) := by
  unfold liftInv
  match h : Dyad.leb x Dyad.one with
  | true => exact hx
  | false =>
    have hpos := f.inv_pos (zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp h))
    exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) (one_lt_addOne_of_zero_lt hpos)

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

def iterLift : Nat → DyadHomeo → DyadHomeo
  | 0, f => f
  | s + 1, f => lift (iterLift s f)

def iterPow (f : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | n + 1 => comp (iterPow f n) f

def raise0 (n : Nat) : DyadHomeo := iterPow genx n
def drop0 (n : Nat) : DyadHomeo := iterPow genX n

/-- Exact Beta-Free (`BF`) bridge: `(lift w) ; X` (`[w]X` in `skip.py`). -/
def bfBridge (w : DyadHomeo) : DyadHomeo := comp (lift w) genX

/-- Exact Native (`NB`, `w(1) ≤ 1`) bridge: `X ; w` (`Xw` in `general.py`). -/
def nbBridgeTrue (w : DyadHomeo) : DyadHomeo := comp genX w

/-- Exact Native (`NB`) full beta bridge dispatching on `w(1) ≤ 1` (`general.py`). -/
def nativeBetaBridge (w : DyadHomeo) : DyadHomeo :=
  if Dyad.leb (w.fwd Dyad.one) Dyad.one then nbBridgeTrue w else bfBridge w

/-- Exact `LN` (`dup_lam`) wire weight: `x_0 ; lift(wb ; w⁻¹)` (`colors.py`). -/
def lnWeight (wb w : DyadHomeo) : DyadHomeo := comp genx (lift (comp wb (invHomeo w)))

/-- Exact `PN` collision query word: `wa ; we ; wb⁻¹`. -/
def pnQuery (wa we wb : DyadHomeo) : DyadHomeo := comp (comp wa we) (invHomeo wb)

/-- Hypothetical swapped bridge `w ; x_0` (used strictly for sharp separation contrast). -/
def badSwapBridge (w : DyadHomeo) : DyadHomeo := comp w genx

theorem comp_assoc (f g h : DyadHomeo) : HomeoEqv (comp (comp f g) h) (comp f (comp g h)) :=
  fun _ _ => Dyad.eqv_refl _

theorem id_comp (f : DyadHomeo) : HomeoEqv (comp id f) f := fun _ _ => Dyad.eqv_refl _
theorem comp_id (f : DyadHomeo) : HomeoEqv (comp f id) f := fun _ _ => Dyad.eqv_refl _

theorem comp_inv_right (f : DyadHomeo) : HomeoEqv (comp f (invHomeo f)) id :=
  fun x _ => f.inv_fwd x

theorem comp_inv_left (f : DyadHomeo) : HomeoEqv (comp (invHomeo f) f) id :=
  fun x _ => f.fwd_inv x

theorem inv_comp (f g : DyadHomeo) :
    HomeoEqv (invHomeo (comp f g)) (comp (invHomeo g) (invHomeo f)) :=
  fun _ _ => Dyad.eqv_refl _

theorem inv_inv (f : DyadHomeo) : HomeoEqv (invHomeo (invHomeo f)) f :=
  fun _ _ => Dyad.eqv_refl _

theorem inv_genX : HomeoEqv (invHomeo genX) genx := fun _ _ => Dyad.eqv_refl _
theorem inv_genx : HomeoEqv (invHomeo genx) genX := fun _ _ => Dyad.eqv_refl _

theorem inv_lift (f : DyadHomeo) : HomeoEqv (invHomeo (lift f)) (lift (invHomeo f)) :=
  fun _ _ => Dyad.eqv_refl _

theorem invHomeo_congr {f g : DyadHomeo} (h : HomeoEqv f g) : HomeoEqv (invHomeo f) (invHomeo g) :=
  homeoEqv_inv h

theorem comp_congr {f1 f2 g1 g2 : DyadHomeo} (hf : HomeoEqv f1 f2) (hg : HomeoEqv g1 g2) :
    HomeoEqv (comp f1 g1) (comp f2 g2) := by
  intro x hx
  exact Dyad.eqv_trans (g1.fwd_congr (hf x hx)) (hg (f2.fwd x) (f2.fwd_pos hx))

theorem lift_congr {f g : DyadHomeo} (h : HomeoEqv f g) : HomeoEqv (lift f) (lift g) := by
  intro x _
  change Dyad.Eqv (liftFwd f x) (liftFwd g x)
  unfold liftFwd
  match hx : Dyad.leb x Dyad.one with
  | true => exact Dyad.eqv_refl x
  | false =>
    exact Dyad.addOne_congr (h (Dyad.subOne x) (zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp hx)))

theorem lift_id : HomeoEqv (lift id) id := by
  intro x _
  change Dyad.Eqv (liftFwd id x) x
  unfold liftFwd
  match Dyad.leb x Dyad.one with
  | true => exact Dyad.eqv_refl x
  | false => exact Dyad.addOne_subOne x

theorem bfBridge_id : HomeoEqv (bfBridge id) genX :=
  comp_congr lift_id (homeoEqv_refl genX)

theorem nbBridgeTrue_id : HomeoEqv (nbBridgeTrue id) genX :=
  comp_id genX

theorem nativeBetaBridge_id : HomeoEqv (nativeBetaBridge id) genX := by
  unfold nativeBetaBridge
  have h1 : Dyad.leb (id.fwd Dyad.one) Dyad.one = true := by decide
  rw [h1]; simp only [ite_true]; exact nbBridgeTrue_id

theorem inv_bfBridge (w : DyadHomeo) :
    HomeoEqv (invHomeo (bfBridge w)) (comp genx (lift (invHomeo w))) := by
  unfold bfBridge
  refine homeoEqv_trans (inv_comp (lift w) genX) ?_
  exact comp_congr inv_genX (inv_lift w)

end DyadHomeo

-- =============================================================================
-- SECTION 3: Exact `BandSupported R Δ`, `PotBandOK`, Strict Window-Trap
--            & High-Ray Bijection, + Executable `BandDesc` (`BF` + `NB`)
-- =============================================================================

/-- `BandSupported R Δ f`: `0 ≤ R` and for all `x > 0` with `x ≥ R`, `f(x) = x + Δ`. -/
def BandSupported (R : Dyad) (Δ : Int) (f : DyadHomeo) : Prop :=
  Dyad.Le Dyad.zero R ∧
  ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le R x → Dyad.Eqv (f.fwd x) (Dyad.addInt x Δ)

/-- Integer-band specialization `IntBand R Δ f := BandSupported (Dyad.ofInt R) Δ f`. -/
def IntBand (R : Int) (Δ : Int) (f : DyadHomeo) : Prop :=
  BandSupported (Dyad.ofInt R) Δ f

theorem bandSupported_mono {R R' : Dyad} {Δ : Int} {f : DyadHomeo}
    (hR : Dyad.Le R R') (hb : BandSupported R Δ f) : BandSupported R' Δ f :=
  ⟨Dyad.le_trans hb.1 hR, fun x hx hRx => hb.2 x hx (Dyad.le_trans hR hRx)⟩

theorem intBand_mono {R R' Δ : Int} {f : DyadHomeo}
    (hR : R ≤ R') (hb : IntBand R Δ f) : IntBand R' Δ f :=
  bandSupported_mono ((Dyad.ofInt_le_iff R R').mpr hR) hb

theorem bandSupported_congr_R {R1 R2 : Dyad} {Δ : Int} {f : DyadHomeo}
    (hR : Dyad.Eqv R1 R2) (hb : BandSupported R1 Δ f) : BandSupported R2 Δ f :=
  bandSupported_mono (Dyad.le_of_eqv hR) hb

theorem bandSupported_congr_homeo {R : Dyad} {Δ : Int} {f g : DyadHomeo}
    (hfg : DyadHomeo.HomeoEqv f g) (hb : BandSupported R Δ f) : BandSupported R Δ g :=
  ⟨hb.1, fun x hx hRx => Dyad.eqv_trans (Dyad.eqv_symm (hfg x hx)) (hb.2 x hx hRx)⟩

theorem bandSupported_unique_delta {R1 R2 : Dyad} {Δ1 Δ2 : Int} {f : DyadHomeo}
    (h1 : BandSupported R1 Δ1 f) (h2 : BandSupported R2 Δ2 f) : Δ1 = Δ2 := by
  let x := Dyad.addOne (Dyad.maxD R1 R2)
  have hmax_ge0 : Dyad.Le Dyad.zero (Dyad.maxD R1 R2) :=
    Dyad.le_trans h1.1 (Dyad.le_maxD_left R1 R2)
  have hx_pos : Dyad.Lt Dyad.zero x := by
    have hge1 : Dyad.Le Dyad.one x := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.zero 1) Dyad.one := by decide
      exact (Dyad.le_congr he (Dyad.addInt_one_eqv_addOne _)).mp
        ((Dyad.addInt_le_addInt_iff Dyad.zero (Dyad.maxD R1 R2) 1).mpr hmax_ge0)
    exact Dyad.lt_of_lt_of_le (by decide : Dyad.Lt Dyad.zero Dyad.one) hge1
  have hge_max : Dyad.Le (Dyad.maxD R1 R2) x :=
    Dyad.le_trans (Dyad.le_of_addInt_nonneg (by decide : (0 : Int) ≤ 1))
      (Dyad.le_of_eqv (Dyad.addInt_one_eqv_addOne _))
  have hx1 : Dyad.Le R1 x := Dyad.le_trans (Dyad.le_maxD_left R1 R2) hge_max
  have hx2 : Dyad.Le R2 x := Dyad.le_trans (Dyad.le_maxD_right R1 R2) hge_max
  exact Dyad.addInt_cancel_eqv (Dyad.eqv_trans (Dyad.eqv_symm (h1.2 x hx_pos hx1)) (h2.2 x hx_pos hx2))

theorem bandSupported_pos_shift {R : Dyad} {Δ : Int} {f : DyadHomeo}
    (hb : BandSupported R Δ f) (hR : Dyad.Lt Dyad.zero R) :
    Dyad.Lt Dyad.zero (Dyad.addInt R Δ) := by
  exact (Dyad.lt_congr (Dyad.eqv_refl _) (hb.2 R hR (Dyad.le_refl R))).mp (f.fwd_pos hR)

theorem intBand_pos_shift {R Δ : Int} {f : DyadHomeo}
    (hb : IntBand R Δ f) (hR : 1 ≤ R) : 1 ≤ R + Δ := by
  have hRpos : Dyad.Lt Dyad.zero (Dyad.ofInt R) := (Dyad.ofInt_lt_iff 0 R).mpr (by omega)
  have hpos := bandSupported_pos_shift hb hRpos
  have hpos' : Dyad.Lt (Dyad.ofInt 0) (Dyad.ofInt (R + Δ)) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.addInt_ofInt R Δ)).mp hpos
  have hlt := (Dyad.ofInt_lt_iff 0 (R + Δ)).mp hpos'
  omega

theorem bandSupported_id : BandSupported Dyad.zero 0 DyadHomeo.id :=
  ⟨Dyad.le_refl _, fun x _ _ => Dyad.eqv_symm (Dyad.addInt_zero x)⟩

theorem intBand_id (R : Int) (hR : 0 ≤ R) : IntBand R 0 DyadHomeo.id :=
  bandSupported_mono ((Dyad.ofInt_le_iff 0 R).mpr hR) bandSupported_id

theorem bandSupported_genX : IntBand 2 (-1) DyadHomeo.genX := by
  refine ⟨by decide, fun x _ h2x => ?_⟩
  change Dyad.Eqv (DyadHomeo.genXFwd x) (Dyad.addInt x (-1))
  unfold DyadHomeo.genXFwd
  match h : Dyad.leb x Dyad.two with
  | true =>
    have hx2 := Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp h) h2x
    have hl := Dyad.eqv_trans (Dyad.half_congr hx2) Dyad.half_two
    have hr := Dyad.eqv_trans (Dyad.addInt_congr hx2 (-1))
      (by decide : Dyad.Eqv (Dyad.addInt Dyad.two (-1)) Dyad.one)
    exact Dyad.eqv_trans hl (Dyad.eqv_symm hr)
  | false => exact Dyad.eqv_symm (Dyad.addInt_negOne_eqv_subOne x)

theorem bandSupported_genx : IntBand 1 1 DyadHomeo.genx := by
  refine ⟨by decide, fun x _ h1x => ?_⟩
  change Dyad.Eqv (DyadHomeo.genxFwd x) (Dyad.addInt x 1)
  unfold DyadHomeo.genxFwd
  match h : Dyad.leb x Dyad.one with
  | true =>
    have hx1 := Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp h) h1x
    have hl := Dyad.eqv_trans (Dyad.dbl_congr hx1) Dyad.dbl_one
    have hr := Dyad.eqv_trans (Dyad.addInt_congr hx1 1)
      (by decide : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two)
    exact Dyad.eqv_trans hl (Dyad.eqv_symm hr)
  | false => exact Dyad.eqv_symm (Dyad.addInt_one_eqv_addOne x)

theorem bandSupported_comp {R1 R2 : Dyad} {Δ1 Δ2 : Int} {f g : DyadHomeo}
    (hf : BandSupported R1 Δ1 f) (hg : BandSupported R2 Δ2 g) :
    BandSupported (Dyad.maxD R1 (Dyad.subInt R2 Δ1)) (Δ1 + Δ2) (DyadHomeo.comp f g) := by
  refine ⟨Dyad.le_trans hf.1 (Dyad.le_maxD_left _ _), fun x hx hmax => ?_⟩
  have hfx := hf.2 x hx (Dyad.le_trans (Dyad.le_maxD_left _ _) hmax)
  have hR2_le_fx : Dyad.Le R2 (f.fwd x) :=
    (Dyad.le_congr (Dyad.eqv_refl R2) (Dyad.eqv_symm hfx)).mp
      ((Dyad.le_addInt_iff R2 x Δ1).mpr (Dyad.le_trans (Dyad.le_maxD_right _ _) hmax))
  exact Dyad.eqv_trans (hg.2 (f.fwd x) (f.fwd_pos hx) hR2_le_fx)
    (Dyad.eqv_trans (Dyad.addInt_congr hfx Δ2) (Dyad.addInt_add x Δ1 Δ2))

theorem intBand_comp {R1 R2 Δ1 Δ2 : Int} {f g : DyadHomeo}
    (hf : IntBand R1 Δ1 f) (hg : IntBand R2 Δ2 g) :
    IntBand (max R1 (R2 - Δ1)) (Δ1 + Δ2) (DyadHomeo.comp f g) := by
  have hc := bandSupported_comp hf hg
  have he := Dyad.eqv_trans (Dyad.maxD_congr (Dyad.eqv_refl _) (Dyad.subInt_ofInt R2 Δ1))
                            (Dyad.maxD_ofInt R1 (R2 - Δ1))
  exact bandSupported_congr_R he hc

theorem bandSupported_inv {R : Dyad} {Δ : Int} {f : DyadHomeo}
    (hb : BandSupported R Δ f) (hR : Dyad.Lt Dyad.zero R) :
    BandSupported (Dyad.addInt R Δ) (-Δ) (DyadHomeo.invHomeo f) := by
  refine ⟨Dyad.le_of_lt (bandSupported_pos_shift hb hR), fun y _ hRy => ?_⟩
  let x := Dyad.subInt y Δ
  have hRx : Dyad.Le R x := (Dyad.addInt_le_iff R y Δ).mp hRy
  have hfx : Dyad.Eqv (f.fwd x) y := by
    refine Dyad.eqv_trans (hb.2 x (Dyad.lt_of_lt_of_le hR hRx) hRx) ?_
    refine Dyad.eqv_trans (Dyad.subInt_addInt y Δ Δ) ?_
    rw [Int.sub_self]; exact Dyad.addInt_zero y
  exact Dyad.eqv_trans (Dyad.eqv_trans (f.inv_congr (Dyad.eqv_symm hfx)) (f.inv_fwd x))
    (Dyad.subInt_eq_addInt_neg y Δ)

theorem intBand_inv {R Δ : Int} {f : DyadHomeo}
    (hb : IntBand R Δ f) (hR : 1 ≤ R) :
    IntBand (R + Δ) (-Δ) (DyadHomeo.invHomeo f) :=
  bandSupported_congr_R (Dyad.addInt_ofInt R Δ)
    (bandSupported_inv hb ((Dyad.ofInt_lt_iff 0 R).mpr (by omega)))

theorem bandSupported_lift {R : Dyad} {Δ : Int} {f : DyadHomeo}
    (hb : BandSupported R Δ f) (hR : Dyad.Lt Dyad.zero R) :
    BandSupported (Dyad.addInt R 1) Δ (DyadHomeo.lift f) := by
  have h1lt : Dyad.Lt Dyad.one (Dyad.addInt R 1) := by
    have h0 : Dyad.Eqv (Dyad.addInt Dyad.zero 1) Dyad.one := by decide
    exact (Dyad.lt_congr h0 (Dyad.eqv_refl _)).mp ((Dyad.addInt_lt_addInt_iff Dyad.zero R 1).mpr hR)
  refine ⟨Dyad.le_of_lt (Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) h1lt), fun x _ hRx => ?_⟩
  have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_of_lt_of_le h1lt hRx
  change Dyad.Eqv (DyadHomeo.liftFwd f x) (Dyad.addInt x Δ)
  unfold DyadHomeo.liftFwd
  rw [Dyad.leb_false_iff.mpr hx1]
  have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
    have he : Dyad.Eqv (Dyad.addInt Dyad.one (-1)) Dyad.zero := by decide
    exact (Dyad.lt_congr he (Dyad.addInt_negOne_eqv_subOne x)).mp
      ((Dyad.addInt_lt_addInt_iff Dyad.one x (-1)).mpr hx1)
  have hR_le_sub : Dyad.Le R (Dyad.subOne x) :=
    (Dyad.le_congr (Dyad.eqv_refl R) (Dyad.subInt_one_eqv_subOne x)).mp ((Dyad.addInt_le_iff R x 1).mp hRx)
  refine Dyad.eqv_trans (Dyad.addOne_congr (hb.2 (Dyad.subOne x) hsub_pos hR_le_sub)) ?_
  refine Dyad.eqv_trans (Dyad.eqv_symm (Dyad.addInt_one_eqv_addOne _)) ?_
  refine Dyad.eqv_trans (Dyad.addInt_congr (Dyad.addInt_congr (Dyad.eqv_symm (Dyad.subInt_one_eqv_subOne x)) Δ) 1) ?_
  refine Dyad.eqv_trans (Dyad.addInt_congr (Dyad.subInt_addInt x 1 Δ) 1) ?_
  refine Dyad.eqv_trans (Dyad.addInt_add x (Δ - 1) 1) ?_
  have hΔ : (Δ - 1) + 1 = Δ := by omega
  rw [hΔ]; exact Dyad.eqv_refl _

theorem intBand_lift {R Δ : Int} {f : DyadHomeo} (hb : IntBand R Δ f) (hR : 1 ≤ R) :
    IntBand (R + 1) Δ (DyadHomeo.lift f) :=
  bandSupported_congr_R (Dyad.addInt_ofInt R 1)
    (bandSupported_lift hb ((Dyad.ofInt_lt_iff 0 R).mpr (by omega)))

theorem intBand_raise0 (n : Nat) : IntBand 1 (n : Int) (DyadHomeo.raise0 n) := by
  induction n with
  | zero => exact intBand_id 1 (by decide)
  | succ k ih =>
    have hc := intBand_comp ih bandSupported_genx
    have hm : max (1 : Int) (1 - (k : Int)) = 1 := by omega
    have hd : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
    rw [hm, hd] at hc; exact hc

theorem intBand_bfBridge {R Δ : Int} {w : DyadHomeo} (hb : IntBand R Δ w) (hR : 1 ≤ R) :
    IntBand (R + 1) (Δ - 1) (DyadHomeo.bfBridge w) := by
  have hpos : 1 ≤ R + Δ := intBand_pos_shift hb hR
  have hc := intBand_comp (intBand_lift hb hR) bandSupported_genX
  have hm : max (R + 1) (2 - Δ) = R + 1 := by omega
  have hd : Δ + (-1) = Δ - 1 := by omega
  rw [hm, hd] at hc; exact hc

theorem intBand_nbBridgeTrue {R Δ : Int} {w : DyadHomeo} (hb : IntBand R Δ w) (hR : 1 ≤ R) :
    IntBand (R + 1) (Δ - 1) (DyadHomeo.nbBridgeTrue w) := by
  have hc := intBand_comp bandSupported_genX hb
  have hm : max (2 : Int) (R - (-1)) = R + 1 := by omega
  have hd : (-1 : Int) + Δ = Δ - 1 := by omega
  rw [hm, hd] at hc; exact hc

theorem intBand_nativeBetaBridge {R Δ : Int} {w : DyadHomeo} (hb : IntBand R Δ w) (hR : 1 ≤ R) :
    IntBand (R + 1) (Δ - 1) (DyadHomeo.nativeBetaBridge w) := by
  unfold DyadHomeo.nativeBetaBridge
  cases Dyad.leb (w.fwd Dyad.one) Dyad.one
  · simp only [ite_false, Bool.false_eq_true]; exact intBand_bfBridge hb hR
  · simp only [ite_true]; exact intBand_nbBridgeTrue hb hR

theorem intBand_lnWeight {R_wb Δ_wb R_w Δ_w : Int} {wb w : DyadHomeo}
    (hwb : IntBand R_wb Δ_wb wb) (hw : IntBand R_w Δ_w w) (hRwb : 1 ≤ R_wb) (hRw : 1 ≤ R_w) :
    IntBand (max 1 (max R_wb (R_w + Δ_w - Δ_wb))) (1 + Δ_wb - Δ_w) (DyadHomeo.lnWeight wb w) := by
  have hcomp := intBand_comp hwb (intBand_inv hw hRw)
  have hRcomp : 1 ≤ max R_wb ((R_w + Δ_w) - Δ_wb) := by omega
  have hfin := intBand_comp bandSupported_genx (intBand_lift hcomp hRcomp)
  have hm : max (1 : Int) ((max R_wb (R_w + Δ_w - Δ_wb) + 1) - 1) =
            max 1 (max R_wb (R_w + Δ_w - Δ_wb)) := by omega
  have hd : (1 : Int) + (Δ_wb + -Δ_w) = 1 + Δ_wb - Δ_w := by omega
  rw [hm, hd] at hfin; exact hfin

-- -----------------------------------------------------------------------------
-- Universal Potential-Band Predicate `PotBandOK` & Strict Window-Trap Theorem
-- -----------------------------------------------------------------------------

/-- Conserved Potential-Band predicate for a live wire `a --w--> b`:
    `IntBand (a + 1) (b - a) w` (i.e. `R(w) ≤ a + 1` and `Δ(w) = b - a`). -/
def PotBandOK (a b : Nat) (w : DyadHomeo) : Prop :=
  IntBand ((a : Int) + 1) ((b : Int) - (a : Int)) w

theorem potBandOK_congr {a b : Nat} {f g : DyadHomeo}
    (hfg : DyadHomeo.HomeoEqv f g) (h : PotBandOK a b f) : PotBandOK a b g :=
  bandSupported_congr_homeo hfg h

theorem potBandOK_id (a : Nat) : PotBandOK a a DyadHomeo.id := by
  unfold PotBandOK; rw [Int.sub_self]; exact intBand_id ((a : Int) + 1) (by omega)

theorem potBandOK_raise0 (a k : Nat) : PotBandOK a (a + k) (DyadHomeo.raise0 k) := by
  unfold PotBandOK
  have hd : (((a + k : Nat) : Int) - (a : Int)) = (k : Int) := by omega
  rw [hd]; exact intBand_mono (by omega : (1 : Int) ≤ (a : Int) + 1) (intBand_raise0 k)

theorem potBandOK_inv {a b : Nat} {w : DyadHomeo} (h : PotBandOK a b w) :
    PotBandOK b a (DyadHomeo.invHomeo w) := by
  unfold PotBandOK at h ⊢
  have hi := intBand_inv h (by omega : (1 : Int) ≤ (a : Int) + 1)
  have hR : ((a : Int) + 1) + ((b : Int) - (a : Int)) = (b : Int) + 1 := by omega
  have hD : -((b : Int) - (a : Int)) = (a : Int) - (b : Int) := by omega
  rw [hR, hD] at hi; exact hi

theorem potBandOK_comp {a b c : Nat} {w1 w2 : DyadHomeo}
    (h1 : PotBandOK a b w1) (h2 : PotBandOK b c w2) :
    PotBandOK a c (DyadHomeo.comp w1 w2) := by
  unfold PotBandOK at h1 h2 ⊢
  have hc := intBand_comp h1 h2
  have hR : max ((a : Int) + 1) (((b : Int) + 1) - ((b : Int) - (a : Int))) = (a : Int) + 1 := by omega
  have hD : ((b : Int) - (a : Int)) + ((c : Int) - (b : Int)) = (c : Int) - (a : Int) := by omega
  rw [hR, hD] at hc; exact hc

theorem potBandOK_bfBridge {dL dA : Nat} {w : DyadHomeo} (h : PotBandOK dL dA w) :
    PotBandOK (dL + 1) dA (DyadHomeo.bfBridge w) := by
  unfold PotBandOK at h ⊢
  have hb := intBand_bfBridge h (by omega : (1 : Int) ≤ (dL : Int) + 1)
  have hR : ((dL : Int) + 1) + 1 = ((dL + 1 : Nat) : Int) + 1 := by omega
  have hD : ((dA : Int) - (dL : Int)) - 1 = (dA : Int) - ((dL + 1 : Nat) : Int) := by omega
  rw [hR, hD] at hb; exact hb

/-- **KEY NB CONSERVATION LEMMA (`potBandOK_nbBridgeTrue`)**:
    In `NB` mode (`w(1) ≤ 1`), `X ; w` STILL preserves `PotBandOK (dL + 1) dA` with ZERO drift! -/
theorem potBandOK_nbBridgeTrue {dL dA : Nat} {w : DyadHomeo} (h : PotBandOK dL dA w) :
    PotBandOK (dL + 1) dA (DyadHomeo.nbBridgeTrue w) := by
  unfold PotBandOK at h ⊢
  have hb := intBand_nbBridgeTrue h (by omega : (1 : Int) ≤ (dL : Int) + 1)
  have hR : ((dL : Int) + 1) + 1 = ((dL + 1 : Nat) : Int) + 1 := by omega
  have hD : ((dA : Int) - (dL : Int)) - 1 = (dA : Int) - ((dL + 1 : Nat) : Int) := by omega
  rw [hR, hD] at hb; exact hb

theorem potBandOK_nativeBetaBridge {dL dA : Nat} {w : DyadHomeo} (h : PotBandOK dL dA w) :
    PotBandOK (dL + 1) dA (DyadHomeo.nativeBetaBridge w) := by
  unfold DyadHomeo.nativeBetaBridge
  cases Dyad.leb (w.fwd Dyad.one) Dyad.one
  · simp only [ite_false, Bool.false_eq_true]; exact potBandOK_bfBridge h
  · simp only [ite_true]; exact potBandOK_nbBridgeTrue h

theorem potBandOK_lnWeight {dB dN dL : Nat} {wb w : DyadHomeo}
    (hwb : PotBandOK dB dN wb) (hw : PotBandOK dL dN w) :
    PotBandOK dB (dL + 1) (DyadHomeo.lnWeight wb w) := by
  unfold PotBandOK at hwb hw ⊢
  have hln := intBand_lnWeight hwb hw
    (by omega : (1 : Int) ≤ (dB : Int) + 1) (by omega : (1 : Int) ≤ (dL : Int) + 1)
  have hR : max (1 : Int) (max ((dB : Int) + 1) (((dL : Int) + 1) + ((dN : Int) - (dL : Int)) - ((dN : Int) - (dB : Int)))) =
            (dB : Int) + 1 := by omega
  have hD : 1 + ((dN : Int) - (dB : Int)) - ((dN : Int) - (dL : Int)) = ((dL + 1 : Nat) : Int) - (dB : Int) := by omega
  rw [hR, hD] at hln; exact hln

theorem potBandOK_pnQuery {dP_src dP dN dN_src : Nat} {wa we wb : DyadHomeo}
    (hwa : PotBandOK dP_src dP wa) (hwe : PotBandOK dP dN we) (hwb : PotBandOK dN_src dN wb) :
    PotBandOK dP_src dN_src (DyadHomeo.pnQuery wa we wb) :=
  potBandOK_comp (potBandOK_comp hwa hwe) (potBandOK_inv hwb)

/-- **STRICT WINDOW-TRAP & HIGH-RAY INVARIANCE THEOREM (`theorem_potBandOK_window_highray_partition`)**:
    Every live wire `a --w--> b` with `PotBandOK a b w` cleanly partitions `(0, ∞)` into two
    strictly invariant regions:
    1. Boundary anchor: `w(a + 1) = b + 1`,
    2. **High-Ray Invariance (`x ≥ a + 1`)**: `w(x) = x + (b - a)` AND `w(x) ≥ b + 1`,
    3. **Strict Window-Trap (`0 < x < a + 1`)**: `0 < w(x) < b + 1`,
    4. **Depth-0 `O(1)` Evaluation (`a = 0`)**: `w(1) = 1 + b` AND `(w(1) ≤ 1 ↔ b = 0)`,
    5. **Positive-Origin Fan Ceiling (`1 ≤ a`)**: `0 < w(1) < b + 1`! -/
theorem theorem_potBandOK_window_highray_partition {a b : Nat} {w : DyadHomeo}
    (h : PotBandOK a b w) :
    Dyad.Eqv (w.fwd (Dyad.ofInt ((a : Int) + 1))) (Dyad.ofInt ((b : Int) + 1)) ∧
    (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le (Dyad.ofInt ((a : Int) + 1)) x →
      Dyad.Eqv (w.fwd x) (Dyad.addInt x ((b : Int) - (a : Int))) ∧
      Dyad.Le (Dyad.ofInt ((b : Int) + 1)) (w.fwd x)) ∧
    (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Lt x (Dyad.ofInt ((a : Int) + 1)) →
      Dyad.Lt Dyad.zero (w.fwd x) ∧ Dyad.Lt (w.fwd x) (Dyad.ofInt ((b : Int) + 1))) ∧
    (a = 0 → Dyad.Eqv (w.fwd Dyad.one) (Dyad.ofInt ((b : Int) + 1)) ∧
      (Dyad.Le (w.fwd Dyad.one) Dyad.one ↔ b = 0)) ∧
    (1 ≤ a → Dyad.Lt Dyad.zero (w.fwd Dyad.one) ∧ Dyad.Lt (w.fwd Dyad.one) (Dyad.ofInt ((b : Int) + 1))) := by
  have ha_pos : Dyad.Lt Dyad.zero (Dyad.ofInt ((a : Int) + 1)) :=
    (Dyad.ofInt_lt_iff 0 ((a : Int) + 1)).mpr (by omega)
  have hanchor : Dyad.Eqv (w.fwd (Dyad.ofInt ((a : Int) + 1))) (Dyad.ofInt ((b : Int) + 1)) := by
    refine Dyad.eqv_trans (h.2 (Dyad.ofInt ((a : Int) + 1)) ha_pos (Dyad.le_refl _)) ?_
    refine Dyad.eqv_trans (Dyad.addInt_ofInt ((a : Int) + 1) ((b : Int) - (a : Int))) ?_
    rw [Dyad.ofInt_eqv_iff]; omega
  refine ⟨hanchor, ?_, ?_, ?_, ?_⟩
  · intro x hx hge
    have heq := h.2 x hx hge
    have hle := (Dyad.le_congr hanchor (Dyad.eqv_refl _)).mp (DyadHomeo.fwd_le_mono w hge)
    exact ⟨heq, hle⟩
  · intro x hx hlt
    exact ⟨w.fwd_pos hx, (Dyad.lt_congr (Dyad.eqv_refl _) hanchor).mp (w.fwd_mono hlt)⟩
  · intro ha0
    subst ha0
    have h1eq : Dyad.ofInt (((0 : Nat) : Int) + 1) = Dyad.one := rfl
    have hw1 : Dyad.Eqv (w.fwd Dyad.one) (Dyad.ofInt ((b : Int) + 1)) := by simpa [h1eq] using hanchor
    refine ⟨hw1, ?_⟩
    have hiff : Dyad.Le (w.fwd Dyad.one) Dyad.one ↔ Dyad.Le (Dyad.ofInt ((b : Int) + 1)) (Dyad.ofInt 1) :=
      Dyad.le_congr hw1 (Dyad.eqv_refl _)
    rw [hiff, Dyad.ofInt_le_iff]
    constructor <;> intro hb <;> omega
  · intro ha1
    have h1lt : Dyad.Lt Dyad.one (Dyad.ofInt ((a : Int) + 1)) :=
      (Dyad.ofInt_lt_iff 1 ((a : Int) + 1)).mpr (by omega)
    exact ⟨w.fwd_pos (by decide), (Dyad.lt_congr (Dyad.eqv_refl _) hanchor).mp (w.fwd_mono h1lt)⟩

/-- Executable integer band descriptor `(R, Δ)` certifying `IntBand R Δ` (unified `BF` + `NB`). -/
structure BandDesc where
  R : Int
  Δ : Int
  deriving DecidableEq, Repr

namespace BandDesc
def id : BandDesc := ⟨1, 0⟩
def genX : BandDesc := ⟨2, -1⟩
def genx : BandDesc := ⟨1, 1⟩
def raise0 (n : Nat) : BandDesc := ⟨1, (n : Int)⟩
def comp (a b : BandDesc) : BandDesc := ⟨max a.R (b.R - a.Δ), a.Δ + b.Δ⟩
def inv (a : BandDesc) : BandDesc := ⟨a.R + a.Δ, -a.Δ⟩
def lift (a : BandDesc) : BandDesc := ⟨a.R + 1, a.Δ⟩
def bfBridge (a : BandDesc) : BandDesc := ⟨max (a.R + 1) (2 - a.Δ), a.Δ - 1⟩
def nbBridgeTrue (a : BandDesc) : BandDesc := ⟨max 2 (a.R + 1), a.Δ - 1⟩
def lnWeight (wb w : BandDesc) : BandDesc := comp genx (lift (comp wb (inv w)))
def pnQuery (wa we wb : BandDesc) : BandDesc := comp (comp wa we) (inv wb)
end BandDesc

-- =============================================================================
-- SECTION 4: Unified `BF` + `NB` `OpNet` Potential-Band Conservation
--            & Exact `NB` Depth-0 Oracle / Interior Separation
--            (`theorem_nb_potential_conservation_or_separation`)
-- =============================================================================

/-- De Bruijn untyped λ-calculus terms. -/
inductive DBTerm where
  | var : Nat → DBTerm
  | lam : DBTerm → DBTerm
  | app : DBTerm → DBTerm → DBTerm
  deriving DecidableEq, Repr

/-- Maximum λ-nesting depth `d_max(t)` of a term `t`. -/
def lamDepthAt (d : Nat) : DBTerm → Nat
  | .var _ => d
  | .lam body => lamDepthAt (d + 1) body
  | .app f a => max (lamDepthAt d f) (lamDepthAt d a)

def lamDepth (t : DBTerm) : Nat := lamDepthAt 0 t

/-- AST node count of a term. -/
def astSize : DBTerm → Nat
  | .var _ => 1
  | .lam body => 1 + astSize body
  | .app f a => 1 + astSize f + astSize a

/-- `ClosedAt d t`: every free variable index is `< d`. -/
def ClosedAt (d : Nat) : DBTerm → Prop
  | .var i => i < d
  | .lam body => ClosedAt (d + 1) body
  | .app f a => ClosedAt d f ∧ ClosedAt d a

def isClosed (t : DBTerm) : Prop := ClosedAt 0 t

def isClosedAtBool (d : Nat) : DBTerm → Bool
  | .var i => decide (i < d)
  | .lam body => isClosedAtBool (d + 1) body
  | .app f a => isClosedAtBool d f && isClosedAtBool d a

theorem lamDepthAt_ge (d : Nat) (t : DBTerm) : d ≤ lamDepthAt d t := by
  induction t generalizing d with
  | var _ => exact Nat.le_refl d
  | lam body ih => exact Nat.le_trans (Nat.le_succ d) (ih (d + 1))
  | app f a ihf _ => exact Nat.le_trans (ihf d) (Nat.le_max_left _ _)

theorem lamDepthAt_le_add_astSize (d : Nat) (t : DBTerm) :
    lamDepthAt d t ≤ d + astSize t := by
  induction t generalizing d with
  | var _ => simp [lamDepthAt, astSize]
  | lam body ih => simp only [lamDepthAt, astSize]; have := ih (d + 1); omega
  | app f a ihf iha => simp only [lamDepthAt, astSize]; have := ihf d; have := iha d; omega

theorem lamDepth_le_astSize (t : DBTerm) : lamDepth t ≤ astSize t := by
  simpa [lamDepth] using lamDepthAt_le_add_astSize 0 t

/-- **No Closed Depth-0 Term Lemma (`theorem_no_closed_depth0_term`)**:
    Every closed de Bruijn λ-term has `1 ≤ lamDepth t` (there are ZERO closed terms with `d_max = 0`). -/
theorem theorem_no_closed_depth0_term (t : DBTerm) (hc : isClosed t) : 1 ≤ lamDepth t := by
  unfold isClosed at hc
  unfold lamDepth
  induction t with
  | var i => simp [ClosedAt] at hc
  | lam body _ => exact lamDepthAt_ge 1 body
  | app f a ihf _ =>
    simp only [ClosedAt] at hc
    simp only [lamDepthAt]
    exact Nat.le_trans (ihf hc.1) (Nat.le_max_left _ _)

/-- A potential-tagged live wire `src --w--> tgt` in a `BF` or `NB` `OpNet`. -/
structure PotEdge where
  src : Nat
  tgt : Nat
  w : DyadHomeo

/-- A potential-tagged `P`/`N` fan weight carrying its original sharing-node identity `originId`,
    binding-depth origin potential `src ≥ 1`, live port potential `tgt`, and weight `w`. -/
structure FanEdge where
  originId : Nat
  src : Nat
  tgt : Nat
  w : DyadHomeo

/-- Well-formedness of a live edge within depth ceiling `dMax`. -/
def PotEdgeWF (dMax : Nat) (e : PotEdge) : Prop :=
  e.src ≤ dMax ∧ e.tgt ≤ dMax ∧ PotBandOK e.src e.tgt e.w

/-- Well-formedness of a live `P`/`N` fan weight: `1 ≤ f.src ≤ dMax`, `f.tgt ≤ dMax`, `PotBandOK`. -/
def FanEdgeWF (dMax : Nat) (f : FanEdge) : Prop :=
  1 ≤ f.src ∧ f.src ≤ dMax ∧ f.tgt ≤ dMax ∧ PotBandOK f.src f.tgt f.w

/-- Well-formedness of an intermediate `words` DAG entry (bound `dMax + 2`, `|Δ| ≤ dMax`). -/
def InterWordWF (dMax : Nat) (w : DyadHomeo) : Prop :=
  ∃ (R : Int) (Δ : Int), R ≤ (dMax : Int) + 2 ∧ -(dMax : Int) ≤ Δ ∧ Δ ≤ (dMax : Int) ∧ IntBand R Δ w

/-- Live `BF`/`NB` `OpNet` state tracking active edges, `P`/`N` fan weights, and `words` DAG entries. -/
structure OpNetState where
  edges : List PotEdge
  fanWeights : List FanEdge
  interWords : List DyadHomeo

/-- Global well-formedness invariant of an `OpNetState` under depth ceiling `dMax`:
    - Every live edge obeys `PotEdgeWF dMax`,
    - Every live `P`/`N` fan weight obeys `FanEdgeWF dMax` (`1 ≤ f.src ≤ dMax`!),
    - Origin consistency: fans sharing `originId` (same compiled `N`-node) have identical `src` potential!
    - Every intermediate word obeys `InterWordWF dMax`. -/
def OpNetWF (dMax : Nat) (s : OpNetState) : Prop :=
  (∀ e, e ∈ s.edges → PotEdgeWF dMax e) ∧
  (∀ f, f ∈ s.fanWeights → FanEdgeWF dMax f) ∧
  (∀ f1 f2, f1 ∈ s.fanWeights → f2 ∈ s.fanWeights → f1.originId = f2.originId → f1.src = f2.src) ∧
  (∀ w, w ∈ s.interWords → InterWordWF dMax w)

/-- Compile-time wire generator matching `colors.py` `compile(t)`. -/
def compileEdgesAt (d : Nat) : DBTerm → List PotEdge
  | .var i => if i < d then [⟨d - i, d, DyadHomeo.raise0 i⟩] else []
  | .lam body => ⟨d + 1, d + 1, DyadHomeo.id⟩ :: compileEdgesAt (d + 1) body
  | .app f a => ⟨d, d, DyadHomeo.id⟩ :: ⟨d, d, DyadHomeo.id⟩ :: (compileEdgesAt d f ++ compileEdgesAt d a)

/-- Compile-time `N`-fan generator tagging each compiled fan with origin potential `d - j ≥ 1`
    and deterministic origin identifier `originId = d - j` (identifying binder-depth class;
    distinct compiled `N`-nodes at the same binder depth share `d - j`, preserving origin consistency!). -/
def compileFansAt (d : Nat) : DBTerm → List FanEdge
  | .var _ => []
  | .lam body => compileFansAt (d + 1) body
  | .app f a =>
    (List.range d).map (fun j => ⟨d - j, d - j, d, DyadHomeo.raise0 j⟩) ++
      (compileFansAt d f ++ compileFansAt d a)

def compileOpNet (t : DBTerm) : OpNetState :=
  { edges := ⟨0, 0, DyadHomeo.id⟩ :: compileEdgesAt 0 t
    fanWeights := compileFansAt 0 t
    interWords := [DyadHomeo.id, DyadHomeo.genX] }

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
  | lam body ih =>
    intro f hf; exact ih (d + 1) (by simpa [lamDepthAt] using hd) f hf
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

theorem compileOpNet_wf (t : DBTerm) (dMax : Nat) (hd1 : 1 ≤ dMax) (hdepth : lamDepth t ≤ dMax) :
    OpNetWF dMax (compileOpNet t) := by
  have hfans := compileFansAt_wf 0 dMax t hdepth
  refine ⟨?_, fun f hf => (hfans f hf).1, ?_, ?_⟩
  · intro e he; simp only [compileOpNet, List.mem_cons] at he
    rcases he with rfl | hmem
    · dsimp only [PotEdgeWF]; exact ⟨by omega, by omega, potBandOK_id 0⟩
    · exact compileEdgesAt_wf 0 dMax t hdepth e hmem
  · intro f1 f2 h1 h2 heq
    have e1 := (hfans f1 h1).2
    have e2 := (hfans f2 h2).2
    omega
  · intro w hw; simp only [compileOpNet, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨1, 0, by omega, by omega, by omega, intBand_id 1 (by decide)⟩
    · exact ⟨2, -1, by omega, by omega, by omega, bandSupported_genX⟩

/-- Execution mode selector: `bf` (`skip.py` Beta-Free) vs `nb` (`general.py` Native Beta). -/
inductive OpMode where
  | bf : OpMode
  | nb : OpMode
  deriving DecidableEq, Repr

/-- **Unified 11-Rule `BF` + `NB` `OpNet` Transition Relation (`OpStep mode dMax s s'`)**:
    Faithfully models EVERY wire-creating transition in `colors.py`, `skip.py` (`bf`), AND `general.py` (`nb`):
    - `beta_LA_bf` (`mode = .bf`): `bfBridge e.w = (lift e.w) ; X` (plus intermediate `lift e.w`).
    - `beta_LA_nb_true` (`mode = .nb`, `e.w(1) ≤ 1`): `nbBridgeTrue e.w = X ; e.w` (ZERO intermediate `lift`!).
    - `beta_LA_nb_false` (`mode = .nb`, `1 < e.w(1)`): `bfBridge e.w = (lift e.w) ; X`.
    - `dup_lam_LN`, `dup_comm_PN`, `dup_app_PA`, `ann_HK_PN`, `comm_LK_H_PK`, `era_plus_minus`,
      `splice_comp`, `rev_edge`, `pn_query_probe` (identical across `BF` and `NB`, preserving `originId`!). -/
inductive OpStep (mode : OpMode) (dMax : Nat) : OpNetState → OpNetState → Prop where
  | beta_LA_bf (s : OpNetState) (e : PotEdge) (hmode : mode = .bf)
      (he : e ∈ s.edges) (hdL : e.src + 1 ≤ dMax) :
      OpStep mode dMax s
        { edges := ⟨e.src + 1, e.tgt, DyadHomeo.bfBridge e.w⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.lift e.w :: DyadHomeo.bfBridge e.w :: s.interWords }
  | beta_LA_nb_true (s : OpNetState) (e : PotEdge) (hmode : mode = .nb)
      (he : e ∈ s.edges) (hdL : e.src + 1 ≤ dMax) (hle1 : Dyad.Le (e.w.fwd Dyad.one) Dyad.one) :
      OpStep mode dMax s
        { edges := ⟨e.src + 1, e.tgt, DyadHomeo.nbBridgeTrue e.w⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.nbBridgeTrue e.w :: s.interWords }
  | beta_LA_nb_false (s : OpNetState) (e : PotEdge) (hmode : mode = .nb)
      (he : e ∈ s.edges) (hdL : e.src + 1 ≤ dMax) (hgt1 : Dyad.Lt Dyad.one (e.w.fwd Dyad.one)) :
      OpStep mode dMax s
        { edges := ⟨e.src + 1, e.tgt, DyadHomeo.bfBridge e.w⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.lift e.w :: DyadHomeo.bfBridge e.w :: s.interWords }
  | dup_lam_LN (s : OpNetState) (e : PotEdge) (fw : FanEdge)
      (he : e ∈ s.edges) (hfw : fw ∈ s.fanWeights) (hmatch : fw.tgt = e.tgt) (hdL : e.src + 1 ≤ dMax) :
      OpStep mode dMax s
        { edges := e :: s.edges
          fanWeights := ⟨fw.originId, fw.src, e.src + 1, DyadHomeo.lnWeight fw.w e.w⟩ :: s.fanWeights
          interWords := DyadHomeo.lift (DyadHomeo.comp fw.w (DyadHomeo.invHomeo e.w)) ::
                        DyadHomeo.lnWeight fw.w e.w :: s.interWords }
  | dup_comm_PN (s : OpNetState) (e : PotEdge) (fa fb : FanEdge)
      (he : e ∈ s.edges) (hfa : fa ∈ s.fanWeights) (hfb : fb ∈ s.fanWeights)
      (hma : fa.tgt = e.src) (hmb : fb.tgt = e.tgt) :
      OpStep mode dMax s
        { edges := e :: s.edges
          fanWeights :=
            ⟨fb.originId, fb.src, e.src, DyadHomeo.comp fb.w (DyadHomeo.invHomeo e.w)⟩ ::
            ⟨fa.originId, fa.src, e.tgt, DyadHomeo.comp fa.w e.w⟩ :: s.fanWeights
          interWords :=
            DyadHomeo.comp fb.w (DyadHomeo.invHomeo e.w) ::
            DyadHomeo.comp fa.w e.w :: s.interWords }
  | dup_app_PA (s : OpNetState) (e : PotEdge) (fa : FanEdge)
      (he : e ∈ s.edges) (hfa : fa ∈ s.fanWeights) (hma : fa.tgt = e.src) :
      OpStep mode dMax s
        { edges := e :: s.edges
          fanWeights := ⟨fa.originId, fa.src, e.tgt, DyadHomeo.comp fa.w e.w⟩ :: s.fanWeights
          interWords := DyadHomeo.comp fa.w e.w :: s.interWords }
  | ann_HK_PN (s : OpNetState) (e : PotEdge) (he : e ∈ s.edges) :
      OpStep mode dMax s { edges := e :: s.edges, fanWeights := s.fanWeights, interWords := s.interWords }
  | comm_LK_H_PK (s : OpNetState) (d : Nat) (hd : d ≤ dMax) :
      OpStep mode dMax s
        { edges := ⟨d, d, DyadHomeo.id⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.id :: s.interWords }
  | era_plus_minus (s : OpNetState) (d : Nat) (hd : d ≤ dMax) :
      OpStep mode dMax s
        { edges := ⟨d, d, DyadHomeo.id⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := s.interWords }
  | splice_comp (s : OpNetState) (e1 e2 : PotEdge)
      (h1 : e1 ∈ s.edges) (h2 : e2 ∈ s.edges) (hm : e1.tgt = e2.src) :
      OpStep mode dMax s
        { edges := ⟨e1.src, e2.tgt, DyadHomeo.comp e1.w e2.w⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.comp e1.w e2.w :: s.interWords }
  | rev_edge (s : OpNetState) (e : PotEdge) (he : e ∈ s.edges) :
      OpStep mode dMax s
        { edges := ⟨e.tgt, e.src, DyadHomeo.invHomeo e.w⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.invHomeo e.w :: s.interWords }
  | pn_query_probe (s : OpNetState) (fa : FanEdge) (we : PotEdge) (fb : FanEdge)
      (hfa : fa ∈ s.fanWeights) (hwe : we ∈ s.edges) (hfb : fb ∈ s.fanWeights)
      (hm1 : fa.tgt = we.src) (hm2 : fb.tgt = we.tgt) :
      OpStep mode dMax s
        { edges := ⟨fa.src, fb.src, DyadHomeo.pnQuery fa.w we.w fb.w⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.pnQuery fa.w we.w fb.w :: s.interWords }

/-- Multi-step `u`-step reachability relation in `BF` or `NB` `OpNet`. -/
inductive OpReach (mode : OpMode) (dMax : Nat) : OpNetState → OpNetState → Nat → Prop where
  | refl (s : OpNetState) : OpReach mode dMax s s 0
  | step {s0 s1 s2 : OpNetState} {u : Nat} :
      OpReach mode dMax s0 s1 u → OpStep mode dMax s1 s2 → OpReach mode dMax s0 s2 (u + 1)

private theorem interWordWF_of_potEdge {dMax : Nat} {e : PotEdge} (h : PotEdgeWF dMax e) :
    InterWordWF dMax e.w :=
  ⟨(e.src : Int) + 1, (e.tgt : Int) - (e.src : Int), by have := h.1; omega,
   by have := h.1; have := h.2.1; omega, by have := h.1; have := h.2.1; omega, h.2.2⟩

private theorem interWordWF_of_fanEdge {dMax : Nat} {f : FanEdge} (h : FanEdgeWF dMax f) :
    InterWordWF dMax f.w :=
  ⟨(f.src : Int) + 1, (f.tgt : Int) - (f.src : Int), by have := h.2.1; omega,
   by have := h.2.1; have := h.2.2.1; omega, by have := h.2.1; have := h.2.2.1; omega, h.2.2.2⟩

private theorem interWordWF_of_lift_potBand {dMax a b : Nat} {w : DyadHomeo}
    (ha : a ≤ dMax) (hb : b ≤ dMax) (hp : PotBandOK a b w) :
    InterWordWF dMax (DyadHomeo.lift w) := by
  have hl := intBand_lift hp (by omega : (1 : Int) ≤ (a : Int) + 1)
  have hR : ((a : Int) + 1) + 1 = (a : Int) + 2 := by omega
  rw [hR] at hl
  exact ⟨(a : Int) + 2, (b : Int) - (a : Int), by omega, by omega, by omega, hl⟩

/-- **Unified Single-Step Preservation Theorem (`theorem_opStep_preserves_opNetWF`)**:
    ALL 11 `BF` + `NB` `OpNet` transitions preserve `OpNetWF dMax` (including `1 ≤ f.src ≤ dMax`
    and `originId`-consistency!) with ZERO drift! -/
theorem theorem_opStep_preserves_opNetWF {mode : OpMode} {dMax : Nat} {s s' : OpNetState}
    (hwf : OpNetWF dMax s) (hstep : OpStep mode dMax s s') : OpNetWF dMax s' := by
  rcases hwf with ⟨hEdges, hFans, hOrig, hWords⟩
  cases hstep with
  | beta_LA_bf e _ he hdL =>
    have hewf := hEdges e he
    have hbr : PotEdgeWF dMax ⟨e.src + 1, e.tgt, DyadHomeo.bfBridge e.w⟩ :=
      ⟨hdL, hewf.2.1, potBandOK_bfBridge hewf.2.2⟩
    refine ⟨?_, hFans, hOrig, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hbr; exact hEdges x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact interWordWF_of_lift_potBand hewf.1 hewf.2.1 hewf.2.2
      · rcases List.mem_cons.mp hw' with rfl | hm
        · exact interWordWF_of_potEdge hbr
        · exact hWords w hm
  | beta_LA_nb_true e _ he hdL _ =>
    have hewf := hEdges e he
    have hbr : PotEdgeWF dMax ⟨e.src + 1, e.tgt, DyadHomeo.nbBridgeTrue e.w⟩ :=
      ⟨hdL, hewf.2.1, potBandOK_nbBridgeTrue hewf.2.2⟩
    refine ⟨?_, hFans, hOrig, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hbr; exact hEdges x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · exact interWordWF_of_potEdge hbr
      · exact hWords w hm
  | beta_LA_nb_false e _ he hdL _ =>
    have hewf := hEdges e he
    have hbr : PotEdgeWF dMax ⟨e.src + 1, e.tgt, DyadHomeo.bfBridge e.w⟩ :=
      ⟨hdL, hewf.2.1, potBandOK_bfBridge hewf.2.2⟩
    refine ⟨?_, hFans, hOrig, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hbr; exact hEdges x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact interWordWF_of_lift_potBand hewf.1 hewf.2.1 hewf.2.2
      · rcases List.mem_cons.mp hw' with rfl | hm
        · exact interWordWF_of_potEdge hbr
        · exact hWords w hm
  | dup_lam_LN e fw he hfw hmatch hdL =>
    have hewf := hEdges e he
    have hfwwf := hFans fw hfw
    have hfwpb : PotBandOK fw.src e.tgt fw.w := by rw [← hmatch]; exact hfwwf.2.2.2
    have hln : FanEdgeWF dMax ⟨fw.originId, fw.src, e.src + 1, DyadHomeo.lnWeight fw.w e.w⟩ :=
      ⟨hfwwf.1, hfwwf.2.1, hdL, potBandOK_lnWeight hfwpb hewf.2.2⟩
    have hcomp_pb : PotBandOK fw.src e.src (DyadHomeo.comp fw.w (DyadHomeo.invHomeo e.w)) :=
      potBandOK_comp hfwpb (potBandOK_inv hewf.2.2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hln; exact hFans x hm
    · intro f1 f2 h1 h2 heq
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact hOrig fw f2 hfw h2' heq
      · exact hOrig f1 fw h1' hfw heq
      · exact hOrig f1 f2 h1' h2' heq
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact interWordWF_of_lift_potBand hfwwf.2.1 hewf.1 hcomp_pb
      · rcases List.mem_cons.mp hw' with rfl | hm
        · exact interWordWF_of_fanEdge hln
        · exact hWords w hm
  | dup_comm_PN e fa fb he hfa hfb hma hmb =>
    have hewf := hEdges e he
    have hfawf := hFans fa hfa
    have hfbwf := hFans fb hfb
    have hapb : PotBandOK fa.src e.src fa.w := by rw [← hma]; exact hfawf.2.2.2
    have hbpb : PotBandOK fb.src e.tgt fb.w := by rw [← hmb]; exact hfbwf.2.2.2
    have hu : FanEdgeWF dMax ⟨fb.originId, fb.src, e.src, DyadHomeo.comp fb.w (DyadHomeo.invHomeo e.w)⟩ :=
      ⟨hfbwf.1, hfbwf.2.1, hewf.1, potBandOK_comp hbpb (potBandOK_inv hewf.2.2)⟩
    have hv : FanEdgeWF dMax ⟨fa.originId, fa.src, e.tgt, DyadHomeo.comp fa.w e.w⟩ :=
      ⟨hfawf.1, hfawf.2.1, hewf.2.1, potBandOK_comp hapb hewf.2.2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu
      · rcases List.mem_cons.mp hx' with rfl | hm; exact hv; exact hFans x hm
    · intro f1 f2 h1 h2 heq
      have h1_old : ∃ g, g ∈ s.fanWeights ∧ g.originId = f1.originId ∧ g.src = f1.src := by
        rcases List.mem_cons.mp h1 with rfl | h1'
        · exact ⟨fb, hfb, rfl, rfl⟩
        · rcases List.mem_cons.mp h1' with rfl | hm
          · exact ⟨fa, hfa, rfl, rfl⟩
          · exact ⟨f1, hm, rfl, rfl⟩
      have h2_old : ∃ g, g ∈ s.fanWeights ∧ g.originId = f2.originId ∧ g.src = f2.src := by
        rcases List.mem_cons.mp h2 with rfl | h2'
        · exact ⟨fb, hfb, rfl, rfl⟩
        · rcases List.mem_cons.mp h2' with rfl | hm
          · exact ⟨fa, hfa, rfl, rfl⟩
          · exact ⟨f2, hm, rfl, rfl⟩
      rcases h1_old with ⟨g1, hg1, ho1, hs1⟩
      rcases h2_old with ⟨g2, hg2, ho2, hs2⟩
      rw [← hs1, ← hs2]; exact hOrig g1 g2 hg1 hg2 (by omega)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact interWordWF_of_fanEdge hu
      · rcases List.mem_cons.mp hw' with rfl | hm
        · exact interWordWF_of_fanEdge hv
        · exact hWords w hm
  | dup_app_PA e fa he hfa hma =>
    have hewf := hEdges e he
    have hfawf := hFans fa hfa
    have hapb : PotBandOK fa.src e.src fa.w := by rw [← hma]; exact hfawf.2.2.2
    have hv : FanEdgeWF dMax ⟨fa.originId, fa.src, e.tgt, DyadHomeo.comp fa.w e.w⟩ :=
      ⟨hfawf.1, hfawf.2.1, hewf.2.1, potBandOK_comp hapb hewf.2.2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hv; exact hFans x hm
    · intro f1 f2 h1 h2 heq
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact hOrig fa f2 hfa h2' heq
      · exact hOrig f1 fa h1' hfa heq
      · exact hOrig f1 f2 h1' h2' heq
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · exact interWordWF_of_fanEdge hv
      · exact hWords w hm
  | ann_HK_PN e he =>
    have hewf := hEdges e he
    refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm,
            hFans, hOrig, hWords⟩
  | comm_LK_H_PK d hd =>
    have hid : PotEdgeWF dMax ⟨d, d, DyadHomeo.id⟩ := ⟨hd, hd, potBandOK_id d⟩
    refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hid; exact hEdges x hm,
            hFans, hOrig, fun w hw => by rcases List.mem_cons.mp hw with rfl | hm; exact interWordWF_of_potEdge hid; exact hWords w hm⟩
  | era_plus_minus d hd =>
    have hid : PotEdgeWF dMax ⟨d, d, DyadHomeo.id⟩ := ⟨hd, hd, potBandOK_id d⟩
    refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hid; exact hEdges x hm,
            hFans, hOrig, hWords⟩
  | splice_comp e1 e2 h1 h2 hm =>
    have h1wf := hEdges e1 h1
    have h2wf := hEdges e2 h2
    have h1pb : PotBandOK e1.src e2.src e1.w := by rw [← hm]; exact h1wf.2.2
    have hc : PotEdgeWF dMax ⟨e1.src, e2.tgt, DyadHomeo.comp e1.w e2.w⟩ :=
      ⟨h1wf.1, h2wf.2.1, potBandOK_comp h1pb h2wf.2.2⟩
    refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm'; exact hc; exact hEdges x hm',
            hFans, hOrig, fun w hw => by rcases List.mem_cons.mp hw with rfl | hm'; exact interWordWF_of_potEdge hc; exact hWords w hm'⟩
  | rev_edge e he =>
    have hewf := hEdges e he
    have hr : PotEdgeWF dMax ⟨e.tgt, e.src, DyadHomeo.invHomeo e.w⟩ :=
      ⟨hewf.2.1, hewf.1, potBandOK_inv hewf.2.2⟩
    refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hr; exact hEdges x hm,
            hFans, hOrig, fun w hw => by rcases List.mem_cons.mp hw with rfl | hm; exact interWordWF_of_potEdge hr; exact hWords w hm⟩
  | pn_query_probe fa we fb hfa hwe hfb hm1 hm2 =>
    have hfawf := hFans fa hfa
    have hwewf := hEdges we hwe
    have hfbwf := hFans fb hfb
    have hapb : PotBandOK fa.src we.src fa.w := by rw [← hm1]; exact hfawf.2.2.2
    have hbpb : PotBandOK fb.src we.tgt fb.w := by rw [← hm2]; exact hfbwf.2.2.2
    have hq : PotEdgeWF dMax ⟨fa.src, fb.src, DyadHomeo.pnQuery fa.w we.w fb.w⟩ :=
      ⟨hfawf.2.1, hfbwf.2.1, potBandOK_pnQuery hapb hwewf.2.2 hbpb⟩
    refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hq; exact hEdges x hm,
            hFans, hOrig, fun w hw => by rcases List.mem_cons.mp hw with rfl | hm; exact interWordWF_of_potEdge hq; exact hWords w hm⟩

theorem opReach_preserves_opNetWF {mode : OpMode} {t : DBTerm} {u : Nat} {s : OpNetState}
    (hc : isClosed t) (hr : OpReach mode (lamDepth t) (compileOpNet t) s u) :
    OpNetWF (lamDepth t) s := by
  have hd1 : 1 ≤ lamDepth t := theorem_no_closed_depth0_term t hc
  have hwf0 : OpNetWF (lamDepth t) (compileOpNet t) := compileOpNet_wf t (lamDepth t) hd1 (Nat.le_refl _)
  induction hr with
  | refl => exact hwf0
  | step _ hstep ih => exact theorem_opStep_preserves_opNetWF ih hstep

/-- **HEADLINE THEOREM 4 (`theorem_nb_potential_conservation_or_separation`)**:
    Decisively resolves the `NB` (`nativeBetaBridge`) potential-band conservation question:
    1. **Unconditional Positive Extension to `NB`**: Universal Potential-Band Conservation holds
       IDENTICALLY across ALL 11 `NB` `OpNet` rules (including BOTH `w(1) ≤ 1` `X ; w` AND
       `w(1) > 1` `(lift w) ; X`!) and ALL `BF` rules, ALL closed terms `t`, and ALL steps `u : Nat`!
    2. **`NB` Depth-0 `O(1)` Beta Branch Oracle**: On ANY reachable `NB` state and ANY live wire `e`
       with `e.src = 0`, `e.w(1) = 1 + e.tgt` AND `(e.w(1) ≤ 1 ↔ e.tgt = 0)`!
    3. **Exact Pointwise `BF` vs `NB` Interior Separation**: At `dL = 1, dA = 0, w = genX`, BOTH
       `bfBridge genX` and `nbBridgeTrue genX` obey `PotBandOK 2 0` (`IntBand 3 (-2)`), YET inside
       `(0, 3)` they strictly separate: `(nbBridgeTrue genX)(3/2) = 3/8 ≠ 5/8 = (bfBridge genX)(3/2)`!
    4. **Sharp Contrast Against `w ; x_0`**: Swapped `badSwapBridge id = x_0` VIOLATES `PotBandOK 1 0`! -/
theorem theorem_nb_potential_conservation_or_separation :
    -- (1) Universal Potential-Band Conservation in BOTH `NB` AND `BF`!
    (∀ (mode : OpMode) (t : DBTerm) (u : Nat) (s : OpNetState),
      isClosed t → OpReach mode (lamDepth t) (compileOpNet t) s u →
      OpNetWF (lamDepth t) s ∧
      (∀ e, e ∈ s.edges →
        IntBand (((lamDepth t : Int)) + 1) ((e.tgt : Int) - (e.src : Int)) e.w ∧
        -(lamDepth t : Int) ≤ (e.tgt : Int) - (e.src : Int) ∧
        (e.tgt : Int) - (e.src : Int) ≤ (lamDepth t : Int))) ∧
    -- (2) `NB` Depth-0 `O(1)` Beta Branch Oracle!
    (∀ (t : DBTerm) (u : Nat) (s : OpNetState),
      isClosed t → OpReach .nb (lamDepth t) (compileOpNet t) s u →
      ∀ e, e ∈ s.edges → e.src = 0 →
        Dyad.Eqv (e.w.fwd Dyad.one) (Dyad.ofInt ((e.tgt : Int) + 1)) ∧
        (Dyad.Le (e.w.fwd Dyad.one) Dyad.one ↔ e.tgt = 0)) ∧
    -- (3) Exact Pointwise `BF` vs `NB` Interior Separation at `genX` (`3/8 ≠ 5/8` at `x = 3/2`)!
    (PotBandOK 2 0 (DyadHomeo.bfBridge DyadHomeo.genX) ∧
     PotBandOK 2 0 (DyadHomeo.nbBridgeTrue DyadHomeo.genX) ∧
     Dyad.Eqv ((DyadHomeo.nbBridgeTrue DyadHomeo.genX).fwd Dyad.threeHalves) Dyad.threeEighths ∧
     Dyad.Eqv ((DyadHomeo.bfBridge DyadHomeo.genX).fwd Dyad.threeHalves) Dyad.fiveEighths ∧
     ¬ Dyad.Eqv ((DyadHomeo.nbBridgeTrue DyadHomeo.genX).fwd Dyad.threeHalves)
                ((DyadHomeo.bfBridge DyadHomeo.genX).fwd Dyad.threeHalves)) ∧
    -- (4) Sharp Contrast: `badSwapBridge id = x_0` breaks `PotBandOK 1 0`!
    (¬ PotBandOK 1 0 (DyadHomeo.badSwapBridge DyadHomeo.id)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro mode t u s hc hr
    have hwf := opReach_preserves_opNetWF hc hr
    refine ⟨hwf, fun e he => ?_⟩
    have hew := hwf.1 e he
    exact ⟨intBand_mono (by have := hew.1; omega) hew.2.2,
           by have := hew.1; have := hew.2.1; omega,
           by have := hew.1; have := hew.2.1; omega⟩
  · intro t u s hc hr e he h0
    have hwf := opReach_preserves_opNetWF hc hr
    exact (theorem_potBandOK_window_highray_partition (hwf.1 e he).2.2).2.2.2.1 h0
  · have hX : PotBandOK 1 0 DyadHomeo.genX := by
      unfold PotBandOK; exact bandSupported_genX
    have h1 : Dyad.Eqv ((DyadHomeo.nbBridgeTrue DyadHomeo.genX).fwd Dyad.threeHalves) Dyad.threeEighths := by decide
    have h2 : Dyad.Eqv ((DyadHomeo.bfBridge DyadHomeo.genX).fwd Dyad.threeHalves) Dyad.fiveEighths := by decide
    refine ⟨potBandOK_bfBridge hX, potBandOK_nbBridgeTrue hX, h1, h2, ?_⟩
    intro heq
    have hc := Dyad.eqv_trans (Dyad.eqv_symm h1) (Dyad.eqv_trans heq h2)
    exact (by decide : ¬ Dyad.Eqv Dyad.threeEighths Dyad.fiveEighths) hc
  · intro hbad
    have hdx : IntBand 1 1 (DyadHomeo.badSwapBridge DyadHomeo.id) :=
      bandSupported_congr_homeo (DyadHomeo.homeoEqv_symm (DyadHomeo.id_comp DyadHomeo.genx)) bandSupported_genx
    have hcontra := bandSupported_unique_delta hbad hdx
    omega

-- =============================================================================
-- SECTION 5: `O(1)` Potential High-Ray Wire Oracle on Live `OpNet`s & Wire DAGs
--            (`theorem_o1_potential_highray_oracle_sound`)
-- =============================================================================

/-- Executable wire DAG gate constructors covering ALL `BF` + `NB` `OpNet` wire operators. -/
inductive PotGate where
  | baseId : Nat → PotGate
  | baseX : PotGate
  | basex : PotGate
  | baseRaise : Nat → Nat → PotGate  -- `srcPot`, `k` (`srcPot -> srcPot + k`)
  | comp : Nat → Nat → PotGate
  | inv : Nat → PotGate
  | bfBridge : Nat → PotGate
  | nbBridgeTrue : Nat → PotGate
  | lnWeight : Nat → Nat → PotGate   -- `wb_idx`, `w_idx`
  | pnQuery : Nat → Nat → Nat → PotGate -- `wa_idx`, `we_idx`, `wb_idx`
  deriving DecidableEq, Repr

/-- Per-gate potential + tight `BandDesc` metadata for `O(1)` High-Ray evaluation. -/
structure PotMeta where
  srcPot : Nat
  tgtPot : Nat
  R_bd : Int
  Δ_bd : Int
  height : Nat
  deriving DecidableEq, Repr

/-- Structural well-formedness & port-potential matching of a `PotGate` at index `idx`. -/
def PotGateWF (idx : Nat) (metas : Array PotMeta) : PotGate → Prop
  | .baseId _ => True
  | .baseX => True
  | .basex => True
  | .baseRaise _ _ => True
  | .comp g1 g2 =>
      g1 < idx ∧ g2 < idx ∧
      (metas.getD g1 ⟨0, 0, 1, 0, 0⟩).tgtPot = (metas.getD g2 ⟨0, 0, 1, 0, 0⟩).srcPot
  | .inv g1 => g1 < idx
  | .bfBridge g1 => g1 < idx
  | .nbBridgeTrue g1 => g1 < idx
  | .lnWeight gwb gw =>
      gwb < idx ∧ gw < idx ∧
      (metas.getD gwb ⟨0, 0, 1, 0, 0⟩).tgtPot = (metas.getD gw ⟨0, 0, 1, 0, 0⟩).tgtPot
  | .pnQuery gwa gwe gwb =>
      gwa < idx ∧ gwe < idx ∧ gwb < idx ∧
      (metas.getD gwa ⟨0, 0, 1, 0, 0⟩).tgtPot = (metas.getD gwe ⟨0, 0, 1, 0, 0⟩).srcPot ∧
      (metas.getD gwb ⟨0, 0, 1, 0, 0⟩).tgtPot = (metas.getD gwe ⟨0, 0, 1, 0, 0⟩).tgtPot

/-- Fuel-bounded exact `DyadHomeo` denotation of gate `g` in a `PotWireDAG`. -/
def evalPotDAGHomeoAux (dag : Array PotGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, g =>
    if hg : g < dag.size then
      match dag[g] with
      | .baseId _ => DyadHomeo.id
      | .baseX => DyadHomeo.genX
      | .basex => DyadHomeo.genx
      | .baseRaise _ k => DyadHomeo.raise0 k
      | .comp g1 g2 => DyadHomeo.comp (evalPotDAGHomeoAux dag fuel g1) (evalPotDAGHomeoAux dag fuel g2)
      | .inv g1 => DyadHomeo.invHomeo (evalPotDAGHomeoAux dag fuel g1)
      | .bfBridge g1 => DyadHomeo.bfBridge (evalPotDAGHomeoAux dag fuel g1)
      | .nbBridgeTrue g1 => DyadHomeo.nbBridgeTrue (evalPotDAGHomeoAux dag fuel g1)
      | .lnWeight gwb gw => DyadHomeo.lnWeight (evalPotDAGHomeoAux dag fuel gwb) (evalPotDAGHomeoAux dag fuel gw)
      | .pnQuery gwa gwe gwb =>
          DyadHomeo.pnQuery (evalPotDAGHomeoAux dag fuel gwa)
                            (evalPotDAGHomeoAux dag fuel gwe)
                            (evalPotDAGHomeoAux dag fuel gwb)
    else DyadHomeo.id

def evalPotDAGHomeo (dag : Array PotGate) (g : Nat) : DyadHomeo :=
  evalPotDAGHomeoAux dag (g + 1) g

/-- Pure executable `Dyad → Dyad` helper primitives (ZERO proof fields, `∅`-postulate kernel!). -/
def liftFwdFn (f : Dyad → Dyad) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then x else Dyad.addOne (f (Dyad.subOne x))

def iterPowFwdFn (f : Dyad → Dyad) : Nat → Dyad → Dyad
  | 0, x => x
  | n + 1, x => f (iterPowFwdFn f n x)

def iterPowRevFn (f : Dyad → Dyad) : Nat → Dyad → Dyad
  | 0, x => x
  | n + 1, x => iterPowRevFn f n (f x)

def raise0FwdFn (n : Nat) : Dyad → Dyad := iterPowFwdFn DyadHomeo.genxFwd n
def drop0RevFn (n : Nat) : Dyad → Dyad := iterPowRevFn DyadHomeo.genXFwd n

theorem iterPowFwdFn_eq (f : DyadHomeo) (n : Nat) (x : Dyad) :
    iterPowFwdFn f.fwd n x = (DyadHomeo.iterPow f n).fwd x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => change f.fwd (iterPowFwdFn f.fwd k x) = f.fwd ((DyadHomeo.iterPow f k).fwd x); rw [ih]

theorem iterPowRevFn_eq_inv (f : DyadHomeo) (n : Nat) (y : Dyad) :
    iterPowRevFn f.inv n y = (DyadHomeo.iterPow f n).inv y := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih => exact ih (f.inv y)

/-- Pure executable pair `(fwd, inv)` DAG traversal evaluator (`evalPotDAGExact`, ZERO proof fields!). -/
def evalPotDAGPairAux (dag : Array PotGate) : Nat → Nat → (Dyad → Dyad) × (Dyad → Dyad)
  | 0, _ => (fun x => x, fun x => x)
  | fuel + 1, g =>
    if hg : g < dag.size then
      match dag[g] with
      | .baseId _ => (fun x => x, fun x => x)
      | .baseX => (DyadHomeo.genXFwd, DyadHomeo.genxFwd)
      | .basex => (DyadHomeo.genxFwd, DyadHomeo.genXFwd)
      | .baseRaise _ k => (raise0FwdFn k, drop0RevFn k)
      | .comp g1 g2 =>
          let p1 := evalPotDAGPairAux dag fuel g1
          let p2 := evalPotDAGPairAux dag fuel g2
          (fun x => p2.1 (p1.1 x), fun y => p1.2 (p2.2 y))
      | .inv g1 =>
          let p1 := evalPotDAGPairAux dag fuel g1
          (p1.2, p1.1)
      | .bfBridge g1 =>
          let p1 := evalPotDAGPairAux dag fuel g1
          (fun x => DyadHomeo.genXFwd (liftFwdFn p1.1 x),
           fun y => liftFwdFn p1.2 (DyadHomeo.genxFwd y))
      | .nbBridgeTrue g1 =>
          let p1 := evalPotDAGPairAux dag fuel g1
          (fun x => p1.1 (DyadHomeo.genXFwd x),
           fun y => DyadHomeo.genxFwd (p1.2 y))
      | .lnWeight gwb gw =>
          let pb := evalPotDAGPairAux dag fuel gwb
          let pw := evalPotDAGPairAux dag fuel gw
          (fun x => liftFwdFn (fun z => pw.2 (pb.1 z)) (DyadHomeo.genxFwd x),
           fun y => DyadHomeo.genXFwd (liftFwdFn (fun z => pb.2 (pw.1 z)) y))
      | .pnQuery gwa gwe gwb =>
          let pa := evalPotDAGPairAux dag fuel gwa
          let pe := evalPotDAGPairAux dag fuel gwe
          let pb := evalPotDAGPairAux dag fuel gwb
          (fun x => pb.2 (pe.1 (pa.1 x)),
           fun y => pa.2 (pe.2 (pb.1 y)))
    else (fun x => x, fun x => x)

def evalPotDAGExact (dag : Array PotGate) (g : Nat) (x : Dyad) : Dyad :=
  (evalPotDAGPairAux dag (g + 1) g).1 x

theorem evalPotDAGPairAux_eq_homeo (dag : Array PotGate) :
    ∀ (fuel g : Nat),
      (∀ x, (evalPotDAGPairAux dag fuel g).1 x = (evalPotDAGHomeoAux dag fuel g).fwd x) ∧
      (∀ y, (evalPotDAGPairAux dag fuel g).2 y = (evalPotDAGHomeoAux dag fuel g).inv y) := by
  intro fuel
  induction fuel with
  | zero => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    intro g
    unfold evalPotDAGPairAux evalPotDAGHomeoAux
    by_cases hg : g < dag.size
    · simp only [hg, dite_true]
      cases dag[g] with
      | baseId _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | baseX => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | basex => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | baseRaise _ n =>
          exact ⟨fun x => iterPowFwdFn_eq DyadHomeo.genx n x,
                 fun y => iterPowRevFn_eq_inv DyadHomeo.genx n y⟩
      | comp g1 g2 =>
          have h1 := ih g1; have h2 := ih g2
          exact ⟨fun x => by dsimp only; rw [h1.1 x, h2.1]; rfl,
                 fun y => by dsimp only; rw [h2.2 y, h1.2]; rfl⟩
      | inv g1 =>
          have h1 := ih g1; exact ⟨fun x => h1.2 x, fun y => h1.1 y⟩
      | bfBridge g1 =>
          have h1 := ih g1
          have hf : (evalPotDAGPairAux dag k g1).1 = (evalPotDAGHomeoAux dag k g1).fwd := funext h1.1
          have hi : (evalPotDAGPairAux dag k g1).2 = (evalPotDAGHomeoAux dag k g1).inv := funext h1.2
          exact ⟨fun x => by dsimp only; rw [hf]; rfl, fun y => by dsimp only; rw [hi]; rfl⟩
      | nbBridgeTrue g1 =>
          have h1 := ih g1
          exact ⟨fun x => by dsimp only; rw [h1.1]; rfl, fun y => by dsimp only; rw [h1.2]; rfl⟩
      | lnWeight gwb gw =>
          have hb := ih gwb; have hw := ih gw
          have hf : (fun z => (evalPotDAGPairAux dag k gw).2 ((evalPotDAGPairAux dag k gwb).1 z)) =
                    (DyadHomeo.comp (evalPotDAGHomeoAux dag k gwb) (DyadHomeo.invHomeo (evalPotDAGHomeoAux dag k gw))).fwd := by
            funext z; dsimp only [DyadHomeo.comp, DyadHomeo.invHomeo]; rw [hb.1 z, hw.2]
          have hi : (fun z => (evalPotDAGPairAux dag k gwb).2 ((evalPotDAGPairAux dag k gw).1 z)) =
                    (DyadHomeo.comp (evalPotDAGHomeoAux dag k gwb) (DyadHomeo.invHomeo (evalPotDAGHomeoAux dag k gw))).inv := by
            funext z; dsimp only [DyadHomeo.comp, DyadHomeo.invHomeo]; rw [hw.1 z, hb.2]
          exact ⟨fun x => by dsimp only; rw [hf]; rfl, fun y => by dsimp only; rw [hi]; rfl⟩
      | pnQuery gwa gwe gwb =>
          have ha := ih gwa; have he := ih gwe; have hb := ih gwb
          exact ⟨fun x => by dsimp only; rw [ha.1 x, he.1, hb.2]; rfl,
                 fun y => by dsimp only; rw [hb.1 y, he.2, ha.2]; rfl⟩
    · simp only [hg, dite_false]; exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Single bottom-up `O(1)` metadata step for a `PotGate`. -/
def stepPotMeta (acc : Array PotMeta) (gate : PotGate) : PotMeta :=
  match gate with
  | .baseId d => ⟨d, d, 1, 0, 0⟩
  | .baseX => ⟨1, 0, 2, -1, 0⟩
  | .basex => ⟨0, 1, 1, 1, 0⟩
  | .baseRaise d k => ⟨d, d + k, 1, (k : Int), 0⟩
  | .comp g1 g2 =>
      let m1 := acc.getD g1 ⟨0, 0, 1, 0, 0⟩
      let m2 := acc.getD g2 ⟨0, 0, 1, 0, 0⟩
      ⟨m1.srcPot, m2.tgtPot, max m1.R_bd (m2.R_bd - m1.Δ_bd), m1.Δ_bd + m2.Δ_bd, max m1.height m2.height + 1⟩
  | .inv g1 =>
      let m1 := acc.getD g1 ⟨0, 0, 1, 0, 0⟩
      ⟨m1.tgtPot, m1.srcPot, m1.R_bd + m1.Δ_bd, -m1.Δ_bd, m1.height + 1⟩
  | .bfBridge g1 =>
      let m1 := acc.getD g1 ⟨0, 0, 1, 0, 0⟩
      ⟨m1.srcPot + 1, m1.tgtPot, max (m1.R_bd + 1) (2 - m1.Δ_bd), m1.Δ_bd - 1, m1.height + 1⟩
  | .nbBridgeTrue g1 =>
      let m1 := acc.getD g1 ⟨0, 0, 1, 0, 0⟩
      ⟨m1.srcPot + 1, m1.tgtPot, max 2 (m1.R_bd + 1), m1.Δ_bd - 1, m1.height + 1⟩
  | .lnWeight gwb gw =>
      let mb := acc.getD gwb ⟨0, 0, 1, 0, 0⟩
      let mw := acc.getD gw ⟨0, 0, 1, 0, 0⟩
      let bd := BandDesc.lnWeight ⟨mb.R_bd, mb.Δ_bd⟩ ⟨mw.R_bd, mw.Δ_bd⟩
      ⟨mb.srcPot, mw.srcPot + 1, bd.R, bd.Δ, max mb.height mw.height + 1⟩
  | .pnQuery gwa gwe gwb =>
      let ma := acc.getD gwa ⟨0, 0, 1, 0, 0⟩
      let me := acc.getD gwe ⟨0, 0, 1, 0, 0⟩
      let mb := acc.getD gwb ⟨0, 0, 1, 0, 0⟩
      let bd := BandDesc.pnQuery ⟨ma.R_bd, ma.Δ_bd⟩ ⟨me.R_bd, me.Δ_bd⟩ ⟨mb.R_bd, mb.Δ_bd⟩
      ⟨ma.srcPot, mb.srcPot, bd.R, bd.Δ, max (max ma.height me.height) mb.height + 1⟩

def buildPotMetaTable (dag : Array PotGate) : Array PotMeta :=
  dag.foldl (fun acc g => acc.push (stepPotMeta acc g)) #[]

/-- Fuel-bounded bottom-up metadata evaluator matching `stepPotMeta`. -/
def evalPotMetaAux (dag : Array PotGate) : Nat → Nat → PotMeta
  | 0, _ => ⟨0, 0, 1, 0, 0⟩
  | fuel + 1, g =>
    if hg : g < dag.size then
      match dag[g] with
      | .baseId d => ⟨d, d, 1, 0, 0⟩
      | .baseX => ⟨1, 0, 2, -1, 0⟩
      | .basex => ⟨0, 1, 1, 1, 0⟩
      | .baseRaise d k => ⟨d, d + k, 1, (k : Int), 0⟩
      | .comp g1 g2 =>
          let m1 := evalPotMetaAux dag fuel g1
          let m2 := evalPotMetaAux dag fuel g2
          ⟨m1.srcPot, m2.tgtPot, max m1.R_bd (m2.R_bd - m1.Δ_bd), m1.Δ_bd + m2.Δ_bd, max m1.height m2.height + 1⟩
      | .inv g1 =>
          let m1 := evalPotMetaAux dag fuel g1
          ⟨m1.tgtPot, m1.srcPot, m1.R_bd + m1.Δ_bd, -m1.Δ_bd, m1.height + 1⟩
      | .bfBridge g1 =>
          let m1 := evalPotMetaAux dag fuel g1
          ⟨m1.srcPot + 1, m1.tgtPot, max (m1.R_bd + 1) (2 - m1.Δ_bd), m1.Δ_bd - 1, m1.height + 1⟩
      | .nbBridgeTrue g1 =>
          let m1 := evalPotMetaAux dag fuel g1
          ⟨m1.srcPot + 1, m1.tgtPot, max 2 (m1.R_bd + 1), m1.Δ_bd - 1, m1.height + 1⟩
      | .lnWeight gwb gw =>
          let mb := evalPotMetaAux dag fuel gwb
          let mw := evalPotMetaAux dag fuel gw
          let bd := BandDesc.lnWeight ⟨mb.R_bd, mb.Δ_bd⟩ ⟨mw.R_bd, mw.Δ_bd⟩
          ⟨mb.srcPot, mw.srcPot + 1, bd.R, bd.Δ, max mb.height mw.height + 1⟩
      | .pnQuery gwa gwe gwb =>
          let ma := evalPotMetaAux dag fuel gwa
          let me := evalPotMetaAux dag fuel gwe
          let mb := evalPotMetaAux dag fuel gwb
          let bd := BandDesc.pnQuery ⟨ma.R_bd, ma.Δ_bd⟩ ⟨me.R_bd, me.Δ_bd⟩ ⟨mb.R_bd, mb.Δ_bd⟩
          ⟨ma.srcPot, mb.srcPot, bd.R, bd.Δ, max (max ma.height me.height) mb.height + 1⟩
    else ⟨0, 0, 1, 0, 0⟩

def evalPotMeta (dag : Array PotGate) (g : Nat) : PotMeta :=
  evalPotMetaAux dag (g + 1) g

/-- Structural acyclicity + port-potential compatibility of a `PotWireDAG`. -/
def PotDAGStructWF (dag : Array PotGate) : Prop :=
  ∀ i (hi : i < dag.size),
    match dag[i] with
    | .baseId _ => True
    | .baseX => True
    | .basex => True
    | .baseRaise _ _ => True
    | .comp g1 g2 => g1 < i ∧ g2 < i ∧ (evalPotMeta dag g1).tgtPot = (evalPotMeta dag g2).srcPot
    | .inv g1 => g1 < i
    | .bfBridge g1 => g1 < i
    | .nbBridgeTrue g1 => g1 < i
    | .lnWeight gwb gw => gwb < i ∧ gw < i ∧ (evalPotMeta dag gwb).tgtPot = (evalPotMeta dag gw).tgtPot
    | .pnQuery gwa gwe gwb =>
        gwa < i ∧ gwe < i ∧ gwb < i ∧
        (evalPotMeta dag gwa).tgtPot = (evalPotMeta dag gwe).srcPot ∧
        (evalPotMeta dag gwb).tgtPot = (evalPotMeta dag gwe).tgtPot

theorem evalPotMetaAux_fuel_irrel (dag : Array PotGate) (hwf : PotDAGStructWF dag) :
    ∀ (f1 f2 g : Nat), g < dag.size → g < f1 → g < f2 →
      evalPotMetaAux dag f1 g = evalPotMetaAux dag f2 g := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; exact absurd h1 (Nat.not_lt_zero _)
  | succ k1 ih =>
    intro f2 g hg hk1 hf2
    cases f2 with
    | zero => exact absurd hf2 (Nat.not_lt_zero _)
    | succ k2 =>
      unfold evalPotMetaAux; simp only [hg, dite_true]
      have hgate := hwf g hg
      cases hEq : dag[g] with
      | baseId _ => rfl
      | baseX => rfl
      | basex => rfl
      | baseRaise _ _ => rfl
      | comp g1 g2 =>
          rw [hEq] at hgate; dsimp only at hgate ⊢
          rw [ih k2 g1 (Nat.lt_trans hgate.1 hg) (by omega) (by omega),
              ih k2 g2 (Nat.lt_trans hgate.2.1 hg) (by omega) (by omega)]
      | inv g1 =>
          rw [hEq] at hgate; dsimp only at hgate ⊢
          rw [ih k2 g1 (Nat.lt_trans hgate hg) (by omega) (by omega)]
      | bfBridge g1 =>
          rw [hEq] at hgate; dsimp only at hgate ⊢
          rw [ih k2 g1 (Nat.lt_trans hgate hg) (by omega) (by omega)]
      | nbBridgeTrue g1 =>
          rw [hEq] at hgate; dsimp only at hgate ⊢
          rw [ih k2 g1 (Nat.lt_trans hgate hg) (by omega) (by omega)]
      | lnWeight gwb gw =>
          rw [hEq] at hgate; dsimp only at hgate ⊢
          rw [ih k2 gwb (Nat.lt_trans hgate.1 hg) (by omega) (by omega),
              ih k2 gw (Nat.lt_trans hgate.2.1 hg) (by omega) (by omega)]
      | pnQuery gwa gwe gwb =>
          rw [hEq] at hgate; dsimp only at hgate ⊢
          rw [ih k2 gwa (Nat.lt_trans hgate.1 hg) (by omega) (by omega),
              ih k2 gwe (Nat.lt_trans hgate.2.1 hg) (by omega) (by omega),
              ih k2 gwb (Nat.lt_trans hgate.2.2.1 hg) (by omega) (by omega)]

/-- **Bottom-Up Metadata Soundness Theorem (`theorem_evalPotMeta_sound`)**:
    For EVERY structurally well-formed `BF`+`NB` `PotWireDAG` `dag` and EVERY gate `g < dag.size`,
    `m := evalPotMeta dag g` satisfies `1 ≤ m.R_bd ≤ m.srcPot + 1`, `m.Δ_bd = m.tgtPot - m.srcPot`,
    `IntBand m.R_bd m.Δ_bd`, AND `PotBandOK m.srcPot m.tgtPot`! -/
theorem theorem_evalPotMeta_sound (dag : Array PotGate) (hwf : PotDAGStructWF dag) :
    ∀ (fuel g : Nat), g < dag.size → g < fuel →
      let m := evalPotMetaAux dag fuel g
      1 ≤ m.R_bd ∧ m.R_bd ≤ (m.srcPot : Int) + 1 ∧
      m.Δ_bd = (m.tgtPot : Int) - (m.srcPot : Int) ∧
      IntBand m.R_bd m.Δ_bd (evalPotDAGHomeoAux dag fuel g) ∧
      PotBandOK m.srcPot m.tgtPot (evalPotDAGHomeoAux dag fuel g) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro g hg hk
    unfold evalPotMetaAux evalPotDAGHomeoAux; simp only [hg, dite_true]
    have hgate := hwf g hg
    cases hEq : dag[g] with
    | baseId d =>
        dsimp only
        exact ⟨by decide, by omega, by omega, intBand_id 1 (by decide), potBandOK_id d⟩
    | baseX =>
        dsimp only
        exact ⟨by decide, by decide, by decide, bandSupported_genX, bandSupported_genX⟩
    | basex =>
        dsimp only
        exact ⟨by decide, by decide, by decide, bandSupported_genx, bandSupported_genx⟩
    | baseRaise d n =>
        dsimp only
        exact ⟨by decide, by omega, by omega, intBand_raise0 n, potBandOK_raise0 d n⟩
    | comp g1 g2 =>
        rw [hEq] at hgate; dsimp only at hgate
        have ih1 := ih g1 (Nat.lt_trans hgate.1 hg) (by omega)
        have ih2 := ih g2 (Nat.lt_trans hgate.2.1 hg) (by omega)
        have heq1 : evalPotMetaAux dag k g1 = evalPotMeta dag g1 :=
          evalPotMetaAux_fuel_irrel dag hwf k (g1 + 1) g1 (Nat.lt_trans hgate.1 hg) (by omega) (Nat.lt_succ_self _)
        have heq2 : evalPotMetaAux dag k g2 = evalPotMeta dag g2 :=
          evalPotMetaAux_fuel_irrel dag hwf k (g2 + 1) g2 (Nat.lt_trans hgate.2.1 hg) (by omega) (Nat.lt_succ_self _)
        have hmatch : (evalPotMetaAux dag k g1).tgtPot = (evalPotMetaAux dag k g2).srcPot := by
          rw [heq1, heq2]; exact hgate.2.2
        have hpb1 : PotBandOK (evalPotMetaAux dag k g1).srcPot (evalPotMetaAux dag k g2).srcPot
                              (evalPotDAGHomeoAux dag k g1) := by rw [← hmatch]; exact ih1.2.2.2.2
        dsimp only
        refine ⟨Int.le_trans ih1.1 (Int.le_max_left _ _), ?_, ?_, intBand_comp ih1.2.2.2.1 ih2.2.2.2.1,
                potBandOK_comp hpb1 ih2.2.2.2.2⟩
        · have := ih1.2.1; have := ih2.2.1; have := ih1.2.2.1; omega
        · have := ih1.2.2.1; have := ih2.2.2.1; omega
    | inv g1 =>
        rw [hEq] at hgate; dsimp only at hgate
        have ih1 := ih g1 (Nat.lt_trans hgate hg) (by omega)
        have hpos := intBand_pos_shift ih1.2.2.2.1 ih1.1
        dsimp only
        refine ⟨hpos, ?_, ?_, intBand_inv ih1.2.2.2.1 ih1.1, potBandOK_inv ih1.2.2.2.2⟩
        · have := ih1.2.1; have := ih1.2.2.1; omega
        · have := ih1.2.2.1; omega
    | bfBridge g1 =>
        rw [hEq] at hgate; dsimp only at hgate
        have ih1 := ih g1 (Nat.lt_trans hgate hg) (by omega)
        have hpos := intBand_pos_shift ih1.2.2.2.1 ih1.1
        have hm : max ((evalPotMetaAux dag k g1).R_bd + 1) (2 - (evalPotMetaAux dag k g1).Δ_bd) =
                  (evalPotMetaAux dag k g1).R_bd + 1 := Int.max_eq_left (by omega)
        dsimp only; rw [hm]
        refine ⟨by have := ih1.1; omega, by have := ih1.2.1; omega, by have := ih1.2.2.1; omega,
                intBand_bfBridge ih1.2.2.2.1 ih1.1, potBandOK_bfBridge ih1.2.2.2.2⟩
    | nbBridgeTrue g1 =>
        rw [hEq] at hgate; dsimp only at hgate
        have ih1 := ih g1 (Nat.lt_trans hgate hg) (by omega)
        have hm : max (2 : Int) ((evalPotMetaAux dag k g1).R_bd + 1) =
                  (evalPotMetaAux dag k g1).R_bd + 1 := Int.max_eq_right (by have := ih1.1; omega)
        dsimp only; rw [hm]
        refine ⟨by have := ih1.1; omega, by have := ih1.2.1; omega, by have := ih1.2.2.1; omega,
                intBand_nbBridgeTrue ih1.2.2.2.1 ih1.1, potBandOK_nbBridgeTrue ih1.2.2.2.2⟩
    | lnWeight gwb gw =>
        rw [hEq] at hgate; dsimp only at hgate
        have ihb := ih gwb (Nat.lt_trans hgate.1 hg) (by omega)
        have ihw := ih gw (Nat.lt_trans hgate.2.1 hg) (by omega)
        have heqb : evalPotMetaAux dag k gwb = evalPotMeta dag gwb :=
          evalPotMetaAux_fuel_irrel dag hwf k (gwb + 1) gwb (Nat.lt_trans hgate.1 hg) (by omega) (Nat.lt_succ_self _)
        have heqw : evalPotMetaAux dag k gw = evalPotMeta dag gw :=
          evalPotMetaAux_fuel_irrel dag hwf k (gw + 1) gw (Nat.lt_trans hgate.2.1 hg) (by omega) (Nat.lt_succ_self _)
        have hmatch : (evalPotMetaAux dag k gwb).tgtPot = (evalPotMetaAux dag k gw).tgtPot := by
          rw [heqb, heqw]; exact hgate.2.2
        have hpbb : PotBandOK (evalPotMetaAux dag k gwb).srcPot (evalPotMetaAux dag k gw).tgtPot
                              (evalPotDAGHomeoAux dag k gwb) := by rw [← hmatch]; exact ihb.2.2.2.2
        have hln_ib := intBand_lnWeight ihb.2.2.2.1 ihw.2.2.2.1 ihb.1 ihw.1
        dsimp only [BandDesc.lnWeight, BandDesc.comp, BandDesc.genx, BandDesc.lift, BandDesc.inv]
        have hR_eq : max (1 : Int) (max (evalPotMetaAux dag k gwb).R_bd
                       ((evalPotMetaAux dag k gw).R_bd + (evalPotMetaAux dag k gw).Δ_bd - (evalPotMetaAux dag k gwb).Δ_bd) + 1 - 1) =
                     max 1 (max (evalPotMetaAux dag k gwb).R_bd
                       ((evalPotMetaAux dag k gw).R_bd + (evalPotMetaAux dag k gw).Δ_bd - (evalPotMetaAux dag k gwb).Δ_bd)) := by omega
        have hD_eq : (1 : Int) + ((evalPotMetaAux dag k gwb).Δ_bd + -(evalPotMetaAux dag k gw).Δ_bd) =
                     1 + (evalPotMetaAux dag k gwb).Δ_bd - (evalPotMetaAux dag k gw).Δ_bd := by omega
        rw [hR_eq, hD_eq]
        refine ⟨Int.le_max_left _ _, ?_, ?_, hln_ib, potBandOK_lnWeight hpbb ihw.2.2.2.2⟩
        · have := ihb.2.1; have := ihw.2.1; have := ihb.2.2.1; have := ihw.2.2.1; omega
        · have := ihb.2.2.1; have := ihw.2.2.1; omega
    | pnQuery gwa gwe gwb =>
        rw [hEq] at hgate; dsimp only at hgate
        have iha := ih gwa (Nat.lt_trans hgate.1 hg) (by omega)
        have ihe := ih gwe (Nat.lt_trans hgate.2.1 hg) (by omega)
        have ihb := ih gwb (Nat.lt_trans hgate.2.2.1 hg) (by omega)
        have heqa : evalPotMetaAux dag k gwa = evalPotMeta dag gwa :=
          evalPotMetaAux_fuel_irrel dag hwf k (gwa + 1) gwa (Nat.lt_trans hgate.1 hg) (by omega) (Nat.lt_succ_self _)
        have heqe : evalPotMetaAux dag k gwe = evalPotMeta dag gwe :=
          evalPotMetaAux_fuel_irrel dag hwf k (gwe + 1) gwe (Nat.lt_trans hgate.2.1 hg) (by omega) (Nat.lt_succ_self _)
        have heqb : evalPotMetaAux dag k gwb = evalPotMeta dag gwb :=
          evalPotMetaAux_fuel_irrel dag hwf k (gwb + 1) gwb (Nat.lt_trans hgate.2.2.1 hg) (by omega) (Nat.lt_succ_self _)
        have hm1 : (evalPotMetaAux dag k gwa).tgtPot = (evalPotMetaAux dag k gwe).srcPot := by
          rw [heqa, heqe]; exact hgate.2.2.2.1
        have hm2 : (evalPotMetaAux dag k gwb).tgtPot = (evalPotMetaAux dag k gwe).tgtPot := by
          rw [heqb, heqe]; exact hgate.2.2.2.2
        have hpba : PotBandOK (evalPotMetaAux dag k gwa).srcPot (evalPotMetaAux dag k gwe).srcPot
                              (evalPotDAGHomeoAux dag k gwa) := by rw [← hm1]; exact iha.2.2.2.2
        have hpbb : PotBandOK (evalPotMetaAux dag k gwb).srcPot (evalPotMetaAux dag k gwe).tgtPot
                              (evalPotDAGHomeoAux dag k gwb) := by rw [← hm2]; exact ihb.2.2.2.2
        have hpn_ib := intBand_comp (intBand_comp iha.2.2.2.1 ihe.2.2.2.1) (intBand_inv ihb.2.2.2.1 ihb.1)
        dsimp only [BandDesc.pnQuery, BandDesc.comp, BandDesc.inv]
        refine ⟨Int.le_trans iha.1 (Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _)), ?_, ?_,
                hpn_ib, potBandOK_pnQuery hpba ihe.2.2.2.2 hpbb⟩
        · have := iha.2.1; have := ihe.2.1; have := ihb.2.1
          have := iha.2.2.1; have := ihe.2.2.1; have := ihb.2.2.1; omega
        · have := iha.2.2.1; have := ihe.2.2.1; have := ihb.2.2.1; omega

/-- Oracle query response recording exact output dyadic, operation count, and `O(1)` bypass flag. -/
structure OracleRes where
  out : Dyad
  ops : Nat
  usedOracle : Bool
  deriving DecidableEq, Repr

/-- **`O(1)` Potential High-Ray Wire Oracle (`evalPotHighRayOracle`)**:
    Whenever `x ≥ srcPot + 1`, returns `x + (tgtPot - srcPot)` in **`1` operation** without
    traversing the wire DAG; otherwise falls back to `evalPotDAGExact`! -/
def evalPotHighRayOracle (dag : Array PotGate) (tbl : Array PotMeta) (g : Nat) (x : Dyad) : OracleRes :=
  let m := tbl.getD g ⟨0, 0, 1, 0, 0⟩
  if Dyad.leb (Dyad.ofInt ((m.srcPot : Int) + 1)) x then
    ⟨Dyad.addInt x ((m.tgtPot : Int) - (m.srcPot : Int)), 1, true⟩
  else
    ⟨evalPotDAGExact dag g x, m.height + 1, false⟩

/-- **Tight `BandDesc` `O(1)` High-Ray Wire Oracle (`evalTightBandOracle`)**:
    Whenever `x ≥ R_bd` (where `R_bd ≤ srcPot + 1`), returns `x + Δ_bd` in **`1` operation**! -/
def evalTightBandOracle (dag : Array PotGate) (tbl : Array PotMeta) (g : Nat) (x : Dyad) : OracleRes :=
  let m := tbl.getD g ⟨0, 0, 1, 0, 0⟩
  if Dyad.leb (Dyad.ofInt m.R_bd) x then
    ⟨Dyad.addInt x m.Δ_bd, 1, true⟩
  else
    ⟨evalPotDAGExact dag g x, m.height + 1, false⟩

/-- Soundness certificate for a precomputed `PotMeta` table attached to a `PotWireDAG`. -/
def PotMetaTableSound (dag : Array PotGate) (tbl : Array PotMeta) : Prop :=
  tbl.size = dag.size ∧
  ∀ g, g < dag.size →
    let m := tbl.getD g ⟨0, 0, 1, 0, 0⟩
    1 ≤ m.R_bd ∧
    m.R_bd ≤ (m.srcPot : Int) + 1 ∧
    m.Δ_bd = (m.tgtPot : Int) - (m.srcPot : Int) ∧
    IntBand m.R_bd m.Δ_bd (evalPotDAGHomeo dag g) ∧
    PotBandOK m.srcPot m.tgtPot (evalPotDAGHomeo dag g)

/-- **HEADLINE THEOREM 1 (`theorem_o1_potential_highray_oracle_sound`)**:
    1. **Universal Live-Wire `O(1)` Oracle on ALL Reachable `BF`/`NB` `OpNet` States**:
       On ANY reachable state `s` of ANY closed term `t`, for EVERY live wire `e ∈ s.edges` and
       EVERY `x > 0` with `x ≥ e.src + 1` (in particular `x ≥ lamDepth t + 1`),
       `e.w(x) = x + (e.tgt - e.src)` identically!
    2. **Executable `evalPotHighRayOracle` Exactness & `O(1)` Guarantee**:
       For EVERY sound `PotWireDAG` metadata table `tbl`, gate `g < dag.size`, and `x > 0`:
       `evalPotHighRayOracle` agrees bit-for-bit with `evalPotDAGExact`, AND returns in `ops = 1`
       (`usedOracle = true`) whenever `x ≥ m.srcPot + 1`!
    3. **Executable `evalTightBandOracle` Exactness & Strict Subsumption**:
       `evalTightBandOracle` agrees bit-for-bit with `evalPotDAGExact`, returns in `ops = 1`
       whenever `x ≥ m.R_bd`, AND hits `O(1)` on EVERY query where `evalPotHighRayOracle` hits `O(1)`! -/
theorem theorem_o1_potential_highray_oracle_sound :
    -- (1) Universal `O(1)` High-Ray Identity on ALL Reachable `BF`/`NB` `OpNet` States
    (∀ (mode : OpMode) (t : DBTerm) (u : Nat) (s : OpNetState),
      isClosed t → OpReach mode (lamDepth t) (compileOpNet t) s u →
      ∀ e, e ∈ s.edges → ∀ x : Dyad, Dyad.Lt Dyad.zero x →
        (Dyad.Le (Dyad.ofInt ((e.src : Int) + 1)) x →
          Dyad.Eqv (e.w.fwd x) (Dyad.addInt x ((e.tgt : Int) - (e.src : Int)))) ∧
        (Dyad.Le (Dyad.ofInt ((lamDepth t : Int) + 1)) x →
          Dyad.Eqv (e.w.fwd x) (Dyad.addInt x ((e.tgt : Int) - (e.src : Int))))) ∧
    -- (2) Executable `evalPotHighRayOracle` Bit-for-Bit Soundness & `ops = 1` Bypass
    (∀ (dag : Array PotGate) (tbl : Array PotMeta),
      PotMetaTableSound dag tbl →
      ∀ g, g < dag.size → ∀ x : Dyad, Dyad.Lt Dyad.zero x →
        let m := tbl.getD g ⟨0, 0, 1, 0, 0⟩
        let r := evalPotHighRayOracle dag tbl g x
        Dyad.Eqv r.out (evalPotDAGExact dag g x) ∧
        (Dyad.Le (Dyad.ofInt ((m.srcPot : Int) + 1)) x → r.ops = 1 ∧ r.usedOracle = true)) ∧
    -- (3) Executable `evalTightBandOracle` Bit-for-Bit Soundness & Strict Subsumption
    (∀ (dag : Array PotGate) (tbl : Array PotMeta),
      PotMetaTableSound dag tbl →
      ∀ g, g < dag.size → ∀ x : Dyad, Dyad.Lt Dyad.zero x →
        let m := tbl.getD g ⟨0, 0, 1, 0, 0⟩
        let r := evalTightBandOracle dag tbl g x
        Dyad.Eqv r.out (evalPotDAGExact dag g x) ∧
        (Dyad.Le (Dyad.ofInt m.R_bd) x → r.ops = 1 ∧ r.usedOracle = true) ∧
        (Dyad.Le (Dyad.ofInt ((m.srcPot : Int) + 1)) x → r.ops = 1 ∧ r.usedOracle = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro mode t u s hc hr e he x hx
    have hew := (opReach_preserves_opNetWF hc hr).1 e he
    refine ⟨fun hge => hew.2.2.2 x hx hge, fun hge => hew.2.2.2 x hx ?_⟩
    exact Dyad.le_trans ((Dyad.ofInt_le_iff _ _).mpr (by have := hew.1; omega)) hge
  · intro dag tbl hsound g hg x hx
    have hm := hsound.2 g hg
    have heqExact : evalPotDAGExact dag g x = (evalPotDAGHomeo dag g).fwd x :=
      (evalPotDAGPairAux_eq_homeo dag (g + 1) g).1 x
    dsimp only [evalPotHighRayOracle]
    match hle : Dyad.leb (Dyad.ofInt (((tbl.getD g ⟨0, 0, 1, 0, 0⟩).srcPot : Int) + 1)) x with
    | true =>
        have hRx := Dyad.leb_true_iff.mp hle
        rw [heqExact]
        exact ⟨Dyad.eqv_symm (hm.2.2.2.2.2 x hx hRx), fun _ => ⟨rfl, rfl⟩⟩
    | false =>
        have hlt := Dyad.leb_false_iff.mp hle
        exact ⟨Dyad.eqv_refl _, fun hRx => False.elim (Dyad.not_le_of_lt hlt hRx)⟩
  · intro dag tbl hsound g hg x hx
    have hm := hsound.2 g hg
    have heqExact : evalPotDAGExact dag g x = (evalPotDAGHomeo dag g).fwd x :=
      (evalPotDAGPairAux_eq_homeo dag (g + 1) g).1 x
    dsimp only [evalTightBandOracle]
    match hle : Dyad.leb (Dyad.ofInt (tbl.getD g ⟨0, 0, 1, 0, 0⟩).R_bd) x with
    | true =>
        have hRx := Dyad.leb_true_iff.mp hle
        rw [heqExact]
        exact ⟨Dyad.eqv_symm (hm.2.2.2.1.2 x hx hRx), fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
    | false =>
        have hlt := Dyad.leb_false_iff.mp hle
        refine ⟨Dyad.eqv_refl _, fun hRx => False.elim (Dyad.not_le_of_lt hlt hRx), fun hPot => ?_⟩
        have hRle : Dyad.Le (Dyad.ofInt (tbl.getD g ⟨0, 0, 1, 0, 0⟩).R_bd)
                            (Dyad.ofInt (((tbl.getD g ⟨0, 0, 1, 0, 0⟩).srcPot : Int) + 1)) :=
          (Dyad.ofInt_le_iff _ _).mpr hm.2.1
        exact False.elim (Dyad.not_le_of_lt hlt (Dyad.le_trans hRle hPot))

-- =============================================================================
-- SECTION 6: Universal `PN` Query Compact-Window Theorem & Exact `Δ(g_w)` Dichotomy
--            (`theorem_pn_query_word_universal_compact_window`)
-- =============================================================================

/-- Concrete 9-node closed UTLC cross-depth `COMM` witness:
    `diffDepthTerm = (λx. x x) (λa. λb. b b)` (`d_max = 2`).
    Here `x` has binding depth `φ_src = 1`, while `b` has binding depth `φ_src = 2`,
    producing a live `PN` `COMM` query word with `Δ(g_w) = 2 - 1 = +1 ≠ 0`! -/
def diffDepthTerm : DBTerm :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.lam (.app (.var 0) (.var 0))))

theorem diffDepthTerm_closed_and_depth2 :
    isClosed diffDepthTerm ∧ lamDepth diffDepthTerm = 2 ∧ astSize diffDepthTerm = 10 := by
  refine ⟨?_, rfl, rfl⟩
  simp [isClosed, diffDepthTerm, ClosedAt]

/-- Explicit `PN` query word witnessing cross-depth `COMM` (`φ_src(P) = 1`, `φ_src(N) = 2`):
    `wa = id` (`1 -> 1`), `we = raise0 1` (`1 -> 2`), `wb = id` (`2 -> 2`) ⇒ `g_w = raise0 1`,
    with `IntBand 2 1 g_w` and `∀ R, ¬ IntBand R 0 g_w`! -/
def crossDepthPNQuery : DyadHomeo :=
  DyadHomeo.pnQuery DyadHomeo.id (DyadHomeo.raise0 1) DyadHomeo.id

theorem theorem_cross_depth_comm_nonzero_delta_counterexample :
    isClosed diffDepthTerm ∧
    lamDepth diffDepthTerm = 2 ∧
    PotBandOK 1 2 crossDepthPNQuery ∧
    IntBand 2 1 crossDepthPNQuery ∧
    (∀ R : Int, ¬ IntBand R 0 crossDepthPNQuery) := by
  have hpot : PotBandOK 1 2 crossDepthPNQuery :=
    potBandOK_pnQuery (potBandOK_id 1) (potBandOK_raise0 1 1) (potBandOK_id 2)
  refine ⟨diffDepthTerm_closed_and_depth2.1, diffDepthTerm_closed_and_depth2.2.1, hpot, hpot, ?_⟩
  intro R hzero
  have hcontra := bandSupported_unique_delta hpot hzero
  omega

/-- **HEADLINE THEOREM 2 (`theorem_pn_query_word_universal_compact_window`)**:
    For EVERY closed de Bruijn term `t`, EVERY mode `mode ∈ {bf, nb}`, EVERY step count `u : Nat`,
    EVERY reachable state `s`, and EVERY live `PN` collision `(fa, mid, fb)`
    (`fa, fb ∈ s.fanWeights`, `mid ∈ s.edges`, `fa.tgt = mid.src`, `fb.tgt = mid.tgt`),
    letting `g_w := pnQuery fa.w mid.w fb.w`:
    1. **Exact Potential-Band Law**: `PotBandOK fa.src fb.src g_w` with `1 ≤ fa.src, fb.src ≤ lamDepth t`,
    2. **Sharp Universal Compact-Window Bound**:
       `IntBand (fa.src + 1) (fb.src - fa.src) g_w`,
       `IntBand (lamDepth t + 1) (fb.src - fa.src) g_w` (STRICTLY sharper than `lamDepth t + 2`!),
       AND `-(lamDepth t - 1 : Int) ≤ fb.src - fa.src ≤ (lamDepth t - 1 : Int)`!
    3. **Universal Fan-Coordinate Ceiling (Strict Window-Trap)**:
       `0 < fa.w(1) < fa.tgt + 1 ≤ lamDepth t + 1`,
       `0 < fb.w(1) < fb.tgt + 1 ≤ lamDepth t + 1`,
       `0 < mid.w(fa.w(1)) < fb.tgt + 1 ≤ lamDepth t + 1`,
       `0 < g_w(1) < fb.src + 1 ≤ lamDepth t + 1`!
    4. **Exact `Δ(g_w) = 0` Dichotomy**:
       - Whenever `fa.originId = fb.originId` (ALL `ANN`s!) OR `fa.src = fb.src` (ALL same-depth `PN`s!),
         `Δ(g_w) = 0` AND `IntBand (lamDepth t + 1) 0 g_w` (pure identity on `[lamDepth t + 1, ∞)`!),
       - Conversely, cross-depth `COMM` pairs CAN have `Δ(g_w) ≠ 0` (`diffDepthTerm`, `Δ = +1`)! -/
theorem theorem_pn_query_word_universal_compact_window
    (mode : OpMode) (t : DBTerm) (u : Nat) (s : OpNetState)
    (hc : isClosed t) (hr : OpReach mode (lamDepth t) (compileOpNet t) s u)
    (fa fb : FanEdge) (mid : PotEdge)
    (hfa : fa ∈ s.fanWeights) (hfb : fb ∈ s.fanWeights) (hmid : mid ∈ s.edges)
    (hm1 : fa.tgt = mid.src) (hm2 : fb.tgt = mid.tgt) :
    let g_w := DyadHomeo.pnQuery fa.w mid.w fb.w
    let d := lamDepth t
    1 ≤ fa.src ∧ fa.src ≤ d ∧ 1 ≤ fb.src ∧ fb.src ≤ d ∧
    PotBandOK fa.src fb.src g_w ∧
    IntBand ((d : Int) + 1) ((fb.src : Int) - (fa.src : Int)) g_w ∧
    IntBand ((d : Int) + 2) ((fb.src : Int) - (fa.src : Int)) g_w ∧
    -(((d : Int) - 1)) ≤ (fb.src : Int) - (fa.src : Int) ∧
    (fb.src : Int) - (fa.src : Int) ≤ (d : Int) - 1 ∧
    (Dyad.Lt Dyad.zero (fa.w.fwd Dyad.one) ∧ Dyad.Lt (fa.w.fwd Dyad.one) (Dyad.ofInt ((fa.tgt : Int) + 1))) ∧
    (Dyad.Lt Dyad.zero (fb.w.fwd Dyad.one) ∧ Dyad.Lt (fb.w.fwd Dyad.one) (Dyad.ofInt ((fb.tgt : Int) + 1))) ∧
    (Dyad.Lt Dyad.zero (mid.w.fwd (fa.w.fwd Dyad.one)) ∧
     Dyad.Lt (mid.w.fwd (fa.w.fwd Dyad.one)) (Dyad.ofInt ((fb.tgt : Int) + 1))) ∧
    (Dyad.Lt Dyad.zero (g_w.fwd Dyad.one) ∧ Dyad.Lt (g_w.fwd Dyad.one) (Dyad.ofInt ((fb.src : Int) + 1))) ∧
    ((fa.originId = fb.originId ∨ fa.src = fb.src) →
      (fb.src : Int) - (fa.src : Int) = 0 ∧ IntBand ((d : Int) + 1) 0 g_w) := by
  have hwf := opReach_preserves_opNetWF hc hr
  have hfawf := hwf.2.1 fa hfa
  have hfbwf := hwf.2.1 fb hfb
  have hmidwf := hwf.1 mid hmid
  have hapb : PotBandOK fa.src mid.src fa.w := by rw [← hm1]; exact hfawf.2.2.2
  have hbpb : PotBandOK fb.src mid.tgt fb.w := by rw [← hm2]; exact hfbwf.2.2.2
  have hgw : PotBandOK fa.src fb.src (DyadHomeo.pnQuery fa.w mid.w fb.w) :=
    potBandOK_pnQuery hapb hmidwf.2.2 hbpb
  have hgw_d1 : IntBand ((lamDepth t : Int) + 1) ((fb.src : Int) - (fa.src : Int))
                        (DyadHomeo.pnQuery fa.w mid.w fb.w) :=
    intBand_mono (by have := hfawf.2.1; omega) hgw
  have hgw_d2 : IntBand ((lamDepth t : Int) + 2) ((fb.src : Int) - (fa.src : Int))
                        (DyadHomeo.pnQuery fa.w mid.w fb.w) :=
    intBand_mono (by omega) hgw_d1
  have hfa1 := (theorem_potBandOK_window_highray_partition hfawf.2.2.2).2.2.2.2 hfawf.1
  have hfb1 := (theorem_potBandOK_window_highray_partition hfbwf.2.2.2).2.2.2.2 hfbwf.1
  have hfa1_mid : Dyad.Lt (fa.w.fwd Dyad.one) (Dyad.ofInt ((mid.src : Int) + 1)) := by
    rw [← hm1]; exact hfa1.2
  have hmid_fa := (theorem_potBandOK_window_highray_partition hmidwf.2.2).2.2.1 (fa.w.fwd Dyad.one) hfa1.1 hfa1_mid
  have hmid_fa' : Dyad.Lt (mid.w.fwd (fa.w.fwd Dyad.one)) (Dyad.ofInt ((fb.tgt : Int) + 1)) := by
    rw [hm2]; exact hmid_fa.2
  have hgw1 := (theorem_potBandOK_window_highray_partition hgw).2.2.2.2 hfawf.1
  refine ⟨hfawf.1, hfawf.2.1, hfbwf.1, hfbwf.2.1, hgw, hgw_d1, hgw_d2,
          by have := hfawf.1; have := hfawf.2.1; have := hfbwf.1; have := hfbwf.2.1; omega,
          by have := hfawf.1; have := hfawf.2.1; have := hfbwf.1; have := hfbwf.2.1; omega,
          hfa1, hfb1, ⟨hmid_fa.1, hmid_fa'⟩, hgw1, ?_⟩
  intro hor
  have hsame : fa.src = fb.src := by
    rcases hor with hoid | hs
    · exact hwf.2.2.1 fa fb hfa hfb hoid
    · exact hs
  have hdel0 : (fb.src : Int) - (fa.src : Int) = 0 := by omega
  refine ⟨hdel0, ?_⟩
  rw [hdel0] at hgw_d1
  exact hgw_d1

-- =============================================================================
-- SECTION 7: Complete `d_max(t) ≤ 1` Closed-UTLC Collapse
--            Part A: Direct Potential-Band Collapse (`R ≤ 1` / `R ≤ 2`, `Δ = 0`)
--            Part B: Exact 3-Piece `Ψ(n)` Coboundary, `BF == NB`, & `O(1)` `DetPolyRAM`
--            (`theorem_depth1_closed_utlc_complete_band_collapse`)
-- =============================================================================

namespace Dyad

theorem addOne_invPow2 (n : Nat) : Eqv (addOne (invPow2 n)) (onePlusInvPow2 n) := by
  unfold Eqv addOne invPow2 onePlusInvPow2; dsimp only
  rw [Int.add_comm 1 (2 ^ n : Int)]

theorem subOne_onePlusInvPow2 (n : Nat) : Eqv (subOne (onePlusInvPow2 n)) (invPow2 n) := by
  unfold Eqv subOne onePlusInvPow2 invPow2; dsimp only; omega

theorem onePlusInvPow2_succ_lt (n : Nat) : Lt (onePlusInvPow2 (n + 1)) (onePlusInvPow2 n) := by
  have h1 := addInt_lt_addInt_iff (invPow2 (n + 1)) (invPow2 n) 1 |>.mpr (invPow2_succ_lt n)
  have he1 : Eqv (addInt (invPow2 (n + 1)) 1) (onePlusInvPow2 (n + 1)) :=
    eqv_trans (addInt_one_eqv_addOne _) (addOne_invPow2 (n + 1))
  have he2 : Eqv (addInt (invPow2 n) 1) (onePlusInvPow2 n) :=
    eqv_trans (addInt_one_eqv_addOne _) (addOne_invPow2 n)
  exact (lt_congr he1 he2).mp h1

theorem mulPow2_succ_divPow2_succ2 (n : Nat) (x : Dyad) :
    Eqv (mulPow2 (n + 1) (divPow2 (n + 2) x)) (half x) := by
  unfold Eqv mulPow2 divPow2 half; dsimp only
  simp only [pow2_add_int, Int.pow_succ]
  let p : Int := (2 ^ n : Int)
  let q : Int := (2 ^ x.exp : Int)
  change p * 2 * x.num * (q * 2) = x.num * (q * (p * 2 * 2))
  rw [Int.mul_comm (p * 2) x.num, Int.mul_assoc x.num,
      Int.mul_comm (p * 2) (q * 2), Int.mul_assoc q 2 (p * 2), Int.mul_comm 2 (p * 2)]

theorem half_addOne_mulPow2_subOne_eqv (n : Nat) (x : Dyad) :
    Eqv (half (addOne (mulPow2 (n + 1) (subOne x))))
        (mulPow2 (n + 1) (half (sub x (oneMinusInvPow2 (n + 1))))) := by
  unfold Eqv half addOne mulPow2 subOne sub oneMinusInvPow2; dsimp only
  simp only [pow2_add_int, Int.pow_succ]
  let p : Int := (2 ^ n : Int)
  let q : Int := (2 ^ x.exp : Int)
  change (p * 2 * (x.num - q) + q) * (q * (p * 2) * 2) =
         p * 2 * (x.num * (p * 2) - (p * 2 - 1) * q) * (q * 2)
  have hL : (p * 2 * (x.num - q) + q) * (q * (p * 2) * 2) =
            (p * 2 * x.num - p * 2 * q + q) * (p * 2) * (q * 2) := by
    rw [Int.mul_sub, Int.mul_assoc (p * 2 * x.num - p * 2 * q + q),
        Int.mul_comm (p * 2) (q * 2), Int.mul_assoc q (p * 2) 2,
        Int.mul_comm (p * 2) 2, ← Int.mul_assoc q 2 (p * 2)]
  have hR : p * 2 * (x.num * (p * 2) - (p * 2 - 1) * q) =
            (p * 2 * x.num - p * 2 * q + q) * (p * 2) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_comm (p * 2) (x.num * (p * 2) - (p * 2 * q - q)),
        Int.mul_comm x.num (p * 2)]
    have hsub : p * 2 * x.num - (p * 2 * q - q) = p * 2 * x.num - p * 2 * q + q := by omega
    rw [hsub]
  rw [hL, hR]

theorem oneMinusInvPow2_zero : Eqv (oneMinusInvPow2 0) zero := by decide

theorem add_zero_right (a : Dyad) : Eqv (add a zero) a := by
  unfold Eqv add zero; dsimp only; simp

end Dyad

/-- Exact 3-piece depth-1 generator `Ψ(n + 1)` (`n : Nat`, `psi 0 ≃ genx`):
    - `(0, 2^{-(n+1)}]`: `2^{n+1} · x`
    - `(2^{-(n+1)}, 2^{-n}]`: `2 · x + (1 - 2^{-n})`
    - `(2^{-n}, ∞)`: `x + 1`. -/
def psiFwd (n : Nat) (x : Dyad) : Dyad :=
  if Dyad.leb x (Dyad.invPow2 (n + 1)) then
    Dyad.mulPow2 (n + 1) x
  else if Dyad.leb x (Dyad.invPow2 n) then
    Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)
  else
    Dyad.addOne x

/-- Exact inverse `Ψ(n + 1)⁻¹`:
    - `(0, 1]`: `y / 2^{n+1}`
    - `(1, 1 + 2^{-n}]`: `(y - (1 - 2^{-n})) / 2`
    - `(1 + 2^{-n}, ∞)`: `y - 1`. -/
def psiInv (n : Nat) (y : Dyad) : Dyad :=
  if Dyad.leb y Dyad.one then
    Dyad.divPow2 (n + 1) y
  else if Dyad.leb y (Dyad.onePlusInvPow2 n) then
    Dyad.half (Dyad.sub y (Dyad.oneMinusInvPow2 n))
  else
    Dyad.subOne y

theorem psiFwd_congr (n : Nat) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (psiFwd n x) (psiFwd n y) := by
  unfold psiFwd
  match hx1 : Dyad.leb x (Dyad.invPow2 (n + 1)), hy1 : Dyad.leb y (Dyad.invPow2 (n + 1)) with
  | true, true => exact Dyad.mulPow2_congr (n + 1) h
  | true, false =>
      have h1 := (Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx1)
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy1) h1)
  | false, true =>
      have h2 := (Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy1)
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx1) h2)
  | false, false =>
      simp only [ite_false, Bool.false_eq_true]
      match hx2 : Dyad.leb x (Dyad.invPow2 n), hy2 : Dyad.leb y (Dyad.invPow2 n) with
      | true, true => exact Dyad.add_congr (Dyad.dbl_congr h) (Dyad.eqv_refl _)
      | false, false => exact Dyad.addOne_congr h
      | true, false =>
          have h1 := (Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx2)
          exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy2) h1)
      | false, true =>
          have h2 := (Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy2)
          exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx2) h2)

theorem psiInv_congr (n : Nat) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (psiInv n x) (psiInv n y) := by
  unfold psiInv
  match hx1 : Dyad.leb x Dyad.one, hy1 : Dyad.leb y Dyad.one with
  | true, true => exact Dyad.divPow2_congr (n + 1) h
  | true, false =>
      have h1 := (Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx1)
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy1) h1)
  | false, true =>
      have h2 := (Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy1)
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx1) h2)
  | false, false =>
      simp only [ite_false, Bool.false_eq_true]
      match hx2 : Dyad.leb x (Dyad.onePlusInvPow2 n), hy2 : Dyad.leb y (Dyad.onePlusInvPow2 n) with
      | true, true => exact Dyad.half_congr (Dyad.sub_congr h (Dyad.eqv_refl _))
      | false, false => exact Dyad.subOne_congr h
      | true, false =>
          have h1 := (Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx2)
          exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy2) h1)
      | false, true =>
          have h2 := (Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy2)
          exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx2) h2)

theorem psiFwd_psiInv (n : Nat) (y : Dyad) : Dyad.Eqv (psiFwd n (psiInv n y)) y := by
  unfold psiFwd psiInv
  match hy1 : Dyad.leb y Dyad.one with
  | true =>
      simp only [ite_true]
      have hle : Dyad.Le (Dyad.divPow2 (n + 1) y) (Dyad.invPow2 (n + 1)) :=
        (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.divPow2_one (n + 1))).mp
          ((Dyad.divPow2_le_divPow2_iff (n + 1) y Dyad.one).mpr (Dyad.leb_true_iff.mp hy1))
      rw [Dyad.leb_true_iff.mpr hle]; simp only [ite_true]
      exact Dyad.mulPow2_divPow2 (n + 1) y
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hgt1 := Dyad.leb_false_iff.mp hy1
      match hy2 : Dyad.leb y (Dyad.onePlusInvPow2 n) with
      | true =>
          simp only [ite_true]
          have hle2 := Dyad.leb_true_iff.mp hy2
          let z := Dyad.half (Dyad.sub y (Dyad.oneMinusInvPow2 n))
          have hz_gt : Dyad.Lt (Dyad.invPow2 (n + 1)) z := by
            rw [← Dyad.dbl_lt_dbl_iff]
            have h1 : Dyad.Eqv (Dyad.dbl z) (Dyad.sub y (Dyad.oneMinusInvPow2 n)) := Dyad.dbl_half _
            refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp ?_
            rw [← Dyad.add_lt_iff]
            exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.add_dbl_invPow2_succ_oneMinus n)) (Dyad.eqv_refl _)).mp hgt1
          have hz_le : Dyad.Le z (Dyad.invPow2 n) := by
            rw [← Dyad.dbl_le_dbl_iff]
            have h1 : Dyad.Eqv (Dyad.dbl z) (Dyad.sub y (Dyad.oneMinusInvPow2 n)) := Dyad.dbl_half _
            refine (Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp ?_
            rw [← Dyad.le_add_iff]
            exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.add_dbl_invPow2_oneMinus n))).mp hle2
          rw [Dyad.leb_false_iff.mpr hz_gt, Dyad.leb_true_iff.mpr hz_le]
          simp only [ite_false, Bool.false_eq_true, ite_true]
          exact Dyad.eqv_trans (Dyad.add_congr (Dyad.dbl_half _) (Dyad.eqv_refl _)) (Dyad.sub_add_cancel y _)
      | false =>
          simp only [ite_false, Bool.false_eq_true]
          have hgt2 := Dyad.leb_false_iff.mp hy2
          have hsub_gt : Dyad.Lt (Dyad.invPow2 n) (Dyad.subOne y) := by
            have h1 := (Dyad.addInt_lt_addInt_iff _ _ (-1)).mpr hgt2
            have he1 : Dyad.Eqv (Dyad.addInt (Dyad.onePlusInvPow2 n) (-1)) (Dyad.invPow2 n) :=
              Dyad.eqv_trans (Dyad.addInt_negOne_eqv_subOne _) (Dyad.subOne_onePlusInvPow2 n)
            exact (Dyad.lt_congr he1 (Dyad.addInt_negOne_eqv_subOne y)).mp h1
          have hsub_gt1 : Dyad.Lt (Dyad.invPow2 (n + 1)) (Dyad.subOne y) :=
            Dyad.lt_trans (Dyad.invPow2_succ_lt n) hsub_gt
          rw [Dyad.leb_false_iff.mpr hsub_gt1, Dyad.leb_false_iff.mpr hsub_gt]
          simp only [ite_false, Bool.false_eq_true]
          exact Dyad.addOne_subOne y

theorem psiInv_psiFwd (n : Nat) (x : Dyad) : Dyad.Eqv (psiInv n (psiFwd n x)) x := by
  unfold psiFwd psiInv
  match hx1 : Dyad.leb x (Dyad.invPow2 (n + 1)) with
  | true =>
      simp only [ite_true]
      have hle1 : Dyad.Le (Dyad.mulPow2 (n + 1) x) Dyad.one :=
        (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.mulPow2_invPow2 (n + 1))).mp
          ((Dyad.mulPow2_le_mulPow2_iff (n + 1) x _).mpr (Dyad.leb_true_iff.mp hx1))
      rw [Dyad.leb_true_iff.mpr hle1]; simp only [ite_true]
      exact Dyad.divPow2_mulPow2 (n + 1) x
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hgt1 := Dyad.leb_false_iff.mp hx1
      match hx2 : Dyad.leb x (Dyad.invPow2 n) with
      | true =>
          simp only [ite_true]
          have hle2 := Dyad.leb_true_iff.mp hx2
          let y := Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)
          have hy_gt1 : Dyad.Lt Dyad.one y := by
            have h1 := (Dyad.add_lt_add_right_iff _ _ (Dyad.oneMinusInvPow2 n)).mpr ((Dyad.dbl_lt_dbl_iff _ _).mpr hgt1)
            exact (Dyad.lt_congr (Dyad.add_dbl_invPow2_succ_oneMinus n) (Dyad.eqv_refl _)).mp h1
          have hy_le2 : Dyad.Le y (Dyad.onePlusInvPow2 n) := by
            have h1 := (Dyad.add_le_add_right_iff _ _ (Dyad.oneMinusInvPow2 n)).mpr ((Dyad.dbl_le_dbl_iff _ _).mpr hle2)
            exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.add_dbl_invPow2_oneMinus n)).mp h1
          rw [Dyad.leb_false_iff.mpr hy_gt1, Dyad.leb_true_iff.mpr hy_le2]
          simp only [ite_false, Bool.false_eq_true, ite_true]
          exact Dyad.eqv_trans (Dyad.half_congr (Dyad.add_sub_cancel (Dyad.dbl x) _)) (Dyad.half_dbl x)
      | false =>
          simp only [ite_false, Bool.false_eq_true]
          have hgt2 := Dyad.leb_false_iff.mp hx2
          have hadd_gt2 : Dyad.Lt (Dyad.onePlusInvPow2 n) (Dyad.addOne x) := by
            have h1 := (Dyad.addInt_lt_addInt_iff _ _ 1).mpr hgt2
            have he1 : Dyad.Eqv (Dyad.addInt (Dyad.invPow2 n) 1) (Dyad.onePlusInvPow2 n) :=
              Dyad.eqv_trans (Dyad.addInt_one_eqv_addOne _) (Dyad.addOne_invPow2 n)
            exact (Dyad.lt_congr he1 (Dyad.addInt_one_eqv_addOne x)).mp h1
          have hadd_gt1 : Dyad.Lt Dyad.one (Dyad.addOne x) :=
            Dyad.lt_trans (Dyad.one_lt_onePlusInvPow2 n) hadd_gt2
          rw [Dyad.leb_false_iff.mpr hadd_gt1, Dyad.leb_false_iff.mpr hadd_gt2]
          simp only [ite_false, Bool.false_eq_true]
          exact Dyad.subOne_addOne x

theorem psiFwd_mono (n : Nat) {x y : Dyad} (h : Dyad.Lt x y) :
    Dyad.Lt (psiFwd n x) (psiFwd n y) := by
  unfold psiFwd
  match hx1 : Dyad.leb x (Dyad.invPow2 (n + 1)), hy1 : Dyad.leb y (Dyad.invPow2 (n + 1)) with
  | true, true => exact (Dyad.mulPow2_lt_mulPow2_iff (n + 1) x y).mpr h
  | false, true =>
      exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx1) h) (Dyad.leb_true_iff.mp hy1))
  | true, false =>
      simp only [ite_true, ite_false, Bool.false_eq_true]
      have hx_le1 : Dyad.Le (Dyad.mulPow2 (n + 1) x) Dyad.one :=
        (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.mulPow2_invPow2 (n + 1))).mp
          ((Dyad.mulPow2_le_mulPow2_iff (n + 1) x _).mpr (Dyad.leb_true_iff.mp hx1))
      have hy_gt := Dyad.leb_false_iff.mp hy1
      match hy2 : Dyad.leb y (Dyad.invPow2 n) with
      | true =>
          simp only [ite_true]
          have hy_gt1 : Dyad.Lt Dyad.one (Dyad.add (Dyad.dbl y) (Dyad.oneMinusInvPow2 n)) :=
            (Dyad.lt_congr (Dyad.add_dbl_invPow2_succ_oneMinus n) (Dyad.eqv_refl _)).mp
              ((Dyad.add_lt_add_right_iff _ _ _).mpr ((Dyad.dbl_lt_dbl_iff _ _).mpr hy_gt))
          exact Dyad.lt_of_le_of_lt hx_le1 hy_gt1
      | false =>
          simp only [ite_false, Bool.false_eq_true]
          have hy_pos : Dyad.Lt Dyad.zero y := Dyad.lt_trans (Dyad.invPow2_pos (n + 1)) hy_gt
          have h1lt : Dyad.Lt Dyad.one (Dyad.addOne y) := by
            have he : Dyad.Eqv (Dyad.addInt Dyad.zero 1) Dyad.one := by decide
            exact (Dyad.lt_congr he (Dyad.addInt_one_eqv_addOne y)).mp ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr hy_pos)
          exact Dyad.lt_of_le_of_lt hx_le1 h1lt
  | false, false =>
      simp only [ite_false, Bool.false_eq_true]
      match hx2 : Dyad.leb x (Dyad.invPow2 n), hy2 : Dyad.leb y (Dyad.invPow2 n) with
      | true, true =>
          exact (Dyad.add_lt_add_right_iff _ _ _).mpr ((Dyad.dbl_lt_dbl_iff x y).mpr h)
      | false, false =>
          exact (Dyad.lt_congr (Dyad.addInt_one_eqv_addOne x) (Dyad.addInt_one_eqv_addOne y)).mp
            ((Dyad.addInt_lt_addInt_iff x y 1).mpr h)
      | false, true =>
          exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx2) h) (Dyad.leb_true_iff.mp hy2))
      | true, false =>
          have hx_le : Dyad.Le (Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)) (Dyad.onePlusInvPow2 n) :=
            (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.add_dbl_invPow2_oneMinus n)).mp
              ((Dyad.add_le_add_right_iff _ _ _).mpr ((Dyad.dbl_le_dbl_iff _ _).mpr (Dyad.leb_true_iff.mp hx2)))
          have hy_gt : Dyad.Lt (Dyad.onePlusInvPow2 n) (Dyad.addOne y) := by
            have h1 := (Dyad.addInt_lt_addInt_iff _ _ 1).mpr (Dyad.leb_false_iff.mp hy2)
            have he : Dyad.Eqv (Dyad.addInt (Dyad.invPow2 n) 1) (Dyad.onePlusInvPow2 n) :=
              Dyad.eqv_trans (Dyad.addInt_one_eqv_addOne _) (Dyad.addOne_invPow2 n)
            exact (Dyad.lt_congr he (Dyad.addInt_one_eqv_addOne y)).mp h1
          exact Dyad.lt_of_le_of_lt hx_le hy_gt

theorem psiFwd_pos (n : Nat) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) :
    Dyad.Lt Dyad.zero (psiFwd n x) := by
  unfold psiFwd
  match hx1 : Dyad.leb x (Dyad.invPow2 (n + 1)) with
  | true => exact Dyad.mulPow2_pos (n + 1) hx
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      match hx2 : Dyad.leb x (Dyad.invPow2 n) with
      | true =>
          have h1 : Dyad.Lt Dyad.one (Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)) :=
            (Dyad.lt_congr (Dyad.add_dbl_invPow2_succ_oneMinus n) (Dyad.eqv_refl _)).mp
              ((Dyad.add_lt_add_right_iff _ _ _).mpr ((Dyad.dbl_lt_dbl_iff _ _).mpr (Dyad.leb_false_iff.mp hx1)))
          exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) h1
      | false =>
          have h1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by
            have he : Dyad.Eqv (Dyad.addInt Dyad.zero 1) Dyad.one := by decide
            exact (Dyad.lt_congr he (Dyad.addInt_one_eqv_addOne x)).mp ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr hx)
          exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) h1

theorem psiInv_pos (n : Nat) {y : Dyad} (hy : Dyad.Lt Dyad.zero y) :
    Dyad.Lt Dyad.zero (psiInv n y) := by
  unfold psiInv
  match hy1 : Dyad.leb y Dyad.one with
  | true => exact Dyad.divPow2_pos (n + 1) hy
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hgt1 := Dyad.leb_false_iff.mp hy1
      match hy2 : Dyad.leb y (Dyad.onePlusInvPow2 n) with
      | true =>
          have hpos : Dyad.Lt (Dyad.invPow2 (n + 1)) (Dyad.half (Dyad.sub y (Dyad.oneMinusInvPow2 n))) := by
            rw [← Dyad.dbl_lt_dbl_iff]
            have hd : Dyad.Eqv (Dyad.dbl (Dyad.half (Dyad.sub y (Dyad.oneMinusInvPow2 n))))
                               (Dyad.sub y (Dyad.oneMinusInvPow2 n)) := Dyad.dbl_half _
            refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hd)).mp ?_
            rw [← Dyad.add_lt_iff]
            exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.add_dbl_invPow2_succ_oneMinus n)) (Dyad.eqv_refl _)).mp hgt1
          exact Dyad.lt_trans (Dyad.invPow2_pos (n + 1)) hpos
      | false =>
          have h1 : Dyad.Lt Dyad.zero (Dyad.subOne y) := by
            have he : Dyad.Eqv (Dyad.addInt Dyad.one (-1)) Dyad.zero := by decide
            exact (Dyad.lt_congr he (Dyad.addInt_negOne_eqv_subOne y)).mp ((Dyad.addInt_lt_addInt_iff _ _ (-1)).mpr hgt1)
          exact h1

/-- **Constructive 3-Piece Depth-1 Family `psi (n : Nat) : DyadHomeo`** (representing `Ψ(n + 1)`). -/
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

/-- `psi 0 ≃ genx` (`Ψ(1) = x_0`)! -/
theorem psi_zero_eqv_genx : DyadHomeo.HomeoEqv (psi 0) DyadHomeo.genx := by
  intro x _
  change Dyad.Eqv (psiFwd 0 x) (DyadHomeo.genxFwd x)
  unfold psiFwd DyadHomeo.genxFwd
  match hx1 : Dyad.leb x (Dyad.invPow2 1) with
  | true =>
      have hle1 : Dyad.Le x Dyad.one := Dyad.le_trans (Dyad.leb_true_iff.mp hx1) (Dyad.invPow2_le_one 1)
      rw [Dyad.leb_true_iff.mpr hle1]; simp only [ite_true]
      unfold Dyad.Eqv Dyad.mulPow2 Dyad.dbl; dsimp only; simp
  | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hinv0 : Dyad.invPow2 0 = Dyad.one := rfl
      rw [hinv0]
      match hx2 : Dyad.leb x Dyad.one with
      | true =>
          simp only [ite_true]
          exact Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) Dyad.oneMinusInvPow2_zero) (Dyad.add_zero_right _)
      | false =>
          simp only [ite_false, Bool.false_eq_true]; exact Dyad.eqv_refl _

/-- Every `psi n` satisfies `PotBandOK 0 1 (psi n)` (`IntBand 1 1 (psi n)`) AND `psi(n)(1) = 2 > 1`! -/
theorem psi_potBandOK (n : Nat) :
    PotBandOK 0 1 (psi n) ∧ Dyad.Eqv ((psi n).fwd Dyad.one) Dyad.two := by
  have hp : PotBandOK 0 1 (psi n) := by
    refine ⟨by decide, fun x _ h1x => ?_⟩
    change Dyad.Eqv (psiFwd n x) (Dyad.addInt x ((1 : Int) - 0))
    have h10 : ((1 : Int) - 0) = 1 := rfl
    rw [h10]
    unfold psiFwd
    match hx1 : Dyad.leb x (Dyad.invPow2 (n + 1)) with
    | true =>
        have hlt : Dyad.Lt (Dyad.invPow2 (n + 1)) Dyad.one :=
          Dyad.lt_of_lt_of_le (Dyad.invPow2_succ_lt n) (Dyad.invPow2_le_one n)
        exact False.elim (Dyad.not_le_of_lt hlt (Dyad.le_trans h1x (Dyad.leb_true_iff.mp hx1)))
    | false =>
        simp only [ite_false, Bool.false_eq_true]
        match hx2 : Dyad.leb x (Dyad.invPow2 n) with
        | true =>
            -- Only possible when `n = 0` and `x = 1`!
            have hxeq : Dyad.Eqv x (Dyad.invPow2 n) :=
              Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp hx2) (Dyad.le_trans (Dyad.invPow2_le_one n) h1x)
            have h1eq : Dyad.Eqv Dyad.one (Dyad.invPow2 n) :=
              Dyad.eqv_of_le_of_le (Dyad.le_trans h1x (Dyad.leb_true_iff.mp hx2)) (Dyad.invPow2_le_one n)
            have hl : Dyad.Eqv (Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)) (Dyad.onePlusInvPow2 n) :=
              Dyad.eqv_trans (Dyad.add_congr (Dyad.dbl_congr hxeq) (Dyad.eqv_refl _)) (Dyad.add_dbl_invPow2_oneMinus n)
            have hr : Dyad.Eqv (Dyad.addInt x 1) (Dyad.onePlusInvPow2 n) :=
              Dyad.eqv_trans (Dyad.addInt_one_eqv_addOne x)
                (Dyad.eqv_trans (Dyad.addOne_congr hxeq) (Dyad.addOne_invPow2 n))
            exact Dyad.eqv_trans hl (Dyad.eqv_symm hr)
        | false =>
            exact Dyad.eqv_symm (Dyad.addInt_one_eqv_addOne x)
  have h1 := (theorem_potBandOK_window_highray_partition hp).2.2.2.1 rfl
  exact ⟨hp, h1.1⟩

/-- **EXACT DEPTH-1 `bfBridge` ALGEBRAIC CLOSURE (`theorem_bfBridge_psi`)**:
    For EVERY `n : Nat`, `bfBridge (psi n) ≃ (psi (n + 1))⁻¹ ; (psi n)`! -/
theorem theorem_bfBridge_psi (n : Nat) :
    DyadHomeo.HomeoEqv (DyadHomeo.bfBridge (psi n))
                       (DyadHomeo.comp (DyadHomeo.invHomeo (psi (n + 1))) (psi n)) := by
  intro x hx
  change Dyad.Eqv (DyadHomeo.genXFwd (DyadHomeo.liftFwd (psi n) x)) (psiFwd n (psiInv (n + 1) x))
  match h1 : Dyad.leb x Dyad.one with
  | true =>
      -- Case 1: `x ≤ 1` -> LHS = `half x`, RHS = `mulPow2 (n+1) (divPow2 (n+2) x) = half x`
      have hxle1 := Dyad.leb_true_iff.mp h1
      have hlhs : Dyad.Eqv (DyadHomeo.genXFwd (DyadHomeo.liftFwd (psi n) x)) (Dyad.half x) := by
        unfold DyadHomeo.liftFwd DyadHomeo.genXFwd
        rw [h1]; simp only [ite_true]
        rw [Dyad.leb_true_iff.mpr (Dyad.le_trans hxle1 (by decide : Dyad.Le Dyad.one Dyad.two))]
        exact Dyad.eqv_refl _
      have hrhs : Dyad.Eqv (psiFwd n (psiInv (n + 1) x)) (Dyad.half x) := by
        unfold psiInv psiFwd
        rw [h1]; simp only [ite_true]
        have hdiv : Dyad.Le (Dyad.divPow2 (n + 2) x) (Dyad.invPow2 (n + 1)) := by
          have hd1 : Dyad.Le (Dyad.divPow2 (n + 2) x) (Dyad.invPow2 (n + 2)) :=
            (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.divPow2_one (n + 2))).mp
              ((Dyad.divPow2_le_divPow2_iff (n + 2) x Dyad.one).mpr hxle1)
          exact Dyad.le_trans hd1 (Dyad.le_of_lt (Dyad.invPow2_succ_lt (n + 1)))
        rw [Dyad.leb_true_iff.mpr hdiv]; simp only [ite_true]
        exact Dyad.mulPow2_succ_divPow2_succ2 n x
      exact Dyad.eqv_trans hlhs (Dyad.eqv_symm hrhs)
  | false =>
      have hxgt1 := Dyad.leb_false_iff.mp h1
      match h2 : Dyad.leb x (Dyad.onePlusInvPow2 (n + 1)) with
      | true =>
          -- Case 2: `1 < x ≤ 1 + 2^{-(n+1)}`
          have hxle2 := Dyad.leb_true_iff.mp h2
          have hsub_le : Dyad.Le (Dyad.subOne x) (Dyad.invPow2 (n + 1)) := by
            have ha := (Dyad.addInt_le_addInt_iff _ _ (-1)).mpr hxle2
            have he2 : Dyad.Eqv (Dyad.addInt (Dyad.onePlusInvPow2 (n + 1)) (-1)) (Dyad.invPow2 (n + 1)) :=
              Dyad.eqv_trans (Dyad.addInt_negOne_eqv_subOne _) (Dyad.subOne_onePlusInvPow2 (n + 1))
            exact (Dyad.le_congr (Dyad.addInt_negOne_eqv_subOne x) he2).mp ha
          have hlhs : Dyad.Eqv (DyadHomeo.genXFwd (DyadHomeo.liftFwd (psi n) x))
                               (Dyad.half (Dyad.addOne (Dyad.mulPow2 (n + 1) (Dyad.subOne x)))) := by
            unfold DyadHomeo.liftFwd
            rw [h1]; simp only [ite_false, Bool.false_eq_true]
            change Dyad.Eqv (DyadHomeo.genXFwd (Dyad.addOne (psiFwd n (Dyad.subOne x)))) _
            unfold psiFwd; rw [Dyad.leb_true_iff.mpr hsub_le]; simp only [ite_true]
            have hmul_le1 : Dyad.Le (Dyad.mulPow2 (n + 1) (Dyad.subOne x)) Dyad.one :=
              (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.mulPow2_invPow2 (n + 1))).mp
                ((Dyad.mulPow2_le_mulPow2_iff (n + 1) _ _).mpr hsub_le)
            have hadd_le2 : Dyad.Le (Dyad.addOne (Dyad.mulPow2 (n + 1) (Dyad.subOne x))) Dyad.two := by
              have he2 : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two := by decide
              exact (Dyad.le_congr (Dyad.addInt_one_eqv_addOne _) he2).mp
                ((Dyad.addInt_le_addInt_iff _ _ 1).mpr hmul_le1)
            unfold DyadHomeo.genXFwd; rw [Dyad.leb_true_iff.mpr hadd_le2]; exact Dyad.eqv_refl _
          have hrhs : Dyad.Eqv (psiFwd n (psiInv (n + 1) x))
                               (Dyad.mulPow2 (n + 1) (Dyad.half (Dyad.sub x (Dyad.oneMinusInvPow2 (n + 1))))) := by
            unfold psiInv; rw [h1, h2]; simp only [ite_false, Bool.false_eq_true, ite_true]
            let z := Dyad.half (Dyad.sub x (Dyad.oneMinusInvPow2 (n + 1)))
            have hz_le : Dyad.Le z (Dyad.invPow2 (n + 1)) := by
              rw [← Dyad.dbl_le_dbl_iff]
              have hd : Dyad.Eqv (Dyad.dbl z) (Dyad.sub x (Dyad.oneMinusInvPow2 (n + 1))) := Dyad.dbl_half _
              refine (Dyad.le_congr (Dyad.eqv_symm hd) (Dyad.eqv_refl _)).mp ?_
              rw [← Dyad.le_add_iff]
              exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.add_dbl_invPow2_oneMinus (n + 1)))).mp hxle2
            unfold psiFwd; rw [Dyad.leb_true_iff.mpr hz_le]; exact Dyad.eqv_refl _
          exact Dyad.eqv_trans hlhs (Dyad.eqv_trans (Dyad.half_addOne_mulPow2_subOne_eqv n x) (Dyad.eqv_symm hrhs))
      | false =>
          -- Case 3 & 4: `x > 1 + 2^{-(n+1)}`, so `psiInv (n + 1) x = subOne x` and `lift(psi n)(x) > 2`!
          have hxgt2 := Dyad.leb_false_iff.mp h2
          have hsub_gt : Dyad.Lt (Dyad.invPow2 (n + 1)) (Dyad.subOne x) := by
            have ha := (Dyad.addInt_lt_addInt_iff _ _ (-1)).mpr hxgt2
            have he1 : Dyad.Eqv (Dyad.addInt (Dyad.onePlusInvPow2 (n + 1)) (-1)) (Dyad.invPow2 (n + 1)) :=
              Dyad.eqv_trans (Dyad.addInt_negOne_eqv_subOne _) (Dyad.subOne_onePlusInvPow2 (n + 1))
            exact (Dyad.lt_congr he1 (Dyad.addInt_negOne_eqv_subOne x)).mp ha
          have hpsi_gt1 : Dyad.Lt Dyad.one (psiFwd n (Dyad.subOne x)) := by
            have h1 := (psi n).fwd_mono hsub_gt
            have ha : Dyad.Eqv ((psi n).fwd (Dyad.invPow2 (n + 1))) Dyad.one := by
              change Dyad.Eqv (psiFwd n (Dyad.invPow2 (n + 1))) Dyad.one
              unfold psiFwd; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]; exact Dyad.mulPow2_invPow2 (n + 1)
            exact (Dyad.lt_congr ha (Dyad.eqv_refl _)).mp h1
          have hlhs : Dyad.Eqv (DyadHomeo.genXFwd (DyadHomeo.liftFwd (psi n) x)) (psiFwd n (Dyad.subOne x)) := by
            unfold DyadHomeo.liftFwd; rw [h1]; simp only [ite_false, Bool.false_eq_true]
            have hgt_two : Dyad.Lt Dyad.two (Dyad.addOne ((psi n).fwd (Dyad.subOne x))) := by
              have he2 : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two := by decide
              exact (Dyad.lt_congr he2 (Dyad.addInt_one_eqv_addOne _)).mp ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr hpsi_gt1)
            unfold DyadHomeo.genXFwd; rw [Dyad.leb_false_iff.mpr hgt_two]; simp only [ite_false, Bool.false_eq_true]
            exact Dyad.subOne_addOne _
          have hrhs : psiInv (n + 1) x = Dyad.subOne x := by
            unfold psiInv; rw [h1, h2]; rfl
          rw [hrhs]; exact hlhs

/-- **EXACT DEPTH-1 `BF == NB` WIRE IDENTITY (`theorem_nativeBetaBridge_psi_eqv_bf`)**:
    On BOTH `id` (the unique `(0,0)` wire) AND `psi n` (every `(0,1)` wire), `nativeBetaBridge`
    is 100% pointwise identical to `bfBridge`! -/
theorem theorem_nativeBetaBridge_psi_eqv_bf :
    DyadHomeo.HomeoEqv (DyadHomeo.nativeBetaBridge DyadHomeo.id) (DyadHomeo.bfBridge DyadHomeo.id) ∧
    (∀ n : Nat, DyadHomeo.HomeoEqv (DyadHomeo.nativeBetaBridge (psi n)) (DyadHomeo.bfBridge (psi n))) := by
  refine ⟨DyadHomeo.homeoEqv_trans DyadHomeo.nativeBetaBridge_id (DyadHomeo.homeoEqv_symm DyadHomeo.bfBridge_id), ?_⟩
  intro n
  unfold DyadHomeo.nativeBetaBridge
  have hgt1 : Dyad.Lt Dyad.one ((psi n).fwd Dyad.one) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (psi_potBandOK n).2)).mp (by decide : Dyad.Lt Dyad.one Dyad.two)
  rw [Dyad.leb_false_iff.mpr hgt1]; simp only [ite_false, Bool.false_eq_true]
  exact DyadHomeo.homeoEqv_refl _

/-- **EXACT DEPTH-1 `lnWeight` ALGEBRAIC CLOSURE (`theorem_lnWeight_psi`)**:
    For EVERY `s k : Nat`, `lnWeight ((psi s)⁻¹ ; (psi k)) (psi k) ≃ (psi s)⁻¹ ; (psi (s + 1))`!
    Derived cleanly in 5 lines as the exact inverse of `theorem_bfBridge_psi s`! -/
theorem theorem_lnWeight_psi (s k : Nat) :
    DyadHomeo.HomeoEqv
      (DyadHomeo.lnWeight (DyadHomeo.comp (DyadHomeo.invHomeo (psi s)) (psi k)) (psi k))
      (DyadHomeo.comp (DyadHomeo.invHomeo (psi s)) (psi (s + 1))) := by
  have hcancel : DyadHomeo.HomeoEqv
      (DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.invHomeo (psi s)) (psi k)) (DyadHomeo.invHomeo (psi k)))
      (DyadHomeo.invHomeo (psi s)) := by
    refine DyadHomeo.homeoEqv_trans (DyadHomeo.comp_assoc _ _ _) ?_
    refine DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr (DyadHomeo.homeoEqv_refl _) (DyadHomeo.comp_inv_right (psi k))) ?_
    exact DyadHomeo.comp_id _
  have hln : DyadHomeo.HomeoEqv
      (DyadHomeo.lnWeight (DyadHomeo.comp (DyadHomeo.invHomeo (psi s)) (psi k)) (psi k))
      (DyadHomeo.invHomeo (DyadHomeo.bfBridge (psi s))) := by
    unfold DyadHomeo.lnWeight
    refine DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr (DyadHomeo.homeoEqv_refl _) (DyadHomeo.lift_congr hcancel)) ?_
    exact DyadHomeo.homeoEqv_symm (DyadHomeo.inv_bfBridge (psi s))
  have hinv := DyadHomeo.invHomeo_congr (theorem_bfBridge_psi s)
  have hrhs : DyadHomeo.HomeoEqv
      (DyadHomeo.invHomeo (DyadHomeo.comp (DyadHomeo.invHomeo (psi (s + 1))) (psi s)))
      (DyadHomeo.comp (DyadHomeo.invHomeo (psi s)) (psi (s + 1))) := by
    refine DyadHomeo.homeoEqv_trans (DyadHomeo.inv_comp _ _) ?_
    exact DyadHomeo.comp_congr (DyadHomeo.homeoEqv_refl _) (DyadHomeo.inv_inv _)
  exact DyadHomeo.homeoEqv_trans hln (DyadHomeo.homeoEqv_trans hinv hrhs)

/-- **UNCONDITIONAL `O(1)` `DetPolyRAM` `PN` TOP-SIGN COLLAPSE FOR `d_max ≤ 1` (`theorem_psi_pn_o1_sign_collapse`)**:
    For EVERY `a b : Nat`, letting `g := (psi a)⁻¹ ; (psi b)`:
    - `a = b → g(1) = 1` (`ANN`, sign `0`),
    - `b < a → g(1) < 1` (`COMM`, sign `-1`),
    - `a < b → 1 < g(1)` (`COMM`, sign `+1`)!
    So EVERY `PN` collision sign in `d_max(t) ≤ 1` reduces to `O(1)` integer comparison `compare b a`! -/
theorem theorem_psi_pn_o1_sign_collapse (a b : Nat) :
    let g := DyadHomeo.comp (DyadHomeo.invHomeo (psi a)) (psi b)
    (a = b → Dyad.Eqv (g.fwd Dyad.one) Dyad.one) ∧
    (b < a → Dyad.Lt (g.fwd Dyad.one) Dyad.one) ∧
    (a < b → Dyad.Lt Dyad.one (g.fwd Dyad.one)) := by
  have hinv1 : Dyad.Eqv ((DyadHomeo.invHomeo (psi a)).fwd Dyad.one) (Dyad.invPow2 (a + 1)) := by
    change Dyad.Eqv (psiInv a Dyad.one) (Dyad.invPow2 (a + 1))
    unfold psiInv; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]; exact Dyad.divPow2_one (a + 1)
  have hgeval : Dyad.Eqv ((DyadHomeo.comp (DyadHomeo.invHomeo (psi a)) (psi b)).fwd Dyad.one)
                         (psiFwd b (Dyad.invPow2 (a + 1))) :=
    (psi b).fwd_congr hinv1
  refine ⟨?_, ?_, ?_⟩
  · intro hab; subst hab
    refine Dyad.eqv_trans hgeval ?_
    unfold psiFwd; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]
    exact Dyad.mulPow2_invPow2 (a + 1)
  · intro hba
    refine (Dyad.lt_congr (Dyad.eqv_symm hgeval) (Dyad.eqv_refl _)).mp ?_
    have hlt : Dyad.Lt (Dyad.invPow2 (a + 1)) (Dyad.invPow2 (b + 1)) :=
      Dyad.invPow2_lt_invPow2_iff.mpr (by omega)
    unfold psiFwd; rw [Dyad.leb_true_iff.mpr (Dyad.le_of_lt hlt)]
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.mulPow2_invPow2 (b + 1))).mp
      ((Dyad.mulPow2_lt_mulPow2_iff (b + 1) _ _).mpr hlt)
  · intro hab
    refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgeval)).mp ?_
    have hgt : Dyad.Lt (Dyad.invPow2 (b + 1)) (Dyad.invPow2 (a + 1)) :=
      Dyad.invPow2_lt_invPow2_iff.mpr (by omega)
    have h1 := (psi b).fwd_mono hgt
    have ha : Dyad.Eqv ((psi b).fwd (Dyad.invPow2 (b + 1))) Dyad.one := by
      change Dyad.Eqv (psiFwd b (Dyad.invPow2 (b + 1))) Dyad.one
      unfold psiFwd; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]; exact Dyad.mulPow2_invPow2 (b + 1)
    exact (Dyad.lt_congr ha (Dyad.eqv_refl _)).mp h1

/-- Exact `Ψ`-coboundary port map: `0 ↦ id` (`φ = 0`), `k + 1 ↦ psi k` (`φ = 1`). -/
def phiPsi : Nat → DyadHomeo
  | 0 => DyadHomeo.id
  | k + 1 => psi k

/-- Exact `Ψ`-coboundary wire denotation `Φ(a)⁻¹ ; Φ(b)`. -/
def psiCoboundary (a b : Nat) : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.invHomeo (phiPsi a)) (phiPsi b)

/-- Concrete `Depth1PsiNet` coboundary state where every edge `(src, tgt, w)` carries integer
    coordinates `κ_src, κ_tgt : Nat` (`0` for `φ=0`, `k+1` for `φ=1`) and every fan carries
    `κ_src ≥ 1, κ_tgt ≥ 1`! -/
structure Depth1PsiEdge where
  kSrc : Nat
  kTgt : Nat
  w : DyadHomeo

def Depth1PsiEdgeWF (e : Depth1PsiEdge) : Prop :=
  DyadHomeo.HomeoEqv e.w (psiCoboundary e.kSrc e.kTgt)

structure Depth1PsiNet where
  edges : List Depth1PsiEdge
  fans : List Depth1PsiEdge

def Depth1PsiNetWF (s : Depth1PsiNet) : Prop :=
  (∀ e, e ∈ s.edges → Depth1PsiEdgeWF e) ∧
  (∀ f, f ∈ s.fans → 1 ≤ f.kSrc ∧ 1 ≤ f.kTgt ∧ Depth1PsiEdgeWF f)

/-- Unified `BF`/`NB` transition system on `Depth1PsiNet` (all depth-1 rules!). -/
inductive Depth1PsiStep : Depth1PsiNet → Depth1PsiNet → Prop where
  | beta_dA0 (s : Depth1PsiNet) (e : Depth1PsiEdge) (he : e ∈ s.edges) (h0 : e.kSrc = 0) (ht : e.kTgt = 0) :
      Depth1PsiStep s { edges := ⟨1, 0, DyadHomeo.nativeBetaBridge e.w⟩ :: ⟨1, 0, DyadHomeo.bfBridge e.w⟩ :: s.edges, fans := s.fans }
  | beta_dA1 (s : Depth1PsiNet) (e : Depth1PsiEdge) (k : Nat) (he : e ∈ s.edges) (h0 : e.kSrc = 0) (ht : e.kTgt = k + 1) :
      Depth1PsiStep s { edges := ⟨k + 2, k + 1, DyadHomeo.nativeBetaBridge e.w⟩ :: ⟨k + 2, k + 1, DyadHomeo.bfBridge e.w⟩ :: s.edges, fans := s.fans }
  | dup_lam_LN (s : Depth1PsiNet) (e f : Depth1PsiEdge) (he : e ∈ s.edges) (hf : f ∈ s.fans)
      (h0 : e.kSrc = 0) (hm : f.kTgt = e.kTgt) :
      Depth1PsiStep s { edges := e :: s.edges, fans := ⟨f.kSrc, f.kSrc + 1, DyadHomeo.lnWeight f.w e.w⟩ :: s.fans }
  | dup_comm_PN (s : Depth1PsiNet) (e fa fb : Depth1PsiEdge) (he : e ∈ s.edges) (hfa : fa ∈ s.fans) (hfb : fb ∈ s.fans)
      (hma : fa.kTgt = e.kSrc) (hmb : fb.kTgt = e.kTgt) :
      Depth1PsiStep s
        { edges := e :: s.edges
          fans := ⟨fb.kSrc, e.kSrc, DyadHomeo.comp fb.w (DyadHomeo.invHomeo e.w)⟩ ::
                  ⟨fa.kSrc, e.kTgt, DyadHomeo.comp fa.w e.w⟩ :: s.fans }
  | dup_app_PA (s : Depth1PsiNet) (e fa : Depth1PsiEdge) (he : e ∈ s.edges) (hfa : fa ∈ s.fans)
      (hma : fa.kTgt = e.kSrc) (ht1 : 1 ≤ e.kTgt) :
      Depth1PsiStep s { edges := e :: s.edges, fans := ⟨fa.kSrc, e.kTgt, DyadHomeo.comp fa.w e.w⟩ :: s.fans }
  | splice_comp (s : Depth1PsiNet) (e1 e2 : Depth1PsiEdge) (h1 : e1 ∈ s.edges) (h2 : e2 ∈ s.edges) (hm : e1.kTgt = e2.kSrc) :
      Depth1PsiStep s { edges := ⟨e1.kSrc, e2.kTgt, DyadHomeo.comp e1.w e2.w⟩ :: s.edges, fans := s.fans }
  | rev_edge (s : Depth1PsiNet) (e : Depth1PsiEdge) (he : e ∈ s.edges) :
      Depth1PsiStep s { edges := ⟨e.kTgt, e.kSrc, DyadHomeo.invHomeo e.w⟩ :: s.edges, fans := s.fans }
  | id_wire (s : Depth1PsiNet) (k : Nat) :
      Depth1PsiStep s { edges := ⟨k, k, DyadHomeo.id⟩ :: s.edges, fans := s.fans }
  | pn_query_probe (s : Depth1PsiNet) (fa we fb : Depth1PsiEdge)
      (hfa : fa ∈ s.fans) (hwe : we ∈ s.edges) (hfb : fb ∈ s.fans)
      (hm1 : fa.kTgt = we.kSrc) (hm2 : fb.kTgt = we.kTgt) :
      Depth1PsiStep s { edges := ⟨fa.kSrc, fb.kSrc, DyadHomeo.pnQuery fa.w we.w fb.w⟩ :: s.edges, fans := s.fans }

inductive Depth1PsiReach : Depth1PsiNet → Depth1PsiNet → Nat → Prop where
  | refl (s : Depth1PsiNet) : Depth1PsiReach s s 0
  | step {s0 s1 s2 : Depth1PsiNet} {u : Nat} :
      Depth1PsiReach s0 s1 u → Depth1PsiStep s1 s2 → Depth1PsiReach s0 s2 (u + 1)

/-- Compile any depth-1 closed term `t` into an initial `Depth1PsiNet` (`κ ∈ {0, 1}`, all `w = id`). -/
def compileDepth1PsiEdgesAt (d : Nat) : DBTerm → List Depth1PsiEdge
  | .var _ => [⟨d, d, DyadHomeo.id⟩]
  | .lam body => ⟨d + 1, d + 1, DyadHomeo.id⟩ :: compileDepth1PsiEdgesAt (d + 1) body
  | .app f a => ⟨d, d, DyadHomeo.id⟩ :: ⟨d, d, DyadHomeo.id⟩ ::
                (compileDepth1PsiEdgesAt d f ++ compileDepth1PsiEdgesAt d a)

def compileDepth1PsiFansAt (d : Nat) : DBTerm → List Depth1PsiEdge
  | .var _ => []
  | .lam body => compileDepth1PsiFansAt (d + 1) body
  | .app f a =>
      (if d == 1 then [⟨1, 1, DyadHomeo.id⟩] else []) ++
      (compileDepth1PsiFansAt d f ++ compileDepth1PsiFansAt d a)

def compileDepth1Psi (t : DBTerm) : Depth1PsiNet :=
  { edges := ⟨0, 0, DyadHomeo.id⟩ :: compileDepth1PsiEdgesAt 0 t
    fans := compileDepth1PsiFansAt 0 t }

/-- Coordinate ceiling `Depth1PsiBounded K s`: every port coordinate `κ` in `s` is `≤ K`. -/
def Depth1PsiBounded (K : Nat) (s : Depth1PsiNet) : Prop :=
  (∀ e, e ∈ s.edges → e.kSrc ≤ K ∧ e.kTgt ≤ K) ∧
  (∀ f, f ∈ s.fans → f.kSrc ≤ K ∧ f.kTgt ≤ K)

theorem compileDepth1PsiEdgesAt_wf (d : Nat) (t : DBTerm) (hd : lamDepthAt d t ≤ 1) :
    ∀ e, e ∈ compileDepth1PsiEdgesAt d t → Depth1PsiEdgeWF e ∧ e.kSrc ≤ 1 ∧ e.kTgt ≤ 1 := by
  induction t generalizing d with
  | var _ =>
      intro e he; simp only [compileDepth1PsiEdgesAt, List.mem_singleton] at he; subst he
      have hd1 : d ≤ 1 := by simpa [lamDepthAt] using hd
      exact ⟨DyadHomeo.homeoEqv_symm (DyadHomeo.comp_inv_left (phiPsi d)), hd1, hd1⟩
  | lam body ih =>
      intro e he; simp only [compileDepth1PsiEdgesAt, List.mem_cons] at he
      have hb : lamDepthAt (d + 1) body ≤ 1 := by simpa [lamDepthAt] using hd
      have hd1 : d + 1 ≤ 1 := Nat.le_trans (lamDepthAt_ge (d + 1) body) hb
      rcases he with rfl | hm
      · exact ⟨DyadHomeo.homeoEqv_symm (DyadHomeo.comp_inv_left (phiPsi (d + 1))), hd1, hd1⟩
      · exact ih (d + 1) hb e hm
  | app f a ihf iha =>
      intro e he; simp only [compileDepth1PsiEdgesAt, List.mem_cons, List.mem_append] at he
      have hf : lamDepthAt d f ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) (by simpa [lamDepthAt] using hd)
      have ha : lamDepthAt d a ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) (by simpa [lamDepthAt] using hd)
      have hd1 : d ≤ 1 := Nat.le_trans (lamDepthAt_ge d f) hf
      rcases he with rfl | rfl | hmf | hma
      · exact ⟨DyadHomeo.homeoEqv_symm (DyadHomeo.comp_inv_left (phiPsi d)), hd1, hd1⟩
      · exact ⟨DyadHomeo.homeoEqv_symm (DyadHomeo.comp_inv_left (phiPsi d)), hd1, hd1⟩
      · exact ihf d hf e hmf
      · exact iha d ha e hma

theorem compileDepth1PsiFansAt_wf (d : Nat) (t : DBTerm) :
    ∀ f, f ∈ compileDepth1PsiFansAt d t → 1 ≤ f.kSrc ∧ 1 ≤ f.kTgt ∧ Depth1PsiEdgeWF f ∧ f.kSrc ≤ 1 ∧ f.kTgt ≤ 1 := by
  induction t generalizing d with
  | var _ => intro f hf; simp [compileDepth1PsiFansAt] at hf
  | lam body ih => intro f hf; exact ih (d + 1) f hf
  | app g a ihg iha =>
      intro f hf; simp only [compileDepth1PsiFansAt, List.mem_append] at hf
      rcases hf with hd1 | hg | ha
      · cases h : (d == 1) with
        | true =>
          simp only [h, ite_true, List.mem_singleton] at hd1; subst hd1
          exact ⟨Nat.le_refl 1, Nat.le_refl 1, DyadHomeo.homeoEqv_symm (DyadHomeo.comp_inv_left (phiPsi 1)),
                 Nat.le_refl 1, Nat.le_refl 1⟩
        | false =>
          simp only [h, ite_false, Bool.false_eq_true, List.not_mem_nil] at hd1
      · exact ihg d f hg
      · exact iha d f ha

theorem compileDepth1Psi_wf_and_bounded (t : DBTerm) (hd1 : lamDepth t ≤ 1) :
    Depth1PsiNetWF (compileDepth1Psi t) ∧ Depth1PsiBounded 1 (compileDepth1Psi t) := by
  have he := compileDepth1PsiEdgesAt_wf 0 t hd1
  have hf := compileDepth1PsiFansAt_wf 0 t
  refine ⟨⟨fun e h => ?_, fun f h => let r := hf f h; ⟨r.1, r.2.1, r.2.2.1⟩⟩,
          ⟨fun e h => ?_, fun f h => let r := hf f h; ⟨r.2.2.2.1, r.2.2.2.2⟩⟩⟩
  · simp only [compileDepth1Psi, List.mem_cons] at h
    rcases h with rfl | hm
    · exact DyadHomeo.homeoEqv_symm (DyadHomeo.comp_inv_left (phiPsi 0))
    · exact (he e hm).1
  · simp only [compileDepth1Psi, List.mem_cons] at h
    rcases h with rfl | hm
    · exact ⟨by decide, by decide⟩
    · exact (he e hm).2

/-- **Linear Coordinate Ceiling (`theorem_depth1Psi_linear_k_bound`)**:
    Every single `Depth1PsiStep` increases the maximum port coordinate `κ` by AT MOST `+1`
    (assuming `id_wire k` only introduces `k ≤ K`), so after `u` steps from `compileDepth1Psi t`
    every `κ ≤ u + 1` — requiring ONLY `O(log(u + 1))` bits per port (`DetPolyRAM`)! -/
theorem theorem_depth1PsiStep_bounded_succ {K : Nat} {s s' : Depth1PsiNet}
    (hK : 1 ≤ K) (hb : Depth1PsiBounded K s) (hstep : Depth1PsiStep s s')
    (hidOK : ∀ k, s' = { edges := ⟨k, k, DyadHomeo.id⟩ :: s.edges, fans := s.fans } → k ≤ K + 1) :
    Depth1PsiBounded (K + 1) s' := by
  rcases hb with ⟨hE, hF⟩
  cases hstep with
  | beta_dA0 e he _ _ =>
      refine ⟨fun x hx => ?_, fun f hf => let r := hF f hf; ⟨by omega, by omega⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · dsimp only; exact ⟨by omega, by omega⟩
      · rcases List.mem_cons.mp hx' with rfl | hm
        · dsimp only; exact ⟨by omega, by omega⟩
        · have r := hE x hm; exact ⟨by omega, by omega⟩
  | beta_dA1 e k he _ ht =>
      have hk := (hE e he).2
      refine ⟨fun x hx => ?_, fun f hf => let r := hF f hf; ⟨by omega, by omega⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · dsimp only; exact ⟨by omega, by omega⟩
      · rcases List.mem_cons.mp hx' with rfl | hm
        · dsimp only; exact ⟨by omega, by omega⟩
        · have r := hE x hm; exact ⟨by omega, by omega⟩
  | dup_lam_LN e f he hf _ _ =>
      have rE := hE e he; have rF := hF f hf
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ⟨by omega, by omega⟩; have r := hE x hm; exact ⟨by omega, by omega⟩,
              fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; dsimp only; exact ⟨by omega, by omega⟩; have r := hF x hm; exact ⟨by omega, by omega⟩⟩
  | dup_comm_PN e fa fb he hfa hfb _ _ =>
      have rE := hE e he; have rA := hF fa hfa; have rB := hF fb hfb
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ⟨by omega, by omega⟩; have r := hE x hm; exact ⟨by omega, by omega⟩,
              fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · dsimp only; exact ⟨by omega, by omega⟩
      · rcases List.mem_cons.mp hx' with rfl | hm
        · dsimp only; exact ⟨by omega, by omega⟩
        · have r := hF x hm; exact ⟨by omega, by omega⟩
  | dup_app_PA e fa he hfa _ _ =>
      have rE := hE e he; have rA := hF fa hfa
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ⟨by omega, by omega⟩; have r := hE x hm; exact ⟨by omega, by omega⟩,
              fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; dsimp only; exact ⟨by omega, by omega⟩; have r := hF x hm; exact ⟨by omega, by omega⟩⟩
  | splice_comp e1 e2 h1 h2 _ =>
      have r1 := hE e1 h1; have r2 := hE e2 h2
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; dsimp only; exact ⟨by omega, by omega⟩; have r := hE x hm; exact ⟨by omega, by omega⟩,
             fun f hf => let r := hF f hf; ⟨by omega, by omega⟩⟩
  | rev_edge e he =>
      have rE := hE e he
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; dsimp only; exact ⟨by omega, by omega⟩; have r := hE x hm; exact ⟨by omega, by omega⟩,
             fun f hf => let r := hF f hf; ⟨by omega, by omega⟩⟩
  | id_wire k =>
      have hk := hidOK k rfl
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ⟨hk, hk⟩; have r := hE x hm; exact ⟨by omega, by omega⟩,
             fun f hf => let r := hF f hf; ⟨by omega, by omega⟩⟩
  | pn_query_probe fa we fb hfa hwe hfb _ _ =>
      have rA := hF fa hfa; have rB := hF fb hfb
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; dsimp only; exact ⟨by omega, by omega⟩; have r := hE x hm; exact ⟨by omega, by omega⟩,
             fun f hf => let r := hF f hf; ⟨by omega, by omega⟩⟩

theorem psiCoboundary_self (k : Nat) : DyadHomeo.HomeoEqv DyadHomeo.id (psiCoboundary k k) :=
  DyadHomeo.homeoEqv_symm (DyadHomeo.comp_inv_left (phiPsi k))

theorem psiCoboundary_inv (a b : Nat) :
    DyadHomeo.HomeoEqv (DyadHomeo.invHomeo (psiCoboundary a b)) (psiCoboundary b a) := by
  unfold psiCoboundary
  refine DyadHomeo.homeoEqv_trans (DyadHomeo.inv_comp _ _) ?_
  exact DyadHomeo.comp_congr (DyadHomeo.homeoEqv_refl _) (DyadHomeo.inv_inv _)

theorem psiCoboundary_comp (a b c : Nat) :
    DyadHomeo.HomeoEqv (DyadHomeo.comp (psiCoboundary a b) (psiCoboundary b c)) (psiCoboundary a c) := by
  unfold psiCoboundary
  refine DyadHomeo.homeoEqv_trans (DyadHomeo.comp_assoc _ _ _) ?_
  refine DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr (DyadHomeo.homeoEqv_refl _)
    (DyadHomeo.homeoEqv_symm (DyadHomeo.comp_assoc (phiPsi b) (DyadHomeo.invHomeo (phiPsi b)) (phiPsi c)))) ?_
  refine DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr (DyadHomeo.homeoEqv_refl _)
    (DyadHomeo.comp_congr (DyadHomeo.comp_inv_right (phiPsi b)) (DyadHomeo.homeoEqv_refl _))) ?_
  exact DyadHomeo.comp_congr (DyadHomeo.homeoEqv_refl _) (DyadHomeo.id_comp _)

theorem nativeBetaBridge_congr {f g : DyadHomeo} (h : DyadHomeo.HomeoEqv f g) :
    DyadHomeo.HomeoEqv (DyadHomeo.nativeBetaBridge f) (DyadHomeo.nativeBetaBridge g) := by
  unfold DyadHomeo.nativeBetaBridge
  have h1 : Dyad.Eqv (f.fwd Dyad.one) (g.fwd Dyad.one) := h Dyad.one (by decide)
  match hf : Dyad.leb (f.fwd Dyad.one) Dyad.one, hg : Dyad.leb (g.fwd Dyad.one) Dyad.one with
  | true, true => exact DyadHomeo.comp_congr (DyadHomeo.homeoEqv_refl _) h
  | false, false => exact DyadHomeo.comp_congr (DyadHomeo.lift_congr h) (DyadHomeo.homeoEqv_refl _)
  | true, false =>
      have hl := (Dyad.le_congr h1 (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hf)
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hg) hl)
  | false, true =>
      have hl := (Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hg)
      exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hf) hl)

theorem theorem_depth1PsiStep_preserves_wf {s s' : Depth1PsiNet}
    (hwf : Depth1PsiNetWF s) (hstep : Depth1PsiStep s s') : Depth1PsiNetWF s' := by
  rcases hwf with ⟨hEdges, hFans⟩
  cases hstep with
  | beta_dA0 e he h0 ht =>
      have hew : DyadHomeo.HomeoEqv e.w DyadHomeo.id := by
        have h := hEdges e he; unfold Depth1PsiEdgeWF psiCoboundary at h; rw [h0, ht] at h
        exact DyadHomeo.homeoEqv_trans h (DyadHomeo.id_comp DyadHomeo.id)
      have hbf : Depth1PsiEdgeWF ⟨1, 0, DyadHomeo.bfBridge e.w⟩ := by
        unfold Depth1PsiEdgeWF psiCoboundary phiPsi
        refine DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr (DyadHomeo.lift_congr hew) (DyadHomeo.homeoEqv_refl _)) ?_
        refine DyadHomeo.homeoEqv_trans DyadHomeo.bfBridge_id ?_
        refine DyadHomeo.homeoEqv_trans (DyadHomeo.homeoEqv_symm DyadHomeo.inv_genx) ?_
        refine DyadHomeo.homeoEqv_trans (DyadHomeo.invHomeo_congr (DyadHomeo.homeoEqv_symm psi_zero_eqv_genx)) ?_
        exact DyadHomeo.homeoEqv_symm (DyadHomeo.comp_id _)
      have hnb : Depth1PsiEdgeWF ⟨1, 0, DyadHomeo.nativeBetaBridge e.w⟩ :=
        DyadHomeo.homeoEqv_trans (nativeBetaBridge_congr hew)
          (DyadHomeo.homeoEqv_trans theorem_nativeBetaBridge_psi_eqv_bf.1
            (DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr (DyadHomeo.lift_congr (DyadHomeo.homeoEqv_symm hew)) (DyadHomeo.homeoEqv_refl _)) hbf))
      refine ⟨fun x hx => ?_, hFans⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hnb
      · rcases List.mem_cons.mp hx' with rfl | hm; exact hbf; exact hEdges x hm
  | beta_dA1 e k he h0 ht =>
      have hew : DyadHomeo.HomeoEqv e.w (psi k) := by
        have h := hEdges e he; unfold Depth1PsiEdgeWF psiCoboundary at h; rw [h0, ht] at h
        exact DyadHomeo.homeoEqv_trans h (DyadHomeo.id_comp (psi k))
      have hbf : Depth1PsiEdgeWF ⟨k + 2, k + 1, DyadHomeo.bfBridge e.w⟩ := by
        unfold Depth1PsiEdgeWF psiCoboundary phiPsi
        refine DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr (DyadHomeo.lift_congr hew) (DyadHomeo.homeoEqv_refl _)) ?_
        exact theorem_bfBridge_psi k
      have hnb : Depth1PsiEdgeWF ⟨k + 2, k + 1, DyadHomeo.nativeBetaBridge e.w⟩ :=
        DyadHomeo.homeoEqv_trans (nativeBetaBridge_congr hew)
          (DyadHomeo.homeoEqv_trans (theorem_nativeBetaBridge_psi_eqv_bf.2 k) (theorem_bfBridge_psi k))
      refine ⟨fun x hx => ?_, hFans⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hnb
      · rcases List.mem_cons.mp hx' with rfl | hm; exact hbf; exact hEdges x hm
  | dup_lam_LN e f he hf h0 hm =>
      have hewf := hEdges e he
      have hfwf := hFans f hf
      have hk_ge1 : 1 ≤ e.kTgt := by rw [← hm]; exact hfwf.2.1
      match hs : f.kSrc, hk : e.kTgt with
      | 0, _ => exact False.elim (by have := hfwf.1; omega)
      | _, 0 => exact False.elim (by omega)
      | s0 + 1, k0 + 1 =>
          have hew : DyadHomeo.HomeoEqv e.w (psi k0) := by
            unfold Depth1PsiEdgeWF psiCoboundary at hewf; rw [h0, hk] at hewf
            exact DyadHomeo.homeoEqv_trans hewf (DyadHomeo.id_comp (psi k0))
          have hfw : DyadHomeo.HomeoEqv f.w (DyadHomeo.comp (DyadHomeo.invHomeo (psi s0)) (psi k0)) := by
            have h := hfwf.2.2; unfold Depth1PsiEdgeWF psiCoboundary at h; rw [hs, hm, hk] at h; exact h
          have hln : Depth1PsiEdgeWF ⟨s0 + 1, s0 + 2, DyadHomeo.lnWeight f.w e.w⟩ := by
            unfold Depth1PsiEdgeWF psiCoboundary phiPsi DyadHomeo.lnWeight
            refine DyadHomeo.homeoEqv_trans
              (DyadHomeo.comp_congr (DyadHomeo.homeoEqv_refl _)
                (DyadHomeo.lift_congr (DyadHomeo.comp_congr hfw (DyadHomeo.invHomeo_congr hew)))) ?_
            exact theorem_lnWeight_psi s0 k0
          refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hxm; exact hewf; exact hEdges x hxm,
                  fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxm
          · dsimp only
            exact ⟨by omega, by omega, hln⟩
          · exact hFans x hxm
  | dup_comm_PN e fa fb he hfa hfb hma hmb =>
      have hewf := hEdges e he
      have hfawf := hFans fa hfa
      have hfbwf := hFans fb hfb
      have hu : Depth1PsiEdgeWF ⟨fb.kSrc, e.kSrc, DyadHomeo.comp fb.w (DyadHomeo.invHomeo e.w)⟩ := by
        unfold Depth1PsiEdgeWF
        have h1 : DyadHomeo.HomeoEqv fb.w (psiCoboundary fb.kSrc e.kTgt) := by rw [← hmb]; exact hfbwf.2.2
        have h2 := DyadHomeo.homeoEqv_trans (DyadHomeo.invHomeo_congr hewf) (psiCoboundary_inv e.kSrc e.kTgt)
        exact DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr h1 h2) (psiCoboundary_comp fb.kSrc e.kTgt e.kSrc)
      have hv : Depth1PsiEdgeWF ⟨fa.kSrc, e.kTgt, DyadHomeo.comp fa.w e.w⟩ := by
        unfold Depth1PsiEdgeWF
        have h1 : DyadHomeo.HomeoEqv fa.w (psiCoboundary fa.kSrc e.kSrc) := by rw [← hma]; exact hfawf.2.2
        exact DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr h1 hewf) (psiCoboundary_comp fa.kSrc e.kSrc e.kTgt)
      have hesrc1 : 1 ≤ e.kSrc := by rw [← hma]; exact hfawf.2.1
      have hetgt1 : 1 ≤ e.kTgt := by rw [← hmb]; exact hfbwf.2.1
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hxm; exact hewf; exact hEdges x hxm,
              fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hfbwf.1, hesrc1, hu⟩
      · rcases List.mem_cons.mp hx' with rfl | hxm
        · exact ⟨hfawf.1, hetgt1, hv⟩
        · exact hFans x hxm
  | dup_app_PA e fa he hfa hma ht1 =>
      have hewf := hEdges e he
      have hfawf := hFans fa hfa
      have hv : Depth1PsiEdgeWF ⟨fa.kSrc, e.kTgt, DyadHomeo.comp fa.w e.w⟩ := by
        unfold Depth1PsiEdgeWF
        have h1 : DyadHomeo.HomeoEqv fa.w (psiCoboundary fa.kSrc e.kSrc) := by rw [← hma]; exact hfawf.2.2
        exact DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr h1 hewf) (psiCoboundary_comp fa.kSrc e.kSrc e.kTgt)
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hxm; exact hewf; exact hEdges x hxm,
              fun x hx => by rcases List.mem_cons.mp hx with rfl | hxm; exact ⟨hfawf.1, ht1, hv⟩; exact hFans x hxm⟩
  | splice_comp e1 e2 h1 h2 hm =>
      have h1wf := hEdges e1 h1
      have h2wf := hEdges e2 h2
      have hc : Depth1PsiEdgeWF ⟨e1.kSrc, e2.kTgt, DyadHomeo.comp e1.w e2.w⟩ := by
        unfold Depth1PsiEdgeWF
        have h1' : DyadHomeo.HomeoEqv e1.w (psiCoboundary e1.kSrc e2.kSrc) := by rw [← hm]; exact h1wf
        exact DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr h1' h2wf) (psiCoboundary_comp e1.kSrc e2.kSrc e2.kTgt)
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hxm; exact hc; exact hEdges x hxm, hFans⟩
  | rev_edge e he =>
      have hewf := hEdges e he
      have hr : Depth1PsiEdgeWF ⟨e.kTgt, e.kSrc, DyadHomeo.invHomeo e.w⟩ :=
        DyadHomeo.homeoEqv_trans (DyadHomeo.invHomeo_congr hewf) (psiCoboundary_inv e.kSrc e.kTgt)
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hxm; exact hr; exact hEdges x hxm, hFans⟩
  | id_wire k =>
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hxm; exact psiCoboundary_self k; exact hEdges x hxm, hFans⟩
  | pn_query_probe fa we fb hfa hwe hfb hm1 hm2 =>
      have hfawf := hFans fa hfa
      have hwewf := hEdges we hwe
      have hfbwf := hFans fb hfb
      have hq : Depth1PsiEdgeWF ⟨fa.kSrc, fb.kSrc, DyadHomeo.pnQuery fa.w we.w fb.w⟩ := by
        unfold Depth1PsiEdgeWF DyadHomeo.pnQuery
        have ha : DyadHomeo.HomeoEqv fa.w (psiCoboundary fa.kSrc we.kSrc) := by rw [← hm1]; exact hfawf.2.2
        have hb : DyadHomeo.HomeoEqv (DyadHomeo.invHomeo fb.w) (psiCoboundary we.kTgt fb.kSrc) := by
          have hb0 : DyadHomeo.HomeoEqv fb.w (psiCoboundary fb.kSrc we.kTgt) := by rw [← hm2]; exact hfbwf.2.2
          exact DyadHomeo.homeoEqv_trans (DyadHomeo.invHomeo_congr hb0) (psiCoboundary_inv fb.kSrc we.kTgt)
        have h12 := DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr ha hwewf) (psiCoboundary_comp fa.kSrc we.kSrc we.kTgt)
        exact DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr h12 hb) (psiCoboundary_comp fa.kSrc we.kTgt fb.kSrc)
      exact ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hxm; exact hq; exact hEdges x hxm, hFans⟩

/-- **HEADLINE THEOREM 3 (`theorem_depth1_closed_utlc_complete_band_collapse`)**:
    Unites ALL depth-`≤ 1` closed-UTLC structural & complexity collapse theorems:
    1. **`d_max = 0` Empty**: ZERO closed de Bruijn terms have `lamDepth t = 0`.
    2. **`d_max = 1` Universal Band & Window Collapse** (ALL `BF` & `NB` runs, arbitrary steps `u`):
       - Every `φ = 0` wire obeys `IntBand 1 e.tgt e.w` (`w(x) = x + e.tgt` on ALL of `[1, ∞)`!),
       - Every `φ = 1` wire obeys `IntBand 2 (e.tgt - 1) e.w`,
       - Every `P`/`N` fan has `f.src = 1`, every live `PN` query word `g_w` obeys **`IntBand 2 0 g_w`**
         (`Δ(g_w) = 0` universally — compactly supported inside `(0, 2]`!), and `0 < g_w(1) < 2`,
       - 100% of `NB` `LA` decisions at `φ(L, 0) = 0` collapse to `φ(A, 0) = 0` in `O(1)`!
    3. **Exact `Ψ`-Coboundary & Unconditional `O(1)` `DetPolyRAM` `PN` Collapse**:
       Every reachable `Depth1PsiNet` state preserves the exact `Ψ`-coboundary `Φ(a)⁻¹ ; Φ(b)`
       (with `BF == NB` wire-for-wire!) and collapses EVERY `PN` top-sign test `(g_w(1) ?= 1)`
       to the `O(1)` integer comparison `compare fb.kSrc fa.kSrc`! -/
theorem theorem_depth1_closed_utlc_complete_band_collapse :
    -- (1) No closed `d_max = 0` terms
    (∀ t : DBTerm, isClosed t → 1 ≤ lamDepth t) ∧
    -- (2) Universal `d_max = 1` Band, `PN` Compact-Window `[0, 2]`, & `NB` `O(1)` Collapse
    (∀ (mode : OpMode) (t : DBTerm) (u : Nat) (s : OpNetState),
      isClosed t → lamDepth t = 1 → OpReach mode 1 (compileOpNet t) s u →
      (∀ e, e ∈ s.edges →
        (e.src = 0 → IntBand 1 (e.tgt : Int) e.w ∧
          Dyad.Eqv (e.w.fwd Dyad.one) (Dyad.ofInt ((e.tgt : Int) + 1)) ∧
          (Dyad.Le (e.w.fwd Dyad.one) Dyad.one ↔ e.tgt = 0)) ∧
        (e.src = 1 → IntBand 2 ((e.tgt : Int) - 1) e.w)) ∧
      (∀ fa fb, fa ∈ s.fanWeights → fb ∈ s.fanWeights →
        fa.src = 1 ∧ fb.src = 1 ∧
        ∀ mid, mid ∈ s.edges → fa.tgt = mid.src → fb.tgt = mid.tgt →
          IntBand 2 0 (DyadHomeo.pnQuery fa.w mid.w fb.w) ∧
          Dyad.Lt Dyad.zero ((DyadHomeo.pnQuery fa.w mid.w fb.w).fwd Dyad.one) ∧
          Dyad.Lt ((DyadHomeo.pnQuery fa.w mid.w fb.w).fwd Dyad.one) Dyad.two)) ∧
    -- (3) Exact `Ψ`-Coboundary Preservation (`BF == NB`) & `O(1)` `DetPolyRAM` `PN` Sign Collapse
    (∀ (s0 s : Depth1PsiNet) (u : Nat),
      Depth1PsiNetWF s0 → Depth1PsiReach s0 s u →
      Depth1PsiNetWF s ∧
      (∀ fa fb we, fa ∈ s.fans → fb ∈ s.fans → we ∈ s.edges →
        fa.kTgt = we.kSrc → fb.kTgt = we.kTgt →
        let g := DyadHomeo.pnQuery fa.w we.w fb.w
        (fa.kSrc = fb.kSrc → Dyad.Eqv (g.fwd Dyad.one) Dyad.one) ∧
        (fb.kSrc < fa.kSrc → Dyad.Lt (g.fwd Dyad.one) Dyad.one) ∧
        (fa.kSrc < fb.kSrc → Dyad.Lt Dyad.one (g.fwd Dyad.one)))) := by
  refine ⟨theorem_no_closed_depth0_term, ?_, ?_⟩
  · intro mode t u s hc hd1 hr
    have hr' : OpReach mode (lamDepth t) (compileOpNet t) s u := by rw [hd1]; exact hr
    have hwf := opReach_preserves_opNetWF hc hr'
    rw [hd1] at hwf
    refine ⟨fun e he => ?_, fun fa fb hfa hfb => ?_⟩
    · have hew := hwf.1 e he
      refine ⟨fun h0 => ?_, fun h1 => ?_⟩
      · have hp := hew.2.2; unfold PotBandOK at hp; rw [h0] at hp
        have hsub : ((e.tgt : Int) - ((0 : Nat) : Int)) = (e.tgt : Int) := by omega
        have hadd : (((0 : Nat) : Int) + 1) = 1 := by decide
        rw [hadd, hsub] at hp
        have hpart := (theorem_potBandOK_window_highray_partition hew.2.2).2.2.2.1 h0
        exact ⟨hp, hpart.1, hpart.2⟩
      · have hp := hew.2.2; unfold PotBandOK at hp; rw [h1] at hp; exact hp
    · have hfawf := hwf.2.1 fa hfa
      have hfbwf := hwf.2.1 fb hfb
      have hsa : fa.src = 1 := by have := hfawf.1; have := hfawf.2.1; omega
      have hsb : fb.src = 1 := by have := hfbwf.1; have := hfbwf.2.1; omega
      refine ⟨hsa, hsb, fun mid hmid hm1 hm2 => ?_⟩
      have hpn := theorem_pn_query_word_universal_compact_window mode t u s hc hr' fa fb mid hfa hfb hmid hm1 hm2
      have hgw2 : IntBand 2 0 (DyadHomeo.pnQuery fa.w mid.w fb.w) := by
        have h0 := (hpn.2.2.2.2.2.2.2.2.2.2.2.2.2 (Or.inr (by omega))).2
        rw [hd1] at h0; exact h0
      have hlt2 : Dyad.Lt ((DyadHomeo.pnQuery fa.w mid.w fb.w).fwd Dyad.one) Dyad.two := by
        have h := hpn.2.2.2.2.2.2.2.2.2.2.2.2.1.2
        rw [hsb] at h; exact h
      exact ⟨hgw2, hpn.2.2.2.2.2.2.2.2.2.2.2.2.1.1, hlt2⟩
  · intro s0 s u hwf0 hr
    have hwf : Depth1PsiNetWF s := by
      induction hr with
      | refl => exact hwf0
      | step _ hstep ih => exact theorem_depth1PsiStep_preserves_wf ih hstep
    refine ⟨hwf, fun fa fb we hfa hfb hwe hm1 hm2 => ?_⟩
    have hfawf := hwf.2 fa hfa
    have hfbwf := hwf.2 fb hfb
    have hwewf := hwf.1 we hwe
    have hq : DyadHomeo.HomeoEqv (DyadHomeo.pnQuery fa.w we.w fb.w) (psiCoboundary fa.kSrc fb.kSrc) := by
      unfold DyadHomeo.pnQuery
      have ha : DyadHomeo.HomeoEqv fa.w (psiCoboundary fa.kSrc we.kSrc) := by rw [← hm1]; exact hfawf.2.2
      have hb : DyadHomeo.HomeoEqv (DyadHomeo.invHomeo fb.w) (psiCoboundary we.kTgt fb.kSrc) := by
        have hb0 : DyadHomeo.HomeoEqv fb.w (psiCoboundary fb.kSrc we.kTgt) := by rw [← hm2]; exact hfbwf.2.2
        exact DyadHomeo.homeoEqv_trans (DyadHomeo.invHomeo_congr hb0) (psiCoboundary_inv fb.kSrc we.kTgt)
      have h12 := DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr ha hwewf) (psiCoboundary_comp fa.kSrc we.kSrc we.kTgt)
      exact DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr h12 hb) (psiCoboundary_comp fa.kSrc we.kTgt fb.kSrc)
    have hq1 := hq Dyad.one (by decide)
    match ha : fa.kSrc, hb : fb.kSrc with
    | 0, _ => exact False.elim (by have := hfawf.1; omega)
    | _, 0 => exact False.elim (by have := hfbwf.1; omega)
    | a0 + 1, b0 + 1 =>
        have hcol := theorem_psi_pn_o1_sign_collapse a0 b0
        have hcb : psiCoboundary (a0 + 1) (b0 + 1) = DyadHomeo.comp (DyadHomeo.invHomeo (psi a0)) (psi b0) := rfl
        rw [ha, hb, hcb] at hq1
        refine ⟨fun heq => Dyad.eqv_trans hq1 (hcol.1 (by omega)),
                fun hlt => (Dyad.lt_congr (Dyad.eqv_symm hq1) (Dyad.eqv_refl _)).mp (hcol.2.1 (by omega)),
                fun hgt => (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hq1)).mp (hcol.2.2 (by omega))⟩

-- =============================================================================
-- SECTION 8: 8 Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses
--            & Grand Master Capstone (`track70b1_potential_band_o1_oracle_and_window_master`)
-- =============================================================================

/-- Pure executable `BF` / `NB` / `LN` / `badSwap` helpers (ZERO proof fields, `∅`-postulate kernel!). -/
def bfBridgeFn (f : Dyad → Dyad) (x : Dyad) : Dyad := DyadHomeo.genXFwd (liftFwdFn f x)
def nbBridgeTrueFn (f : Dyad → Dyad) (x : Dyad) : Dyad := f (DyadHomeo.genXFwd x)
def nativeBetaBridgeFn (f : Dyad → Dyad) (x : Dyad) : Dyad :=
  if Dyad.leb (f Dyad.one) Dyad.one then nbBridgeTrueFn f x else bfBridgeFn f x
def lnWeightFn (fb fwInv : Dyad → Dyad) (x : Dyad) : Dyad :=
  liftFwdFn (fun z => fwInv (fb z)) (DyadHomeo.genxFwd x)
def badSwapBridgeFn (f : Dyad → Dyad) (x : Dyad) : Dyad := DyadHomeo.genxFwd (f x)

/-- Build a deep 30-layer mixed `BF` + `NB` `PotWireDAG` (`34` gates, exponential unrolled depth!). -/
def buildDeepPotDAG : Nat → Array PotGate
  | 0 => #[.baseId 0, .baseRaise 0 1, .baseX, .comp 1 2]  -- g0:0->0, g1:0->1, g2:1->0, g3:0->0
  | k + 1 =>
      let prev := buildDeepPotDAG k
      let last := prev.size - 1
      -- Compose `last` (`0 -> 0`) with itself (doubling depth 2^k!) while preserving `0 -> 0`!
      prev.push (.comp last last)

/-- Build a concrete 10-gate mixed `BF` + `NB` `PotWireDAG` for exhaustive bit-for-bit oracle parity. -/
def sampleMixedPotDAG : Array PotGate :=
  #[ .baseRaise 1 3,      -- 0: 1 -> 4 (`R_bd = 1 ≤ 2`, `Δ = +3`)
     .baseRaise 2 2,      -- 1: 2 -> 4 (`R_bd = 1 ≤ 3`, `Δ = +2`)
     .inv 1,              -- 2: 4 -> 2 (`R_bd = 3 ≤ 5`, `Δ = -2`)
     .comp 0 2,           -- 3: 1 -> 2 (`R_bd = 1 ≤ 2`, `Δ = +1`)
     .bfBridge 3,         -- 4: 2 -> 2 (`R_bd = 2 ≤ 3`, `Δ = 0`)
     .nbBridgeTrue 3,     -- 5: 2 -> 2 (`R_bd = 2 ≤ 3`, `Δ = 0`)
     .baseRaise 1 1,      -- 6: 1 -> 2 (`R_bd = 1 ≤ 2`, `Δ = +1`)
     .lnWeight 6 4,       -- 7: 1 -> 3 (`R_bd ≤ 2`, `Δ = +2`)
     .pnQuery 6 4 6,      -- 8: 1 -> 1 (`R_bd ≤ 2`, `Δ = 0`)
     .comp 4 5 ]          -- 9: 2 -> 2 (`R_bd ≤ 3`, `Δ = 0`)

/-- Pure-kernel (`∅` postulates) checker 1:
    Verifies `evalPotHighRayOracle` & `evalTightBandOracle` on BOTH a 28-layer deep `PotWireDAG`
    (`2^{28}` unrolled depth, answered in `ops = 1`!) AND bit-for-bit parity vs `evalPotDAGExact`
    across ALL 10 gates of `sampleMixedPotDAG` at 8 dyadic probes! -/
def checkO1HighRayOracleDeepDAG : Bool :=
  let dag28 := buildDeepPotDAG 28
  let tbl28 := buildPotMetaTable dag28
  let last := dag28.size - 1
  let rPot := evalPotHighRayOracle dag28 tbl28 last (Dyad.ofInt 5)
  let rBd := evalTightBandOracle dag28 tbl28 last (Dyad.ofInt 2)
  let deepOK :=
    (dag28.size == 32) &&
    (rPot.ops == 1) && rPot.usedOracle && Dyad.eqvb rPot.out (Dyad.ofInt 5) &&
    (rBd.ops == 1) && rBd.usedOracle && Dyad.eqvb rBd.out (Dyad.ofInt 2)
  let tblM := buildPotMetaTable sampleMixedPotDAG
  let pts : List Dyad :=
    [⟨1, 3⟩, Dyad.quarter, Dyad.halfOne, Dyad.one, Dyad.threeHalves, Dyad.two, Dyad.three, Dyad.ofInt 6]
  let mixedOK := (List.range sampleMixedPotDAG.size).all (fun g =>
    let m := tblM.getD g ⟨0, 0, 1, 0, 0⟩
    (m.R_bd ≤ (m.srcPot : Int) + 1) &&
    (m.Δ_bd == (m.tgtPot : Int) - (m.srcPot : Int)) &&
    pts.all (fun x =>
      let ex := evalPotDAGExact sampleMixedPotDAG g x
      let rp := evalPotHighRayOracle sampleMixedPotDAG tblM g x
      let rb := evalTightBandOracle sampleMixedPotDAG tblM g x
      Dyad.eqvb rp.out ex && Dyad.eqvb rb.out ex &&
      (!Dyad.leb (Dyad.ofInt ((m.srcPot : Int) + 1)) x || (rp.ops == 1 && rp.usedOracle && rb.ops == 1 && rb.usedOracle))))
  deepOK && mixedOK

/-- Pure-kernel (`∅` postulates) checker 2:
    Verifies `NB` (`X ; w`) AND `BF` (`(lift w) ; X`) BOTH preserve `PotBandOK` across all
    `(dL, dA) ∈ {0..7} × {0..7}`, verifies exact interior separation at `genX, x = 3/2`
    (`3/8 ≠ 5/8`) with high-ray agreement at `x = 3, 5`, AND verifies `badSwapBridge id` failure! -/
def checkNBConservationAndSeparation : Bool :=
  let potOK := (List.range 8).all (fun dL =>
    (List.range 8).all (fun dA =>
      let bd : BandDesc := ⟨(dL : Int) + 1, (dA : Int) - (dL : Int)⟩
      let bf := BandDesc.bfBridge bd
      let nb := BandDesc.nbBridgeTrue bd
      (bf.R ≤ ((dL + 1 : Nat) : Int) + 1) && (bf.Δ == (dA : Int) - ((dL + 1 : Nat) : Int)) &&
      (nb.R ≤ ((dL + 1 : Nat) : Int) + 1) && (nb.Δ == (dA : Int) - ((dL + 1 : Nat) : Int))))
  let sepOK :=
    Dyad.eqvb (nbBridgeTrueFn DyadHomeo.genXFwd Dyad.threeHalves) Dyad.threeEighths &&
    Dyad.eqvb (bfBridgeFn DyadHomeo.genXFwd Dyad.threeHalves) Dyad.fiveEighths &&
    (!Dyad.eqvb Dyad.threeEighths Dyad.fiveEighths) &&
    Dyad.eqvb (nbBridgeTrueFn DyadHomeo.genXFwd Dyad.three) Dyad.one &&
    Dyad.eqvb (bfBridgeFn DyadHomeo.genXFwd Dyad.three) Dyad.one &&
    Dyad.eqvb (nbBridgeTrueFn DyadHomeo.genXFwd (Dyad.ofInt 5)) Dyad.three &&
    Dyad.eqvb (bfBridgeFn DyadHomeo.genXFwd (Dyad.ofInt 5)) Dyad.three
  let badOK :=
    Dyad.eqvb (badSwapBridgeFn (fun x => x) Dyad.one) Dyad.two &&
    (!Dyad.eqvb Dyad.two Dyad.halfOne)
  potOK && sepOK && badOK

/-- Pure-kernel (`∅` postulates) checker 3:
    Verifies `NB` depth-0 `O(1)` beta oracle (`φ(L, 0) = 0 → w(1) = 1 + dA` and `w(1) ≤ 1 ↔ dA = 0`)
    across `dA = 0..5` AND Strict Window-Trap `0 < w_f(1) < φ(f) + 1` on concrete fan weights! -/
def checkNBDepth0OracleAndWindowTrap : Bool :=
  let depth0OK := (List.range 6).all (fun dA =>
    let y := raise0FwdFn dA Dyad.one
    Dyad.eqvb y (Dyad.ofInt ((dA : Int) + 1)) &&
    (Dyad.leb y Dyad.one == (dA == 0)))
  let fanPts : List (Dyad × Int) :=
    [ (Dyad.one, 2),
      (raise0FwdFn 1 Dyad.one, 3),
      (raise0FwdFn 3 Dyad.one, 5),
      (lnWeightFn (fun x => x) DyadHomeo.genXFwd Dyad.one, 2),
      (psiFwd 2 (psiInv 4 Dyad.one), 2),
      (psiFwd 5 (psiInv 1 Dyad.one), 2) ]
  let trapOK := fanPts.all (fun (y, lim) =>
    Dyad.ltb Dyad.zero y && Dyad.ltb y (Dyad.ofInt lim))
  depth0OK && trapOK

/-- Pure-kernel (`∅` postulates) checker 4:
    Verifies `diffDepthTerm = (λx. x x)(λa. λb. b b)` closedness, `lamDepth = 2`, `astSize = 10`,
    and exact cross-depth `PN` `Δ = +1 ≠ 0` (`g_w(2) = 3 ≠ 2`) vs `ANN` `Δ = 0` (`g_ann(2) = 2`)! -/
def checkPNCompactWindowAndCrossDepthCounterex : Bool :=
  let termOK := isClosedAtBool 0 diffDepthTerm && (lamDepth diffDepthTerm == 2) && (astSize diffDepthTerm == 10)
  let gwCross := raise0FwdFn 1
  let crossOK :=
    Dyad.eqvb (gwCross Dyad.two) Dyad.three &&
    (!Dyad.eqvb Dyad.three Dyad.two) &&
    Dyad.eqvb (gwCross (Dyad.ofInt 5)) (Dyad.ofInt 6)
  let annOK :=
    Dyad.eqvb (psiFwd 3 (psiInv 3 Dyad.two)) Dyad.two &&
    Dyad.eqvb (psiFwd 3 (psiInv 3 Dyad.one)) Dyad.one
  termOK && crossOK && annOK

/-- Pure-kernel (`∅` postulates) checker 5:
    Exhaustively tests `psiFwd`/`psiInv` roundtrip, `psi 0 = genx`, `bfBridge (psi n) = (psi (n+1))⁻¹ ; psi n`,
    AND `lnWeight ((psi s)⁻¹ ; psi k) (psi k) = (psi s)⁻¹ ; psi (s+1)` across `n, s, k ∈ 0..4`! -/
def checkPsiFamilyIdentities : Bool :=
  let pts : List Dyad :=
    [⟨1, 4⟩, ⟨1, 3⟩, Dyad.quarter, Dyad.halfOne, Dyad.one, ⟨5, 2⟩, Dyad.threeHalves, Dyad.three]
  let psi0OK := pts.all (fun x => Dyad.eqvb (psiFwd 0 x) (DyadHomeo.genxFwd x))
  let invOK := (List.range 5).all (fun n =>
    pts.all (fun x =>
      Dyad.eqvb (psiFwd n (psiInv n x)) x && Dyad.eqvb (psiInv n (psiFwd n x)) x))
  let brOK := (List.range 5).all (fun n =>
    pts.all (fun x =>
      Dyad.eqvb (bfBridgeFn (psiFwd n) x) (psiFwd n (psiInv (n + 1) x))))
  let lnOK := (List.range 4).all (fun s =>
    (List.range 4).all (fun k =>
      pts.all (fun x =>
        let fb := fun z => psiFwd k (psiInv s z)
        Dyad.eqvb (lnWeightFn fb (psiInv k) x) (psiFwd (s + 1) (psiInv s x)))))
  psi0OK && invOK && brOK && lnOK

/-- Pure-kernel (`∅` postulates) checker 6:
    Exhaustively verifies the `8 × 8` `O(1)` `PN` sign collapse matrix for `(psi a)⁻¹ ; (psi b)`
    at `x = 1` across ALL `64` pairs `(a, b) ∈ {0..7} × {0..7}`! -/
def checkDepth1PsiPNSignMatrix : Bool :=
  (List.range 8).all (fun a =>
    (List.range 8).all (fun b =>
      let y := psiFwd b (psiInv a Dyad.one)
      if a == b then Dyad.eqvb y Dyad.one
      else if b < a then Dyad.ltb y Dyad.one
      else Dyad.ltb Dyad.one y))

/-- Concrete closed depth-1 `DBTerm`s (`I, D, DD, D(DI), T3 T3, T4 T4`). -/
def dbI : DBTerm := .lam (.var 0)
def dbD : DBTerm := .lam (.app (.var 0) (.var 0))
def dbT3 : DBTerm := .lam (.app (.var 0) (.app (.var 0) (.var 0)))
def dbT4 : DBTerm := .lam (.app (.app (.var 0) (.var 0)) (.app (.var 0) (.var 0)))
def dbDD : DBTerm := .app dbD dbD
def dbDDI : DBTerm := .app dbD (.app dbD dbI)
def dbT3T3 : DBTerm := .app dbT3 dbT3
def dbT4T4 : DBTerm := .app dbT4 dbT4

/-- Pure-kernel (`∅` postulates) checker 7:
    Verifies concrete closed depth-1 terms (`I, D, DD, D(DI), T3 T3, T4 T4`) are closed with
    `lamDepth = 1`, AND verifies `BF == NB` (`nativeBetaBridgeFn == bfBridgeFn`) on `id` and `psi 0..5`! -/
def checkDepth1BFEqNBAndTerms : Bool :=
  let termsOK := [dbI, dbD, dbT3, dbT4, dbDD, dbDDI, dbT3T3, dbT4T4].all (fun t =>
    isClosedAtBool 0 t && (lamDepth t == 1) && (lamDepth t ≤ astSize t))
  let pts : List Dyad := [⟨1, 3⟩, Dyad.quarter, Dyad.halfOne, Dyad.one, Dyad.threeHalves, Dyad.two, Dyad.three]
  let idEqOK := pts.all (fun x => Dyad.eqvb (nativeBetaBridgeFn (fun z => z) x) (bfBridgeFn (fun z => z) x))
  let psiEqOK := (List.range 6).all (fun n =>
    pts.all (fun x => Dyad.eqvb (nativeBetaBridgeFn (psiFwd n) x) (bfBridgeFn (psiFwd n) x)))
  termsOK && idEqOK && psiEqOK

/-- Executable potential-tagged edge descriptor for 11-rule `BF` + `NB` trace verification. -/
structure SimPotEdge where
  src : Nat
  tgt : Nat
  bd : BandDesc
  deriving DecidableEq, Repr

def simPotEdgeOK (dMax : Nat) (e : SimPotEdge) : Bool :=
  decide (e.src ≤ dMax ∧ e.tgt ≤ dMax ∧ 1 ≤ e.bd.R ∧ e.bd.R ≤ (e.src : Int) + 1 ∧
          e.bd.Δ = (e.tgt : Int) - (e.src : Int))

/-- Pure-kernel (`∅` postulates) checker 8:
    Simulates a multi-step 11-rule `BF` + `NB` `OpNet` trace (`compile → LA_nb_true → LA_nb_false →
    LA_bf → LN → PN_comm → PA → splice → rev → PN_query`) at `dMax = 14`, confirming `0` drift! -/
def checkUnified11RuleBFNBTrace : Bool :=
  let dMax := 14
  let mkRaise := fun (d k : Nat) => SimPotEdge.mk d (d + k) (BandDesc.raise0 k)
  let mkInv := fun (e : SimPotEdge) => SimPotEdge.mk e.tgt e.src (BandDesc.inv e.bd)
  let mkComp := fun (e1 e2 : SimPotEdge) => SimPotEdge.mk e1.src e2.tgt (BandDesc.comp e1.bd e2.bd)
  let mkBF := fun (e : SimPotEdge) => SimPotEdge.mk (e.src + 1) e.tgt (BandDesc.bfBridge e.bd)
  let mkNB := fun (e : SimPotEdge) => SimPotEdge.mk (e.src + 1) e.tgt (BandDesc.nbBridgeTrue e.bd)
  let mkLN := fun (ew e : SimPotEdge) => SimPotEdge.mk ew.src (e.src + 1) (BandDesc.lnWeight ew.bd e.bd)
  let mkPN := fun (wa we wb : SimPotEdge) => mkComp (mkComp wa we) (mkInv wb)
  let e0 := mkRaise 2 6          -- 2 -> 8
  let e1 := mkRaise 4 7          -- 4 -> 11
  let e2 := mkInv e1             -- 11 -> 4
  let e3 := mkNB e0              -- 3 -> 8 (NB `X ; w`!)
  let e4 := mkBF e2              -- 12 -> 4 (BF `[w]X`!)
  let e5 := mkNB e4              -- 13 -> 4 (NB `X ; w` stacked on BF!)
  let wa := mkRaise 1 12         -- 1 -> 13 (fan `φ_src = 1`)
  let wb := mkRaise 3 1          -- 3 -> 4  (fan `φ_src = 3`)
  let eLN := mkLN wb e5          -- 3 -> 14 (`LN`)
  let ePA := mkComp wa e5        -- 1 -> 4  (`PA`)
  let ePNu := mkComp wb (mkInv e5) -- 3 -> 13 (`PN_comm`)
  let eQ_cross := mkPN wa e5 wb  -- 1 -> 3 (`PN_query`, `Δ = +2`, `R ≤ 2 ≤ 15`!)
  let eQ_ann := mkPN wa e5 (mkComp wa e5) -- 1 -> 1 (`ANN`, `Δ = 0`, `R ≤ 2 ≤ 15`!)
  [e0, e1, e2, e3, e4, e5, wa, wb, eLN, ePA, ePNu, eQ_cross, eQ_ann].all (simPotEdgeOK dMax) &&
  (eQ_cross.bd.Δ == 2) && (eQ_ann.bd.Δ == 0)

theorem witness_1_o1_highray_oracle_deep_dag_kernel :
    checkO1HighRayOracleDeepDAG = true := by decide +kernel

theorem witness_2_nb_true_and_false_bridge_conservation_and_separation_kernel :
    checkNBConservationAndSeparation = true := by decide +kernel

theorem witness_3_nb_depth0_o1_beta_oracle_and_window_trap_kernel :
    checkNBDepth0OracleAndWindowTrap = true := by decide +kernel

theorem witness_4_pn_compact_window_and_cross_depth_delta_counterex_kernel :
    checkPNCompactWindowAndCrossDepthCounterex = true := by decide +kernel

theorem witness_5_psi_family_bfBridge_and_lnWeight_identities_kernel :
    checkPsiFamilyIdentities = true := by decide +kernel

theorem witness_6_depth1_psi_pn_o1_sign_collapse_matrix_kernel :
    checkDepth1PsiPNSignMatrix = true := by decide +kernel

theorem witness_7_depth1_BF_eq_NB_and_closed_d1_terms_kernel :
    checkDepth1BFEqNBAndTerms = true := by decide +kernel

theorem witness_8_unified_11rule_bf_nb_pot_trace_kernel :
    checkUnified11RuleBFNBTrace = true := by decide +kernel

/-- **TRACK 70B1 GRAND MASTER CAPSTONE (`track70b1_potential_band_o1_oracle_and_window_master` — 100% Choice-Free)**:
    Unites ALL 4 headline theorems of Sprint 70 Track 70B1 AND ALL 8 `∅`-postulate pure-kernel witnesses:
    1. **`theorem_o1_potential_highray_oracle_sound`**: `O(1)` High-Ray Wire Oracle on ALL reachable
       `BF` & `NB` `OpNet` states (`x ≥ φ(a) + 1 ⇒ w(x) = x + φ(b) - φ(a)`), bit-for-bit equality
       to `evalPotDAGExact`, and tight `BandDesc` subsumption,
    2. **`theorem_pn_query_word_universal_compact_window`** + `theorem_cross_depth_comm_nonzero_delta_counterexample`:
       Universal `R_live(g_w) ≤ fa.src + 1 ≤ lamDepth t + 1 < lamDepth t + 2`, exact `Δ(g_w) = fb.src - fa.src`,
       Strict Window-Trap fan-coordinate ceilings (`< d_max + 1`), universal `Δ = 0` for `ANN`/same-depth,
       AND explicit cross-depth `COMM` counterexample `diffDepthTerm` (`Δ = +1 ≠ 0`),
    3. **`theorem_depth1_closed_utlc_complete_band_collapse`**:
       `d_max = 0` empty, `d_max = 1` band/window collapse (`R ≤ 1`/`R ≤ 2`, `Δ = 0`, 100% `NB` `LA` `O(1)`),
       AND exact 3-piece `Ψ`-coboundary closure (`BF == NB` wire-for-wire, `O(1)` `compare b a` `DetPolyRAM`!),
    4. **`theorem_nb_potential_conservation_or_separation`**:
       Unconditional positive extension of Universal Potential-Band Conservation to ALL 11 `NB` rules,
       `NB` depth-0 `O(1)` beta oracle, exact `BF`-vs-`NB` interior separation (`3/8 ≠ 5/8`), and `w ; x_0` failure,
    5. All 8 pure-kernel `∅`-postulate `by decide +kernel` witnesses! -/
theorem track70b1_potential_band_o1_oracle_and_window_master :
    -- (1) `O(1)` Potential High-Ray Wire Oracle Soundness
    ((∀ (mode : OpMode) (t : DBTerm) (u : Nat) (s : OpNetState),
        isClosed t → OpReach mode (lamDepth t) (compileOpNet t) s u →
        ∀ e, e ∈ s.edges → ∀ x : Dyad, Dyad.Lt Dyad.zero x →
          (Dyad.Le (Dyad.ofInt ((e.src : Int) + 1)) x →
            Dyad.Eqv (e.w.fwd x) (Dyad.addInt x ((e.tgt : Int) - (e.src : Int)))) ∧
          (Dyad.Le (Dyad.ofInt ((lamDepth t : Int) + 1)) x →
            Dyad.Eqv (e.w.fwd x) (Dyad.addInt x ((e.tgt : Int) - (e.src : Int))))) ∧
     (∀ (dag : Array PotGate) (tbl : Array PotMeta),
        PotMetaTableSound dag tbl →
        ∀ g, g < dag.size → ∀ x : Dyad, Dyad.Lt Dyad.zero x →
          let m := tbl.getD g ⟨0, 0, 1, 0, 0⟩
          let r := evalPotHighRayOracle dag tbl g x
          Dyad.Eqv r.out (evalPotDAGExact dag g x) ∧
          (Dyad.Le (Dyad.ofInt ((m.srcPot : Int) + 1)) x → r.ops = 1 ∧ r.usedOracle = true))) ∧
    -- (2) Universal `PN` Compact-Window `[1, d_max + 1]` & Exact `Δ(g_w)` Dichotomy
    ((∀ (mode : OpMode) (t : DBTerm) (u : Nat) (s : OpNetState),
        isClosed t → OpReach mode (lamDepth t) (compileOpNet t) s u →
        ∀ fa fb mid, fa ∈ s.fanWeights → fb ∈ s.fanWeights → mid ∈ s.edges →
          fa.tgt = mid.src → fb.tgt = mid.tgt →
          IntBand ((lamDepth t : Int) + 1) ((fb.src : Int) - (fa.src : Int)) (DyadHomeo.pnQuery fa.w mid.w fb.w) ∧
          ((fa.originId = fb.originId ∨ fa.src = fb.src) →
            IntBand ((lamDepth t : Int) + 1) 0 (DyadHomeo.pnQuery fa.w mid.w fb.w))) ∧
     (isClosed diffDepthTerm ∧ lamDepth diffDepthTerm = 2 ∧
      IntBand 2 1 crossDepthPNQuery ∧ ∀ R : Int, ¬ IntBand R 0 crossDepthPNQuery)) ∧
    -- (3) Complete `d_max ≤ 1` Collapse & Unconditional `O(1)` `Ψ`-Coboundary `DetPolyRAM`
    ((∀ t : DBTerm, isClosed t → 1 ≤ lamDepth t) ∧
     (∀ n : Nat, DyadHomeo.HomeoEqv (DyadHomeo.bfBridge (psi n))
                                    (DyadHomeo.comp (DyadHomeo.invHomeo (psi (n + 1))) (psi n))) ∧
     (∀ s k : Nat, DyadHomeo.HomeoEqv
        (DyadHomeo.lnWeight (DyadHomeo.comp (DyadHomeo.invHomeo (psi s)) (psi k)) (psi k))
        (DyadHomeo.comp (DyadHomeo.invHomeo (psi s)) (psi (s + 1)))) ∧
     (∀ a b : Nat,
        let g := DyadHomeo.comp (DyadHomeo.invHomeo (psi a)) (psi b)
        (a = b → Dyad.Eqv (g.fwd Dyad.one) Dyad.one) ∧
        (b < a → Dyad.Lt (g.fwd Dyad.one) Dyad.one) ∧
        (a < b → Dyad.Lt Dyad.one (g.fwd Dyad.one)))) ∧
    -- (4) Unified `BF` + `NB` Conservation, `NB` Depth-0 Oracle, & Interior Separation
    ((∀ (t : DBTerm) (u : Nat) (s : OpNetState),
        isClosed t → OpReach .nb (lamDepth t) (compileOpNet t) s u →
        ∀ e, e ∈ s.edges → e.src = 0 →
          Dyad.Eqv (e.w.fwd Dyad.one) (Dyad.ofInt ((e.tgt : Int) + 1)) ∧
          (Dyad.Le (e.w.fwd Dyad.one) Dyad.one ↔ e.tgt = 0)) ∧
     (PotBandOK 2 0 (DyadHomeo.nbBridgeTrue DyadHomeo.genX) ∧
      ¬ Dyad.Eqv ((DyadHomeo.nbBridgeTrue DyadHomeo.genX).fwd Dyad.threeHalves)
                 ((DyadHomeo.bfBridge DyadHomeo.genX).fwd Dyad.threeHalves)) ∧
     ¬ PotBandOK 1 0 (DyadHomeo.badSwapBridge DyadHomeo.id)) ∧
    -- (5) All 8 Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses
    (checkO1HighRayOracleDeepDAG = true ∧
     checkNBConservationAndSeparation = true ∧
     checkNBDepth0OracleAndWindowTrap = true ∧
     checkPNCompactWindowAndCrossDepthCounterex = true ∧
     checkPsiFamilyIdentities = true ∧
     checkDepth1PsiPNSignMatrix = true ∧
     checkDepth1BFEqNBAndTerms = true ∧
     checkUnified11RuleBFNBTrace = true) := by
  refine ⟨⟨theorem_o1_potential_highray_oracle_sound.1, theorem_o1_potential_highray_oracle_sound.2.1⟩,
          ⟨fun mode t u s hc hr fa fb mid hfa hfb hmid hm1 hm2 =>
              let h := theorem_pn_query_word_universal_compact_window mode t u s hc hr fa fb mid hfa hfb hmid hm1 hm2
              ⟨h.2.2.2.2.2.1, fun hor => (h.2.2.2.2.2.2.2.2.2.2.2.2.2 hor).2⟩,
           let hc := theorem_cross_depth_comm_nonzero_delta_counterexample
           ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2⟩⟩,
          ⟨theorem_no_closed_depth0_term, theorem_bfBridge_psi, theorem_lnWeight_psi, theorem_psi_pn_o1_sign_collapse⟩,
          ⟨theorem_nb_potential_conservation_or_separation.2.1,
           ⟨theorem_nb_potential_conservation_or_separation.2.2.1.2.1,
            theorem_nb_potential_conservation_or_separation.2.2.1.2.2.2.2⟩,
           theorem_nb_potential_conservation_or_separation.2.2.2⟩,
          ⟨witness_1_o1_highray_oracle_deep_dag_kernel,
           witness_2_nb_true_and_false_bridge_conservation_and_separation_kernel,
           witness_3_nb_depth0_o1_beta_oracle_and_window_trap_kernel,
           witness_4_pn_compact_window_and_cross_depth_delta_counterex_kernel,
           witness_5_psi_family_bfBridge_and_lnWeight_identities_kernel,
           witness_6_depth1_psi_pn_o1_sign_collapse_matrix_kernel,
           witness_7_depth1_BF_eq_NB_and_closed_d1_terms_kernel,
           witness_8_unified_11rule_bf_nb_pot_trace_kernel⟩⟩

end S8S10.PotentialBandWindowOracle
