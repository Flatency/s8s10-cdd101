/-!
# Sprint 70 — Track 70K1 (`s8s10-cdd101`):
# The `bfBridge` High-Ray Annihilation Theorem (`1 + w⁻¹(1)` Cutoff Reset Law),
# Sub-Unit Blindness Kernel, & `BF`-vs-`NB` Register Erasure Dichotomy

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside imports (`Init`-only)
- ZERO forbidden tokens across BOTH code AND comments
- 100% constructive across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all 8 pure-kernel `by decide +kernel` witnesses depend on ZERO
   foundational postulates (`∅`)).

### Exact S8S10 Orientation & Complete Algebraic Architecture
In exact S8S10 Thompson-`F` semantics (`general.py`, `skip.py`, `OpenBoxLiftBandMonoid.lean`,
`PotentialBandWindowOracle.lean`, `NBvsBFPSPACEDichotomy.lean`):
- Diagrammatic left-to-right composition: `(f ; g)(x) = g(f(x))`.
- Generator `X` (`genX`): `x ↦ x/2` on `(0, 2]`, `x ↦ x - 1` on `(2, ∞)`.
- Inverse generator `x_0 = X⁻¹` (`genx`): `x ↦ 2x` on `(0, 1]`, `x ↦ x + 1` on `(1, ∞)`.
- Right-shift lift `[w]` (`lift w`): `x ↦ x` on `(0, 1]`, `x ↦ 1 + w(x - 1)` on `(1, ∞)`.
- Exact Beta-Free (`BF`) bridge: `bfBridge w = [w] ; X`.
- Exact Native-Beta (`NB`, `w(1) ≤ 1`) bridge: `nbBridgeTrue w = X ; w`.
- Exact Case-1 Relative `BF` Bridge Factor: `relBridge w = [w] ; X ; w⁻¹ = bfBridge w ; w⁻¹`,
  giving the exact universal factorization `bfBridge w ≈ relBridge w ; w`.
- Exact Case-2 Dual Bridge Factor: `dualBridge w = w⁻¹ ; x_0 ; [w] = (relBridge w⁻¹)⁻¹`.
- Exact `BF`-vs-`NB` Right & Left Gauge Discrepancies:
  `gaugeR w = (nbBridgeTrue w)⁻¹ ; bfBridge w = dualBridge w ; X`,
  `gaugeL w = bfBridge w ; (nbBridgeTrue w)⁻¹ = relBridge w ; x_0`.

### Six Headline Theorems Machine-Verified Universally Over Arbitrary `w : DyadHomeo`
1. **`theorem_bfBridge_universal_highray_annihilation`**:
   - Exact 3-region piecewise law of bare `bfBridge w`: `x/2` on `(0, 1]`,
     `(1 + w(x - 1))/2` on `(1, 1 + w⁻¹(1)]`, and `w(x - 1)` on `[1 + w⁻¹(1), ∞)`
     (with `(bfBridge w)⁻¹(1) = 1 + w⁻¹(1)` and `(bfBridge w)(1) = 1/2`),
   - **Case 1 High-Ray Annihilation**: `∀ x ≥ 1 + w⁻¹(1), (relBridge w)(x) = x - 1`
     and `∀ x ≥ max(2, 1 + w⁻¹(1)), (gaugeL w)(x) = x`,
   - **Case 2 High-Ray Annihilation**: `∀ x ≥ w(1), (dualBridge w)(x) = x + 1`
     and `∀ x ≥ max(1, w(1)), (gaugeR w)(x) = x`,
   - Exact factorization & inverse duality: `bfBridge w ≈ relBridge w ; w`,
     `bfBridge w ≈ nbBridgeTrue w ; gaugeR w`, `(relBridge w)⁻¹ ≈ dualBridge w⁻¹`.
2. **`theorem_bfBridge_subunit_blindness_invariance`**:
   - Case 1: Any `w₁, w₂` agreeing on `{t > 0 | w₁(t) ≤ 1 ∨ w₂(t) ≤ 1}` (proved equivalent
     to `w₁⁻¹ = w₂⁻¹` on `(0, 1]`) satisfy `relBridge w₁ ≈ relBridge w₂` and
     `gaugeL w₁ ≈ gaugeL w₂` identically everywhere on `(0, ∞)`!
   - Case 2: Any `w₁, w₂` agreeing on `(0, 1]` satisfy `dualBridge w₁ ≈ dualBridge w₂` and
     `gaugeR w₁ ≈ gaugeR w₂` identically everywhere on `(0, ∞)`!
   - Bare `bfBridge`: universally `bfBridge w₁ x = bfBridge w₂ x = x/2` for all `x ∈ (0, 1]`.
3. **`theorem_bfBridge_highband_gauge_invariance`**:
   - Fundamental Thompson-`F` relation `lift (lift g) ; X ≈ X ; lift g`,
   - Pure group-algebra kernel: for EVERY `w, h` with `FixesSubUnit h` (`∀ t ∈ (0, 1], h(t) = t`,
     in particular `h = lift g` for arbitrary `g : DyadHomeo`):
     `relBridge (w ; h) ≈ relBridge w`, `gaugeL (w ; h) ≈ gaugeL w`,
     `dualBridge (h ; w) ≈ dualBridge w`, and `gaugeR (h ; w) ≈ gaugeR w`!
   - Exact high-band commutation for bare `bfBridge`:
     `bfBridge (w ; lift g) ≈ bfBridge w ; lift g` and
     `bfBridge (lift g ; w) ≈ lift (lift g) ; bfBridge w`.
4. **`theorem_bfBridge_vs_nbBridge_erasure_dichotomy`**:
   - **High-band `(1, 2)` register `highBump = lift bumpBF1`**: annihilated by `relBridge`
     and `gaugeR`, yet faithfully preserved by `nbBridgeTrue` (explicit witness `x = 9/4`:
     `11/8 ≠ 5/4`) AND shifted by bare `bfBridge`!
   - **Sub-unit `(0, 1)` `68B6` `TQBF` register `V` (`FixesGeOne V`, e.g. `bumpBF1`, `gBFLW`)**:
     `bfBridge w` universally erases `w` under conjugation (`conj V (bfBridge w) ≈ dOp V`)
     and on `(0, 1]` (`bfBridge bumpBF1 (1/2) = 1/4 = bfBridge id (1/2)`), whereas
     `nbBridgeTrue w` faithfully conjugates by `w` (`conj V (nbBridgeTrue w) ≈ conj (dOp V) w`,
     separated at `w = genX, x = 1/16`: `3/32 ≠ 1/16`) and exposes `bumpBF1` at `x = 1/2`
     (`3/8 ≠ 1/4`)!
   - **Universal `w(1) ≤ 1` `FixesGeOne` Bridge Collapse**: `w(1) ≤ 1 → FixesGeOne (gaugeR w)`.
5. **`theorem_bfBridge_Rmin_reset_le_2_when_w1_ge_1`**:
   - Unconditional cutoff reset: `w(1) ≥ 1 → IntBand 2 (-1) (relBridge w) ∧ IntBand 2 0 (gaugeL w)`
     AND `w(1) ≤ 1 → IntBand 1 1 (dualBridge w) ∧ IntBand 1 0 (gaugeR w)`!
   - Sharp bare-`bfBridge` characterization + honest refutation:
     `IntBand 1 Δ w ∧ 0 ≤ Δ → IntBand 2 (Δ - 1) (bfBridge w)`, while `lift genx` satisfies
     `(lift genx)(1) = 1 ≥ 1` yet `¬ IntBand 2 0 (bfBridge (lift genx))` (witness `x = 5/2`: `2 ≠ 5/2`)!
6. **`theorem_bfBridge_truncation_sound`**:
   - Constructive `truncSubPreimage w` & `truncSubUnitDom w` endomorphisms,
   - Universal factorization soundness `bfBridge w ≈ relBridge (truncSubPreimage w) ; w`,
   - Online `raise0 m` Factorization Law (`∀ t ∈ (0, 2^{-m}], w(t) = 2^m t → bfBridge w ≈ relBridge (raise0 m) ; w`),
   - Executable `BF` `OpNet` wire-expression factorization bisimulation & `PN` top-sign soundness!
-/

namespace S8S10.BFBridgeHighRayAnnihilationLaw

-- =============================================================================
-- SECTION 1: Constructive Exact Dyadic Rationals `Dyad` (`Init`-only)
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
def eighth : Dyad := ⟨1, 3⟩
def sixteenth : Dyad := ⟨1, 4⟩
def threeEighths : Dyad := ⟨3, 3⟩
def threeQuarters : Dyad := ⟨3, 2⟩
def fiveQuarters : Dyad := ⟨5, 2⟩
def nineQuarters : Dyad := ⟨9, 2⟩
def elevenEighths : Dyad := ⟨11, 3⟩
def fiveHalves : Dyad := ⟨5, 1⟩
def three32 : Dyad := ⟨3, 5⟩
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
def ofInt (z : Int) : Dyad := ⟨z, 0⟩
def invPow2 (e : Nat) : Dyad := ⟨1, e⟩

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

def cmpSign (a b : Dyad) : Int :=
  if ltb a b then -1 else if eqvb a b then 0 else 1

theorem cmpSign_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    cmpSign a1 b1 = cmpSign a2 b2 := by
  unfold cmpSign
  have hlt : ltb a1 b1 = ltb a2 b2 := by
    cases h1 : ltb a1 b1 <;> cases h2 : ltb a2 b2
    · rfl
    · exact False.elim (lt_irrefl (lt_of_le_of_lt (ltb_false_iff.mp h1) ((lt_congr ha hb).mpr (ltb_true_iff.mp h2))))
    · exact False.elim (lt_irrefl (lt_of_le_of_lt (ltb_false_iff.mp h2) ((lt_congr ha hb).mp (ltb_true_iff.mp h1))))
    · rfl
  have heq : eqvb a1 b1 = eqvb a2 b2 := by
    cases h1 : eqvb a1 b1 <;> cases h2 : eqvb a2 b2
    · rfl
    · have h1' : ¬ Eqv a1 b1 := fun h => by rw [eqvb_true_iff.mpr h] at h1; cases h1
      exact False.elim (h1' (eqv_trans ha (eqv_trans (eqvb_true_iff.mp h2) (eqv_symm hb))))
    · have h2' : ¬ Eqv a2 b2 := fun h => by rw [eqvb_true_iff.mpr h] at h2; cases h2
      exact False.elim (h2' (eqv_trans (eqv_symm ha) (eqv_trans (eqvb_true_iff.mp h1) hb)))
    · rfl
  rw [hlt, heq]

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

theorem add_zero_left (a : Dyad) : Eqv (add zero a) a := by
  unfold Eqv add zero; dsimp only; simp

theorem sub_self_eqv_zero (a : Dyad) : Eqv (sub a a) zero := by
  unfold Eqv sub zero; dsimp only; simp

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
  have hpos : (0 : Int) < (2 ^ c.exp : Int) * (2 ^ c.exp : Int) :=
    Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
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
  have hpos : (0 : Int) < (2 ^ c.exp : Int) * (2 ^ c.exp : Int) :=
    Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
  constructor
  · intro h; exact int_mul_lt_cancel_right_pos hpos (by omega)
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h hpos; omega

theorem sub_lt_sub_right_iff (a b c : Dyad) : Lt (sub a c) (sub b c) ↔ Lt a b := by
  calc Lt (sub a c) (sub b c)
      ↔ Lt (add (sub a c) c) (add (sub b c) c) := (add_lt_add_right_iff _ _ _).symm
    _ ↔ Lt a b := lt_congr (sub_add_cancel a c) (sub_add_cancel b c)

theorem zero_lt_sub_iff (a b : Dyad) : Lt zero (sub b a) ↔ Lt a b := by
  calc Lt zero (sub b a)
      ↔ Lt (sub a a) (sub b a) := lt_congr (eqv_symm (sub_self_eqv_zero a)) (eqv_refl _)
    _ ↔ Lt a b := sub_lt_sub_right_iff a b a

theorem lt_add_of_pos_left {a b : Dyad} (ha : Lt zero a) : Lt b (add a b) :=
  (lt_congr (eqv_symm (add_zero_left b)) (eqv_refl _)).mpr ((add_lt_add_right_iff zero a b).mpr ha)

theorem add_pos {a b : Dyad} (ha : Lt zero a) (hb : Lt zero b) : Lt zero (add a b) :=
  lt_trans hb (lt_add_of_pos_left ha)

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

theorem addInt_add (a : Dyad) (k1 k2 : Int) :
    Eqv (addInt (addInt a k1) k2) (addInt a (k1 + k2)) := by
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

theorem addOne_le_addOne_iff (a b : Dyad) : Le (addOne a) (addOne b) ↔ Le a b :=
  (le_congr (eqv_symm (addInt_one_eqv_addOne a)) (eqv_symm (addInt_one_eqv_addOne b))).trans
    (addInt_le_addInt_iff a b 1)

theorem addOne_lt_addOne_iff (a b : Dyad) : Lt (addOne a) (addOne b) ↔ Lt a b :=
  (lt_congr (eqv_symm (addInt_one_eqv_addOne a)) (eqv_symm (addInt_one_eqv_addOne b))).trans
    (addInt_lt_addInt_iff a b 1)

theorem subOne_le_subOne_iff (a b : Dyad) : Le (subOne a) (subOne b) ↔ Le a b :=
  (le_congr (eqv_symm (addInt_negOne_eqv_subOne a)) (eqv_symm (addInt_negOne_eqv_subOne b))).trans
    (addInt_le_addInt_iff a b (-1))

theorem subOne_lt_subOne_iff (a b : Dyad) : Lt (subOne a) (subOne b) ↔ Lt a b :=
  (lt_congr (eqv_symm (addInt_negOne_eqv_subOne a)) (eqv_symm (addInt_negOne_eqv_subOne b))).trans
    (addInt_lt_addInt_iff a b (-1))

theorem addOne_subOne (a : Dyad) : Eqv (addOne (subOne a)) a := by
  unfold Eqv addOne subOne; dsimp only; congr 1; omega

theorem subOne_addOne (a : Dyad) : Eqv (subOne (addOne a)) a := by
  unfold Eqv addOne subOne; dsimp only; congr 1; omega

theorem addOne_le_iff (a b : Dyad) : Le (addOne a) b ↔ Le a (subOne b) := by
  calc Le (addOne a) b
      ↔ Le (addOne a) (addOne (subOne b)) := le_congr (eqv_refl _) (eqv_symm (addOne_subOne b))
    _ ↔ Le a (subOne b) := addOne_le_addOne_iff a (subOne b)

theorem le_addOne_iff (a b : Dyad) : Le a (addOne b) ↔ Le (subOne a) b := by
  calc Le a (addOne b)
      ↔ Le (addOne (subOne a)) (addOne b) := le_congr (eqv_symm (addOne_subOne a)) (eqv_refl _)
    _ ↔ Le (subOne a) b := addOne_le_addOne_iff (subOne a) b

theorem addOne_lt_iff (a b : Dyad) : Lt (addOne a) b ↔ Lt a (subOne b) := by
  calc Lt (addOne a) b
      ↔ Lt (addOne a) (addOne (subOne b)) := lt_congr (eqv_refl _) (eqv_symm (addOne_subOne b))
    _ ↔ Lt a (subOne b) := addOne_lt_addOne_iff a (subOne b)

theorem lt_addOne_iff (a b : Dyad) : Lt a (addOne b) ↔ Lt (subOne a) b := by
  calc Lt a (addOne b)
      ↔ Lt (addOne (subOne a)) (addOne b) := lt_congr (eqv_symm (addOne_subOne a)) (eqv_refl _)
    _ ↔ Lt (subOne a) b := addOne_lt_addOne_iff (subOne a) b

theorem one_lt_addOne_of_zero_lt {a : Dyad} (h : Lt zero a) : Lt one (addOne a) := by
  have he : Eqv (addOne zero) one := by decide
  exact (lt_congr he (eqv_refl _)).mp ((addOne_lt_addOne_iff zero a).mpr h)

theorem zero_lt_subOne_of_one_lt {a : Dyad} (h : Lt one a) : Lt zero (subOne a) := by
  have he : Eqv (subOne one) zero := by decide
  exact (lt_congr he (eqv_refl _)).mp ((subOne_lt_subOne_iff one a).mpr h)

theorem two_le_addOne_iff (a : Dyad) : Le two (addOne a) ↔ Le one a := by
  have he : Eqv (addOne one) two := by decide
  exact (le_congr (eqv_symm he) (eqv_refl _)).trans (addOne_le_addOne_iff one a)

theorem two_lt_addOne_iff (a : Dyad) : Lt two (addOne a) ↔ Lt one a := by
  have he : Eqv (addOne one) two := by decide
  exact (lt_congr (eqv_symm he) (eqv_refl _)).trans (addOne_lt_addOne_iff one a)

theorem addOne_le_two_iff (a : Dyad) : Le (addOne a) two ↔ Le a one := by
  have he : Eqv (addOne one) two := by decide
  exact (le_congr (eqv_refl _) (eqv_symm he)).trans (addOne_le_addOne_iff a one)

theorem one_lt_subOne_iff (a : Dyad) : Lt one (subOne a) ↔ Lt two a := by
  have he : Eqv (subOne two) one := by decide
  exact (lt_congr (eqv_symm he) (eqv_refl _)).trans (subOne_lt_subOne_iff two a)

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
  unfold Le half; dsimp only
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact ⟨int_mul_le_cancel_right_pos (by decide : (0 : Int) < 2),
         fun h => Int.mul_le_mul_of_nonneg_right h (by decide : (0 : Int) ≤ 2)⟩

theorem half_lt_half_iff (a b : Dyad) : Lt (half a) (half b) ↔ Lt a b := by
  unfold Lt half; dsimp only
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact ⟨int_mul_lt_cancel_right_pos (by decide : (0 : Int) < 2),
         fun h => Int.mul_lt_mul_of_pos_right h (by decide : (0 : Int) < 2)⟩

theorem dbl_le_dbl_iff (a b : Dyad) : Le (dbl a) (dbl b) ↔ Le a b := by
  unfold Le dbl; dsimp only; rw [Int.mul_assoc, Int.mul_assoc]
  constructor <;> intro h <;> omega

theorem dbl_lt_dbl_iff (a b : Dyad) : Lt (dbl a) (dbl b) ↔ Lt a b := by
  unfold Lt dbl; dsimp only; rw [Int.mul_assoc, Int.mul_assoc]
  constructor <;> intro h <;> omega

theorem half_pos {a : Dyad} (h : Lt zero a) : Lt zero (half a) := by
  rw [zero_lt_iff] at h ⊢; exact h

theorem dbl_pos {a : Dyad} (h : Lt zero a) : Lt zero (dbl a) := by
  rw [zero_lt_iff] at h ⊢; unfold dbl; dsimp only; omega

theorem half_two : Eqv (half two) one := by decide
theorem dbl_one : Eqv (dbl one) two := by decide
theorem half_one_eqv : Eqv (half one) halfOne := by decide
theorem dbl_halfOne : Eqv (dbl halfOne) one := by decide

theorem half_le_one_iff (a : Dyad) : Le (half a) one ↔ Le a two :=
  (le_congr (eqv_refl _) (eqv_symm half_two)).trans (half_le_half_iff a two)

theorem half_le_halfOne_iff (a : Dyad) : Le (half a) halfOne ↔ Le a one :=
  (le_congr (eqv_refl _) (eqv_symm half_one_eqv)).trans (half_le_half_iff a one)

theorem dbl_le_two_iff (a : Dyad) : Le (dbl a) two ↔ Le a one :=
  (le_congr (eqv_refl _) (eqv_symm dbl_one)).trans (dbl_le_dbl_iff a one)

theorem dbl_le_one_iff (a : Dyad) : Le (dbl a) one ↔ Le a halfOne :=
  (le_congr (eqv_refl _) (eqv_symm dbl_halfOne)).trans (dbl_le_dbl_iff a halfOne)

theorem mulPow2_congr (n : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (mulPow2 n a) (mulPow2 n b) := by
  unfold Eqv at h; unfold Eqv mulPow2; dsimp only; rw [Int.mul_assoc, Int.mul_assoc, h]

theorem mulPow2_le_iff (n : Nat) (a b : Dyad) : Le (mulPow2 n a) (mulPow2 n b) ↔ Le a b := by
  unfold Le mulPow2; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (2 ^ n : Int) (a.num * _), Int.mul_comm (2 ^ n : Int) (b.num * _)]
  have hp := pow2_pos_int n
  exact ⟨int_mul_le_cancel_right_pos hp, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩

theorem mulPow2_zero (a : Dyad) : Eqv (mulPow2 0 a) a := by
  unfold Eqv mulPow2; dsimp only; simp

theorem mulPow2_succ (n : Nat) (a : Dyad) : Eqv (mulPow2 (n + 1) a) (dbl (mulPow2 n a)) := by
  unfold Eqv mulPow2 dbl; dsimp only
  rw [Int.pow_succ, Int.mul_comm (2 ^ n : Int) 2, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]

theorem invPow2_pos (n : Nat) : Lt zero (invPow2 n) := by
  rw [zero_lt_iff]; unfold invPow2; dsimp only; decide

theorem invPow2_le_one (n : Nat) : Le (invPow2 n) one := by
  unfold Le invPow2 one; dsimp only; have := pow2_pos_int n; omega

theorem invPow2_succ_le (n : Nat) : Le (invPow2 (n + 1)) (invPow2 n) := by
  unfold Le invPow2; dsimp only; rw [Int.pow_succ]; have := pow2_pos_int n; omega

theorem mulPow2_invPow2 (n : Nat) : Eqv (mulPow2 n (invPow2 n)) one := by
  unfold Eqv mulPow2 invPow2 one; dsimp only; simp

theorem mulPow2_invPow2_succ (n : Nat) : Eqv (mulPow2 n (invPow2 (n + 1))) halfOne := by
  unfold Eqv mulPow2 invPow2 halfOne; dsimp only
  rw [Int.pow_succ]; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; omega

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

end Dyad

-- =============================================================================
-- SECTION 2: Thompson's Group `F` (`DyadHomeo`), Exact S8S10 Bridges,
--            Relative/Dual Bridge Factors, Gauge Discrepancies, & Truncations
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

theorem inv_le_mono (f : DyadHomeo) {x y : Dyad} (h : Dyad.Le x y) : Dyad.Le (f.inv x) (f.inv y) := by
  rw [← fwd_le_iff f]
  exact (Dyad.le_congr (Dyad.eqv_symm (f.fwd_inv x)) (Dyad.eqv_symm (f.fwd_inv y))).mp h

theorem inv_le_iff (f : DyadHomeo) {x y : Dyad} : Dyad.Le (f.inv x) y ↔ Dyad.Le x (f.fwd y) := by
  calc Dyad.Le (f.inv x) y
      ↔ Dyad.Le (f.fwd (f.inv x)) (f.fwd y) := (fwd_le_iff f).symm
    _ ↔ Dyad.Le x (f.fwd y) := Dyad.le_congr (f.fwd_inv x) (Dyad.eqv_refl _)

theorem le_inv_iff (f : DyadHomeo) {x y : Dyad} : Dyad.Le x (f.inv y) ↔ Dyad.Le (f.fwd x) y := by
  calc Dyad.Le x (f.inv y)
      ↔ Dyad.Le (f.fwd x) (f.fwd (f.inv y)) := (fwd_le_iff f).symm
    _ ↔ Dyad.Le (f.fwd x) y := Dyad.le_congr (Dyad.eqv_refl _) (f.fwd_inv y)

theorem inv_lt_iff (f : DyadHomeo) {x y : Dyad} : Dyad.Lt (f.inv x) y ↔ Dyad.Lt x (f.fwd y) := by
  calc Dyad.Lt (f.inv x) y
      ↔ Dyad.Lt (f.fwd (f.inv x)) (f.fwd y) := (fwd_lt_iff f).symm
    _ ↔ Dyad.Lt x (f.fwd y) := Dyad.lt_congr (f.fwd_inv x) (Dyad.eqv_refl _)

theorem lt_inv_iff (f : DyadHomeo) {x y : Dyad} : Dyad.Lt x (f.inv y) ↔ Dyad.Lt (f.fwd x) y := by
  calc Dyad.Lt x (f.inv y)
      ↔ Dyad.Lt (f.fwd x) (f.fwd (f.inv y)) := (fwd_lt_iff f).symm
    _ ↔ Dyad.Lt (f.fwd x) y := Dyad.lt_congr (Dyad.eqv_refl _) (f.fwd_inv y)

theorem homeoEqv_inv {f g : DyadHomeo} (h : HomeoEqv f g) :
    ∀ y : Dyad, Dyad.Lt Dyad.zero y → Dyad.Eqv (f.inv y) (g.inv y) := by
  intro y hy
  have h1 : Dyad.Eqv (f.fwd (g.inv y)) y := Dyad.eqv_trans (h (g.inv y) (g.inv_pos hy)) (g.fwd_inv y)
  exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.eqv_symm (f.inv_fwd (g.inv y))) (f.inv_congr h1))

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
    rw [Dyad.leb_true_iff.mpr ((Dyad.dbl_le_two_iff x).mpr (Dyad.leb_true_iff.mp hx))]
    simp only [ite_true]; exact Dyad.half_dbl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    rw [Dyad.leb_false_iff.mpr ((Dyad.two_lt_addOne_iff x).mpr (Dyad.leb_false_iff.mp hx))]
    simp only [ite_false, Bool.false_eq_true]; exact Dyad.subOne_addOne x

theorem genxFwd_genXFwd (x : Dyad) : Dyad.Eqv (genxFwd (genXFwd x)) x := by
  unfold genXFwd genxFwd
  match hx : Dyad.leb x Dyad.two with
  | true =>
    simp only [ite_true]
    rw [Dyad.leb_true_iff.mpr ((Dyad.half_le_one_iff x).mpr (Dyad.leb_true_iff.mp hx))]
    simp only [ite_true]; exact Dyad.dbl_half x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    rw [Dyad.leb_false_iff.mpr ((Dyad.one_lt_subOne_iff x).mpr (Dyad.leb_false_iff.mp hx))]
    simp only [ite_false, Bool.false_eq_true]; exact Dyad.addOne_subOne x

theorem genXFwd_mono {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt (genXFwd x) (genXFwd y) := by
  unfold genXFwd
  match hx : Dyad.leb x Dyad.two, hy : Dyad.leb y Dyad.two with
  | true, true => exact (Dyad.half_lt_half_iff x y).mpr h
  | false, false => exact (Dyad.subOne_lt_subOne_iff x y).mpr h
  | true, false =>
    exact Dyad.lt_of_le_of_lt ((Dyad.half_le_one_iff x).mpr (Dyad.leb_true_iff.mp hx))
      ((Dyad.one_lt_subOne_iff y).mpr (Dyad.leb_false_iff.mp hy))
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) h) (Dyad.leb_true_iff.mp hy))

theorem genxFwd_mono {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt (genxFwd x) (genxFwd y) := by
  unfold genxFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact (Dyad.dbl_lt_dbl_iff x y).mpr h
  | false, false => exact (Dyad.addOne_lt_addOne_iff x y).mpr h
  | true, false =>
    exact Dyad.lt_of_le_of_lt ((Dyad.dbl_le_two_iff x).mpr (Dyad.leb_true_iff.mp hx))
      ((Dyad.two_lt_addOne_iff y).mpr (Dyad.leb_false_iff.mp hy))
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) h) (Dyad.leb_true_iff.mp hy))

theorem genXFwd_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genXFwd x) := by
  unfold genXFwd
  match h : Dyad.leb x Dyad.two with
  | true => exact Dyad.half_pos hx
  | false => exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) ((Dyad.one_lt_subOne_iff x).mpr (Dyad.leb_false_iff.mp h))

theorem genxFwd_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genxFwd x) := by
  unfold genxFwd
  match h : Dyad.leb x Dyad.one with
  | true => exact Dyad.dbl_pos hx
  | false => exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.two) ((Dyad.two_lt_addOne_iff x).mpr (Dyad.leb_false_iff.mp h))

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
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy)
      ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)))
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx)
      ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)))

theorem liftInv_congr (f : DyadHomeo) {x y : Dyad} (h : Dyad.Eqv x y) :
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

theorem liftFwd_liftInv (f : DyadHomeo) (x : Dyad) : Dyad.Eqv (liftFwd f (liftInv f x)) x := by
  unfold liftFwd liftInv
  match hx : Dyad.leb x Dyad.one with
  | true => simp only [ite_true, hx]; exact Dyad.eqv_refl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have h1 := Dyad.one_lt_addOne_of_zero_lt (f.inv_pos (Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp hx)))
    rw [Dyad.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]
    exact Dyad.eqv_trans (Dyad.addOne_congr (f.fwd_congr (Dyad.subOne_addOne _)))
      (Dyad.eqv_trans (Dyad.addOne_congr (f.fwd_inv _)) (Dyad.addOne_subOne x))

theorem liftInv_liftFwd (f : DyadHomeo) (x : Dyad) : Dyad.Eqv (liftInv f (liftFwd f x)) x := by
  unfold liftFwd liftInv
  match hx : Dyad.leb x Dyad.one with
  | true => simp only [ite_true, hx]; exact Dyad.eqv_refl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have h1 := Dyad.one_lt_addOne_of_zero_lt (f.fwd_pos (Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp hx)))
    rw [Dyad.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]
    exact Dyad.eqv_trans (Dyad.addOne_congr (f.inv_congr (Dyad.subOne_addOne _)))
      (Dyad.eqv_trans (Dyad.addOne_congr (f.inv_fwd _)) (Dyad.addOne_subOne x))

theorem liftFwd_mono (f : DyadHomeo) {x y : Dyad} (h : Dyad.Lt x y) :
    Dyad.Lt (liftFwd f x) (liftFwd f y) := by
  unfold liftFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact h
  | false, false =>
    exact (Dyad.addOne_lt_addOne_iff _ _).mpr (f.fwd_mono ((Dyad.subOne_lt_subOne_iff x y).mpr h))
  | true, false =>
    exact Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp hx)
      (Dyad.one_lt_addOne_of_zero_lt (f.fwd_pos (Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp hy))))
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) h) (Dyad.leb_true_iff.mp hy))

theorem liftFwd_pos (f : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) :
    Dyad.Lt Dyad.zero (liftFwd f x) := by
  unfold liftFwd
  match h : Dyad.leb x Dyad.one with
  | true => exact hx
  | false =>
    exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one)
      (Dyad.one_lt_addOne_of_zero_lt (f.fwd_pos (Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp h))))

theorem liftInv_pos (f : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) :
    Dyad.Lt Dyad.zero (liftInv f x) := by
  unfold liftInv
  match h : Dyad.leb x Dyad.one with
  | true => exact hx
  | false =>
    exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one)
      (Dyad.one_lt_addOne_of_zero_lt (f.inv_pos (Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp h))))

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

def iterPow (f : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | n + 1 => comp (iterPow f n) f

def raise0 (n : Nat) : DyadHomeo := iterPow genx n
def drop0 (n : Nat) : DyadHomeo := iterPow genX n
def conj (v b : DyadHomeo) : DyadHomeo := comp (comp (invHomeo b) v) b
def dOp (v : DyadHomeo) : DyadHomeo := comp (comp genx v) genX

/-- Exact Beta-Free (`BF`) bridge: `[w] ; X` (`x ↦ X(lift(w)(x))`). -/
def bfBridge (w : DyadHomeo) : DyadHomeo := comp (lift w) genX

/-- Exact Native-Beta (`NB`, `w(1) ≤ 1`) bridge: `X ; w` (`x ↦ w(X(x))`). -/
def nbBridgeTrue (w : DyadHomeo) : DyadHomeo := comp genX w

/-- Exact Case-1 Relative `BF` Bridge Factor: `ρ(w) = [w] ; X ; w⁻¹ = bfBridge w ; w⁻¹`. -/
def relBridge (w : DyadHomeo) : DyadHomeo := comp (bfBridge w) (invHomeo w)

/-- Exact Case-2 Dual Bridge Factor: `σ(w) = w⁻¹ ; x_0 ; [w]`. -/
def dualBridge (w : DyadHomeo) : DyadHomeo := comp (comp (invHomeo w) genx) (lift w)

/-- Exact Right `BF`-vs-`NB` Bridge Gauge Discrepancy: `G_R(w) = (nbBridgeTrue w)⁻¹ ; bfBridge w = σ(w) ; X`. -/
def gaugeR (w : DyadHomeo) : DyadHomeo := comp (invHomeo (nbBridgeTrue w)) (bfBridge w)

/-- Exact Left `BF`-vs-`NB` Bridge Gauge Discrepancy: `G_L(w) = bfBridge w ; (nbBridgeTrue w)⁻¹ = ρ(w) ; x_0`. -/
def gaugeL (w : DyadHomeo) : DyadHomeo := comp (bfBridge w) (invHomeo (nbBridgeTrue w))

-- Basic Group & Generator Lemmas
theorem comp_assoc (f g h : DyadHomeo) : HomeoEqv (comp (comp f g) h) (comp f (comp g h)) :=
  fun _ _ => Dyad.eqv_refl _
theorem id_comp (f : DyadHomeo) : HomeoEqv (comp id f) f := fun _ _ => Dyad.eqv_refl _
theorem comp_id (f : DyadHomeo) : HomeoEqv (comp f id) f := fun _ _ => Dyad.eqv_refl _
theorem comp_inv_right (f : DyadHomeo) : HomeoEqv (comp f (invHomeo f)) id := fun x _ => f.inv_fwd x
theorem comp_inv_left (f : DyadHomeo) : HomeoEqv (comp (invHomeo f) f) id := fun x _ => f.fwd_inv x
theorem inv_comp (f g : DyadHomeo) : HomeoEqv (invHomeo (comp f g)) (comp (invHomeo g) (invHomeo f)) :=
  fun _ _ => Dyad.eqv_refl _
theorem inv_genX : HomeoEqv (invHomeo genX) genx := fun _ _ => Dyad.eqv_refl _
theorem inv_genx : HomeoEqv (invHomeo genx) genX := fun _ _ => Dyad.eqv_refl _
theorem inv_lift (f : DyadHomeo) : HomeoEqv (invHomeo (lift f)) (lift (invHomeo f)) :=
  fun _ _ => Dyad.eqv_refl _

theorem comp_congr {f1 f2 g1 g2 : DyadHomeo} (hf : HomeoEqv f1 f2) (hg : HomeoEqv g1 g2) :
    HomeoEqv (comp f1 g1) (comp f2 g2) :=
  fun x hx => Dyad.eqv_trans (g1.fwd_congr (hf x hx)) (hg (f2.fwd x) (f2.fwd_pos hx))

theorem lift_congr {f g : DyadHomeo} (h : HomeoEqv f g) : HomeoEqv (lift f) (lift g) := by
  intro x _
  change Dyad.Eqv (liftFwd f x) (liftFwd g x)
  unfold liftFwd
  match hx : Dyad.leb x Dyad.one with
  | true => exact Dyad.eqv_refl x
  | false => exact Dyad.addOne_congr (h (Dyad.subOne x) (Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp hx)))

theorem lift_comp (f g : DyadHomeo) : HomeoEqv (lift (comp f g)) (comp (lift f) (lift g)) := by
  intro x _
  change Dyad.Eqv (liftFwd (comp f g) x) (liftFwd g (liftFwd f x))
  unfold liftFwd
  match hx : Dyad.leb x Dyad.one with
  | true => simp only [ite_true, hx]; exact Dyad.eqv_refl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have h1 := Dyad.one_lt_addOne_of_zero_lt (f.fwd_pos (Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp hx)))
    rw [Dyad.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]
    exact Dyad.addOne_congr (g.fwd_congr (Dyad.eqv_symm (Dyad.subOne_addOne _)))

theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) : Dyad.Eqv (genX.fwd x) (Dyad.half x) := by
  change Dyad.Eqv (genXFwd x) (Dyad.half x); unfold genXFwd; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem genX_of_ge_two {x : Dyad} (h : Dyad.Le Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  change Dyad.Eqv (genXFwd x) (Dyad.subOne x); unfold genXFwd
  match hx : Dyad.leb x Dyad.two with
  | true =>
    have heq : Dyad.Eqv x Dyad.two := Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp hx) h
    exact Dyad.eqv_trans (Dyad.half_congr heq)
      (Dyad.eqv_trans Dyad.half_two (Dyad.eqv_trans (by decide : Dyad.Eqv Dyad.one (Dyad.subOne Dyad.two))
        (Dyad.subOne_congr (Dyad.eqv_symm heq))))
  | false => exact Dyad.eqv_refl _

theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by
  change Dyad.Eqv (genxFwd x) (Dyad.dbl x); unfold genxFwd; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem genx_of_ge_one {x : Dyad} (h : Dyad.Le Dyad.one x) : Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by
  change Dyad.Eqv (genxFwd x) (Dyad.addOne x); unfold genxFwd
  match hx : Dyad.leb x Dyad.one with
  | true =>
    have heq : Dyad.Eqv x Dyad.one := Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp hx) h
    exact Dyad.eqv_trans (Dyad.dbl_congr heq)
      (Dyad.eqv_trans Dyad.dbl_one (Dyad.eqv_trans (by decide : Dyad.Eqv Dyad.two (Dyad.addOne Dyad.one))
        (Dyad.addOne_congr (Dyad.eqv_symm heq))))
  | false => exact Dyad.eqv_refl _

theorem lift_of_le_one (f : DyadHomeo) {x : Dyad} (h : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((lift f).fwd x) x := by
  change Dyad.Eqv (liftFwd f x) x; unfold liftFwd; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem lift_of_gt_one (f : DyadHomeo) {x : Dyad} (h : Dyad.Lt Dyad.one x) :
    Dyad.Eqv ((lift f).fwd x) (Dyad.addOne (f.fwd (Dyad.subOne x))) := by
  change Dyad.Eqv (liftFwd f x) _; unfold liftFwd; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _

theorem lift_addOne (f : DyadHomeo) {u : Dyad} (hu : Dyad.Lt Dyad.zero u) :
    Dyad.Eqv ((lift f).fwd (Dyad.addOne u)) (Dyad.addOne (f.fwd u)) :=
  Dyad.eqv_trans (lift_of_gt_one f (Dyad.one_lt_addOne_of_zero_lt hu))
    (Dyad.addOne_congr (f.fwd_congr (Dyad.subOne_addOne u)))

-- =============================================================================
-- Constructive Sub-Unit Truncations: `truncSubPreimage` & `truncSubUnitDom`
-- =============================================================================

/-- Forward map of `truncSubPreimage w`: equals `w(t)` on `(0, w⁻¹(1)]` and `1 + (t - w⁻¹(1))` on `(w⁻¹(1), ∞)`. -/
def truncPreFwd (w : DyadHomeo) (t : Dyad) : Dyad :=
  if Dyad.leb t (w.inv Dyad.one) then w.fwd t else Dyad.addOne (Dyad.sub t (w.inv Dyad.one))

/-- Inverse map of `truncSubPreimage w`: equals `w⁻¹(y)` on `(0, 1]` and `(y - 1) + w⁻¹(1)` on `(1, ∞)`. -/
def truncPreInv (w : DyadHomeo) (y : Dyad) : Dyad :=
  if Dyad.leb y Dyad.one then w.inv y else Dyad.add (Dyad.subOne y) (w.inv Dyad.one)

theorem truncPreFwd_congr (w : DyadHomeo) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (truncPreFwd w x) (truncPreFwd w y) := by
  unfold truncPreFwd
  match hx : Dyad.leb x (w.inv Dyad.one), hy : Dyad.leb y (w.inv Dyad.one) with
  | true, true => exact w.fwd_congr h
  | false, false => exact Dyad.addOne_congr (Dyad.sub_congr h (Dyad.eqv_refl _))
  | true, false =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy)
      ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)))
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx)
      ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)))

theorem truncPreInv_congr (w : DyadHomeo) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (truncPreInv w x) (truncPreInv w y) := by
  unfold truncPreInv
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact w.inv_congr h
  | false, false => exact Dyad.add_congr (Dyad.subOne_congr h) (Dyad.eqv_refl _)
  | true, false =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy)
      ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)))
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx)
      ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)))

theorem truncPreFwd_inv (w : DyadHomeo) (y : Dyad) : Dyad.Eqv (truncPreFwd w (truncPreInv w y)) y := by
  unfold truncPreFwd truncPreInv
  match hy : Dyad.leb y Dyad.one with
  | true =>
    simp only [ite_true]
    have hle : Dyad.Le (w.inv y) (w.inv Dyad.one) := inv_le_mono w (Dyad.leb_true_iff.mp hy)
    rw [Dyad.leb_true_iff.mpr hle]; simp only [ite_true]; exact w.fwd_inv y
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hsub : Dyad.Lt Dyad.zero (Dyad.subOne y) := Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp hy)
    have hgt : Dyad.Lt (w.inv Dyad.one) (Dyad.add (Dyad.subOne y) (w.inv Dyad.one)) := Dyad.lt_add_of_pos_left hsub
    rw [Dyad.leb_false_iff.mpr hgt]; simp only [ite_false, Bool.false_eq_true]
    exact Dyad.eqv_trans (Dyad.addOne_congr (Dyad.add_sub_cancel (Dyad.subOne y) (w.inv Dyad.one)))
      (Dyad.addOne_subOne y)

theorem truncPreInv_fwd (w : DyadHomeo) (t : Dyad) : Dyad.Eqv (truncPreInv w (truncPreFwd w t)) t := by
  unfold truncPreFwd truncPreInv
  match ht : Dyad.leb t (w.inv Dyad.one) with
  | true =>
    simp only [ite_true]
    have hle : Dyad.Le (w.fwd t) Dyad.one := (le_inv_iff w).mp (Dyad.leb_true_iff.mp ht)
    rw [Dyad.leb_true_iff.mpr hle]; simp only [ite_true]; exact w.inv_fwd t
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hsub : Dyad.Lt Dyad.zero (Dyad.sub t (w.inv Dyad.one)) :=
      (Dyad.zero_lt_sub_iff _ _).mpr (Dyad.leb_false_iff.mp ht)
    have hgt : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.sub t (w.inv Dyad.one))) :=
      Dyad.one_lt_addOne_of_zero_lt hsub
    rw [Dyad.leb_false_iff.mpr hgt]; simp only [ite_false, Bool.false_eq_true]
    exact Dyad.eqv_trans (Dyad.add_congr (Dyad.subOne_addOne _) (Dyad.eqv_refl _))
      (Dyad.sub_add_cancel t (w.inv Dyad.one))

theorem truncPreFwd_mono (w : DyadHomeo) {x y : Dyad} (h : Dyad.Lt x y) :
    Dyad.Lt (truncPreFwd w x) (truncPreFwd w y) := by
  unfold truncPreFwd
  match hx : Dyad.leb x (w.inv Dyad.one), hy : Dyad.leb y (w.inv Dyad.one) with
  | true, true => exact w.fwd_mono h
  | false, false =>
    exact (Dyad.addOne_lt_addOne_iff _ _).mpr ((Dyad.sub_lt_sub_right_iff x y (w.inv Dyad.one)).mpr h)
  | true, false =>
    have h1 : Dyad.Le (w.fwd x) Dyad.one := (le_inv_iff w).mp (Dyad.leb_true_iff.mp hx)
    have h2 : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.sub y (w.inv Dyad.one))) :=
      Dyad.one_lt_addOne_of_zero_lt ((Dyad.zero_lt_sub_iff _ _).mpr (Dyad.leb_false_iff.mp hy))
    exact Dyad.lt_of_le_of_lt h1 h2
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) h) (Dyad.leb_true_iff.mp hy))

theorem truncPreFwd_pos (w : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) :
    Dyad.Lt Dyad.zero (truncPreFwd w x) := by
  unfold truncPreFwd
  match h : Dyad.leb x (w.inv Dyad.one) with
  | true => exact w.fwd_pos hx
  | false =>
    exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one)
      (Dyad.one_lt_addOne_of_zero_lt ((Dyad.zero_lt_sub_iff _ _).mpr (Dyad.leb_false_iff.mp h)))

theorem truncPreInv_pos (w : DyadHomeo) {y : Dyad} (hy : Dyad.Lt Dyad.zero y) :
    Dyad.Lt Dyad.zero (truncPreInv w y) := by
  unfold truncPreInv
  match h : Dyad.leb y Dyad.one with
  | true => exact w.inv_pos hy
  | false =>
    exact Dyad.add_pos (Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp h)) (w.inv_pos (by decide))

/-- Constructive exact sub-unit preimage truncation `truncSubPreimage w` (`DyadHomeo`). -/
def truncSubPreimage (w : DyadHomeo) : DyadHomeo where
  fwd := truncPreFwd w
  inv := truncPreInv w
  fwd_congr := truncPreFwd_congr w
  inv_congr := truncPreInv_congr w
  fwd_inv := truncPreFwd_inv w
  inv_fwd := truncPreInv_fwd w
  fwd_mono := truncPreFwd_mono w
  fwd_pos := truncPreFwd_pos w
  inv_pos := truncPreInv_pos w

/-- Forward map of `truncSubUnitDom w`: equals `w(t)` on `(0, 1]` and `(t - 1) + w(1)` on `(1, ∞)`. -/
def truncDomFwd (w : DyadHomeo) (t : Dyad) : Dyad :=
  if Dyad.leb t Dyad.one then w.fwd t else Dyad.add (Dyad.subOne t) (w.fwd Dyad.one)

/-- Inverse map of `truncSubUnitDom w`: equals `w⁻¹(y)` on `(0, w(1)]` and `1 + (y - w(1))` on `(w(1), ∞)`. -/
def truncDomInv (w : DyadHomeo) (y : Dyad) : Dyad :=
  if Dyad.leb y (w.fwd Dyad.one) then w.inv y else Dyad.addOne (Dyad.sub y (w.fwd Dyad.one))

theorem truncDomFwd_congr (w : DyadHomeo) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (truncDomFwd w x) (truncDomFwd w y) := by
  unfold truncDomFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact w.fwd_congr h
  | false, false => exact Dyad.add_congr (Dyad.subOne_congr h) (Dyad.eqv_refl _)
  | true, false =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy)
      ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)))
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx)
      ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)))

theorem truncDomInv_congr (w : DyadHomeo) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (truncDomInv w x) (truncDomInv w y) := by
  unfold truncDomInv
  match hx : Dyad.leb x (w.fwd Dyad.one), hy : Dyad.leb y (w.fwd Dyad.one) with
  | true, true => exact w.inv_congr h
  | false, false => exact Dyad.addOne_congr (Dyad.sub_congr h (Dyad.eqv_refl _))
  | true, false =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hy)
      ((Dyad.le_congr h (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)))
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.leb_false_iff.mp hx)
      ((Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy)))

theorem truncDomFwd_inv (w : DyadHomeo) (y : Dyad) : Dyad.Eqv (truncDomFwd w (truncDomInv w y)) y := by
  unfold truncDomFwd truncDomInv
  match hy : Dyad.leb y (w.fwd Dyad.one) with
  | true =>
    simp only [ite_true]
    have hle : Dyad.Le (w.inv y) Dyad.one := (inv_le_iff w).mpr (Dyad.leb_true_iff.mp hy)
    rw [Dyad.leb_true_iff.mpr hle]; simp only [ite_true]; exact w.fwd_inv y
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hsub : Dyad.Lt Dyad.zero (Dyad.sub y (w.fwd Dyad.one)) :=
      (Dyad.zero_lt_sub_iff _ _).mpr (Dyad.leb_false_iff.mp hy)
    have hgt : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.sub y (w.fwd Dyad.one))) :=
      Dyad.one_lt_addOne_of_zero_lt hsub
    rw [Dyad.leb_false_iff.mpr hgt]; simp only [ite_false, Bool.false_eq_true]
    exact Dyad.eqv_trans (Dyad.add_congr (Dyad.subOne_addOne _) (Dyad.eqv_refl _))
      (Dyad.sub_add_cancel y (w.fwd Dyad.one))

theorem truncDomInv_fwd (w : DyadHomeo) (t : Dyad) : Dyad.Eqv (truncDomInv w (truncDomFwd w t)) t := by
  unfold truncDomFwd truncDomInv
  match ht : Dyad.leb t Dyad.one with
  | true =>
    simp only [ite_true]
    have hle : Dyad.Le (w.fwd t) (w.fwd Dyad.one) := fwd_le_mono w (Dyad.leb_true_iff.mp ht)
    rw [Dyad.leb_true_iff.mpr hle]; simp only [ite_true]; exact w.inv_fwd t
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hsub : Dyad.Lt Dyad.zero (Dyad.subOne t) := Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp ht)
    have hgt : Dyad.Lt (w.fwd Dyad.one) (Dyad.add (Dyad.subOne t) (w.fwd Dyad.one)) :=
      Dyad.lt_add_of_pos_left hsub
    rw [Dyad.leb_false_iff.mpr hgt]; simp only [ite_false, Bool.false_eq_true]
    exact Dyad.eqv_trans (Dyad.addOne_congr (Dyad.add_sub_cancel (Dyad.subOne t) (w.fwd Dyad.one)))
      (Dyad.addOne_subOne t)

theorem truncDomFwd_mono (w : DyadHomeo) {x y : Dyad} (h : Dyad.Lt x y) :
    Dyad.Lt (truncDomFwd w x) (truncDomFwd w y) := by
  unfold truncDomFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact w.fwd_mono h
  | false, false =>
    exact (Dyad.add_lt_add_right_iff _ _ _).mpr ((Dyad.subOne_lt_subOne_iff x y).mpr h)
  | true, false =>
    have h1 : Dyad.Le (w.fwd x) (w.fwd Dyad.one) := fwd_le_mono w (Dyad.leb_true_iff.mp hx)
    have h2 : Dyad.Lt (w.fwd Dyad.one) (Dyad.add (Dyad.subOne y) (w.fwd Dyad.one)) :=
      Dyad.lt_add_of_pos_left (Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp hy))
    exact Dyad.lt_of_le_of_lt h1 h2
  | false, true =>
    exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) h) (Dyad.leb_true_iff.mp hy))

theorem truncDomFwd_pos (w : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) :
    Dyad.Lt Dyad.zero (truncDomFwd w x) := by
  unfold truncDomFwd
  match h : Dyad.leb x Dyad.one with
  | true => exact w.fwd_pos hx
  | false =>
    exact Dyad.add_pos (Dyad.zero_lt_subOne_of_one_lt (Dyad.leb_false_iff.mp h)) (w.fwd_pos (by decide))

theorem truncDomInv_pos (w : DyadHomeo) {y : Dyad} (hy : Dyad.Lt Dyad.zero y) :
    Dyad.Lt Dyad.zero (truncDomInv w y) := by
  unfold truncDomInv
  match h : Dyad.leb y (w.fwd Dyad.one) with
  | true => exact w.inv_pos hy
  | false =>
    exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one)
      (Dyad.one_lt_addOne_of_zero_lt ((Dyad.zero_lt_sub_iff _ _).mpr (Dyad.leb_false_iff.mp h)))

/-- Constructive exact unit-domain truncation `truncSubUnitDom w` (`DyadHomeo`). -/
def truncSubUnitDom (w : DyadHomeo) : DyadHomeo where
  fwd := truncDomFwd w
  inv := truncDomInv w
  fwd_congr := truncDomFwd_congr w
  inv_congr := truncDomInv_congr w
  fwd_inv := truncDomFwd_inv w
  inv_fwd := truncDomInv_fwd w
  fwd_mono := truncDomFwd_mono w
  fwd_pos := truncDomFwd_pos w
  inv_pos := truncDomInv_pos w

end DyadHomeo

-- =============================================================================
-- SECTION 3: Exact Predicates (`BandSupported`, `IntBand`, `FixesGeOne`,
--            `FixesSubUnit`), Bare `bfBridge` 3-Region Law, & Commutation
-- =============================================================================

/-- `BandSupported R Δ f`: `0 ≤ R` and `∀ x > 0, R ≤ x → f(x) = x + Δ`. -/
def BandSupported (R : Dyad) (Δ : Int) (f : DyadHomeo) : Prop :=
  Dyad.Le Dyad.zero R ∧
  ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le R x → Dyad.Eqv (f.fwd x) (Dyad.addInt x Δ)

/-- Integer band specialization `IntBand R Δ f := BandSupported (Dyad.ofInt R) Δ f`. -/
def IntBand (R : Int) (Δ : Int) (f : DyadHomeo) : Prop :=
  BandSupported (Dyad.ofInt R) Δ f

/-- Sub-unit register support predicate: `f` fixes `[1, ∞)` pointwise (`f(x) = x` for all `x ≥ 1`). -/
def FixesGeOne (f : DyadHomeo) : Prop :=
  ∀ x : Dyad, Dyad.Le Dyad.one x → Dyad.Eqv (f.fwd x) x

/-- High-band perturbation support predicate: `h` fixes `(0, 1]` pointwise (`h(x) = x` for `0 < x ≤ 1`). -/
def FixesSubUnit (h : DyadHomeo) : Prop :=
  ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one → Dyad.Eqv (h.fwd x) x

theorem fixesSubUnit_lift (g : DyadHomeo) : FixesSubUnit (DyadHomeo.lift g) :=
  fun _ _ hx1 => DyadHomeo.lift_of_le_one g hx1

theorem fixesSubUnit_inv {h : DyadHomeo} (hh : FixesSubUnit h) : FixesSubUnit (DyadHomeo.invHomeo h) := by
  intro x hx0 hx1
  exact Dyad.eqv_trans (h.inv_congr (Dyad.eqv_symm (hh x hx0 hx1))) (h.inv_fwd x)

theorem fixesGeOne_of_intBand_1_0 {f : DyadHomeo} (hb : IntBand 1 0 f) : FixesGeOne f := by
  intro x hx1
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (by decide) hx1
  exact Dyad.eqv_trans (hb.2 x hx0 hx1) (Dyad.addInt_zero x)

theorem intBand_1_0_of_fixesGeOne {f : DyadHomeo} (hf : FixesGeOne f) : IntBand 1 0 f := by
  refine ⟨by decide, fun x _ hx1 => Dyad.eqv_trans (hf x hx1) (Dyad.eqv_symm (Dyad.addInt_zero x))⟩

/-- **Exact 3-Region Piecewise Law of Bare `bfBridge w = [w] ; X`**:
    For EVERY `w : DyadHomeo` and EVERY `x > 0`:
    1. `x ≤ 1 → bfBridge w x = x / 2` (100% blind to `w`!),
    2. `1 < x ≤ 1 + w⁻¹(1) → bfBridge w x = (1 + w(x - 1)) / 2`,
    3. `1 + w⁻¹(1) ≤ x → bfBridge w x = w(x - 1)` (shifted copy of `w`, NOT `x - 1`!),
    4. `(bfBridge w)(1) = 1/2` AND `(bfBridge w)⁻¹(1) = 1 + w⁻¹(1)`! -/
theorem theorem_bfBridge_exact_three_regions (w : DyadHomeo) :
    (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one →
      Dyad.Eqv ((DyadHomeo.bfBridge w).fwd x) (Dyad.half x)) ∧
    (∀ x : Dyad, Dyad.Lt Dyad.one x → Dyad.Le x (Dyad.addOne (w.inv Dyad.one)) →
      Dyad.Eqv ((DyadHomeo.bfBridge w).fwd x) (Dyad.half (Dyad.addOne (w.fwd (Dyad.subOne x))))) ∧
    (∀ x : Dyad, Dyad.Le (Dyad.addOne (w.inv Dyad.one)) x →
      Dyad.Eqv ((DyadHomeo.bfBridge w).fwd x) (w.fwd (Dyad.subOne x))) ∧
    Dyad.Eqv ((DyadHomeo.bfBridge w).fwd Dyad.one) Dyad.halfOne ∧
    Dyad.Eqv ((DyadHomeo.bfBridge w).inv Dyad.one) (Dyad.addOne (w.inv Dyad.one)) := by
  have h1 : ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one →
      Dyad.Eqv ((DyadHomeo.bfBridge w).fwd x) (Dyad.half x) := by
    intro x _ hx1
    change Dyad.Eqv (DyadHomeo.genX.fwd ((DyadHomeo.lift w).fwd x)) (Dyad.half x)
    exact Dyad.eqv_trans (DyadHomeo.genX.fwd_congr (DyadHomeo.lift_of_le_one w hx1))
      (DyadHomeo.genX_of_le_two (Dyad.le_trans hx1 (by decide)))
  have h2 : ∀ x : Dyad, Dyad.Lt Dyad.one x → Dyad.Le x (Dyad.addOne (w.inv Dyad.one)) →
      Dyad.Eqv ((DyadHomeo.bfBridge w).fwd x) (Dyad.half (Dyad.addOne (w.fwd (Dyad.subOne x)))) := by
    intro x hx1 hxle
    change Dyad.Eqv (DyadHomeo.genX.fwd ((DyadHomeo.lift w).fwd x)) _
    have hsub_le : Dyad.Le (Dyad.subOne x) (w.inv Dyad.one) := (Dyad.le_addOne_iff x _).mp hxle
    have hw_le1 : Dyad.Le (w.fwd (Dyad.subOne x)) Dyad.one := (DyadHomeo.le_inv_iff w).mp hsub_le
    have hadd_le2 : Dyad.Le (Dyad.addOne (w.fwd (Dyad.subOne x))) Dyad.two :=
      (Dyad.addOne_le_two_iff _).mpr hw_le1
    exact Dyad.eqv_trans (DyadHomeo.genX.fwd_congr (DyadHomeo.lift_of_gt_one w hx1))
      (DyadHomeo.genX_of_le_two hadd_le2)
  have h3 : ∀ x : Dyad, Dyad.Le (Dyad.addOne (w.inv Dyad.one)) x →
      Dyad.Eqv ((DyadHomeo.bfBridge w).fwd x) (w.fwd (Dyad.subOne x)) := by
    intro x hxge
    have h1_lt : Dyad.Lt Dyad.one (Dyad.addOne (w.inv Dyad.one)) :=
      Dyad.one_lt_addOne_of_zero_lt (w.inv_pos (by decide))
    have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_of_lt_of_le h1_lt hxge
    have hsub_ge : Dyad.Le (w.inv Dyad.one) (Dyad.subOne x) := (Dyad.addOne_le_iff _ x).mp hxge
    have hw_ge1 : Dyad.Le Dyad.one (w.fwd (Dyad.subOne x)) := (DyadHomeo.inv_le_iff w).mp hsub_ge
    have hadd_ge2 : Dyad.Le Dyad.two (Dyad.addOne (w.fwd (Dyad.subOne x))) :=
      (Dyad.two_le_addOne_iff _).mpr hw_ge1
    change Dyad.Eqv (DyadHomeo.genX.fwd ((DyadHomeo.lift w).fwd x)) _
    exact Dyad.eqv_trans (DyadHomeo.genX.fwd_congr (DyadHomeo.lift_of_gt_one w hx1))
      (Dyad.eqv_trans (DyadHomeo.genX_of_ge_two hadd_ge2) (Dyad.subOne_addOne _))
  have hat1 : Dyad.Eqv ((DyadHomeo.bfBridge w).fwd Dyad.one) Dyad.halfOne :=
    Dyad.eqv_trans (h1 Dyad.one (by decide) (Dyad.le_refl _)) Dyad.half_one_eqv
  have hinv1 : Dyad.Eqv ((DyadHomeo.bfBridge w).inv Dyad.one) (Dyad.addOne (w.inv Dyad.one)) := by
    have hfwd : Dyad.Eqv ((DyadHomeo.bfBridge w).fwd (Dyad.addOne (w.inv Dyad.one))) Dyad.one :=
      Dyad.eqv_trans (h3 (Dyad.addOne (w.inv Dyad.one)) (Dyad.le_refl _))
        (Dyad.eqv_trans (w.fwd_congr (Dyad.subOne_addOne _)) (w.fwd_inv Dyad.one))
    exact Dyad.eqv_trans ((DyadHomeo.bfBridge w).inv_congr (Dyad.eqv_symm hfwd))
      ((DyadHomeo.bfBridge w).inv_fwd _)
  exact ⟨h1, h2, h3, hat1, hinv1⟩

/-- **Fundamental Thompson-`F` Relation**: `lift (lift g) ; X ≈ X ; lift g` for EVERY `g : DyadHomeo`! -/
theorem theorem_lift2_genX_comm (g : DyadHomeo) :
    DyadHomeo.HomeoEqv (DyadHomeo.comp (DyadHomeo.lift (DyadHomeo.lift g)) DyadHomeo.genX)
                       (DyadHomeo.comp DyadHomeo.genX (DyadHomeo.lift g)) := by
  intro x hx0
  change Dyad.Eqv (DyadHomeo.genX.fwd ((DyadHomeo.lift (DyadHomeo.lift g)).fwd x))
                  ((DyadHomeo.lift g).fwd (DyadHomeo.genX.fwd x))
  cases hle2 : Dyad.leb x Dyad.two with
  | true =>
    have hx2 : Dyad.Le x Dyad.two := Dyad.leb_true_iff.mp hle2
    have hhalf1 : Dyad.Le (Dyad.half x) Dyad.one := (Dyad.half_le_one_iff x).mpr hx2
    have hR : Dyad.Eqv ((DyadHomeo.lift g).fwd (DyadHomeo.genX.fwd x)) (Dyad.half x) :=
      Dyad.eqv_trans ((DyadHomeo.lift g).fwd_congr (DyadHomeo.genX_of_le_two hx2))
        (DyadHomeo.lift_of_le_one g hhalf1)
    have hL2 : Dyad.Eqv ((DyadHomeo.lift (DyadHomeo.lift g)).fwd x) x := by
      cases hle1 : Dyad.leb x Dyad.one with
      | true => exact DyadHomeo.lift_of_le_one _ (Dyad.leb_true_iff.mp hle1)
      | false =>
        have hx1 : Dyad.Lt Dyad.one x := Dyad.leb_false_iff.mp hle1
        have hsub1 : Dyad.Le (Dyad.subOne x) Dyad.one :=
          (Dyad.le_addOne_iff x Dyad.one).mp (Dyad.le_trans hx2 (by decide))
        exact Dyad.eqv_trans (DyadHomeo.lift_of_gt_one (DyadHomeo.lift g) hx1)
          (Dyad.eqv_trans (Dyad.addOne_congr (DyadHomeo.lift_of_le_one g hsub1)) (Dyad.addOne_subOne x))
    exact Dyad.eqv_trans (DyadHomeo.genX.fwd_congr hL2)
      (Dyad.eqv_trans (DyadHomeo.genX_of_le_two hx2) (Dyad.eqv_symm hR))
  | false =>
    have hx2 : Dyad.Lt Dyad.two x := Dyad.leb_false_iff.mp hle2
    have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_trans (by decide : Dyad.Lt Dyad.one Dyad.two) hx2
    have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := (Dyad.one_lt_subOne_iff x).mpr hx2
    have hL_inner : Dyad.Eqv ((DyadHomeo.lift (DyadHomeo.lift g)).fwd x)
                             (Dyad.addOne (Dyad.addOne (g.fwd (Dyad.subOne (Dyad.subOne x))))) :=
      Dyad.eqv_trans (DyadHomeo.lift_of_gt_one (DyadHomeo.lift g) hx1)
        (Dyad.addOne_congr (DyadHomeo.lift_of_gt_one g hsub_gt1))
    have hpos_g : Dyad.Lt Dyad.zero (g.fwd (Dyad.subOne (Dyad.subOne x))) :=
      g.fwd_pos (Dyad.zero_lt_subOne_of_one_lt hsub_gt1)
    have hge2 : Dyad.Le Dyad.two (Dyad.addOne (Dyad.addOne (g.fwd (Dyad.subOne (Dyad.subOne x))))) :=
      Dyad.le_of_lt ((Dyad.two_lt_addOne_iff _).mpr (Dyad.one_lt_addOne_of_zero_lt hpos_g))
    have hL : Dyad.Eqv (DyadHomeo.genX.fwd ((DyadHomeo.lift (DyadHomeo.lift g)).fwd x))
                       (Dyad.addOne (g.fwd (Dyad.subOne (Dyad.subOne x)))) :=
      Dyad.eqv_trans (DyadHomeo.genX.fwd_congr hL_inner)
        (Dyad.eqv_trans (DyadHomeo.genX_of_ge_two hge2) (Dyad.subOne_addOne _))
    have hR : Dyad.Eqv ((DyadHomeo.lift g).fwd (DyadHomeo.genX.fwd x))
                       (Dyad.addOne (g.fwd (Dyad.subOne (Dyad.subOne x)))) :=
      Dyad.eqv_trans ((DyadHomeo.lift g).fwd_congr (DyadHomeo.genX_of_ge_two (Dyad.le_of_lt hx2)))
        (DyadHomeo.lift_of_gt_one g hsub_gt1)
    exact Dyad.eqv_trans hL (Dyad.eqv_symm hR)

/-- **Exact High-Band Commutation for Bare `bfBridge` & `nbBridgeTrue`**:
    Right-multiplying by `lift g` commutes straight through to the right;
    left-multiplying by `lift g` commutes out as `lift (lift g)`! -/
theorem theorem_bfBridge_lift_commutation (w g : DyadHomeo) :
    DyadHomeo.HomeoEqv (DyadHomeo.bfBridge (DyadHomeo.comp w (DyadHomeo.lift g)))
                       (DyadHomeo.comp (DyadHomeo.bfBridge w) (DyadHomeo.lift g)) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.bfBridge (DyadHomeo.comp (DyadHomeo.lift g) w))
                       (DyadHomeo.comp (DyadHomeo.lift (DyadHomeo.lift g)) (DyadHomeo.bfBridge w)) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.nbBridgeTrue (DyadHomeo.comp w (DyadHomeo.lift g)))
                       (DyadHomeo.comp (DyadHomeo.nbBridgeTrue w) (DyadHomeo.lift g)) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.nbBridgeTrue (DyadHomeo.comp (DyadHomeo.lift g) w))
                       (DyadHomeo.comp (DyadHomeo.lift (DyadHomeo.lift g)) (DyadHomeo.nbBridgeTrue w)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold DyadHomeo.bfBridge
    refine DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr (DyadHomeo.lift_comp w (DyadHomeo.lift g)) (DyadHomeo.homeoEqv_refl _)) ?_
    refine DyadHomeo.homeoEqv_trans (DyadHomeo.comp_assoc _ _ _) ?_
    exact DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr (DyadHomeo.homeoEqv_refl _) (theorem_lift2_genX_comm g))
      (DyadHomeo.homeoEqv_symm (DyadHomeo.comp_assoc _ _ _))
  · unfold DyadHomeo.bfBridge
    refine DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr (DyadHomeo.lift_comp (DyadHomeo.lift g) w) (DyadHomeo.homeoEqv_refl _)) ?_
    exact DyadHomeo.comp_assoc _ _ _
  · unfold DyadHomeo.nbBridgeTrue; exact DyadHomeo.homeoEqv_symm (DyadHomeo.comp_assoc _ _ _)
  · unfold DyadHomeo.nbBridgeTrue
    refine DyadHomeo.homeoEqv_trans (DyadHomeo.homeoEqv_symm (DyadHomeo.comp_assoc _ _ _)) ?_
    exact DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr (DyadHomeo.homeoEqv_symm (theorem_lift2_genX_comm g)) (DyadHomeo.homeoEqv_refl _))
      (DyadHomeo.comp_assoc _ _ _)

-- =============================================================================
-- SECTION 4: HEADLINE THEOREMS 1, 2, & 3 —
--            HIGH-RAY ANNIHILATION, SUB-UNIT BLINDNESS, & HIGH-BAND KERNEL
-- =============================================================================

/-- **HEADLINE THEOREM 1 (`theorem_bfBridge_universal_highray_annihilation`)**:
    For EVERY `w : DyadHomeo` (arbitrary complexity, piece count, or `d_max(t)`):
    1. **Case 1 (`relBridge w = [w] ; X ; w⁻¹`)** annihilates ALL structure of `w` above `1 + w⁻¹(1)`:
       `∀ x ≥ 1 + w⁻¹(1), (relBridge w)(x) = x - 1` (`BandSupported (1 + w⁻¹(1)) (-1) (relBridge w)`)!
    2. **Case 2 (`dualBridge w = w⁻¹ ; x_0 ; [w]`)** annihilates ALL structure of `w` above `w(1)`:
       `∀ x ≥ w(1), (dualBridge w)(x) = x + 1` (`BandSupported (w(1)) (+1) (dualBridge w)`)!
    3. **Right Gauge (`gaugeR w = (X ; w)⁻¹ ; ([w] ; X)`)** is identity above `max(1, w(1))`:
       `∀ x ≥ max(1, w(1)), (gaugeR w)(x) = x`!
    4. **Left Gauge (`gaugeL w = ([w] ; X) ; (X ; w)⁻¹`)** is identity above `max(2, 1 + w⁻¹(1))`:
       `∀ x ≥ max(2, 1 + w⁻¹(1)), (gaugeL w)(x) = x`!
    5. **Exact Canonical Factorizations & Inverse Duality**:
       `bfBridge w ≈ relBridge w ; w`, `bfBridge w ≈ nbBridgeTrue w ; gaugeR w`,
       `bfBridge w ≈ gaugeL w ; nbBridgeTrue w`, and `(relBridge w)⁻¹ ≈ dualBridge w⁻¹`! -/
theorem theorem_bfBridge_universal_highray_annihilation (w : DyadHomeo) :
    BandSupported (Dyad.addOne (w.inv Dyad.one)) (-1) (DyadHomeo.relBridge w) ∧
    BandSupported (w.fwd Dyad.one) 1 (DyadHomeo.dualBridge w) ∧
    BandSupported (Dyad.maxD Dyad.one (w.fwd Dyad.one)) 0 (DyadHomeo.gaugeR w) ∧
    BandSupported (Dyad.maxD Dyad.two (Dyad.addOne (w.inv Dyad.one))) 0 (DyadHomeo.gaugeL w) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.bfBridge w) (DyadHomeo.comp (DyadHomeo.relBridge w) w) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.bfBridge w) (DyadHomeo.comp (DyadHomeo.nbBridgeTrue w) (DyadHomeo.gaugeR w)) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.bfBridge w) (DyadHomeo.comp (DyadHomeo.gaugeL w) (DyadHomeo.nbBridgeTrue w)) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.invHomeo (DyadHomeo.relBridge w)) (DyadHomeo.dualBridge (DyadHomeo.invHomeo w)) := by
  have hrel : BandSupported (Dyad.addOne (w.inv Dyad.one)) (-1) (DyadHomeo.relBridge w) := by
    have hcut_pos : Dyad.Le Dyad.zero (Dyad.addOne (w.inv Dyad.one)) :=
      Dyad.le_of_lt (Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one)
        (Dyad.one_lt_addOne_of_zero_lt (w.inv_pos (by decide))))
    refine ⟨hcut_pos, fun x _ hxge => ?_⟩
    change Dyad.Eqv (w.inv ((DyadHomeo.bfBridge w).fwd x)) (Dyad.addInt x (-1))
    have hbf := (theorem_bfBridge_exact_three_regions w).2.2.1 x hxge
    exact Dyad.eqv_trans (w.inv_congr hbf)
      (Dyad.eqv_trans (w.inv_fwd (Dyad.subOne x)) (Dyad.eqv_symm (Dyad.addInt_negOne_eqv_subOne x)))
  have hdual : BandSupported (w.fwd Dyad.one) 1 (DyadHomeo.dualBridge w) := by
    refine ⟨Dyad.le_of_lt (w.fwd_pos (by decide)), fun x _ hxge => ?_⟩
    change Dyad.Eqv ((DyadHomeo.lift w).fwd (DyadHomeo.genx.fwd (w.inv x))) (Dyad.addInt x 1)
    have hwinv_ge1 : Dyad.Le Dyad.one (w.inv x) := (DyadHomeo.le_inv_iff w).mpr hxge
    have hwinv_pos : Dyad.Lt Dyad.zero (w.inv x) := Dyad.lt_of_lt_of_le (by decide) hwinv_ge1
    have h1 := DyadHomeo.genx_of_ge_one hwinv_ge1
    have h2 := Dyad.eqv_trans ((DyadHomeo.lift w).fwd_congr h1) (DyadHomeo.lift_addOne w hwinv_pos)
    exact Dyad.eqv_trans h2 (Dyad.eqv_trans (Dyad.addOne_congr (w.fwd_inv x)) (Dyad.eqv_symm (Dyad.addInt_one_eqv_addOne x)))
  have hgR : BandSupported (Dyad.maxD Dyad.one (w.fwd Dyad.one)) 0 (DyadHomeo.gaugeR w) := by
    have hge0 : Dyad.Le Dyad.zero (Dyad.maxD Dyad.one (w.fwd Dyad.one)) :=
      Dyad.le_trans (by decide : Dyad.Le Dyad.zero Dyad.one) (Dyad.le_maxD_left _ _)
    refine ⟨hge0, fun x hx0 hxge => ?_⟩
    have hx_ge1 : Dyad.Le Dyad.one x := Dyad.le_trans (Dyad.le_maxD_left _ _) hxge
    have hx_gew1 : Dyad.Le (w.fwd Dyad.one) x := Dyad.le_trans (Dyad.le_maxD_right _ _) hxge
    change Dyad.Eqv (DyadHomeo.genX.fwd ((DyadHomeo.dualBridge w).fwd x)) (Dyad.addInt x 0)
    have hd := Dyad.eqv_trans (hdual.2 x hx0 hx_gew1) (Dyad.addInt_one_eqv_addOne x)
    have h2le : Dyad.Le Dyad.two (Dyad.addOne x) := (Dyad.two_le_addOne_iff x).mpr hx_ge1
    exact Dyad.eqv_trans (DyadHomeo.genX.fwd_congr hd)
      (Dyad.eqv_trans (DyadHomeo.genX_of_ge_two h2le)
        (Dyad.eqv_trans (Dyad.subOne_addOne x) (Dyad.eqv_symm (Dyad.addInt_zero x))))
  have hgL : BandSupported (Dyad.maxD Dyad.two (Dyad.addOne (w.inv Dyad.one))) 0 (DyadHomeo.gaugeL w) := by
    have hge0 : Dyad.Le Dyad.zero (Dyad.maxD Dyad.two (Dyad.addOne (w.inv Dyad.one))) :=
      Dyad.le_trans (by decide : Dyad.Le Dyad.zero Dyad.two) (Dyad.le_maxD_left _ _)
    refine ⟨hge0, fun x hx0 hxge => ?_⟩
    have hx_ge2 : Dyad.Le Dyad.two x := Dyad.le_trans (Dyad.le_maxD_left _ _) hxge
    have hx_gec : Dyad.Le (Dyad.addOne (w.inv Dyad.one)) x := Dyad.le_trans (Dyad.le_maxD_right _ _) hxge
    change Dyad.Eqv (DyadHomeo.genx.fwd ((DyadHomeo.relBridge w).fwd x)) (Dyad.addInt x 0)
    have hr := Dyad.eqv_trans (hrel.2 x hx0 hx_gec) (Dyad.addInt_negOne_eqv_subOne x)
    have h1le : Dyad.Le Dyad.one (Dyad.subOne x) := (Dyad.addOne_le_iff Dyad.one x).mp
      ((Dyad.le_congr (by decide : Dyad.Eqv (Dyad.addOne Dyad.one) Dyad.two) (Dyad.eqv_refl _)).mpr hx_ge2)
    exact Dyad.eqv_trans (DyadHomeo.genx.fwd_congr hr)
      (Dyad.eqv_trans (DyadHomeo.genx_of_ge_one h1le)
        (Dyad.eqv_trans (Dyad.addOne_subOne x) (Dyad.eqv_symm (Dyad.addInt_zero x))))
  have hfac_rel : DyadHomeo.HomeoEqv (DyadHomeo.bfBridge w) (DyadHomeo.comp (DyadHomeo.relBridge w) w) :=
    fun x _ => Dyad.eqv_symm (w.fwd_inv ((DyadHomeo.bfBridge w).fwd x))
  have hfac_gR : DyadHomeo.HomeoEqv (DyadHomeo.bfBridge w)
      (DyadHomeo.comp (DyadHomeo.nbBridgeTrue w) (DyadHomeo.gaugeR w)) := by
    intro x _
    change Dyad.Eqv ((DyadHomeo.bfBridge w).fwd x)
      ((DyadHomeo.bfBridge w).fwd ((DyadHomeo.nbBridgeTrue w).inv ((DyadHomeo.nbBridgeTrue w).fwd x)))
    exact Dyad.eqv_symm ((DyadHomeo.bfBridge w).fwd_congr ((DyadHomeo.nbBridgeTrue w).inv_fwd x))
  have hfac_gL : DyadHomeo.HomeoEqv (DyadHomeo.bfBridge w)
      (DyadHomeo.comp (DyadHomeo.gaugeL w) (DyadHomeo.nbBridgeTrue w)) := by
    intro x _
    change Dyad.Eqv ((DyadHomeo.bfBridge w).fwd x)
      ((DyadHomeo.nbBridgeTrue w).fwd ((DyadHomeo.nbBridgeTrue w).inv ((DyadHomeo.bfBridge w).fwd x)))
    exact Dyad.eqv_symm ((DyadHomeo.nbBridgeTrue w).fwd_inv ((DyadHomeo.bfBridge w).fwd x))
  have hdual_inv : DyadHomeo.HomeoEqv (DyadHomeo.invHomeo (DyadHomeo.relBridge w))
      (DyadHomeo.dualBridge (DyadHomeo.invHomeo w)) :=
    fun _ _ => Dyad.eqv_refl _
  exact ⟨hrel, hdual, hgR, hgL, hfac_rel, hfac_gR, hfac_gL, hdual_inv⟩

/-- Equivalence of sub-unit preimage agreement (`w₁(t) ≤ 1 ∨ w₂(t) ≤ 1 → w₁(t) = w₂(t)`)
    with inverse agreement on `(0, 1]` (`∀ y ∈ (0, 1], w₁⁻¹(y) = w₂⁻¹(y)`). -/
theorem agree_subPreimage_iff_inv_agree_unit (w1 w2 : DyadHomeo) :
    (∀ t : Dyad, Dyad.Lt Dyad.zero t → (Dyad.Le (w1.fwd t) Dyad.one ∨ Dyad.Le (w2.fwd t) Dyad.one) →
      Dyad.Eqv (w1.fwd t) (w2.fwd t)) ↔
    (∀ y : Dyad, Dyad.Lt Dyad.zero y → Dyad.Le y Dyad.one → Dyad.Eqv (w1.inv y) (w2.inv y)) := by
  constructor
  · intro h y hy0 hy1
    have ht1 : Dyad.Le (w1.fwd (w1.inv y)) Dyad.one :=
      (Dyad.le_congr (Dyad.eqv_symm (w1.fwd_inv y)) (Dyad.eqv_refl _)).mp hy1
    have heq : Dyad.Eqv (w1.fwd (w1.inv y)) (w2.fwd (w1.inv y)) := h (w1.inv y) (w1.inv_pos hy0) (Or.inl ht1)
    have h2 : Dyad.Eqv y (w2.fwd (w1.inv y)) := Dyad.eqv_trans (Dyad.eqv_symm (w1.fwd_inv y)) heq
    exact Dyad.eqv_trans (Dyad.eqv_symm (w2.inv_fwd (w1.inv y))) (w2.inv_congr (Dyad.eqv_symm h2))
  · intro h t ht0 hle
    rcases hle with h1 | h2
    · have hinv := h (w1.fwd t) (w1.fwd_pos ht0) h1
      have ht : Dyad.Eqv t (w2.inv (w1.fwd t)) := Dyad.eqv_trans (Dyad.eqv_symm (w1.inv_fwd t)) hinv
      exact Dyad.eqv_trans (Dyad.eqv_symm (w2.fwd_inv (w1.fwd t))) (w2.fwd_congr (Dyad.eqv_symm ht))
    · have hinv := h (w2.fwd t) (w2.fwd_pos ht0) h2
      have ht : Dyad.Eqv (w1.inv (w2.fwd t)) t := Dyad.eqv_trans hinv (w2.inv_fwd t)
      exact Dyad.eqv_trans (w1.fwd_congr (Dyad.eqv_symm ht)) (w1.fwd_inv (w2.fwd t))

/-- **HEADLINE THEOREM 2 (`theorem_bfBridge_subunit_blindness_invariance`) — THE ERASURE THEOREM**:
    1. **Case 1 (`relBridge` & `gaugeL`)**: If ANY `w₁, w₂ : DyadHomeo` agree on the sub-unit preimage
       (`∀ t > 0, (w₁(t) ≤ 1 ∨ w₂(t) ≤ 1) → w₁(t) = w₂(t)`), then `relBridge w₁ ≈ relBridge w₂`
       AND `gaugeL w₁ ≈ gaugeL w₂` **IDENTICALLY EVERYWHERE ON `(0, ∞)`** — completely blind to
       arbitrary differences above `w₁⁻¹(1)`!
    2. **Case 2 (`dualBridge` & `gaugeR`)**: If ANY `w₁, w₂ : DyadHomeo` agree on `(0, 1]`
       (`∀ t ∈ (0, 1], w₁(t) = w₂(t)`), then `dualBridge w₁ ≈ dualBridge w₂` AND `gaugeR w₁ ≈ gaugeR w₂`
       **IDENTICALLY EVERYWHERE ON `(0, ∞)`** — completely blind to arbitrary differences on `(1, ∞)`!
    3. **Bare `bfBridge`**: Universally on `(0, 1]`, `bfBridge w₁ x = bfBridge w₂ x = x/2`! -/
theorem theorem_bfBridge_subunit_blindness_invariance :
    (∀ w1 w2 : DyadHomeo,
      (∀ t : Dyad, Dyad.Lt Dyad.zero t → (Dyad.Le (w1.fwd t) Dyad.one ∨ Dyad.Le (w2.fwd t) Dyad.one) →
        Dyad.Eqv (w1.fwd t) (w2.fwd t)) →
      DyadHomeo.HomeoEqv (DyadHomeo.relBridge w1) (DyadHomeo.relBridge w2) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.gaugeL w1) (DyadHomeo.gaugeL w2)) ∧
    (∀ w1 w2 : DyadHomeo,
      (∀ t : Dyad, Dyad.Lt Dyad.zero t → Dyad.Le t Dyad.one → Dyad.Eqv (w1.fwd t) (w2.fwd t)) →
      DyadHomeo.HomeoEqv (DyadHomeo.dualBridge w1) (DyadHomeo.dualBridge w2) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.gaugeR w1) (DyadHomeo.gaugeR w2)) ∧
    (∀ w1 w2 : DyadHomeo, ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one →
      Dyad.Eqv ((DyadHomeo.bfBridge w1).fwd x) ((DyadHomeo.bfBridge w2).fwd x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w1 w2 hpre
    have hinv := (agree_subPreimage_iff_inv_agree_unit w1 w2).mp hpre
    have hc_eq : Dyad.Eqv (w1.inv Dyad.one) (w2.inv Dyad.one) := hinv Dyad.one (by decide) (Dyad.le_refl _)
    have hrel : DyadHomeo.HomeoEqv (DyadHomeo.relBridge w1) (DyadHomeo.relBridge w2) := by
      intro x hx0
      cases hx1 : Dyad.leb x Dyad.one with
      | true =>
        have hle1 := Dyad.leb_true_iff.mp hx1
        have hbf1 := (theorem_bfBridge_exact_three_regions w1).1 x hx0 hle1
        have hbf2 := (theorem_bfBridge_exact_three_regions w2).1 x hx0 hle1
        have hhalf_le1 : Dyad.Le (Dyad.half x) Dyad.one :=
          Dyad.le_trans ((Dyad.half_le_halfOne_iff x).mpr hle1) (by decide)
        change Dyad.Eqv (w1.inv ((DyadHomeo.bfBridge w1).fwd x)) (w2.inv ((DyadHomeo.bfBridge w2).fwd x))
        exact Dyad.eqv_trans (w1.inv_congr hbf1)
          (Dyad.eqv_trans (hinv (Dyad.half x) (Dyad.half_pos hx0) hhalf_le1) (w2.inv_congr (Dyad.eqv_symm hbf2)))
      | false =>
        have hgt1 := Dyad.leb_false_iff.mp hx1
        cases hxc : Dyad.leb x (Dyad.addOne (w1.inv Dyad.one)) with
        | true =>
          have hle_c1 := Dyad.leb_true_iff.mp hxc
          have hle_c2 : Dyad.Le x (Dyad.addOne (w2.inv Dyad.one)) :=
            (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.addOne_congr hc_eq)).mp hle_c1
          have hsub_pos := Dyad.zero_lt_subOne_of_one_lt hgt1
          have hw1_le1 : Dyad.Le (w1.fwd (Dyad.subOne x)) Dyad.one :=
            (DyadHomeo.le_inv_iff w1).mp ((Dyad.le_addOne_iff x _).mp hle_c1)
          have hw_eq : Dyad.Eqv (w1.fwd (Dyad.subOne x)) (w2.fwd (Dyad.subOne x)) :=
            hpre (Dyad.subOne x) hsub_pos (Or.inl hw1_le1)
          have hbf1 := (theorem_bfBridge_exact_three_regions w1).2.1 x hgt1 hle_c1
          have hbf2 := (theorem_bfBridge_exact_three_regions w2).2.1 x hgt1 hle_c2
          have hmid_pos : Dyad.Lt Dyad.zero (Dyad.half (Dyad.addOne (w1.fwd (Dyad.subOne x)))) :=
            Dyad.half_pos (Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one)
              (Dyad.one_lt_addOne_of_zero_lt (w1.fwd_pos hsub_pos)))
          have hmid_le1 : Dyad.Le (Dyad.half (Dyad.addOne (w1.fwd (Dyad.subOne x)))) Dyad.one :=
            (Dyad.half_le_one_iff _).mpr ((Dyad.addOne_le_two_iff _).mpr hw1_le1)
          change Dyad.Eqv (w1.inv ((DyadHomeo.bfBridge w1).fwd x)) (w2.inv ((DyadHomeo.bfBridge w2).fwd x))
          refine Dyad.eqv_trans (w1.inv_congr hbf1) ?_
          refine Dyad.eqv_trans (hinv _ hmid_pos hmid_le1) ?_
          exact w2.inv_congr (Dyad.eqv_trans (Dyad.half_congr (Dyad.addOne_congr hw_eq)) (Dyad.eqv_symm hbf2))
        | false =>
          have hge_c1 := Dyad.le_of_lt (Dyad.leb_false_iff.mp hxc)
          have hge_c2 : Dyad.Le (Dyad.addOne (w2.inv Dyad.one)) x :=
            (Dyad.le_congr (Dyad.addOne_congr hc_eq) (Dyad.eqv_refl _)).mp hge_c1
          have ha1 := (theorem_bfBridge_universal_highray_annihilation w1).1.2 x hx0 hge_c1
          have ha2 := (theorem_bfBridge_universal_highray_annihilation w2).1.2 x hx0 hge_c2
          exact Dyad.eqv_trans ha1 (Dyad.eqv_symm ha2)
    have hgL : DyadHomeo.HomeoEqv (DyadHomeo.gaugeL w1) (DyadHomeo.gaugeL w2) :=
      fun x hx => DyadHomeo.genx.fwd_congr (hrel x hx)
    exact ⟨hrel, hgL⟩
  · intro w1 w2 hdom
    have hw1_eq : Dyad.Eqv (w1.fwd Dyad.one) (w2.fwd Dyad.one) := hdom Dyad.one (by decide) (Dyad.le_refl _)
    have hinv_dom : ∀ y : Dyad, Dyad.Lt Dyad.zero y → Dyad.Le y (w1.fwd Dyad.one) →
        Dyad.Eqv (w1.inv y) (w2.inv y) := by
      intro y hy0 hyle
      have ht_le1 : Dyad.Le (w1.inv y) Dyad.one := (DyadHomeo.inv_le_iff w1).mpr hyle
      have heq := hdom (w1.inv y) (w1.inv_pos hy0) ht_le1
      have h2 : Dyad.Eqv y (w2.fwd (w1.inv y)) := Dyad.eqv_trans (Dyad.eqv_symm (w1.fwd_inv y)) heq
      exact Dyad.eqv_trans (Dyad.eqv_symm (w2.inv_fwd (w1.inv y))) (w2.inv_congr (Dyad.eqv_symm h2))
    have hdual : DyadHomeo.HomeoEqv (DyadHomeo.dualBridge w1) (DyadHomeo.dualBridge w2) := by
      intro x hx0
      cases hle : Dyad.leb x (w1.fwd Dyad.one) with
      | false =>
        have hge1 := Dyad.le_of_lt (Dyad.leb_false_iff.mp hle)
        have hge2 : Dyad.Le (w2.fwd Dyad.one) x :=
          (Dyad.le_congr hw1_eq (Dyad.eqv_refl _)).mp hge1
        have ha1 := (theorem_bfBridge_universal_highray_annihilation w1).2.1.2 x hx0 hge1
        have ha2 := (theorem_bfBridge_universal_highray_annihilation w2).2.1.2 x hx0 hge2
        exact Dyad.eqv_trans ha1 (Dyad.eqv_symm ha2)
      | true =>
        have hxle := Dyad.leb_true_iff.mp hle
        have hu_eq : Dyad.Eqv (w1.inv x) (w2.inv x) := hinv_dom x hx0 hxle
        have hu_le1 : Dyad.Le (w1.inv x) Dyad.one := (DyadHomeo.inv_le_iff w1).mpr hxle
        have hu2_le1 : Dyad.Le (w2.inv x) Dyad.one :=
          (Dyad.le_congr hu_eq (Dyad.eqv_refl _)).mp hu_le1
        have hx0_1 := DyadHomeo.genx_of_le_one hu_le1
        have hx0_2 := DyadHomeo.genx_of_le_one hu2_le1
        change Dyad.Eqv ((DyadHomeo.lift w1).fwd (DyadHomeo.genx.fwd (w1.inv x)))
                        ((DyadHomeo.lift w2).fwd (DyadHomeo.genx.fwd (w2.inv x)))
        cases hd : Dyad.leb (Dyad.dbl (w1.inv x)) Dyad.one with
        | true =>
          have hd1 := Dyad.leb_true_iff.mp hd
          have hd2 : Dyad.Le (Dyad.dbl (w2.inv x)) Dyad.one :=
            (Dyad.le_congr (Dyad.dbl_congr hu_eq) (Dyad.eqv_refl _)).mp hd1
          have hL := Dyad.eqv_trans ((DyadHomeo.lift w1).fwd_congr hx0_1) (DyadHomeo.lift_of_le_one w1 hd1)
          have hR := Dyad.eqv_trans ((DyadHomeo.lift w2).fwd_congr hx0_2) (DyadHomeo.lift_of_le_one w2 hd2)
          exact Dyad.eqv_trans hL (Dyad.eqv_trans (Dyad.dbl_congr hu_eq) (Dyad.eqv_symm hR))
        | false =>
          have hd1 := Dyad.leb_false_iff.mp hd
          have hd2 : Dyad.Lt Dyad.one (Dyad.dbl (w2.inv x)) :=
            (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.dbl_congr hu_eq)).mp hd1
          have hsub_pos := Dyad.zero_lt_subOne_of_one_lt hd1
          have hsub_le1 : Dyad.Le (Dyad.subOne (Dyad.dbl (w1.inv x))) Dyad.one :=
            (Dyad.le_addOne_iff _ Dyad.one).mp
              (Dyad.le_trans ((Dyad.dbl_le_two_iff _).mpr hu_le1) (by decide))
          have hw_eq := hdom _ hsub_pos hsub_le1
          have hL := Dyad.eqv_trans ((DyadHomeo.lift w1).fwd_congr hx0_1) (DyadHomeo.lift_of_gt_one w1 hd1)
          have hR := Dyad.eqv_trans ((DyadHomeo.lift w2).fwd_congr hx0_2) (DyadHomeo.lift_of_gt_one w2 hd2)
          refine Dyad.eqv_trans hL (Dyad.eqv_trans (Dyad.addOne_congr hw_eq) ?_)
          exact Dyad.eqv_trans (Dyad.addOne_congr (w2.fwd_congr (Dyad.subOne_congr (Dyad.dbl_congr hu_eq))))
            (Dyad.eqv_symm hR)
    have hgR : DyadHomeo.HomeoEqv (DyadHomeo.gaugeR w1) (DyadHomeo.gaugeR w2) :=
      fun x hx => DyadHomeo.genX.fwd_congr (hdual x hx)
    exact ⟨hdual, hgR⟩
  · intro w1 w2 x hx0 hx1
    exact Dyad.eqv_trans ((theorem_bfBridge_exact_three_regions w1).1 x hx0 hx1)
      (Dyad.eqv_symm ((theorem_bfBridge_exact_three_regions w2).1 x hx0 hx1))

/-- **HEADLINE THEOREM 3 (`theorem_bfBridge_highband_gauge_invariance`) — PURE GROUP-ALGEBRA KERNEL**:
    For EVERY `w, h : DyadHomeo` where `FixesSubUnit h` (`∀ t ∈ (0, 1], h(t) = t`, including EVERY
    high-band element `h = lift g` supported on `[1, ∞)`!):
    - `relBridge (w ; h) ≈ relBridge w` AND `gaugeL (w ; h) ≈ gaugeL w`,
    - `dualBridge (h ; w) ≈ dualBridge w` AND `gaugeR (h ; w) ≈ gaugeR w`! -/
theorem theorem_bfBridge_highband_gauge_invariance (w h : DyadHomeo) (hh : FixesSubUnit h) :
    DyadHomeo.HomeoEqv (DyadHomeo.relBridge (DyadHomeo.comp w h)) (DyadHomeo.relBridge w) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.gaugeL (DyadHomeo.comp w h)) (DyadHomeo.gaugeL w) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.dualBridge (DyadHomeo.comp h w)) (DyadHomeo.dualBridge w) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.gaugeR (DyadHomeo.comp h w)) (DyadHomeo.gaugeR w) := by
  have h1 : ∀ y : Dyad, Dyad.Lt Dyad.zero y → Dyad.Le y Dyad.one →
      Dyad.Eqv ((DyadHomeo.comp w h).inv y) (w.inv y) := by
    intro y hy0 hy1
    change Dyad.Eqv (w.inv (h.inv y)) (w.inv y)
    exact w.inv_congr (fixesSubUnit_inv hh y hy0 hy1)
  have hpre := (agree_subPreimage_iff_inv_agree_unit (DyadHomeo.comp w h) w).mpr h1
  have hc1 := theorem_bfBridge_subunit_blindness_invariance.1 (DyadHomeo.comp w h) w hpre
  have hdom : ∀ t : Dyad, Dyad.Lt Dyad.zero t → Dyad.Le t Dyad.one →
      Dyad.Eqv ((DyadHomeo.comp h w).fwd t) (w.fwd t) :=
    fun t ht0 ht1 => w.fwd_congr (hh t ht0 ht1)
  have hc2 := theorem_bfBridge_subunit_blindness_invariance.2.1 (DyadHomeo.comp h w) w hdom
  exact ⟨hc1.1, hc1.2, hc2.1, hc2.2⟩

/-- Specialized `lift g` corollary: every high-band perturbation `lift g` is in the exact kernel! -/
theorem theorem_bfBridge_lift_kernel_corollary (w g : DyadHomeo) :
    DyadHomeo.HomeoEqv (DyadHomeo.relBridge (DyadHomeo.comp w (DyadHomeo.lift g))) (DyadHomeo.relBridge w) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.dualBridge (DyadHomeo.comp (DyadHomeo.lift g) w)) (DyadHomeo.dualBridge w) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.gaugeR (DyadHomeo.comp (DyadHomeo.lift g) w)) (DyadHomeo.gaugeR w) ∧
    DyadHomeo.HomeoEqv (DyadHomeo.gaugeL (DyadHomeo.comp w (DyadHomeo.lift g))) (DyadHomeo.gaugeL w) := by
  have hk := theorem_bfBridge_highband_gauge_invariance w (DyadHomeo.lift g) (fixesSubUnit_lift g)
  exact ⟨hk.1, hk.2.2.1, hk.2.2.2, hk.2.1⟩

-- =============================================================================
-- SECTION 5: HEADLINE THEOREM 4 — `BF`-VS-`NB` REGISTER ERASURE DICHOTOMY
--            (BOTH HIGH-BAND `(1, 2)` AND SUB-UNIT `(0, 1)` `68B6` REGISTERS!)
-- =============================================================================

/-- Standard Thompson-`F` generator `c_0 = x_0 ; [x_0] ; X ; X` (`FixesGeOne c0`). -/
def c0 : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genx))
                 (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX)

def c1 : DyadHomeo := DyadHomeo.dOp c0
def c2 : DyadHomeo := DyadHomeo.dOp c1

/-- Canonical `68B6` sub-unit register `BUMP_BF_1 = c_2 ; c_1⁻¹` (supported strictly inside `(1/8, 1/2)`). -/
def bumpBF1 : DyadHomeo := DyadHomeo.comp c2 (DyadHomeo.invHomeo c1)

/-- Canonical `68B6` BFLW TQBF register `g_BFLW = dOp(BUMP_BF_1)` (supported strictly inside `(1/16, 1/4)`). -/
def gBFLW : DyadHomeo := DyadHomeo.dOp bumpBF1

/-- Canonical high-band `(1, 2)` register `highBump = lift(BUMP_BF_1)` (supported inside `(9/8, 3/2)`). -/
def highBump : DyadHomeo := DyadHomeo.lift bumpBF1

theorem fixesGeOne_c0 : FixesGeOne c0 := by
  intro t ht
  have ht0 : Dyad.Lt Dyad.zero t := Dyad.lt_of_lt_of_le (by decide) ht
  change Dyad.Eqv (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd t)))) t
  have h1 := DyadHomeo.genx_of_ge_one ht
  have h2 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genx).fwd_congr h1)
    (Dyad.eqv_trans (DyadHomeo.lift_addOne DyadHomeo.genx ht0) (Dyad.addOne_congr (DyadHomeo.genx_of_ge_one ht)))
  have hge2a : Dyad.Le Dyad.two (Dyad.addOne (Dyad.addOne t)) :=
    Dyad.le_of_lt ((Dyad.two_lt_addOne_iff _).mpr (Dyad.one_lt_addOne_of_zero_lt ht0))
  have h3 := Dyad.eqv_trans (DyadHomeo.genX.fwd_congr h2)
    (Dyad.eqv_trans (DyadHomeo.genX_of_ge_two hge2a) (Dyad.subOne_addOne _))
  have hge2b : Dyad.Le Dyad.two (Dyad.addOne t) := (Dyad.two_le_addOne_iff t).mpr ht
  exact Dyad.eqv_trans (DyadHomeo.genX.fwd_congr h3)
    (Dyad.eqv_trans (DyadHomeo.genX_of_ge_two hge2b) (Dyad.subOne_addOne t))

theorem fixesGeOne_dOp {f : DyadHomeo} (hf : FixesGeOne f) : FixesGeOne (DyadHomeo.dOp f) := by
  intro t ht
  have ht0 : Dyad.Lt Dyad.zero t := Dyad.lt_of_lt_of_le (by decide) ht
  change Dyad.Eqv (DyadHomeo.genX.fwd (f.fwd (DyadHomeo.genx.fwd t))) t
  have h1 := DyadHomeo.genx_of_ge_one ht
  have hge1 : Dyad.Le Dyad.one (DyadHomeo.genx.fwd t) :=
    (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp
      (Dyad.le_of_lt (Dyad.one_lt_addOne_of_zero_lt ht0))
  exact Dyad.eqv_trans (DyadHomeo.genX.fwd_congr (hf _ hge1)) (DyadHomeo.genx.inv_fwd t)

theorem fixesGeOne_inv {f : DyadHomeo} (hf : FixesGeOne f) : FixesGeOne (DyadHomeo.invHomeo f) := by
  intro t ht
  exact Dyad.eqv_trans (f.inv_congr (Dyad.eqv_symm (hf t ht))) (f.inv_fwd t)

theorem fixesGeOne_comp {u v : DyadHomeo} (hu : FixesGeOne u) (hv : FixesGeOne v) :
    FixesGeOne (DyadHomeo.comp u v) :=
  fun t ht => Dyad.eqv_trans (v.fwd_congr (hu t ht)) (hv t ht)

theorem fixesGeOne_c1 : FixesGeOne c1 := fixesGeOne_dOp fixesGeOne_c0
theorem fixesGeOne_c2 : FixesGeOne c2 := fixesGeOne_dOp fixesGeOne_c1
theorem fixesGeOne_bumpBF1 : FixesGeOne bumpBF1 := fixesGeOne_comp fixesGeOne_c2 (fixesGeOne_inv fixesGeOne_c1)
theorem fixesGeOne_gBFLW : FixesGeOne gBFLW := fixesGeOne_dOp fixesGeOne_bumpBF1
theorem fixesSubUnit_highBump : FixesSubUnit highBump := fixesSubUnit_lift bumpBF1

/-- Universal `BF` Conjugation Erasure: for EVERY `w : DyadHomeo` and EVERY `FixesGeOne V`,
    `bfBridge(w)⁻¹ ; V ; bfBridge(w) ≈ dOp(V)` (100% blind to `w`!). -/
theorem theorem_bfBridge_conj_erases_w_universally (w V : DyadHomeo) (hV : FixesGeOne V) :
    DyadHomeo.HomeoEqv (DyadHomeo.conj V (DyadHomeo.bfBridge w)) (DyadHomeo.dOp V) := by
  intro x hx0
  let B := DyadHomeo.bfBridge w
  change Dyad.Eqv (B.fwd (V.fwd (B.inv x))) (DyadHomeo.genX.fwd (V.fwd (DyadHomeo.genx.fwd x)))
  cases hle : Dyad.leb x Dyad.halfOne with
  | true =>
    have hxh := Dyad.leb_true_iff.mp hle
    have hdx_le1 : Dyad.Le (Dyad.dbl x) Dyad.one := (Dyad.dbl_le_one_iff x).mpr hxh
    have hB_dx : Dyad.Eqv (B.fwd (Dyad.dbl x)) x :=
      Dyad.eqv_trans ((theorem_bfBridge_exact_three_regions w).1 (Dyad.dbl x) (Dyad.dbl_pos hx0) hdx_le1)
        (Dyad.half_dbl x)
    have hBinv : Dyad.Eqv (B.inv x) (Dyad.dbl x) :=
      Dyad.eqv_trans (B.inv_congr (Dyad.eqv_symm hB_dx)) (B.inv_fwd (Dyad.dbl x))
    have hV_le1 : Dyad.Le (V.fwd (Dyad.dbl x)) Dyad.one :=
      (Dyad.le_congr (Dyad.eqv_refl _) (hV Dyad.one (Dyad.le_refl _))).mp (DyadHomeo.fwd_le_mono V hdx_le1)
    have hV_le1' : Dyad.Le (V.fwd (B.inv x)) Dyad.one :=
      (Dyad.le_congr (V.fwd_congr (Dyad.eqv_symm hBinv)) (Dyad.eqv_refl _)).mp hV_le1
    have hL := Dyad.eqv_trans
      ((theorem_bfBridge_exact_three_regions w).1 (V.fwd (B.inv x)) (V.fwd_pos (B.inv_pos hx0)) hV_le1')
      (Dyad.half_congr (V.fwd_congr hBinv))
    have hx_le1 : Dyad.Le x Dyad.one := Dyad.le_trans hxh (by decide)
    have hgenx := DyadHomeo.genx_of_le_one hx_le1
    have hV_le2 : Dyad.Le (V.fwd (DyadHomeo.genx.fwd x)) Dyad.two :=
      Dyad.le_trans ((Dyad.le_congr (V.fwd_congr (Dyad.eqv_symm hgenx)) (Dyad.eqv_refl _)).mp hV_le1) (by decide)
    have hR := Dyad.eqv_trans (DyadHomeo.genX_of_le_two hV_le2) (Dyad.half_congr (V.fwd_congr hgenx))
    exact Dyad.eqv_trans hL (Dyad.eqv_symm hR)
  | false =>
    have hxgt := Dyad.leb_false_iff.mp hle
    have hB1 : Dyad.Eqv (B.fwd Dyad.one) Dyad.halfOne := (theorem_bfBridge_exact_three_regions w).2.2.2.1
    have hBinv1 : Dyad.Eqv (B.inv Dyad.halfOne) Dyad.one :=
      Dyad.eqv_trans (B.inv_congr (Dyad.eqv_symm hB1)) (B.inv_fwd Dyad.one)
    have hBinv_gt1 : Dyad.Lt Dyad.one (B.inv x) :=
      (Dyad.lt_congr hBinv1 (Dyad.eqv_refl _)).mp (DyadHomeo.inv_mono B hxgt)
    have hL := Dyad.eqv_trans (B.fwd_congr (hV (B.inv x) (Dyad.le_of_lt hBinv_gt1))) (B.fwd_inv x)
    have hgenx_ge1 : Dyad.Le Dyad.one (DyadHomeo.genx.fwd x) := by
      cases hx1 : Dyad.leb x Dyad.one with
      | true =>
        have hg := DyadHomeo.genx_of_le_one (Dyad.leb_true_iff.mp hx1)
        exact (Dyad.le_congr (by decide : Dyad.Eqv (Dyad.dbl Dyad.halfOne) Dyad.one) (Dyad.eqv_symm hg)).mp
          ((Dyad.dbl_le_dbl_iff _ _).mpr (Dyad.le_of_lt hxgt))
      | false =>
        have hg := DyadHomeo.genx_of_ge_one (Dyad.le_of_lt (Dyad.leb_false_iff.mp hx1))
        exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hg)).mp
          (Dyad.le_of_lt (Dyad.one_lt_addOne_of_zero_lt hx0))
    have hR := Dyad.eqv_trans (DyadHomeo.genX.fwd_congr (hV _ hgenx_ge1)) (DyadHomeo.genx.inv_fwd x)
    exact Dyad.eqv_trans hL (Dyad.eqv_symm hR)

/-- Universal `NB` Conjugation Formula: for EVERY `w, V : DyadHomeo`,
    `nbBridgeTrue(w)⁻¹ ; V ; nbBridgeTrue(w) ≈ conj (dOp V) w` (faithfully depends on `w`!). -/
theorem theorem_nbBridgeTrue_conj_equals_dOp_conj_w (w V : DyadHomeo) :
    DyadHomeo.HomeoEqv (DyadHomeo.conj V (DyadHomeo.nbBridgeTrue w)) (DyadHomeo.conj (DyadHomeo.dOp V) w) :=
  fun _ _ => Dyad.eqv_refl _

/-- **HEADLINE THEOREM 4 (`theorem_bfBridge_vs_nbBridge_erasure_dichotomy`)**:
    Constructively proves BOTH halves of the `BF`-vs-`NB` register erasure dichotomy:
    1. **High-Band `(1, 2)` Register (`highBump = lift bumpBF1`)**:
       - `relBridge (w ; highBump) ≈ relBridge w` AND `gaugeR (highBump ; w) ≈ gaugeR w` (annihilated!),
       - `¬ HomeoEqv (nbBridgeTrue highBump) (nbBridgeTrue id)` (witness `x = 9/4`: `11/8 ≠ 5/4`, preserved!).
    2. **Sub-Unit `(0, 1)` `68B6` `TQBF` Register (`bumpBF1` & `gBFLW`)**:
       - `∀ w V, FixesGeOne V → conj V (bfBridge w) ≈ dOp V` (`BF` erases `w` universally!),
       - `∀ w V, FixesGeOne V → conj V (nbBridgeTrue w) ≈ conj (dOp V) w` (`NB` preserves `w`-conjugation!),
       - Explicit conjugation separation: `¬ HomeoEqv (conj bumpBF1 (nbBridgeTrue genX)) (dOp bumpBF1)` (at `x = 1/16`: `3/32 ≠ 1/16`),
       - Explicit pointwise erasure at `x = 1/2`: `(bfBridge bumpBF1)(1/2) = 1/4 = (bfBridge id)(1/2)` whereas
         `¬ Eqv ((nbBridgeTrue bumpBF1)(1/2)) ((nbBridgeTrue id)(1/2))` (`3/8 ≠ 1/4`)!
    3. **Universal `w(1) ≤ 1` `FixesGeOne` Discrepancy**:
       Every `w` on the `NB` `branch = True` path (`w(1) ≤ 1`) satisfies `FixesGeOne (gaugeR w)`! -/
theorem theorem_bfBridge_vs_nbBridge_erasure_dichotomy :
    (∀ w : DyadHomeo,
      DyadHomeo.HomeoEqv (DyadHomeo.relBridge (DyadHomeo.comp w highBump)) (DyadHomeo.relBridge w) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.gaugeR (DyadHomeo.comp highBump w)) (DyadHomeo.gaugeR w)) ∧
    ¬ DyadHomeo.HomeoEqv (DyadHomeo.nbBridgeTrue highBump) (DyadHomeo.nbBridgeTrue DyadHomeo.id) ∧
    (∀ w V : DyadHomeo, FixesGeOne V →
      DyadHomeo.HomeoEqv (DyadHomeo.conj V (DyadHomeo.bfBridge w)) (DyadHomeo.dOp V) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.conj V (DyadHomeo.nbBridgeTrue w)) (DyadHomeo.conj (DyadHomeo.dOp V) w)) ∧
    ¬ DyadHomeo.HomeoEqv (DyadHomeo.conj bumpBF1 (DyadHomeo.nbBridgeTrue DyadHomeo.genX)) (DyadHomeo.dOp bumpBF1) ∧
    (Dyad.Eqv ((DyadHomeo.bfBridge bumpBF1).fwd Dyad.halfOne) ((DyadHomeo.bfBridge DyadHomeo.id).fwd Dyad.halfOne) ∧
     ¬ Dyad.Eqv ((DyadHomeo.nbBridgeTrue bumpBF1).fwd Dyad.halfOne) ((DyadHomeo.nbBridgeTrue DyadHomeo.id).fwd Dyad.halfOne)) ∧
    (∀ w : DyadHomeo, Dyad.Le (w.fwd Dyad.one) Dyad.one → FixesGeOne (DyadHomeo.gaugeR w)) := by
  have h1 : ∀ w : DyadHomeo,
      DyadHomeo.HomeoEqv (DyadHomeo.relBridge (DyadHomeo.comp w highBump)) (DyadHomeo.relBridge w) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.gaugeR (DyadHomeo.comp highBump w)) (DyadHomeo.gaugeR w) := by
    intro w
    have hk := theorem_bfBridge_highband_gauge_invariance w highBump fixesSubUnit_highBump
    exact ⟨hk.1, hk.2.2.2⟩
  have h2 : ¬ DyadHomeo.HomeoEqv (DyadHomeo.nbBridgeTrue highBump) (DyadHomeo.nbBridgeTrue DyadHomeo.id) := by
    intro heq
    have hpt := heq Dyad.nineQuarters (by decide)
    have hne : ¬ Dyad.Eqv ((DyadHomeo.nbBridgeTrue highBump).fwd Dyad.nineQuarters)
                          ((DyadHomeo.nbBridgeTrue DyadHomeo.id).fwd Dyad.nineQuarters) := by decide +kernel
    exact hne hpt
  have h3 : ∀ w V : DyadHomeo, FixesGeOne V →
      DyadHomeo.HomeoEqv (DyadHomeo.conj V (DyadHomeo.bfBridge w)) (DyadHomeo.dOp V) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.conj V (DyadHomeo.nbBridgeTrue w)) (DyadHomeo.conj (DyadHomeo.dOp V) w) :=
    fun w V hV => ⟨theorem_bfBridge_conj_erases_w_universally w V hV,
                   theorem_nbBridgeTrue_conj_equals_dOp_conj_w w V⟩
  have h4 : ¬ DyadHomeo.HomeoEqv (DyadHomeo.conj bumpBF1 (DyadHomeo.nbBridgeTrue DyadHomeo.genX)) (DyadHomeo.dOp bumpBF1) := by
    intro heq
    have hpt := heq Dyad.sixteenth (by decide)
    have hne : ¬ Dyad.Eqv ((DyadHomeo.conj bumpBF1 (DyadHomeo.nbBridgeTrue DyadHomeo.genX)).fwd Dyad.sixteenth)
                          ((DyadHomeo.dOp bumpBF1).fwd Dyad.sixteenth) := by decide +kernel
    exact hne hpt
  have h5 : Dyad.Eqv ((DyadHomeo.bfBridge bumpBF1).fwd Dyad.halfOne) ((DyadHomeo.bfBridge DyadHomeo.id).fwd Dyad.halfOne) ∧
            ¬ Dyad.Eqv ((DyadHomeo.nbBridgeTrue bumpBF1).fwd Dyad.halfOne) ((DyadHomeo.nbBridgeTrue DyadHomeo.id).fwd Dyad.halfOne) :=
    ⟨by decide +kernel, by decide +kernel⟩
  have h6 : ∀ w : DyadHomeo, Dyad.Le (w.fwd Dyad.one) Dyad.one → FixesGeOne (DyadHomeo.gaugeR w) := by
    intro w hw1 x hx1
    have hmax : Dyad.Le (Dyad.maxD Dyad.one (w.fwd Dyad.one)) x :=
      Dyad.maxD_le_iff.mpr ⟨hx1, Dyad.le_trans hw1 hx1⟩
    have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (by decide) hx1
    exact Dyad.eqv_trans ((theorem_bfBridge_universal_highray_annihilation w).2.2.1.2 x hx0 hmax)
      (Dyad.addInt_zero x)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

-- =============================================================================
-- SECTION 6: HEADLINE THEOREMS 5 & 6 —
--            CUTOFF RESET (`R_min ≤ 2` / `R_min ≤ 1`), SHARP BARE-`bfBridge`
--            REFUTATION, SUB-UNIT TRUNCATION SOUNDNESS, & EXECUTABLE `BF` `OpNet`
-- =============================================================================

/-- **HEADLINE THEOREM 5 (`theorem_bfBridge_Rmin_reset_le_2_when_w1_ge_1`)**:
    1. **Case 1 Unconditional Reset (`R_live ≤ 2`)**: Whenever `w(1) ≥ 1` (`↔ w⁻¹(1) ≤ 1`),
       `IntBand 2 (-1) (relBridge w)` AND `IntBand 2 0 (gaugeL w)` hold unconditionally
       (independent of `d_max(t)` and `R_min(w)`)!
    2. **Case 2 Unconditional Reset (`R_live ≤ 1`)**: Whenever `w(1) ≤ 1`,
       `IntBand 1 1 (dualBridge w)` AND `IntBand 1 0 (gaugeR w)` (`FixesGeOne (gaugeR w)`)!
    3. **Sharp Bare-`bfBridge` Characterization**:
       - Sufficient: `IntBand 1 Δ w ∧ 0 ≤ Δ → IntBand 2 (Δ - 1) (bfBridge w)`,
       - Honest Refutation: `w := lift genx` satisfies `1 ≤ w(1)`, yet
         `¬ IntBand 2 0 (bfBridge (lift genx))` (witness `x = 5/2`: `bfBridge(lift genx)(5/2) = 2 ≠ 5/2`)
         AND `¬ HomeoEqv (bfBridge (lift genx)) (bfBridge id)`! -/
theorem theorem_bfBridge_Rmin_reset_le_2_when_w1_ge_1 :
    (∀ w : DyadHomeo, Dyad.Le Dyad.one (w.fwd Dyad.one) →
      IntBand 2 (-1) (DyadHomeo.relBridge w) ∧ IntBand 2 0 (DyadHomeo.gaugeL w)) ∧
    (∀ w : DyadHomeo, Dyad.Le (w.fwd Dyad.one) Dyad.one →
      IntBand 1 1 (DyadHomeo.dualBridge w) ∧ IntBand 1 0 (DyadHomeo.gaugeR w)) ∧
    (∀ w : DyadHomeo, ∀ Δ : Int, IntBand 1 Δ w → 0 ≤ Δ → IntBand 2 (Δ - 1) (DyadHomeo.bfBridge w)) ∧
    (Dyad.Le Dyad.one ((DyadHomeo.lift DyadHomeo.genx).fwd Dyad.one) ∧
     ¬ IntBand 2 0 (DyadHomeo.bfBridge (DyadHomeo.lift DyadHomeo.genx)) ∧
     ¬ DyadHomeo.HomeoEqv (DyadHomeo.bfBridge (DyadHomeo.lift DyadHomeo.genx)) (DyadHomeo.bfBridge DyadHomeo.id)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw1
    have hwinv_le1 : Dyad.Le (w.inv Dyad.one) Dyad.one := (DyadHomeo.inv_le_iff w).mpr hw1
    have hcut_le2 : Dyad.Le (Dyad.addOne (w.inv Dyad.one)) Dyad.two := (Dyad.addOne_le_two_iff _).mpr hwinv_le1
    have hmax_le2 : Dyad.Le (Dyad.maxD Dyad.two (Dyad.addOne (w.inv Dyad.one))) Dyad.two :=
      Dyad.maxD_le_iff.mpr ⟨Dyad.le_refl _, hcut_le2⟩
    have ha := theorem_bfBridge_universal_highray_annihilation w
    refine ⟨⟨by decide, fun x hx0 hx2 => ha.1.2 x hx0 (Dyad.le_trans hcut_le2 hx2)⟩,
            ⟨by decide, fun x hx0 hx2 => ha.2.2.2.1.2 x hx0 (Dyad.le_trans hmax_le2 hx2)⟩⟩
  · intro w hw1
    have hmax_le1 : Dyad.Le (Dyad.maxD Dyad.one (w.fwd Dyad.one)) Dyad.one :=
      Dyad.maxD_le_iff.mpr ⟨Dyad.le_refl _, hw1⟩
    have ha := theorem_bfBridge_universal_highray_annihilation w
    refine ⟨⟨by decide, fun x hx0 hx1 => ha.2.1.2 x hx0 (Dyad.le_trans hw1 hx1)⟩,
            ⟨by decide, fun x hx0 hx1 => ha.2.2.1.2 x hx0 (Dyad.le_trans hmax_le1 hx1)⟩⟩
  · intro w Δ hb hΔ
    refine ⟨by decide, fun x _ hx2 => ?_⟩
    have hsub_ge1 : Dyad.Le Dyad.one (Dyad.subOne x) :=
      (Dyad.addOne_le_iff Dyad.one x).mp
        ((Dyad.le_congr (by decide : Dyad.Eqv (Dyad.addOne Dyad.one) Dyad.two) (Dyad.eqv_refl _)).mpr hx2)
    have hw1_ge1 : Dyad.Le Dyad.one (w.fwd Dyad.one) := by
      have h1 := hb.2 Dyad.one (by decide) (Dyad.le_refl _)
      have h2 : Dyad.Le Dyad.one (Dyad.addInt Dyad.one Δ) := by
        have h3 := Dyad.addInt_ofInt 1 Δ
        exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h3)).mp ((Dyad.ofInt_le_iff 1 (1 + Δ)).mpr (by omega))
      exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp h2
    have hcut_le2 : Dyad.Le (Dyad.addOne (w.inv Dyad.one)) Dyad.two :=
      (Dyad.addOne_le_two_iff _).mpr ((DyadHomeo.inv_le_iff w).mpr hw1_ge1)
    have hbf := (theorem_bfBridge_exact_three_regions w).2.2.1 x (Dyad.le_trans hcut_le2 hx2)
    have hw_sub := hb.2 (Dyad.subOne x) (Dyad.lt_of_lt_of_le (by decide) hsub_ge1) hsub_ge1
    refine Dyad.eqv_trans hbf (Dyad.eqv_trans hw_sub ?_)
    refine Dyad.eqv_trans (Dyad.addInt_congr (Dyad.eqv_symm (Dyad.addInt_negOne_eqv_subOne x)) Δ) ?_
    refine Dyad.eqv_trans (Dyad.addInt_add x (-1) Δ) ?_
    have heq : (-1 : Int) + Δ = Δ - 1 := by omega
    rw [heq]; exact Dyad.eqv_refl _
  · refine ⟨by decide, ?_, ?_⟩
    · intro hband
      have hpt := hband.2 Dyad.fiveHalves (by decide) (by decide)
      have hne : ¬ Dyad.Eqv ((DyadHomeo.bfBridge (DyadHomeo.lift DyadHomeo.genx)).fwd Dyad.fiveHalves)
                            (Dyad.addInt Dyad.fiveHalves 0) := by decide
      exact hne hpt
    · intro heq
      have hpt := heq Dyad.fiveHalves (by decide)
      have hne : ¬ Dyad.Eqv ((DyadHomeo.bfBridge (DyadHomeo.lift DyadHomeo.genx)).fwd Dyad.fiveHalves)
                            ((DyadHomeo.bfBridge DyadHomeo.id).fwd Dyad.fiveHalves) := by decide
      exact hne hpt

/-- Helper lemma: `(raise0 m)(t) = 2^m · t` for all `0 < t ≤ 2^{-m}` (`m : Nat`). -/
theorem raise0_on_invPow2 (m : Nat) :
    ∀ t : Dyad, Dyad.Lt Dyad.zero t → Dyad.Le t (Dyad.invPow2 m) →
      Dyad.Eqv ((DyadHomeo.raise0 m).fwd t) (Dyad.mulPow2 m t) := by
  induction m with
  | zero =>
    intro t _ _
    exact Dyad.eqv_symm (Dyad.mulPow2_zero t)
  | succ k ih =>
    intro t ht0 ht_le
    have ht_lek : Dyad.Le t (Dyad.invPow2 k) := Dyad.le_trans ht_le (Dyad.invPow2_succ_le k)
    have hprev := ih t ht0 ht_lek
    have hmul_le1 : Dyad.Le (Dyad.mulPow2 k t) Dyad.one := by
      have hm := (Dyad.mulPow2_le_iff k t (Dyad.invPow2 (k + 1))).mpr ht_le
      have hhalf := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.mulPow2_invPow2_succ k)).mp hm
      exact Dyad.le_trans hhalf (by decide)
    have hr_le1 : Dyad.Le ((DyadHomeo.raise0 k).fwd t) Dyad.one :=
      (Dyad.le_congr (Dyad.eqv_symm hprev) (Dyad.eqv_refl _)).mp hmul_le1
    change Dyad.Eqv (DyadHomeo.genx.fwd ((DyadHomeo.raise0 k).fwd t)) (Dyad.mulPow2 (k + 1) t)
    exact Dyad.eqv_trans (DyadHomeo.genx_of_le_one hr_le1)
      (Dyad.eqv_trans (Dyad.dbl_congr hprev) (Dyad.eqv_symm (Dyad.mulPow2_succ k t)))

theorem raise0_inv_one (m : Nat) : Dyad.Eqv ((DyadHomeo.raise0 m).inv Dyad.one) (Dyad.invPow2 m) := by
  have hfwd : Dyad.Eqv ((DyadHomeo.raise0 m).fwd (Dyad.invPow2 m)) Dyad.one :=
    Dyad.eqv_trans (raise0_on_invPow2 m (Dyad.invPow2 m) (Dyad.invPow2_pos m) (Dyad.le_refl _))
      (Dyad.mulPow2_invPow2 m)
  exact Dyad.eqv_trans ((DyadHomeo.raise0 m).inv_congr (Dyad.eqv_symm hfwd))
    ((DyadHomeo.raise0 m).inv_fwd _)

/-- Executable `BF` `OpNet` wire-expression language supporting both standard `bfBridge`
    AND online sub-unit factorized `bfBridge` (`bfBridge e ↦ relBridge (truncSubPreimage e) ; e`
    or `relBridge (raise0 m) ; e`!). -/
inductive BFExpr where
  | id : BFExpr
  | genX : BFExpr
  | genx : BFExpr
  | raise0 : Nat → BFExpr
  | lift : BFExpr → BFExpr
  | inv : BFExpr → BFExpr
  | comp : BFExpr → BFExpr → BFExpr
  | bfBridge : BFExpr → BFExpr
  | relBridgeTrunc : BFExpr → BFExpr
  | relBridgeRaise : Nat → BFExpr
  deriving DecidableEq, Repr

/-- Exact denotational semantics of `BFExpr` in `DyadHomeo`. -/
def evalBFExpr : BFExpr → DyadHomeo
  | .id => DyadHomeo.id
  | .genX => DyadHomeo.genX
  | .genx => DyadHomeo.genx
  | .raise0 n => DyadHomeo.raise0 n
  | .lift e => DyadHomeo.lift (evalBFExpr e)
  | .inv e => DyadHomeo.invHomeo (evalBFExpr e)
  | .comp e1 e2 => DyadHomeo.comp (evalBFExpr e1) (evalBFExpr e2)
  | .bfBridge e => DyadHomeo.bfBridge (evalBFExpr e)
  | .relBridgeTrunc e => DyadHomeo.relBridge (DyadHomeo.truncSubPreimage (evalBFExpr e))
  | .relBridgeRaise m => DyadHomeo.relBridge (DyadHomeo.raise0 m)

/-- Pure executable `BFExpr` sub-unit factorization pass replacing every `bfBridge e`
    with `comp (relBridgeTrunc e) e` (eliminating `lift(e)` from the outer `relBridge`!). -/
def factorBFExpr : BFExpr → BFExpr
  | .id => .id
  | .genX => .genX
  | .genx => .genx
  | .raise0 n => .raise0 n
  | .lift e => .lift (factorBFExpr e)
  | .inv e => .inv (factorBFExpr e)
  | .comp e1 e2 => .comp (factorBFExpr e1) (factorBFExpr e2)
  | .bfBridge e => .comp (.relBridgeTrunc (factorBFExpr e)) (factorBFExpr e)
  | .relBridgeTrunc e => .relBridgeTrunc (factorBFExpr e)
  | .relBridgeRaise m => .relBridgeRaise m

/-- `PN` collision top-sign oracle (`cmpSign (g_w(1)) 1 ∈ {-1, 0, +1}`). -/
def pnTopSign (wa we wb : BFExpr) : Int :=
  let gw := evalBFExpr (.comp (.comp wa we) (.inv wb))
  Dyad.cmpSign (gw.fwd Dyad.one) Dyad.one

/-- **HEADLINE THEOREM 6 (`theorem_bfBridge_truncation_sound`)**:
    1. **Universal `truncSubPreimage` Soundness**: `relBridge (truncSubPreimage w) ≈ relBridge w`
       AND `bfBridge w ≈ relBridge (truncSubPreimage w) ; w` identically on ALL `(0, ∞)`!
    2. **Universal `truncSubUnitDom` Soundness**: `dualBridge (truncSubUnitDom w) ≈ dualBridge w`
       AND `gaugeR (truncSubUnitDom w) ≈ gaugeR w` identically on ALL `(0, ∞)`!
    3. **Online `raise0 m` Factorization Law**: Whenever `∀ t ∈ (0, 2^{-m}], w(t) = 2^m · t`,
       `relBridge w ≈ relBridge (raise0 m)` AND `bfBridge w ≈ relBridge (raise0 m) ; w`!
    4. **Executable `BF` `OpNet` Factorization Bisimulation & `PN` Top-Sign Preservation**:
       For EVERY `e, wa, we, wb : BFExpr`, `evalBFExpr (factorBFExpr e) ≈ evalBFExpr e`
       AND `pnTopSign (factorBFExpr wa) (factorBFExpr we) (factorBFExpr wb) = pnTopSign wa we wb`! -/
theorem theorem_bfBridge_truncation_sound :
    (∀ w : DyadHomeo,
      DyadHomeo.HomeoEqv (DyadHomeo.relBridge (DyadHomeo.truncSubPreimage w)) (DyadHomeo.relBridge w) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.bfBridge w)
        (DyadHomeo.comp (DyadHomeo.relBridge (DyadHomeo.truncSubPreimage w)) w)) ∧
    (∀ w : DyadHomeo,
      DyadHomeo.HomeoEqv (DyadHomeo.dualBridge (DyadHomeo.truncSubUnitDom w)) (DyadHomeo.dualBridge w) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.gaugeR (DyadHomeo.truncSubUnitDom w)) (DyadHomeo.gaugeR w)) ∧
    (∀ (w : DyadHomeo) (m : Nat),
      (∀ t : Dyad, Dyad.Lt Dyad.zero t → Dyad.Le t (Dyad.invPow2 m) → Dyad.Eqv (w.fwd t) (Dyad.mulPow2 m t)) →
      DyadHomeo.HomeoEqv (DyadHomeo.relBridge w) (DyadHomeo.relBridge (DyadHomeo.raise0 m)) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.bfBridge w) (DyadHomeo.comp (DyadHomeo.relBridge (DyadHomeo.raise0 m)) w)) ∧
    (∀ e : BFExpr, DyadHomeo.HomeoEqv (evalBFExpr (factorBFExpr e)) (evalBFExpr e)) ∧
    (∀ wa we wb : BFExpr,
      pnTopSign (factorBFExpr wa) (factorBFExpr we) (factorBFExpr wb) = pnTopSign wa we wb) := by
  have h1 : ∀ w : DyadHomeo,
      DyadHomeo.HomeoEqv (DyadHomeo.relBridge (DyadHomeo.truncSubPreimage w)) (DyadHomeo.relBridge w) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.bfBridge w)
        (DyadHomeo.comp (DyadHomeo.relBridge (DyadHomeo.truncSubPreimage w)) w) := by
    intro w
    have hinv : ∀ y : Dyad, Dyad.Lt Dyad.zero y → Dyad.Le y Dyad.one →
        Dyad.Eqv ((DyadHomeo.truncSubPreimage w).inv y) (w.inv y) := by
      intro y _ hy1
      change Dyad.Eqv (DyadHomeo.truncPreInv w y) (w.inv y)
      unfold DyadHomeo.truncPreInv; rw [Dyad.leb_true_iff.mpr hy1]; exact Dyad.eqv_refl _
    have hrel := (theorem_bfBridge_subunit_blindness_invariance.1 _ w
      ((agree_subPreimage_iff_inv_agree_unit _ w).mpr hinv)).1
    have hfac : DyadHomeo.HomeoEqv (DyadHomeo.bfBridge w)
        (DyadHomeo.comp (DyadHomeo.relBridge (DyadHomeo.truncSubPreimage w)) w) :=
      DyadHomeo.homeoEqv_trans (theorem_bfBridge_universal_highray_annihilation w).2.2.2.2.1
        (DyadHomeo.comp_congr (DyadHomeo.homeoEqv_symm hrel) (DyadHomeo.homeoEqv_refl w))
    exact ⟨hrel, hfac⟩
  have h2 : ∀ w : DyadHomeo,
      DyadHomeo.HomeoEqv (DyadHomeo.dualBridge (DyadHomeo.truncSubUnitDom w)) (DyadHomeo.dualBridge w) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.gaugeR (DyadHomeo.truncSubUnitDom w)) (DyadHomeo.gaugeR w) := by
    intro w
    have hdom : ∀ t : Dyad, Dyad.Lt Dyad.zero t → Dyad.Le t Dyad.one →
        Dyad.Eqv ((DyadHomeo.truncSubUnitDom w).fwd t) (w.fwd t) := by
      intro t _ ht1
      change Dyad.Eqv (DyadHomeo.truncDomFwd w t) (w.fwd t)
      unfold DyadHomeo.truncDomFwd; rw [Dyad.leb_true_iff.mpr ht1]; exact Dyad.eqv_refl _
    exact theorem_bfBridge_subunit_blindness_invariance.2.1 _ w hdom
  have h3 : ∀ (w : DyadHomeo) (m : Nat),
      (∀ t : Dyad, Dyad.Lt Dyad.zero t → Dyad.Le t (Dyad.invPow2 m) → Dyad.Eqv (w.fwd t) (Dyad.mulPow2 m t)) →
      DyadHomeo.HomeoEqv (DyadHomeo.relBridge w) (DyadHomeo.relBridge (DyadHomeo.raise0 m)) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.bfBridge w) (DyadHomeo.comp (DyadHomeo.relBridge (DyadHomeo.raise0 m)) w) := by
    intro w m hray
    have hpre : ∀ t : Dyad, Dyad.Lt Dyad.zero t →
        (Dyad.Le (w.fwd t) Dyad.one ∨ Dyad.Le ((DyadHomeo.raise0 m).fwd t) Dyad.one) →
        Dyad.Eqv (w.fwd t) ((DyadHomeo.raise0 m).fwd t) := by
      intro t ht0 hle
      have ht_le : Dyad.Le t (Dyad.invPow2 m) := by
        rcases hle with h1w | h1r
        · have hw_at : Dyad.Eqv (w.fwd (Dyad.invPow2 m)) Dyad.one :=
            Dyad.eqv_trans (hray (Dyad.invPow2 m) (Dyad.invPow2_pos m) (Dyad.le_refl _))
              (Dyad.mulPow2_invPow2 m)
          exact (DyadHomeo.fwd_le_iff w).mp ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hw_at)).mp h1w)
        · exact (Dyad.le_congr (Dyad.eqv_refl _) (raise0_inv_one m)).mp ((DyadHomeo.le_inv_iff _).mpr h1r)
      exact Dyad.eqv_trans (hray t ht0 ht_le) (Dyad.eqv_symm (raise0_on_invPow2 m t ht0 ht_le))
    have hrel := (theorem_bfBridge_subunit_blindness_invariance.1 w (DyadHomeo.raise0 m) hpre).1
    have hfac := DyadHomeo.homeoEqv_trans (theorem_bfBridge_universal_highray_annihilation w).2.2.2.2.1
      (DyadHomeo.comp_congr hrel (DyadHomeo.homeoEqv_refl w))
    exact ⟨hrel, hfac⟩
  have h4 : ∀ e : BFExpr, DyadHomeo.HomeoEqv (evalBFExpr (factorBFExpr e)) (evalBFExpr e) := by
    intro e
    induction e with
    | id => exact DyadHomeo.homeoEqv_refl _
    | genX => exact DyadHomeo.homeoEqv_refl _
    | genx => exact DyadHomeo.homeoEqv_refl _
    | raise0 _ => exact DyadHomeo.homeoEqv_refl _
    | lift e ih => exact DyadHomeo.lift_congr ih
    | inv e ih => exact DyadHomeo.homeoEqv_inv ih
    | comp e1 e2 ih1 ih2 => exact DyadHomeo.comp_congr ih1 ih2
    | bfBridge e ih =>
      simp only [factorBFExpr, evalBFExpr]
      have hfac := (h1 (evalBFExpr (factorBFExpr e))).2
      refine DyadHomeo.homeoEqv_trans (DyadHomeo.homeoEqv_symm hfac) ?_
      exact DyadHomeo.comp_congr (DyadHomeo.lift_congr ih) (DyadHomeo.homeoEqv_refl _)
    | relBridgeTrunc e ih =>
      simp only [factorBFExpr, evalBFExpr]
      have htr1 := (h1 (evalBFExpr (factorBFExpr e))).1
      have htr2 := (h1 (evalBFExpr e)).1
      refine DyadHomeo.homeoEqv_trans htr1 (DyadHomeo.homeoEqv_trans ?_ (DyadHomeo.homeoEqv_symm htr2))
      exact DyadHomeo.comp_congr (DyadHomeo.comp_congr (DyadHomeo.lift_congr ih) (DyadHomeo.homeoEqv_refl _))
        (DyadHomeo.homeoEqv_inv ih)
    | relBridgeRaise _ => exact DyadHomeo.homeoEqv_refl _
  have h5 : ∀ wa we wb : BFExpr,
      pnTopSign (factorBFExpr wa) (factorBFExpr we) (factorBFExpr wb) = pnTopSign wa we wb := by
    intro wa we wb
    unfold pnTopSign
    have hgw : DyadHomeo.HomeoEqv
        (evalBFExpr (.comp (.comp (factorBFExpr wa) (factorBFExpr we)) (.inv (factorBFExpr wb))))
        (evalBFExpr (.comp (.comp wa we) (.inv wb))) :=
      DyadHomeo.comp_congr (DyadHomeo.comp_congr (h4 wa) (h4 we)) (DyadHomeo.homeoEqv_inv (h4 wb))
    exact Dyad.cmpSign_congr (hgw Dyad.one (by decide)) (Dyad.eqv_refl _)
  exact ⟨h1, h2, h3, h4, h5⟩

-- =============================================================================
-- SECTION 7: PURE-DATA `DyadMap` EXECUTABLE KERNEL LAYER, SEMANTIC BINDING,
--            8 PURE-KERNEL `∅`-POSTULATE `by decide +kernel` WITNESSES,
--            & GRAND MASTER CAPSTONE
-- =============================================================================

/-- Pure-data bidirectional dyadic map (ZERO proof fields -> pure `∅`-postulate kernel witnesses!). -/
structure DyadMap where
  fwd : Dyad → Dyad
  inv : Dyad → Dyad

namespace DyadMap

def id : DyadMap := ⟨fun x => x, fun x => x⟩
def comp (f g : DyadMap) : DyadMap := ⟨fun x => g.fwd (f.fwd x), fun y => f.inv (g.inv y)⟩
def invMap (f : DyadMap) : DyadMap := ⟨f.inv, f.fwd⟩
def genX : DyadMap := ⟨DyadHomeo.genXFwd, DyadHomeo.genxFwd⟩
def genx : DyadMap := ⟨DyadHomeo.genxFwd, DyadHomeo.genXFwd⟩

def lift (f : DyadMap) : DyadMap :=
  ⟨fun x => if Dyad.leb x Dyad.one then x else Dyad.addOne (f.fwd (Dyad.subOne x)),
   fun x => if Dyad.leb x Dyad.one then x else Dyad.addOne (f.inv (Dyad.subOne x))⟩

def iterPow (f : DyadMap) : Nat → DyadMap
  | 0 => id
  | n + 1 => comp (iterPow f n) f

def raise0 (n : Nat) : DyadMap := iterPow genx n
def conj (v b : DyadMap) : DyadMap := comp (comp (invMap b) v) b
def dOp (v : DyadMap) : DyadMap := comp (comp genx v) genX
def bfBridge (w : DyadMap) : DyadMap := comp (lift w) genX
def nbBridgeTrue (w : DyadMap) : DyadMap := comp genX w
def relBridge (w : DyadMap) : DyadMap := comp (bfBridge w) (invMap w)
def dualBridge (w : DyadMap) : DyadMap := comp (comp (invMap w) genx) (lift w)
def gaugeR (w : DyadMap) : DyadMap := comp (invMap (nbBridgeTrue w)) (bfBridge w)
def gaugeL (w : DyadMap) : DyadMap := comp (bfBridge w) (invMap (nbBridgeTrue w))

def truncSubPreimage (w : DyadMap) : DyadMap :=
  ⟨fun t => if Dyad.leb t (w.inv Dyad.one) then w.fwd t else Dyad.addOne (Dyad.sub t (w.inv Dyad.one)),
   fun y => if Dyad.leb y Dyad.one then w.inv y else Dyad.add (Dyad.subOne y) (w.inv Dyad.one)⟩

def c0Map : DyadMap := comp (comp genx (lift genx)) (comp genX genX)
def c1Map : DyadMap := dOp c0Map
def c2Map : DyadMap := dOp c1Map
def bumpBF1Map : DyadMap := comp c2Map (invMap c1Map)
def gBFLWMap : DyadMap := dOp bumpBF1Map
def highBumpMap : DyadMap := lift bumpBF1Map

def evalBFExprMap : BFExpr → DyadMap
  | .id => id
  | .genX => genX
  | .genx => genx
  | .raise0 n => raise0 n
  | .lift e => lift (evalBFExprMap e)
  | .inv e => invMap (evalBFExprMap e)
  | .comp e1 e2 => comp (evalBFExprMap e1) (evalBFExprMap e2)
  | .bfBridge e => bfBridge (evalBFExprMap e)
  | .relBridgeTrunc e => relBridge (truncSubPreimage (evalBFExprMap e))
  | .relBridgeRaise m => relBridge (raise0 m)

def pnTopSignMap (wa we wb : BFExpr) : Int :=
  let gw := evalBFExprMap (.comp (.comp wa we) (.inv wb))
  Dyad.cmpSign (gw.fwd Dyad.one) Dyad.one

def checkEqvGrid (f g : DyadMap) (pts : List Dyad) : Bool :=
  pts.all (fun x => Dyad.eqvb (f.fwd x) (g.fwd x))

end DyadMap

/-- Exact semantic binding: `evalBFExprMap` computes the exact `.fwd` & `.inv` functions of `evalBFExpr`! -/
theorem evalBFExprMap_eq_evalBFExpr (e : BFExpr) :
    (∀ x : Dyad, (DyadMap.evalBFExprMap e).fwd x = (evalBFExpr e).fwd x) ∧
    (∀ x : Dyad, (DyadMap.evalBFExprMap e).inv x = (evalBFExpr e).inv x) := by
  have hraise : ∀ n, (∀ x, (DyadMap.raise0 n).fwd x = (DyadHomeo.raise0 n).fwd x) ∧
                     (∀ x, (DyadMap.raise0 n).inv x = (DyadHomeo.raise0 n).inv x) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k ih =>
      refine ⟨fun x => ?_, fun x => ?_⟩
      · change DyadHomeo.genxFwd ((DyadMap.raise0 k).fwd x) = DyadHomeo.genxFwd ((DyadHomeo.raise0 k).fwd x)
        rw [ih.1 x]
      · change (DyadMap.raise0 k).inv (DyadHomeo.genXFwd x) = (DyadHomeo.raise0 k).inv (DyadHomeo.genXFwd x)
        rw [ih.2 _]
  induction e with
  | id => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | genX => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | genx => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | raise0 n => exact hraise n
  | lift e ih =>
    refine ⟨fun x => ?_, fun x => ?_⟩
    · change (if Dyad.leb x Dyad.one then x else Dyad.addOne ((DyadMap.evalBFExprMap e).fwd (Dyad.subOne x))) =
             DyadHomeo.liftFwd (evalBFExpr e) x
      unfold DyadHomeo.liftFwd; rw [ih.1]
    · change (if Dyad.leb x Dyad.one then x else Dyad.addOne ((DyadMap.evalBFExprMap e).inv (Dyad.subOne x))) =
             DyadHomeo.liftInv (evalBFExpr e) x
      unfold DyadHomeo.liftInv; rw [ih.2]
  | inv e ih => exact ⟨ih.2, ih.1⟩
  | comp e1 e2 ih1 ih2 =>
    exact ⟨fun x => by change (DyadMap.evalBFExprMap e2).fwd ((DyadMap.evalBFExprMap e1).fwd x) = _; rw [ih1.1, ih2.1]; rfl,
           fun x => by change (DyadMap.evalBFExprMap e1).inv ((DyadMap.evalBFExprMap e2).inv x) = _; rw [ih2.2, ih1.2]; rfl⟩
  | bfBridge e ih =>
    refine ⟨fun x => ?_, fun x => ?_⟩
    · change DyadHomeo.genXFwd (if Dyad.leb x Dyad.one then x else Dyad.addOne ((DyadMap.evalBFExprMap e).fwd (Dyad.subOne x))) =
             DyadHomeo.genXFwd (DyadHomeo.liftFwd (evalBFExpr e) x)
      unfold DyadHomeo.liftFwd; rw [ih.1]
    · change (if Dyad.leb (DyadHomeo.genxFwd x) Dyad.one then DyadHomeo.genxFwd x
              else Dyad.addOne ((DyadMap.evalBFExprMap e).inv (Dyad.subOne (DyadHomeo.genxFwd x)))) =
             DyadHomeo.liftInv (evalBFExpr e) (DyadHomeo.genxFwd x)
      unfold DyadHomeo.liftInv; rw [ih.2]
  | relBridgeTrunc e ih =>
    have htf : ∀ t, (DyadMap.truncSubPreimage (DyadMap.evalBFExprMap e)).fwd t =
                    (DyadHomeo.truncSubPreimage (evalBFExpr e)).fwd t := by
      intro t; change (if Dyad.leb t ((DyadMap.evalBFExprMap e).inv Dyad.one) then _ else _) =
                      DyadHomeo.truncPreFwd (evalBFExpr e) t
      unfold DyadHomeo.truncPreFwd; rw [ih.2 Dyad.one, ih.1 t]
    have hti : ∀ y, (DyadMap.truncSubPreimage (DyadMap.evalBFExprMap e)).inv y =
                    (DyadHomeo.truncSubPreimage (evalBFExpr e)).inv y := by
      intro y; change (if Dyad.leb y Dyad.one then _ else _) = DyadHomeo.truncPreInv (evalBFExpr e) y
      unfold DyadHomeo.truncPreInv; rw [ih.2 Dyad.one, ih.2 y]
    refine ⟨fun x => ?_, fun y => ?_⟩
    · change (DyadMap.truncSubPreimage (DyadMap.evalBFExprMap e)).inv
        (DyadHomeo.genXFwd (if Dyad.leb x Dyad.one then x
          else Dyad.addOne ((DyadMap.truncSubPreimage (DyadMap.evalBFExprMap e)).fwd (Dyad.subOne x)))) =
        (DyadHomeo.truncSubPreimage (evalBFExpr e)).inv
        (DyadHomeo.genXFwd (DyadHomeo.liftFwd (DyadHomeo.truncSubPreimage (evalBFExpr e)) x))
      unfold DyadHomeo.liftFwd; rw [hti, htf]
    · change (if Dyad.leb (DyadHomeo.genxFwd ((DyadMap.truncSubPreimage (DyadMap.evalBFExprMap e)).fwd y)) Dyad.one
              then DyadHomeo.genxFwd ((DyadMap.truncSubPreimage (DyadMap.evalBFExprMap e)).fwd y)
              else Dyad.addOne ((DyadMap.truncSubPreimage (DyadMap.evalBFExprMap e)).inv
                (Dyad.subOne (DyadHomeo.genxFwd ((DyadMap.truncSubPreimage (DyadMap.evalBFExprMap e)).fwd y))))) =
             DyadHomeo.liftInv (DyadHomeo.truncSubPreimage (evalBFExpr e))
               (DyadHomeo.genxFwd ((DyadHomeo.truncSubPreimage (evalBFExpr e)).fwd y))
      unfold DyadHomeo.liftInv; rw [htf, hti]
  | relBridgeRaise m =>
    have hrm := hraise m
    refine ⟨fun x => ?_, fun y => ?_⟩
    · change (DyadMap.raise0 m).inv (DyadHomeo.genXFwd (if Dyad.leb x Dyad.one then x
               else Dyad.addOne ((DyadMap.raise0 m).fwd (Dyad.subOne x)))) =
             (DyadHomeo.raise0 m).inv (DyadHomeo.genXFwd (DyadHomeo.liftFwd (DyadHomeo.raise0 m) x))
      unfold DyadHomeo.liftFwd; rw [hrm.2, hrm.1]
    · change (if Dyad.leb (DyadHomeo.genxFwd ((DyadMap.raise0 m).fwd y)) Dyad.one
              then DyadHomeo.genxFwd ((DyadMap.raise0 m).fwd y)
              else Dyad.addOne ((DyadMap.raise0 m).inv (Dyad.subOne (DyadHomeo.genxFwd ((DyadMap.raise0 m).fwd y))))) =
             DyadHomeo.liftInv (DyadHomeo.raise0 m) (DyadHomeo.genxFwd ((DyadHomeo.raise0 m).fwd y))
      unfold DyadHomeo.liftInv; rw [hrm.1, hrm.2]

theorem pnTopSignMap_eq_pnTopSign (wa we wb : BFExpr) :
    DyadMap.pnTopSignMap wa we wb = pnTopSign wa we wb := by
  unfold DyadMap.pnTopSignMap pnTopSign; dsimp only
  rw [(evalBFExprMap_eq_evalBFExpr (.comp (.comp wa we) (.inv wb))).1 Dyad.one]

def sampleGrid : List Dyad :=
  [⟨1, 4⟩, ⟨1, 3⟩, ⟨3, 4⟩, ⟨1, 2⟩, ⟨5, 4⟩, ⟨3, 2⟩, ⟨7, 4⟩,
   ⟨1, 0⟩, ⟨9, 3⟩, ⟨5, 2⟩, ⟨11, 3⟩, ⟨3, 1⟩, ⟨7, 2⟩, ⟨2, 0⟩,
   ⟨9, 2⟩, ⟨5, 1⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨7, 0⟩]

def highPerturbMap : DyadMap :=
  DyadMap.comp (DyadMap.lift (DyadMap.comp DyadMap.bumpBF1Map DyadMap.genx))
               (DyadMap.lift (DyadMap.lift (DyadMap.comp DyadMap.c0Map DyadMap.genX)))

def richTestMap : DyadMap :=
  DyadMap.comp (DyadMap.comp (DyadMap.raise0 2) (DyadMap.lift DyadMap.bumpBF1Map))
               (DyadMap.comp DyadMap.genX (DyadMap.lift (DyadMap.lift DyadMap.c0Map)))

/-- Witness 1 (`∅` postulates): Exact 3-region `bfBridge` & `lift²(g) ; X = X ; lift(g)` commutation on `sampleGrid`. -/
theorem witness_1_bfBridge_3region_and_lift2_comm_kernel :
    DyadMap.checkEqvGrid (DyadMap.comp (DyadMap.lift (DyadMap.lift richTestMap)) DyadMap.genX)
                         (DyadMap.comp DyadMap.genX (DyadMap.lift richTestMap)) sampleGrid = true ∧
    DyadMap.checkEqvGrid (DyadMap.bfBridge (DyadMap.comp richTestMap (DyadMap.lift DyadMap.bumpBF1Map)))
                         (DyadMap.comp (DyadMap.bfBridge richTestMap) (DyadMap.lift DyadMap.bumpBF1Map)) sampleGrid = true ∧
    Dyad.eqvb ((DyadMap.bfBridge richTestMap).fwd Dyad.one) Dyad.halfOne = true ∧
    Dyad.eqvb ((DyadMap.bfBridge richTestMap).inv Dyad.one)
              (Dyad.addOne (richTestMap.inv Dyad.one)) = true := by
  decide +kernel

/-- Witness 2 (`∅` postulates): High-ray annihilation of `relBridge` (`1 + w⁻¹(1)`), `dualBridge` (`w(1)`),
    `gaugeR`, and `gaugeL` on `richTestMap`. -/
theorem witness_2_highray_annihilation_cutoffs_kernel :
    let w := richTestMap
    let c1 := Dyad.addOne (w.inv Dyad.one)
    let c2 := w.fwd Dyad.one
    Dyad.eqvb ((DyadMap.relBridge w).fwd c1) (Dyad.subOne c1) = true ∧
    Dyad.eqvb ((DyadMap.relBridge w).fwd (Dyad.addOne c1)) c1 = true ∧
    Dyad.eqvb ((DyadMap.relBridge w).fwd ⟨5, 0⟩) ⟨4, 0⟩ = true ∧
    Dyad.eqvb ((DyadMap.dualBridge w).fwd c2) (Dyad.addOne c2) = true ∧
    Dyad.eqvb ((DyadMap.dualBridge w).fwd ⟨5, 0⟩) ⟨6, 0⟩ = true ∧
    Dyad.eqvb ((DyadMap.gaugeR w).fwd ⟨5, 0⟩) ⟨5, 0⟩ = true ∧
    Dyad.eqvb ((DyadMap.gaugeL w).fwd ⟨5, 0⟩) ⟨5, 0⟩ = true := by
  decide +kernel

/-- Witness 3 (`∅` postulates): Sub-unit blindness & high-band kernel invariance on all 19 points of `sampleGrid`
    under multi-bump high-band perturbation `highPerturbMap`! -/
theorem witness_3_subunit_blindness_and_highband_kernel :
    DyadMap.checkEqvGrid (DyadMap.relBridge (DyadMap.comp richTestMap highPerturbMap))
                         (DyadMap.relBridge richTestMap) sampleGrid = true ∧
    DyadMap.checkEqvGrid (DyadMap.gaugeL (DyadMap.comp richTestMap highPerturbMap))
                         (DyadMap.gaugeL richTestMap) sampleGrid = true ∧
    DyadMap.checkEqvGrid (DyadMap.dualBridge (DyadMap.comp highPerturbMap richTestMap))
                         (DyadMap.dualBridge richTestMap) sampleGrid = true ∧
    DyadMap.checkEqvGrid (DyadMap.gaugeR (DyadMap.comp highPerturbMap richTestMap))
                         (DyadMap.gaugeR richTestMap) sampleGrid = true := by
  decide +kernel

/-- Witness 4 (`∅` postulates): Sharp bare-`bfBridge` counterexample (`lift genx` at `5/2`: `2 ≠ 5/2`)
    AND exact `raise0 m` (`m = 0..4`) online factorization on `sampleGrid`! -/
theorem witness_4_bare_bfBridge_refutation_and_raise0_factor_kernel :
    Dyad.eqvb ((DyadMap.lift DyadMap.genx).fwd Dyad.one) Dyad.one = true ∧
    Dyad.eqvb ((DyadMap.bfBridge (DyadMap.lift DyadMap.genx)).fwd Dyad.fiveHalves) Dyad.two = true ∧
    Dyad.eqvb ((DyadMap.bfBridge (DyadMap.lift DyadMap.genx)).fwd Dyad.fiveHalves) Dyad.fiveHalves = false ∧
    ([0, 1, 2, 3, 4].all fun m =>
      let w := DyadMap.comp (DyadMap.raise0 m) highPerturbMap
      DyadMap.checkEqvGrid (DyadMap.bfBridge w)
                           (DyadMap.comp (DyadMap.relBridge (DyadMap.raise0 m)) w) sampleGrid) = true := by
  decide +kernel

/-- Witness 5 (`∅` postulates): High-band `(1, 2)` `highBumpMap` erasure dichotomy
    (`relBridge` annihilates to `genX`, `nbBridgeTrue` separates at `9/4`: `11/8 ≠ 5/4`). -/
theorem witness_5_highband_erasure_dichotomy_kernel :
    DyadMap.checkEqvGrid (DyadMap.relBridge DyadMap.highBumpMap) DyadMap.genX sampleGrid = true ∧
    Dyad.eqvb ((DyadMap.nbBridgeTrue DyadMap.highBumpMap).fwd Dyad.nineQuarters) Dyad.elevenEighths = true ∧
    Dyad.eqvb ((DyadMap.nbBridgeTrue DyadMap.id).fwd Dyad.nineQuarters) Dyad.fiveQuarters = true ∧
    Dyad.eqvb Dyad.elevenEighths Dyad.fiveQuarters = false := by
  decide +kernel

/-- Witness 6 (`∅` postulates): Sub-unit `(0, 1)` `68B6` `bumpBF1Map` & `gBFLWMap` erasure dichotomy
    (`BF` conjugation = `dOp`, `NB` conjugation separates at `1/16`: `3/32 ≠ 1/16`; `1/2`: `1/4` vs `3/8`). -/
theorem witness_6_subunit_tqbf_erasure_dichotomy_kernel :
    DyadMap.checkEqvGrid (DyadMap.conj DyadMap.bumpBF1Map (DyadMap.bfBridge richTestMap))
                         (DyadMap.dOp DyadMap.bumpBF1Map) sampleGrid = true ∧
    DyadMap.checkEqvGrid (DyadMap.conj DyadMap.gBFLWMap (DyadMap.bfBridge richTestMap))
                         (DyadMap.dOp DyadMap.gBFLWMap) sampleGrid = true ∧
    Dyad.eqvb ((DyadMap.conj DyadMap.bumpBF1Map (DyadMap.nbBridgeTrue DyadMap.genX)).fwd Dyad.sixteenth) Dyad.three32 = true ∧
    Dyad.eqvb ((DyadMap.dOp DyadMap.bumpBF1Map).fwd Dyad.sixteenth) Dyad.sixteenth = true ∧
    Dyad.eqvb Dyad.three32 Dyad.sixteenth = false ∧
    Dyad.eqvb ((DyadMap.bfBridge DyadMap.bumpBF1Map).fwd Dyad.halfOne) Dyad.quarter = true ∧
    Dyad.eqvb ((DyadMap.nbBridgeTrue DyadMap.bumpBF1Map).fwd Dyad.halfOne) Dyad.threeEighths = true ∧
    Dyad.eqvb Dyad.quarter Dyad.threeEighths = false := by
  decide +kernel

/-- Witness 7 (`∅` postulates): Unconditional cutoff reset `w(1) ≥ 1 ⇒ R_min(relBridge) ≤ 2`
    and `w(1) ≤ 1 ⇒ gaugeR ∈ FixesGeOne` (`R_min ≤ 1`) across diverse homeomorphisms! -/
theorem witness_7_cutoff_reset_w1_dichotomy_kernel :
    let wGe := DyadMap.comp (DyadMap.raise0 2) highPerturbMap
    let wLe := DyadMap.comp DyadMap.genX (DyadMap.comp DyadMap.bumpBF1Map highPerturbMap)
    Dyad.leb Dyad.one (wGe.fwd Dyad.one) = true ∧
    ([Dyad.two, Dyad.fiveHalves, Dyad.three, ⟨5, 0⟩].all fun x =>
      Dyad.eqvb ((DyadMap.relBridge wGe).fwd x) (Dyad.subOne x)) = true ∧
    Dyad.leb (wLe.fwd Dyad.one) Dyad.one = true ∧
    ([Dyad.one, Dyad.fiveQuarters, Dyad.two, ⟨5, 0⟩].all fun x =>
      Dyad.eqvb ((DyadMap.gaugeR wLe).fwd x) x) = true := by
  decide +kernel

/-- Witness 8 (`∅` postulates): Executable `BF` `OpNet` `BFExpr` factorization parity & `PN` top-sign invariance! -/
theorem witness_8_executable_bf_opnet_factor_bisim_kernel :
    let e1 : BFExpr := .bfBridge (.comp (.raise0 2) (.lift (.comp .genx (.bfBridge .genX))))
    let e2 : BFExpr := .comp (.bfBridge (.lift .genx)) (.inv (.bfBridge (.raise0 1)))
    let e3 : BFExpr := .bfBridge (.comp .genX (.lift .genx))
    DyadMap.checkEqvGrid (DyadMap.evalBFExprMap (factorBFExpr e1)) (DyadMap.evalBFExprMap e1) sampleGrid = true ∧
    DyadMap.checkEqvGrid (DyadMap.evalBFExprMap (factorBFExpr e2)) (DyadMap.evalBFExprMap e2) sampleGrid = true ∧
    DyadMap.pnTopSignMap (factorBFExpr e1) (factorBFExpr e2) (factorBFExpr e3) = DyadMap.pnTopSignMap e1 e2 e3 ∧
    DyadMap.pnTopSignMap (factorBFExpr e3) (factorBFExpr e1) (factorBFExpr e2) = DyadMap.pnTopSignMap e3 e1 e2 := by
  decide +kernel

/-- **TRACK 70K1 GRAND MASTER CAPSTONE (`track70k1_bfbridge_highray_annihilation_and_erasure_master`)**:
    Bundles all 6 universal theorems + semantic binding + all 8 pure-kernel `∅`-postulate witnesses! -/
theorem track70k1_bfbridge_highray_annihilation_and_erasure_master :
    (∀ w : DyadHomeo,
      BandSupported (Dyad.addOne (w.inv Dyad.one)) (-1) (DyadHomeo.relBridge w) ∧
      BandSupported (w.fwd Dyad.one) 1 (DyadHomeo.dualBridge w) ∧
      BandSupported (Dyad.maxD Dyad.one (w.fwd Dyad.one)) 0 (DyadHomeo.gaugeR w) ∧
      BandSupported (Dyad.maxD Dyad.two (Dyad.addOne (w.inv Dyad.one))) 0 (DyadHomeo.gaugeL w)) ∧
    (∀ w h : DyadHomeo, FixesSubUnit h →
      DyadHomeo.HomeoEqv (DyadHomeo.relBridge (DyadHomeo.comp w h)) (DyadHomeo.relBridge w) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.dualBridge (DyadHomeo.comp h w)) (DyadHomeo.dualBridge w) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.gaugeR (DyadHomeo.comp h w)) (DyadHomeo.gaugeR w)) ∧
    (∀ w V : DyadHomeo, FixesGeOne V →
      DyadHomeo.HomeoEqv (DyadHomeo.conj V (DyadHomeo.bfBridge w)) (DyadHomeo.dOp V) ∧
      DyadHomeo.HomeoEqv (DyadHomeo.conj V (DyadHomeo.nbBridgeTrue w)) (DyadHomeo.conj (DyadHomeo.dOp V) w)) ∧
    (¬ DyadHomeo.HomeoEqv (DyadHomeo.nbBridgeTrue highBump) (DyadHomeo.nbBridgeTrue DyadHomeo.id) ∧
     ¬ DyadHomeo.HomeoEqv (DyadHomeo.conj bumpBF1 (DyadHomeo.nbBridgeTrue DyadHomeo.genX)) (DyadHomeo.dOp bumpBF1) ∧
     ¬ IntBand 2 0 (DyadHomeo.bfBridge (DyadHomeo.lift DyadHomeo.genx))) ∧
    (∀ w : DyadHomeo,
      (Dyad.Le Dyad.one (w.fwd Dyad.one) → IntBand 2 (-1) (DyadHomeo.relBridge w)) ∧
      (Dyad.Le (w.fwd Dyad.one) Dyad.one → FixesGeOne (DyadHomeo.gaugeR w))) ∧
    (∀ wa we wb : BFExpr,
      DyadMap.pnTopSignMap (factorBFExpr wa) (factorBFExpr we) (factorBFExpr wb) = pnTopSign wa we wb) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun wa we wb => by rw [pnTopSignMap_eq_pnTopSign]; exact theorem_bfBridge_truncation_sound.2.2.2.2 wa we wb⟩
  · intro w
    have h := theorem_bfBridge_universal_highray_annihilation w
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro w h hh
    have hk := theorem_bfBridge_highband_gauge_invariance w h hh
    exact ⟨hk.1, hk.2.2.1, hk.2.2.2⟩
  · exact theorem_bfBridge_vs_nbBridge_erasure_dichotomy.2.2.1
  · exact ⟨theorem_bfBridge_vs_nbBridge_erasure_dichotomy.2.1,
           theorem_bfBridge_vs_nbBridge_erasure_dichotomy.2.2.2.1,
           theorem_bfBridge_Rmin_reset_le_2_when_w1_ge_1.2.2.2.2.1⟩
  · intro w
    exact ⟨fun h => (theorem_bfBridge_Rmin_reset_le_2_when_w1_ge_1.1 w h).1,
           theorem_bfBridge_vs_nbBridge_erasure_dichotomy.2.2.2.2.2 w⟩

end S8S10.BFBridgeHighRayAnnihilationLaw
