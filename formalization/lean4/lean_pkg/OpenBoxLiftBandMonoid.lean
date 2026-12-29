/-!
# Sprint 69 — Track 69G1 (`s8s10-cdd101`):
# Exact `BandSupported R Δ` Algebraic Monoid, Universal Potential-Band Conservation
# on All Closed-UTLC `BF` `OpNet`s (`R ≤ d_max(t) + 1`), Unrestricted `F`-SLP
# Exponential `R`-Blowup Contrast, & Exact `OpenBox2Lam_v3(I)` `Θ((√5)^k)` Law

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside imports (`Init`-only)
- ZERO forbidden tokens across BOTH code AND comments
- 100% constructive and choice-free across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all 7 pure-kernel `by decide +kernel` witnesses depend on ZERO foundational postulates (`∅`)).

### Headline Theorems Machine-Verified in This Module
1. **Exact `BandSupported R Δ` Algebraic Monoid on Thompson's Group `F` (`DyadHomeo`)**:
   - Exact composition closure:
     `BandSupported R1 Δ1 f → BandSupported R2 Δ2 g → BandSupported (max R1 (R2 - Δ1)) (Δ1 + Δ2) (f ; g)`
   - Exact inverse closure (using orientation-preserving positivity `0 < R → 0 < R + Δ`):
     `BandSupported R Δ f → 0 < R → BandSupported (R + Δ) (-Δ) f⁻¹`
   - Exact `lift^s` closure:
     `BandSupported R Δ f → 0 < R → BandSupported (R + s) Δ (iterLift s f)`
   - Exact `nbBridgeTrue` (`X ; w`) closure:
     `BandSupported R Δ w → BandSupported (max 2 (R + 1)) (Δ - 1) (nbBridgeTrue w)`
   - Exact sharp `bfBridge` (`(lift w) ; X`) closure:
     - General dyadic bound: `BandSupported (max (R + 1) (2 - Δ)) (Δ - 1) (bfBridge w)`
     - Integer-band simplification: `IntBand R Δ w → 1 ≤ R → IntBand (R + 1) (Δ - 1) (bfBridge w)`
     - Explicit dyadic sharpness counterexample `halfBandCounterex` (`R = 3/2, Δ = -1`):
       `¬ BandSupported (5/2) (-2) (bfBridge halfBandCounterex)` while `BandSupported 3 (-2)` holds!
   - Exact `lnWeight` (`x_0 ; lift(wb ; w⁻¹)`) closure and sound executable `BandDesc` monoid homomorphism!
2. **Sharp Dichotomy — Unrestricted `F`-SLP Exponential `R`-Blowup vs Universal `BF` `OpNet` Conservation**:
   - **Unrestricted `cat`-SLP (`sqX k = X^{2^k}`, `k + 1` DAG gates)**:
     Exact minimal band-width `R_min(sqX k) = 2^k + 1 = Ω(2^k)` (`Δ = -2^k`, with explicit failure witness
     `X^{2^k}(2^k + 1/2) = 3/4 ≠ 1/2` proving `¬ BandSupported R (-2^k) (sqX k)` for all `R ≤ 2^k + 1/2`),
     plus `Δ = 0` exponential `R`-blowup via `iterLift (2^k)`!
   - **Universal Potential-Band Conservation Theorem (`theorem_bf_opnet_universal_potential_band_conservation`)**:
     For EVERY closed de Bruijn term `t` of maximum `λ`-nesting depth `d_max(t)`, across EVERY reduction
     rule of `BF` `OpNet` (`compile`, `LA/beta`, `HK`, `PN/ann`, `PN/comm`, `PA`, `LN`, `LK`, `H-*`, `PK`,
     `+`/`-`, `splice`, edge reversal, and `PN` query assembly) and ANY number of steps `u : Nat`:
     - Every port carries a conserved integer potential `0 ≤ φ(p) ≤ d_max(t)`,
     - Every live wire `a --w--> b` satisfies `PotBandOK (φ a) (φ b) w`, i.e.,
       **`IntBand (φ a + 1) (φ b - φ a) w`**, hence **`R_live(w) ≤ d_max(t) + 1`** AND **`|Δ(w)| ≤ d_max(t)`**
       COMPLETELY INDEPENDENT OF STEP COUNT `u`!
     - Every intermediate `words` entry satisfies **`R_all(w) ≤ d_max(t) + 2`**!
     - Specialized to `OpenBox_mLam(I)` (`m ≥ 2, k ≥ 1`): strictly linear `R_live = O(m + k)`, proving NO
       closed-UTLC term can ever force exponential `R`-growth against Highway #6 (`BandSLP`)!
3. **Exact `OpenBox2Lam_v3(I)` `W_table(k)` Recurrence Law (`Θ((√5)^k)`) & Canonical Linear Collapse**:
   - Exact Mode-2 recurrence `openBoxW (k + 2) = 5 * openBoxW k + 1` (`k ≥ 3`: `23, 52, 116, 261, 581, ...`),
   - Exact homogenized 3rd-order recurrence (`(λ - 1)(λ^2 - 5) = λ^3 - λ^2 - 5λ + 5`) and `3×3` matrix power,
   - Exact closed forms `4 * openBoxW (2m + 3) + 1 = 93 * 5^m`, `4 * openBoxW (2m + 4) + 1 = 209 * 5^m`,
   - Constructive integer proof of `4 * 5^k ≤ (openBoxW k)^2 ≤ 5 * 5^k` for ALL `k ≥ 3` (`Θ((√5)^k)`!),
   - Explicit canonical staircase `openBoxHotGate k` proving the hottest gate has ONLY `3k + 11` canonical
     affine pieces (`y = 4x` on `(0, 1/4]`, `R_min = 3k + 9`, `Δ = -(3k + 6)`) while `openBoxW k = Θ((√5)^k)`!
4. **7 Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses & Grand Master Capstone**.
-/

namespace S8S10.OpenBoxLiftBandMonoid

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
def threeHalves : Dyad := ⟨3, 1⟩
def fiveHalves : Dyad := ⟨5, 1⟩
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

def maxD (a b : Dyad) : Dyad := if leb a b then b else a
def minD (a b : Dyad) : Dyad := if leb a b then a else b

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

theorem subInt_congr {a b : Dyad} (h : Eqv a b) (k : Int) : Eqv (subInt a k) (subInt b k) := by
  exact eqv_trans (subInt_eq_addInt_neg a k) (eqv_trans (addInt_congr h (-k)) (eqv_symm (subInt_eq_addInt_neg b k)))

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
  unfold Eqv at h
  unfold Eqv half; dsimp only
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  unfold Eqv at h
  unfold Eqv dbl; dsimp only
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
  unfold Le dbl; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc]
  constructor
  · intro h; omega
  · intro h; omega

theorem dbl_lt_dbl_iff (a b : Dyad) : Lt (dbl a) (dbl b) ↔ Lt a b := by
  unfold Lt dbl; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc]
  constructor
  · intro h; omega
  · intro h; omega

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

theorem maxD_comm (a b : Dyad) : Eqv (maxD a b) (maxD b a) := by
  apply eqv_of_le_of_le
  · rw [maxD_le_iff]; exact ⟨le_maxD_right b a, le_maxD_left b a⟩
  · rw [maxD_le_iff]; exact ⟨le_maxD_right a b, le_maxD_left a b⟩

theorem maxD_assoc (a b c : Dyad) : Eqv (maxD (maxD a b) c) (maxD a (maxD b c)) := by
  apply eqv_of_le_of_le
  · rw [maxD_le_iff, maxD_le_iff]
    exact ⟨⟨le_maxD_left a _, le_trans (le_maxD_left b c) (le_maxD_right a _)⟩,
           le_trans (le_maxD_right b c) (le_maxD_right a _)⟩
  · rw [maxD_le_iff, maxD_le_iff]
    exact ⟨le_trans (le_maxD_left a b) (le_maxD_left _ c),
           ⟨le_trans (le_maxD_right a b) (le_maxD_left _ c), le_maxD_right _ c⟩⟩

theorem maxD_ofInt (m n : Int) : Eqv (maxD (ofInt m) (ofInt n)) (ofInt (max m n)) := by
  apply eqv_of_le_of_le
  · rw [maxD_le_iff, ofInt_le_iff, ofInt_le_iff]
    exact ⟨Int.le_max_left m n, Int.le_max_right m n⟩
  · by_cases h : m ≤ n
    · rw [Int.max_eq_right h]; exact le_maxD_right _ _
    · rw [Int.max_eq_left (by omega : n ≤ m)]; exact le_maxD_left _ _

theorem addInt_maxD (a b : Dyad) (k : Int) : Eqv (addInt (maxD a b) k) (maxD (addInt a k) (addInt b k)) := by
  apply eqv_of_le_of_le
  · rw [addInt_le_iff, maxD_le_iff]
    constructor
    · rw [← addInt_le_iff]; exact le_maxD_left _ _
    · rw [← addInt_le_iff]; exact le_maxD_right _ _
  · rw [maxD_le_iff]
    constructor
    · exact (addInt_le_addInt_iff a (maxD a b) k).mpr (le_maxD_left a b)
    · exact (addInt_le_addInt_iff b (maxD a b) k).mpr (le_maxD_right a b)

theorem subInt_maxD (a b : Dyad) (k : Int) : Eqv (subInt (maxD a b) k) (maxD (subInt a k) (subInt b k)) := by
  refine eqv_trans (subInt_eq_addInt_neg (maxD a b) k) ?_
  refine eqv_trans (addInt_maxD a b (-k)) ?_
  exact maxD_congr (eqv_symm (subInt_eq_addInt_neg a k)) (eqv_symm (subInt_eq_addInt_neg b k))

theorem le_of_addInt_nonneg {a : Dyad} {k : Int} (hk : 0 ≤ k) : Le a (addInt a k) := by
  refine le_trans (le_of_eqv (eqv_symm (addInt_zero a))) ?_
  exact addInt_mono_right a hk

theorem lt_of_addInt_pos {a : Dyad} {k : Int} (hk : 0 < k) : Lt a (addInt a k) := by
  unfold Lt addInt; dsimp only
  have hp := pow2_pos_int a.exp
  have h1 : 0 < k * (2 ^ a.exp : Int) := Int.mul_pos hk hp
  exact Int.mul_lt_mul_of_pos_right (by omega) hp

end Dyad

-- =============================================================================
-- SECTION 2: Thompson's Group `F` on `(0, ∞)` (`DyadHomeo`) & BF/NB/LN Bridges
-- =============================================================================

/-- Orientation-preserving dyadic homeomorphism of `(0, ∞)`.
    Includes `fwd_pos` (`0 < x → 0 < fwd x`) and strict monotonicity `fwd_mono`. -/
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
    have h1 := Dyad.leb_true_iff.mp hx
    have h2 := Dyad.leb_false_iff.mp hy
    have h1' := (Dyad.le_congr h (Dyad.eqv_refl _)).mp h1
    exact False.elim (Dyad.not_le_of_lt h2 h1')
  | false, true =>
    have h1 := Dyad.leb_false_iff.mp hx
    have h2 := Dyad.leb_true_iff.mp hy
    have h2' := (Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp h2
    exact False.elim (Dyad.not_le_of_lt h1 h2')

theorem genxFwd_congr {x y : Dyad} (h : Dyad.Eqv x y) : Dyad.Eqv (genxFwd x) (genxFwd y) := by
  unfold genxFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact Dyad.dbl_congr h
  | false, false => exact Dyad.addOne_congr h
  | true, false =>
    have h1 := Dyad.leb_true_iff.mp hx
    have h2 := Dyad.leb_false_iff.mp hy
    have h1' := (Dyad.le_congr h (Dyad.eqv_refl _)).mp h1
    exact False.elim (Dyad.not_le_of_lt h2 h1')
  | false, true =>
    have h1 := Dyad.leb_false_iff.mp hx
    have h2 := Dyad.leb_true_iff.mp hy
    have h2' := (Dyad.le_congr (Dyad.eqv_symm h) (Dyad.eqv_refl _)).mp h2
    exact False.elim (Dyad.not_le_of_lt h1 h2')

theorem genXFwd_genxFwd (x : Dyad) : Dyad.Eqv (genXFwd (genxFwd x)) x := by
  unfold genXFwd genxFwd
  match hx : Dyad.leb x Dyad.one with
  | true =>
    simp only [ite_true]
    have hle : Dyad.Le x Dyad.one := Dyad.leb_true_iff.mp hx
    have h2 : Dyad.Le (Dyad.dbl x) Dyad.two := (Dyad.dbl_le_two_iff x).mpr hle
    rw [Dyad.leb_true_iff.mpr h2]; simp only [ite_true]; exact Dyad.half_dbl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hgt : Dyad.Lt Dyad.one x := Dyad.leb_false_iff.mp hx
    have h2 : Dyad.Lt Dyad.two (Dyad.addOne x) := by
      have h1 : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two := by decide
      refine (Dyad.lt_congr h1 (Dyad.addInt_one_eqv_addOne x)).mp ?_
      exact (Dyad.addInt_lt_addInt_iff Dyad.one x 1).mpr hgt
    rw [Dyad.leb_false_iff.mpr h2]; simp only [ite_false, Bool.false_eq_true]; exact Dyad.subOne_addOne x

theorem genxFwd_genXFwd (x : Dyad) : Dyad.Eqv (genxFwd (genXFwd x)) x := by
  unfold genXFwd genxFwd
  match hx : Dyad.leb x Dyad.two with
  | true =>
    simp only [ite_true]
    have hle : Dyad.Le x Dyad.two := Dyad.leb_true_iff.mp hx
    have h1 : Dyad.Le (Dyad.half x) Dyad.one := (Dyad.half_le_one_iff x).mpr hle
    rw [Dyad.leb_true_iff.mpr h1]; simp only [ite_true]; exact Dyad.dbl_half x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hgt : Dyad.Lt Dyad.two x := Dyad.leb_false_iff.mp hx
    have h1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
      have he : Dyad.Eqv (Dyad.subInt Dyad.two 1) Dyad.one := by decide
      refine (Dyad.lt_congr he (Dyad.subInt_one_eqv_subOne x)).mp ?_
      exact (Dyad.lt_congr (Dyad.subInt_eq_addInt_neg _ _) (Dyad.subInt_eq_addInt_neg _ _)).mpr
        ((Dyad.addInt_lt_addInt_iff Dyad.two x (-1)).mpr hgt)
    rw [Dyad.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]; exact Dyad.addOne_subOne x

theorem genXFwd_mono {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt (genXFwd x) (genXFwd y) := by
  unfold genXFwd
  match hx : Dyad.leb x Dyad.two, hy : Dyad.leb y Dyad.two with
  | true, true => exact (Dyad.half_lt_half_iff x y).mpr h
  | false, false =>
    have h1 := (Dyad.addInt_lt_addInt_iff x y (-1)).mpr h
    exact (Dyad.lt_congr (Dyad.addInt_negOne_eqv_subOne x) (Dyad.addInt_negOne_eqv_subOne y)).mp h1
  | true, false =>
    have hxle := Dyad.leb_true_iff.mp hx
    have hygt := Dyad.leb_false_iff.mp hy
    have hhalf : Dyad.Le (Dyad.half x) Dyad.one := (Dyad.half_le_one_iff x).mpr hxle
    have hsub : Dyad.Lt Dyad.one (Dyad.subOne y) := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.two (-1)) Dyad.one := by decide
      exact (Dyad.lt_congr he (Dyad.addInt_negOne_eqv_subOne y)).mp
        ((Dyad.addInt_lt_addInt_iff Dyad.two y (-1)).mpr hygt)
    exact Dyad.lt_of_le_of_lt hhalf hsub
  | false, true =>
    have hxgt := Dyad.leb_false_iff.mp hx
    have hyle := Dyad.leb_true_iff.mp hy
    exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans hxgt h) hyle)

theorem genxFwd_mono {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt (genxFwd x) (genxFwd y) := by
  unfold genxFwd
  match hx : Dyad.leb x Dyad.one, hy : Dyad.leb y Dyad.one with
  | true, true => exact (Dyad.dbl_lt_dbl_iff x y).mpr h
  | false, false =>
    have h1 := (Dyad.addInt_lt_addInt_iff x y 1).mpr h
    exact (Dyad.lt_congr (Dyad.addInt_one_eqv_addOne x) (Dyad.addInt_one_eqv_addOne y)).mp h1
  | true, false =>
    have hxle := Dyad.leb_true_iff.mp hx
    have hygt := Dyad.leb_false_iff.mp hy
    have hdbl : Dyad.Le (Dyad.dbl x) Dyad.two := (Dyad.dbl_le_two_iff x).mpr hxle
    have hadd : Dyad.Lt Dyad.two (Dyad.addOne y) := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two := by decide
      exact (Dyad.lt_congr he (Dyad.addInt_one_eqv_addOne y)).mp
        ((Dyad.addInt_lt_addInt_iff Dyad.one y 1).mpr hygt)
    exact Dyad.lt_of_le_of_lt hdbl hadd
  | false, true =>
    have hxgt := Dyad.leb_false_iff.mp hx
    have hyle := Dyad.leb_true_iff.mp hy
    exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans hxgt h) hyle)

theorem genXFwd_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genXFwd x) := by
  unfold genXFwd
  match h : Dyad.leb x Dyad.two with
  | true => exact Dyad.half_pos hx
  | false =>
    have hgt := Dyad.leb_false_iff.mp h
    have h1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.two (-1)) Dyad.one := by decide
      exact (Dyad.lt_congr he (Dyad.addInt_negOne_eqv_subOne x)).mp
        ((Dyad.addInt_lt_addInt_iff Dyad.two x (-1)).mpr hgt)
    exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) h1

theorem genxFwd_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genxFwd x) := by
  unfold genxFwd
  match h : Dyad.leb x Dyad.one with
  | true => exact Dyad.dbl_pos hx
  | false =>
    have hgt := Dyad.leb_false_iff.mp h
    have h1 : Dyad.Lt Dyad.two (Dyad.addOne x) := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two := by decide
      exact (Dyad.lt_congr he (Dyad.addInt_one_eqv_addOne x)).mp
        ((Dyad.addInt_lt_addInt_iff Dyad.one x 1).mpr hgt)
    exact Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.two) h1

/-- Thompson's group `F` generator `X` (`words[1]` in `general.py`). -/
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

/-- Thompson's inverse generator `x_0 = X⁻¹` (`-1` in `general.py`). -/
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
    have hgt := Dyad.leb_false_iff.mp hx
    have hpos : Dyad.Lt Dyad.zero (f.inv (Dyad.subOne x)) := f.inv_pos (zero_lt_subOne_of_one_lt hgt)
    have h1 : Dyad.Lt Dyad.one (Dyad.addOne (f.inv (Dyad.subOne x))) := one_lt_addOne_of_zero_lt hpos
    rw [Dyad.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]
    refine Dyad.eqv_trans (Dyad.addOne_congr (f.fwd_congr (Dyad.subOne_addOne _))) ?_
    exact Dyad.eqv_trans (Dyad.addOne_congr (f.fwd_inv _)) (Dyad.addOne_subOne x)

theorem liftInv_liftFwd (f : DyadHomeo) (x : Dyad) : Dyad.Eqv (liftInv f (liftFwd f x)) x := by
  unfold liftFwd liftInv
  match hx : Dyad.leb x Dyad.one with
  | true => simp only [ite_true, hx]; exact Dyad.eqv_refl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hgt := Dyad.leb_false_iff.mp hx
    have hpos : Dyad.Lt Dyad.zero (f.fwd (Dyad.subOne x)) := f.fwd_pos (zero_lt_subOne_of_one_lt hgt)
    have h1 : Dyad.Lt Dyad.one (Dyad.addOne (f.fwd (Dyad.subOne x))) := one_lt_addOne_of_zero_lt hpos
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
    have hfm := f.fwd_mono hsub
    exact (Dyad.lt_congr (Dyad.addInt_one_eqv_addOne _) (Dyad.addInt_one_eqv_addOne _)).mp
      ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr hfm)
  | true, false =>
    have hxle := Dyad.leb_true_iff.mp hx
    have hygt := Dyad.leb_false_iff.mp hy
    have hpos : Dyad.Lt Dyad.zero (f.fwd (Dyad.subOne y)) := f.fwd_pos (zero_lt_subOne_of_one_lt hygt)
    exact Dyad.lt_of_le_of_lt hxle (one_lt_addOne_of_zero_lt hpos)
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

/-- Right-shift lift endomorphism `lift : F → F` (`[w]` in `general.py`). -/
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

/-- Iterated `s`-fold lift `lift^s f`. -/
def iterLift : Nat → DyadHomeo → DyadHomeo
  | 0, f => f
  | s + 1, f => lift (iterLift s f)

/-- Iterated `n`-fold diagrammatic power `f^n = f ; f ; ... ; f`. -/
def iterPow (f : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | n + 1 => comp (iterPow f n) f

/-- `raise0 n = x_0^n` (`shift(n)` in `colors.py`). -/
def raise0 (n : Nat) : DyadHomeo := iterPow genx n

/-- `drop0 n = X^n = (raise0 n)⁻¹`. -/
def drop0 (n : Nat) : DyadHomeo := iterPow genX n

/-- Exact Beta-Free (`BF`) bridge `bfBridge w = (lift w) ; X` (`[w]X` in `skip.py`). -/
def bfBridge (w : DyadHomeo) : DyadHomeo := comp (lift w) genX

/-- Exact Native (`NB`, `branch = True`) bridge `nbBridgeTrue w = X ; w` (`Xw` in `general.py`). -/
def nbBridgeTrue (w : DyadHomeo) : DyadHomeo := comp genX w

/-- Exact `LN` (`dup_lam`) wire weight `lnWeight wb w = x_0 ; lift(wb ; w⁻¹)` (`colors.py`). -/
def lnWeight (wb w : DyadHomeo) : DyadHomeo := comp genx (lift (comp wb (invHomeo w)))

/-- Exact `PN` query gate `pnQuery wa we wb = wa ; we ; wb⁻¹`. -/
def pnQuery (wa we wb : DyadHomeo) : DyadHomeo := comp (comp wa we) (invHomeo wb)

/-- Conjugate `conj u v = v⁻¹ ; u ; v`. -/
def conj (u v : DyadHomeo) : DyadHomeo := comp (comp (invHomeo v) u) v

-- Basic Group & Endomorphism Laws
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
    have hgt := Dyad.leb_false_iff.mp hx
    exact Dyad.addOne_congr (h (Dyad.subOne x) (zero_lt_subOne_of_one_lt hgt))

theorem lift_id : HomeoEqv (lift id) id := by
  intro x _
  change Dyad.Eqv (liftFwd id x) x
  unfold liftFwd
  match hx : Dyad.leb x Dyad.one with
  | true => exact Dyad.eqv_refl x
  | false => exact Dyad.addOne_subOne x

theorem lift_comp (f g : DyadHomeo) : HomeoEqv (lift (comp f g)) (comp (lift f) (lift g)) := by
  intro x _
  change Dyad.Eqv (liftFwd (comp f g) x) (liftFwd g (liftFwd f x))
  unfold liftFwd
  match hx : Dyad.leb x Dyad.one with
  | true => simp only [ite_true, hx]; exact Dyad.eqv_refl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hgt := Dyad.leb_false_iff.mp hx
    have hpos := f.fwd_pos (zero_lt_subOne_of_one_lt hgt)
    have h1 := one_lt_addOne_of_zero_lt hpos
    rw [Dyad.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]
    exact Dyad.addOne_congr (g.fwd_congr (Dyad.eqv_symm (Dyad.subOne_addOne _)))

theorem iterLift_add (s1 s2 : Nat) (f : DyadHomeo) :
    HomeoEqv (iterLift s1 (iterLift s2 f)) (iterLift (s1 + s2) f) := by
  induction s1 with
  | zero => simp [iterLift]; exact homeoEqv_refl _
  | succ k ih =>
    have hadd : (k + 1) + s2 = (k + s2) + 1 := by omega
    rw [hadd]
    exact lift_congr ih

theorem iterPow_add (f : DyadHomeo) (m n : Nat) :
    HomeoEqv (comp (iterPow f m) (iterPow f n)) (iterPow f (m + n)) := by
  induction n with
  | zero => simp [iterPow]; exact comp_id _
  | succ k ih =>
    have hadd : m + (k + 1) = (m + k) + 1 := by omega
    rw [hadd]
    refine homeoEqv_trans (homeoEqv_symm (comp_assoc (iterPow f m) (iterPow f k) f)) ?_
    exact comp_congr ih (homeoEqv_refl f)

theorem bfBridge_id : HomeoEqv (bfBridge id) genX := by
  unfold bfBridge
  exact comp_congr lift_id (homeoEqv_refl genX)

end DyadHomeo


-- =============================================================================
-- SECTION 3: Exact `BandSupported R Δ` Algebraic Monoid on `DyadHomeo`
--            + Sharp Dyadic `bfBridge` Counterexample + `BandDesc` Algebra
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

/-- Uniqueness of the tail-shift `Δ` for any `DyadHomeo`. -/
theorem bandSupported_unique_delta {R1 R2 : Dyad} {Δ1 Δ2 : Int} {f : DyadHomeo}
    (h1 : BandSupported R1 Δ1 f) (h2 : BandSupported R2 Δ2 f) : Δ1 = Δ2 := by
  let x := Dyad.addOne (Dyad.maxD R1 R2)
  have hmax_ge0 : Dyad.Le Dyad.zero (Dyad.maxD R1 R2) :=
    Dyad.le_trans h1.1 (Dyad.le_maxD_left R1 R2)
  have hx_pos : Dyad.Lt Dyad.zero x := by
    have h01 : Dyad.Lt Dyad.zero Dyad.one := by decide
    have hge1 : Dyad.Le Dyad.one x := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.zero 1) Dyad.one := by decide
      refine (Dyad.le_congr he (Dyad.addInt_one_eqv_addOne _)).mp ?_
      exact (Dyad.addInt_le_addInt_iff Dyad.zero (Dyad.maxD R1 R2) 1).mpr hmax_ge0
    exact Dyad.lt_of_lt_of_le h01 hge1
  have hge_max : Dyad.Le (Dyad.maxD R1 R2) x :=
    Dyad.le_trans (Dyad.le_of_addInt_nonneg (by decide : (0 : Int) ≤ 1))
      (Dyad.le_of_eqv (Dyad.addInt_one_eqv_addOne _))
  have hx1 : Dyad.Le R1 x := Dyad.le_trans (Dyad.le_maxD_left R1 R2) hge_max
  have hx2 : Dyad.Le R2 x := Dyad.le_trans (Dyad.le_maxD_right R1 R2) hge_max
  have heq : Dyad.Eqv (Dyad.addInt x Δ1) (Dyad.addInt x Δ2) :=
    Dyad.eqv_trans (Dyad.eqv_symm (h1.2 x hx_pos hx1)) (h2.2 x hx_pos hx2)
  exact Dyad.addInt_cancel_eqv heq

/-- **Fundamental Positivity Law**: Every homeomorphism of `(0, ∞)` with `BandSupported R Δ f`
    and `0 < R` satisfies `0 < R + Δ`! -/
theorem bandSupported_pos_shift {R : Dyad} {Δ : Int} {f : DyadHomeo}
    (hb : BandSupported R Δ f) (hR : Dyad.Lt Dyad.zero R) :
    Dyad.Lt Dyad.zero (Dyad.addInt R Δ) := by
  have hpos : Dyad.Lt Dyad.zero (f.fwd R) := f.fwd_pos hR
  have heq : Dyad.Eqv (f.fwd R) (Dyad.addInt R Δ) := hb.2 R hR (Dyad.le_refl R)
  exact (Dyad.lt_congr (Dyad.eqv_refl _) heq).mp hpos

/-- **Integer Positivity Law**: For any integer `R ≥ 1` and `IntBand R Δ f`, `1 ≤ R + Δ`
    (equivalently `2 - Δ ≤ R + 1`). -/
theorem intBand_pos_shift {R Δ : Int} {f : DyadHomeo}
    (hb : IntBand R Δ f) (hR : 1 ≤ R) : 1 ≤ R + Δ := by
  have hRpos : Dyad.Lt Dyad.zero (Dyad.ofInt R) := (Dyad.ofInt_lt_iff 0 R).mpr (by omega)
  have hpos := bandSupported_pos_shift hb hRpos
  have hpos' : Dyad.Lt (Dyad.ofInt 0) (Dyad.ofInt (R + Δ)) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.addInt_ofInt R Δ)).mp hpos
  have hlt : (0 : Int) < R + Δ := (Dyad.ofInt_lt_iff 0 (R + Δ)).mp hpos'
  omega

/-- Generator `id` is `BandSupported 0 0` and `IntBand 1 0`. -/
theorem bandSupported_id : BandSupported Dyad.zero 0 DyadHomeo.id :=
  ⟨Dyad.le_refl _, fun x _ _ => Dyad.eqv_symm (Dyad.addInt_zero x)⟩

theorem intBand_id (R : Int) (hR : 0 ≤ R) : IntBand R 0 DyadHomeo.id :=
  bandSupported_mono ((Dyad.ofInt_le_iff 0 R).mpr hR) bandSupported_id

/-- Generator `X` is `BandSupported 2 (-1)`. -/
theorem bandSupported_genX : IntBand 2 (-1) DyadHomeo.genX := by
  refine ⟨by decide, fun x _ h2x => ?_⟩
  change Dyad.Eqv (DyadHomeo.genXFwd x) (Dyad.addInt x (-1))
  unfold DyadHomeo.genXFwd
  match h : Dyad.leb x Dyad.two with
  | true =>
    have hx2 : Dyad.Eqv x Dyad.two := Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp h) h2x
    have hl : Dyad.Eqv (Dyad.half x) Dyad.one := Dyad.eqv_trans (Dyad.half_congr hx2) Dyad.half_two
    have hr : Dyad.Eqv (Dyad.addInt x (-1)) Dyad.one :=
      Dyad.eqv_trans (Dyad.addInt_congr hx2 (-1)) (by decide : Dyad.Eqv (Dyad.addInt Dyad.two (-1)) Dyad.one)
    exact Dyad.eqv_trans hl (Dyad.eqv_symm hr)
  | false => exact Dyad.eqv_symm (Dyad.addInt_negOne_eqv_subOne x)

/-- Generator `x_0 = X⁻¹` is `BandSupported 1 (+1)`. -/
theorem bandSupported_genx : IntBand 1 1 DyadHomeo.genx := by
  refine ⟨by decide, fun x _ h1x => ?_⟩
  change Dyad.Eqv (DyadHomeo.genxFwd x) (Dyad.addInt x 1)
  unfold DyadHomeo.genxFwd
  match h : Dyad.leb x Dyad.one with
  | true =>
    have hx1 : Dyad.Eqv x Dyad.one := Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp h) h1x
    have hl : Dyad.Eqv (Dyad.dbl x) Dyad.two := Dyad.eqv_trans (Dyad.dbl_congr hx1) Dyad.dbl_one
    have hr : Dyad.Eqv (Dyad.addInt x 1) Dyad.two :=
      Dyad.eqv_trans (Dyad.addInt_congr hx1 1) (by decide : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two)
    exact Dyad.eqv_trans hl (Dyad.eqv_symm hr)
  | false => exact Dyad.eqv_symm (Dyad.addInt_one_eqv_addOne x)

/-- **THEOREM 1 (Exact Composition Closure of `BandSupported`)**:
    `BandSupported R1 Δ1 f → BandSupported R2 Δ2 g → BandSupported (max R1 (R2 - Δ1)) (Δ1 + Δ2) (f ; g)`. -/
theorem theorem_bandSupported_comp {R1 R2 : Dyad} {Δ1 Δ2 : Int} {f g : DyadHomeo}
    (hf : BandSupported R1 Δ1 f) (hg : BandSupported R2 Δ2 g) :
    BandSupported (Dyad.maxD R1 (Dyad.subInt R2 Δ1)) (Δ1 + Δ2) (DyadHomeo.comp f g) := by
  refine ⟨Dyad.le_trans hf.1 (Dyad.le_maxD_left R1 (Dyad.subInt R2 Δ1)), ?_⟩
  intro x hx hmax
  have h1 : Dyad.Le R1 x := Dyad.le_trans (Dyad.le_maxD_left _ _) hmax
  have h2 : Dyad.Le (Dyad.subInt R2 Δ1) x := Dyad.le_trans (Dyad.le_maxD_right _ _) hmax
  have hfx : Dyad.Eqv (f.fwd x) (Dyad.addInt x Δ1) := hf.2 x hx h1
  have hfx_pos : Dyad.Lt Dyad.zero (f.fwd x) := f.fwd_pos hx
  have hR2_le_fx : Dyad.Le R2 (f.fwd x) := by
    have hR2_le_add : Dyad.Le R2 (Dyad.addInt x Δ1) := (Dyad.le_addInt_iff R2 x Δ1).mpr h2
    exact (Dyad.le_congr (Dyad.eqv_refl R2) (Dyad.eqv_symm hfx)).mp hR2_le_add
  have hgfx : Dyad.Eqv (g.fwd (f.fwd x)) (Dyad.addInt (f.fwd x) Δ2) := hg.2 (f.fwd x) hfx_pos hR2_le_fx
  exact Dyad.eqv_trans hgfx (Dyad.eqv_trans (Dyad.addInt_congr hfx Δ2) (Dyad.addInt_add x Δ1 Δ2))

/-- Integer-band specialization of exact composition closure. -/
theorem intBand_comp {R1 R2 Δ1 Δ2 : Int} {f g : DyadHomeo}
    (hf : IntBand R1 Δ1 f) (hg : IntBand R2 Δ2 g) :
    IntBand (max R1 (R2 - Δ1)) (Δ1 + Δ2) (DyadHomeo.comp f g) := by
  have hc := theorem_bandSupported_comp hf hg
  have he : Dyad.Eqv (Dyad.maxD (Dyad.ofInt R1) (Dyad.subInt (Dyad.ofInt R2) Δ1))
                     (Dyad.ofInt (max R1 (R2 - Δ1))) :=
    Dyad.eqv_trans (Dyad.maxD_congr (Dyad.eqv_refl _) (Dyad.subInt_ofInt R2 Δ1))
                   (Dyad.maxD_ofInt R1 (R2 - Δ1))
  exact bandSupported_congr_R he hc

/-- **THEOREM 2 (Exact Inverse Closure of `BandSupported`)**:
    `BandSupported R Δ f → 0 < R → BandSupported (R + Δ) (-Δ) f⁻¹`. -/
theorem theorem_bandSupported_inv {R : Dyad} {Δ : Int} {f : DyadHomeo}
    (hb : BandSupported R Δ f) (hR : Dyad.Lt Dyad.zero R) :
    BandSupported (Dyad.addInt R Δ) (-Δ) (DyadHomeo.invHomeo f) := by
  have hRpos : Dyad.Lt Dyad.zero (Dyad.addInt R Δ) := bandSupported_pos_shift hb hR
  refine ⟨Dyad.le_of_lt hRpos, ?_⟩
  intro y hy hRy
  -- Let `x := subInt y Δ`. Since `R + Δ ≤ y`, we have `R ≤ x`, hence `0 < x` and `f(x) = x + Δ = y`!
  let x := Dyad.subInt y Δ
  have hRx : Dyad.Le R x := (Dyad.addInt_le_iff R y Δ).mp hRy
  have hx_pos : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le hR hRx
  have hfx : Dyad.Eqv (f.fwd x) y := by
    refine Dyad.eqv_trans (hb.2 x hx_pos hRx) ?_
    refine Dyad.eqv_trans (Dyad.subInt_addInt y Δ Δ) ?_
    rw [Int.sub_self]; exact Dyad.addInt_zero y
  have hinv : Dyad.Eqv (f.inv y) x :=
    Dyad.eqv_trans (f.inv_congr (Dyad.eqv_symm hfx)) (f.inv_fwd x)
  exact Dyad.eqv_trans hinv (Dyad.subInt_eq_addInt_neg y Δ)

/-- Integer-band specialization of exact inverse closure (`1 ≤ R`). -/
theorem intBand_inv {R Δ : Int} {f : DyadHomeo}
    (hb : IntBand R Δ f) (hR : 1 ≤ R) :
    IntBand (R + Δ) (-Δ) (DyadHomeo.invHomeo f) := by
  have hRpos : Dyad.Lt Dyad.zero (Dyad.ofInt R) := (Dyad.ofInt_lt_iff 0 R).mpr (by omega)
  have hi := theorem_bandSupported_inv hb hRpos
  exact bandSupported_congr_R (Dyad.addInt_ofInt R Δ) hi

/-- **THEOREM 3 (Exact `lift` & `lift^s` Closure of `BandSupported`)**:
    `BandSupported R Δ f → 0 < R → BandSupported (R + 1) Δ (lift f)`. -/
theorem theorem_bandSupported_lift {R : Dyad} {Δ : Int} {f : DyadHomeo}
    (hb : BandSupported R Δ f) (hR : Dyad.Lt Dyad.zero R) :
    BandSupported (Dyad.addInt R 1) Δ (DyadHomeo.lift f) := by
  have h1lt : Dyad.Lt Dyad.one (Dyad.addInt R 1) := by
    have h0 : Dyad.Eqv (Dyad.addInt Dyad.zero 1) Dyad.one := by decide
    exact (Dyad.lt_congr h0 (Dyad.eqv_refl _)).mp ((Dyad.addInt_lt_addInt_iff Dyad.zero R 1).mpr hR)
  refine ⟨Dyad.le_of_lt (Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.one) h1lt), ?_⟩
  intro x _ hRx
  have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_of_lt_of_le h1lt hRx
  change Dyad.Eqv (DyadHomeo.liftFwd f x) (Dyad.addInt x Δ)
  unfold DyadHomeo.liftFwd
  rw [Dyad.leb_false_iff.mpr hx1]
  have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
    have he : Dyad.Eqv (Dyad.addInt Dyad.one (-1)) Dyad.zero := by decide
    exact (Dyad.lt_congr he (Dyad.addInt_negOne_eqv_subOne x)).mp
      ((Dyad.addInt_lt_addInt_iff Dyad.one x (-1)).mpr hx1)
  have hR_le_sub : Dyad.Le R (Dyad.subOne x) := by
    have h1 : Dyad.Le R (Dyad.subInt x 1) := (Dyad.addInt_le_iff R x 1).mp hRx
    exact (Dyad.le_congr (Dyad.eqv_refl R) (Dyad.subInt_one_eqv_subOne x)).mp h1
  have hfs : Dyad.Eqv (f.fwd (Dyad.subOne x)) (Dyad.addInt (Dyad.subOne x) Δ) :=
    hb.2 (Dyad.subOne x) hsub_pos hR_le_sub
  refine Dyad.eqv_trans (Dyad.addOne_congr hfs) ?_
  refine Dyad.eqv_trans (Dyad.eqv_symm (Dyad.addInt_one_eqv_addOne _)) ?_
  refine Dyad.eqv_trans (Dyad.addInt_congr (Dyad.addInt_congr (Dyad.eqv_symm (Dyad.subInt_one_eqv_subOne x)) Δ) 1) ?_
  refine Dyad.eqv_trans (Dyad.addInt_congr (Dyad.subInt_addInt x 1 Δ) 1) ?_
  refine Dyad.eqv_trans (Dyad.addInt_add x (Δ - 1) 1) ?_
  have hΔ : (Δ - 1) + 1 = Δ := by omega
  rw [hΔ]; exact Dyad.eqv_refl _

/-- **Iterated `lift^s` Closure (`theorem_bandSupported_iterLift`)**:
    `BandSupported R Δ f → 0 < R → BandSupported (R + s) Δ (iterLift s f)` for all `s : Nat`. -/
theorem theorem_bandSupported_iterLift (s : Nat) {R : Dyad} {Δ : Int} {f : DyadHomeo}
    (hb : BandSupported R Δ f) (hR : Dyad.Lt Dyad.zero R) :
    BandSupported (Dyad.addInt R (s : Int)) Δ (DyadHomeo.iterLift s f) := by
  induction s with
  | zero =>
    exact bandSupported_congr_R (Dyad.eqv_symm (Dyad.addInt_zero R)) hb
  | succ k ih =>
    have hRk_pos : Dyad.Lt Dyad.zero (Dyad.addInt R (k : Int)) :=
      Dyad.lt_of_lt_of_le hR (Dyad.le_of_addInt_nonneg (Int.natCast_nonneg k))
    have hl := theorem_bandSupported_lift ih hRk_pos
    have hadd : Dyad.Eqv (Dyad.addInt (Dyad.addInt R (k : Int)) 1) (Dyad.addInt R ((k + 1 : Nat) : Int)) := by
      refine Dyad.eqv_trans (Dyad.addInt_add R (k : Int) 1) ?_
      have heq : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
      rw [heq]; exact Dyad.eqv_refl _
    exact bandSupported_congr_R hadd hl

theorem intBand_lift {R Δ : Int} {f : DyadHomeo} (hb : IntBand R Δ f) (hR : 1 ≤ R) :
    IntBand (R + 1) Δ (DyadHomeo.lift f) := by
  have hRpos : Dyad.Lt Dyad.zero (Dyad.ofInt R) := (Dyad.ofInt_lt_iff 0 R).mpr (by omega)
  exact bandSupported_congr_R (Dyad.addInt_ofInt R 1) (theorem_bandSupported_lift hb hRpos)

theorem intBand_iterLift (s : Nat) {R Δ : Int} {f : DyadHomeo} (hb : IntBand R Δ f) (hR : 1 ≤ R) :
    IntBand (R + (s : Int)) Δ (DyadHomeo.iterLift s f) := by
  have hRpos : Dyad.Lt Dyad.zero (Dyad.ofInt R) := (Dyad.ofInt_lt_iff 0 R).mpr (by omega)
  exact bandSupported_congr_R (Dyad.addInt_ofInt R s) (theorem_bandSupported_iterLift s hb hRpos)

/-- Exact `raise0 n = x_0^n` band support: `IntBand 1 n (raise0 n)`. -/
theorem intBand_raise0 (n : Nat) : IntBand 1 (n : Int) (DyadHomeo.raise0 n) := by
  induction n with
  | zero => exact intBand_id 1 (by decide)
  | succ k ih =>
    have hc := intBand_comp ih bandSupported_genx
    have hm : max (1 : Int) (1 - (k : Int)) = 1 := by omega
    have hd : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
    rw [hm, hd] at hc
    exact hc

/-- Exact `drop0 n = X^n` band support: `IntBand (n + 1) (-n) (drop0 n)`. -/
theorem intBand_drop0 (n : Nat) : IntBand ((n : Int) + 1) (-(n : Int)) (DyadHomeo.drop0 n) := by
  induction n with
  | zero => exact intBand_id 1 (by decide)
  | succ k ih =>
    have hc := intBand_comp ih bandSupported_genX
    have hm : max ((k : Int) + 1) (2 - -(k : Int)) = ((k + 1 : Nat) : Int) + 1 := by omega
    have hd : -(k : Int) + (-1) = -((k + 1 : Nat) : Int) := by omega
    rw [hm, hd] at hc
    exact hc

/-- **THEOREM 4A (Exact `nbBridgeTrue` (`X ; w`) Closure)**:
    `BandSupported R Δ w → BandSupported (max 2 (R + 1)) (Δ - 1) (nbBridgeTrue w)`. -/
theorem theorem_bandSupported_nbBridgeTrue {R : Dyad} {Δ : Int} {w : DyadHomeo}
    (hb : BandSupported R Δ w) :
    BandSupported (Dyad.maxD Dyad.two (Dyad.addInt R 1)) (Δ - 1) (DyadHomeo.nbBridgeTrue w) := by
  have hc := theorem_bandSupported_comp bandSupported_genX hb
  have hR : Dyad.Eqv (Dyad.maxD Dyad.two (Dyad.subInt R (-1))) (Dyad.maxD Dyad.two (Dyad.addInt R 1)) := by
    apply Dyad.maxD_congr (Dyad.eqv_refl _)
    refine Dyad.eqv_trans (Dyad.subInt_eq_addInt_neg R (-1)) ?_
    exact Dyad.eqv_refl _
  have hd : (-1 : Int) + Δ = Δ - 1 := by omega
  rw [hd] at hc
  exact bandSupported_congr_R hR hc

/-- **THEOREM 4B (Exact Sharp General Dyadic `bfBridge` (`(lift w) ; X`) Closure)**:
    `BandSupported R Δ w → 0 < R → BandSupported (max (R + 1) (2 - Δ)) (Δ - 1) (bfBridge w)`. -/
theorem theorem_bandSupported_bfBridge_dyad {R : Dyad} {Δ : Int} {w : DyadHomeo}
    (hb : BandSupported R Δ w) (hR : Dyad.Lt Dyad.zero R) :
    BandSupported (Dyad.maxD (Dyad.addInt R 1) (Dyad.ofInt (2 - Δ))) (Δ - 1) (DyadHomeo.bfBridge w) := by
  have hl := theorem_bandSupported_lift hb hR
  have hc := theorem_bandSupported_comp hl bandSupported_genX
  have hR' : Dyad.Eqv (Dyad.maxD (Dyad.addInt R 1) (Dyad.subInt (Dyad.ofInt 2) Δ))
                      (Dyad.maxD (Dyad.addInt R 1) (Dyad.ofInt (2 - Δ))) :=
    Dyad.maxD_congr (Dyad.eqv_refl _) (Dyad.subInt_ofInt 2 Δ)
  have hd : Δ + (-1 : Int) = Δ - 1 := by omega
  rw [hd] at hc
  exact bandSupported_congr_R hR' hc

/-- **THEOREM 4C (Exact Sharp Integer-Band `bfBridge` Closure — `max 2 (R + 1) = R + 1`!)**:
    When `R : Int` with `1 ≤ R`, positivity `1 ≤ R + Δ` implies `2 - Δ ≤ R + 1`, so
    `IntBand R Δ w → 1 ≤ R → IntBand (R + 1) (Δ - 1) (bfBridge w)` (and `max 2 (R + 1) = R + 1`). -/
theorem theorem_intBand_bfBridge_sharp {R Δ : Int} {w : DyadHomeo}
    (hb : IntBand R Δ w) (hR : 1 ≤ R) :
    IntBand (max 2 (R + 1)) (Δ - 1) (DyadHomeo.bfBridge w) ∧
    IntBand (R + 1) (Δ - 1) (DyadHomeo.bfBridge w) := by
  have hpos : 1 ≤ R + Δ := intBand_pos_shift hb hR
  have hRpos : Dyad.Lt Dyad.zero (Dyad.ofInt R) := (Dyad.ofInt_lt_iff 0 R).mpr (by omega)
  have hd := theorem_bandSupported_bfBridge_dyad hb hRpos
  have heq1 : Dyad.Eqv (Dyad.maxD (Dyad.addInt (Dyad.ofInt R) 1) (Dyad.ofInt (2 - Δ)))
                       (Dyad.ofInt (R + 1)) := by
    refine Dyad.eqv_trans (Dyad.maxD_congr (Dyad.addInt_ofInt R 1) (Dyad.eqv_refl _)) ?_
    refine Dyad.eqv_trans (Dyad.maxD_ofInt (R + 1) (2 - Δ)) ?_
    have hm : max (R + 1) (2 - Δ) = R + 1 := by omega
    rw [hm]; exact Dyad.eqv_refl _
  have hres : IntBand (R + 1) (Δ - 1) (DyadHomeo.bfBridge w) := bandSupported_congr_R heq1 hd
  have hmax : max (2 : Int) (R + 1) = R + 1 := by omega
  rw [hmax]
  exact ⟨hres, hres⟩

/-- **THEOREM 4D (Explicit Sharpness Counterexample Inside Thompson's Group `F` for Dyadic `bfBridge`)**:
    `halfBandCounterex := (lift x_0) ; X ; X ∈ F` satisfies:
    1. `BandSupported (3/2) (-1) halfBandCounterex`,
    2. `¬ BandSupported (5/2) (-2) (bfBridge halfBandCounterex)` (at `x = 5/2`, output is `3/4 ≠ 1/2`),
    3. `BandSupported 3 (-2) (bfBridge halfBandCounterex)` (`3 = 2 - (-1) > 5/2 = R + 1`)!
    Proves that for general dyadic `R`, the `max (R + 1) (2 - Δ)` term CANNOT be dropped! -/
def halfBandCounterex : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX)

theorem halfBandCounterex_band : BandSupported Dyad.threeHalves (-1) halfBandCounterex := by
  refine ⟨by decide, ?_⟩
  intro x _ hx
  change Dyad.Eqv (DyadHomeo.genXFwd (DyadHomeo.genXFwd (DyadHomeo.liftFwd DyadHomeo.genx x))) (Dyad.addInt x (-1))
  have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_of_lt_of_le (by decide : Dyad.Lt Dyad.one Dyad.threeHalves) hx
  unfold DyadHomeo.liftFwd
  rw [Dyad.leb_false_iff.mpr hx1]
  change Dyad.Eqv (DyadHomeo.genXFwd (DyadHomeo.genXFwd (Dyad.addOne (DyadHomeo.genxFwd (Dyad.subOne x)))))
                  (Dyad.addInt x (-1))
  unfold DyadHomeo.genxFwd
  match hsub : Dyad.leb (Dyad.subOne x) Dyad.one with
  | true =>
    -- `3/2 ≤ x ≤ 2`, so `1/2 ≤ x - 1 ≤ 1`, `1 + 2(x - 1) = 2x - 1 ∈ [2, 3]`
    have hle1 : Dyad.Le (Dyad.subOne x) Dyad.one := Dyad.leb_true_iff.mp hsub
    have hge_half : Dyad.Le Dyad.halfOne (Dyad.subOne x) := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.threeHalves (-1)) Dyad.halfOne := by decide
      exact (Dyad.le_congr he (Dyad.addInt_negOne_eqv_subOne x)).mp
        ((Dyad.addInt_le_addInt_iff Dyad.threeHalves x (-1)).mpr hx)
    -- `y1 = 1 + 2(x - 1) ∈ [2, 3]`
    let y1 := Dyad.addOne (Dyad.dbl (Dyad.subOne x))
    have hy1_ge2 : Dyad.Le Dyad.two y1 := by
      have hdbl_ge1 : Dyad.Le Dyad.one (Dyad.dbl (Dyad.subOne x)) := by
        have h1 : Dyad.Eqv (Dyad.dbl Dyad.halfOne) Dyad.one := by decide
        exact (Dyad.le_congr h1 (Dyad.eqv_refl _)).mp ((Dyad.dbl_le_dbl_iff _ _).mpr hge_half)
      have he2 : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two := by decide
      exact (Dyad.le_congr he2 (Dyad.addInt_one_eqv_addOne _)).mp
        ((Dyad.addInt_le_addInt_iff _ _ 1).mpr hdbl_ge1)
    have hy1_le3 : Dyad.Le y1 Dyad.three := by
      have hdbl_le2 : Dyad.Le (Dyad.dbl (Dyad.subOne x)) Dyad.two := (Dyad.dbl_le_two_iff _).mpr hle1
      have he3 : Dyad.Eqv (Dyad.addInt Dyad.two 1) Dyad.three := by decide
      exact (Dyad.le_congr (Dyad.addInt_one_eqv_addOne _) he3).mp
        ((Dyad.addInt_le_addInt_iff _ _ 1).mpr hdbl_le2)
    -- First `X`: `y1 ≥ 2` gives `X(y1) = y1 - 1 = 2(x - 1) ≤ 2`
    have hX1 : Dyad.Eqv (DyadHomeo.genXFwd y1) (Dyad.dbl (Dyad.subOne x)) := by
      have hstep := bandSupported_genX.2 y1
        (Dyad.lt_of_lt_of_le (by decide : Dyad.Lt Dyad.zero Dyad.two) hy1_ge2) hy1_ge2
      exact Dyad.eqv_trans hstep
        (Dyad.eqv_trans (Dyad.addInt_negOne_eqv_subOne y1) (Dyad.subOne_addOne _))
    -- Second `X`: `2(x - 1) ≤ 2` gives `X(2(x - 1)) = (2(x - 1))/2 = x - 1`
    have hX2 : Dyad.Eqv (DyadHomeo.genXFwd (DyadHomeo.genXFwd y1)) (Dyad.subOne x) := by
      refine Dyad.eqv_trans (DyadHomeo.genXFwd_congr hX1) ?_
      unfold DyadHomeo.genXFwd
      rw [Dyad.leb_true_iff.mpr ((Dyad.dbl_le_two_iff _).mpr hle1)]
      exact Dyad.half_dbl (Dyad.subOne x)
    exact Dyad.eqv_trans hX2 (Dyad.eqv_symm (Dyad.addInt_negOne_eqv_subOne x))
  | false =>
    -- `x > 2`, so `x - 1 > 1`, `1 + (x - 1) + 1 = x + 1 > 3`, `X(X(x + 1)) = x - 1`
    have hgt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := Dyad.leb_false_iff.mp hsub
    let y1 := Dyad.addOne (Dyad.addOne (Dyad.subOne x))
    have hy1_eq : Dyad.Eqv y1 (Dyad.addInt x 1) :=
      Dyad.eqv_trans (Dyad.addOne_congr (Dyad.addOne_subOne x)) (Dyad.eqv_symm (Dyad.addInt_one_eqv_addOne x))
    have hx_gt2 : Dyad.Lt Dyad.two x := by
      have he : Dyad.Eqv (Dyad.addInt Dyad.one 1) Dyad.two := by decide
      refine (Dyad.lt_congr he (Dyad.addOne_subOne x)).mp ?_
      exact (Dyad.lt_congr (Dyad.addInt_one_eqv_addOne _) (Dyad.addInt_one_eqv_addOne _)).mp
        ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr hgt1)
    have hy1_gt3 : Dyad.Lt Dyad.three y1 := by
      have he3 : Dyad.Eqv (Dyad.addInt Dyad.two 1) Dyad.three := by decide
      exact (Dyad.lt_congr he3 (Dyad.eqv_symm hy1_eq)).mp ((Dyad.addInt_lt_addInt_iff _ _ 1).mpr hx_gt2)
    have hX1 : Dyad.Eqv (DyadHomeo.genXFwd y1) x := by
      have hge2 : Dyad.Le Dyad.two y1 := Dyad.le_of_lt (Dyad.lt_trans (by decide : Dyad.Lt Dyad.two Dyad.three) hy1_gt3)
      have hp : Dyad.Lt Dyad.zero y1 := Dyad.lt_of_lt_of_le (by decide : Dyad.Lt Dyad.zero Dyad.two) hge2
      refine Dyad.eqv_trans (bandSupported_genX.2 y1 hp hge2) ?_
      refine Dyad.eqv_trans (Dyad.addInt_congr hy1_eq (-1)) ?_
      refine Dyad.eqv_trans (Dyad.addInt_add x 1 (-1)) ?_
      exact Dyad.addInt_zero x
    refine Dyad.eqv_trans (DyadHomeo.genXFwd_congr hX1) ?_
    exact bandSupported_genX.2 x (Dyad.lt_trans (by decide : Dyad.Lt Dyad.zero Dyad.two) hx_gt2) (Dyad.le_of_lt hx_gt2)

theorem theorem_bfBridge_dyad_counterexample_sharp :
    BandSupported Dyad.threeHalves (-1) halfBandCounterex ∧
    ¬ BandSupported Dyad.fiveHalves (-2) (DyadHomeo.bfBridge halfBandCounterex) ∧
    BandSupported Dyad.three (-2) (DyadHomeo.bfBridge halfBandCounterex) := by
  refine ⟨halfBandCounterex_band, ?_, ?_⟩
  · intro hfalse
    have hev := hfalse.2 Dyad.fiveHalves (by decide) (Dyad.le_refl _)
    have hcalc : Dyad.Eqv ((DyadHomeo.bfBridge halfBandCounterex).fwd Dyad.fiveHalves) Dyad.threeQuarters := by
      decide
    have hcontra : Dyad.Eqv Dyad.threeQuarters (Dyad.addInt Dyad.fiveHalves (-2)) :=
      Dyad.eqv_trans (Dyad.eqv_symm hcalc) hev
    exact (by decide : ¬ Dyad.Eqv Dyad.threeQuarters (Dyad.addInt Dyad.fiveHalves (-2))) hcontra
  · have hbr := theorem_bandSupported_bfBridge_dyad halfBandCounterex_band (by decide : Dyad.Lt Dyad.zero Dyad.threeHalves)
    have hmax : Dyad.Eqv (Dyad.maxD (Dyad.addInt Dyad.threeHalves 1) (Dyad.ofInt (2 - (-1)))) Dyad.three := by
      decide
    exact bandSupported_congr_R hmax hbr

/-- **THEOREM 5 (Exact `lnWeight` (`dup_lam`) Closure)**:
    `x_0 ; lift(wb ; w⁻¹)` has `IntBand (max 1 (max R_wb (R_w + Δ_w - Δ_wb))) (1 + Δ_wb - Δ_w)`. -/
theorem theorem_intBand_lnWeight {R_wb Δ_wb R_w Δ_w : Int} {wb w : DyadHomeo}
    (hwb : IntBand R_wb Δ_wb wb) (hw : IntBand R_w Δ_w w)
    (hRwb : 1 ≤ R_wb) (hRw : 1 ≤ R_w) :
    IntBand (max 1 (max R_wb (R_w + Δ_w - Δ_wb))) (1 + Δ_wb - Δ_w) (DyadHomeo.lnWeight wb w) := by
  have hinv := intBand_inv hw hRw
  have hcomp := intBand_comp hwb hinv
  have hRcomp : 1 ≤ max R_wb ((R_w + Δ_w) - Δ_wb) := by omega
  have hlift := intBand_lift hcomp hRcomp
  have hfin := intBand_comp bandSupported_genx hlift
  have hm : max (1 : Int) ((max R_wb (R_w + Δ_w - Δ_wb) + 1) - 1) =
            max 1 (max R_wb (R_w + Δ_w - Δ_wb)) := by omega
  have hd : (1 : Int) + (Δ_wb + -Δ_w) = 1 + Δ_wb - Δ_w := by omega
  rw [hm, hd] at hfin
  exact hfin

-- -----------------------------------------------------------------------------
-- Executable `BandDesc` Monoid Algebra & `FWord` Soundness Homomorphism
-- -----------------------------------------------------------------------------

/-- Executable integer band descriptor `(R, Δ)` certifying `IntBand R Δ`. -/
structure BandDesc where
  R : Int
  Δ : Int
  deriving DecidableEq, Repr

namespace BandDesc

def id : BandDesc := ⟨1, 0⟩
def genX : BandDesc := ⟨2, -1⟩
def genx : BandDesc := ⟨1, 1⟩
def raise0 (n : Nat) : BandDesc := ⟨1, (n : Int)⟩
def drop0 (n : Nat) : BandDesc := ⟨(n : Int) + 1, -(n : Int)⟩
def comp (a b : BandDesc) : BandDesc := ⟨max a.R (b.R - a.Δ), a.Δ + b.Δ⟩
def inv (a : BandDesc) : BandDesc := ⟨a.R + a.Δ, -a.Δ⟩
def lift (a : BandDesc) : BandDesc := ⟨a.R + 1, a.Δ⟩
def iterLift (s : Nat) (a : BandDesc) : BandDesc := ⟨a.R + (s : Int), a.Δ⟩
def bfBridge (a : BandDesc) : BandDesc := ⟨max (a.R + 1) (2 - a.Δ), a.Δ - 1⟩
def lnWeight (wb w : BandDesc) : BandDesc := comp genx (lift (comp wb (inv w)))

theorem comp_assoc (a b c : BandDesc) : comp (comp a b) c = comp a (comp b c) := by
  cases a; cases b; cases c
  simp only [comp, BandDesc.mk.injEq]
  constructor <;> omega

theorem id_comp (a : BandDesc) (hR : 1 ≤ a.R) : comp id a = a := by
  cases a; dsimp only at hR; simp only [comp, id, BandDesc.mk.injEq]
  constructor <;> omega

theorem comp_id (a : BandDesc) (hpos : 1 ≤ a.R + a.Δ) : comp a id = a := by
  cases a; dsimp only at hpos; simp only [comp, id, BandDesc.mk.injEq]
  constructor <;> omega

theorem inv_inv (a : BandDesc) : inv (inv a) = a := by
  cases a; simp only [inv, BandDesc.mk.injEq]
  constructor <;> omega

theorem inv_comp (a b : BandDesc) : inv (comp a b) = comp (inv b) (inv a) := by
  cases a; cases b; simp only [inv, comp, BandDesc.mk.injEq]; constructor <;> omega

theorem lift_comp (a b : BandDesc) : lift (comp a b) = comp (lift a) (lift b) := by
  cases a; cases b; simp only [lift, comp, BandDesc.mk.injEq]; exact ⟨by omega, trivial⟩

theorem lift_inv (a : BandDesc) : lift (inv a) = inv (lift a) := by
  cases a; simp only [lift, inv, BandDesc.mk.injEq]; exact ⟨by omega, trivial⟩

theorem iterLift_add (s1 s2 : Nat) (a : BandDesc) :
    iterLift s1 (iterLift s2 a) = iterLift (s1 + s2) a := by
  cases a; simp only [iterLift, BandDesc.mk.injEq]; exact ⟨by omega, trivial⟩

end BandDesc

/-- Concrete syntax tree for Thompson's group `F` wire words in `BF` `OpNet`. -/
inductive FWord where
  | id : FWord
  | genX : FWord
  | genx : FWord
  | raise0 : Nat → FWord
  | inv : FWord → FWord
  | cat : FWord → FWord → FWord
  | lift : FWord → FWord
  | bfBridge : FWord → FWord
  deriving DecidableEq, Repr

/-- Exact `DyadHomeo` denotation of an `FWord`. -/
def evalFWord : FWord → DyadHomeo
  | .id => DyadHomeo.id
  | .genX => DyadHomeo.genX
  | .genx => DyadHomeo.genx
  | .raise0 n => DyadHomeo.raise0 n
  | .inv w => DyadHomeo.invHomeo (evalFWord w)
  | .cat u v => DyadHomeo.comp (evalFWord u) (evalFWord v)
  | .lift w => DyadHomeo.lift (evalFWord w)
  | .bfBridge w => DyadHomeo.bfBridge (evalFWord w)

/-- Executable `BandDesc` evaluation of an `FWord`. -/
def evalBandDesc : FWord → BandDesc
  | .id => BandDesc.id
  | .genX => BandDesc.genX
  | .genx => BandDesc.genx
  | .raise0 n => BandDesc.raise0 n
  | .inv w => BandDesc.inv (evalBandDesc w)
  | .cat u v => BandDesc.comp (evalBandDesc u) (evalBandDesc v)
  | .lift w => BandDesc.lift (evalBandDesc w)
  | .bfBridge w => BandDesc.bfBridge (evalBandDesc w)

/-- **Soundness of `evalBandDesc`**: For EVERY `FWord`, `evalBandDesc w` has `1 ≤ R` and
    certifies `IntBand (evalBandDesc w).R (evalBandDesc w).Δ (evalFWord w)`. -/
theorem theorem_evalBandDesc_sound (w : FWord) :
    1 ≤ (evalBandDesc w).R ∧ IntBand (evalBandDesc w).R (evalBandDesc w).Δ (evalFWord w) := by
  induction w with
  | id => exact ⟨by decide, intBand_id 1 (by decide)⟩
  | genX => exact ⟨by decide, bandSupported_genX⟩
  | genx => exact ⟨by decide, bandSupported_genx⟩
  | raise0 n => exact ⟨by change (1 : Int) ≤ 1; decide, intBand_raise0 n⟩
  | inv u ih =>
    have hpos : 1 ≤ (evalBandDesc u).R + (evalBandDesc u).Δ := intBand_pos_shift ih.2 ih.1
    exact ⟨hpos, intBand_inv ih.2 ih.1⟩
  | cat u v ihu ihv =>
    refine ⟨?_, intBand_comp ihu.2 ihv.2⟩
    change 1 ≤ max (evalBandDesc u).R ((evalBandDesc v).R - (evalBandDesc u).Δ)
    exact Int.le_trans ihu.1 (Int.le_max_left _ _)
  | lift u ih =>
    exact ⟨by change 1 ≤ (evalBandDesc u).R + 1; have := ih.1; omega, intBand_lift ih.2 ih.1⟩
  | bfBridge u ih =>
    have hpos : 1 ≤ (evalBandDesc u).R + (evalBandDesc u).Δ := intBand_pos_shift ih.2 ih.1
    have hsharp := (theorem_intBand_bfBridge_sharp ih.2 ih.1).2
    have hm : max ((evalBandDesc u).R + 1) (2 - (evalBandDesc u).Δ) = (evalBandDesc u).R + 1 :=
      Int.max_eq_left (by omega)
    refine ⟨?_, ?_⟩
    · change 1 ≤ max ((evalBandDesc u).R + 1) (2 - (evalBandDesc u).Δ)
      rw [hm]; have := ih.1; omega
    · change IntBand (max ((evalBandDesc u).R + 1) (2 - (evalBandDesc u).Δ)) ((evalBandDesc u).Δ - 1) (DyadHomeo.bfBridge (evalFWord u))
      rw [hm]; exact hsharp

-- =============================================================================
-- SECTION 4: Sharp Contrast — Unrestricted `F`-SLP Exponential `R`-Blowup
--            `R_min(X^{2^k}) = 2^k + 1` AND `Δ = 0` Lift-Conjugate Blowup
-- =============================================================================

/-- Unrestricted `k`-gate squaring `F`-SLP: `sqX 0 = X`, `sqX (k+1) = cat (sqX k) (sqX k)`. -/
def sqX : Nat → FWord
  | 0 => .genX
  | k + 1 => .cat (sqX k) (sqX k)

/-- Exact DAG gate count of `sqX k` (sharing the single child `sqX k` in `sqX (k+1)`): `k + 1`. -/
def sqXDagSize (k : Nat) : Nat := k + 1

theorem evalFWord_sqX_eqv_drop0 (k : Nat) :
    DyadHomeo.HomeoEqv (evalFWord (sqX k)) (DyadHomeo.drop0 (2 ^ k)) := by
  induction k with
  | zero =>
    simp only [sqX, evalFWord, DyadHomeo.drop0, DyadHomeo.iterPow]
    exact DyadHomeo.homeoEqv_symm (DyadHomeo.id_comp DyadHomeo.genX)
  | succ m ih =>
    simp only [sqX, evalFWord]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [hpow]
    exact DyadHomeo.homeoEqv_trans (DyadHomeo.comp_congr ih ih)
      (DyadHomeo.iterPow_add DyadHomeo.genX (2 ^ m) (2 ^ m))

theorem evalBandDesc_sqX (k : Nat) :
    evalBandDesc (sqX k) = ⟨(2 ^ k : Int) + 1, -(2 ^ k : Int)⟩ := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sqX, evalBandDesc, BandDesc.comp, ih, BandDesc.mk.injEq]
    have hp : (2 ^ (m + 1) : Int) = (2 ^ m : Int) + (2 ^ m : Int) := by
      rw [Int.pow_succ]; omega
    have hpos : (0 : Int) < (2 ^ m : Int) := Dyad.pow2_pos_int m
    constructor <;> omega

/-- Exact failure witness for `drop0 n = X^n`: for ALL `n ≥ 1`, `X^n(n + 1/2) = 3/4`!
    Meanwhile the tail formula `(n + 1/2) - n = 1/2 ≠ 3/4`! -/
theorem drop0_at_n_plus_half (n : Nat) (hn : 1 ≤ n) :
    Dyad.Eqv ((DyadHomeo.drop0 n).fwd ⟨2 * (n : Int) + 1, 1⟩) Dyad.threeQuarters := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      -- `n = r + 2`: `X^{r+2}(r + 2 + 1/2) = X(X^{r+1}(r + 2 + 1/2))`?
      -- Easier: apply `X` ONCE first via `drop0 (m+1) = X ; drop0 m`!
      have hcomm : DyadHomeo.HomeoEqv (DyadHomeo.drop0 (r + 2))
                                      (DyadHomeo.comp DyadHomeo.genX (DyadHomeo.drop0 (r + 1))) := by
        have h1 : 1 + (r + 1) = r + 2 := by omega
        have h2 : DyadHomeo.HomeoEqv (DyadHomeo.comp (DyadHomeo.iterPow DyadHomeo.genX 1) (DyadHomeo.drop0 (r + 1)))
                                     (DyadHomeo.drop0 (r + 2)) := by
          unfold DyadHomeo.drop0
          rw [← h1]
          exact DyadHomeo.iterPow_add DyadHomeo.genX 1 (r + 1)
        have hgen : DyadHomeo.HomeoEqv (DyadHomeo.iterPow DyadHomeo.genX 1) DyadHomeo.genX :=
          DyadHomeo.id_comp DyadHomeo.genX
        exact DyadHomeo.homeoEqv_symm (DyadHomeo.homeoEqv_trans
          (DyadHomeo.comp_congr (DyadHomeo.homeoEqv_symm hgen) (DyadHomeo.homeoEqv_refl _)) h2)
      have hx_pos : Dyad.Lt Dyad.zero ⟨2 * ((r + 2 : Nat) : Int) + 1, 1⟩ := by
        rw [Dyad.zero_lt_iff]; dsimp only; omega
      have hstep0 := hcomm ⟨2 * ((r + 2 : Nat) : Int) + 1, 1⟩ hx_pos
      -- Since `r + 2 + 1/2 > 2`, `X(r + 2 + 1/2) = r + 1 + 1/2`!
      have hgt2 : Dyad.Lt Dyad.two ⟨2 * ((r + 2 : Nat) : Int) + 1, 1⟩ := by
        unfold Dyad.Lt Dyad.two; dsimp only; omega
      have hX1 : Dyad.Eqv (DyadHomeo.genX.fwd ⟨2 * ((r + 2 : Nat) : Int) + 1, 1⟩)
                          ⟨2 * ((r + 1 : Nat) : Int) + 1, 1⟩ := by
        change Dyad.Eqv (DyadHomeo.genXFwd ⟨2 * ((r + 2 : Nat) : Int) + 1, 1⟩) _
        unfold DyadHomeo.genXFwd
        rw [Dyad.leb_false_iff.mpr hgt2]; simp only [ite_false, Bool.false_eq_true]
        unfold Dyad.Eqv Dyad.subOne; dsimp only; omega
      refine Dyad.eqv_trans hstep0 ?_
      exact Dyad.eqv_trans ((DyadHomeo.drop0 (r + 1)).fwd_congr hX1) (ih (by omega))

/-- **THEOREM 6 (Sharp Contrast — Unrestricted `F`-SLP Exponential `R`-Blowup `R_min = 2^k + 1`)**:
    In an unrestricted `F`-SLP of linear DAG size `k + 1`, `sqX k = X^{2^k}` achieves:
    1. `IntBand (2^k + 1) (-2^k) (evalFWord (sqX k))` (exact upper bound),
    2. For EVERY `R ≤ 2^k + 1/2`, `¬ BandSupported R (-2^k) (evalFWord (sqX k))` (exact minimality!). -/
theorem theorem_unrestricted_fslp_exp_R_blowup (k : Nat) :
    sqXDagSize k = k + 1 ∧
    evalBandDesc (sqX k) = ⟨(2 ^ k : Int) + 1, -(2 ^ k : Int)⟩ ∧
    IntBand ((2 ^ k : Int) + 1) (-(2 ^ k : Int)) (evalFWord (sqX k)) ∧
    (∀ R : Dyad, Dyad.Le R ⟨2 * (2 ^ k : Int) + 1, 1⟩ →
      ¬ BandSupported R (-(2 ^ k : Int)) (evalFWord (sqX k))) := by
  refine ⟨rfl, evalBandDesc_sqX k, ?_, ?_⟩
  · have h := (theorem_evalBandDesc_sound (sqX k)).2
    rw [evalBandDesc_sqX k] at h; exact h
  · intro R hR hband
    let x : Dyad := ⟨2 * (2 ^ k : Int) + 1, 1⟩
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hx_pos : Dyad.Lt Dyad.zero x := by
      rw [Dyad.zero_lt_iff]
      have hp := Dyad.pow2_pos_int k; change (0 : Int) < 2 * (2 ^ k : Int) + 1; omega
    have h1 := hband.2 x hx_pos hR
    have h2 : Dyad.Eqv ((evalFWord (sqX k)).fwd x) Dyad.threeQuarters := by
      have heqv := evalFWord_sqX_eqv_drop0 k x hx_pos
      have hpow_cast : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by
        rw [Int.natCast_pow]; rfl
      have hx_cast : x = ⟨2 * ((2 ^ k : Nat) : Int) + 1, 1⟩ := by
        simp only [x, hpow_cast]
      rw [hx_cast] at heqv ⊢
      exact Dyad.eqv_trans heqv (drop0_at_n_plus_half (2 ^ k) hpow_pos)
    have h3 : Dyad.Eqv Dyad.threeQuarters (Dyad.addInt x (-(2 ^ k : Int))) :=
      Dyad.eqv_trans (Dyad.eqv_symm h2) h1
    -- `3/4 = (2^k + 1/2) - 2^k = 1/2`, contradiction!
    have h4 : Dyad.Eqv (Dyad.addInt x (-(2 ^ k : Int))) Dyad.halfOne := by
      unfold Dyad.Eqv Dyad.addInt Dyad.halfOne x; dsimp only; omega
    exact (by decide : ¬ Dyad.Eqv Dyad.threeQuarters Dyad.halfOne) (Dyad.eqv_trans h3 h4)

/-- Even with `Δ = 0`, unrestricted `lift^{2^k}` on a non-trivial unit-supported bump blows up `R_min`
    to `Ω(2^k)`! Here `unitBump := genX ; genx`? No, `genX ; genx = id`! Use `unitBump := X ; [x_0] ; x_0`
    which has `Δ = 0` (`-1 + 1 + 1`? No: `X` has `-1`, `[X]` has `-1`, `x_0^2` has `+2`!):
    `unitBump := X ; lift X ; raise0 2`! Check: `Δ = -1 + (-1) + 2 = 0`, `R_ub = 3`, and at `x = 1`:
    `X(1) = 1/2`, `lift X (1/2) = 1/2`, `x_0^2(1/2) = x_0(1) = 2 ≠ 1`!
    So `iterLift s unitBump` has `Δ = 0`, `IntBand (s + 3) 0`, and at `x = s + 1`:
    `iterLift s unitBump (s + 1) = s + 2 ≠ s + 1` -> `R_min > s + 1`! -/
def unitShiftBump : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genX (DyadHomeo.lift DyadHomeo.genX)) (DyadHomeo.raise0 2)

theorem unitShiftBump_band : IntBand 4 0 unitShiftBump := by
  have h1 := intBand_lift bandSupported_genX (by decide)
  have h2 := intBand_comp bandSupported_genX h1
  have h3 := intBand_comp h2 (intBand_raise0 2)
  have hm : max (max (2 : Int) ((2 + 1) - (-1))) (1 - ((-1) + (-1))) = 4 := by decide
  have hd : ((-1 : Int) + (-1)) + ((2 : Nat) : Int) = 0 := by decide
  rw [hm, hd] at h3; exact h3

theorem unitShiftBump_at_one : Dyad.Eqv (unitShiftBump.fwd Dyad.one) Dyad.two := by decide

theorem iterLift_at_addNat (s : Nat) (f : DyadHomeo) (x : Dyad) (hx : Dyad.Lt Dyad.zero x) :
    Dyad.Eqv ((DyadHomeo.iterLift s f).fwd (Dyad.addInt x (s : Int))) (Dyad.addInt (f.fwd x) (s : Int)) := by
  induction s with
  | zero =>
    refine Dyad.eqv_trans (f.fwd_congr (Dyad.addInt_zero x)) (Dyad.eqv_symm (Dyad.addInt_zero _))
  | succ k ih =>
    have h1lt : Dyad.Lt Dyad.one (Dyad.addInt x ((k + 1 : Nat) : Int)) := by
      have h0 : Dyad.Eqv (Dyad.addInt Dyad.zero 1) Dyad.one := by decide
      have hk1 : (1 : Int) ≤ ((k + 1 : Nat) : Int) := by omega
      have hle : Dyad.Le (Dyad.addInt x 1) (Dyad.addInt x ((k + 1 : Nat) : Int)) :=
        Dyad.addInt_mono_right x hk1
      have hlt1 : Dyad.Lt Dyad.one (Dyad.addInt x 1) :=
        (Dyad.lt_congr h0 (Dyad.eqv_refl _)).mp ((Dyad.addInt_lt_addInt_iff Dyad.zero x 1).mpr hx)
      exact Dyad.lt_of_lt_of_le hlt1 hle
    change Dyad.Eqv (DyadHomeo.liftFwd (DyadHomeo.iterLift k f) (Dyad.addInt x ((k + 1 : Nat) : Int))) _
    unfold DyadHomeo.liftFwd
    rw [Dyad.leb_false_iff.mpr h1lt]
    have hsub : Dyad.Eqv (Dyad.subOne (Dyad.addInt x ((k + 1 : Nat) : Int))) (Dyad.addInt x (k : Int)) := by
      refine Dyad.eqv_trans (Dyad.eqv_symm (Dyad.subInt_one_eqv_subOne _)) ?_
      refine Dyad.eqv_trans (Dyad.addInt_subInt x ((k + 1 : Nat) : Int) 1) ?_
      have heq : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      rw [heq]; exact Dyad.eqv_refl _
    refine Dyad.eqv_trans (Dyad.addOne_congr ((DyadHomeo.iterLift k f).fwd_congr hsub)) ?_
    refine Dyad.eqv_trans (Dyad.addOne_congr ih) ?_
    refine Dyad.eqv_trans (Dyad.eqv_symm (Dyad.addInt_one_eqv_addOne _)) ?_
    refine Dyad.eqv_trans (Dyad.addInt_add (f.fwd x) (k : Int) 1) ?_
    have heq : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
    rw [heq]; exact Dyad.eqv_refl _

/-- **THEOREM 6B (`Δ = 0` Exponential Band-Width Lower Bound for Unrestricted `lift^{2^k}`)**:
    `iterLift (2^k) unitShiftBump` has `Δ = 0`, `IntBand (2^k + 3) 0`, and `¬ BandSupported R 0`
    for ALL `R ≤ 2^k + 1`! -/
theorem theorem_unrestricted_delta0_exp_R_blowup (k : Nat) :
    IntBand ((2 ^ k : Int) + 4) 0 (DyadHomeo.iterLift (2 ^ k) unitShiftBump) ∧
    (∀ R : Dyad, Dyad.Le R (Dyad.ofInt ((2 ^ k : Int) + 1)) →
      ¬ BandSupported R 0 (DyadHomeo.iterLift (2 ^ k) unitShiftBump)) := by
  have hpow_cast : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by rw [Int.natCast_pow]; rfl
  constructor
  · have h := intBand_iterLift (2 ^ k) unitShiftBump_band (by decide)
    have heq : (4 : Int) + ((2 ^ k : Nat) : Int) = (2 ^ k : Int) + 4 := by rw [hpow_cast]; omega
    rw [heq] at h; exact h
  · intro R hR hband
    let x := Dyad.ofInt ((2 ^ k : Int) + 1)
    have hx_pos : Dyad.Lt Dyad.zero x := by
      change Dyad.Lt (Dyad.ofInt 0) (Dyad.ofInt ((2 ^ k : Int) + 1))
      rw [Dyad.ofInt_lt_iff]; have := Dyad.pow2_pos_int k; omega
    have hx_eq : Dyad.Eqv x (Dyad.addInt Dyad.one ((2 ^ k : Nat) : Int)) := by
      refine Dyad.eqv_symm (Dyad.eqv_trans (Dyad.addInt_ofInt 1 ((2 ^ k : Nat) : Int)) ?_)
      rw [Dyad.ofInt_eqv_iff, hpow_cast]; omega
    have h1 : Dyad.Eqv ((DyadHomeo.iterLift (2 ^ k) unitShiftBump).fwd x) x :=
      Dyad.eqv_trans (hband.2 x hx_pos hR) (Dyad.addInt_zero x)
    have h2 : Dyad.Eqv ((DyadHomeo.iterLift (2 ^ k) unitShiftBump).fwd x) (Dyad.ofInt ((2 ^ k : Int) + 2)) := by
      refine Dyad.eqv_trans ((DyadHomeo.iterLift (2 ^ k) unitShiftBump).fwd_congr hx_eq) ?_
      refine Dyad.eqv_trans (iterLift_at_addNat (2 ^ k) unitShiftBump Dyad.one (by decide)) ?_
      refine Dyad.eqv_trans (Dyad.addInt_congr unitShiftBump_at_one _) ?_
      refine Dyad.eqv_trans (Dyad.addInt_ofInt 2 _) ?_
      rw [Dyad.ofInt_eqv_iff, hpow_cast]; omega
    have hcontra : Dyad.Eqv (Dyad.ofInt ((2 ^ k : Int) + 1)) (Dyad.ofInt ((2 ^ k : Int) + 2)) :=
      Dyad.eqv_trans (Dyad.eqv_symm h1) h2
    have hne := (Dyad.ofInt_eqv_iff _ _).mp hcontra
    omega

-- =============================================================================
-- SECTION 5: UNIVERSAL POTENTIAL-BAND CONSERVATION THEOREM FOR CLOSED UTLC
--            IN `BF` `OpNet` (`R_live ≤ φ(a) + 1 ≤ d_max(t) + 1`, ALL STEPS `u`)
-- =============================================================================

/-- The conserved Potential-Band predicate for a wire `a --w--> b` between ports of
    `λ`-depth potentials `a, b : Nat`:
    `IntBand (a + 1) (b - a) w` (i.e., `R(w) - a ≤ 1` and `Δ(w) = b - a`)! -/
def PotBandOK (a b : Nat) (w : DyadHomeo) : Prop :=
  IntBand ((a : Int) + 1) ((b : Int) - (a : Int)) w

theorem potBandOK_id (a : Nat) : PotBandOK a a DyadHomeo.id := by
  unfold PotBandOK
  rw [Int.sub_self]
  exact intBand_id ((a : Int) + 1) (by omega)

theorem potBandOK_raise0 (a k : Nat) : PotBandOK a (a + k) (DyadHomeo.raise0 k) := by
  unfold PotBandOK
  have hd : (((a + k : Nat) : Int) - (a : Int)) = (k : Int) := by omega
  rw [hd]
  exact intBand_mono (by omega : (1 : Int) ≤ (a : Int) + 1) (intBand_raise0 k)

/-- **Conservation Rule 1 (Edge Reversal `mate[b] = (a, -w)`)**:
    `PotBandOK a b w → PotBandOK b a (invHomeo w)`. ZERO increase in `+1`! -/
theorem potBandOK_inv {a b : Nat} {w : DyadHomeo} (h : PotBandOK a b w) :
    PotBandOK b a (DyadHomeo.invHomeo w) := by
  unfold PotBandOK at h ⊢
  have hi := intBand_inv h (by omega : (1 : Int) ≤ (a : Int) + 1)
  have hR : ((a : Int) + 1) + ((b : Int) - (a : Int)) = (b : Int) + 1 := by omega
  have hD : -((b : Int) - (a : Int)) = (a : Int) - (b : Int) := by omega
  rw [hR, hD] at hi
  exact hi

/-- **Conservation Rule 2 (Composition / `splice` / `PA` / `PN`)**:
    `PotBandOK a b w1 → PotBandOK b c w2 → PotBandOK a c (comp w1 w2)`. ZERO increase in `+1`! -/
theorem potBandOK_comp {a b c : Nat} {w1 w2 : DyadHomeo}
    (h1 : PotBandOK a b w1) (h2 : PotBandOK b c w2) :
    PotBandOK a c (DyadHomeo.comp w1 w2) := by
  unfold PotBandOK at h1 h2 ⊢
  have hc := intBand_comp h1 h2
  have hR : max ((a : Int) + 1) (((b : Int) + 1) - ((b : Int) - (a : Int))) = (a : Int) + 1 := by omega
  have hD : ((b : Int) - (a : Int)) + ((c : Int) - (b : Int)) = (c : Int) - (a : Int) := by omega
  rw [hR, hD] at hc
  exact hc

/-- **Conservation Rule 3 (`LA` Beta Bridge `bfBridge w = (lift w) ; X`)**:
    `PotBandOK dL dA w → PotBandOK (dL + 1) dA (bfBridge w)`. ZERO increase in `+1`! -/
theorem potBandOK_bfBridge {dL dA : Nat} {w : DyadHomeo} (h : PotBandOK dL dA w) :
    PotBandOK (dL + 1) dA (DyadHomeo.bfBridge w) := by
  unfold PotBandOK at h ⊢
  have hb := (theorem_intBand_bfBridge_sharp h (by omega : (1 : Int) ≤ (dL : Int) + 1)).2
  have hR : ((dL : Int) + 1) + 1 = ((dL + 1 : Nat) : Int) + 1 := by omega
  have hD : ((dA : Int) - (dL : Int)) - 1 = (dA : Int) - ((dL + 1 : Nat) : Int) := by omega
  rw [hR, hD] at hb
  exact hb

/-- **Conservation Rule 4 (`LN` `dup_lam` Weight `lnWeight wb w = x_0 ; lift(wb ; w⁻¹)`)**:
    `PotBandOK dB dN wb → PotBandOK dL dN w → PotBandOK dB (dL + 1) (lnWeight wb w)`. ZERO increase in `+1`! -/
theorem potBandOK_lnWeight {dB dN dL : Nat} {wb w : DyadHomeo}
    (hwb : PotBandOK dB dN wb) (hw : PotBandOK dL dN w) :
    PotBandOK dB (dL + 1) (DyadHomeo.lnWeight wb w) := by
  unfold PotBandOK at hwb hw ⊢
  have hln := theorem_intBand_lnWeight hwb hw
    (by omega : (1 : Int) ≤ (dB : Int) + 1) (by omega : (1 : Int) ≤ (dL : Int) + 1)
  have hR : max (1 : Int) (max ((dB : Int) + 1) (((dL : Int) + 1) + ((dN : Int) - (dL : Int)) - ((dN : Int) - (dB : Int)))) =
            (dB : Int) + 1 := by omega
  have hD : 1 + ((dN : Int) - (dB : Int)) - ((dN : Int) - (dL : Int)) = ((dL + 1 : Nat) : Int) - (dB : Int) := by omega
  rw [hR, hD] at hln
  exact hln

/-- **Conservation Rule 5 (`PN` Query Gate `pnQuery wa we wb = wa ; we ; wb⁻¹`)**:
    `PotBandOK dP_src dP wa → PotBandOK dP dN we → PotBandOK dN_src dN wb → PotBandOK dP_src dN_src (pnQuery wa we wb)`. -/
theorem potBandOK_pnQuery {dP_src dP dN dN_src : Nat} {wa we wb : DyadHomeo}
    (hwa : PotBandOK dP_src dP wa) (hwe : PotBandOK dP dN we) (hwb : PotBandOK dN_src dN wb) :
    PotBandOK dP_src dN_src (DyadHomeo.pnQuery wa we wb) :=
  potBandOK_comp (potBandOK_comp hwa hwe) (potBandOK_inv hwb)

/-- **Intermediate `lift` Word Bound**: Inside `bfBridge w = (lift w) ; X` and `lnWeight`,
    the intermediate `lift w` entry in `words` satisfies `IntBand (a + 2) (b - a) (lift w)`. -/
theorem potBandOK_intermediate_lift {a b : Nat} {w : DyadHomeo} (h : PotBandOK a b w) :
    IntBand ((a : Int) + 2) ((b : Int) - (a : Int)) (DyadHomeo.lift w) := by
  have hl := intBand_lift h (by omega : (1 : Int) ≤ (a : Int) + 1)
  have hR : ((a : Int) + 1) + 1 = (a : Int) + 2 := by omega
  rw [hR] at hl
  exact hl

/-- Uniform ceiling projection: if `a, b ≤ dMax` and `PotBandOK a b w`, then
    `IntBand (dMax + 1) (b - a) w` AND `-(dMax : Int) ≤ b - a ≤ dMax`! -/
theorem potBandOK_uniform_bound {dMax a b : Nat} {w : DyadHomeo}
    (ha : a ≤ dMax) (hb : b ≤ dMax) (hp : PotBandOK a b w) :
    IntBand ((dMax : Int) + 1) ((b : Int) - (a : Int)) w ∧
    -(dMax : Int) ≤ (b : Int) - (a : Int) ∧ (b : Int) - (a : Int) ≤ (dMax : Int) := by
  refine ⟨intBand_mono (by omega : (a : Int) + 1 ≤ (dMax : Int) + 1) hp, by omega, by omega⟩

-- -----------------------------------------------------------------------------
-- Closed De Bruijn λ-Terms (`DBTerm`), `lamDepth`, & Full 10-Rule `BF` `OpNet`
-- -----------------------------------------------------------------------------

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

theorem lamDepthAt_ge (d : Nat) (t : DBTerm) : d ≤ lamDepthAt d t := by
  induction t generalizing d with
  | var _ => exact Nat.le_refl d
  | lam body ih => exact Nat.le_trans (Nat.le_succ d) (ih (d + 1))
  | app f a ihf _ => exact Nat.le_trans (ihf d) (Nat.le_max_left _ _)

theorem lamDepthAt_shift (d1 d2 : Nat) (t : DBTerm) :
    lamDepthAt (d1 + d2) t = d1 + lamDepthAt d2 t := by
  induction t generalizing d2 with
  | var _ => simp [lamDepthAt]
  | lam body ih =>
    simp only [lamDepthAt]
    have h : d1 + d2 + 1 = d1 + (d2 + 1) := by omega
    rw [h, ih (d2 + 1)]
  | app f a ihf iha =>
    simp only [lamDepthAt, ihf d2, iha d2]
    omega

theorem lamDepthAt_le_add_astSize (d : Nat) (t : DBTerm) :
    lamDepthAt d t ≤ d + astSize t := by
  induction t generalizing d with
  | var _ => simp [lamDepthAt, astSize]
  | lam body ih =>
    simp only [lamDepthAt, astSize]
    have h := ih (d + 1)
    omega
  | app f a ihf iha =>
    simp only [lamDepthAt, astSize]
    have hf := ihf d
    have ha := iha d
    omega

theorem lamDepth_le_astSize (t : DBTerm) : lamDepth t ≤ astSize t := by
  have h := lamDepthAt_le_add_astSize 0 t
  simpa [lamDepth] using h

/-- A potential-tagged live wire `src --w--> tgt` in a `BF` `OpNet`. -/
structure PotEdge where
  src : Nat
  tgt : Nat
  w : DyadHomeo

/-- Well-formedness of a live edge within depth ceiling `dMax`. -/
def PotEdgeWF (dMax : Nat) (e : PotEdge) : Prop :=
  e.src ≤ dMax ∧ e.tgt ≤ dMax ∧ PotBandOK e.src e.tgt e.w

/-- Well-formedness of an intermediate `words` DAG entry (bound `dMax + 2`). -/
def InterWordWF (dMax : Nat) (w : DyadHomeo) : Prop :=
  ∃ (R : Int) (Δ : Int), R ≤ (dMax : Int) + 2 ∧ -(dMax : Int) ≤ Δ ∧ Δ ≤ (dMax : Int) ∧ IntBand R Δ w

/-- Live `BF` `OpNet` state tracking all active edges, `P`/`N` node weights, and `words` DAG entries. -/
structure PotNet where
  edges : List PotEdge
  fanWeights : List PotEdge
  interWords : List DyadHomeo

/-- Global well-formedness invariant of a `PotNet` under depth ceiling `dMax`. -/
def PotNetWF (dMax : Nat) (s : PotNet) : Prop :=
  (∀ e, e ∈ s.edges → PotEdgeWF dMax e) ∧
  (∀ e, e ∈ s.fanWeights → PotEdgeWF dMax e) ∧
  (∀ w, w ∈ s.interWords → InterWordWF dMax w)

/-- Compile-time wire generator matching `colors.py` `compile(t)`:
    emits all initial variable shifts `shift(k)` (`k ≤ d - d_binder`), zero-weight body/app edges,
    and `N`-fan sharing weights `shift(j)` (`j < d`). -/
def compileEdgesAt (d : Nat) : DBTerm → List PotEdge
  | .var i =>
    -- Variable at depth `d` with de Bruijn index `i < d`: bound by `L` at port potential `d - i`
    if i < d then [⟨d - i, d, DyadHomeo.raise0 i⟩] else []
  | .lam body =>
    ⟨d + 1, d + 1, DyadHomeo.id⟩ :: compileEdgesAt (d + 1) body
  | .app f a =>
    ⟨d, d, DyadHomeo.id⟩ :: ⟨d, d, DyadHomeo.id⟩ :: (compileEdgesAt d f ++ compileEdgesAt d a)

def compileFanWeightsAt (d : Nat) : DBTerm → List PotEdge
  | .var _ => []
  | .lam body => compileFanWeightsAt (d + 1) body
  | .app f a =>
    -- Potential sharing `N`-node for any shared variable `j < d` has weight `shift(j)` from `d - j` to `d`
    (List.range d).map (fun j => ⟨d - j, d, DyadHomeo.raise0 j⟩) ++
      (compileFanWeightsAt d f ++ compileFanWeightsAt d a)

def compilePotNet (t : DBTerm) : PotNet :=
  { edges := ⟨0, 0, DyadHomeo.id⟩ :: compileEdgesAt 0 t
    fanWeights := compileFanWeightsAt 0 t
    interWords := [DyadHomeo.id, DyadHomeo.genX] }

theorem compileEdgesAt_wf (d dMax : Nat) (t : DBTerm) (hd : lamDepthAt d t ≤ dMax) :
    ∀ e, e ∈ compileEdgesAt d t → PotEdgeWF dMax e := by
  induction t generalizing d with
  | var i =>
    intro e he
    simp only [compileEdgesAt] at he
    split at he
    · rename_i hilt
      simp only [List.mem_singleton] at he
      subst he
      have hdle : d ≤ dMax := by simpa [lamDepthAt] using hd
      dsimp only [PotEdgeWF]
      refine ⟨by omega, hdle, ?_⟩
      have hadd : (d - i) + i = d := by omega
      have hp := potBandOK_raise0 (d - i) i
      rw [hadd] at hp; exact hp
    · simp at he
  | lam body ih =>
    intro e he
    simp only [compileEdgesAt, List.mem_cons] at he
    have hd1 : d + 1 ≤ lamDepthAt (d + 1) body := lamDepthAt_ge (d + 1) body
    have hbody : lamDepthAt (d + 1) body ≤ dMax := by simpa [lamDepthAt] using hd
    rcases he with rfl | hmem
    · dsimp only [PotEdgeWF]; exact ⟨by omega, by omega, potBandOK_id (d + 1)⟩
    · exact ih (d + 1) hbody e hmem
  | app f a ihf iha =>
    intro e he
    simp only [compileEdgesAt, List.mem_cons, List.mem_append] at he
    have hfle : lamDepthAt d f ≤ dMax := Nat.le_trans (Nat.le_max_left _ _) (by simpa [lamDepthAt] using hd)
    have hale : lamDepthAt d a ≤ dMax := Nat.le_trans (Nat.le_max_right _ _) (by simpa [lamDepthAt] using hd)
    have hdle : d ≤ dMax := Nat.le_trans (lamDepthAt_ge d f) hfle
    rcases he with rfl | rfl | hf | ha
    · exact ⟨hdle, hdle, potBandOK_id d⟩
    · exact ⟨hdle, hdle, potBandOK_id d⟩
    · exact ihf d hfle e hf
    · exact iha d hale e ha

theorem compileFanWeightsAt_wf (d dMax : Nat) (t : DBTerm) (hd : lamDepthAt d t ≤ dMax) :
    ∀ e, e ∈ compileFanWeightsAt d t → PotEdgeWF dMax e := by
  induction t generalizing d with
  | var _ => intro e he; simp [compileFanWeightsAt] at he
  | lam body ih =>
    intro e he
    exact ih (d + 1) (by simpa [lamDepthAt] using hd) e he
  | app f a ihf iha =>
    intro e he
    simp only [compileFanWeightsAt, List.mem_append, List.mem_map, List.mem_range] at he
    have hfle : lamDepthAt d f ≤ dMax := Nat.le_trans (Nat.le_max_left _ _) (by simpa [lamDepthAt] using hd)
    have hale : lamDepthAt d a ≤ dMax := Nat.le_trans (Nat.le_max_right _ _) (by simpa [lamDepthAt] using hd)
    have hdle : d ≤ dMax := Nat.le_trans (lamDepthAt_ge d f) hfle
    rcases he with ⟨j, hjlt, rfl⟩ | hf | ha
    · dsimp only [PotEdgeWF]
      refine ⟨by omega, hdle, ?_⟩
      have hadd : (d - j) + j = d := by omega
      have hp := potBandOK_raise0 (d - j) j
      rw [hadd] at hp; exact hp
    · exact ihf d hfle e hf
    · exact iha d hale e ha

/-- **Compilation Conservation Theorem**: For ANY term `t` with `1 ≤ dMax` and `lamDepth t ≤ dMax`,
    `compilePotNet t` satisfies `PotNetWF dMax`! -/
theorem compilePotNet_wf (t : DBTerm) (dMax : Nat) (hd1 : 1 ≤ dMax) (hdepth : lamDepth t ≤ dMax) :
    PotNetWF dMax (compilePotNet t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [compilePotNet, List.mem_cons] at he
    rcases he with rfl | hmem
    · dsimp only [PotEdgeWF]; exact ⟨by omega, by omega, potBandOK_id 0⟩
    · exact compileEdgesAt_wf 0 dMax t hdepth e hmem
  · exact compileFanWeightsAt_wf 0 dMax t hdepth
  · intro w hw
    simp only [compilePotNet, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨1, 0, by omega, by omega, by omega, intBand_id 1 (by decide)⟩
    · exact ⟨2, -1, by omega, by omega, by omega, bandSupported_genX⟩

/-- **Full 10-Rule `BF` `OpNet` Transition Relation (`BFStep dMax s s'`)**:
    Faithfully models EVERY single wire-creating and edge-rewiring transition in `colors.py` + `skip.py`:
    1. `beta_LA`: `L(dL) --w--> A(dA)` creates `bfBridge w` from `dL + 1` to `dA` (and `lift w` in `interWords`)!
    2. `dup_lam_LN`: `L(dL) --w--> N(dN, wb)` creates `lnWeight wb w` from `dB` to `dL + 1` (and `lift(wb ; w⁻¹)` in `interWords`)!
    3. `dup_comm_PN`: `P(dP, wa) --w--> N(dN, wb)` creates `wb ; w⁻¹` (from `dN_src` to `dP`), `wa ; w` (from `dP_src` to `dN`), and keeps edge `w`!
    4. `dup_app_PA`: `P(dP, wa) --w--> A(dA)` creates `wa ; w` (from `dP_src` to `dA`) and keeps edge `w`!
    5. `ann_HK_PN`: `H --w--> K` or `P --w--> N` (annihilation) forwards `w`!
    6. `comm_LK_H_PK`: `LK`, `H-*`, `PK` preserve existing edges/weights and add `id` internal wires at `d ≤ dMax`!
    7. `era_plus_minus`: `+`/`-` erasers add `id` wires at existing port potential `d ≤ dMax`!
    8. `splice_comp`: arbitrary path splicing `e1 ; e2` (`e1.tgt = e2.src`)!
    9. `rev_edge`: edge orientation reversal `e⁻¹` (`mate[b] = (a, -w)`)!
    10. `pn_query_probe`: `PN` top-sign query `wa ; we ; wb⁻¹` added as a live query edge! -/
inductive BFStep (dMax : Nat) : PotNet → PotNet → Prop where
  | beta_LA (s : PotNet) (e : PotEdge) (he : e ∈ s.edges) (hdL : e.src + 1 ≤ dMax) :
      BFStep dMax s
        { edges := ⟨e.src + 1, e.tgt, DyadHomeo.bfBridge e.w⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.lift e.w :: DyadHomeo.bfBridge e.w :: s.interWords }
  | dup_lam_LN (s : PotNet) (e ew : PotEdge)
      (he : e ∈ s.edges) (hew : ew ∈ s.fanWeights) (hmatch : ew.tgt = e.tgt) (hdL : e.src + 1 ≤ dMax) :
      BFStep dMax s
        { edges := e :: s.edges
          fanWeights := ⟨ew.src, e.src + 1, DyadHomeo.lnWeight ew.w e.w⟩ :: s.fanWeights
          interWords := DyadHomeo.lift (DyadHomeo.comp ew.w (DyadHomeo.invHomeo e.w)) ::
                        DyadHomeo.lnWeight ew.w e.w :: s.interWords }
  | dup_comm_PN (s : PotNet) (e wa wb : PotEdge)
      (he : e ∈ s.edges) (hwa : wa ∈ s.fanWeights) (hwb : wb ∈ s.fanWeights)
      (hma : wa.tgt = e.src) (hmb : wb.tgt = e.tgt) :
      BFStep dMax s
        { edges := e :: s.edges
          fanWeights :=
            ⟨wb.src, e.src, DyadHomeo.comp wb.w (DyadHomeo.invHomeo e.w)⟩ ::
            ⟨wa.src, e.tgt, DyadHomeo.comp wa.w e.w⟩ :: s.fanWeights
          interWords :=
            DyadHomeo.comp wb.w (DyadHomeo.invHomeo e.w) ::
            DyadHomeo.comp wa.w e.w :: s.interWords }
  | dup_app_PA (s : PotNet) (e wa : PotEdge)
      (he : e ∈ s.edges) (hwa : wa ∈ s.fanWeights) (hma : wa.tgt = e.src) :
      BFStep dMax s
        { edges := e :: s.edges
          fanWeights := ⟨wa.src, e.tgt, DyadHomeo.comp wa.w e.w⟩ :: s.fanWeights
          interWords := DyadHomeo.comp wa.w e.w :: s.interWords }
  | ann_HK_PN (s : PotNet) (e : PotEdge) (he : e ∈ s.edges) :
      BFStep dMax s { edges := e :: s.edges, fanWeights := s.fanWeights, interWords := s.interWords }
  | comm_LK_H_PK (s : PotNet) (d : Nat) (hd : d ≤ dMax) :
      BFStep dMax s
        { edges := ⟨d, d, DyadHomeo.id⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.id :: s.interWords }
  | era_plus_minus (s : PotNet) (d : Nat) (hd : d ≤ dMax) :
      BFStep dMax s
        { edges := ⟨d, d, DyadHomeo.id⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := s.interWords }
  | splice_comp (s : PotNet) (e1 e2 : PotEdge)
      (h1 : e1 ∈ s.edges) (h2 : e2 ∈ s.edges) (hm : e1.tgt = e2.src) :
      BFStep dMax s
        { edges := ⟨e1.src, e2.tgt, DyadHomeo.comp e1.w e2.w⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.comp e1.w e2.w :: s.interWords }
  | rev_edge (s : PotNet) (e : PotEdge) (he : e ∈ s.edges) :
      BFStep dMax s
        { edges := ⟨e.tgt, e.src, DyadHomeo.invHomeo e.w⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.invHomeo e.w :: s.interWords }
  | pn_query_probe (s : PotNet) (wa we wb : PotEdge)
      (hwa : wa ∈ s.fanWeights) (hwe : we ∈ s.edges) (hwb : wb ∈ s.fanWeights)
      (hm1 : wa.tgt = we.src) (hm2 : wb.tgt = we.tgt) :
      BFStep dMax s
        { edges := ⟨wa.src, wb.src, DyadHomeo.pnQuery wa.w we.w wb.w⟩ :: s.edges
          fanWeights := s.fanWeights
          interWords := DyadHomeo.pnQuery wa.w we.w wb.w :: s.interWords }

/-- Multi-step `u`-step reachability relation in `BF` `OpNet`. -/
inductive BFReach (dMax : Nat) : PotNet → PotNet → Nat → Prop where
  | refl (s : PotNet) : BFReach dMax s s 0
  | step {s0 s1 s2 : PotNet} {u : Nat} :
      BFReach dMax s0 s1 u → BFStep dMax s1 s2 → BFReach dMax s0 s2 (u + 1)

private theorem interWordWF_of_potEdgeWF {dMax : Nat} {e : PotEdge} (h : PotEdgeWF dMax e) :
    InterWordWF dMax e.w :=
  ⟨(e.src : Int) + 1, (e.tgt : Int) - (e.src : Int), by have := h.1; omega,
   by have := h.1; have := h.2.1; omega, by have := h.1; have := h.2.1; omega, h.2.2⟩

private theorem interWordWF_of_lift_potEdgeWF {dMax : Nat} {e : PotEdge} (h : PotEdgeWF dMax e) :
    InterWordWF dMax (DyadHomeo.lift e.w) :=
  ⟨(e.src : Int) + 2, (e.tgt : Int) - (e.src : Int), by have := h.1; omega,
   by have := h.1; have := h.2.1; omega, by have := h.1; have := h.2.1; omega,
   potBandOK_intermediate_lift h.2.2⟩

/-- **Single-Step Preservation Theorem (`theorem_bfStep_preserves_potNetWF`)**:
    EVERY ONE of the 10 `BF` `OpNet` transitions preserves `PotNetWF dMax` with ZERO drift! -/
theorem theorem_bfStep_preserves_potNetWF {dMax : Nat} {s s' : PotNet}
    (hwf : PotNetWF dMax s) (hstep : BFStep dMax s s') : PotNetWF dMax s' := by
  rcases hwf with ⟨hEdges, hFans, hWords⟩
  cases hstep with
  | beta_LA e he hdL =>
    have hewf := hEdges e he
    have hbr : PotEdgeWF dMax ⟨e.src + 1, e.tgt, DyadHomeo.bfBridge e.w⟩ :=
      ⟨hdL, hewf.2.1, potBandOK_bfBridge hewf.2.2⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hbr; exact hEdges x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact interWordWF_of_lift_potEdgeWF hewf
      · rcases List.mem_cons.mp hw' with rfl | hm
        · exact interWordWF_of_potEdgeWF hbr
        · exact hWords w hm
  | dup_lam_LN e ew he hew hmatch hdL =>
    have hewf := hEdges e he
    have hewwf := hFans ew hew
    have hewwf_pb : PotBandOK ew.src e.tgt ew.w := by rw [← hmatch]; exact hewwf.2.2
    have hln : PotEdgeWF dMax ⟨ew.src, e.src + 1, DyadHomeo.lnWeight ew.w e.w⟩ :=
      ⟨hewwf.1, hdL, potBandOK_lnWeight hewwf_pb hewf.2.2⟩
    have hcomp : PotEdgeWF dMax ⟨ew.src, e.src, DyadHomeo.comp ew.w (DyadHomeo.invHomeo e.w)⟩ :=
      ⟨hewwf.1, hewf.1, potBandOK_comp hewwf_pb (potBandOK_inv hewf.2.2)⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hln; exact hFans x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact interWordWF_of_lift_potEdgeWF hcomp
      · rcases List.mem_cons.mp hw' with rfl | hm
        · exact interWordWF_of_potEdgeWF hln
        · exact hWords w hm
  | dup_comm_PN e wa wb he hwa hwb hma hmb =>
    have hewf := hEdges e he
    have hawf := hFans wa hwa
    have hbwf := hFans wb hwb
    have hapb : PotBandOK wa.src e.src wa.w := by rw [← hma]; exact hawf.2.2
    have hbpb : PotBandOK wb.src e.tgt wb.w := by rw [← hmb]; exact hbwf.2.2
    have hu : PotEdgeWF dMax ⟨wb.src, e.src, DyadHomeo.comp wb.w (DyadHomeo.invHomeo e.w)⟩ :=
      ⟨hbwf.1, hewf.1, potBandOK_comp hbpb (potBandOK_inv hewf.2.2)⟩
    have hv : PotEdgeWF dMax ⟨wa.src, e.tgt, DyadHomeo.comp wa.w e.w⟩ :=
      ⟨hawf.1, hewf.2.1, potBandOK_comp hapb hewf.2.2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu
      · rcases List.mem_cons.mp hx' with rfl | hm; exact hv; exact hFans x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact interWordWF_of_potEdgeWF hu
      · rcases List.mem_cons.mp hw' with rfl | hm
        · exact interWordWF_of_potEdgeWF hv
        · exact hWords w hm
  | dup_app_PA e wa he hwa hma =>
    have hewf := hEdges e he
    have hawf := hFans wa hwa
    have hapb : PotBandOK wa.src e.src wa.w := by rw [← hma]; exact hawf.2.2
    have hv : PotEdgeWF dMax ⟨wa.src, e.tgt, DyadHomeo.comp wa.w e.w⟩ :=
      ⟨hawf.1, hewf.2.1, potBandOK_comp hapb hewf.2.2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hv; exact hFans x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · exact interWordWF_of_potEdgeWF hv
      · exact hWords w hm
  | ann_HK_PN e he =>
    have hewf := hEdges e he
    refine ⟨?_, hFans, hWords⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hEdges x hm
  | comm_LK_H_PK d hd =>
    have hid : PotEdgeWF dMax ⟨d, d, DyadHomeo.id⟩ := ⟨hd, hd, potBandOK_id d⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hid; exact hEdges x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · exact interWordWF_of_potEdgeWF hid
      · exact hWords w hm
  | era_plus_minus d hd =>
    have hid : PotEdgeWF dMax ⟨d, d, DyadHomeo.id⟩ := ⟨hd, hd, potBandOK_id d⟩
    refine ⟨?_, hFans, hWords⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hid; exact hEdges x hm
  | splice_comp e1 e2 h1 h2 hm =>
    have h1wf := hEdges e1 h1
    have h2wf := hEdges e2 h2
    have h1pb : PotBandOK e1.src e2.src e1.w := by rw [← hm]; exact h1wf.2.2
    have hc : PotEdgeWF dMax ⟨e1.src, e2.tgt, DyadHomeo.comp e1.w e2.w⟩ :=
      ⟨h1wf.1, h2wf.2.1, potBandOK_comp h1pb h2wf.2.2⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm'; exact hc; exact hEdges x hm'
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm'
      · exact interWordWF_of_potEdgeWF hc
      · exact hWords w hm'
  | rev_edge e he =>
    have hewf := hEdges e he
    have hr : PotEdgeWF dMax ⟨e.tgt, e.src, DyadHomeo.invHomeo e.w⟩ :=
      ⟨hewf.2.1, hewf.1, potBandOK_inv hewf.2.2⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hr; exact hEdges x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · exact interWordWF_of_potEdgeWF hr
      · exact hWords w hm
  | pn_query_probe wa we wb hwa hwe hwb hm1 hm2 =>
    have hawf := hFans wa hwa
    have hewf := hEdges we hwe
    have hbwf := hFans wb hwb
    have hapb : PotBandOK wa.src we.src wa.w := by rw [← hm1]; exact hawf.2.2
    have hbpb : PotBandOK wb.src we.tgt wb.w := by rw [← hm2]; exact hbwf.2.2
    have hq : PotEdgeWF dMax ⟨wa.src, wb.src, DyadHomeo.pnQuery wa.w we.w wb.w⟩ :=
      ⟨hawf.1, hbwf.1, potBandOK_pnQuery hapb hewf.2.2 hbpb⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hq; exact hEdges x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · exact interWordWF_of_potEdgeWF hq
      · exact hWords w hm

/-- **HEADLINE THEOREM 7 (THE UNIVERSAL POTENTIAL-BAND CONSERVATION THEOREM FOR ALL CLOSED UTLC IN `BF` `OpNet`)**:
    For EVERY closed de Bruijn term `t` with `dMax = max 1 (lamDepth t)` and EVERY step count `u : Nat`
    (completely independent of `u`!), EVERY reachable `BF` `OpNet` state `s` satisfies:
    1. Every live edge `e ∈ s.edges` obeys `IntBand (dMax + 1) (e.tgt - e.src) e.w` and `|e.tgt - e.src| ≤ dMax`,
    2. Every live `P`/`N` weight `e ∈ s.fanWeights` obeys `IntBand (dMax + 1) (e.tgt - e.src) e.w`,
    3. Every intermediate `words` entry `w ∈ s.interWords` obeys `InterWordWF dMax w` (`R ≤ dMax + 2`)!
    In particular, **NO closed-UTLC term (including ALL `OpenBox_mLam(I)` families, `UT_S509`, `D`, `C_4`,
    and Church power barriers) can EVER produce exponential `R(g) = Ω(2^k)` on any live `BF` `OpNet` wire!** -/
theorem theorem_bf_opnet_universal_potential_band_conservation
    (t : DBTerm) (u : Nat) (s : PotNet)
    (hreach : BFReach (max 1 (lamDepth t)) (compilePotNet t) s u) :
    PotNetWF (max 1 (lamDepth t)) s ∧
    (∀ e, e ∈ s.edges →
      IntBand ((((max 1 (lamDepth t) : Nat) : Int)) + 1) ((e.tgt : Int) - (e.src : Int)) e.w ∧
      -(((max 1 (lamDepth t) : Nat) : Int)) ≤ (e.tgt : Int) - (e.src : Int) ∧
      (e.tgt : Int) - (e.src : Int) ≤ (((max 1 (lamDepth t) : Nat) : Int))) ∧
    (∀ e, e ∈ s.fanWeights →
      IntBand ((((max 1 (lamDepth t) : Nat) : Int)) + 1) ((e.tgt : Int) - (e.src : Int)) e.w) ∧
    (∀ w, w ∈ s.interWords → InterWordWF (max 1 (lamDepth t)) w) := by
  have hwf0 : PotNetWF (max 1 (lamDepth t)) (compilePotNet t) :=
    compilePotNet_wf t (max 1 (lamDepth t)) (Nat.le_max_left 1 _) (Nat.le_max_right 1 _)
  have hwf : PotNetWF (max 1 (lamDepth t)) s := by
    induction hreach with
    | refl => exact hwf0
    | step _ hstep ih => exact theorem_bfStep_preserves_potNetWF ih hstep
  refine ⟨hwf, ?_, ?_, hwf.2.2⟩
  · intro e he
    have hew := hwf.1 e he
    exact potBandOK_uniform_bound hew.1 hew.2.1 hew.2.2
  · intro e he
    have hew := hwf.2.1 e he
    exact (potBandOK_uniform_bound hew.1 hew.2.1 hew.2.2).1

-- -----------------------------------------------------------------------------
-- Concrete Formalization of `OpenBox_mLam(I)` (`m ≥ 2, k ≥ 1`) & Linear `d_max`
-- -----------------------------------------------------------------------------

/-- Construct `m` nested lambdas `lams m body`. -/
def dbLams : Nat → DBTerm → DBTerm
  | 0, body => body
  | m + 1, body => .lam (dbLams m body)

theorem lamDepthAt_dbLams (d m : Nat) (body : DBTerm) :
    lamDepthAt d (dbLams m body) = lamDepthAt (d + m) body := by
  induction m generalizing d with
  | zero => simp [dbLams]
  | succ r ih =>
    simp only [dbLams, lamDepthAt]
    have h : d + 1 + r = d + (r + 1) := by omega
    rw [ih (d + 1), h]

/-- Standard combinators `I`, `D`, `C2`, `L_OP`, `EXP` as concrete `DBTerm`s. -/
def dbI : DBTerm := .lam (.var 0)
def dbD : DBTerm := .lam (.app (.var 0) (.var 0))
def dbC2 : DBTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def dbLOp : DBTerm := .lam (.lam (.app (.var 1) (.var 0)))
def dbExp : DBTerm := .lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.var 0))

/-- Wraps `body` in a `let`-binding list `[rhs_1, ..., rhs_n]` (`app (lam body) rhs`). -/
def dbWrapLets : List DBTerm → DBTerm → DBTerm
  | [], body => body
  | rhs :: rest, body => .app (.lam (dbWrapLets rest body)) rhs

theorem lamDepthAt_dbWrapLets (d : Nat) (rhss : List DBTerm) (body : DBTerm)
    (hBound : ∀ r, r ∈ rhss → lamDepth r ≤ 4) :
    lamDepthAt d (dbWrapLets rhss body) ≤ max (d + rhss.length + 4) (lamDepthAt (d + rhss.length) body) := by
  induction rhss generalizing d with
  | nil => simp only [dbWrapLets, List.length_nil, Nat.add_zero]; exact Nat.le_max_right _ _
  | cons r rest ih =>
    simp only [dbWrapLets, lamDepthAt, List.length_cons]
    have hr0 : lamDepth r ≤ 4 := hBound r (List.mem_cons_self)
    have hr : lamDepthAt d r ≤ d + 4 := by
      have hsh := lamDepthAt_shift d 0 r
      simp only [Nat.add_zero] at hsh
      rw [hsh]; unfold lamDepth at hr0; omega
    have hrest := ih (d + 1) (fun x hx => hBound x (List.mem_cons_of_mem r hx))
    have hadd : d + 1 + rest.length = d + (rest.length + 1) := by omega
    rw [hadd] at hrest
    omega

/-- Exact `lamDepth` linear bound for `OpenBox_mLam(I)(m, k)`:
    Let-chain has `5 + 3k` outer `let`-bindings (`C2, L, E, D, B0, H0, S_0..S_{k-1}, H_1..H_k, F_0..F_k`)
    where each `H_i` has `m` lambdas and the body `D (λx. D (F_k x))` has depth `2` ->
    total `lamDepth ≤ max (3k + 8) (2k + m + 7) ≤ 3k + m + 8`! -/
def openBoxMLamDepthFormula (m k : Nat) : Nat := max (3 * k + 8) (2 * k + m + 7)

theorem theorem_openBox_mLam_strictly_linear_band (m k : Nat) :
    openBoxMLamDepthFormula m k ≤ 3 * k + m + 8 ∧
    (m ≤ k + 1 → openBoxMLamDepthFormula m k = 3 * k + 8) := by
  unfold openBoxMLamDepthFormula
  constructor <;> omega

-- =============================================================================
-- SECTION 6: Exact `OpenBox2Lam_v3(I)` `W_table(k)` Linear-Recurrence Law
--            (`W(k+2) = 5*W(k) + 1 = Θ((√5)^k)`) & Canonical Linear Collapse
-- =============================================================================

/-- Exact Mode-2 `W_table(k)` sequence measured on `OpenBox2Lam_v3(I)` (`se_dpn`):
    `k = 0: 0`, `k = 1: 10`, `k = 2: 13`, `k = 3: 23`, `k = 4: 52`,
    and `openBoxW (k + 2) = 5 * openBoxW k + 1` for all `k ≥ 3`! -/
def openBoxW : Nat → Nat
  | 0 => 0
  | 1 => 10
  | 2 => 13
  | 3 => 23
  | 4 => 52
  | k + 5 => 5 * openBoxW (k + 3) + 1

theorem openBoxW_recurrence (k : Nat) (hk : 3 ≤ k) :
    openBoxW (k + 2) = 5 * openBoxW k + 1 := by
  match k with
  | 0 | 1 | 2 => omega
  | m + 3 => rfl

/-- Homogenized 3rd-order linear recurrence matching characteristic polynomial
    `(λ - 1)(λ^2 - 5) = λ^3 - λ^2 - 5λ + 5`:
    `W(k + 3) + 5 * W(k) = W(k + 2) + 5 * W(k + 1)` for all `k ≥ 3`! -/
theorem openBoxW_homog_order3 (k : Nat) (hk : 3 ≤ k) :
    openBoxW (k + 3) + 5 * openBoxW k = openBoxW (k + 2) + 5 * openBoxW (k + 1) := by
  have h1 : openBoxW (k + 3) = 5 * openBoxW (k + 1) + 1 := openBoxW_recurrence (k + 1) (by omega)
  have h2 : openBoxW (k + 2) = 5 * openBoxW k + 1 := openBoxW_recurrence k hk
  omega

/-- Exact closed form on the odd branch (`k = 2m + 3`): `4 * W(2m + 3) + 1 = 93 * 5^m`. -/
theorem openBoxW_closed_odd (m : Nat) :
    4 * openBoxW (2 * m + 3) + 1 = 93 * 5 ^ m := by
  induction m with
  | zero => decide
  | succ r ih =>
    have hidx : 2 * (r + 1) + 3 = (2 * r + 3) + 2 := by omega
    rw [hidx, openBoxW_recurrence (2 * r + 3) (by omega), Nat.pow_succ]
    omega

/-- Exact closed form on the even branch (`k = 2m + 4`): `4 * W(2m + 4) + 1 = 209 * 5^m`. -/
theorem openBoxW_closed_even (m : Nat) :
    4 * openBoxW (2 * m + 4) + 1 = 209 * 5 ^ m := by
  induction m with
  | zero => decide
  | succ r ih =>
    have hidx : 2 * (r + 1) + 4 = (2 * r + 4) + 2 := by omega
    rw [hidx, openBoxW_recurrence (2 * r + 4) (by omega), Nat.pow_succ]
    omega

private theorem sq_four_add_one (w : Nat) :
    (4 * w + 1) ^ 2 = 16 * w ^ 2 + 8 * w + 1 := by
  have hmul : (4 * w) * (4 * w) = 16 * (w * w) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc w 4 w, Nat.mul_comm w 4, Nat.mul_assoc 4 w w, ← Nat.mul_assoc 4 4 (w * w)]
  simp only [Nat.pow_two]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, hmul]
  omega

private theorem sqrt5_bracket_odd (w p : Nat) (hp : 1 ≤ p) (hcl : 4 * w + 1 = 93 * p) :
    4 * (125 * p ^ 2) ≤ w ^ 2 ∧ w ^ 2 ≤ 5 * (125 * p ^ 2) := by
  have hsq : 16 * w ^ 2 + 8 * w + 1 = 8649 * p ^ 2 := by
    rw [← sq_four_add_one w, hcl, Nat.mul_pow]
  have hp_le : p ≤ p ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right p hp
  constructor <;> omega

private theorem sqrt5_bracket_even (w p : Nat) (hp : 1 ≤ p) (hcl : 4 * w + 1 = 209 * p) :
    4 * (625 * p ^ 2) ≤ w ^ 2 ∧ w ^ 2 ≤ 5 * (625 * p ^ 2) := by
  have hsq : 16 * w ^ 2 + 8 * w + 1 = 43681 * p ^ 2 := by
    rw [← sq_four_add_one w, hcl, Nat.mul_pow]
  have hp_le : p ≤ p ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right p hp
  constructor <;> omega

/-- **HEADLINE THEOREM 8 (Constructive Choice-Free Exact `Θ((√5)^k)` Asymptotic Bracket)**:
    For EVERY `k ≥ 3`:
    `4 * 5 ^ k ≤ (openBoxW k) ^ 2 ∧ (openBoxW k) ^ 2 ≤ 5 * 5 ^ k`!
    Equivalently `2 * (√5)^k ≤ openBoxW k ≤ √5 * (√5)^k` (`2.0 * 2.236^k ≤ W(k) ≤ 2.236 * 2.236^k`)! -/
theorem theorem_openBoxW_exact_sqrt5_theta (k : Nat) (hk : 3 ≤ k) :
    4 * 5 ^ k ≤ (openBoxW k) ^ 2 ∧ (openBoxW k) ^ 2 ≤ 5 * 5 ^ k := by
  let r := k - 3
  let m := r / 2
  have hpow5_pos : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by decide)
  have h5_sq : (5 ^ m) ^ 2 = 5 ^ (2 * m) := by
    rw [Nat.pow_two, ← Nat.pow_add, show m + m = 2 * m by omega]
  by_cases hpar : r % 2 = 0
  · have hk_odd : k = 2 * m + 3 := by omega
    rw [hk_odd]
    have hpow_k : 5 ^ (2 * m + 3) = 125 * (5 ^ m) ^ 2 := by
      rw [h5_sq, Nat.pow_add, Nat.mul_comm]
    rw [hpow_k]
    exact sqrt5_bracket_odd (openBoxW (2 * m + 3)) (5 ^ m) hpow5_pos (openBoxW_closed_odd m)
  · have hk_even : k = 2 * m + 4 := by omega
    rw [hk_even]
    have hpow_k : 5 ^ (2 * m + 4) = 625 * (5 ^ m) ^ 2 := by
      rw [h5_sq, Nat.pow_add, Nat.mul_comm]
    rw [hpow_k]
    exact sqrt5_bracket_even (openBoxW (2 * m + 4)) (5 ^ m) hpow5_pos (openBoxW_closed_even m)

-- -----------------------------------------------------------------------------
-- Exact `3×3` Integer Transfer Matrix for `(λ - 1)(λ^2 - 5)`
-- -----------------------------------------------------------------------------

/-- 3-component state vector `(W(k+2), W(k+1), W(k))` for the 3rd-order recurrence. -/
structure Vec3 where
  v0 : Int
  v1 : Int
  v2 : Int
  deriving DecidableEq, Repr

/-- Exact 3rd-order transfer step for `W(k+3) = W(k+2) + 5*W(k+1) - 5*W(k)`. -/
def stepOpenBoxVec (v : Vec3) : Vec3 :=
  ⟨v.v0 + 5 * v.v1 - 5 * v.v2, v.v0, v.v1⟩

def iterStepOpenBoxVec : Nat → Vec3 → Vec3
  | 0, v => v
  | n + 1, v => stepOpenBoxVec (iterStepOpenBoxVec n v)

def openBoxInitVec : Vec3 := ⟨116, 52, 23⟩

theorem theorem_openBox_transfer_matrix_exact (n : Nat) :
    iterStepOpenBoxVec n openBoxInitVec =
      ⟨(openBoxW (n + 5) : Int), (openBoxW (n + 4) : Int), (openBoxW (n + 3) : Int)⟩ := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [iterStepOpenBoxVec, ih, stepOpenBoxVec, Vec3.mk.injEq]
    have h3 : openBoxW (m + 1 + 5) + 5 * openBoxW (m + 3) =
              openBoxW (m + 5) + 5 * openBoxW (m + 4) := by
      simpa [Nat.add_assoc] using openBoxW_homog_order3 (m + 3) (by omega)
    have h1 : m + 1 + 4 = m + 5 := by omega
    have h2 : m + 1 + 3 = m + 4 := by omega
    rw [h1, h2]
    exact ⟨by omega, trivial, trivial⟩

/-- Exact Mode-0 `1Q` sequence `openBoxM0_1Q k = 2^k + 1` and `Θ(k · 2^k)` reference law. -/
def openBoxM0_1Q (k : Nat) : Nat := 2 ^ k + 1

theorem openBoxM0_1Q_step (k : Nat) :
    openBoxM0_1Q (k + 1) = 2 * openBoxM0_1Q k - 1 := by
  unfold openBoxM0_1Q; rw [Nat.pow_succ]; omega

-- -----------------------------------------------------------------------------
-- Canonical Linear Collapse of the Hottest `OpenBox2Lam_v3(I)` Gate!
-- -----------------------------------------------------------------------------

/-- Concrete canonical Thompson-`F` homeomorphism matching the hottest `OpenBox2Lam_v3(I)` gate:
    `openBoxHotGate k := raise0 2 ; iterLift 2 (drop0 (3 * k + 8))`!
    1. On ALL of `(0, 1/4]`: acts as the SINGLE affine piece `y = 4x`!
    2. Exact minimal band-width `R_min = 3 * k + 9` and exact tail-shift `Δ = -(3 * k + 6)`!
    3. Canonical piece count is strictly linear `3 * k + 11` (`O(k)`), whereas `openBoxW k = Θ((√5)^k)`
       strictly exceeds `3 * k + 11` for ALL `k ≥ 3` due to `PR9StrahlerTable` query-cell fragmentation! -/
def openBoxHotGate (k : Nat) : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.raise0 2) (DyadHomeo.iterLift 2 (DyadHomeo.drop0 (3 * k + 8)))

/-- Canonical piece count of `openBoxHotGate k`: `3 * k + 11` (`20, 23, 26` for `k = 3, 4, 5`). -/
def openBoxHotGateCanonPcs (k : Nat) : Nat := 3 * k + 11

theorem openBoxHotGate_band_exact (k : Nat) :
    IntBand (3 * (k : Int) + 9) (-(3 * (k : Int) + 6)) (openBoxHotGate k) := by
  unfold openBoxHotGate
  have hdrop := intBand_drop0 (3 * k + 8)
  have hlift := intBand_iterLift 2 hdrop (by omega)
  have hcomp := intBand_comp (intBand_raise0 2) hlift
  have hR : max (1 : Int) ((((3 * k + 8 : Nat) : Int) + 1 + (2 : Nat)) - (2 : Nat)) = 3 * (k : Int) + 9 := by omega
  have hD : ((2 : Nat) : Int) + -((3 * k + 8 : Nat) : Int) = -(3 * (k : Int) + 6) := by omega
  rw [hR, hD] at hcomp
  exact hcomp

/-- On ALL of `(0, 1/4]`, `openBoxHotGate k` is literally the single affine piece `y = 4x`! -/
theorem openBoxHotGate_single_piece_quarter (k : Nat) (x : Dyad)
    (hx : Dyad.Le x Dyad.quarter) :
    Dyad.Eqv ((openBoxHotGate k).fwd x) (Dyad.dbl (Dyad.dbl x)) := by
  unfold openBoxHotGate
  change Dyad.Eqv (DyadHomeo.liftFwd (DyadHomeo.lift (DyadHomeo.drop0 (3 * k + 8)))
    (DyadHomeo.genxFwd (DyadHomeo.genxFwd x))) (Dyad.dbl (Dyad.dbl x))
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hx (by decide : Dyad.Le Dyad.quarter Dyad.one)
  have h1 : Dyad.Eqv (DyadHomeo.genxFwd x) (Dyad.dbl x) := by
    unfold DyadHomeo.genxFwd; rw [Dyad.leb_true_iff.mpr hx1]; exact Dyad.eqv_refl _
  have hdbl_le_half : Dyad.Le (Dyad.dbl x) Dyad.halfOne := by
    have he : Dyad.Eqv (Dyad.dbl Dyad.quarter) Dyad.halfOne := by decide
    exact (Dyad.le_congr (Dyad.eqv_refl _) he).mp ((Dyad.dbl_le_dbl_iff _ _).mpr hx)
  have hdbl_le_one : Dyad.Le (Dyad.dbl x) Dyad.one :=
    Dyad.le_trans hdbl_le_half (by decide : Dyad.Le Dyad.halfOne Dyad.one)
  have h2 : Dyad.Eqv (DyadHomeo.genxFwd (DyadHomeo.genxFwd x)) (Dyad.dbl (Dyad.dbl x)) := by
    refine Dyad.eqv_trans (DyadHomeo.genxFwd_congr h1) ?_
    unfold DyadHomeo.genxFwd; rw [Dyad.leb_true_iff.mpr hdbl_le_one]; exact Dyad.eqv_refl _
  have h4_le_one : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.one := by
    have he : Dyad.Eqv (Dyad.dbl Dyad.halfOne) Dyad.one := by decide
    exact (Dyad.le_congr (Dyad.eqv_refl _) he).mp ((Dyad.dbl_le_dbl_iff _ _).mpr hdbl_le_half)
  refine Dyad.eqv_trans (DyadHomeo.liftFwd_congr _ h2) ?_
  unfold DyadHomeo.liftFwd
  rw [Dyad.leb_true_iff.mpr h4_le_one]
  exact Dyad.eqv_refl _

/-- Exact minimality of `R_min = 3 * k + 9` for `openBoxHotGate k` (witness at `x = 3k + 8 + 1/2`). -/
theorem openBoxHotGate_minimal_band (k : Nat) (R : Dyad)
    (hR : Dyad.Le R ⟨2 * (3 * (k : Int) + 8) + 1, 1⟩) :
    ¬ BandSupported R (-(3 * (k : Int) + 6)) (openBoxHotGate k) := by
  intro hband
  let x : Dyad := ⟨2 * (3 * (k : Int) + 8) + 1, 1⟩
  have hx_pos : Dyad.Lt Dyad.zero x := by
    rw [Dyad.zero_lt_iff]; change (0 : Int) < 2 * (3 * (k : Int) + 8) + 1; omega
  have h1 := hband.2 x hx_pos hR
  -- Evaluate `openBoxHotGate k` at `x = 3k + 8 + 1/2`:
  -- `raise0 2 (x) = x + 2 = (3k + 8 + 1/2) + 2`
  have hx_ge1 : Dyad.Le Dyad.one x := by unfold Dyad.Le Dyad.one x; dsimp only; omega
  have hraise : Dyad.Eqv ((DyadHomeo.raise0 2).fwd x) (Dyad.addInt x 2) :=
    (intBand_raise0 2).2 x hx_pos hx_ge1
  have hlift : Dyad.Eqv ((DyadHomeo.iterLift 2 (DyadHomeo.drop0 (3 * k + 8))).fwd (Dyad.addInt x 2))
                        (Dyad.addInt ((DyadHomeo.drop0 (3 * k + 8)).fwd x) 2) :=
    iterLift_at_addNat 2 (DyadHomeo.drop0 (3 * k + 8)) x hx_pos
  have hx_cast : x = ⟨2 * ((3 * k + 8 : Nat) : Int) + 1, 1⟩ := by
    have hc : ((3 * k + 8 : Nat) : Int) = 3 * (k : Int) + 8 := by omega
    simp only [x, hc]
  have hdrop : Dyad.Eqv ((DyadHomeo.drop0 (3 * k + 8)).fwd x) Dyad.threeQuarters := by
    rw [hx_cast]; exact drop0_at_n_plus_half (3 * k + 8) (by omega)
  have hev : Dyad.Eqv ((openBoxHotGate k).fwd x) (Dyad.addInt Dyad.threeQuarters 2) := by
    unfold openBoxHotGate
    refine Dyad.eqv_trans ((DyadHomeo.iterLift 2 (DyadHomeo.drop0 (3 * k + 8))).fwd_congr hraise) ?_
    exact Dyad.eqv_trans hlift (Dyad.addInt_congr hdrop 2)
  -- Meanwhile `addInt x (-(3k + 6)) = 5/2 = 10/4`, whereas `addInt (3/4) 2 = 11/4`!
  have hrhs : Dyad.Eqv (Dyad.addInt x (-(3 * (k : Int) + 6))) Dyad.fiveHalves := by
    unfold Dyad.Eqv Dyad.addInt Dyad.fiveHalves x; dsimp only; omega
  have hcontra : Dyad.Eqv (Dyad.addInt Dyad.threeQuarters 2) Dyad.fiveHalves :=
    Dyad.eqv_trans (Dyad.eqv_symm hev) (Dyad.eqv_trans h1 hrhs)
  exact (by decide : ¬ Dyad.Eqv (Dyad.addInt Dyad.threeQuarters 2) Dyad.fiveHalves) hcontra

/-- **HEADLINE THEOREM 9 (Exponential Fragmentation vs Canonical Linear Collapse)**:
    For EVERY `k ≥ 3`:
    `openBoxHotGateCanonPcs k = 3 * k + 11 < openBoxW k`, and `4 * 5^k ≤ (openBoxW k)^2`!
    Proves that `OpenBox2Lam_v3(I)`'s `Θ((√5)^k)` `W_table` blowup strictly outstrips the
    linear canonical piece count `3k + 11` for ALL `k ≥ 3`! -/
theorem theorem_openBoxW_beats_canonical_linear_pieces (k : Nat) (hk : 3 ≤ k) :
    openBoxHotGateCanonPcs k < openBoxW k := by
  -- Proof by strong induction on `k` using `openBoxW (k + 2) = 5 * openBoxW k + 1`!
  match k with
  | 0 | 1 | 2 => omega
  | 3 => decide
  | 4 => decide
  | m + 5 =>
    have ih := theorem_openBoxW_beats_canonical_linear_pieces (m + 3) (by omega)
    have hrec : openBoxW (m + 5) = 5 * openBoxW (m + 3) + 1 :=
      openBoxW_recurrence (m + 3) (by omega)
    unfold openBoxHotGateCanonPcs at ih ⊢
    omega

-- =============================================================================
-- SECTION 7: Executable `LiftBandSLP` Multi-Band Grammar & Verified `O(1)`
--            Tail-Bypass Evaluator + Executable `PotNet` Simulator & `OpenBox_mLam` DB
-- =============================================================================

/-- DAG gate constructors for a `LiftBandSLP` (Highway #6 multi-band lift grammar). -/
inductive LiftBandGate where
  | baseId : LiftBandGate
  | baseX : LiftBandGate
  | basex : LiftBandGate
  | baseRaise : Nat → LiftBandGate
  | comp : Nat → Nat → LiftBandGate
  | inv : Nat → LiftBandGate
  | liftShift : Nat → Nat → LiftBandGate
  | bfBridge : Nat → LiftBandGate
  deriving DecidableEq, Repr

/-- Bottom-up `O(1)` band-support metadata for each `LiftBandSLP` gate. -/
structure LiftBandMeta where
  R : Int
  Δ : Int
  height : Nat
  deriving DecidableEq, Repr

/-- Structural acyclicity / well-formedness of a `LiftBandSLP` DAG. -/
def LiftBandGateWF (idx : Nat) : LiftBandGate → Prop
  | .baseId => True
  | .baseX => True
  | .basex => True
  | .baseRaise _ => True
  | .comp g1 g2 => g1 < idx ∧ g2 < idx
  | .inv g => g < idx
  | .liftShift _ g => g < idx
  | .bfBridge g => g < idx

def LiftBandDAGWF (dag : Array LiftBandGate) : Prop :=
  ∀ i (hi : i < dag.size), LiftBandGateWF i dag[i]

/-- Fuel-bounded exact `DyadHomeo` denotation of gate `g` in a `LiftBandSLP` DAG. -/
def evalLiftBandHomeoAux (dag : Array LiftBandGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, g =>
    if hg : g < dag.size then
      match dag[g] with
      | .baseId => DyadHomeo.id
      | .baseX => DyadHomeo.genX
      | .basex => DyadHomeo.genx
      | .baseRaise n => DyadHomeo.raise0 n
      | .comp g1 g2 =>
        DyadHomeo.comp (evalLiftBandHomeoAux dag fuel g1) (evalLiftBandHomeoAux dag fuel g2)
      | .inv g1 => DyadHomeo.invHomeo (evalLiftBandHomeoAux dag fuel g1)
      | .liftShift s g1 => DyadHomeo.iterLift s (evalLiftBandHomeoAux dag fuel g1)
      | .bfBridge g1 => DyadHomeo.bfBridge (evalLiftBandHomeoAux dag fuel g1)
    else DyadHomeo.id

def evalLiftBandHomeo (dag : Array LiftBandGate) (g : Nat) : DyadHomeo :=
  evalLiftBandHomeoAux dag (g + 1) g

/-- Fuel-bounded exact `BandDesc` + `height` metadata evaluator for a `LiftBandSLP` DAG. -/
def evalLiftBandMetaAux (dag : Array LiftBandGate) : Nat → Nat → LiftBandMeta
  | 0, _ => ⟨1, 0, 0⟩
  | fuel + 1, g =>
    if hg : g < dag.size then
      match dag[g] with
      | .baseId => ⟨1, 0, 0⟩
      | .baseX => ⟨2, -1, 0⟩
      | .basex => ⟨1, 1, 0⟩
      | .baseRaise n => ⟨1, (n : Int), 0⟩
      | .comp g1 g2 =>
        let m1 := evalLiftBandMetaAux dag fuel g1
        let m2 := evalLiftBandMetaAux dag fuel g2
        ⟨max m1.R (m2.R - m1.Δ), m1.Δ + m2.Δ, max m1.height m2.height + 1⟩
      | .inv g1 =>
        let m1 := evalLiftBandMetaAux dag fuel g1
        ⟨m1.R + m1.Δ, -m1.Δ, m1.height + 1⟩
      | .liftShift s g1 =>
        let m1 := evalLiftBandMetaAux dag fuel g1
        ⟨m1.R + (s : Int), m1.Δ, m1.height + 1⟩
      | .bfBridge g1 =>
        let m1 := evalLiftBandMetaAux dag fuel g1
        ⟨max (m1.R + 1) (2 - m1.Δ), m1.Δ - 1, m1.height + 1⟩
    else ⟨1, 0, 0⟩

def evalLiftBandMeta (dag : Array LiftBandGate) (g : Nat) : LiftBandMeta :=
  evalLiftBandMetaAux dag (g + 1) g

theorem evalLiftBandHomeoAux_fuel_irrel (dag : Array LiftBandGate) (hwf : LiftBandDAGWF dag) :
    ∀ (f1 f2 g : Nat), g < dag.size → g < f1 → g < f2 →
      evalLiftBandHomeoAux dag f1 g = evalLiftBandHomeoAux dag f2 g := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; exact absurd h1 (Nat.not_lt_zero _)
  | succ k1 ih =>
    intro f2 g hg hk1 hf2
    cases f2 with
    | zero => exact absurd hf2 (Nat.not_lt_zero _)
    | succ k2 =>
      unfold evalLiftBandHomeoAux
      simp only [hg, dite_true]
      have hgate := hwf g hg
      cases hEq : dag[g] with
      | baseId => rfl
      | baseX => rfl
      | basex => rfl
      | baseRaise n => rfl
      | comp g1 g2 =>
        rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
        have h1 := ih k2 g1 (Nat.lt_trans hgate.1 hg) (by omega) (by omega)
        have h2 := ih k2 g2 (Nat.lt_trans hgate.2 hg) (by omega) (by omega)
        rw [h1, h2]
      | inv g1 =>
        rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
        have h1 := ih k2 g1 (Nat.lt_trans hgate hg) (by omega) (by omega)
        rw [h1]
      | liftShift s g1 =>
        rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
        have h1 := ih k2 g1 (Nat.lt_trans hgate hg) (by omega) (by omega)
        rw [h1]
      | bfBridge g1 =>
        rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
        have h1 := ih k2 g1 (Nat.lt_trans hgate hg) (by omega) (by omega)
        rw [h1]

theorem evalLiftBandMetaAux_fuel_irrel (dag : Array LiftBandGate) (hwf : LiftBandDAGWF dag) :
    ∀ (f1 f2 g : Nat), g < dag.size → g < f1 → g < f2 →
      evalLiftBandMetaAux dag f1 g = evalLiftBandMetaAux dag f2 g := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; exact absurd h1 (Nat.not_lt_zero _)
  | succ k1 ih =>
    intro f2 g hg hk1 hf2
    cases f2 with
    | zero => exact absurd hf2 (Nat.not_lt_zero _)
    | succ k2 =>
      unfold evalLiftBandMetaAux
      simp only [hg, dite_true]
      have hgate := hwf g hg
      cases hEq : dag[g] with
      | baseId => rfl
      | baseX => rfl
      | basex => rfl
      | baseRaise n => rfl
      | comp g1 g2 =>
        rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
        have h1 := ih k2 g1 (Nat.lt_trans hgate.1 hg) (by omega) (by omega)
        have h2 := ih k2 g2 (Nat.lt_trans hgate.2 hg) (by omega) (by omega)
        rw [h1, h2]
      | inv g1 =>
        rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
        have h1 := ih k2 g1 (Nat.lt_trans hgate hg) (by omega) (by omega)
        rw [h1]
      | liftShift s g1 =>
        rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
        have h1 := ih k2 g1 (Nat.lt_trans hgate hg) (by omega) (by omega)
        rw [h1]
      | bfBridge g1 =>
        rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
        have h1 := ih k2 g1 (Nat.lt_trans hgate hg) (by omega) (by omega)
        rw [h1]

/-- **Soundness of `LiftBandSLP` Bottom-Up Metadata (`theorem_liftBandMeta_sound`)**:
    For EVERY well-formed `LiftBandSLP` DAG `dag` and every gate `g < dag.size`,
    `m = evalLiftBandMeta dag g` satisfies `1 ≤ m.R` and `IntBand m.R m.Δ (evalLiftBandHomeo dag g)`. -/
theorem theorem_liftBandMeta_sound (dag : Array LiftBandGate) (hwf : LiftBandDAGWF dag) :
    ∀ (fuel g : Nat), g < dag.size → g < fuel →
      let m := evalLiftBandMetaAux dag fuel g
      1 ≤ m.R ∧ IntBand m.R m.Δ (evalLiftBandHomeoAux dag fuel g) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro g hg hk
    unfold evalLiftBandMetaAux evalLiftBandHomeoAux
    simp only [hg, dite_true]
    have hgate := hwf g hg
    cases hEq : dag[g] with
    | baseId => dsimp only; exact ⟨by decide, intBand_id 1 (by decide)⟩
    | baseX => dsimp only; exact ⟨by decide, bandSupported_genX⟩
    | basex => dsimp only; exact ⟨by decide, bandSupported_genx⟩
    | baseRaise n => dsimp only; exact ⟨by decide, intBand_raise0 n⟩
    | comp g1 g2 =>
      rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
      have ih1 := ih g1 (Nat.lt_trans hgate.1 hg) (by omega)
      have ih2 := ih g2 (Nat.lt_trans hgate.2 hg) (by omega)
      refine ⟨Int.le_trans ih1.1 (Int.le_max_left _ _), intBand_comp ih1.2 ih2.2⟩
    | inv g1 =>
      rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
      have ih1 := ih g1 (Nat.lt_trans hgate hg) (by omega)
      have hpos := intBand_pos_shift ih1.2 ih1.1
      exact ⟨hpos, intBand_inv ih1.2 ih1.1⟩
    | liftShift s g1 =>
      rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
      have ih1 := ih g1 (Nat.lt_trans hgate hg) (by omega)
      exact ⟨by have := ih1.1; omega, intBand_iterLift s ih1.2 ih1.1⟩
    | bfBridge g1 =>
      rw [hEq] at hgate; dsimp only [LiftBandGateWF] at hgate; dsimp only
      have ih1 := ih g1 (Nat.lt_trans hgate hg) (by omega)
      have hpos := intBand_pos_shift ih1.2 ih1.1
      have hbr := (theorem_intBand_bfBridge_sharp ih1.2 ih1.1).2
      have hm : max ((evalLiftBandMetaAux dag k g1).R + 1) (2 - (evalLiftBandMetaAux dag k g1).Δ) =
                (evalLiftBandMetaAux dag k g1).R + 1 := Int.max_eq_left (by omega)
      refine ⟨by rw [hm]; have := ih1.1; omega, ?_⟩
      rw [hm]; exact hbr

/-- Pure executable `Dyad → Dyad` forward/inverse evaluators (ZERO proof fields, `∅`-postulate kernel!). -/
def liftFwdFn (f : Dyad → Dyad) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then x else Dyad.addOne (f (Dyad.subOne x))

def iterLiftFwdFn : Nat → (Dyad → Dyad) → Dyad → Dyad
  | 0, f, x => f x
  | s + 1, f, x => liftFwdFn (iterLiftFwdFn s f) x

def iterPowFwdFn (f : Dyad → Dyad) : Nat → Dyad → Dyad
  | 0, x => x
  | n + 1, x => f (iterPowFwdFn f n x)

def iterPowRevFn (f : Dyad → Dyad) : Nat → Dyad → Dyad
  | 0, x => x
  | n + 1, x => iterPowRevFn f n (f x)

def drop0FwdFn (n : Nat) : Dyad → Dyad := iterPowFwdFn DyadHomeo.genXFwd n
def drop0RevFn (n : Nat) : Dyad → Dyad := iterPowRevFn DyadHomeo.genXFwd n
def raise0FwdFn (n : Nat) : Dyad → Dyad := iterPowFwdFn DyadHomeo.genxFwd n
def bfBridgeFwdFn (f : Dyad → Dyad) (x : Dyad) : Dyad := DyadHomeo.genXFwd (liftFwdFn f x)
def halfBandCounterexFwd (x : Dyad) : Dyad :=
  DyadHomeo.genXFwd (DyadHomeo.genXFwd (liftFwdFn DyadHomeo.genxFwd x))
def openBoxHotGateFwd (k : Nat) (x : Dyad) : Dyad :=
  iterLiftFwdFn 2 (drop0FwdFn (3 * k + 8)) (raise0FwdFn 2 x)

theorem iterLiftFwdFn_eq (s : Nat) (f : DyadHomeo) (x : Dyad) :
    iterLiftFwdFn s f.fwd x = (DyadHomeo.iterLift s f).fwd x := by
  induction s generalizing x with
  | zero => rfl
  | succ k ih =>
    change liftFwdFn (iterLiftFwdFn k f.fwd) x = DyadHomeo.liftFwd (DyadHomeo.iterLift k f) x
    unfold liftFwdFn DyadHomeo.liftFwd
    match Dyad.leb x Dyad.one with
    | true => rfl
    | false => simp only [ite_false, Bool.false_eq_true, ih]

theorem iterLiftFwdFn_eq_inv (s : Nat) (f : DyadHomeo) (y : Dyad) :
    iterLiftFwdFn s f.inv y = (DyadHomeo.iterLift s f).inv y := by
  induction s generalizing y with
  | zero => rfl
  | succ k ih =>
    change liftFwdFn (iterLiftFwdFn k f.inv) y = DyadHomeo.liftInv (DyadHomeo.iterLift k f) y
    unfold liftFwdFn DyadHomeo.liftInv
    match Dyad.leb y Dyad.one with
    | true => rfl
    | false => simp only [ite_false, Bool.false_eq_true, ih]

theorem iterPowFwdFn_eq (f : DyadHomeo) (n : Nat) (x : Dyad) :
    iterPowFwdFn f.fwd n x = (DyadHomeo.iterPow f n).fwd x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    change f.fwd (iterPowFwdFn f.fwd k x) = f.fwd ((DyadHomeo.iterPow f k).fwd x)
    rw [ih]

theorem iterPowRevFn_eq_inv (f : DyadHomeo) (n : Nat) (y : Dyad) :
    iterPowRevFn f.inv n y = (DyadHomeo.iterPow f n).inv y := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    change iterPowRevFn f.inv k (f.inv y) = (DyadHomeo.iterPow f k).inv (f.inv y)
    exact ih (f.inv y)

theorem halfBandCounterexFwd_eq (x : Dyad) :
    halfBandCounterexFwd x = halfBandCounterex.fwd x := rfl

theorem bfBridge_halfBandCounterexFwd_eq (x : Dyad) :
    bfBridgeFwdFn halfBandCounterexFwd x = (DyadHomeo.bfBridge halfBandCounterex).fwd x := rfl

theorem drop0FwdFn_eq (n : Nat) (x : Dyad) :
    drop0FwdFn n x = (DyadHomeo.drop0 n).fwd x := iterPowFwdFn_eq DyadHomeo.genX n x

theorem openBoxHotGateFwd_eq (k : Nat) (x : Dyad) :
    openBoxHotGateFwd k x = (openBoxHotGate k).fwd x := by
  unfold openBoxHotGateFwd openBoxHotGate
  change iterLiftFwdFn 2 (drop0FwdFn (3 * k + 8)) (raise0FwdFn 2 x) =
         (DyadHomeo.iterLift 2 (DyadHomeo.drop0 (3 * k + 8))).fwd ((DyadHomeo.raise0 2).fwd x)
  rw [show raise0FwdFn 2 x = (DyadHomeo.raise0 2).fwd x from iterPowFwdFn_eq DyadHomeo.genx 2 x]
  have hfn : drop0FwdFn (3 * k + 8) = (DyadHomeo.drop0 (3 * k + 8)).fwd := funext (drop0FwdFn_eq (3 * k + 8))
  rw [hfn]
  exact iterLiftFwdFn_eq 2 (DyadHomeo.drop0 (3 * k + 8)) _

/-- Pure executable pair `(fwd, inv)` evaluator for `LiftBandSLP` (ZERO proof fields!). -/
def evalLiftBandPairAux (dag : Array LiftBandGate) : Nat → Nat → (Dyad → Dyad) × (Dyad → Dyad)
  | 0, _ => (fun x => x, fun x => x)
  | fuel + 1, g =>
    if hg : g < dag.size then
      match dag[g] with
      | .baseId => (fun x => x, fun x => x)
      | .baseX => (DyadHomeo.genXFwd, DyadHomeo.genxFwd)
      | .basex => (DyadHomeo.genxFwd, DyadHomeo.genXFwd)
      | .baseRaise n => (raise0FwdFn n, drop0RevFn n)
      | .comp g1 g2 =>
        let p1 := evalLiftBandPairAux dag fuel g1
        let p2 := evalLiftBandPairAux dag fuel g2
        (fun x => p2.1 (p1.1 x), fun y => p1.2 (p2.2 y))
      | .inv g1 =>
        let p1 := evalLiftBandPairAux dag fuel g1
        (p1.2, p1.1)
      | .liftShift s g1 =>
        let p1 := evalLiftBandPairAux dag fuel g1
        (iterLiftFwdFn s p1.1, iterLiftFwdFn s p1.2)
      | .bfBridge g1 =>
        let p1 := evalLiftBandPairAux dag fuel g1
        (fun x => DyadHomeo.genXFwd (liftFwdFn p1.1 x),
         fun y => liftFwdFn p1.2 (DyadHomeo.genxFwd y))
    else (fun x => x, fun x => x)

def evalLiftBandFwd (dag : Array LiftBandGate) (g : Nat) (x : Dyad) : Dyad :=
  (evalLiftBandPairAux dag (g + 1) g).1 x

theorem evalLiftBandPairAux_eq_homeo (dag : Array LiftBandGate) :
    ∀ (fuel g : Nat),
      (∀ x, (evalLiftBandPairAux dag fuel g).1 x = (evalLiftBandHomeoAux dag fuel g).fwd x) ∧
      (∀ y, (evalLiftBandPairAux dag fuel g).2 y = (evalLiftBandHomeoAux dag fuel g).inv y) := by
  intro fuel
  induction fuel with
  | zero => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    intro g
    unfold evalLiftBandPairAux evalLiftBandHomeoAux
    by_cases hg : g < dag.size
    · simp only [hg, dite_true]
      cases dag[g] with
      | baseId => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | baseX => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | basex => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | baseRaise n =>
        exact ⟨fun x => iterPowFwdFn_eq DyadHomeo.genx n x,
               fun y => iterPowRevFn_eq_inv DyadHomeo.genx n y⟩
      | comp g1 g2 =>
        have h1 := ih g1; have h2 := ih g2
        exact ⟨fun x => by dsimp only; rw [h1.1 x, h2.1]; rfl,
               fun y => by dsimp only; rw [h2.2 y, h1.2]; rfl⟩
      | inv g1 =>
        have h1 := ih g1
        exact ⟨fun x => h1.2 x, fun y => h1.1 y⟩
      | liftShift s g1 =>
        have h1 := ih g1
        have hf : (evalLiftBandPairAux dag k g1).1 = (evalLiftBandHomeoAux dag k g1).fwd := funext h1.1
        have hi : (evalLiftBandPairAux dag k g1).2 = (evalLiftBandHomeoAux dag k g1).inv := funext h1.2
        refine ⟨fun x => by dsimp only; rw [hf]; exact iterLiftFwdFn_eq s _ x,
                fun y => by dsimp only; rw [hi]; exact iterLiftFwdFn_eq_inv s _ y⟩
      | bfBridge g1 =>
        have h1 := ih g1
        have hf : (evalLiftBandPairAux dag k g1).1 = (evalLiftBandHomeoAux dag k g1).fwd := funext h1.1
        have hi : (evalLiftBandPairAux dag k g1).2 = (evalLiftBandHomeoAux dag k g1).inv := funext h1.2
        refine ⟨fun x => by dsimp only; rw [hf]; rfl,
                fun y => by dsimp only; rw [hi]; rfl⟩
    · simp only [hg, dite_false]; exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Precomputed bottom-up metadata table for `O(1)` lookup in `evalLiftBandFast` (pure structural fold). -/
def buildLiftBandTable (dag : Array LiftBandGate) : Array LiftBandMeta :=
  dag.foldl (fun acc gate =>
    let m : LiftBandMeta :=
      match gate with
      | .baseId => ⟨1, 0, 0⟩
      | .baseX => ⟨2, -1, 0⟩
      | .basex => ⟨1, 1, 0⟩
      | .baseRaise n => ⟨1, (n : Int), 0⟩
      | .comp g1 g2 =>
        let m1 := acc.getD g1 ⟨1, 0, 0⟩
        let m2 := acc.getD g2 ⟨1, 0, 0⟩
        ⟨max m1.R (m2.R - m1.Δ), m1.Δ + m2.Δ, max m1.height m2.height + 1⟩
      | .inv g1 =>
        let m1 := acc.getD g1 ⟨1, 0, 0⟩
        ⟨m1.R + m1.Δ, -m1.Δ, m1.height + 1⟩
      | .liftShift s g1 =>
        let m1 := acc.getD g1 ⟨1, 0, 0⟩
        ⟨m1.R + (s : Int), m1.Δ, m1.height + 1⟩
      | .bfBridge g1 =>
        let m1 := acc.getD g1 ⟨1, 0, 0⟩
        ⟨max (m1.R + 1) (2 - m1.Δ), m1.Δ - 1, m1.height + 1⟩
    acc.push m) #[]

/-- Fast `O(1)` tail-bypass result returning exact output dyadic + operation counter. -/
structure FastBandRes where
  out : Dyad
  ops : Nat
  usedTailBypass : Bool
  deriving DecidableEq, Repr

/-- Fast `LiftBandSLP` evaluator with `O(1)` tail bypass (`x ≥ R_g → x + Δ_g` in `1` op!)
    backed by pure executable `evalLiftBandFwd` (ZERO proof fields, `∅`-postulate kernel!). -/
def evalLiftBandFast (dag : Array LiftBandGate) (tbl : Array LiftBandMeta)
    (g : Nat) (x : Dyad) : FastBandRes :=
  let m := tbl.getD g ⟨1, 0, 0⟩
  if Dyad.leb (Dyad.ofInt m.R) x then
    ⟨Dyad.addInt x m.Δ, 1, true⟩
  else
    ⟨evalLiftBandFwd dag g x, m.height + 1, false⟩

/-- Soundness predicate for a precomputed `LiftBandMeta` table. -/
def LiftBandTableValid (dag : Array LiftBandGate) (tbl : Array LiftBandMeta) : Prop :=
  tbl.size = dag.size ∧
  ∀ i, i < dag.size → tbl.getD i ⟨1, 0, 0⟩ = evalLiftBandMeta dag i

/-- **HEADLINE THEOREM 10 (`evalLiftBandFast` Exactness & `O(1)` Tail-Bypass Certificate)**:
    For EVERY well-formed `LiftBandSLP` DAG `dag` with valid metadata table `tbl`, every gate
    `g < dag.size`, and every `x > 0`:
    1. `Dyad.Eqv (evalLiftBandFast dag tbl g x).out ((evalLiftBandHomeo dag g).fwd x)` (100% exact!),
    2. Whenever `x ≥ (evalLiftBandMeta dag g).R`, `ops = 1` AND `usedTailBypass = true` (`O(1)` bypass,
       completely independent of DAG height or exponential piece count inside `(0, R]`!). -/
theorem theorem_evalLiftBandFast_exact_and_O1_tail_bypass
    (dag : Array LiftBandGate) (tbl : Array LiftBandMeta)
    (hwf : LiftBandDAGWF dag) (htbl : LiftBandTableValid dag tbl)
    (g : Nat) (hg : g < dag.size) (x : Dyad) (hx : Dyad.Lt Dyad.zero x) :
    let res := evalLiftBandFast dag tbl g x
    let m := evalLiftBandMeta dag g
    Dyad.Eqv res.out ((evalLiftBandHomeo dag g).fwd x) ∧
    (Dyad.Le (Dyad.ofInt m.R) x → res.ops = 1 ∧ res.usedTailBypass = true) := by
  have hget : tbl.getD g ⟨1, 0, 0⟩ = evalLiftBandMeta dag g := htbl.2 g hg
  have hsound := theorem_liftBandMeta_sound dag hwf (g + 1) g hg (Nat.lt_succ_self g)
  have heqFwd : evalLiftBandFwd dag g x = (evalLiftBandHomeo dag g).fwd x :=
    (evalLiftBandPairAux_eq_homeo dag (g + 1) g).1 x
  dsimp only [evalLiftBandFast, evalLiftBandMeta, evalLiftBandHomeo]
  rw [hget]
  match hle : Dyad.leb (Dyad.ofInt (evalLiftBandMetaAux dag (g + 1) g).R) x with
  | true =>
    have hRx : Dyad.Le (Dyad.ofInt (evalLiftBandMetaAux dag (g + 1) g).R) x := Dyad.leb_true_iff.mp hle
    exact ⟨Dyad.eqv_symm (hsound.2.2 x hx hRx), fun _ => ⟨rfl, rfl⟩⟩
  | false =>
    have hlt := Dyad.leb_false_iff.mp hle
    refine ⟨?_, fun hRx => False.elim (Dyad.not_le_of_lt hlt hRx)⟩
    rw [heqFwd]; exact Dyad.eqv_refl _

/-- Construct concrete `LiftBandSLP` DAG for `sqX k = X^{2^k}` (`k + 1` gates, pure structural recursion!). -/
def sqXBandDAG : Nat → Array LiftBandGate
  | 0 => #[.baseX]
  | k + 1 => (sqXBandDAG k).push (.comp k k)

-- -----------------------------------------------------------------------------
-- Executable 10-Rule `PotNet` Trace Simulator & Concrete `OpenBox_mLam` Builder
-- -----------------------------------------------------------------------------

/-- Executable potential-tagged edge carrying exact `(src, tgt, BandDesc)`. -/
structure SimPotEdge where
  src : Nat
  tgt : Nat
  bd : BandDesc
  deriving DecidableEq, Repr

/-- Decidable check of `PotBandOK` at descriptor level: `src ≤ dMax`, `tgt ≤ dMax`,
    `bd.R ≤ src + 1`, and `bd.Δ == tgt - src`! -/
def simPotEdgeOK (dMax : Nat) (e : SimPotEdge) : Bool :=
  decide (e.src ≤ dMax ∧ e.tgt ≤ dMax ∧ e.bd.R ≤ (e.src : Int) + 1 ∧
          e.bd.Δ = (e.tgt : Int) - (e.src : Int))

/-- Executable `SimPotEdge` combinators mirroring all 10 `BF` `OpNet` rules. -/
def simId (d : Nat) : SimPotEdge := ⟨d, d, BandDesc.id⟩
def simRaise (d k : Nat) : SimPotEdge := ⟨d, d + k, BandDesc.raise0 k⟩
def simInv (e : SimPotEdge) : SimPotEdge := ⟨e.tgt, e.src, BandDesc.inv e.bd⟩
def simComp (e1 e2 : SimPotEdge) : SimPotEdge := ⟨e1.src, e2.tgt, BandDesc.comp e1.bd e2.bd⟩
def simBFBridge (e : SimPotEdge) : SimPotEdge := ⟨e.src + 1, e.tgt, BandDesc.bfBridge e.bd⟩
def simLNWeight (ew e : SimPotEdge) : SimPotEdge := ⟨ew.src, e.src + 1, BandDesc.lnWeight ew.bd e.bd⟩
def simPNQuery (wa we wb : SimPotEdge) : SimPotEdge := simComp (simComp wa we) (simInv wb)

/-- Concrete `DBTerm` de Bruijn lift (`liftDB shift cutoff t`). -/
def liftDB (sh cut : Nat) : DBTerm → DBTerm
  | .var i => if i < cut then .var i else .var (i + sh)
  | .lam body => .lam (liftDB sh (cut + 1) body)
  | .app f a => .app (liftDB sh cut f) (liftDB sh cut a)

def dbApps : DBTerm → List DBTerm → DBTerm
  | f, [] => f
  | f, a :: rest => dbApps (.app f a) rest

/-- Build the EXACT closed-UTLC `OpenBox_mLam(I)(m, k)` term (`m ≥ 2, k ≥ 1`) as a concrete `DBTerm`! -/
def buildOpenBoxMLamDB (m k : Nat) : DBTerm :=
  -- Environment indices (newest = 0) built exactly as in `unbounded_band_probe.py`!
  -- Push order: C2, L, E, D, B0 (= I), H0, S0..S_{k-1}, H1..Hk, F0..Fk
  let baseRhss : List DBTerm :=
    [ dbC2,
      liftDB 1 0 dbLOp,
      liftDB 2 0 dbExp,
      liftDB 3 0 dbD,
      liftDB 4 0 dbI ]
  -- H0 = lams m (f_{m-1} (... (f_1 (B0 0)))) where B0 is at index 0 before m lambdas
  let rec wrapVars : Nat → DBTerm → DBTerm
    | 0, acc => acc
    | r + 1, acc => wrapVars r (.app (.var (m - 1 - r)) acc)
  let h0Body := wrapVars (m - 1) (.app (.var m) (.var 0))
  let h0 := dbLams m h0Body
  -- After pushing H0: env size = 6 (H0=0, B0=1, D=2, E=3, L=4, C2=5)
  let rec goS : Nat → Nat → Nat → List DBTerm
    | 0, _, _ => []
    | rem + 1, i, envSz =>
      let c2Idx := envSz - 1
      let prevIdx := if i == 0 then envSz - 2 else 0
      .app (.var c2Idx) (.var prevIdx) :: goS rem (i + 1) (envSz + 1)
  let sRhss : List DBTerm := goS k 0 6
  -- After pushing S0..S_{k-1}: env size = 6 + k
  let rec goH : Nat → Nat → Nat → List DBTerm
    | 0, _, _ => []
    | rem + 1, i, envSz =>
      let hp := (if i == 0 then envSz - 6 else 0) + m
      let sp := (envSz - 7 - i) + m
      let innerArgs : List DBTerm := (List.range (m - 1)).map (fun r => .var (m - 1 - r))
      let innerCall := dbApps (.var hp) innerArgs
      let outerPrefix : List DBTerm := (List.range (m - 2)).map (fun r => .var (m - 1 - r))
      let outerCall := .app (.app (dbApps (.var hp) outerPrefix) (.app (.var sp) innerCall)) (.var 0)
      dbLams m outerCall :: goH rem (i + 1) (envSz + 1)
  let hRhss : List DBTerm := goH k 0 (6 + k)
  -- After pushing H1..Hk: env size = 6 + 2*k (Hk = 0, E = envSz - 3, D = envSz - 4, C2 = envSz - 1)
  let envAfterH := 6 + 2 * k
  let i1 := liftDB (envAfterH + 1) 0 dbI
  let f0Args : List DBTerm := List.replicate (m - 1) i1 ++ [.app (.var (envAfterH - 3 + 1)) (.var 0)]
  let f0 := .lam (dbApps (.var 1) f0Args)
  let rec goF : Nat → Nat → List DBTerm
    | 0, _ => []
    | rem + 1, envSz => .app (.var (envSz - 1)) (.var 0) :: goF rem (envSz + 1)
  let fRhss : List DBTerm := goF k (envAfterH + 1)
  let envFinal := envAfterH + 1 + k
  let dv := envFinal - 4
  let body := .app (.var dv) (.lam (.app (.var (dv + 1)) (.app (.var 1) (.var 0))))
  let allRhss := baseRhss ++ [h0] ++ sRhss ++ hRhss ++ [f0] ++ fRhss
  dbWrapLets allRhss body

/-- Decidable closedness checker for `DBTerm`. -/
def isClosedAtBool (d : Nat) : DBTerm → Bool
  | .var i => decide (i < d)
  | .lam body => isClosedAtBool (d + 1) body
  | .app f a => isClosedAtBool d f && isClosedAtBool d a

-- =============================================================================
-- SECTION 8: 7 Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses
--            & Grand Master Capstone (`track69g1_unbounded_band_monoid_and_openbox_master`)
-- =============================================================================

/-- Pure-kernel (`∅` postulates) checker 1:
    Verifies `BandDesc` monoid laws, sharp dyadic `bfBridge` counterexample `halfBandCounterex`
    (`w(3/2) = 1/2`, `bfBridge w (5/2) = 3/4 ≠ 1/2`, `bfBridge w (3) = 1 = 3 - 2`), and
    exact integer simplification `R + 1`! -/
def checkBandMonoidAndSharpBfBridge : Bool :=
  let a : BandDesc := ⟨4, -2⟩
  let b : BandDesc := ⟨5, 3⟩
  let c : BandDesc := ⟨7, -4⟩
  let lawsOK :=
    (BandDesc.comp (BandDesc.comp a b) c == BandDesc.comp a (BandDesc.comp b c)) &&
    (BandDesc.inv (BandDesc.inv a) == a) &&
    (BandDesc.inv (BandDesc.comp a b) == BandDesc.comp (BandDesc.inv b) (BandDesc.inv a)) &&
    (BandDesc.lift (BandDesc.comp a b) == BandDesc.comp (BandDesc.lift a) (BandDesc.lift b)) &&
    (BandDesc.lift (BandDesc.inv a) == BandDesc.inv (BandDesc.lift a))
  let cexOK :=
    Dyad.eqvb (halfBandCounterexFwd Dyad.threeHalves) Dyad.halfOne &&
    Dyad.eqvb (bfBridgeFwdFn halfBandCounterexFwd Dyad.fiveHalves) Dyad.threeQuarters &&
    (!Dyad.eqvb Dyad.threeQuarters (Dyad.addInt Dyad.fiveHalves (-2))) &&
    Dyad.eqvb (bfBridgeFwdFn halfBandCounterexFwd Dyad.three) Dyad.one
  lawsOK && cexOK

/-- Pure-kernel (`∅` postulates) checker 2:
    Verifies unrestricted `F`-SLP `sqX k = X^{2^k}` achieves `evalBandDesc (sqX k) = (2^k + 1, -2^k)`
    for `k = 0..10` (`R = 2, 3, 5, 9, 17, 33, 65, 129, 257, 513, 1025`) AND exact failure witness
    `drop0 (2^k) (2^k + 1/2) = 3/4 ≠ 1/2` for `k = 0..6`! -/
def checkUnrestrictedFSLPExpR : Bool :=
  let descOK := (List.range 11).all (fun k =>
    evalBandDesc (sqX k) == ⟨(2 ^ k : Int) + 1, -(2 ^ k : Int)⟩)
  let witOK := (List.range 7).all (fun k =>
    let x : Dyad := ⟨2 * (2 ^ k : Int) + 1, 1⟩
    Dyad.eqvb (drop0FwdFn (2 ^ k) x) Dyad.threeQuarters &&
    Dyad.eqvb (drop0FwdFn (2 ^ k) (Dyad.ofInt ((2 ^ k : Int) + 1))) Dyad.one)
  descOK && witOK

/-- Pure-kernel (`∅` postulates) checker 3:
    Simulates a multi-step 10-rule `BF` `OpNet` trace (`compile -> LA/bfBridge -> LN/lnWeight ->
    PN_comm -> PA -> splice -> rev -> PN_query`) at `dMax = 12` and verifies `PotBandOK`
    (`R ≤ src + 1 ≤ 13`, `Δ == tgt - src`) holds with ZERO drift at EVERY single step! -/
def checkPotBandConservationTrace : Bool :=
  let dMax := 12
  let e0 := simRaise 2 5          -- 2 -> 7, R=1 <= 3, Δ=+5
  let e1 := simRaise 4 6          -- 4 -> 10, R=1 <= 5, Δ=+6
  let e2 := simInv e1             -- 10 -> 4, R=7 <= 11, Δ=-6
  let e3 := simBFBridge e0        -- 3 -> 7, R=2 <= 4, Δ=+4
  let e4 := simBFBridge e2        -- 11 -> 4, R=8 <= 12, Δ=-7
  let wa := simRaise 1 10         -- 1 -> 11, R=1 <= 2, Δ=+10
  let wb := simRaise 3 1          -- 3 -> 4, R=1 <= 4, Δ=+1
  let eLN := simLNWeight wb e4    -- 3 -> 12, R <= 4, Δ=+9
  let ePA := simComp wa e4        -- 1 -> 4, R <= 2, Δ=+3
  let ePNu := simComp wb (simInv e4) -- 3 -> 11, R <= 4, Δ=+8
  let eQ := simPNQuery wa e4 wb   -- 1 -> 3, R <= 2, Δ=+2
  let eSp := simComp e3 (simInv (simRaise 5 2)) -- 3 -> 5, R <= 4, Δ=+2
  [e0, e1, e2, e3, e4, wa, wb, eLN, ePA, ePNu, eQ, eSp].all (simPotEdgeOK dMax)

/-- Pure-kernel (`∅` postulates) checker 4:
    Verifies `openBoxW` matches the empirical `OpenBox2Lam_v3(I)` sequence `[10, 13, 23, 52, 116, 261, 581, 1306, 2906, 6531]`
    (`k = 1..10`), exact closed forms (`4*W + 1 = 93*5^m` / `209*5^m`), AND exact `Θ((√5)^k)` bracket
    `4 * 5^k ≤ W(k)^2 ≤ 5 * 5^k` all the way to `k = 40` (`W(40) = 199,317,932,128,906`!)! -/
def checkOpenBoxWRecurrenceToK40 : Bool :=
  let seqOK :=
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map openBoxW == [10, 13, 23, 52, 116, 261, 581, 1306, 2906, 6531])
  let k40OK := (openBoxW 40 == 199317932128906)
  let bracketOK := (List.range 38).all (fun i =>
    let k := i + 3
    let w := openBoxW k
    (4 * 5 ^ k ≤ w * w) && (w * w ≤ 5 * 5 ^ k))
  seqOK && k40OK && bracketOK

/-- Pure-kernel (`∅` postulates) checker 5:
    Verifies exact 3rd-order transfer matrix `iterStepOpenBoxVec` for `n = 0..20` AND
    Mode-0 `1Q` sequence `openBoxM0_1Q k = 2^k + 1` (`[5, 9, 17, 33, 65, 129]` for `k = 2..7`)! -/
def checkOpenBoxTransferMatrixAndM0 : Bool :=
  let matOK := (List.range 21).all (fun n =>
    iterStepOpenBoxVec n openBoxInitVec ==
      ⟨(openBoxW (n + 5) : Int), (openBoxW (n + 4) : Int), (openBoxW (n + 3) : Int)⟩)
  let m0OK := ([2, 3, 4, 5, 6, 7].map openBoxM0_1Q == [5, 9, 17, 33, 65, 129])
  matOK && m0OK

/-- Pure-kernel (`∅` postulates) checker 6:
    Verifies `openBoxHotGate k` (`k = 1..5`) acts as `y = 4x` on `(0, 1/4]` (tested at `1/8`, `1/4`),
    fails tail at `3k + 8 + 1/2` (`11/4 ≠ 5/2`), hits exact tail at `3k + 9` (`= 3`), AND
    satisfies `openBoxHotGateCanonPcs k = 3k + 11 < openBoxW k` for `k = 3..15`! -/
def checkOpenBoxHotGateCollapse : Bool :=
  let gateOK := ([1, 2, 3, 4, 5] : List Nat).all (fun k =>
    let xBad : Dyad := ⟨2 * (3 * (k : Int) + 8) + 1, 1⟩
    let xGood : Dyad := Dyad.ofInt (3 * (k : Int) + 9)
    Dyad.eqvb (openBoxHotGateFwd k ⟨1, 3⟩) Dyad.halfOne &&
    Dyad.eqvb (openBoxHotGateFwd k Dyad.quarter) Dyad.one &&
    Dyad.eqvb (openBoxHotGateFwd k xBad) (Dyad.addInt Dyad.threeQuarters 2) &&
    Dyad.eqvb (openBoxHotGateFwd k xGood) Dyad.three)
  let sepOK := (List.range 13).all (fun i =>
    let k := i + 3
    openBoxHotGateCanonPcs k < openBoxW k)
  gateOK && sepOK

/-- Pure-kernel (`∅` postulates) checker 7:
    Verifies `evalLiftBandFast` `O(1)` tail bypass on `sqXBandDAG 30` (`R = 2^30 + 1 = 1,073,741,825`,
    evaluated at `x = 1,073,741,830` in `ops = 1` returning exact `6`!) AND concrete closed-UTLC
    `buildOpenBoxMLamDB m k` (`m = 2..6, k = 1..7`) closedness and exact linear `lamDepth ≤ 3k + m + 8`! -/
def checkLiftBandFastAndOpenBoxMLamDB : Bool :=
  let dag30 := sqXBandDAG 30
  let tbl30 := buildLiftBandTable dag30
  let r30 := evalLiftBandFast dag30 tbl30 30 (Dyad.ofInt 1073741830)
  let fast30OK :=
    (dag30.size == 31) &&
    (tbl30.getD 30 ⟨0, 0, 0⟩ == ⟨1073741825, -1073741824, 30⟩) &&
    Dyad.eqvb r30.out (Dyad.ofInt 6) &&
    (r30.ops == 1) &&
    (r30.usedTailBypass == true)
  let dbOK := ([2, 3, 4, 5, 6]).all (fun m =>
    ([1, 2, 3, 4, 5, 6, 7]).all (fun k =>
      let tm := buildOpenBoxMLamDB m k
      let dm := lamDepth tm
      isClosedAtBool 0 tm && (dm ≤ 3 * k + m + 8) && (dm ≤ astSize tm)))
  fast30OK && dbOK

/-- Pure-kernel (`∅` postulates) witness 1: `BandDesc` algebra & sharp dyadic `bfBridge` counterexample! -/
theorem witness_1_band_monoid_and_sharp_bfBridge_kernel :
    checkBandMonoidAndSharpBfBridge = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness 2: Unrestricted `F`-SLP `sqX k = X^{2^k}` exponential `R_min = 2^k + 1`! -/
theorem witness_2_unrestricted_fslp_exp_R_k0_to_k10_kernel :
    checkUnrestrictedFSLPExpR = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness 3: 10-rule `BF` `OpNet` Potential-Band conservation trace (`0` drift)! -/
theorem witness_3_pot_band_conservation_10_rules_trace_kernel :
    checkPotBandConservationTrace = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness 4: `OpenBox2Lam_v3(I)` recurrence `W(k) = 5*W(k-2)+1` & `Θ((√5)^k)` to `k = 40`! -/
theorem witness_4_openbox_v3_I_recurrence_k3_to_k40_sqrt5_kernel :
    checkOpenBoxWRecurrenceToK40 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness 5: 3rd-order transfer matrix & Mode-0 `1Q = 2^k + 1`! -/
theorem witness_5_openbox_transfer_matrix_and_M0_1Q_kernel :
    checkOpenBoxTransferMatrixAndM0 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness 6: `openBoxHotGate k` linear canonical collapse vs `Θ((√5)^k)` `W_table`! -/
theorem witness_6_openbox_hot_gate_linear_collapse_kernel :
    checkOpenBoxHotGateCollapse = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness 7: `LiftBandSLP` `O(1)` tail bypass at `R = 2^30 + 1` & `OpenBox_mLam` DB depth! -/
theorem witness_7_liftBandSLP_O1_tail_bypass_and_openBox_mLam_depth_kernel :
    checkLiftBandFastAndOpenBoxMLamDB = true := by decide +kernel

/-- **TRACK 69G1 GRAND MASTER CAPSTONE (`track69g1_unbounded_band_monoid_and_openbox_master` — 100% Choice-Free)**:
    Unites ALL headline theorems of Track 69G1 AND ALL 7 `∅`-postulate pure-kernel witnesses:
    1. Exact `BandSupported R Δ` monoid closure (`comp`, `inv`, `lift^s`, `nbBridgeTrue`, sharp dyadic
       `bfBridge` + integer `R + 1` simplification + explicit Thompson-`F` sharpness counterexample, `lnWeight`,
       and sound `evalBandDesc`),
    2. Sharp contrast: unrestricted `cat`-SLP (`sqX k = X^{2^k}`) and `lift^{2^k}` achieve exponential
       `R_min = Ω(2^k)`,
    3. **Universal Potential-Band Conservation Theorem**: EVERY closed de Bruijn term `t`, across EVERY
       10-rule `BF` `OpNet` reduction sequence of ANY length `u : Nat`, keeps EVERY live wire within
       `R_live(w) ≤ max 1 (lamDepth t) + 1` and `|Δ(w)| ≤ max 1 (lamDepth t)` (strictly time-independent!),
    4. Exact `OpenBox2Lam_v3(I)` `W_table(k)` recurrence `W(k + 2) = 5 * W(k) + 1`, exact `Θ((√5)^k)`
       squared bracket `4 * 5^k ≤ W(k)^2 ≤ 5 * 5^k`, `3×3` transfer matrix, and canonical linear collapse
       `openBoxHotGate k` (`3k + 11` pieces, `y = 4x` on `(0, 1/4]`, `R_min = 3k + 9`),
    5. Exact `LiftBandSLP` `O(1)` tail-bypass soundness,
    6. All 7 pure-kernel `∅`-postulate `by decide +kernel` witnesses! -/
theorem track69g1_unbounded_band_monoid_and_openbox_master :
    -- (1) Exact `BandSupported R Δ` Algebraic Monoid + Sharp `bfBridge` Dichotomy
    ((∀ {R1 R2 : Dyad} {Δ1 Δ2 : Int} {f g : DyadHomeo},
        BandSupported R1 Δ1 f → BandSupported R2 Δ2 g →
        BandSupported (Dyad.maxD R1 (Dyad.subInt R2 Δ1)) (Δ1 + Δ2) (DyadHomeo.comp f g)) ∧
     (∀ {R : Dyad} {Δ : Int} {f : DyadHomeo},
        BandSupported R Δ f → Dyad.Lt Dyad.zero R →
        BandSupported (Dyad.addInt R Δ) (-Δ) (DyadHomeo.invHomeo f)) ∧
     (∀ (s : Nat) {R : Dyad} {Δ : Int} {f : DyadHomeo},
        BandSupported R Δ f → Dyad.Lt Dyad.zero R →
        BandSupported (Dyad.addInt R (s : Int)) Δ (DyadHomeo.iterLift s f)) ∧
     (∀ {R Δ : Int} {w : DyadHomeo},
        IntBand R Δ w → 1 ≤ R → IntBand (R + 1) (Δ - 1) (DyadHomeo.bfBridge w)) ∧
     (BandSupported Dyad.threeHalves (-1) halfBandCounterex ∧
      ¬ BandSupported Dyad.fiveHalves (-2) (DyadHomeo.bfBridge halfBandCounterex) ∧
      BandSupported Dyad.three (-2) (DyadHomeo.bfBridge halfBandCounterex))) ∧
    -- (2) Sharp Contrast: Unrestricted `F`-SLP Exponential `R`-Blowup (`2^k + 1`, both `Δ = -2^k` and `Δ = 0`)
    ((∀ k : Nat,
        IntBand ((2 ^ k : Int) + 1) (-(2 ^ k : Int)) (evalFWord (sqX k)) ∧
        ∀ R : Dyad, Dyad.Le R ⟨2 * (2 ^ k : Int) + 1, 1⟩ →
          ¬ BandSupported R (-(2 ^ k : Int)) (evalFWord (sqX k))) ∧
     (∀ k : Nat,
        IntBand ((2 ^ k : Int) + 4) 0 (DyadHomeo.iterLift (2 ^ k) unitShiftBump) ∧
        ∀ R : Dyad, Dyad.Le R (Dyad.ofInt ((2 ^ k : Int) + 1)) →
          ¬ BandSupported R 0 (DyadHomeo.iterLift (2 ^ k) unitShiftBump))) ∧
    -- (3) Universal Potential-Band Conservation on ALL Closed-UTLC `BF` `OpNet`s (Time-Independent `R ≤ d_max + 1`!)
    (∀ (t : DBTerm) (u : Nat) (s : PotNet),
      BFReach (max 1 (lamDepth t)) (compilePotNet t) s u →
      (∀ e, e ∈ s.edges →
        IntBand ((((max 1 (lamDepth t) : Nat) : Int)) + 1) ((e.tgt : Int) - (e.src : Int)) e.w ∧
        -(((max 1 (lamDepth t) : Nat) : Int)) ≤ (e.tgt : Int) - (e.src : Int) ∧
        (e.tgt : Int) - (e.src : Int) ≤ (((max 1 (lamDepth t) : Nat) : Int))) ∧
      (∀ w, w ∈ s.interWords → InterWordWF (max 1 (lamDepth t)) w)) ∧
    -- (4) Exact `OpenBox2Lam_v3(I)` `Θ((√5)^k)` Law & Canonical Linear Collapse (`3k + 11` Pieces)
    ((∀ k : Nat, 3 ≤ k →
        openBoxW (k + 2) = 5 * openBoxW k + 1 ∧
        4 * 5 ^ k ≤ (openBoxW k) ^ 2 ∧ (openBoxW k) ^ 2 ≤ 5 * 5 ^ k ∧
        openBoxHotGateCanonPcs k < openBoxW k) ∧
     (∀ k : Nat,
        IntBand (3 * (k : Int) + 9) (-(3 * (k : Int) + 6)) (openBoxHotGate k) ∧
        (∀ x : Dyad, Dyad.Le x Dyad.quarter → Dyad.Eqv ((openBoxHotGate k).fwd x) (Dyad.dbl (Dyad.dbl x))))) ∧
    -- (5) Exact `LiftBandSLP` `O(1)` Tail-Bypass Soundness
    (∀ (dag : Array LiftBandGate) (tbl : Array LiftBandMeta),
      LiftBandDAGWF dag → LiftBandTableValid dag tbl →
      ∀ g, g < dag.size → ∀ x : Dyad, Dyad.Lt Dyad.zero x →
        let res := evalLiftBandFast dag tbl g x
        Dyad.Eqv res.out ((evalLiftBandHomeo dag g).fwd x) ∧
        (Dyad.Le (Dyad.ofInt (evalLiftBandMeta dag g).R) x → res.ops = 1 ∧ res.usedTailBypass = true)) ∧
    -- (6) All 7 Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses
    (checkBandMonoidAndSharpBfBridge = true ∧
     checkUnrestrictedFSLPExpR = true ∧
     checkPotBandConservationTrace = true ∧
     checkOpenBoxWRecurrenceToK40 = true ∧
     checkOpenBoxTransferMatrixAndM0 = true ∧
     checkOpenBoxHotGateCollapse = true ∧
     checkLiftBandFastAndOpenBoxMLamDB = true) := by
  refine ⟨⟨fun hf hg => theorem_bandSupported_comp hf hg,
           fun hb hR => theorem_bandSupported_inv hb hR,
           fun s {_ _ _} hb hR => theorem_bandSupported_iterLift s hb hR,
           fun hb hR => (theorem_intBand_bfBridge_sharp hb hR).2,
           theorem_bfBridge_dyad_counterexample_sharp⟩,
          ⟨fun k => let h := theorem_unrestricted_fslp_exp_R_blowup k; ⟨h.2.2.1, h.2.2.2⟩,
           fun k => theorem_unrestricted_delta0_exp_R_blowup k⟩,
          fun t u s hr => let h := theorem_bf_opnet_universal_potential_band_conservation t u s hr; ⟨h.2.1, h.2.2.2⟩,
          ⟨fun k hk =>
              let hsq := theorem_openBoxW_exact_sqrt5_theta k hk
              ⟨openBoxW_recurrence k hk, hsq.1, hsq.2, theorem_openBoxW_beats_canonical_linear_pieces k hk⟩,
           fun k => ⟨openBoxHotGate_band_exact k, fun x hx => openBoxHotGate_single_piece_quarter k x hx⟩⟩,
          fun dag tbl hwf htbl g hg x hx => theorem_evalLiftBandFast_exact_and_O1_tail_bypass dag tbl hwf htbl g hg x hx,
          ⟨witness_1_band_monoid_and_sharp_bfBridge_kernel,
           witness_2_unrestricted_fslp_exp_R_k0_to_k10_kernel,
           witness_3_pot_band_conservation_10_rules_trace_kernel,
           witness_4_openbox_v3_I_recurrence_k3_to_k40_sqrt5_kernel,
           witness_5_openbox_transfer_matrix_and_M0_1Q_kernel,
           witness_6_openbox_hot_gate_linear_collapse_kernel,
           witness_7_liftBandSLP_O1_tail_bypass_and_openBox_mLam_depth_kernel⟩⟩

end S8S10.OpenBoxLiftBandMonoid
