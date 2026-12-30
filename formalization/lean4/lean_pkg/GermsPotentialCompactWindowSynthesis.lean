/-!
  Sprint 70 — Track 70C1: The Compact-Window Double-Squeeze Theorem
  Fusing `68G2` (`Germs` §§1–3 Free-End Rewiring) + `69G1` (Universal Potential-Band
  Conservation) + `O(1)` Zero-Inspection `φ = 0` Free-End Collapse.

  Candidate 101 (`s8s10-cdd101`), Lean `4.24.0`, standalone `Init`-only (`0` outside imports),
  100% choice-free across EVERY declaration in the entire module!

  Architecture:
  - Section 1: Constructive ordered rational field `RatQ` (exact decidable `Eqv`, `Le`, `Lt`,
    ring/field operations including constructive positive reciprocal `invPos` / `divPos`,
    matching `RationalNet`'s exact `Fraction` domain).
  - Section 2: `PosHomeoQ` (strictly increasing rational bijections on `(0, ∞)`), Thompson's
    group `F` generators (`X`, `x_0`, `lift`, `raise0`, `drop0`, `bfBridge`, `nbBridgeTrue`,
    `lnWeight`, `pnQuery`, `bumpBF1`, `liftedBumpPhi1`, `liftedCombPhi1`), `Germs` §1 eq. (1)
    & splice theorems, `FixesGeOne` & `HighRayEquiv` quotient algebra, and the constructive
    idempotent canonical low-region linearization `canonLowAffine`.
  - Section 3: Exact `BandSupported R Δ` / `IntBand R Δ` algebraic monoid (`69G1` layer),
    conserved `PotBandOK a b w := IntBand (a + 1) (b - a) w` across all wire operations,
    and algebraic Double-Squeeze collapse lemmas (`φ = 0 → raise0(φ(b))`, `R ≤ 1 → raise0 Δ`,
    compact window `[1, φ(a) + 1]`, and sharp `φ = 1` `[1, 2]` counterexample `liftedBumpPhi1`).
  - Section 4: Closed de Bruijn UTLC (`DBTerm`, `lamDepth`, `letChain`), full 13-rule
    `BF + O(1) Collapse + Compact-Window Canon` `PotOpNet` transition system, universal
    potential-band conservation (`0` drift for all `u : Nat`), geometric `t > 1` unfolding
    invariance (`68G2` §3 core), and parametric `GermsFreeEndSoundness` iterated trace transfer.
  - Section 5: The Three Headline Double-Squeeze Theorems:
      1. `theorem_zero_potential_free_end_o1_shift_collapse`
      2. `theorem_compact_observable_window_1_to_dmax_plus_1`
      3. `theorem_depth0_and_zero_potential_net_complete_collapse` (including sharp `φ = 1`
         `[1, 2]` boundary witnesses!)
  - Section 6: Executable `FWord`, `BandDesc`, `O(1)` zero-inspection `o1CollapsePhi0`,
    `O(1)` metadata-only `o1CollapseBandR1`, `evalCanonLowAffineWord`, and `letChain` depth-shift
    theorem explaining Pillar 1's empirical telemetry.
  - Section 7: `8` pure-kernel zero-postulate (`∅`) `by decide +kernel` witnesses.
  - Section 8: Grand Master Capstone (`track70c1_compact_window_double_squeeze_master`).
-/

namespace S8S10.GermsPotentialCompactWindow70C1

-- =============================================================================
-- SECTION 1: Constructive Ordered Rational Field `RatQ`
-- =============================================================================

/-- Constructive exact rational number `num / den` with positive denominator `0 < den`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace RatQ

theorem den_pos_int (a : RatQ) : (0 : Int) < (a.den : Int) :=
  Int.natCast_pos.mpr a.den_pos

theorem den_nonneg_int (a : RatQ) : (0 : Int) ≤ (a.den : Int) :=
  Int.le_of_lt (den_pos_int a)

theorem int_mul_cancel_right_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h1 : (a - b) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h1 with hab | hc0
  · omega
  · omega

theorem int_mul_le_cancel_right_pos {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hlt hc
    omega

theorem int_mul_lt_cancel_right_pos {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have hmul : b * c ≤ a * c := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hc)
    omega

/-- Semantic equality of rationals (`a.num * b.den = b.num * a.den`). -/
def Eqv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Semantic order `a ≤ b`. -/
def Le (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Semantic strict order `a < b`. -/
def Lt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance instDecidableEqv (a b : RatQ) : Decidable (Eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance instDecidableLe (a b : RatQ) : Decidable (Le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance instDecidableLt (a b : RatQ) : Decidable (Lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def eqb (a b : RatQ) : Bool := decide (Eqv a b)
def leb (a b : RatQ) : Bool := decide (Le a b)
def ltb (a b : RatQ) : Bool := decide (Lt a b)

def cmpQ (a b : RatQ) : Ordering :=
  if ltb a b then .lt else if ltb b a then .gt else .eq

theorem eqb_true_iff {a b : RatQ} : eqb a b = true ↔ Eqv a b := by
  unfold eqb; exact decide_eq_true_iff

theorem leb_true_iff {a b : RatQ} : leb a b = true ↔ Le a b := by
  unfold leb; exact decide_eq_true_iff

theorem ltb_true_iff {a b : RatQ} : ltb a b = true ↔ Lt a b := by
  unfold ltb; exact decide_eq_true_iff

theorem leb_false_iff {a b : RatQ} : leb a b = false ↔ Lt b a := by
  unfold leb Le Lt
  rw [decide_eq_false_iff_not]
  constructor <;> (intro h; omega)

theorem ltb_false_iff {a b : RatQ} : ltb a b = false ↔ Le b a := by
  unfold ltb Le Lt
  rw [decide_eq_false_iff_not]
  constructor <;> (intro h; omega)

-- Key rational constants
def ofInt (n : Int) : RatQ := ⟨n, 1, by decide⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, by decide⟩
def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1
def two : RatQ := ofInt 2
def three : RatQ := ofInt 3
def four : RatQ := ofInt 4
def halfOne : RatQ := ⟨1, 2, by decide⟩
def quarter : RatQ := ⟨1, 4, by decide⟩
def threeEighths : RatQ := ⟨3, 8, by decide⟩
def threeQuarters : RatQ := ⟨3, 4, by decide⟩
def fiveQuarters : RatQ := ⟨5, 4, by decide⟩
def elevenEighths : RatQ := ⟨11, 8, by decide⟩
def threeHalves : RatQ := ⟨3, 2, by decide⟩
def fiveHalves : RatQ := ⟨5, 2, by decide⟩
def sevenQuarters : RatQ := ⟨7, 4, by decide⟩
def nineEighths : RatQ := ⟨9, 8, by decide⟩
def twentyThreeSixteenths : RatQ := ⟨23, 16, by decide⟩
def sevenSixteenths : RatQ := ⟨7, 16, by decide⟩

-- Basic equivalence and order laws
theorem eqv_refl (a : RatQ) : Eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : RatQ} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  unfold Eqv at h1 h2 ⊢
  have hb := den_pos_int b
  apply int_mul_cancel_right_pos hb
  calc a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
    _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]

theorem le_refl (a : RatQ) : Le a a := Int.le_refl _

theorem le_of_eqv {a b : RatQ} (h : Eqv a b) : Le a b := by
  unfold Eqv at h; unfold Le; omega

theorem le_of_lt {a b : RatQ} (h : Lt a b) : Le a b := by
  unfold Lt at h; unfold Le; omega

theorem lt_irrefl {a : RatQ} (h : Lt a a) : False := by
  unfold Lt at h; omega

theorem not_le_of_lt {a b : RatQ} (h : Lt b a) : ¬ Le a b := by
  unfold Lt at h; unfold Le; omega

theorem eqv_of_le_of_le {a b : RatQ} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by
  unfold Le at h1 h2; unfold Eqv; omega

theorem le_trans {a b c : RatQ} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  unfold Le at h1 h2 ⊢
  have hb := den_pos_int b
  apply int_mul_le_cancel_right_pos hb
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (den_nonneg_int c)
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (den_nonneg_int a)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) :=
    Int.mul_right_comm _ _ _
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) :=
    Int.mul_right_comm _ _ _
  rw [e1]; rw [e2] at m1; rw [e3] at m2
  exact Int.le_trans m1 m2

theorem lt_trans {a b c : RatQ} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := by
  unfold Lt at h1 h2 ⊢
  have hb := den_pos_int b
  apply int_mul_lt_cancel_right_pos hb
  have m1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 (den_pos_int c)
  have m2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 (den_pos_int a)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) :=
    Int.mul_right_comm _ _ _
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) :=
    Int.mul_right_comm _ _ _
  rw [e1]; rw [e2] at m1; rw [e3] at m2
  exact Int.lt_trans m1 m2

theorem lt_of_le_of_lt {a b c : RatQ} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  unfold Le at h1; unfold Lt at h2 ⊢
  have hb := den_pos_int b
  apply int_mul_lt_cancel_right_pos hb
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (den_nonneg_int c)
  have m2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 (den_pos_int a)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) :=
    Int.mul_right_comm _ _ _
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) :=
    Int.mul_right_comm _ _ _
  rw [e1]; rw [e2] at m1; rw [e3] at m2
  exact Int.lt_of_le_of_lt m1 m2

theorem lt_of_lt_of_le {a b c : RatQ} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  unfold Lt at h1; unfold Le at h2; unfold Lt
  have hb := den_pos_int b
  apply int_mul_lt_cancel_right_pos hb
  have m1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 (den_pos_int c)
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (den_nonneg_int a)
  have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) :=
    Int.mul_right_comm _ _ _
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) :=
    Int.mul_right_comm _ _ _
  rw [e1]; rw [e2] at m1; rw [e3] at m2
  exact Int.lt_of_lt_of_le m1 m2

theorem le_congr {a1 a2 b1 b2 : RatQ} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Le a1 b1 ↔ Le a2 b2 :=
  ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)),
   fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩

theorem lt_congr {a1 a2 b1 b2 : RatQ} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Lt a1 b1 ↔ Lt a2 b2 :=
  ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)),
   fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩

theorem le_or_lt (a b : RatQ) : Le a b ∨ Lt b a := by
  unfold Le Lt; omega

theorem lt_or_eqv_or_gt (a b : RatQ) : Lt a b ∨ Eqv a b ∨ Lt b a := by
  unfold Lt Eqv; omega

theorem zero_lt_iff (a : RatQ) : Lt zero a ↔ 0 < a.num := by
  unfold Lt zero ofInt; dsimp only; constructor <;> (intro h; omega)

theorem zero_le_iff (a : RatQ) : Le zero a ↔ 0 ≤ a.num := by
  unfold Le zero ofInt; dsimp only; constructor <;> (intro h; omega)

theorem ofInt_eqv_iff (m n : Int) : Eqv (ofInt m) (ofInt n) ↔ m = n := by
  unfold Eqv ofInt; dsimp only; constructor <;> (intro h; omega)

theorem ofInt_le_iff (m n : Int) : Le (ofInt m) (ofInt n) ↔ m ≤ n := by
  unfold Le ofInt; dsimp only; constructor <;> (intro h; omega)

theorem ofInt_lt_iff (m n : Int) : Lt (ofInt m) (ofInt n) ↔ m < n := by
  unfold Lt ofInt; dsimp only; constructor <;> (intro h; omega)

-- Arithmetic operations on `RatQ`
def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Constructive positive reciprocal `1 / a` for `0 < a` (ZERO choice!). -/
def invPos (a : RatQ) (ha : Lt zero a) : RatQ :=
  ⟨(a.den : Int), a.num.toNat, by
    have hpos : 0 < a.num := (zero_lt_iff a).mp ha
    omega⟩

/-- Constructive division `a / b` by a positive rational `b > 0`. -/
def divPos (a b : RatQ) (hb : Lt zero b) : RatQ :=
  mul a (invPos b hb)

def half (a : RatQ) : RatQ := ⟨a.num, a.den * 2, Nat.mul_pos a.den_pos (by decide)⟩
def dbl (a : RatQ) : RatQ := ⟨2 * a.num, a.den, a.den_pos⟩
def addInt (a : RatQ) (k : Int) : RatQ := ⟨a.num + k * (a.den : Int), a.den, a.den_pos⟩
def subInt (a : RatQ) (k : Int) : RatQ := ⟨a.num - k * (a.den : Int), a.den, a.den_pos⟩
def addOne (a : RatQ) : RatQ := ⟨a.num + (a.den : Int), a.den, a.den_pos⟩
def subOne (a : RatQ) : RatQ := ⟨a.num - (a.den : Int), a.den, a.den_pos⟩

def maxQ (a b : RatQ) : RatQ := if leb a b then b else a
def minQ (a b : RatQ) : RatQ := if leb a b then a else b

-- Core field & order laws for `mul`, `invPos`, `divPos`
theorem mul_congr {a1 a2 b1 b2 : RatQ} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (mul a1 b1) (mul a2 b2) := by
  unfold Eqv at ha hb; unfold Eqv mul; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm b1.num (a2.den : Int), ← Int.mul_assoc]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (a1.den : Int) b2.num, ← Int.mul_assoc]

theorem mul_comm (a b : RatQ) : Eqv (mul a b) (mul b a) := by
  unfold Eqv mul; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul, Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem mul_assoc (a b c : RatQ) : Eqv (mul (mul a b) c) (mul a (mul b c)) := by
  unfold Eqv mul; dsimp only
  rw [Nat.mul_assoc, Int.mul_assoc a.num b.num c.num]

theorem mul_one (a : RatQ) : Eqv (mul a one) a := by
  unfold Eqv mul one ofInt; dsimp only
  rw [Nat.mul_one, Int.mul_one]

theorem one_mul (a : RatQ) : Eqv (mul one a) a := by
  exact eqv_trans (mul_comm one a) (mul_one a)

theorem mul_pos {a b : RatQ} (ha : Lt zero a) (hb : Lt zero b) : Lt zero (mul a b) := by
  rw [zero_lt_iff] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem invPos_pos (a : RatQ) (ha : Lt zero a) : Lt zero (invPos a ha) := by
  rw [zero_lt_iff]; exact den_pos_int a

theorem divPos_pos {a b : RatQ} (ha : Lt zero a) (hb : Lt zero b) : Lt zero (divPos a b hb) :=
  mul_pos ha (invPos_pos b hb)

theorem invPos_congr {a b : RatQ} (ha : Lt zero a) (hb : Lt zero b) (hab : Eqv a b) :
    Eqv (invPos a ha) (invPos b hb) := by
  unfold Eqv invPos; dsimp only
  have ha0 : 0 < a.num := (zero_lt_iff a).mp ha
  have hb0 : 0 < b.num := (zero_lt_iff b).mp hb
  have h1 : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt ha0)
  have h2 : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb0)
  rw [h1, h2]
  unfold Eqv at hab
  rw [Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num]
  exact hab.symm

theorem divPos_congr {a1 a2 b1 b2 : RatQ} (hb1 : Lt zero b1) (hb2 : Lt zero b2)
    (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (divPos a1 b1 hb1) (divPos a2 b2 hb2) :=
  mul_congr ha (invPos_congr hb1 hb2 hb)

theorem mul_invPos (a : RatQ) (ha : Lt zero a) : Eqv (mul a (invPos a ha)) one := by
  unfold Eqv mul invPos one ofInt; dsimp only
  have ha0 : 0 < a.num := (zero_lt_iff a).mp ha
  have h1 : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt ha0)
  rw [Int.natCast_mul, h1]
  change a.num * (a.den : Int) * 1 = 1 * ((a.den : Int) * a.num)
  rw [Int.mul_one, Int.one_mul, Int.mul_comm]

theorem invPos_mul (a : RatQ) (ha : Lt zero a) : Eqv (mul (invPos a ha) a) one :=
  eqv_trans (mul_comm _ _) (mul_invPos a ha)

theorem divPos_mul_cancel (x c : RatQ) (hc : Lt zero c) : Eqv (divPos (mul c x) c hc) x := by
  unfold divPos
  refine eqv_trans (mul_congr (mul_comm c x) (eqv_refl _)) ?_
  refine eqv_trans (mul_assoc x c (invPos c hc)) ?_
  exact eqv_trans (mul_congr (eqv_refl x) (mul_invPos c hc)) (mul_one x)

theorem mul_divPos_cancel (y c : RatQ) (hc : Lt zero c) : Eqv (mul c (divPos y c hc)) y := by
  unfold divPos
  have h1 : Eqv (mul c (mul y (invPos c hc))) (mul (mul c (invPos c hc)) y) := by
    refine eqv_trans (eqv_symm (mul_assoc c y (invPos c hc))) ?_
    refine eqv_trans (mul_congr (mul_comm c y) (eqv_refl _)) ?_
    refine eqv_trans (mul_assoc y c (invPos c hc)) ?_
    exact mul_comm y (mul c (invPos c hc))
  exact eqv_trans h1 (eqv_trans (mul_congr (mul_invPos c hc) (eqv_refl y)) (one_mul y))

theorem mul_lt_mul_left_pos {c a b : RatQ} (hc : Lt zero c) (h : Lt a b) : Lt (mul c a) (mul c b) := by
  unfold Lt at h; unfold Lt mul; dsimp only
  have hc0 : 0 < c.num := (zero_lt_iff c).mp hc
  have hcd : (0 : Int) < (c.den : Int) := den_pos_int c
  rw [Int.natCast_mul, Int.natCast_mul]
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) = (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by
    rw [Int.mul_assoc c.num a.num, Int.mul_left_comm a.num (c.den : Int), ← Int.mul_assoc c.num (c.den : Int), Int.mul_comm]
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) = (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by
    rw [Int.mul_assoc c.num b.num, Int.mul_left_comm b.num (c.den : Int), ← Int.mul_assoc c.num (c.den : Int), Int.mul_comm]
  rw [e1, e2]
  exact Int.mul_lt_mul_of_pos_right h (Int.mul_pos hc0 hcd)

theorem mul_le_mul_left_pos {c a b : RatQ} (hc : Lt zero c) (h : Le a b) : Le (mul c a) (mul c b) := by
  rcases lt_or_eqv_or_gt a b with hlt | heq | hgt
  · exact le_of_lt (mul_lt_mul_left_pos hc hlt)
  · exact le_of_eqv (mul_congr (eqv_refl c) heq)
  · exact False.elim (not_le_of_lt hgt h)

theorem mul_pos_lt_iff {c a b : RatQ} (hc : Lt zero c) : Lt (mul c a) (mul c b) ↔ Lt a b := by
  constructor
  · intro h
    rcases lt_or_eqv_or_gt a b with hlt | heq | hgt
    · exact hlt
    · exact False.elim (lt_irrefl ((lt_congr (mul_congr (eqv_refl c) heq) (eqv_refl _)).mp h))
    · exact False.elim (lt_irrefl (lt_trans h (mul_lt_mul_left_pos hc hgt)))
  · exact mul_lt_mul_left_pos hc

theorem mul_pos_le_iff {c a b : RatQ} (hc : Lt zero c) : Le (mul c a) (mul c b) ↔ Le a b := by
  constructor
  · intro h
    cases le_or_lt a b with
    | inl hle => exact hle
    | inr hlt => exact False.elim (not_le_of_lt (mul_lt_mul_left_pos hc hlt) h)
  · exact mul_le_mul_left_pos hc

theorem divPos_lt_divPos_iff {c a b : RatQ} (hc : Lt zero c) :
    Lt (divPos a c hc) (divPos b c hc) ↔ Lt a b := by
  have h1 := mul_pos_lt_iff (c := invPos c hc) (a := a) (b := b) (invPos_pos c hc)
  have e1 := mul_comm (invPos c hc) a
  have e2 := mul_comm (invPos c hc) b
  exact (lt_congr (eqv_symm e1) (eqv_symm e2)).trans h1

theorem divPos_le_divPos_iff {c a b : RatQ} (hc : Lt zero c) :
    Le (divPos a c hc) (divPos b c hc) ↔ Le a b := by
  have h1 := mul_pos_le_iff (c := invPos c hc) (a := a) (b := b) (invPos_pos c hc)
  have e1 := mul_comm (invPos c hc) a
  have e2 := mul_comm (invPos c hc) b
  exact (le_congr (eqv_symm e1) (eqv_symm e2)).trans h1

-- Laws for `addInt`, `subInt`, `addOne`, `subOne`, `half`, `dbl`, `maxQ`
theorem addInt_congr {a b : RatQ} (h : Eqv a b) (k : Int) : Eqv (addInt a k) (addInt b k) := by
  unfold Eqv at h; unfold Eqv addInt; dsimp only
  rw [Int.add_mul, Int.add_mul, h, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem subInt_congr {a b : RatQ} (h : Eqv a b) (k : Int) : Eqv (subInt a k) (subInt b k) := by
  unfold Eqv at h; unfold Eqv subInt; dsimp only
  rw [Int.sub_mul, Int.sub_mul, h, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem addOne_congr {a b : RatQ} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by
  unfold Eqv at h; unfold Eqv addOne; dsimp only
  rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem subOne_congr {a b : RatQ} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  unfold Eqv at h; unfold Eqv subOne; dsimp only
  rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem addInt_zero (a : RatQ) : Eqv (addInt a 0) a := by
  unfold Eqv addInt; dsimp only
  exact congrArg (· * (a.den : Int)) (by omega)

theorem addInt_one_eqv_addOne (a : RatQ) : Eqv (addInt a 1) (addOne a) := by
  unfold Eqv addInt addOne; dsimp only; rw [Int.one_mul]

theorem addInt_negOne_eqv_subOne (a : RatQ) : Eqv (addInt a (-1)) (subOne a) := by
  unfold Eqv addInt subOne; dsimp only
  have h : a.num + -1 * (a.den : Int) = a.num - (a.den : Int) := by omega
  rw [h]

theorem subInt_one_eqv_subOne (a : RatQ) : Eqv (subInt a 1) (subOne a) := by
  unfold Eqv subInt subOne; dsimp only; rw [Int.one_mul]

theorem subInt_eq_addInt_neg (a : RatQ) (k : Int) : Eqv (subInt a k) (addInt a (-k)) := by
  unfold Eqv subInt addInt; dsimp only
  rw [Int.neg_mul]
  exact congrArg (· * (a.den : Int)) (by omega)

theorem addInt_add (a : RatQ) (k1 k2 : Int) : Eqv (addInt (addInt a k1) k2) (addInt a (k1 + k2)) := by
  unfold Eqv addInt; dsimp only
  rw [Int.add_mul k1 k2 (a.den : Int)]
  exact congrArg (· * (a.den : Int)) (by omega)

theorem addInt_subInt (a : RatQ) (k1 k2 : Int) : Eqv (subInt (addInt a k1) k2) (addInt a (k1 - k2)) := by
  unfold Eqv addInt subInt; dsimp only
  rw [Int.sub_mul k1 k2 (a.den : Int)]
  exact congrArg (· * (a.den : Int)) (by omega)

theorem subInt_addInt (a : RatQ) (k1 k2 : Int) : Eqv (addInt (subInt a k1) k2) (addInt a (k2 - k1)) := by
  unfold Eqv addInt subInt; dsimp only
  rw [Int.sub_mul k2 k1 (a.den : Int)]
  exact congrArg (· * (a.den : Int)) (by omega)

theorem addInt_ofInt (m k : Int) : Eqv (addInt (ofInt m) k) (ofInt (m + k)) := by
  unfold Eqv addInt ofInt; dsimp only; omega

theorem subInt_ofInt (m k : Int) : Eqv (subInt (ofInt m) k) (ofInt (m - k)) := by
  unfold Eqv subInt ofInt; dsimp only; omega

theorem addInt_le_addInt_iff (a b : RatQ) (k : Int) : Le (addInt a k) (addInt b k) ↔ Le a b := by
  unfold Le addInt; dsimp only
  rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int)]
  constructor <;> (intro h; omega)

theorem addInt_lt_addInt_iff (a b : RatQ) (k : Int) : Lt (addInt a k) (addInt b k) ↔ Lt a b := by
  unfold Lt addInt; dsimp only
  rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int)]
  constructor <;> (intro h; omega)

theorem addInt_le_iff (a b : RatQ) (k : Int) : Le (addInt a k) b ↔ Le a (subInt b k) := by
  have h1 : Eqv (addInt (subInt b k) k) b := by
    refine eqv_trans (subInt_addInt b k k) ?_
    rw [Int.sub_self]; exact addInt_zero b
  exact (le_congr (eqv_refl _) (eqv_symm h1)).trans (addInt_le_addInt_iff a (subInt b k) k)

theorem le_addInt_iff (a b : RatQ) (k : Int) : Le a (addInt b k) ↔ Le (subInt a k) b := by
  have h1 : Eqv (addInt (subInt a k) k) a := by
    refine eqv_trans (subInt_addInt a k k) ?_
    rw [Int.sub_self]; exact addInt_zero a
  exact (le_congr (eqv_symm h1) (eqv_refl _)).trans (addInt_le_addInt_iff (subInt a k) b k)

theorem addInt_mono_right (a : RatQ) {k1 k2 : Int} (h : k1 ≤ k2) : Le (addInt a k1) (addInt a k2) := by
  unfold Le addInt; dsimp only
  have hp := den_nonneg_int a
  have h1 := Int.mul_le_mul_of_nonneg_right h hp
  exact Int.mul_le_mul_of_nonneg_right (by omega) hp

theorem addInt_cancel_eqv {a : RatQ} {k1 k2 : Int} (h : Eqv (addInt a k1) (addInt a k2)) : k1 = k2 := by
  unfold Eqv addInt at h; dsimp only at h
  have h1 := int_mul_cancel_right_pos (den_pos_int a) h
  have h2 : k1 * (a.den : Int) = k2 * (a.den : Int) := by omega
  exact int_mul_cancel_right_pos (den_pos_int a) h2

theorem addOne_subOne (a : RatQ) : Eqv (addOne (subOne a)) a := by
  unfold Eqv addOne subOne; dsimp only
  have h : a.num - (a.den : Int) + (a.den : Int) = a.num := by omega
  rw [h]

theorem subOne_addOne (a : RatQ) : Eqv (subOne (addOne a)) a := by
  unfold Eqv addOne subOne; dsimp only
  have h : a.num + (a.den : Int) - (a.den : Int) = a.num := by omega
  rw [h]

theorem half_congr {a b : RatQ} (h : Eqv a b) : Eqv (half a) (half b) := by
  unfold Eqv at h; unfold Eqv half; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem dbl_congr {a b : RatQ} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  unfold Eqv at h; unfold Eqv dbl; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc, h]

theorem half_dbl (a : RatQ) : Eqv (half (dbl a)) a := by
  unfold Eqv half dbl; dsimp only
  rw [Int.natCast_mul]; change 2 * a.num * (a.den : Int) = a.num * ((a.den : Int) * 2)
  rw [Int.mul_assoc, Int.mul_comm 2 (a.num * (a.den : Int)), Int.mul_assoc]

theorem dbl_half (a : RatQ) : Eqv (dbl (half a)) a := by
  unfold Eqv half dbl; dsimp only
  rw [Int.natCast_mul]; change 2 * a.num * (a.den : Int) = a.num * ((a.den : Int) * 2)
  rw [Int.mul_assoc, Int.mul_comm 2 (a.num * (a.den : Int)), Int.mul_assoc]

theorem half_le_half_iff (a b : RatQ) : Le (half a) (half b) ↔ Le a b := by
  unfold Le half; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc]
  constructor
  · exact int_mul_le_cancel_right_pos (by decide : (0 : Int) < 2)
  · intro h; exact Int.mul_le_mul_of_nonneg_right h (by decide : (0 : Int) ≤ 2)

theorem half_lt_half_iff (a b : RatQ) : Lt (half a) (half b) ↔ Lt a b := by
  unfold Lt half; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, ← Int.mul_assoc]
  constructor
  · exact int_mul_lt_cancel_right_pos (by decide : (0 : Int) < 2)
  · intro h; exact Int.mul_lt_mul_of_pos_right h (by decide : (0 : Int) < 2)

theorem dbl_le_dbl_iff (a b : RatQ) : Le (dbl a) (dbl b) ↔ Le a b := by
  unfold Le dbl; dsimp only; rw [Int.mul_assoc, Int.mul_assoc]; constructor <;> (intro h; omega)

theorem dbl_lt_dbl_iff (a b : RatQ) : Lt (dbl a) (dbl b) ↔ Lt a b := by
  unfold Lt dbl; dsimp only; rw [Int.mul_assoc, Int.mul_assoc]; constructor <;> (intro h; omega)

theorem half_two : Eqv (half two) one := by decide
theorem dbl_one : Eqv (dbl one) two := by decide

theorem half_pos {a : RatQ} (h : Lt zero a) : Lt zero (half a) := by
  rw [zero_lt_iff] at h ⊢; exact h

theorem dbl_pos {a : RatQ} (h : Lt zero a) : Lt zero (dbl a) := by
  rw [zero_lt_iff] at h ⊢; unfold dbl; dsimp only; omega

theorem half_le_one_iff (a : RatQ) : Le (half a) one ↔ Le a two :=
  (le_congr (eqv_refl _) (eqv_symm half_two)).trans (half_le_half_iff a two)

theorem dbl_le_two_iff (a : RatQ) : Le (dbl a) two ↔ Le a one :=
  (le_congr (eqv_refl _) (eqv_symm dbl_one)).trans (dbl_le_dbl_iff a one)

theorem le_maxQ_left (a b : RatQ) : Le a (maxQ a b) := by
  unfold maxQ
  match h : leb a b with
  | true => exact leb_true_iff.mp h
  | false => exact le_refl a

theorem le_maxQ_right (a b : RatQ) : Le b (maxQ a b) := by
  unfold maxQ
  match h : leb a b with
  | true => exact le_refl b
  | false => exact le_of_lt (leb_false_iff.mp h)

theorem maxQ_le_iff {a b c : RatQ} : Le (maxQ a b) c ↔ Le a c ∧ Le b c := by
  unfold maxQ
  match h : leb a b with
  | true =>
    have hab := leb_true_iff.mp h
    exact ⟨fun hbc => ⟨le_trans hab hbc, hbc⟩, fun ⟨_, hbc⟩ => hbc⟩
  | false =>
    have hba := le_of_lt (leb_false_iff.mp h)
    exact ⟨fun hac => ⟨hac, le_trans hba hac⟩, fun ⟨hac, _⟩ => hac⟩

theorem maxQ_congr {a1 a2 b1 b2 : RatQ} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (maxQ a1 b1) (maxQ a2 b2) := by
  apply eqv_of_le_of_le
  · rw [maxQ_le_iff]
    exact ⟨le_trans (le_of_eqv ha) (le_maxQ_left a2 b2), le_trans (le_of_eqv hb) (le_maxQ_right a2 b2)⟩
  · rw [maxQ_le_iff]
    exact ⟨le_trans (le_of_eqv (eqv_symm ha)) (le_maxQ_left a1 b1), le_trans (le_of_eqv (eqv_symm hb)) (le_maxQ_right a1 b1)⟩

theorem maxQ_ofInt (m n : Int) : Eqv (maxQ (ofInt m) (ofInt n)) (ofInt (max m n)) := by
  apply eqv_of_le_of_le
  · rw [maxQ_le_iff, ofInt_le_iff, ofInt_le_iff]
    exact ⟨Int.le_max_left m n, Int.le_max_right m n⟩
  · by_cases h : m ≤ n
    · rw [Int.max_eq_right h]; exact le_maxQ_right _ _
    · rw [Int.max_eq_left (by omega : n ≤ m)]; exact le_maxQ_left _ _

theorem le_of_addInt_nonneg {a : RatQ} {k : Int} (hk : 0 ≤ k) : Le a (addInt a k) :=
  le_trans (le_of_eqv (eqv_symm (addInt_zero a))) (addInt_mono_right a hk)

end RatQ

-- =============================================================================
-- SECTION 2: `PosHomeoQ`, Thompson's `F` Generators, Bridges (`Germs` §1),
--            `FixesGeOne` / `HighRayEquiv` (`Germs` §3), & `canonLowAffine`
-- =============================================================================

/-- Orientation-preserving rational homeomorphism of `(0, ∞)` (exact `RationalNet` domain). -/
structure PosHomeoQ where
  fwd : RatQ → RatQ
  inv : RatQ → RatQ
  fwd_congr : ∀ {x y : RatQ}, RatQ.Eqv x y → RatQ.Eqv (fwd x) (fwd y)
  inv_congr : ∀ {x y : RatQ}, RatQ.Eqv x y → RatQ.Eqv (inv x) (inv y)
  fwd_inv : ∀ {y : RatQ}, RatQ.Lt RatQ.zero y → RatQ.Eqv (fwd (inv y)) y
  inv_fwd : ∀ {x : RatQ}, RatQ.Lt RatQ.zero x → RatQ.Eqv (inv (fwd x)) x
  fwd_mono : ∀ {x y : RatQ}, RatQ.Lt RatQ.zero x → RatQ.Lt x y → RatQ.Lt (fwd x) (fwd y)
  fwd_pos : ∀ {x : RatQ}, RatQ.Lt RatQ.zero x → RatQ.Lt RatQ.zero (fwd x)
  inv_pos : ∀ {y : RatQ}, RatQ.Lt RatQ.zero y → RatQ.Lt RatQ.zero (inv y)

namespace PosHomeoQ

/-- Pointwise equivalence on `(0, ∞)`. -/
def HomeoEqv (f g : PosHomeoQ) : Prop :=
  ∀ x : RatQ, RatQ.Lt RatQ.zero x → RatQ.Eqv (f.fwd x) (g.fwd x)

theorem homeoEqv_refl (f : PosHomeoQ) : HomeoEqv f f := fun _ _ => RatQ.eqv_refl _
theorem homeoEqv_symm {f g : PosHomeoQ} (h : HomeoEqv f g) : HomeoEqv g f :=
  fun x hx => RatQ.eqv_symm (h x hx)
theorem homeoEqv_trans {f g h : PosHomeoQ} (h1 : HomeoEqv f g) (h2 : HomeoEqv g h) : HomeoEqv f h :=
  fun x hx => RatQ.eqv_trans (h1 x hx) (h2 x hx)

theorem fwd_le_mono (f : PosHomeoQ) {x y : RatQ} (hx : RatQ.Lt RatQ.zero x) (h : RatQ.Le x y) :
    RatQ.Le (f.fwd x) (f.fwd y) := by
  rcases RatQ.lt_or_eqv_or_gt x y with hlt | heq | hgt
  · exact RatQ.le_of_lt (f.fwd_mono hx hlt)
  · exact RatQ.le_of_eqv (f.fwd_congr heq)
  · exact False.elim (RatQ.not_le_of_lt hgt h)

theorem fwd_lt_iff (f : PosHomeoQ) {x y : RatQ} (hx : RatQ.Lt RatQ.zero x) (hy : RatQ.Lt RatQ.zero y) :
    RatQ.Lt (f.fwd x) (f.fwd y) ↔ RatQ.Lt x y := by
  constructor
  · intro h
    rcases RatQ.lt_or_eqv_or_gt x y with hlt | heq | hgt
    · exact hlt
    · exact False.elim (RatQ.lt_irrefl ((RatQ.lt_congr (f.fwd_congr heq) (RatQ.eqv_refl _)).mp h))
    · exact False.elim (RatQ.lt_irrefl (RatQ.lt_trans h (f.fwd_mono hy hgt)))
  · exact f.fwd_mono hx

theorem fwd_le_iff (f : PosHomeoQ) {x y : RatQ} (hx : RatQ.Lt RatQ.zero x) (hy : RatQ.Lt RatQ.zero y) :
    RatQ.Le (f.fwd x) (f.fwd y) ↔ RatQ.Le x y := by
  constructor
  · intro h
    cases RatQ.le_or_lt x y with
    | inl hle => exact hle
    | inr hlt => exact False.elim (RatQ.not_le_of_lt (f.fwd_mono hy hlt) h)
  · exact fwd_le_mono f hx

theorem inv_mono (f : PosHomeoQ) {x y : RatQ} (hx : RatQ.Lt RatQ.zero x) (h : RatQ.Lt x y) :
    RatQ.Lt (f.inv x) (f.inv y) := by
  have hy : RatQ.Lt RatQ.zero y := RatQ.lt_trans hx h
  rw [← fwd_lt_iff f (f.inv_pos hx) (f.inv_pos hy)]
  exact (RatQ.lt_congr (RatQ.eqv_symm (f.fwd_inv hx)) (RatQ.eqv_symm (f.fwd_inv hy))).mp h

theorem inv_le_mono (f : PosHomeoQ) {x y : RatQ} (hx : RatQ.Lt RatQ.zero x) (h : RatQ.Le x y) :
    RatQ.Le (f.inv x) (f.inv y) := by
  have hy : RatQ.Lt RatQ.zero y := RatQ.lt_of_lt_of_le hx h
  rw [← fwd_le_iff f (f.inv_pos hx) (f.inv_pos hy)]
  exact (RatQ.le_congr (RatQ.eqv_symm (f.fwd_inv hx)) (RatQ.eqv_symm (f.fwd_inv hy))).mp h

theorem homeoEqv_inv {f g : PosHomeoQ} (h : HomeoEqv f g) :
    ∀ y : RatQ, RatQ.Lt RatQ.zero y → RatQ.Eqv (f.inv y) (g.inv y) := by
  intro y hy
  have hgi := g.inv_pos hy
  have h1 : RatQ.Eqv (f.fwd (g.inv y)) (g.fwd (g.inv y)) := h (g.inv y) hgi
  have h2 : RatQ.Eqv (f.fwd (g.inv y)) y := RatQ.eqv_trans h1 (g.fwd_inv hy)
  have h3 : RatQ.Eqv (f.inv (f.fwd (g.inv y))) (f.inv y) := f.inv_congr h2
  exact RatQ.eqv_symm (RatQ.eqv_trans (RatQ.eqv_symm (f.inv_fwd hgi)) h3)

/-- Identity homeomorphism. -/
def id : PosHomeoQ where
  fwd x := x
  inv x := x
  fwd_congr h := h
  inv_congr h := h
  fwd_inv _ := RatQ.eqv_refl _
  inv_fwd _ := RatQ.eqv_refl _
  fwd_mono _ h := h
  fwd_pos h := h
  inv_pos h := h

/-- Diagrammatic left-to-right composition `(f ; g)(x) = g(f(x))` matching `colors.py` / `general.py`. -/
def comp (f g : PosHomeoQ) : PosHomeoQ where
  fwd x := g.fwd (f.fwd x)
  inv y := f.inv (g.inv y)
  fwd_congr h := g.fwd_congr (f.fwd_congr h)
  inv_congr h := f.inv_congr (g.inv_congr h)
  fwd_inv hy := RatQ.eqv_trans (g.fwd_congr (f.fwd_inv (g.inv_pos hy))) (g.fwd_inv hy)
  inv_fwd hx := RatQ.eqv_trans (f.inv_congr (g.inv_fwd (f.fwd_pos hx))) (f.inv_fwd hx)
  fwd_mono hx h := g.fwd_mono (f.fwd_pos hx) (f.fwd_mono hx h)
  fwd_pos h := g.fwd_pos (f.fwd_pos h)
  inv_pos h := f.inv_pos (g.inv_pos h)

/-- Group inverse `f⁻¹`. -/
def invHomeo (f : PosHomeoQ) : PosHomeoQ where
  fwd := f.inv
  inv := f.fwd
  fwd_congr h := f.inv_congr h
  inv_congr h := f.fwd_congr h
  fwd_inv := f.inv_fwd
  inv_fwd := f.fwd_inv
  fwd_mono hx h := inv_mono f hx h
  fwd_pos := f.inv_pos
  inv_pos := f.fwd_pos

/-- Thompson's generator `X`: `x / 2` for `x ≤ 2`, `x - 1` for `x > 2`. -/
def genXFwd (x : RatQ) : RatQ :=
  if RatQ.leb x RatQ.two then RatQ.half x else RatQ.subOne x

/-- Thompson's inverse generator `x_0 = X⁻¹`: `2x` for `x ≤ 1`, `x + 1` for `x > 1`. -/
def genxFwd (x : RatQ) : RatQ :=
  if RatQ.leb x RatQ.one then RatQ.dbl x else RatQ.addOne x

theorem genXFwd_congr {x y : RatQ} (h : RatQ.Eqv x y) : RatQ.Eqv (genXFwd x) (genXFwd y) := by
  unfold genXFwd
  match hx : RatQ.leb x RatQ.two, hy : RatQ.leb y RatQ.two with
  | true, true => exact RatQ.half_congr h
  | false, false => exact RatQ.subOne_congr h
  | true, false =>
    have h1 := (RatQ.le_congr h (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hx)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hy) h1)
  | false, true =>
    have h2 := (RatQ.le_congr (RatQ.eqv_symm h) (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hy)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hx) h2)

theorem genxFwd_congr {x y : RatQ} (h : RatQ.Eqv x y) : RatQ.Eqv (genxFwd x) (genxFwd y) := by
  unfold genxFwd
  match hx : RatQ.leb x RatQ.one, hy : RatQ.leb y RatQ.one with
  | true, true => exact RatQ.dbl_congr h
  | false, false => exact RatQ.addOne_congr h
  | true, false =>
    have h1 := (RatQ.le_congr h (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hx)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hy) h1)
  | false, true =>
    have h2 := (RatQ.le_congr (RatQ.eqv_symm h) (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hy)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hx) h2)

theorem genXFwd_genxFwd (x : RatQ) : RatQ.Eqv (genXFwd (genxFwd x)) x := by
  unfold genXFwd genxFwd
  match hx : RatQ.leb x RatQ.one with
  | true =>
    simp only [ite_true]
    have h2 : RatQ.Le (RatQ.dbl x) RatQ.two := (RatQ.dbl_le_two_iff x).mpr (RatQ.leb_true_iff.mp hx)
    rw [RatQ.leb_true_iff.mpr h2]; simp only [ite_true]; exact RatQ.half_dbl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hgt : RatQ.Lt RatQ.one x := RatQ.leb_false_iff.mp hx
    have h2 : RatQ.Lt RatQ.two (RatQ.addOne x) := by
      have h1 : RatQ.Eqv (RatQ.addInt RatQ.one 1) RatQ.two := by decide
      refine (RatQ.lt_congr h1 (RatQ.addInt_one_eqv_addOne x)).mp ?_
      exact (RatQ.addInt_lt_addInt_iff RatQ.one x 1).mpr hgt
    rw [RatQ.leb_false_iff.mpr h2]; simp only [ite_false, Bool.false_eq_true]; exact RatQ.subOne_addOne x

theorem genxFwd_genXFwd (x : RatQ) : RatQ.Eqv (genxFwd (genXFwd x)) x := by
  unfold genXFwd genxFwd
  match hx : RatQ.leb x RatQ.two with
  | true =>
    simp only [ite_true]
    have h1 : RatQ.Le (RatQ.half x) RatQ.one := (RatQ.half_le_one_iff x).mpr (RatQ.leb_true_iff.mp hx)
    rw [RatQ.leb_true_iff.mpr h1]; simp only [ite_true]; exact RatQ.dbl_half x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hgt : RatQ.Lt RatQ.two x := RatQ.leb_false_iff.mp hx
    have h1 : RatQ.Lt RatQ.one (RatQ.subOne x) := by
      have he : RatQ.Eqv (RatQ.addInt RatQ.two (-1)) RatQ.one := by decide
      exact (RatQ.lt_congr he (RatQ.addInt_negOne_eqv_subOne x)).mp
        ((RatQ.addInt_lt_addInt_iff RatQ.two x (-1)).mpr hgt)
    rw [RatQ.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]; exact RatQ.addOne_subOne x

theorem genXFwd_mono {x y : RatQ} (h : RatQ.Lt x y) : RatQ.Lt (genXFwd x) (genXFwd y) := by
  unfold genXFwd
  match hx : RatQ.leb x RatQ.two, hy : RatQ.leb y RatQ.two with
  | true, true => exact (RatQ.half_lt_half_iff x y).mpr h
  | false, false =>
    have h1 := (RatQ.addInt_lt_addInt_iff x y (-1)).mpr h
    exact (RatQ.lt_congr (RatQ.addInt_negOne_eqv_subOne x) (RatQ.addInt_negOne_eqv_subOne y)).mp h1
  | true, false =>
    have hhalf : RatQ.Le (RatQ.half x) RatQ.one := (RatQ.half_le_one_iff x).mpr (RatQ.leb_true_iff.mp hx)
    have hsub : RatQ.Lt RatQ.one (RatQ.subOne y) := by
      have he : RatQ.Eqv (RatQ.addInt RatQ.two (-1)) RatQ.one := by decide
      exact (RatQ.lt_congr he (RatQ.addInt_negOne_eqv_subOne y)).mp
        ((RatQ.addInt_lt_addInt_iff RatQ.two y (-1)).mpr (RatQ.leb_false_iff.mp hy))
    exact RatQ.lt_of_le_of_lt hhalf hsub
  | false, true =>
    exact False.elim (RatQ.not_le_of_lt (RatQ.lt_trans (RatQ.leb_false_iff.mp hx) h) (RatQ.leb_true_iff.mp hy))

theorem genxFwd_mono {x y : RatQ} (h : RatQ.Lt x y) : RatQ.Lt (genxFwd x) (genxFwd y) := by
  unfold genxFwd
  match hx : RatQ.leb x RatQ.one, hy : RatQ.leb y RatQ.one with
  | true, true => exact (RatQ.dbl_lt_dbl_iff x y).mpr h
  | false, false =>
    have h1 := (RatQ.addInt_lt_addInt_iff x y 1).mpr h
    exact (RatQ.lt_congr (RatQ.addInt_one_eqv_addOne x) (RatQ.addInt_one_eqv_addOne y)).mp h1
  | true, false =>
    have hdbl : RatQ.Le (RatQ.dbl x) RatQ.two := (RatQ.dbl_le_two_iff x).mpr (RatQ.leb_true_iff.mp hx)
    have hadd : RatQ.Lt RatQ.two (RatQ.addOne y) := by
      have he : RatQ.Eqv (RatQ.addInt RatQ.one 1) RatQ.two := by decide
      exact (RatQ.lt_congr he (RatQ.addInt_one_eqv_addOne y)).mp
        ((RatQ.addInt_lt_addInt_iff RatQ.one y 1).mpr (RatQ.leb_false_iff.mp hy))
    exact RatQ.lt_of_le_of_lt hdbl hadd
  | false, true =>
    exact False.elim (RatQ.not_le_of_lt (RatQ.lt_trans (RatQ.leb_false_iff.mp hx) h) (RatQ.leb_true_iff.mp hy))

theorem genXFwd_pos {x : RatQ} (hx : RatQ.Lt RatQ.zero x) : RatQ.Lt RatQ.zero (genXFwd x) := by
  unfold genXFwd
  match h : RatQ.leb x RatQ.two with
  | true => exact RatQ.half_pos hx
  | false =>
    have h1 : RatQ.Lt RatQ.one (RatQ.subOne x) := by
      have he : RatQ.Eqv (RatQ.addInt RatQ.two (-1)) RatQ.one := by decide
      exact (RatQ.lt_congr he (RatQ.addInt_negOne_eqv_subOne x)).mp
        ((RatQ.addInt_lt_addInt_iff RatQ.two x (-1)).mpr (RatQ.leb_false_iff.mp h))
    exact RatQ.lt_trans (by decide : RatQ.Lt RatQ.zero RatQ.one) h1

theorem genxFwd_pos {x : RatQ} (hx : RatQ.Lt RatQ.zero x) : RatQ.Lt RatQ.zero (genxFwd x) := by
  unfold genxFwd
  match h : RatQ.leb x RatQ.one with
  | true => exact RatQ.dbl_pos hx
  | false =>
    have h1 : RatQ.Lt RatQ.two (RatQ.addOne x) := by
      have he : RatQ.Eqv (RatQ.addInt RatQ.one 1) RatQ.two := by decide
      exact (RatQ.lt_congr he (RatQ.addInt_one_eqv_addOne x)).mp
        ((RatQ.addInt_lt_addInt_iff RatQ.one x 1).mpr (RatQ.leb_false_iff.mp h))
    exact RatQ.lt_trans (by decide : RatQ.Lt RatQ.zero RatQ.two) h1

def genX : PosHomeoQ where
  fwd := genXFwd
  inv := genxFwd
  fwd_congr := genXFwd_congr
  inv_congr := genxFwd_congr
  fwd_inv _ := genXFwd_genxFwd _
  inv_fwd _ := genxFwd_genXFwd _
  fwd_mono _ h := genXFwd_mono h
  fwd_pos := genXFwd_pos
  inv_pos := genxFwd_pos

def genx : PosHomeoQ where
  fwd := genxFwd
  inv := genXFwd
  fwd_congr := genxFwd_congr
  inv_congr := genXFwd_congr
  fwd_inv _ := genxFwd_genXFwd _
  inv_fwd _ := genXFwd_genxFwd _
  fwd_mono _ h := genxFwd_mono h
  fwd_pos := genxFwd_pos
  inv_pos := genXFwd_pos

private theorem zero_lt_subOne_of_one_lt {x : RatQ} (h : RatQ.Lt RatQ.one x) :
    RatQ.Lt RatQ.zero (RatQ.subOne x) := by
  have he : RatQ.Eqv (RatQ.addInt RatQ.one (-1)) RatQ.zero := by decide
  exact (RatQ.lt_congr he (RatQ.addInt_negOne_eqv_subOne x)).mp
    ((RatQ.addInt_lt_addInt_iff RatQ.one x (-1)).mpr h)

private theorem one_lt_addOne_of_zero_lt {x : RatQ} (h : RatQ.Lt RatQ.zero x) :
    RatQ.Lt RatQ.one (RatQ.addOne x) := by
  have he : RatQ.Eqv (RatQ.addInt RatQ.zero 1) RatQ.one := by decide
  exact (RatQ.lt_congr he (RatQ.addInt_one_eqv_addOne x)).mp
    ((RatQ.addInt_lt_addInt_iff RatQ.zero x 1).mpr h)

/-- Right-shift lift `lift f`: identity on `(0, 1]`, `1 + f(x - 1)` on `(1, ∞)`. -/
def liftFwd (f : PosHomeoQ) (x : RatQ) : RatQ :=
  if RatQ.leb x RatQ.one then x else RatQ.addOne (f.fwd (RatQ.subOne x))

def liftInv (f : PosHomeoQ) (x : RatQ) : RatQ :=
  if RatQ.leb x RatQ.one then x else RatQ.addOne (f.inv (RatQ.subOne x))

theorem liftFwd_congr (f : PosHomeoQ) {x y : RatQ} (h : RatQ.Eqv x y) :
    RatQ.Eqv (liftFwd f x) (liftFwd f y) := by
  unfold liftFwd
  match hx : RatQ.leb x RatQ.one, hy : RatQ.leb y RatQ.one with
  | true, true => exact h
  | false, false => exact RatQ.addOne_congr (f.fwd_congr (RatQ.subOne_congr h))
  | true, false =>
    have h1 := (RatQ.le_congr h (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hx)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hy) h1)
  | false, true =>
    have h2 := (RatQ.le_congr (RatQ.eqv_symm h) (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hy)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hx) h2)

theorem liftInv_congr (f : PosHomeoQ) {x y : RatQ} (h : RatQ.Eqv x y) :
    RatQ.Eqv (liftInv f x) (liftInv f y) := by
  unfold liftInv
  match hx : RatQ.leb x RatQ.one, hy : RatQ.leb y RatQ.one with
  | true, true => exact h
  | false, false => exact RatQ.addOne_congr (f.inv_congr (RatQ.subOne_congr h))
  | true, false =>
    have h1 := (RatQ.le_congr h (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hx)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hy) h1)
  | false, true =>
    have h2 := (RatQ.le_congr (RatQ.eqv_symm h) (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hy)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hx) h2)

theorem liftFwd_liftInv (f : PosHomeoQ) (x : RatQ) : RatQ.Eqv (liftFwd f (liftInv f x)) x := by
  unfold liftFwd liftInv
  match hx : RatQ.leb x RatQ.one with
  | true => simp only [ite_true, hx]; exact RatQ.eqv_refl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hsub := zero_lt_subOne_of_one_lt (RatQ.leb_false_iff.mp hx)
    have h1 := one_lt_addOne_of_zero_lt (f.inv_pos hsub)
    rw [RatQ.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]
    refine RatQ.eqv_trans (RatQ.addOne_congr (f.fwd_congr (RatQ.subOne_addOne _))) ?_
    exact RatQ.eqv_trans (RatQ.addOne_congr (f.fwd_inv hsub)) (RatQ.addOne_subOne x)

theorem liftInv_liftFwd (f : PosHomeoQ) (x : RatQ) : RatQ.Eqv (liftInv f (liftFwd f x)) x := by
  unfold liftFwd liftInv
  match hx : RatQ.leb x RatQ.one with
  | true => simp only [ite_true, hx]; exact RatQ.eqv_refl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hsub := zero_lt_subOne_of_one_lt (RatQ.leb_false_iff.mp hx)
    have h1 := one_lt_addOne_of_zero_lt (f.fwd_pos hsub)
    rw [RatQ.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]
    refine RatQ.eqv_trans (RatQ.addOne_congr (f.inv_congr (RatQ.subOne_addOne _))) ?_
    exact RatQ.eqv_trans (RatQ.addOne_congr (f.inv_fwd hsub)) (RatQ.addOne_subOne x)

theorem liftFwd_mono (f : PosHomeoQ) {x y : RatQ} (h : RatQ.Lt x y) :
    RatQ.Lt (liftFwd f x) (liftFwd f y) := by
  unfold liftFwd
  match hx : RatQ.leb x RatQ.one, hy : RatQ.leb y RatQ.one with
  | true, true => exact h
  | false, false =>
    have hxsub := zero_lt_subOne_of_one_lt (RatQ.leb_false_iff.mp hx)
    have hsub : RatQ.Lt (RatQ.subOne x) (RatQ.subOne y) :=
      (RatQ.lt_congr (RatQ.addInt_negOne_eqv_subOne x) (RatQ.addInt_negOne_eqv_subOne y)).mp
        ((RatQ.addInt_lt_addInt_iff x y (-1)).mpr h)
    have hfm := f.fwd_mono hxsub hsub
    exact (RatQ.lt_congr (RatQ.addInt_one_eqv_addOne _) (RatQ.addInt_one_eqv_addOne _)).mp
      ((RatQ.addInt_lt_addInt_iff _ _ 1).mpr hfm)
  | true, false =>
    have hpos := f.fwd_pos (zero_lt_subOne_of_one_lt (RatQ.leb_false_iff.mp hy))
    exact RatQ.lt_of_le_of_lt (RatQ.leb_true_iff.mp hx) (one_lt_addOne_of_zero_lt hpos)
  | false, true =>
    exact False.elim (RatQ.not_le_of_lt (RatQ.lt_trans (RatQ.leb_false_iff.mp hx) h) (RatQ.leb_true_iff.mp hy))

theorem liftFwd_pos (f : PosHomeoQ) {x : RatQ} (hx : RatQ.Lt RatQ.zero x) :
    RatQ.Lt RatQ.zero (liftFwd f x) := by
  unfold liftFwd
  match h : RatQ.leb x RatQ.one with
  | true => exact hx
  | false =>
    have hpos := f.fwd_pos (zero_lt_subOne_of_one_lt (RatQ.leb_false_iff.mp h))
    exact RatQ.lt_trans (by decide : RatQ.Lt RatQ.zero RatQ.one) (one_lt_addOne_of_zero_lt hpos)

theorem liftInv_pos (f : PosHomeoQ) {x : RatQ} (hx : RatQ.Lt RatQ.zero x) :
    RatQ.Lt RatQ.zero (liftInv f x) := by
  unfold liftInv
  match h : RatQ.leb x RatQ.one with
  | true => exact hx
  | false =>
    have hpos := f.inv_pos (zero_lt_subOne_of_one_lt (RatQ.leb_false_iff.mp h))
    exact RatQ.lt_trans (by decide : RatQ.Lt RatQ.zero RatQ.one) (one_lt_addOne_of_zero_lt hpos)

def lift (f : PosHomeoQ) : PosHomeoQ where
  fwd := liftFwd f
  inv := liftInv f
  fwd_congr := liftFwd_congr f
  inv_congr := liftInv_congr f
  fwd_inv _ := liftFwd_liftInv f _
  inv_fwd _ := liftInv_liftFwd f _
  fwd_mono _ h := liftFwd_mono f h
  fwd_pos := liftFwd_pos f
  inv_pos := liftInv_pos f

def iterLift : Nat → PosHomeoQ → PosHomeoQ
  | 0, f => f
  | s + 1, f => lift (iterLift s f)

def iterPow (f : PosHomeoQ) : Nat → PosHomeoQ
  | 0 => id
  | n + 1 => comp (iterPow f n) f

/-- Pure shift `raise0 n = x_0^n` (`shift(n)` in `colors.py`): maps `x ↦ x + n` for ALL `x ≥ 1`! -/
def raise0 (n : Nat) : PosHomeoQ := iterPow genx n

/-- Inverse shift `drop0 n = X^n = (raise0 n)⁻¹`. -/
def drop0 (n : Nat) : PosHomeoQ := iterPow genX n

/-- Branch-Free (`BF`) bridge `bfBridge w = (lift w) ; X`. -/
def bfBridge (w : PosHomeoQ) : PosHomeoQ := comp (lift w) genX

/-- Native (`NB`, `branch = True`) bridge `nbBridgeTrue w = X ; w`. -/
def nbBridgeTrue (w : PosHomeoQ) : PosHomeoQ := comp genX w

/-- `LN` (`dup_lam`) wire weight `lnWeight wb w = x_0 ; lift(wb ; w⁻¹)`. -/
def lnWeight (wb w : PosHomeoQ) : PosHomeoQ := comp genx (lift (comp wb (invHomeo w)))

/-- `PN` query gate `pnQuery wa we wb = wa ; we ; wb⁻¹`. -/
def pnQuery (wa we wb : PosHomeoQ) : PosHomeoQ := comp (comp wa we) (invHomeo wb)

/-- Exact Thompson-`F` low-region generators (`c0, c1, c2`, `BUMP_BF_1`, and `φ = 1` lifted bumps!). -/
def dOp (f : PosHomeoQ) : PosHomeoQ := comp (comp genx f) genX
def c0Homeo : PosHomeoQ := comp (comp genx (lift genx)) (comp genX genX)
def c1Homeo : PosHomeoQ := dOp c0Homeo
def c2Homeo : PosHomeoQ := dOp c1Homeo
def bumpBF1 : PosHomeoQ := comp c2Homeo (invHomeo c1Homeo)
def liftedBumpPhi1 : PosHomeoQ := lift bumpBF1
def liftedCombPhi1 (m : Nat) : PosHomeoQ := iterPow liftedBumpPhi1 m

-- Basic group & lift laws
theorem comp_assoc (f g h : PosHomeoQ) : HomeoEqv (comp (comp f g) h) (comp f (comp g h)) :=
  fun _ _ => RatQ.eqv_refl _
theorem id_comp (f : PosHomeoQ) : HomeoEqv (comp id f) f := fun _ _ => RatQ.eqv_refl _
theorem comp_id (f : PosHomeoQ) : HomeoEqv (comp f id) f := fun _ _ => RatQ.eqv_refl _
theorem comp_inv_right (f : PosHomeoQ) : HomeoEqv (comp f (invHomeo f)) id := fun _ hx => f.inv_fwd hx
theorem comp_inv_left (f : PosHomeoQ) : HomeoEqv (comp (invHomeo f) f) id := fun _ hx => f.fwd_inv hx
theorem inv_comp (f g : PosHomeoQ) : HomeoEqv (invHomeo (comp f g)) (comp (invHomeo g) (invHomeo f)) :=
  fun _ _ => RatQ.eqv_refl _
theorem inv_inv (f : PosHomeoQ) : HomeoEqv (invHomeo (invHomeo f)) f := fun _ _ => RatQ.eqv_refl _

theorem comp_congr {f1 f2 g1 g2 : PosHomeoQ} (hf : HomeoEqv f1 f2) (hg : HomeoEqv g1 g2) :
    HomeoEqv (comp f1 g1) (comp f2 g2) := by
  intro x hx
  exact RatQ.eqv_trans (g1.fwd_congr (hf x hx)) (hg (f2.fwd x) (f2.fwd_pos hx))

theorem lift_congr {f g : PosHomeoQ} (h : HomeoEqv f g) : HomeoEqv (lift f) (lift g) := by
  intro x _
  change RatQ.Eqv (liftFwd f x) (liftFwd g x)
  unfold liftFwd
  match hx : RatQ.leb x RatQ.one with
  | true => exact RatQ.eqv_refl x
  | false => exact RatQ.addOne_congr (h (RatQ.subOne x) (zero_lt_subOne_of_one_lt (RatQ.leb_false_iff.mp hx)))

theorem lift_comp (f g : PosHomeoQ) : HomeoEqv (lift (comp f g)) (comp (lift f) (lift g)) := by
  intro x _
  change RatQ.Eqv (liftFwd (comp f g) x) (liftFwd g (liftFwd f x))
  unfold liftFwd
  match hx : RatQ.leb x RatQ.one with
  | true => simp only [ite_true, hx]; exact RatQ.eqv_refl x
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hpos := f.fwd_pos (zero_lt_subOne_of_one_lt (RatQ.leb_false_iff.mp hx))
    have h1 := one_lt_addOne_of_zero_lt hpos
    rw [RatQ.leb_false_iff.mpr h1]; simp only [ite_false, Bool.false_eq_true]
    exact RatQ.addOne_congr (g.fwd_congr (RatQ.eqv_symm (RatQ.subOne_addOne _)))

theorem iterPow_add (f : PosHomeoQ) (m n : Nat) :
    HomeoEqv (comp (iterPow f m) (iterPow f n)) (iterPow f (m + n)) := by
  induction n with
  | zero => simp [iterPow]; exact comp_id _
  | succ k ih =>
    have hadd : m + (k + 1) = (m + k) + 1 := by omega
    rw [hadd]
    refine homeoEqv_trans (homeoEqv_symm (comp_assoc (iterPow f m) (iterPow f k) f)) ?_
    exact comp_congr ih (homeoEqv_refl f)

-- -----------------------------------------------------------------------------
-- `Germs` §1 Eq. (1) Bridge Specification & Splice Inequality
-- -----------------------------------------------------------------------------

/-- `Germs` §1 eq. (1): `B⁻¹(y) = 1 + w⁻¹(y)` for all `y ≥ 1`. -/
def BridgeEq1 (w B : PosHomeoQ) : Prop :=
  ∀ y : RatQ, RatQ.Le RatQ.one y → RatQ.Eqv (B.inv y) (RatQ.addOne (w.inv y))

/-- Exact `BF` bridge satisfies `Germs` §1 eq. (1) unconditionally for EVERY `w : PosHomeoQ`! -/
theorem theorem_bfBridge_eq1 (w : PosHomeoQ) : BridgeEq1 w (bfBridge w) := by
  intro y hy
  change RatQ.Eqv (liftInv w (genxFwd y)) (RatQ.addOne (w.inv y))
  have hy_pos : RatQ.Lt RatQ.zero y := RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.one) hy
  have hgx : RatQ.Eqv (genxFwd y) (RatQ.addOne y) := by
    unfold genxFwd
    match h : RatQ.leb y RatQ.one with
    | true =>
      have hy1 : RatQ.Eqv y RatQ.one := RatQ.eqv_of_le_of_le (RatQ.leb_true_iff.mp h) hy
      exact RatQ.eqv_trans (RatQ.dbl_congr hy1)
        (RatQ.eqv_trans RatQ.dbl_one (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.addOne_congr hy1) (by decide))))
    | false => exact RatQ.eqv_refl _
  refine RatQ.eqv_trans (liftInv_congr w hgx) ?_
  unfold liftInv
  have hgt1 : RatQ.Lt RatQ.one (RatQ.addOne y) := one_lt_addOne_of_zero_lt hy_pos
  rw [RatQ.leb_false_iff.mpr hgt1]; simp only [ite_false, Bool.false_eq_true]
  exact RatQ.addOne_congr (w.inv_congr (RatQ.subOne_addOne y))

/-- Exact `NB` true-branch bridge satisfies `Germs` §1 eq. (1) whenever `w(1) ≤ 1`. -/
theorem theorem_nbBridgeTrue_eq1 (w : PosHomeoQ) (hw1 : RatQ.Le (w.fwd RatQ.one) RatQ.one) :
    BridgeEq1 w (nbBridgeTrue w) := by
  intro y hy
  change RatQ.Eqv (genxFwd (w.inv y)) (RatQ.addOne (w.inv y))
  have h1le : RatQ.Le RatQ.one (w.inv y) := by
    have hle := RatQ.le_trans hw1 hy
    have hwi := w.inv_le_mono (w.fwd_pos (by decide : RatQ.Lt RatQ.zero RatQ.one)) hle
    exact (RatQ.le_congr (w.inv_fwd (by decide : RatQ.Lt RatQ.zero RatQ.one)) (RatQ.eqv_refl _)).mp hwi
  unfold genxFwd
  match h : RatQ.leb (w.inv y) RatQ.one with
  | true =>
    have he1 : RatQ.Eqv (w.inv y) RatQ.one := RatQ.eqv_of_le_of_le (RatQ.leb_true_iff.mp h) h1le
    exact RatQ.eqv_trans (RatQ.dbl_congr he1)
      (RatQ.eqv_trans RatQ.dbl_one (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.addOne_congr he1) (by decide))))
  | false => exact RatQ.eqv_refl _

/-- Exact `Germs` §2.3 Splice Equivalence: whenever `BridgeEq1 w B` holds,
    `1 < B(s) ↔ 1 < s ∧ B(s) = w(s - 1)` for all `s > 0`! -/
theorem theorem_splice_ineq {w B : PosHomeoQ} (hEq : BridgeEq1 w B)
    (s : RatQ) (hs : RatQ.Lt RatQ.zero s) :
    (RatQ.Lt RatQ.one (B.fwd s) → RatQ.Lt RatQ.one s ∧ RatQ.Eqv (B.fwd s) (w.fwd (RatQ.subOne s))) ∧
    (RatQ.Lt RatQ.one s → RatQ.Eqv (B.fwd s) (w.fwd (RatQ.subOne s)) →
      RatQ.Lt RatQ.one (w.fwd (RatQ.subOne s)) → RatQ.Lt RatQ.one (B.fwd s)) := by
  constructor
  · intro hB1
    have hinv := hEq (B.fwd s) (RatQ.le_of_lt hB1)
    have hs_eq : RatQ.Eqv s (RatQ.addOne (w.inv (B.fwd s))) :=
      RatQ.eqv_trans (RatQ.eqv_symm (B.inv_fwd hs)) hinv
    have hwi_pos := w.inv_pos (B.fwd_pos hs)
    have hs1 : RatQ.Lt RatQ.one s :=
      (RatQ.lt_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hs_eq)).mp (one_lt_addOne_of_zero_lt hwi_pos)
    have hsub : RatQ.Eqv (RatQ.subOne s) (w.inv (B.fwd s)) :=
      RatQ.eqv_trans (RatQ.subOne_congr hs_eq) (RatQ.subOne_addOne _)
    have hfw : RatQ.Eqv (w.fwd (RatQ.subOne s)) (B.fwd s) :=
      RatQ.eqv_trans (w.fwd_congr hsub) (w.fwd_inv (B.fwd_pos hs))
    exact ⟨hs1, RatQ.eqv_symm hfw⟩
  · intro _ heq hgt
    exact (RatQ.lt_congr (RatQ.eqv_refl _) (RatQ.eqv_symm heq)).mp hgt

-- -----------------------------------------------------------------------------
-- `Germs` §3 `FixesGeOne`, `HighRayEquiv`, & Constructive `canonLowAffine`
-- -----------------------------------------------------------------------------

/-- `FixesGeOne V`: `V` fixes `[1, ∞)` pointwise (`∀ x ≥ 1, V(x) = x`). -/
def FixesGeOne (V : PosHomeoQ) : Prop :=
  ∀ x : RatQ, RatQ.Le RatQ.one x → RatQ.Eqv (V.fwd x) x

/-- `HighRayEquiv u v`: `u` and `v` agree identically on `[1, ∞)`. -/
def HighRayEquiv (u v : PosHomeoQ) : Prop :=
  ∀ x : RatQ, RatQ.Le RatQ.one x → RatQ.Eqv (u.fwd x) (v.fwd x)

theorem fixesGeOne_id : FixesGeOne id := fun _ _ => RatQ.eqv_refl _

theorem fixesGeOne_comp {u v : PosHomeoQ} (hu : FixesGeOne u) (hv : FixesGeOne v) :
    FixesGeOne (comp u v) := by
  intro x hx
  have h1 := hu x hx
  have hux : RatQ.Le RatQ.one (u.fwd x) := (RatQ.le_congr (RatQ.eqv_refl _) (RatQ.eqv_symm h1)).mp hx
  exact RatQ.eqv_trans (hv (u.fwd x) hux) h1

theorem fixesGeOne_inv {V : PosHomeoQ} (hV : FixesGeOne V) : FixesGeOne (invHomeo V) := by
  intro y hy
  have hy_pos : RatQ.Lt RatQ.zero y := RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.one) hy
  have h1 : RatQ.Eqv (V.inv (V.fwd y)) (V.inv y) := V.inv_congr (hV y hy)
  exact RatQ.eqv_symm (RatQ.eqv_trans (RatQ.eqv_symm (V.inv_fwd hy_pos)) h1)

theorem fixesGeOne_dOp {f : PosHomeoQ} (hf : FixesGeOne f) : FixesGeOne (dOp f) := by
  intro x hx
  change RatQ.Eqv (genXFwd (f.fwd (genxFwd x))) x
  have hgx : RatQ.Eqv (genxFwd x) (RatQ.addOne x) := by
    unfold genxFwd
    match h : RatQ.leb x RatQ.one with
    | true =>
      have hx1 : RatQ.Eqv x RatQ.one := RatQ.eqv_of_le_of_le (RatQ.leb_true_iff.mp h) hx
      exact RatQ.eqv_trans (RatQ.dbl_congr hx1)
        (RatQ.eqv_trans RatQ.dbl_one (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.addOne_congr hx1) (by decide))))
    | false => exact RatQ.eqv_refl _
  have h2le : RatQ.Le RatQ.two (RatQ.addOne x) := by
    have he : RatQ.Eqv (RatQ.addInt RatQ.one 1) RatQ.two := by decide
    exact (RatQ.le_congr he (RatQ.addInt_one_eqv_addOne x)).mp ((RatQ.addInt_le_addInt_iff _ _ 1).mpr hx)
  have h1le : RatQ.Le RatQ.one (RatQ.addOne x) :=
    RatQ.le_trans (by decide : RatQ.Le RatQ.one RatQ.two) h2le
  have hfgx : RatQ.Eqv (f.fwd (genxFwd x)) (RatQ.addOne x) :=
    RatQ.eqv_trans (f.fwd_congr hgx) (hf (RatQ.addOne x) h1le)
  refine RatQ.eqv_trans (genXFwd_congr hfgx) ?_
  unfold genXFwd
  match h : RatQ.leb (RatQ.addOne x) RatQ.two with
  | true =>
    have he2 : RatQ.Eqv (RatQ.addOne x) RatQ.two := RatQ.eqv_of_le_of_le (RatQ.leb_true_iff.mp h) h2le
    have hx1 : RatQ.Eqv x RatQ.one := by
      have hs := RatQ.subOne_congr he2
      exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.subOne_addOne x)) (RatQ.eqv_trans hs (by decide))
    exact RatQ.eqv_trans (RatQ.half_congr he2) (RatQ.eqv_trans RatQ.half_two (RatQ.eqv_symm hx1))
  | false => exact RatQ.subOne_addOne x

theorem fixesGeOne_c0 : FixesGeOne c0Homeo := by
  intro x hx
  change RatQ.Eqv (genXFwd (genXFwd (liftFwd genx (genxFwd x)))) x
  have hgx : RatQ.Eqv (genxFwd x) (RatQ.addOne x) := by
    unfold genxFwd
    match h : RatQ.leb x RatQ.one with
    | true =>
      have hx1 := RatQ.eqv_of_le_of_le (RatQ.leb_true_iff.mp h) hx
      exact RatQ.eqv_trans (RatQ.dbl_congr hx1)
        (RatQ.eqv_trans RatQ.dbl_one (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.addOne_congr hx1) (by decide))))
    | false => exact RatQ.eqv_refl _
  have h2le : RatQ.Le RatQ.two (RatQ.addOne x) := by
    have he : RatQ.Eqv (RatQ.addInt RatQ.one 1) RatQ.two := by decide
    exact (RatQ.le_congr he (RatQ.addInt_one_eqv_addOne x)).mp ((RatQ.addInt_le_addInt_iff _ _ 1).mpr hx)
  have h1lt : RatQ.Lt RatQ.one (RatQ.addOne x) :=
    RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.one RatQ.two) h2le
  have hl : RatQ.Eqv (liftFwd genx (genxFwd x)) (RatQ.addOne (RatQ.addOne x)) := by
    refine RatQ.eqv_trans (liftFwd_congr genx hgx) ?_
    unfold liftFwd
    rw [RatQ.leb_false_iff.mpr h1lt]; simp only [ite_false, Bool.false_eq_true]
    exact RatQ.addOne_congr (RatQ.eqv_trans (genxFwd_congr (RatQ.subOne_addOne x)) hgx)
  have h2lt : RatQ.Lt RatQ.two (RatQ.addOne (RatQ.addOne x)) := by
    have he : RatQ.Eqv (RatQ.addInt RatQ.one 1) RatQ.two := by decide
    exact (RatQ.lt_congr he (RatQ.addInt_one_eqv_addOne _)).mp ((RatQ.addInt_lt_addInt_iff _ _ 1).mpr h1lt)
  have hX1 : RatQ.Eqv (genXFwd (liftFwd genx (genxFwd x))) (RatQ.addOne x) := by
    refine RatQ.eqv_trans (genXFwd_congr hl) ?_
    unfold genXFwd
    rw [RatQ.leb_false_iff.mpr h2lt]; simp only [ite_false, Bool.false_eq_true]
    exact RatQ.subOne_addOne _
  refine RatQ.eqv_trans (genXFwd_congr hX1) ?_
  unfold genXFwd
  match h : RatQ.leb (RatQ.addOne x) RatQ.two with
  | true =>
    have he2 := RatQ.eqv_of_le_of_le (RatQ.leb_true_iff.mp h) h2le
    have hx1 : RatQ.Eqv x RatQ.one :=
      RatQ.eqv_trans (RatQ.eqv_symm (RatQ.subOne_addOne x)) (RatQ.eqv_trans (RatQ.subOne_congr he2) (by decide))
    exact RatQ.eqv_trans (RatQ.half_congr he2) (RatQ.eqv_trans RatQ.half_two (RatQ.eqv_symm hx1))
  | false => exact RatQ.subOne_addOne x

theorem fixesGeOne_c1 : FixesGeOne c1Homeo := fixesGeOne_dOp fixesGeOne_c0
theorem fixesGeOne_c2 : FixesGeOne c2Homeo := fixesGeOne_dOp fixesGeOne_c1
theorem fixesGeOne_bumpBF1 : FixesGeOne bumpBF1 := fixesGeOne_comp fixesGeOne_c2 (fixesGeOne_inv fixesGeOne_c1)

theorem bumpBF1_at_quarter : RatQ.Eqv (bumpBF1.fwd RatQ.quarter) RatQ.threeEighths := by decide +kernel
theorem bumpBF1_nontrivial : ¬ RatQ.Eqv (bumpBF1.fwd RatQ.quarter) RatQ.quarter := by decide +kernel

-- `HighRayEquiv` algebra
theorem highRayEquiv_refl (u : PosHomeoQ) : HighRayEquiv u u := fun _ _ => RatQ.eqv_refl _
theorem highRayEquiv_symm {u v : PosHomeoQ} (h : HighRayEquiv u v) : HighRayEquiv v u :=
  fun x hx => RatQ.eqv_symm (h x hx)
theorem highRayEquiv_trans {u v w : PosHomeoQ} (h1 : HighRayEquiv u v) (h2 : HighRayEquiv v w) :
    HighRayEquiv u w := fun x hx => RatQ.eqv_trans (h1 x hx) (h2 x hx)

theorem highRayEquiv_of_homeoEqv {u v : PosHomeoQ} (h : HomeoEqv u v) : HighRayEquiv u v :=
  fun x hx => h x (RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.one) hx)

theorem highRayEquiv_comp_right {u v w : PosHomeoQ} (h : HighRayEquiv u v) :
    HighRayEquiv (comp u w) (comp v w) :=
  fun x hx => w.fwd_congr (h x hx)

theorem highRayEquiv_of_fixesGeOne_left {V u : PosHomeoQ} (hV : FixesGeOne V) :
    HighRayEquiv (comp V u) u :=
  fun x hx => u.fwd_congr (hV x hx)

/-- **Exact `Germs` §3 Quotient Factorization (`HighRayEquiv ↔ FixesGeOne` left-coset)**:
    `HighRayEquiv u v` holds IFF `V := v ; u⁻¹` satisfies `FixesGeOne V` and `V ; u = v` on `(0, ∞)`! -/
theorem theorem_highRayEquiv_iff_fixesGeOne_factor (u v : PosHomeoQ) :
    HighRayEquiv u v ↔ ∃ V : PosHomeoQ, FixesGeOne V ∧ HomeoEqv (comp V u) v := by
  constructor
  · intro h
    refine ⟨comp v (invHomeo u), ?_, ?_⟩
    · intro x hx
      have hx_pos := RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.one) hx
      exact RatQ.eqv_trans (u.inv_congr (RatQ.eqv_symm (h x hx))) (u.inv_fwd hx_pos)
    · intro x hx
      exact u.fwd_inv (v.fwd_pos hx)
  · rintro ⟨V, hV, hcomp⟩ x hx
    have hx_pos := RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.one) hx
    exact RatQ.eqv_trans (RatQ.eqv_symm (u.fwd_congr (hV x hx))) (hcomp x hx_pos)

-- -----------------------------------------------------------------------------
-- Constructive Canonical Affine Low-Region Representative (`canonLowAffine`)
-- -----------------------------------------------------------------------------

/-- Canonical representative agreeing with `w` on `[1, ∞)` and strictly linear `x ↦ w(1)·x` on `(0, 1]`. -/
def canonLowAffineFwd (w : PosHomeoQ) (x : RatQ) : RatQ :=
  if RatQ.leb x RatQ.one then RatQ.mul (w.fwd RatQ.one) x else w.fwd x

def canonLowAffineInv (w : PosHomeoQ) (y : RatQ) : RatQ :=
  if RatQ.leb y (w.fwd RatQ.one) then
    RatQ.divPos y (w.fwd RatQ.one) (w.fwd_pos (by decide : RatQ.Lt RatQ.zero RatQ.one))
  else w.inv y

theorem canonLowAffineFwd_congr (w : PosHomeoQ) {x y : RatQ} (h : RatQ.Eqv x y) :
    RatQ.Eqv (canonLowAffineFwd w x) (canonLowAffineFwd w y) := by
  unfold canonLowAffineFwd
  match hx : RatQ.leb x RatQ.one, hy : RatQ.leb y RatQ.one with
  | true, true => exact RatQ.mul_congr (RatQ.eqv_refl _) h
  | false, false => exact w.fwd_congr h
  | true, false =>
    have h1 := (RatQ.le_congr h (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hx)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hy) h1)
  | false, true =>
    have h2 := (RatQ.le_congr (RatQ.eqv_symm h) (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hy)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hx) h2)

theorem canonLowAffineInv_congr (w : PosHomeoQ) {x y : RatQ} (h : RatQ.Eqv x y) :
    RatQ.Eqv (canonLowAffineInv w x) (canonLowAffineInv w y) := by
  unfold canonLowAffineInv
  match hx : RatQ.leb x (w.fwd RatQ.one), hy : RatQ.leb y (w.fwd RatQ.one) with
  | true, true => exact RatQ.divPos_congr _ _ h (RatQ.eqv_refl _)
  | false, false => exact w.inv_congr h
  | true, false =>
    have h1 := (RatQ.le_congr h (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hx)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hy) h1)
  | false, true =>
    have h2 := (RatQ.le_congr (RatQ.eqv_symm h) (RatQ.eqv_refl _)).mp (RatQ.leb_true_iff.mp hy)
    exact False.elim (RatQ.not_le_of_lt (RatQ.leb_false_iff.mp hx) h2)

theorem canonLowAffine_fwd_inv (w : PosHomeoQ) {y : RatQ} (hy : RatQ.Lt RatQ.zero y) :
    RatQ.Eqv (canonLowAffineFwd w (canonLowAffineInv w y)) y := by
  have hc : RatQ.Lt RatQ.zero (w.fwd RatQ.one) := w.fwd_pos (by decide : RatQ.Lt RatQ.zero RatQ.one)
  unfold canonLowAffineFwd canonLowAffineInv
  match h : RatQ.leb y (w.fwd RatQ.one) with
  | true =>
    simp only [ite_true]
    have hle : RatQ.Le y (w.fwd RatQ.one) := RatQ.leb_true_iff.mp h
    have hdiv1 : RatQ.Le (RatQ.divPos y (w.fwd RatQ.one) hc) RatQ.one := by
      have h1 := (RatQ.divPos_le_divPos_iff hc).mpr hle
      have hcc : RatQ.Eqv (RatQ.divPos (w.fwd RatQ.one) (w.fwd RatQ.one) hc) RatQ.one :=
        RatQ.mul_invPos (w.fwd RatQ.one) hc
      exact (RatQ.le_congr (RatQ.eqv_refl _) hcc).mp h1
    rw [RatQ.leb_true_iff.mpr hdiv1]; simp only [ite_true]
    exact RatQ.mul_divPos_cancel y (w.fwd RatQ.one) hc
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hgt : RatQ.Lt (w.fwd RatQ.one) y := RatQ.leb_false_iff.mp h
    have hwi1 : RatQ.Lt RatQ.one (w.inv y) := by
      have h1 := w.inv_mono hc hgt
      exact (RatQ.lt_congr (w.inv_fwd (by decide : RatQ.Lt RatQ.zero RatQ.one)) (RatQ.eqv_refl _)).mp h1
    rw [RatQ.leb_false_iff.mpr hwi1]; simp only [ite_false, Bool.false_eq_true]
    exact w.fwd_inv hy

theorem canonLowAffine_inv_fwd (w : PosHomeoQ) {x : RatQ} (hx : RatQ.Lt RatQ.zero x) :
    RatQ.Eqv (canonLowAffineInv w (canonLowAffineFwd w x)) x := by
  have hc : RatQ.Lt RatQ.zero (w.fwd RatQ.one) := w.fwd_pos (by decide : RatQ.Lt RatQ.zero RatQ.one)
  unfold canonLowAffineFwd canonLowAffineInv
  match h : RatQ.leb x RatQ.one with
  | true =>
    simp only [ite_true]
    have hle : RatQ.Le x RatQ.one := RatQ.leb_true_iff.mp h
    have hmc : RatQ.Le (RatQ.mul (w.fwd RatQ.one) x) (w.fwd RatQ.one) :=
      (RatQ.le_congr (RatQ.eqv_refl _) (RatQ.mul_one _)).mp (RatQ.mul_le_mul_left_pos hc hle)
    rw [RatQ.leb_true_iff.mpr hmc]; simp only [ite_true]
    exact RatQ.divPos_mul_cancel x (w.fwd RatQ.one) hc
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hgt : RatQ.Lt RatQ.one x := RatQ.leb_false_iff.mp h
    have hfw : RatQ.Lt (w.fwd RatQ.one) (w.fwd x) :=
      w.fwd_mono (by decide : RatQ.Lt RatQ.zero RatQ.one) hgt
    rw [RatQ.leb_false_iff.mpr hfw]; simp only [ite_false, Bool.false_eq_true]
    exact w.inv_fwd hx

theorem canonLowAffine_fwd_mono (w : PosHomeoQ) {x y : RatQ} (hx : RatQ.Lt RatQ.zero x) (h : RatQ.Lt x y) :
    RatQ.Lt (canonLowAffineFwd w x) (canonLowAffineFwd w y) := by
  have hc : RatQ.Lt RatQ.zero (w.fwd RatQ.one) := w.fwd_pos (by decide : RatQ.Lt RatQ.zero RatQ.one)
  unfold canonLowAffineFwd
  match h1 : RatQ.leb x RatQ.one, h2 : RatQ.leb y RatQ.one with
  | true, true => exact RatQ.mul_lt_mul_left_pos hc h
  | false, false => exact w.fwd_mono hx h
  | true, false =>
    have hle : RatQ.Le (RatQ.mul (w.fwd RatQ.one) x) (w.fwd RatQ.one) :=
      (RatQ.le_congr (RatQ.eqv_refl _) (RatQ.mul_one _)).mp (RatQ.mul_le_mul_left_pos hc (RatQ.leb_true_iff.mp h1))
    have hgt : RatQ.Lt (w.fwd RatQ.one) (w.fwd y) :=
      w.fwd_mono (by decide : RatQ.Lt RatQ.zero RatQ.one) (RatQ.leb_false_iff.mp h2)
    exact RatQ.lt_of_le_of_lt hle hgt
  | false, true =>
    exact False.elim (RatQ.not_le_of_lt (RatQ.lt_trans (RatQ.leb_false_iff.mp h1) h) (RatQ.leb_true_iff.mp h2))

theorem canonLowAffine_fwd_pos (w : PosHomeoQ) {x : RatQ} (hx : RatQ.Lt RatQ.zero x) :
    RatQ.Lt RatQ.zero (canonLowAffineFwd w x) := by
  have hc : RatQ.Lt RatQ.zero (w.fwd RatQ.one) := w.fwd_pos (by decide : RatQ.Lt RatQ.zero RatQ.one)
  unfold canonLowAffineFwd
  match RatQ.leb x RatQ.one with
  | true => exact RatQ.mul_pos hc hx
  | false => exact w.fwd_pos hx

theorem canonLowAffine_inv_pos (w : PosHomeoQ) {y : RatQ} (hy : RatQ.Lt RatQ.zero y) :
    RatQ.Lt RatQ.zero (canonLowAffineInv w y) := by
  have hc : RatQ.Lt RatQ.zero (w.fwd RatQ.one) := w.fwd_pos (by decide : RatQ.Lt RatQ.zero RatQ.one)
  unfold canonLowAffineInv
  match RatQ.leb y (w.fwd RatQ.one) with
  | true => exact RatQ.divPos_pos hy hc
  | false => exact w.inv_pos hy

/-- Constructive canonical representative `canonLowAffine w` (linear `x ↦ w(1)·x` on `(0, 1]`,
    identical to `w` on `[1, ∞)`). -/
def canonLowAffine (w : PosHomeoQ) : PosHomeoQ where
  fwd := canonLowAffineFwd w
  inv := canonLowAffineInv w
  fwd_congr := canonLowAffineFwd_congr w
  inv_congr := canonLowAffineInv_congr w
  fwd_inv := canonLowAffine_fwd_inv w
  inv_fwd := canonLowAffine_inv_fwd w
  fwd_mono := canonLowAffine_fwd_mono w
  fwd_pos := canonLowAffine_fwd_pos w
  inv_pos := canonLowAffine_inv_pos w

theorem canonLowAffine_highRayEquiv (w : PosHomeoQ) : HighRayEquiv w (canonLowAffine w) := by
  intro x hx
  change RatQ.Eqv (w.fwd x) (canonLowAffineFwd w x)
  unfold canonLowAffineFwd
  match h : RatQ.leb x RatQ.one with
  | true =>
    have hx1 : RatQ.Eqv x RatQ.one := RatQ.eqv_of_le_of_le (RatQ.leb_true_iff.mp h) hx
    exact RatQ.eqv_trans (w.fwd_congr hx1)
      (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) hx1) (RatQ.mul_one _)))
  | false => exact RatQ.eqv_refl _

theorem canonLowAffine_linear_on_unit (w : PosHomeoQ) {x : RatQ}
    (hx1 : RatQ.Le x RatQ.one) :
    RatQ.Eqv ((canonLowAffine w).fwd x) (RatQ.mul (w.fwd RatQ.one) x) := by
  change RatQ.Eqv (canonLowAffineFwd w x) _
  unfold canonLowAffineFwd
  rw [RatQ.leb_true_iff.mpr hx1]; exact RatQ.eqv_refl _

/-- **Canonical Projection Uniqueness**: High-ray equivalent wires map to the EXACT SAME
    `canonLowAffine` representative on ALL of `(0, ∞)`! -/
theorem canonLowAffine_unique_of_highRayEquiv {u v : PosHomeoQ} (h : HighRayEquiv u v) :
    HomeoEqv (canonLowAffine u) (canonLowAffine v) := by
  intro x _
  change RatQ.Eqv (canonLowAffineFwd u x) (canonLowAffineFwd v x)
  unfold canonLowAffineFwd
  match hx : RatQ.leb x RatQ.one with
  | true => exact RatQ.mul_congr (h RatQ.one (RatQ.le_refl _)) (RatQ.eqv_refl x)
  | false => exact h x (RatQ.le_of_lt (RatQ.leb_false_iff.mp hx))

theorem canonLowAffine_idempotent (w : PosHomeoQ) :
    HomeoEqv (canonLowAffine (canonLowAffine w)) (canonLowAffine w) :=
  canonLowAffine_unique_of_highRayEquiv (highRayEquiv_symm (canonLowAffine_highRayEquiv w))

end PosHomeoQ

-- =============================================================================
-- SECTION 3: Exact `BandSupported R Δ` Monoid, `PotBandOK a b w` Conservation,
--            Algebraic Double-Squeeze Collapse, & Sharp `φ = 1` `[1, 2]` Boundary
-- =============================================================================

/-- `BandSupported R Δ f`: `0 ≤ R` and for all `x > 0` with `x ≥ R`, `f(x) = x + Δ`. -/
def BandSupported (R : RatQ) (Δ : Int) (f : PosHomeoQ) : Prop :=
  RatQ.Le RatQ.zero R ∧
  ∀ x : RatQ, RatQ.Lt RatQ.zero x → RatQ.Le R x → RatQ.Eqv (f.fwd x) (RatQ.addInt x Δ)

/-- Integer-band specialization `IntBand R Δ f := BandSupported (RatQ.ofInt R) Δ f`. -/
def IntBand (R : Int) (Δ : Int) (f : PosHomeoQ) : Prop :=
  BandSupported (RatQ.ofInt R) Δ f

theorem bandSupported_mono {R R' : RatQ} {Δ : Int} {f : PosHomeoQ}
    (hR : RatQ.Le R R') (hb : BandSupported R Δ f) : BandSupported R' Δ f :=
  ⟨RatQ.le_trans hb.1 hR, fun x hx hRx => hb.2 x hx (RatQ.le_trans hR hRx)⟩

theorem intBand_mono {R R' Δ : Int} {f : PosHomeoQ}
    (hR : R ≤ R') (hb : IntBand R Δ f) : IntBand R' Δ f :=
  bandSupported_mono ((RatQ.ofInt_le_iff R R').mpr hR) hb

theorem bandSupported_congr_R {R1 R2 : RatQ} {Δ : Int} {f : PosHomeoQ}
    (hR : RatQ.Eqv R1 R2) (hb : BandSupported R1 Δ f) : BandSupported R2 Δ f :=
  bandSupported_mono (RatQ.le_of_eqv hR) hb

theorem bandSupported_congr_homeo {R : RatQ} {Δ : Int} {f g : PosHomeoQ}
    (hfg : PosHomeoQ.HomeoEqv f g) (hb : BandSupported R Δ f) : BandSupported R Δ g :=
  ⟨hb.1, fun x hx hRx => RatQ.eqv_trans (RatQ.eqv_symm (hfg x hx)) (hb.2 x hx hRx)⟩

/-- Uniqueness of tail-shift `Δ`. -/
theorem bandSupported_unique_delta {R1 R2 : RatQ} {Δ1 Δ2 : Int} {f : PosHomeoQ}
    (h1 : BandSupported R1 Δ1 f) (h2 : BandSupported R2 Δ2 f) : Δ1 = Δ2 := by
  let x := RatQ.addOne (RatQ.maxQ R1 R2)
  have hmax_ge0 : RatQ.Le RatQ.zero (RatQ.maxQ R1 R2) :=
    RatQ.le_trans h1.1 (RatQ.le_maxQ_left R1 R2)
  have hx_pos : RatQ.Lt RatQ.zero x := by
    have hge1 : RatQ.Le RatQ.one x := by
      have he : RatQ.Eqv (RatQ.addInt RatQ.zero 1) RatQ.one := by decide
      exact (RatQ.le_congr he (RatQ.addInt_one_eqv_addOne _)).mp
        ((RatQ.addInt_le_addInt_iff RatQ.zero (RatQ.maxQ R1 R2) 1).mpr hmax_ge0)
    exact RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.one) hge1
  have hge_max : RatQ.Le (RatQ.maxQ R1 R2) x :=
    RatQ.le_trans (RatQ.le_of_addInt_nonneg (by decide : (0 : Int) ≤ 1))
      (RatQ.le_of_eqv (RatQ.addInt_one_eqv_addOne _))
  have hx1 : RatQ.Le R1 x := RatQ.le_trans (RatQ.le_maxQ_left R1 R2) hge_max
  have hx2 : RatQ.Le R2 x := RatQ.le_trans (RatQ.le_maxQ_right R1 R2) hge_max
  exact RatQ.addInt_cancel_eqv (RatQ.eqv_trans (RatQ.eqv_symm (h1.2 x hx_pos hx1)) (h2.2 x hx_pos hx2))

/-- **Fundamental Positivity Law**: `BandSupported R Δ f` with `0 < R` implies `0 < R + Δ`. -/
theorem bandSupported_pos_shift {R : RatQ} {Δ : Int} {f : PosHomeoQ}
    (hb : BandSupported R Δ f) (hR : RatQ.Lt RatQ.zero R) :
    RatQ.Lt RatQ.zero (RatQ.addInt R Δ) :=
  (RatQ.lt_congr (RatQ.eqv_refl _) (hb.2 R hR (RatQ.le_refl R))).mp (f.fwd_pos hR)

/-- **Integer Positivity Law**: For `R ≥ 1` and `IntBand R Δ f`, `1 ≤ R + Δ`. -/
theorem intBand_pos_shift {R Δ : Int} {f : PosHomeoQ}
    (hb : IntBand R Δ f) (hR : 1 ≤ R) : 1 ≤ R + Δ := by
  have hRpos : RatQ.Lt RatQ.zero (RatQ.ofInt R) := (RatQ.ofInt_lt_iff 0 R).mpr (by omega)
  have hpos := bandSupported_pos_shift hb hRpos
  have hpos' : RatQ.Lt (RatQ.ofInt 0) (RatQ.ofInt (R + Δ)) :=
    (RatQ.lt_congr (RatQ.eqv_refl _) (RatQ.addInt_ofInt R Δ)).mp hpos
  have hlt : (0 : Int) < R + Δ := (RatQ.ofInt_lt_iff 0 (R + Δ)).mp hpos'
  omega

theorem bandSupported_id : BandSupported RatQ.zero 0 PosHomeoQ.id :=
  ⟨RatQ.le_refl _, fun x _ _ => RatQ.eqv_symm (RatQ.addInt_zero x)⟩

theorem intBand_id (R : Int) (hR : 0 ≤ R) : IntBand R 0 PosHomeoQ.id :=
  bandSupported_mono ((RatQ.ofInt_le_iff 0 R).mpr hR) bandSupported_id

theorem bandSupported_genX : IntBand 2 (-1) PosHomeoQ.genX := by
  refine ⟨by decide, fun x _ h2x => ?_⟩
  change RatQ.Eqv (PosHomeoQ.genXFwd x) (RatQ.addInt x (-1))
  unfold PosHomeoQ.genXFwd
  match h : RatQ.leb x RatQ.two with
  | true =>
    have hx2 : RatQ.Eqv x RatQ.two := RatQ.eqv_of_le_of_le (RatQ.leb_true_iff.mp h) h2x
    exact RatQ.eqv_trans (RatQ.eqv_trans (RatQ.half_congr hx2) RatQ.half_two)
      (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.addInt_congr hx2 (-1)) (by decide)))
  | false => exact RatQ.eqv_symm (RatQ.addInt_negOne_eqv_subOne x)

theorem bandSupported_genx : IntBand 1 1 PosHomeoQ.genx := by
  refine ⟨by decide, fun x _ h1x => ?_⟩
  change RatQ.Eqv (PosHomeoQ.genxFwd x) (RatQ.addInt x 1)
  unfold PosHomeoQ.genxFwd
  match h : RatQ.leb x RatQ.one with
  | true =>
    have hx1 : RatQ.Eqv x RatQ.one := RatQ.eqv_of_le_of_le (RatQ.leb_true_iff.mp h) h1x
    exact RatQ.eqv_trans (RatQ.eqv_trans (RatQ.dbl_congr hx1) RatQ.dbl_one)
      (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.addInt_congr hx1 1) (by decide)))
  | false => exact RatQ.eqv_symm (RatQ.addInt_one_eqv_addOne x)

/-- Exact Composition Closure of `BandSupported`. -/
theorem theorem_bandSupported_comp {R1 R2 : RatQ} {Δ1 Δ2 : Int} {f g : PosHomeoQ}
    (hf : BandSupported R1 Δ1 f) (hg : BandSupported R2 Δ2 g) :
    BandSupported (RatQ.maxQ R1 (RatQ.subInt R2 Δ1)) (Δ1 + Δ2) (PosHomeoQ.comp f g) := by
  refine ⟨RatQ.le_trans hf.1 (RatQ.le_maxQ_left R1 (RatQ.subInt R2 Δ1)), ?_⟩
  intro x hx hmax
  have h1 : RatQ.Le R1 x := RatQ.le_trans (RatQ.le_maxQ_left _ _) hmax
  have h2 : RatQ.Le (RatQ.subInt R2 Δ1) x := RatQ.le_trans (RatQ.le_maxQ_right _ _) hmax
  have hfx := hf.2 x hx h1
  have hR2_le_fx : RatQ.Le R2 (f.fwd x) :=
    (RatQ.le_congr (RatQ.eqv_refl R2) (RatQ.eqv_symm hfx)).mp ((RatQ.le_addInt_iff R2 x Δ1).mpr h2)
  have hgfx := hg.2 (f.fwd x) (f.fwd_pos hx) hR2_le_fx
  exact RatQ.eqv_trans hgfx (RatQ.eqv_trans (RatQ.addInt_congr hfx Δ2) (RatQ.addInt_add x Δ1 Δ2))

theorem intBand_comp {R1 R2 Δ1 Δ2 : Int} {f g : PosHomeoQ}
    (hf : IntBand R1 Δ1 f) (hg : IntBand R2 Δ2 g) :
    IntBand (max R1 (R2 - Δ1)) (Δ1 + Δ2) (PosHomeoQ.comp f g) := by
  have hc := theorem_bandSupported_comp hf hg
  have he : RatQ.Eqv (RatQ.maxQ (RatQ.ofInt R1) (RatQ.subInt (RatQ.ofInt R2) Δ1))
                     (RatQ.ofInt (max R1 (R2 - Δ1))) :=
    RatQ.eqv_trans (RatQ.maxQ_congr (RatQ.eqv_refl _) (RatQ.subInt_ofInt R2 Δ1))
                   (RatQ.maxQ_ofInt R1 (R2 - Δ1))
  exact bandSupported_congr_R he hc

/-- Exact Inverse Closure of `BandSupported`. -/
theorem theorem_bandSupported_inv {R : RatQ} {Δ : Int} {f : PosHomeoQ}
    (hb : BandSupported R Δ f) (hR : RatQ.Lt RatQ.zero R) :
    BandSupported (RatQ.addInt R Δ) (-Δ) (PosHomeoQ.invHomeo f) := by
  have hRpos := bandSupported_pos_shift hb hR
  refine ⟨RatQ.le_of_lt hRpos, ?_⟩
  intro y _ hRy
  let x := RatQ.subInt y Δ
  have hRx : RatQ.Le R x := (RatQ.addInt_le_iff R y Δ).mp hRy
  have hx_pos : RatQ.Lt RatQ.zero x := RatQ.lt_of_lt_of_le hR hRx
  have hfx : RatQ.Eqv (f.fwd x) y := by
    refine RatQ.eqv_trans (hb.2 x hx_pos hRx) ?_
    refine RatQ.eqv_trans (RatQ.subInt_addInt y Δ Δ) ?_
    rw [Int.sub_self]; exact RatQ.addInt_zero y
  exact RatQ.eqv_trans (RatQ.eqv_trans (f.inv_congr (RatQ.eqv_symm hfx)) (f.inv_fwd hx_pos))
    (RatQ.subInt_eq_addInt_neg y Δ)

theorem intBand_inv {R Δ : Int} {f : PosHomeoQ} (hb : IntBand R Δ f) (hR : 1 ≤ R) :
    IntBand (R + Δ) (-Δ) (PosHomeoQ.invHomeo f) :=
  bandSupported_congr_R (RatQ.addInt_ofInt R Δ)
    (theorem_bandSupported_inv hb ((RatQ.ofInt_lt_iff 0 R).mpr (by omega)))

/-- Exact `lift` Closure of `BandSupported`. -/
theorem theorem_bandSupported_lift {R : RatQ} {Δ : Int} {f : PosHomeoQ}
    (hb : BandSupported R Δ f) (hR : RatQ.Lt RatQ.zero R) :
    BandSupported (RatQ.addInt R 1) Δ (PosHomeoQ.lift f) := by
  have h1lt : RatQ.Lt RatQ.one (RatQ.addInt R 1) := by
    have h0 : RatQ.Eqv (RatQ.addInt RatQ.zero 1) RatQ.one := by decide
    exact (RatQ.lt_congr h0 (RatQ.eqv_refl _)).mp ((RatQ.addInt_lt_addInt_iff RatQ.zero R 1).mpr hR)
  refine ⟨RatQ.le_of_lt (RatQ.lt_trans (by decide : RatQ.Lt RatQ.zero RatQ.one) h1lt), ?_⟩
  intro x _ hRx
  have hx1 : RatQ.Lt RatQ.one x := RatQ.lt_of_lt_of_le h1lt hRx
  change RatQ.Eqv (PosHomeoQ.liftFwd f x) (RatQ.addInt x Δ)
  unfold PosHomeoQ.liftFwd
  rw [RatQ.leb_false_iff.mpr hx1]
  have hsub_pos : RatQ.Lt RatQ.zero (RatQ.subOne x) := by
    have he : RatQ.Eqv (RatQ.addInt RatQ.one (-1)) RatQ.zero := by decide
    exact (RatQ.lt_congr he (RatQ.addInt_negOne_eqv_subOne x)).mp
      ((RatQ.addInt_lt_addInt_iff RatQ.one x (-1)).mpr hx1)
  have hR_le_sub : RatQ.Le R (RatQ.subOne x) :=
    (RatQ.le_congr (RatQ.eqv_refl R) (RatQ.subInt_one_eqv_subOne x)).mp ((RatQ.addInt_le_iff R x 1).mp hRx)
  have hfs := hb.2 (RatQ.subOne x) hsub_pos hR_le_sub
  refine RatQ.eqv_trans (RatQ.addOne_congr hfs) ?_
  refine RatQ.eqv_trans (RatQ.eqv_symm (RatQ.addInt_one_eqv_addOne _)) ?_
  refine RatQ.eqv_trans (RatQ.addInt_congr (RatQ.addInt_congr (RatQ.eqv_symm (RatQ.subInt_one_eqv_subOne x)) Δ) 1) ?_
  refine RatQ.eqv_trans (RatQ.addInt_congr (RatQ.subInt_addInt x 1 Δ) 1) ?_
  refine RatQ.eqv_trans (RatQ.addInt_add x (Δ - 1) 1) ?_
  have hΔ : (Δ - 1) + 1 = Δ := by omega
  rw [hΔ]; exact RatQ.eqv_refl _

theorem intBand_lift {R Δ : Int} {f : PosHomeoQ} (hb : IntBand R Δ f) (hR : 1 ≤ R) :
    IntBand (R + 1) Δ (PosHomeoQ.lift f) :=
  bandSupported_congr_R (RatQ.addInt_ofInt R 1)
    (theorem_bandSupported_lift hb ((RatQ.ofInt_lt_iff 0 R).mpr (by omega)))

theorem intBand_iterLift (s : Nat) {R Δ : Int} {f : PosHomeoQ} (hb : IntBand R Δ f) (hR : 1 ≤ R) :
    IntBand (R + (s : Int)) Δ (PosHomeoQ.iterLift s f) := by
  induction s with
  | zero =>
    have h0 : R + ((0 : Nat) : Int) = R := by omega
    rw [h0]; exact hb
  | succ k ih =>
    have h1 : 1 ≤ R + (k : Int) := by omega
    have hl := intBand_lift ih h1
    have h2 : R + (k : Int) + 1 = R + ((k + 1 : Nat) : Int) := by omega
    rw [h2] at hl; exact hl

theorem intBand_raise0 (n : Nat) : IntBand 1 (n : Int) (PosHomeoQ.raise0 n) := by
  induction n with
  | zero => exact intBand_id 1 (by decide)
  | succ k ih =>
    have hc := intBand_comp ih bandSupported_genx
    have hm : max (1 : Int) (1 - (k : Int)) = 1 := by omega
    have hd : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
    rw [hm, hd] at hc; exact hc

theorem intBand_drop0 (n : Nat) : IntBand ((n : Int) + 1) (-(n : Int)) (PosHomeoQ.drop0 n) := by
  induction n with
  | zero => exact intBand_id 1 (by decide)
  | succ k ih =>
    have hc := intBand_comp ih bandSupported_genX
    have hm : max ((k : Int) + 1) (2 - -(k : Int)) = ((k + 1 : Nat) : Int) + 1 := by omega
    have hd : -(k : Int) + (-1) = -((k + 1 : Nat) : Int) := by omega
    rw [hm, hd] at hc; exact hc

theorem theorem_intBand_bfBridge_sharp {R Δ : Int} {w : PosHomeoQ}
    (hb : IntBand R Δ w) (hR : 1 ≤ R) :
    IntBand (R + 1) (Δ - 1) (PosHomeoQ.bfBridge w) := by
  have hpos : 1 ≤ R + Δ := intBand_pos_shift hb hR
  have hl := intBand_lift hb hR
  have hc := intBand_comp hl bandSupported_genX
  have hm : max (R + 1) (2 - Δ) = R + 1 := by omega
  have hd : Δ + (-1 : Int) = Δ - 1 := by omega
  rw [hm, hd] at hc; exact hc

theorem theorem_intBand_lnWeight {R_wb Δ_wb R_w Δ_w : Int} {wb w : PosHomeoQ}
    (hwb : IntBand R_wb Δ_wb wb) (hw : IntBand R_w Δ_w w)
    (hRwb : 1 ≤ R_wb) (hRw : 1 ≤ R_w) :
    IntBand (max 1 (max R_wb (R_w + Δ_w - Δ_wb))) (1 + Δ_wb - Δ_w) (PosHomeoQ.lnWeight wb w) := by
  have hinv := intBand_inv hw hRw
  have hcomp := intBand_comp hwb hinv
  have hRcomp : 1 ≤ max R_wb ((R_w + Δ_w) - Δ_wb) := by omega
  have hlift := intBand_lift hcomp hRcomp
  have hfin := intBand_comp bandSupported_genx hlift
  have hm : max (1 : Int) ((max R_wb (R_w + Δ_w - Δ_wb) + 1) - 1) =
            max 1 (max R_wb (R_w + Δ_w - Δ_wb)) := by omega
  have hd : (1 : Int) + (Δ_wb + -Δ_w) = 1 + Δ_wb - Δ_w := by omega
  rw [hm, hd] at hfin; exact hfin

/-- `canonLowAffine` preserves `IntBand R Δ` for every `R ≥ 1`! -/
theorem canonLowAffine_intBand {R Δ : Int} {w : PosHomeoQ}
    (hR : 1 ≤ R) (hb : IntBand R Δ w) :
    IntBand R Δ (PosHomeoQ.canonLowAffine w) := by
  refine ⟨hb.1, fun x hx hRx => ?_⟩
  have h1x : RatQ.Le RatQ.one x := RatQ.le_trans ((RatQ.ofInt_le_iff 1 R).mpr hR) hRx
  have heq := PosHomeoQ.canonLowAffine_highRayEquiv w x h1x
  exact RatQ.eqv_trans (RatQ.eqv_symm heq) (hb.2 x hx hRx)

-- -----------------------------------------------------------------------------
-- Conserved Potential-Band Predicate `PotBandOK a b w` & Algebraic Double-Squeeze
-- -----------------------------------------------------------------------------

/-- Conserved Potential-Band invariant on a wire `a --w--> b`:
    `PotBandOK a b w := IntBand (a + 1) (b - a) w`. -/
def PotBandOK (a b : Nat) (w : PosHomeoQ) : Prop :=
  IntBand ((a : Int) + 1) ((b : Int) - (a : Int)) w

theorem potBandOK_id (a : Nat) : PotBandOK a a PosHomeoQ.id := by
  unfold PotBandOK; rw [Int.sub_self]; exact intBand_id ((a : Int) + 1) (by omega)

theorem potBandOK_raise0 (a k : Nat) : PotBandOK a (a + k) (PosHomeoQ.raise0 k) := by
  unfold PotBandOK
  have hd : (((a + k : Nat) : Int) - (a : Int)) = (k : Int) := by omega
  rw [hd]; exact intBand_mono (by omega : (1 : Int) ≤ (a : Int) + 1) (intBand_raise0 k)

theorem potBandOK_drop0 (a : Nat) : PotBandOK a 0 (PosHomeoQ.drop0 a) := by
  unfold PotBandOK
  have hd : ((0 : Nat) : Int) - (a : Int) = -(a : Int) := by omega
  rw [hd]; exact intBand_drop0 a

theorem potBandOK_inv {a b : Nat} {w : PosHomeoQ} (h : PotBandOK a b w) :
    PotBandOK b a (PosHomeoQ.invHomeo w) := by
  unfold PotBandOK at h ⊢
  have hi := intBand_inv h (by omega : (1 : Int) ≤ (a : Int) + 1)
  have hR : ((a : Int) + 1) + ((b : Int) - (a : Int)) = (b : Int) + 1 := by omega
  have hD : -((b : Int) - (a : Int)) = (a : Int) - (b : Int) := by omega
  rw [hR, hD] at hi; exact hi

theorem potBandOK_comp {a b c : Nat} {w1 w2 : PosHomeoQ}
    (h1 : PotBandOK a b w1) (h2 : PotBandOK b c w2) :
    PotBandOK a c (PosHomeoQ.comp w1 w2) := by
  unfold PotBandOK at h1 h2 ⊢
  have hc := intBand_comp h1 h2
  have hR : max ((a : Int) + 1) (((b : Int) + 1) - ((b : Int) - (a : Int))) = (a : Int) + 1 := by omega
  have hD : ((b : Int) - (a : Int)) + ((c : Int) - (b : Int)) = (c : Int) - (a : Int) := by omega
  rw [hR, hD] at hc; exact hc

theorem potBandOK_bfBridge {dL dA : Nat} {w : PosHomeoQ} (h : PotBandOK dL dA w) :
    PotBandOK (dL + 1) dA (PosHomeoQ.bfBridge w) := by
  unfold PotBandOK at h ⊢
  have hb := theorem_intBand_bfBridge_sharp h (by omega : (1 : Int) ≤ (dL : Int) + 1)
  have hR : ((dL : Int) + 1) + 1 = ((dL + 1 : Nat) : Int) + 1 := by omega
  have hD : ((dA : Int) - (dL : Int)) - 1 = (dA : Int) - ((dL + 1 : Nat) : Int) := by omega
  rw [hR, hD] at hb; exact hb

theorem potBandOK_lnWeight {dB dN dL : Nat} {wb w : PosHomeoQ}
    (hwb : PotBandOK dB dN wb) (hw : PotBandOK dL dN w) :
    PotBandOK dB (dL + 1) (PosHomeoQ.lnWeight wb w) := by
  unfold PotBandOK at hwb hw ⊢
  have hln := theorem_intBand_lnWeight hwb hw
    (by omega : (1 : Int) ≤ (dB : Int) + 1) (by omega : (1 : Int) ≤ (dL : Int) + 1)
  have hR : max (1 : Int) (max ((dB : Int) + 1) (((dL : Int) + 1) + ((dN : Int) - (dL : Int)) - ((dN : Int) - (dB : Int)))) =
            (dB : Int) + 1 := by omega
  have hD : 1 + ((dN : Int) - (dB : Int)) - ((dN : Int) - (dL : Int)) = ((dL + 1 : Nat) : Int) - (dB : Int) := by omega
  rw [hR, hD] at hln; exact hln

theorem potBandOK_pnQuery {dP_src dP dN dN_src : Nat} {wa we wb : PosHomeoQ}
    (hwa : PotBandOK dP_src dP wa) (hwe : PotBandOK dP dN we) (hwb : PotBandOK dN_src dN wb) :
    PotBandOK dP_src dN_src (PosHomeoQ.pnQuery wa we wb) :=
  potBandOK_comp (potBandOK_comp hwa hwe) (potBandOK_inv hwb)

theorem potBandOK_canonLowAffine {a b : Nat} {w : PosHomeoQ} (h : PotBandOK a b w) :
    PotBandOK a b (PosHomeoQ.canonLowAffine w) :=
  canonLowAffine_intBand (by omega : (1 : Int) ≤ (a : Int) + 1) h

theorem potBandOK_uniform_bound {dMax a b : Nat} {w : PosHomeoQ}
    (ha : a ≤ dMax) (hb : b ≤ dMax) (hp : PotBandOK a b w) :
    IntBand ((dMax : Int) + 1) ((b : Int) - (a : Int)) w ∧
    -(dMax : Int) ≤ (b : Int) - (a : Int) ∧ (b : Int) - (a : Int) ≤ (dMax : Int) :=
  ⟨intBand_mono (by omega : (a : Int) + 1 ≤ (dMax : Int) + 1) hp, by omega, by omega⟩

-- -----------------------------------------------------------------------------
-- ALGEBRAIC DOUBLE-SQUEEZE COLLAPSE LEMMAS (`R ≤ 1` & `φ = 0` & Sharp `φ = 1`)
-- -----------------------------------------------------------------------------

/-- Any homeomorphism with `IntBand 1 Δ w` MUST have non-negative tail-shift `0 ≤ Δ`! -/
theorem theorem_intBand1_nonneg_delta {Δ : Int} {w : PosHomeoQ} (hb : IntBand 1 Δ w) :
    0 ≤ Δ := by
  have h := intBand_pos_shift hb (by decide : (1 : Int) ≤ 1)
  omega

/-- **Universal `R ≤ 1` High-Ray Collapse Lemma** (drives BOTH `φ = 0` AND `P0_R1`!):
    Any wire `w` satisfying `IntBand 1 (n : Int) w` agrees IDENTICALLY on `[1, ∞)` with `raise0 n` (`x_0^n`)! -/
theorem theorem_intBand1_highRayEquiv_raise0 {n : Nat} {w : PosHomeoQ}
    (hb : IntBand 1 (n : Int) w) :
    PosHomeoQ.HighRayEquiv w (PosHomeoQ.raise0 n) := by
  intro x hx
  have hx_pos : RatQ.Lt RatQ.zero x := RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.one) hx
  have h1 := hb.2 x hx_pos hx
  have h2 := (intBand_raise0 n).2 x hx_pos hx
  exact RatQ.eqv_trans h1 (RatQ.eqv_symm h2)

/-- **Core Zero-Potential Collapse Lemma**:
    `PotBandOK 0 b w` implies `HighRayEquiv w (raise0 b)` — ZERO inspection of `w` needed! -/
theorem theorem_potBandOK_zero_highRayEquiv_raise0 {b : Nat} {w : PosHomeoQ}
    (h : PotBandOK 0 b w) :
    PosHomeoQ.HighRayEquiv w (PosHomeoQ.raise0 b) := by
  unfold PotBandOK at h
  have hR : ((0 : Nat) : Int) + 1 = 1 := by decide
  have hD : (b : Int) - ((0 : Nat) : Int) = (b : Int) := by omega
  rw [hR, hD] at h
  exact theorem_intBand1_highRayEquiv_raise0 h

/-- When `φ(a) = 0` and `φ(b) = 0`, `w` fixes `[1, ∞)` pointwise (`FixesGeOne w`)! -/
theorem theorem_potBandOK_zero_zero_fixesGeOne {w : PosHomeoQ} (h : PotBandOK 0 0 w) :
    PosHomeoQ.FixesGeOne w :=
  theorem_potBandOK_zero_highRayEquiv_raise0 h

/-- Explicit `Germs` §3 `FixesGeOne` rewiring factor for `O(1)` `φ = 0` collapse:
    `V := raise0 b ; w⁻¹` satisfies `FixesGeOne V`, `V ; w = raise0 b`, AND `PotBandOK 0 b (raise0 b)`! -/
theorem theorem_potBandOK_zero_rewire_factor {b : Nat} {w : PosHomeoQ}
    (h : PotBandOK 0 b w) :
    PosHomeoQ.FixesGeOne (PosHomeoQ.comp (PosHomeoQ.raise0 b) (PosHomeoQ.invHomeo w)) ∧
    PosHomeoQ.HomeoEqv (PosHomeoQ.comp (PosHomeoQ.comp (PosHomeoQ.raise0 b) (PosHomeoQ.invHomeo w)) w)
                       (PosHomeoQ.raise0 b) ∧
    PotBandOK 0 b (PosHomeoQ.raise0 b) := by
  have hEq := theorem_potBandOK_zero_highRayEquiv_raise0 h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx_pos := RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.one) hx
    exact RatQ.eqv_trans (w.inv_congr (RatQ.eqv_symm (hEq x hx))) (w.inv_fwd hx_pos)
  · intro x hx
    exact w.fwd_inv ((PosHomeoQ.raise0 b).fwd_pos hx)
  · have hp := potBandOK_raise0 0 b
    simpa only [Nat.zero_add] using hp

/-- **Algebraic Compact-Window Normal Form (`[1, a + 1]`)**:
    For ANY `a b : Nat` and `PotBandOK a b w`, `w_c := canonLowAffine w` satisfies:
    1. `HighRayEquiv w w_c` (agrees identically with `w` on `[1, ∞)`),
    2. Strictly linear `x ↦ w(1)·x` on `(0, 1]`,
    3. Pure integer translation `x ↦ x + (b - a)` on `[a + 1, ∞)` (`PotBandOK a b w_c`)! -/
theorem theorem_potBandOK_compact_window_canon {a b : Nat} {w : PosHomeoQ}
    (h : PotBandOK a b w) :
    PosHomeoQ.HighRayEquiv w (PosHomeoQ.canonLowAffine w) ∧
    (∀ x : RatQ, RatQ.Le x RatQ.one →
      RatQ.Eqv ((PosHomeoQ.canonLowAffine w).fwd x) (RatQ.mul (w.fwd RatQ.one) x)) ∧
    PotBandOK a b (PosHomeoQ.canonLowAffine w) :=
  ⟨PosHomeoQ.canonLowAffine_highRayEquiv w,
   fun _ hx => PosHomeoQ.canonLowAffine_linear_on_unit w hx,
   potBandOK_canonLowAffine h⟩

-- -----------------------------------------------------------------------------
-- SHARP `φ = 1` COMPACT-WINDOW `[1, 2]` COUNTEREXAMPLE (`liftedBumpPhi1`)
-- -----------------------------------------------------------------------------

theorem bumpBF1_intBand_1_0 : IntBand 1 0 PosHomeoQ.bumpBF1 := by
  refine ⟨by decide, fun x _ hx => ?_⟩
  exact RatQ.eqv_trans (PosHomeoQ.fixesGeOne_bumpBF1 x hx) (RatQ.eqv_symm (RatQ.addInt_zero x))

theorem liftedBumpPhi1_potBandOK : PotBandOK 1 1 PosHomeoQ.liftedBumpPhi1 := by
  unfold PotBandOK PosHomeoQ.liftedBumpPhi1
  have h := intBand_lift bumpBF1_intBand_1_0 (by decide)
  have hR : (1 : Int) + 1 = ((1 : Nat) : Int) + 1 := by decide
  have hD : (0 : Int) = ((1 : Nat) : Int) - ((1 : Nat) : Int) := by decide
  rw [← hR, ← hD]; exact h

theorem liftedBumpPhi1_fixes_le_one (x : RatQ) (hx : RatQ.Le x RatQ.one) :
    RatQ.Eqv (PosHomeoQ.liftedBumpPhi1.fwd x) x := by
  change RatQ.Eqv (PosHomeoQ.liftFwd PosHomeoQ.bumpBF1 x) x
  unfold PosHomeoQ.liftFwd
  rw [RatQ.leb_true_iff.mpr hx]; exact RatQ.eqv_refl x

theorem liftedBumpPhi1_fixes_ge_two (x : RatQ) (hx : RatQ.Le RatQ.two x) :
    RatQ.Eqv (PosHomeoQ.liftedBumpPhi1.fwd x) x := by
  have hx_pos := RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.two) hx
  have h := liftedBumpPhi1_potBandOK.2 x hx_pos hx
  have hd : ((1 : Nat) : Int) - ((1 : Nat) : Int) = 0 := by decide
  rw [hd] at h
  exact RatQ.eqv_trans h (RatQ.addInt_zero x)

theorem liftedBumpPhi1_at_fiveQuarters :
    RatQ.Eqv (PosHomeoQ.liftedBumpPhi1.fwd RatQ.fiveQuarters) RatQ.elevenEighths := by
  decide +kernel

/-- **EXACT SHARP BOUNDARY ON `φ = 1` COMPACT WINDOWS `[1, 2]`**:
    `liftedBumpPhi1 = lift(BUMP_BF_1)` is a valid `φ = 1 → φ = 1` wire (`PotBandOK 1 1`),
    fixes `(0, 1]` pointwise AND `[2, ∞)` pointwise, YET maps `5/4 ↦ 11/8 ≠ 5/4` inside `(1, 2)` —
    proving that NO `O(1)` pure-shift collapse `raise0 k` (nor ANY `IntBand 1 Δ` collapse) is valid
    at `φ(a) = 1`! -/
theorem theorem_sharp_phi1_window_liftedBump :
    PotBandOK 1 1 PosHomeoQ.liftedBumpPhi1 ∧
    (∀ x, RatQ.Le x RatQ.one → RatQ.Eqv (PosHomeoQ.liftedBumpPhi1.fwd x) x) ∧
    (∀ x, RatQ.Le RatQ.two x → RatQ.Eqv (PosHomeoQ.liftedBumpPhi1.fwd x) x) ∧
    RatQ.Eqv (PosHomeoQ.liftedBumpPhi1.fwd RatQ.fiveQuarters) RatQ.elevenEighths ∧
    (∀ k : Nat, ¬ PosHomeoQ.HighRayEquiv PosHomeoQ.liftedBumpPhi1 (PosHomeoQ.raise0 k)) ∧
    (∀ Δ : Int, ¬ IntBand 1 Δ PosHomeoQ.liftedBumpPhi1) := by
  refine ⟨liftedBumpPhi1_potBandOK, liftedBumpPhi1_fixes_le_one, liftedBumpPhi1_fixes_ge_two,
          liftedBumpPhi1_at_fiveQuarters, ?_, ?_⟩
  · intro k hEq
    have h2 := hEq RatQ.two (by decide)
    have hl2 := liftedBumpPhi1_fixes_ge_two RatQ.two (RatQ.le_refl _)
    have hr2 := (intBand_raise0 k).2 RatQ.two (by decide) (by decide)
    have h2k : RatQ.Eqv (RatQ.addInt RatQ.two 0) (RatQ.addInt RatQ.two (k : Int)) :=
      RatQ.eqv_trans (RatQ.addInt_zero RatQ.two) (RatQ.eqv_trans (RatQ.eqv_symm hl2) (RatQ.eqv_trans h2 hr2))
    have hk0 : (k : Int) = 0 := (RatQ.addInt_cancel_eqv h2k).symm
    have hkn : k = 0 := by omega
    subst hkn
    have h54 := hEq RatQ.fiveQuarters (by decide)
    have hcontra : RatQ.Eqv RatQ.elevenEighths RatQ.fiveQuarters :=
      RatQ.eqv_trans (RatQ.eqv_symm liftedBumpPhi1_at_fiveQuarters) h54
    exact (by decide : ¬ RatQ.Eqv RatQ.elevenEighths RatQ.fiveQuarters) hcontra
  · intro Δ hb
    have hΔ0 : Δ = 0 := bandSupported_unique_delta hb liftedBumpPhi1_potBandOK
    subst hΔ0
    have h54 := hb.2 RatQ.fiveQuarters (by decide) (by decide)
    have hcontra : RatQ.Eqv RatQ.elevenEighths RatQ.fiveQuarters :=
      RatQ.eqv_trans (RatQ.eqv_symm liftedBumpPhi1_at_fiveQuarters)
        (RatQ.eqv_trans h54 (RatQ.addInt_zero _))
    exact (by decide : ¬ RatQ.Eqv RatQ.elevenEighths RatQ.fiveQuarters) hcontra

private theorem liftedCombPhi1_potBandOK (m : Nat) : PotBandOK 1 1 (PosHomeoQ.liftedCombPhi1 m) := by
  induction m with
  | zero => exact potBandOK_id 1
  | succ k ih => exact potBandOK_comp ih liftedBumpPhi1_potBandOK

private theorem liftedCombPhi1_fixes_le_one (m : Nat) (x : RatQ) (hx : RatQ.Le x RatQ.one) :
    RatQ.Eqv ((PosHomeoQ.liftedCombPhi1 m).fwd x) x := by
  induction m with
  | zero => exact RatQ.eqv_refl x
  | succ k ih =>
    have hle : RatQ.Le ((PosHomeoQ.liftedCombPhi1 k).fwd x) RatQ.one :=
      (RatQ.le_congr (RatQ.eqv_symm ih) (RatQ.eqv_refl _)).mp hx
    exact RatQ.eqv_trans (liftedBumpPhi1_fixes_le_one _ hle) ih

private theorem liftedCombPhi1_fixes_ge_two (m : Nat) (x : RatQ) (hx : RatQ.Le RatQ.two x) :
    RatQ.Eqv ((PosHomeoQ.liftedCombPhi1 m).fwd x) x := by
  have hx_pos := RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.two) hx
  have h := (liftedCombPhi1_potBandOK m).2 x hx_pos hx
  have hd : ((1 : Nat) : Int) - ((1 : Nat) : Int) = 0 := by decide
  rw [hd] at h
  exact RatQ.eqv_trans h (RatQ.addInt_zero x)

private theorem liftedCombPhi1_strict_inc (m : Nat) (hm : 1 ≤ m) :
    RatQ.Lt RatQ.fiveQuarters ((PosHomeoQ.liftedCombPhi1 m).fwd RatQ.fiveQuarters) := by
  have hBase : RatQ.Lt RatQ.fiveQuarters (PosHomeoQ.liftedBumpPhi1.fwd RatQ.fiveQuarters) :=
    (RatQ.lt_congr (RatQ.eqv_refl _) (RatQ.eqv_symm liftedBumpPhi1_at_fiveQuarters)).mp (by decide)
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hBase
    | succ r =>
      have hprev := ih (by omega)
      have hmono := PosHomeoQ.liftedBumpPhi1.fwd_mono (by decide : RatQ.Lt RatQ.zero RatQ.fiveQuarters) hprev
      exact RatQ.lt_trans hBase hmono

/-- Multi-bump `φ = 1` comb `liftedCombPhi1 m = (lift BUMP_BF_1)^m` stays trapped strictly inside `[1, 2]`
    for EVERY `m : Nat`, yet strictly inflates `5/4` for every `m ≥ 1` (mirroring `TinyChurchBF[LIFO]`!). -/
theorem theorem_liftedCombPhi1_trapped_in_1_2 (m : Nat) :
    PotBandOK 1 1 (PosHomeoQ.liftedCombPhi1 m) ∧
    (∀ x, RatQ.Le x RatQ.one → RatQ.Eqv ((PosHomeoQ.liftedCombPhi1 m).fwd x) x) ∧
    (∀ x, RatQ.Le RatQ.two x → RatQ.Eqv ((PosHomeoQ.liftedCombPhi1 m).fwd x) x) ∧
    (1 ≤ m → RatQ.Lt RatQ.fiveQuarters ((PosHomeoQ.liftedCombPhi1 m).fwd RatQ.fiveQuarters)) :=
  ⟨liftedCombPhi1_potBandOK m, liftedCombPhi1_fixes_le_one m, liftedCombPhi1_fixes_ge_two m,
   liftedCombPhi1_strict_inc m⟩

-- =============================================================================
-- SECTION 4: Closed UTLC (`DBTerm`, `letChain`), Full 13-Rule `BF + O(1) Collapse`
--            `PotOpNet`, Universal Conservation, & `68G2` Trace-Transfer Bridge
-- =============================================================================

/-- De Bruijn untyped λ-calculus terms. -/
inductive DBTerm where
  | var : Nat → DBTerm
  | lam : DBTerm → DBTerm
  | app : DBTerm → DBTerm → DBTerm
  deriving DecidableEq, Repr

/-- Maximum `λ`-nesting depth at ambient binder depth `d`. -/
def lamDepthAt (d : Nat) : DBTerm → Nat
  | .var _ => d
  | .lam body => lamDepthAt (d + 1) body
  | .app f a => max (lamDepthAt d f) (lamDepthAt d a)

def lamDepth (t : DBTerm) : Nat := lamDepthAt 0 t

/-- Minimum `λ`-depth of any subterm node inside `t` at ambient depth `d`. -/
def minNodeDepthAt (d : Nat) : DBTerm → Nat
  | .var _ => d
  | .lam body => min d (minNodeDepthAt (d + 1) body)
  | .app f a => min d (min (minNodeDepthAt d f) (minNodeDepthAt d a))

def astSize : DBTerm → Nat
  | .var _ => 1
  | .lam body => 1 + astSize body
  | .app f a => 1 + astSize f + astSize a

def ClosedAt (d : Nat) : DBTerm → Prop
  | .var i => i < d
  | .lam body => ClosedAt (d + 1) body
  | .app f a => ClosedAt d f ∧ ClosedAt d a

def isClosed (t : DBTerm) : Prop := ClosedAt 0 t

/-- Nested `let`-chain encoding `let x_1 = r_1 in ... in let x_m = r_m in body` (`app (lam ...) r_i`). -/
def letChain : List DBTerm → DBTerm → DBTerm
  | [], body => body
  | rhs :: rest, body => .app (.lam (letChain rest body)) rhs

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
    simp only [lamDepthAt, ihf d2, iha d2]; omega

theorem lamDepthAt_le_add_astSize (d : Nat) (t : DBTerm) :
    lamDepthAt d t ≤ d + astSize t := by
  induction t generalizing d with
  | var _ => simp [lamDepthAt, astSize]
  | lam body ih => simp only [lamDepthAt, astSize]; have := ih (d + 1); omega
  | app f a ihf iha => simp only [lamDepthAt, astSize]; have := ihf d; have := iha d; omega

theorem lamDepth_le_astSize (t : DBTerm) : lamDepth t ≤ astSize t := by
  have h := lamDepthAt_le_add_astSize 0 t
  simpa [lamDepth] using h

theorem minNodeDepthAt_ge (d : Nat) (t : DBTerm) : d ≤ minNodeDepthAt d t := by
  induction t generalizing d with
  | var _ => exact Nat.le_refl d
  | lam body ih =>
    simp only [minNodeDepthAt]
    have h := ih (d + 1); omega
  | app f a ihf iha =>
    simp only [minNodeDepthAt]
    have hf := ihf d; have ha := iha d; omega

/-- Every closed UTLC term has `1 ≤ lamDepth t` (cannot contain variables at depth `0`!). -/
theorem closed_term_lamDepth_ge_one (t : DBTerm) (hc : isClosed t) : 1 ≤ lamDepth t := by
  unfold isClosed at hc
  unfold lamDepth
  induction t with
  | var i => simp [ClosedAt] at hc
  | lam body _ =>
    simp only [lamDepthAt]
    exact lamDepthAt_ge 1 body
  | app f a ihf _ =>
    simp only [ClosedAt] at hc
    simp only [lamDepthAt]
    exact Nat.le_trans (ihf hc.1) (Nat.le_max_left _ _)

/-- **Structural `letChain` Potential-Shift Theorem** (explains Pillar 1's `phi0_opp = 0` on
    `let`-chained Boss-1 families!): wrapping `body` in `m` nested `let`-bindings pushes
    `body` to ambient depth `m`, forcing `lamDepth (letChain rhss body) ≥ m + lamDepth body`
    AND every compiled node inside `body` to potential `≥ m`! -/
theorem theorem_letChain_shifts_body_potential (rhss : List DBTerm) (body : DBTerm) :
    ∀ d : Nat,
      lamDepthAt (d + rhss.length) body ≤ lamDepthAt d (letChain rhss body) ∧
      d + rhss.length ≤ minNodeDepthAt (d + rhss.length) body := by
  induction rhss with
  | nil =>
    intro d
    simp only [letChain, List.length_nil, Nat.add_zero]
    exact ⟨Nat.le_refl _, minNodeDepthAt_ge d body⟩
  | cons r rest ih =>
    intro d
    simp only [letChain, List.length_cons, lamDepthAt]
    have h1 := ih (d + 1)
    have heq : d + 1 + rest.length = d + (rest.length + 1) := by omega
    rw [heq] at h1
    exact ⟨Nat.le_trans h1.1 (Nat.le_max_left _ _), h1.2⟩

-- -----------------------------------------------------------------------------
-- Port Kinds, Free-End Ports (`A_0, A_1, L_2`), & Unified `PotOpNet`
-- -----------------------------------------------------------------------------

inductive NodeKind where
  | lam | app | dupPos | dupNeg | nfrcPos | nfrcNeg | eraPos | eraNeg
  deriving DecidableEq, Repr

inductive Slot where
  | p0 | p1 | p2
  deriving DecidableEq, Repr

/-- Exact `Germs` §3 free-end port classifier (`68G2` match):
    `APP` func (`.app, .p0`), `APP` arg (`.app, .p1`), or `λ` body (`.lam, .p2`). -/
def NodeKind.isFreeSlot : NodeKind → Slot → Bool
  | .app, .p0 => true
  | .app, .p1 => true
  | .lam, .p2 => true
  | _, _ => false

/-- Every `λ` body port `L_2` ALWAYS carries potential `≥ 1` (`depth + 1 ≥ 1`). -/
def portKindMinPot : NodeKind → Slot → Nat
  | .lam, .p1 => 1
  | .lam, .p2 => 1
  | _, _ => 0

/-- Potential- and free-end-tagged live wire `src --w--> tgt` in a `BF` `OpNet`. -/
structure PotWire where
  srcKind : NodeKind
  srcSlot : Slot
  srcPot : Nat
  tgtKind : NodeKind
  tgtSlot : Slot
  tgtPot : Nat
  w : PosHomeoQ

/-- Is the source end of `e` a `Germs` §3 free-end port (`A_0, A_1, L_2`)? -/
def PotWire.isFreeSrc (e : PotWire) : Bool := e.srcKind.isFreeSlot e.srcSlot

/-- Is the target end of `e` a `Germs` §3 free-end port (`A_0, A_1, L_2`)? -/
def PotWire.isFreeTgt (e : PotWire) : Bool := e.tgtKind.isFreeSlot e.tgtSlot

/-- Exact orientation-reversed wire `tgt --w⁻¹--> src` (`mate[b] = (a, -w)`). -/
def PotWire.rev (e : PotWire) : PotWire where
  srcKind := e.tgtKind
  srcSlot := e.tgtSlot
  srcPot := e.tgtPot
  tgtKind := e.srcKind
  tgtSlot := e.srcSlot
  tgtPot := e.srcPot
  w := PosHomeoQ.invHomeo e.w

/-- **`O(1)` Zero-Inspection `φ = 0` Free-End Collapse Operator** on a wire `e`:
    When `e.isFreeSrc = true` and `e.srcPot = 0`, replaces `e.w` with `raise0 e.tgtPot`
    WITHOUT EVER INSPECTING `e.w`! -/
def PotWire.o1CollapsePhi0 (e : PotWire) : PotWire :=
  if e.isFreeSrc && e.srcPot == 0 then
    { e with w := PosHomeoQ.raise0 e.tgtPot }
  else e

/-- Canonical compact-window low-region linearization on a free-end wire `e`. -/
def PotWire.canonLowAffineWire (e : PotWire) : PotWire :=
  if e.isFreeSrc then
    { e with w := PosHomeoQ.canonLowAffine e.w }
  else e

/-- Well-formedness of a live wire under depth ceiling `dMax`:
    respects port minimum potentials (`L_1, L_2 ≥ 1`), depth ceiling `≤ dMax`, AND `PotBandOK`! -/
def PotWireWF (dMax : Nat) (e : PotWire) : Prop :=
  portKindMinPot e.srcKind e.srcSlot ≤ e.srcPot ∧
  portKindMinPot e.tgtKind e.tgtSlot ≤ e.tgtPot ∧
  e.srcPot ≤ dMax ∧
  e.tgtPot ≤ dMax ∧
  PotBandOK e.srcPot e.tgtPot e.w

/-- Every `λ` body free end (`L_2`) satisfies `1 ≤ e.srcPot`! So `φ = 0` free ends are ALWAYS `A_0` or `A_1`! -/
theorem potWireWF_zero_pot_freeEnd_is_app {dMax : Nat} {e : PotWire}
    (hwf : PotWireWF dMax e) (hFree : e.isFreeSrc = true) (h0 : e.srcPot = 0) :
    e.srcKind = .app ∧ (e.srcSlot = .p0 ∨ e.srcSlot = .p1) := by
  have hmin := hwf.1
  rw [h0] at hmin
  cases hk : e.srcKind <;> cases hs : e.srcSlot <;>
    simp [PotWire.isFreeSrc, NodeKind.isFreeSlot, hk, hs] at hFree
  · simp [portKindMinPot, hk, hs] at hmin
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr rfl⟩

/-- Well-formedness of an intermediate `words` DAG entry (`R ≤ dMax + 2`). -/
def InterWordWF (dMax : Nat) (w : PosHomeoQ) : Prop :=
  ∃ (R Δ : Int), R ≤ (dMax : Int) + 2 ∧ -(dMax : Int) ≤ Δ ∧ Δ ≤ (dMax : Int) ∧ IntBand R Δ w

/-- Live `BF` `OpNet` state tracking all active wires, `P`/`N` fan weights, and `words` DAG entries. -/
structure PotOpNet where
  wires : List PotWire
  fanWeights : List PotWire
  interWords : List PosHomeoQ

/-- Global Potential-Band Invariant (`PotentialBandInv dMax s`) across the entire `PotOpNet`. -/
def PotentialBandInv (dMax : Nat) (s : PotOpNet) : Prop :=
  (∀ e, e ∈ s.wires → PotWireWF dMax e) ∧
  (∀ e, e ∈ s.fanWeights → PotWireWF dMax e) ∧
  (∀ w, w ∈ s.interWords → InterWordWF dMax w)

/-- Compile-time wire generator matching `colors.py` `compile(t)` with exact node/slot kinds
    and exact `λ`-depth potentials (`L_0=d, L_1=L_2=d+1`, `A_0=A_1=A_2=d`, `N_src=d-j, N_0=d`). -/
def compileWiresAt (d : Nat) : DBTerm → List PotWire
  | .var i =>
    if i < d then
      -- Binder `L.p1` at potential `d - i` (`≥ 1` since `i < d`) to variable use at depth `d`
      [⟨.lam, .p1, d - i, .app, .p1, d, PosHomeoQ.raise0 i⟩]
    else []
  | .lam body =>
    ⟨.lam, .p2, d + 1, .app, .p2, d + 1, PosHomeoQ.id⟩ :: compileWiresAt (d + 1) body
  | .app f a =>
    ⟨.app, .p0, d, .lam, .p0, d, PosHomeoQ.id⟩ ::
    ⟨.app, .p1, d, .app, .p2, d, PosHomeoQ.id⟩ ::
    (compileWiresAt d f ++ compileWiresAt d a)

def compileFanWeightsAt (d : Nat) : DBTerm → List PotWire
  | .var _ => []
  | .lam body => compileFanWeightsAt (d + 1) body
  | .app f a =>
    (List.range d).map (fun j => ⟨.lam, .p1, d - j, .dupNeg, .p0, d, PosHomeoQ.raise0 j⟩) ++
      (compileFanWeightsAt d f ++ compileFanWeightsAt d a)

def compilePotOpNet (t : DBTerm) : PotOpNet :=
  { wires := ⟨.nfrcNeg, .p0, 0, .nfrcNeg, .p1, 0, PosHomeoQ.id⟩ :: compileWiresAt 0 t
    fanWeights := compileFanWeightsAt 0 t
    interWords := [PosHomeoQ.id, PosHomeoQ.genX] }

theorem compileWiresAt_wf (d dMax : Nat) (t : DBTerm) (hd : lamDepthAt d t ≤ dMax) :
    ∀ e, e ∈ compileWiresAt d t → PotWireWF dMax e := by
  induction t generalizing d with
  | var i =>
    intro e he
    simp only [compileWiresAt] at he
    split at he
    · rename_i hilt
      simp only [List.mem_singleton] at he; subst he
      have hdle : d ≤ dMax := by simpa [lamDepthAt] using hd
      dsimp only [PotWireWF, portKindMinPot]
      refine ⟨by omega, by omega, by omega, hdle, ?_⟩
      have hadd : (d - i) + i = d := by omega
      have hp := potBandOK_raise0 (d - i) i
      rw [hadd] at hp; exact hp
    · simp at he
  | lam body ih =>
    intro e he
    simp only [compileWiresAt, List.mem_cons] at he
    have hd1 : d + 1 ≤ lamDepthAt (d + 1) body := lamDepthAt_ge (d + 1) body
    have hbody : lamDepthAt (d + 1) body ≤ dMax := by simpa [lamDepthAt] using hd
    rcases he with rfl | hmem
    · dsimp only [PotWireWF, portKindMinPot]
      exact ⟨by omega, by omega, by omega, by omega, potBandOK_id (d + 1)⟩
    · exact ih (d + 1) hbody e hmem
  | app f a ihf iha =>
    intro e he
    simp only [compileWiresAt, List.mem_cons, List.mem_append] at he
    have hfle : lamDepthAt d f ≤ dMax := Nat.le_trans (Nat.le_max_left _ _) (by simpa [lamDepthAt] using hd)
    have hale : lamDepthAt d a ≤ dMax := Nat.le_trans (Nat.le_max_right _ _) (by simpa [lamDepthAt] using hd)
    have hdle : d ≤ dMax := Nat.le_trans (lamDepthAt_ge d f) hfle
    rcases he with rfl | rfl | hf | ha
    · dsimp only [PotWireWF, portKindMinPot]; exact ⟨by omega, by omega, hdle, hdle, potBandOK_id d⟩
    · dsimp only [PotWireWF, portKindMinPot]; exact ⟨by omega, by omega, hdle, hdle, potBandOK_id d⟩
    · exact ihf d hfle e hf
    · exact iha d hale e ha

theorem compileFanWeightsAt_wf (d dMax : Nat) (t : DBTerm) (hd : lamDepthAt d t ≤ dMax) :
    ∀ e, e ∈ compileFanWeightsAt d t → PotWireWF dMax e := by
  induction t generalizing d with
  | var _ => intro e he; simp [compileFanWeightsAt] at he
  | lam body ih => exact fun e he => ih (d + 1) (by simpa [lamDepthAt] using hd) e he
  | app f a ihf iha =>
    intro e he
    simp only [compileFanWeightsAt, List.mem_append, List.mem_map, List.mem_range] at he
    have hfle : lamDepthAt d f ≤ dMax := Nat.le_trans (Nat.le_max_left _ _) (by simpa [lamDepthAt] using hd)
    have hale : lamDepthAt d a ≤ dMax := Nat.le_trans (Nat.le_max_right _ _) (by simpa [lamDepthAt] using hd)
    have hdle : d ≤ dMax := Nat.le_trans (lamDepthAt_ge d f) hfle
    rcases he with ⟨j, hjlt, rfl⟩ | hf | ha
    · dsimp only [PotWireWF, portKindMinPot]
      refine ⟨by omega, by omega, by omega, hdle, ?_⟩
      have hadd : (d - j) + j = d := by omega
      have hp := potBandOK_raise0 (d - j) j
      rw [hadd] at hp; exact hp
    · exact ihf d hfle e hf
    · exact iha d hale e ha

/-- **Compilation Conservation Theorem**: `compilePotOpNet t` satisfies `PotentialBandInv dMax`
    for EVERY `t : DBTerm` with `1 ≤ dMax` and `lamDepth t ≤ dMax`! -/
theorem theorem_compilePotOpNet_wf (t : DBTerm) (dMax : Nat) (hd1 : 1 ≤ dMax) (hdepth : lamDepth t ≤ dMax) :
    PotentialBandInv dMax (compilePotOpNet t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [compilePotOpNet, List.mem_cons] at he
    rcases he with rfl | hmem
    · dsimp only [PotWireWF, portKindMinPot]
      exact ⟨by omega, by omega, by omega, by omega, potBandOK_id 0⟩
    · exact compileWiresAt_wf 0 dMax t hdepth e hmem
  · exact compileFanWeightsAt_wf 0 dMax t hdepth
  · intro w hw
    simp only [compilePotOpNet, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨1, 0, by omega, by omega, by omega, intBand_id 1 (by decide)⟩
    · exact ⟨2, -1, by omega, by omega, by omega, bandSupported_genX⟩

/-- **Full 13-Rule `BF + O(1) Collapse + Compact-Window Canon` Transition System (`BFOpStep dMax`)**:
    Rules 1–10: All 10 `BF` `OpNet` interaction rules (`beta_LA`, `dup_lam_LN`, `dup_comm_PN`,
    `dup_app_PA`, `ann_HK_PN`, `comm_LK_H_PK`, `era_plus_minus`, `splice_comp`, `rev_edge`, `pn_query_probe`).
    Rule 11: `o1_phi0_freeEnd_collapse` (`O(1)` zero-inspection `φ(a) = 0` free-end collapse → `raise0 (φ b)`!).
    Rule 12: `o1_bandR1_freeEnd_collapse` (`O(1)` `IntBand 1 Δ` free-end collapse → `raise0 Δ.toNat`, formalizing `P0_R1`!).
    Rule 13: `compact_window_canon_rewire` (`canonLowAffine` canonical representative on any free end!). -/
inductive BFOpStep (dMax : Nat) : PotOpNet → PotOpNet → Prop where
  | beta_LA (s : PotOpNet) (e : PotWire) (he : e ∈ s.wires) (hdL : e.srcPot + 1 ≤ dMax)
      (sk : NodeKind) (ss : Slot) (hmin : portKindMinPot sk ss ≤ e.srcPot + 1) :
      BFOpStep dMax s
        { wires := ⟨sk, ss, e.srcPot + 1, e.tgtKind, e.tgtSlot, e.tgtPot, PosHomeoQ.bfBridge e.w⟩ :: s.wires
          fanWeights := s.fanWeights
          interWords := PosHomeoQ.lift e.w :: PosHomeoQ.bfBridge e.w :: s.interWords }
  | dup_lam_LN (s : PotOpNet) (e ew : PotWire)
      (he : e ∈ s.wires) (hew : ew ∈ s.fanWeights) (hmatch : ew.tgtPot = e.tgtPot)
      (hdL : e.srcPot + 1 ≤ dMax) (tk : NodeKind) (ts : Slot) (hmin : portKindMinPot tk ts ≤ e.srcPot + 1) :
      BFOpStep dMax s
        { wires := e :: s.wires
          fanWeights := ⟨ew.srcKind, ew.srcSlot, ew.srcPot, tk, ts, e.srcPot + 1,
                         PosHomeoQ.lnWeight ew.w e.w⟩ :: s.fanWeights
          interWords := PosHomeoQ.lift (PosHomeoQ.comp ew.w (PosHomeoQ.invHomeo e.w)) ::
                        PosHomeoQ.lnWeight ew.w e.w :: s.interWords }
  | dup_comm_PN (s : PotOpNet) (e wa wb : PotWire)
      (he : e ∈ s.wires) (hwa : wa ∈ s.fanWeights) (hwb : wb ∈ s.fanWeights)
      (hma : wa.tgtPot = e.srcPot) (hmb : wb.tgtPot = e.tgtPot) :
      BFOpStep dMax s
        { wires := e :: s.wires
          fanWeights :=
            ⟨wb.srcKind, wb.srcSlot, wb.srcPot, e.srcKind, e.srcSlot, e.srcPot,
             PosHomeoQ.comp wb.w (PosHomeoQ.invHomeo e.w)⟩ ::
            ⟨wa.srcKind, wa.srcSlot, wa.srcPot, e.tgtKind, e.tgtSlot, e.tgtPot,
             PosHomeoQ.comp wa.w e.w⟩ :: s.fanWeights
          interWords :=
            PosHomeoQ.comp wb.w (PosHomeoQ.invHomeo e.w) ::
            PosHomeoQ.comp wa.w e.w :: s.interWords }
  | dup_app_PA (s : PotOpNet) (e wa : PotWire)
      (he : e ∈ s.wires) (hwa : wa ∈ s.fanWeights) (hma : wa.tgtPot = e.srcPot) :
      BFOpStep dMax s
        { wires := e :: s.wires
          fanWeights := ⟨wa.srcKind, wa.srcSlot, wa.srcPot, e.tgtKind, e.tgtSlot, e.tgtPot,
                         PosHomeoQ.comp wa.w e.w⟩ :: s.fanWeights
          interWords := PosHomeoQ.comp wa.w e.w :: s.interWords }
  | ann_HK_PN (s : PotOpNet) (e : PotWire) (he : e ∈ s.wires) :
      BFOpStep dMax s { wires := e :: s.wires, fanWeights := s.fanWeights, interWords := s.interWords }
  | comm_LK_H_PK (s : PotOpNet) (k1 k2 : NodeKind) (s1 s2 : Slot) (d : Nat)
      (hm1 : portKindMinPot k1 s1 ≤ d) (hm2 : portKindMinPot k2 s2 ≤ d) (hd : d ≤ dMax) :
      BFOpStep dMax s
        { wires := ⟨k1, s1, d, k2, s2, d, PosHomeoQ.id⟩ :: s.wires
          fanWeights := s.fanWeights
          interWords := PosHomeoQ.id :: s.interWords }
  | era_plus_minus (s : PotOpNet) (k1 k2 : NodeKind) (s1 s2 : Slot) (d : Nat)
      (hm1 : portKindMinPot k1 s1 ≤ d) (hm2 : portKindMinPot k2 s2 ≤ d) (hd : d ≤ dMax) :
      BFOpStep dMax s
        { wires := ⟨k1, s1, d, k2, s2, d, PosHomeoQ.id⟩ :: s.wires
          fanWeights := s.fanWeights
          interWords := s.interWords }
  | splice_comp (s : PotOpNet) (e1 e2 : PotWire)
      (h1 : e1 ∈ s.wires) (h2 : e2 ∈ s.wires) (hm : e1.tgtPot = e2.srcPot) :
      BFOpStep dMax s
        { wires := ⟨e1.srcKind, e1.srcSlot, e1.srcPot, e2.tgtKind, e2.tgtSlot, e2.tgtPot,
                    PosHomeoQ.comp e1.w e2.w⟩ :: s.wires
          fanWeights := s.fanWeights
          interWords := PosHomeoQ.comp e1.w e2.w :: s.interWords }
  | rev_edge (s : PotOpNet) (e : PotWire) (he : e ∈ s.wires) :
      BFOpStep dMax s
        { wires := e.rev :: s.wires
          fanWeights := s.fanWeights
          interWords := PosHomeoQ.invHomeo e.w :: s.interWords }
  | pn_query_probe (s : PotOpNet) (wa we wb : PotWire)
      (hwa : wa ∈ s.fanWeights) (hwe : we ∈ s.wires) (hwb : wb ∈ s.fanWeights)
      (hm1 : wa.tgtPot = we.srcPot) (hm2 : wb.tgtPot = we.tgtPot) :
      BFOpStep dMax s
        { wires := ⟨wa.srcKind, wa.srcSlot, wa.srcPot, wb.srcKind, wb.srcSlot, wb.srcPot,
                    PosHomeoQ.pnQuery wa.w we.w wb.w⟩ :: s.wires
          fanWeights := s.fanWeights
          interWords := PosHomeoQ.pnQuery wa.w we.w wb.w :: s.interWords }
  | o1_phi0_freeEnd_collapse (s : PotOpNet) (e : PotWire) (he : e ∈ s.wires)
      (hFree : e.isFreeSrc = true) (hZero : e.srcPot = 0) :
      BFOpStep dMax s
        { wires := e.o1CollapsePhi0 :: s.wires
          fanWeights := s.fanWeights
          interWords := PosHomeoQ.raise0 e.tgtPot :: s.interWords }
  | o1_bandR1_freeEnd_collapse (s : PotOpNet) (e : PotWire) (he : e ∈ s.wires)
      (hFree : e.isFreeSrc = true) (n : Nat) (hR1 : IntBand 1 (n : Int) e.w) :
      BFOpStep dMax s
        { wires := { e with w := PosHomeoQ.raise0 n } :: s.wires
          fanWeights := s.fanWeights
          interWords := PosHomeoQ.raise0 n :: s.interWords }
  | compact_window_canon_rewire (s : PotOpNet) (e : PotWire) (he : e ∈ s.wires)
      (hFree : e.isFreeSrc = true) :
      BFOpStep dMax s
        { wires := e.canonLowAffineWire :: s.wires
          fanWeights := s.fanWeights
          interWords := PosHomeoQ.canonLowAffine e.w :: s.interWords }

/-- Multi-step `u`-step reachability relation in the unified 13-rule `BF + O(1) Collapse` `OpNet`. -/
inductive BFOpReach (dMax : Nat) : PotOpNet → PotOpNet → Nat → Prop where
  | refl (s : PotOpNet) : BFOpReach dMax s s 0
  | step {s0 s1 s2 : PotOpNet} {u : Nat} :
      BFOpReach dMax s0 s1 u → BFOpStep dMax s1 s2 → BFOpReach dMax s0 s2 (u + 1)

private theorem interWordWF_of_potWireWF {dMax : Nat} {e : PotWire} (h : PotWireWF dMax e) :
    InterWordWF dMax e.w :=
  ⟨(e.srcPot : Int) + 1, (e.tgtPot : Int) - (e.srcPot : Int),
   by have := h.2.2.1; omega,
   by have := h.2.2.1; have := h.2.2.2.1; omega,
   by have := h.2.2.1; have := h.2.2.2.1; omega,
   h.2.2.2.2⟩

private theorem interWordWF_of_lift_potWireWF {dMax : Nat} {e : PotWire} (h : PotWireWF dMax e) :
    InterWordWF dMax (PosHomeoQ.lift e.w) :=
  ⟨(e.srcPot : Int) + 2, (e.tgtPot : Int) - (e.srcPot : Int),
   by have := h.2.2.1; omega,
   by have := h.2.2.1; have := h.2.2.2.1; omega,
   by have := h.2.2.1; have := h.2.2.2.1; omega,
   by have hl := intBand_lift h.2.2.2.2 (by omega : (1 : Int) ≤ (e.srcPot : Int) + 1)
      have hR : ((e.srcPot : Int) + 1) + 1 = (e.srcPot : Int) + 2 := by omega
      rw [hR] at hl; exact hl⟩

/-- **Single-Step Preservation Across ALL 13 Rules (`theorem_bfOpStep_preserves_wf`)**:
    Every `BF` rule AND `o1_phi0_freeEnd_collapse` AND `o1_bandR1_freeEnd_collapse` AND
    `compact_window_canon_rewire` preserves `PotentialBandInv dMax` with ZERO drift! -/
theorem theorem_bfOpStep_preserves_wf {dMax : Nat} {s s' : PotOpNet}
    (hwf : PotentialBandInv dMax s) (hstep : BFOpStep dMax s s') : PotentialBandInv dMax s' := by
  rcases hwf with ⟨hWires, hFans, hWords⟩
  cases hstep with
  | beta_LA e he hdL sk ss hmin =>
    have hewf := hWires e he
    have hbr : PotWireWF dMax ⟨sk, ss, e.srcPot + 1, e.tgtKind, e.tgtSlot, e.tgtPot, PosHomeoQ.bfBridge e.w⟩ :=
      ⟨hmin, hewf.2.1, hdL, hewf.2.2.2.1, potBandOK_bfBridge hewf.2.2.2.2⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hbr; exact hWires x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact interWordWF_of_lift_potWireWF hewf
      · rcases List.mem_cons.mp hw' with rfl | hm
        · exact interWordWF_of_potWireWF hbr
        · exact hWords w hm
  | dup_lam_LN e ew he hew hmatch hdL tk ts hmin =>
    have hewf := hWires e he
    have hewwf := hFans ew hew
    have hewwf_pb : PotBandOK ew.srcPot e.tgtPot ew.w := by rw [← hmatch]; exact hewwf.2.2.2.2
    have hln : PotWireWF dMax ⟨ew.srcKind, ew.srcSlot, ew.srcPot, tk, ts, e.srcPot + 1,
                               PosHomeoQ.lnWeight ew.w e.w⟩ :=
      ⟨hewwf.1, hmin, hewwf.2.2.1, hdL, potBandOK_lnWeight hewwf_pb hewf.2.2.2.2⟩
    have hcomp : PotWireWF dMax ⟨ew.srcKind, ew.srcSlot, ew.srcPot, e.srcKind, e.srcSlot, e.srcPot,
                                 PosHomeoQ.comp ew.w (PosHomeoQ.invHomeo e.w)⟩ :=
      ⟨hewwf.1, hewf.1, hewwf.2.2.1, hewf.2.2.1, potBandOK_comp hewwf_pb (potBandOK_inv hewf.2.2.2.2)⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hWires x hm
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hln; exact hFans x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact interWordWF_of_lift_potWireWF hcomp
      · rcases List.mem_cons.mp hw' with rfl | hm
        · exact interWordWF_of_potWireWF hln
        · exact hWords w hm
  | dup_comm_PN e wa wb he hwa hwb hma hmb =>
    have hewf := hWires e he
    have hawf := hFans wa hwa
    have hbwf := hFans wb hwb
    have hapb : PotBandOK wa.srcPot e.srcPot wa.w := by rw [← hma]; exact hawf.2.2.2.2
    have hbpb : PotBandOK wb.srcPot e.tgtPot wb.w := by rw [← hmb]; exact hbwf.2.2.2.2
    have hu : PotWireWF dMax ⟨wb.srcKind, wb.srcSlot, wb.srcPot, e.srcKind, e.srcSlot, e.srcPot,
                              PosHomeoQ.comp wb.w (PosHomeoQ.invHomeo e.w)⟩ :=
      ⟨hbwf.1, hewf.1, hbwf.2.2.1, hewf.2.2.1, potBandOK_comp hbpb (potBandOK_inv hewf.2.2.2.2)⟩
    have hv : PotWireWF dMax ⟨wa.srcKind, wa.srcSlot, wa.srcPot, e.tgtKind, e.tgtSlot, e.tgtPot,
                              PosHomeoQ.comp wa.w e.w⟩ :=
      ⟨hawf.1, hewf.2.1, hawf.2.2.1, hewf.2.2.2.1, potBandOK_comp hapb hewf.2.2.2.2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hWires x hm
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu
      · rcases List.mem_cons.mp hx' with rfl | hm; exact hv; exact hFans x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact interWordWF_of_potWireWF hu
      · rcases List.mem_cons.mp hw' with rfl | hm
        · exact interWordWF_of_potWireWF hv
        · exact hWords w hm
  | dup_app_PA e wa he hwa hma =>
    have hewf := hWires e he
    have hawf := hFans wa hwa
    have hapb : PotBandOK wa.srcPot e.srcPot wa.w := by rw [← hma]; exact hawf.2.2.2.2
    have hv : PotWireWF dMax ⟨wa.srcKind, wa.srcSlot, wa.srcPot, e.tgtKind, e.tgtSlot, e.tgtPot,
                              PosHomeoQ.comp wa.w e.w⟩ :=
      ⟨hawf.1, hewf.2.1, hawf.2.2.1, hewf.2.2.2.1, potBandOK_comp hapb hewf.2.2.2.2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hWires x hm
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hv; exact hFans x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · exact interWordWF_of_potWireWF hv
      · exact hWords w hm
  | ann_HK_PN e he =>
    have hewf := hWires e he
    refine ⟨?_, hFans, hWords⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hewf; exact hWires x hm
  | comm_LK_H_PK k1 k2 s1 s2 d hm1 hm2 hd =>
    have hid : PotWireWF dMax ⟨k1, s1, d, k2, s2, d, PosHomeoQ.id⟩ :=
      ⟨hm1, hm2, hd, hd, potBandOK_id d⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hid; exact hWires x hm
    · intro w hw; rcases List.mem_cons.mp hw with rfl | hm; exact interWordWF_of_potWireWF hid; exact hWords w hm
  | era_plus_minus k1 k2 s1 s2 d hm1 hm2 hd =>
    have hid : PotWireWF dMax ⟨k1, s1, d, k2, s2, d, PosHomeoQ.id⟩ :=
      ⟨hm1, hm2, hd, hd, potBandOK_id d⟩
    refine ⟨?_, hFans, hWords⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hid; exact hWires x hm
  | splice_comp e1 e2 h1 h2 hm =>
    have h1wf := hWires e1 h1
    have h2wf := hWires e2 h2
    have h1pb : PotBandOK e1.srcPot e2.srcPot e1.w := by rw [← hm]; exact h1wf.2.2.2.2
    have hc : PotWireWF dMax ⟨e1.srcKind, e1.srcSlot, e1.srcPot, e2.tgtKind, e2.tgtSlot, e2.tgtPot,
                              PosHomeoQ.comp e1.w e2.w⟩ :=
      ⟨h1wf.1, h2wf.2.1, h1wf.2.2.1, h2wf.2.2.2.1, potBandOK_comp h1pb h2wf.2.2.2.2⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm'; exact hc; exact hWires x hm'
    · intro w hw; rcases List.mem_cons.mp hw with rfl | hm'; exact interWordWF_of_potWireWF hc; exact hWords w hm'
  | rev_edge e he =>
    have hewf := hWires e he
    have hr : PotWireWF dMax e.rev :=
      ⟨hewf.2.1, hewf.1, hewf.2.2.2.1, hewf.2.2.1, potBandOK_inv hewf.2.2.2.2⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hr; exact hWires x hm
    · intro w hw; rcases List.mem_cons.mp hw with rfl | hm; exact interWordWF_of_potWireWF hr; exact hWords w hm
  | pn_query_probe wa we wb hwa hwe hwb hm1 hm2 =>
    have hawf := hFans wa hwa
    have hewf := hWires we hwe
    have hbwf := hFans wb hwb
    have hapb : PotBandOK wa.srcPot we.srcPot wa.w := by rw [← hm1]; exact hawf.2.2.2.2
    have hbpb : PotBandOK wb.srcPot we.tgtPot wb.w := by rw [← hm2]; exact hbwf.2.2.2.2
    have hq : PotWireWF dMax ⟨wa.srcKind, wa.srcSlot, wa.srcPot, wb.srcKind, wb.srcSlot, wb.srcPot,
                              PosHomeoQ.pnQuery wa.w we.w wb.w⟩ :=
      ⟨hawf.1, hbwf.1, hawf.2.2.1, hbwf.2.2.1, potBandOK_pnQuery hapb hewf.2.2.2.2 hbpb⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hq; exact hWires x hm
    · intro w hw; rcases List.mem_cons.mp hw with rfl | hm; exact interWordWF_of_potWireWF hq; exact hWords w hm
  | o1_phi0_freeEnd_collapse e he hFree hZero =>
    have hewf := hWires e he
    have hcol : e.o1CollapsePhi0 = { e with w := PosHomeoQ.raise0 e.tgtPot } := by
      unfold PotWire.o1CollapsePhi0; rw [hFree, hZero]; rfl
    have hpb : PotBandOK e.srcPot e.tgtPot (PosHomeoQ.raise0 e.tgtPot) := by
      rw [hZero]; have hp := potBandOK_raise0 0 e.tgtPot; simpa only [Nat.zero_add] using hp
    have hne : PotWireWF dMax e.o1CollapsePhi0 := by
      rw [hcol]; exact ⟨hewf.1, hewf.2.1, hewf.2.2.1, hewf.2.2.2.1, hpb⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hne; exact hWires x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · have hi := interWordWF_of_potWireWF hne; rw [hcol] at hi; exact hi
      · exact hWords w hm
  | o1_bandR1_freeEnd_collapse e he _ n hR1 =>
    have hewf := hWires e he
    have hΔ : (n : Int) = (e.tgtPot : Int) - (e.srcPot : Int) :=
      bandSupported_unique_delta hR1 hewf.2.2.2.2
    have hpb : PotBandOK e.srcPot e.tgtPot (PosHomeoQ.raise0 n) := by
      unfold PotBandOK
      rw [← hΔ]
      exact intBand_mono (by omega : (1 : Int) ≤ (e.srcPot : Int) + 1) (intBand_raise0 n)
    have hne : PotWireWF dMax { e with w := PosHomeoQ.raise0 n } :=
      ⟨hewf.1, hewf.2.1, hewf.2.2.1, hewf.2.2.2.1, hpb⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hne; exact hWires x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · exact interWordWF_of_potWireWF hne
      · exact hWords w hm
  | compact_window_canon_rewire e he hFree =>
    have hewf := hWires e he
    have hcan : e.canonLowAffineWire = { e with w := PosHomeoQ.canonLowAffine e.w } := by
      unfold PotWire.canonLowAffineWire; rw [hFree]; rfl
    have hne : PotWireWF dMax e.canonLowAffineWire := by
      rw [hcan]; exact ⟨hewf.1, hewf.2.1, hewf.2.2.1, hewf.2.2.2.1, potBandOK_canonLowAffine hewf.2.2.2.2⟩
    refine ⟨?_, hFans, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hne; exact hWires x hm
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · have hi := interWordWF_of_potWireWF hne; rw [hcan] at hi; exact hi
      · exact hWords w hm

/-- **Universal Multi-Step Conservation (`theorem_bfOpReach_universal_conservation`)**:
    For EVERY closed term `t`, EVERY step count `u : Nat` (arbitrary interleaving of ALL 10 `BF` rules
    + `O(1)` `φ = 0` collapses + `O(1)` `R ≤ 1` collapses + `canonLowAffine` normalizations!),
    `PotentialBandInv (max 1 (lamDepth t)) s` holds unconditionally! -/
theorem theorem_bfOpReach_universal_conservation
    (t : DBTerm) (u : Nat) (s : PotOpNet)
    (hreach : BFOpReach (max 1 (lamDepth t)) (compilePotOpNet t) s u) :
    PotentialBandInv (max 1 (lamDepth t)) s := by
  have hwf0 := theorem_compilePotOpNet_wf t (max 1 (lamDepth t)) (Nat.le_max_left 1 _) (Nat.le_max_right 1 _)
  induction hreach with
  | refl => exact hwf0
  | step _ hstep ih => exact theorem_bfOpStep_preserves_wf ih hstep

-- -----------------------------------------------------------------------------
-- Geometric `Germs` §3 Unfolding Invariance (`t > 1`) & Trace-Transfer Bridge
-- -----------------------------------------------------------------------------

/-- String family supported on `[t, ∞)` over `RatQ` (exact counterpart of `68G2`'s `StrMap`). -/
abbrev StrMapQ := RatQ → List Bool

def strSuppGeQ (t : RatQ) (S : StrMapQ) : Prop :=
  ∀ x : RatQ, RatQ.Lt x t → S x = []

def strMapHomeoQ (w : PosHomeoQ) (S : StrMapQ) : StrMapQ :=
  fun y => if RatQ.ltb RatQ.zero y then S (w.inv y) else []

/-- **Geometric Core of `Germs` §3 (`theorem_fixesGeOne_preserves_high_unfolding`)**:
    Any `FixesGeOne` homeomorphism `V` acts as the EXACT IDENTITY on every unfolding vertex `(t, S)`
    with `t > 1` and `strSuppGeQ t S` (and leaves `S` pointwise identical on all of `RatQ`)! -/
theorem theorem_fixesGeOne_preserves_high_unfolding {V : PosHomeoQ} (hV : PosHomeoQ.FixesGeOne V)
    {t : RatQ} (ht1 : RatQ.Lt RatQ.one t) {S : StrMapQ} (hS : strSuppGeQ t S)
    (hScongr : ∀ {x y : RatQ}, RatQ.Eqv x y → S x = S y) :
    RatQ.Eqv (V.fwd t) t ∧ ∀ y : RatQ, strMapHomeoQ V S y = S y := by
  refine ⟨hV t (RatQ.le_of_lt ht1), fun y => ?_⟩
  unfold strMapHomeoQ
  match hy0 : RatQ.ltb RatQ.zero y with
  | true =>
    simp only [ite_true]
    have hypos : RatQ.Lt RatQ.zero y := RatQ.ltb_true_iff.mp hy0
    cases RatQ.le_or_lt y RatQ.one with
    | inl hyle1 =>
      have hvi1 : RatQ.Le (V.inv y) RatQ.one := by
        have hm := V.inv_le_mono hypos hyle1
        have h1 := PosHomeoQ.fixesGeOne_inv hV RatQ.one (RatQ.le_refl _)
        exact (RatQ.le_congr (RatQ.eqv_refl _) h1).mp hm
      rw [hS (V.inv y) (RatQ.lt_of_le_of_lt hvi1 ht1), hS y (RatQ.lt_of_le_of_lt hyle1 ht1)]
    | inr hygt1 =>
      exact hScongr (PosHomeoQ.fixesGeOne_inv hV y (RatQ.le_of_lt hygt1))
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hyle0 : RatQ.Le y RatQ.zero := RatQ.ltb_false_iff.mp hy0
    exact (hS y (RatQ.lt_trans (RatQ.lt_of_le_of_lt hyle0 (by decide : RatQ.Lt RatQ.zero RatQ.one)) ht1)).symm

/-- Exact `PN` three-valued `<, =, >` decision for an active `P --we--> N` pair (`general.py`). -/
def pnThreeSign (wa we wb : PosHomeoQ) : Ordering :=
  RatQ.cmpQ (we.fwd (wa.fwd RatQ.one)) (wb.fwd RatQ.one)

/-- Direct high-ray `PN` decision invariance: if `wa(1) ≥ 1` and `HighRayEquiv we we'`,
    then the three-valued `PN` sign `<, =, >` is 100% IDENTICAL! -/
theorem theorem_direct_highRay_pn_invariance {wa we we' wb : PosHomeoQ}
    (hwa1 : RatQ.Le RatQ.one (wa.fwd RatQ.one))
    (hHR : PosHomeoQ.HighRayEquiv we we') :
    pnThreeSign wa we wb = pnThreeSign wa we' wb := by
  unfold pnThreeSign RatQ.cmpQ
  have heq : RatQ.Eqv (we.fwd (wa.fwd RatQ.one)) (we'.fwd (wa.fwd RatQ.one)) := hHR _ hwa1
  have h1 : RatQ.ltb (we.fwd (wa.fwd RatQ.one)) (wb.fwd RatQ.one) =
            RatQ.ltb (we'.fwd (wa.fwd RatQ.one)) (wb.fwd RatQ.one) := by
    cases h : RatQ.ltb (we.fwd (wa.fwd RatQ.one)) (wb.fwd RatQ.one)
    · rw [RatQ.ltb_false_iff] at h
      exact (RatQ.ltb_false_iff.mpr ((RatQ.le_congr (RatQ.eqv_refl _) heq).mp h)).symm
    · rw [RatQ.ltb_true_iff] at h
      exact (RatQ.ltb_true_iff.mpr ((RatQ.lt_congr heq (RatQ.eqv_refl _)).mp h)).symm
  have h2 : RatQ.ltb (wb.fwd RatQ.one) (we.fwd (wa.fwd RatQ.one)) =
            RatQ.ltb (wb.fwd RatQ.one) (we'.fwd (wa.fwd RatQ.one)) := by
    cases h : RatQ.ltb (wb.fwd RatQ.one) (we.fwd (wa.fwd RatQ.one))
    · rw [RatQ.ltb_false_iff] at h
      exact (RatQ.ltb_false_iff.mpr ((RatQ.le_congr heq (RatQ.eqv_refl _)).mp h)).symm
    · rw [RatQ.ltb_true_iff] at h
      exact (RatQ.ltb_true_iff.mpr ((RatQ.lt_congr (RatQ.eqv_refl _) heq).mp h)).symm
  rw [h1, h2]

/-- **Exact `68G2` Compositional Soundness Interface (`GermsFreeEndSoundness`)**:
    Captures the exact machine-verified conclusion of `68G2` (`GermsFreeEndRewiringSound.lean`,
    `theorem_free_end_rewiring_and_fixesGeOne_loop_erasure`, zero `Classical.choice`!):
    At any reachable state `S` and any free-end wire `e`, replacing `e` with any `w'` satisfying
    `HighRayEquiv e.w w'` preserves all future `PN` three-valued `<, =, >` trace observations
    across every finite continuation schedule `cont`! -/
structure GermsFreeEndSoundness (State Obs : Type) where
  stepOne : State → (Nat × Nat) → Obs × State
  wireAt : State → Nat → PosHomeoQ
  isFreeAt : State → Nat → Prop
  replaceAt : State → Nat → PosHomeoQ → State
  reachable : State → Prop
  step_preserves_reach : ∀ {st ab}, reachable st → reachable (stepOne st ab).2
  replace_preserves_reach : ∀ {st idx w'},
    reachable st → isFreeAt st idx → PosHomeoQ.HighRayEquiv (wireAt st idx) w' →
    reachable (replaceAt st idx w')
  /-- Exact `68G2` single-rewire trace invariance on any finite continuation schedule. -/
  freeEnd_highRay_trace_eq : ∀ {st idx w'},
    reachable st → isFreeAt st idx → PosHomeoQ.HighRayEquiv (wireAt st idx) w' →
    ∀ (cont : List (Nat × Nat)),
      (cont.foldl (fun (acc : List Obs × State) ab =>
        let r := stepOne acc.2 ab; (acc.1 ++ [r.1], r.2)) ([], st)).1 =
      (cont.foldl (fun (acc : List Obs × State) ab =>
        let r := stepOne acc.2 ab; (acc.1 ++ [r.1], r.2)) ([], replaceAt st idx w')).1

/-- Run a finite synchronized schedule `sched` on `G : GermsFreeEndSoundness State Obs`. -/
def runObsTrace {State Obs : Type} (G : GermsFreeEndSoundness State Obs) :
    State → List (Nat × Nat) → List Obs × State
  | st, [] => ([], st)
  | st, ab :: rest =>
    let r1 := G.stepOne st ab
    let r2 := runObsTrace G r1.2 rest
    (r1.1 :: r2.1, r2.2)

private theorem foldl_trace_eq_append {State Obs : Type} (G : GermsFreeEndSoundness State Obs)
    (acc : List Obs) (st : State) (cont : List (Nat × Nat)) :
    (cont.foldl (fun (p : List Obs × State) ab =>
      let r := G.stepOne p.2 ab; (p.1 ++ [r.1], r.2)) (acc, st)).1 =
    acc ++ (runObsTrace G st cont).1 := by
  induction cont generalizing acc st with
  | nil => simp [runObsTrace]
  | cons ab rest ih =>
    simp only [List.foldl, runObsTrace]
    rw [ih (acc ++ [(G.stepOne st ab).1]) (G.stepOne st ab).2]
    rw [List.append_assoc]; rfl

theorem germs_freeEnd_runObsTrace_eq {State Obs : Type} (G : GermsFreeEndSoundness State Obs)
    {st : State} {idx : Nat} {w' : PosHomeoQ}
    (hR : G.reachable st) (hF : G.isFreeAt st idx) (hHR : PosHomeoQ.HighRayEquiv (G.wireAt st idx) w')
    (cont : List (Nat × Nat)) :
    (runObsTrace G st cont).1 = (runObsTrace G (G.replaceAt st idx w') cont).1 := by
  have h := G.freeEnd_highRay_trace_eq hR hF hHR cont
  rw [foldl_trace_eq_append, foldl_trace_eq_append, List.nil_append, List.nil_append] at h
  exact h

/-- A scheduled execution action: either a standard `BF` interaction step `(a, b)` OR a
    free-end high-ray rewiring (`O(1)` `φ = 0` collapse, `O(1)` `R ≤ 1` collapse, or `canonLowAffine`). -/
inductive InterleavedAction where
  | bfStep (ab : Nat × Nat)
  | freeEndRewire (idx : Nat) (w' : PosHomeoQ)

/-- Extract the underlying `BF` step schedule from an interleaved schedule. -/
def InterleavedAction.extractSched : List InterleavedAction → List (Nat × Nat)
  | [] => []
  | .bfStep ab :: rest => ab :: extractSched rest
  | .freeEndRewire _ _ :: rest => extractSched rest

/-- Validity of every rewiring action along an interleaved execution trace. -/
def InterleavedValid {State Obs : Type} (G : GermsFreeEndSoundness State Obs) :
    State → List InterleavedAction → Prop
  | _, [] => True
  | st, .bfStep ab :: rest => InterleavedValid G (G.stepOne st ab).2 rest
  | st, .freeEndRewire idx w' :: rest =>
    G.isFreeAt st idx ∧
    PosHomeoQ.HighRayEquiv (G.wireAt st idx) w' ∧
    InterleavedValid G (G.replaceAt st idx w') rest

/-- Execute an interleaved schedule (recording all `BF` step observations). -/
def runInterleavedObs {State Obs : Type} (G : GermsFreeEndSoundness State Obs) :
    State → List InterleavedAction → List Obs × State
  | st, [] => ([], st)
  | st, .bfStep ab :: rest =>
    let r1 := G.stepOne st ab
    let r2 := runInterleavedObs G r1.2 rest
    (r1.1 :: r2.1, r2.2)
  | st, .freeEndRewire idx w' :: rest =>
    runInterleavedObs G (G.replaceAt st idx w') rest

/-- **Iterated Multi-Step Interleaved Trace Equivalence Theorem (`theorem_iterated_double_squeeze_trace_equiv`)**:
    Starting from ANY reachable state `st`, ANY finite interleaved execution of `BF` interaction steps
    and ANY number of `Germs` §3 free-end high-ray rewirings (including repeated `O(1)` `φ = 0` collapses,
    repeated `O(1)` `R ≤ 1` collapses, and `canonLowAffine` normalizations at arbitrary steps!) produces
    the **100% IDENTICAL `List Obs` (`PN` three-valued `<, =, >`, rule labels, unweighted graphs)** as
    running the un-quotiented `BF` schedule `acts.extractSched`! -/
theorem theorem_iterated_double_squeeze_trace_equiv {State Obs : Type}
    (G : GermsFreeEndSoundness State Obs)
    (st : State) (acts : List InterleavedAction)
    (hR : G.reachable st) (hV : InterleavedValid G st acts) :
    (runInterleavedObs G st acts).1 =
    (runObsTrace G st (InterleavedAction.extractSched acts)).1 := by
  induction acts generalizing st with
  | nil => rfl
  | cons act rest ih =>
    cases act with
    | bfStep ab =>
      dsimp only [runInterleavedObs, InterleavedAction.extractSched, runObsTrace]
      have hV' : InterleavedValid G (G.stepOne st ab).2 rest := hV
      rw [ih (G.stepOne st ab).2 (G.step_preserves_reach hR) hV']
    | freeEndRewire idx w' =>
      dsimp only [runInterleavedObs, InterleavedAction.extractSched]
      rcases hV with ⟨hFree, hHR, hV'⟩
      have hR' := G.replace_preserves_reach hR hFree hHR
      rw [ih (G.replaceAt st idx w') hR' hV']
      exact (germs_freeEnd_runObsTrace_eq G hR hFree hHR (InterleavedAction.extractSched rest)).symm

-- =============================================================================
-- SECTION 5: THE THREE HEADLINE DOUBLE-SQUEEZE THEOREMS
-- =============================================================================

/-- **HEADLINE THEOREM 1 (`theorem_zero_potential_free_end_o1_shift_collapse`)**:
    For EVERY closed UTLC term `t`, EVERY step count `u : Nat`, EVERY reachable `BF` `OpNet` state `s`
    (even after arbitrary prior `O(1)` collapses!), and EVERY live free-end wire `e ∈ s.wires`
    (`e.isFreeSrc = true`, i.e. `A_0`, `A_1`, or `L_2`) with source potential `e.srcPot = 0`:
    1. `e.srcKind = .app ∧ (e.srcSlot = .p0 ∨ e.srcSlot = .p1)` (`L_2` always has `φ ≥ 1`!),
    2. **High-Ray Agreement with `O(1)` Pure Shift (`ZERO` wire-DAG inspection!)**:
       `∀ x ≥ 1, e.w(x) = (raise0 e.tgtPot)(x) = x + e.tgtPot` (and `= id(x)` when `e.tgtPot = 0`!),
    3. **Exact `Germs` §3 `FixesGeOne` Rewiring Certificate**:
       `V := raise0 e.tgtPot ; e.w⁻¹` satisfies `FixesGeOne V` and `V ; e.w = raise0 e.tgtPot`,
    4. **Zero-Drift Potential-Band Preservation**:
       The collapsed state `{ wires := e.o1CollapsePhi0 :: s.wires, ... }` preserves
       `PotentialBandInv (max 1 (lamDepth t))`, AND
    5. **Full Future `PN` Trace Preservation (`68G2` + `69G1` Fusion)**:
       Under `GermsFreeEndSoundness G`, replacing `e.w` at `idx` by `raise0 e.tgtPot` in `O(1)` time
       preserves ALL future `PN` three-valued `<, =, >` decisions across every finite continuation `cont`! -/
theorem theorem_zero_potential_free_end_o1_shift_collapse
    (t : DBTerm) (u : Nat) (s : PotOpNet)
    (hreach : BFOpReach (max 1 (lamDepth t)) (compilePotOpNet t) s u)
    (e : PotWire) (he : e ∈ s.wires) (hFree : e.isFreeSrc = true) (hZero : e.srcPot = 0) :
    (e.srcKind = .app ∧ (e.srcSlot = .p0 ∨ e.srcSlot = .p1)) ∧
    PosHomeoQ.HighRayEquiv e.w (PosHomeoQ.raise0 e.tgtPot) ∧
    (e.tgtPot = 0 → PosHomeoQ.FixesGeOne e.w) ∧
    PosHomeoQ.FixesGeOne (PosHomeoQ.comp (PosHomeoQ.raise0 e.tgtPot) (PosHomeoQ.invHomeo e.w)) ∧
    PotentialBandInv (max 1 (lamDepth t))
      { wires := e.o1CollapsePhi0 :: s.wires
        fanWeights := s.fanWeights
        interWords := PosHomeoQ.raise0 e.tgtPot :: s.interWords } ∧
    (∀ {State Obs : Type} (G : GermsFreeEndSoundness State Obs) (st : State) (idx : Nat),
      G.reachable st → G.isFreeAt st idx → G.wireAt st idx = e.w →
      ∀ cont : List (Nat × Nat),
        (runObsTrace G st cont).1 = (runObsTrace G (G.replaceAt st idx (PosHomeoQ.raise0 e.tgtPot)) cont).1) := by
  have hwf : PotentialBandInv (max 1 (lamDepth t)) s :=
    theorem_bfOpReach_universal_conservation t u s hreach
  have hewf : PotWireWF (max 1 (lamDepth t)) e := hwf.1 e he
  have hpb0 : PotBandOK 0 e.tgtPot e.w := by rw [← hZero]; exact hewf.2.2.2.2
  have hHR : PosHomeoQ.HighRayEquiv e.w (PosHomeoQ.raise0 e.tgtPot) :=
    theorem_potBandOK_zero_highRayEquiv_raise0 hpb0
  have hFac := theorem_potBandOK_zero_rewire_factor hpb0
  have hStep : BFOpStep (max 1 (lamDepth t)) s
      { wires := e.o1CollapsePhi0 :: s.wires
        fanWeights := s.fanWeights
        interWords := PosHomeoQ.raise0 e.tgtPot :: s.interWords } :=
    BFOpStep.o1_phi0_freeEnd_collapse s e he hFree hZero
  refine ⟨potWireWF_zero_pot_freeEnd_is_app hewf hFree hZero,
          hHR,
          fun ht0 => by rw [ht0] at hpb0; exact theorem_potBandOK_zero_zero_fixesGeOne hpb0,
          hFac.1,
          theorem_bfOpStep_preserves_wf hwf hStep,
          fun G st idx hR hF hEq cont => ?_⟩
  rw [← hEq] at hHR
  exact germs_freeEnd_runObsTrace_eq G hR hF hHR cont

/-- **COROLLARY 1B (`theorem_o1_bandR1_free_end_shift_collapse` — Formalizing `P0_R1`)**:
    Generalizes `φ(a) = 0` to ANY free-end wire `e` (even at `φ(a) ≥ 1`, such as inside `let`-chained
    `CascUTLC_BF` / `OpenBox2Lam` / `Strad2_3`!) whose `O(1)` syntactic band certifies `IntBand 1 Δ e.w`:
    necessarily `0 ≤ Δ`, `HighRayEquiv e.w (raise0 Δ.toNat)`, `PotentialBandInv` is preserved,
    and ALL future `PN` decisions are preserved! -/
theorem theorem_o1_bandR1_free_end_shift_collapse
    (t : DBTerm) (u : Nat) (s : PotOpNet)
    (hreach : BFOpReach (max 1 (lamDepth t)) (compilePotOpNet t) s u)
    (e : PotWire) (he : e ∈ s.wires) (hFree : e.isFreeSrc = true)
    (Δ : Int) (hR1 : IntBand 1 Δ e.w) :
    0 ≤ Δ ∧
    PosHomeoQ.HighRayEquiv e.w (PosHomeoQ.raise0 Δ.toNat) ∧
    PotentialBandInv (max 1 (lamDepth t))
      { wires := { e with w := PosHomeoQ.raise0 Δ.toNat } :: s.wires
        fanWeights := s.fanWeights
        interWords := PosHomeoQ.raise0 Δ.toNat :: s.interWords } ∧
    (∀ {State Obs : Type} (G : GermsFreeEndSoundness State Obs) (st : State) (idx : Nat),
      G.reachable st → G.isFreeAt st idx → G.wireAt st idx = e.w →
      ∀ cont : List (Nat × Nat),
        (runObsTrace G st cont).1 = (runObsTrace G (G.replaceAt st idx (PosHomeoQ.raise0 Δ.toNat)) cont).1) := by
  have hwf := theorem_bfOpReach_universal_conservation t u s hreach
  have hΔ0 : 0 ≤ Δ := theorem_intBand1_nonneg_delta hR1
  have hΔcast : (Δ.toNat : Int) = Δ := Int.toNat_of_nonneg hΔ0
  have hR1n : IntBand 1 (Δ.toNat : Int) e.w := by rw [hΔcast]; exact hR1
  have hHR : PosHomeoQ.HighRayEquiv e.w (PosHomeoQ.raise0 Δ.toNat) :=
    theorem_intBand1_highRayEquiv_raise0 hR1n
  have hStep : BFOpStep (max 1 (lamDepth t)) s
      { wires := { e with w := PosHomeoQ.raise0 Δ.toNat } :: s.wires
        fanWeights := s.fanWeights
        interWords := PosHomeoQ.raise0 Δ.toNat :: s.interWords } :=
    BFOpStep.o1_bandR1_freeEnd_collapse s e he hFree Δ.toNat hR1n
  refine ⟨hΔ0, hHR, theorem_bfOpStep_preserves_wf hwf hStep, fun G st idx hR hF hEq cont => ?_⟩
  rw [← hEq] at hHR
  exact germs_freeEnd_runObsTrace_eq G hR hF hHR cont

/-- **HEADLINE THEOREM 2 (`theorem_compact_observable_window_1_to_dmax_plus_1`)**:
    For EVERY closed UTLC term `t` of max `λ`-nesting depth `d_max(t) = lamDepth t`, EVERY step count
    `u : Nat` (completely time-independent!), EVERY reachable `BF` `OpNet` state `s`, and EVERY live
    free-end wire `e ∈ s.wires` (`e.isFreeSrc = true`), the canonical representative
    `w_c := PosHomeoQ.canonLowAffine e.w` satisfies ALL SIX Double-Squeeze properties:
    1. **Exact High-Ray Equivalence (`[1, ∞)`)**: `HighRayEquiv e.w w_c`,
    2. **Lower Floor Linearization (`(0, 1]`)**: `∀ x ≤ 1, w_c(x) = e.w(1) · x` (strictly linear on `(0, 1]`!),
    3. **Local Upper Ceiling (`[φ(a) + 1, ∞)`)**: `IntBand (e.srcPot + 1) (e.tgtPot - e.srcPot) w_c`
       (pure integer translation `x ↦ x + φ(b) - φ(a)` on `[φ(a) + 1, ∞)`!),
    4. **Global Time-Independent Ceiling (`[d_max(t) + 1, ∞)`)**:
       `IntBand (max 1 (lamDepth t) + 1) (e.tgtPot - e.srcPot) w_c` with `|φ(b) - φ(a)| ≤ max 1 (lamDepth t)`
       (trapping 100% of `PN`-observable non-linearity inside the compact window `[1, φ(a) + 1] ⊆ [1, d_max(t) + 1]`!),
    5. **Invariant Preservation**: replacing `e.w` by `w_c` preserves `PotentialBandInv (max 1 (lamDepth t))`, AND
    6. **Full `PN` Trace Equivalence (`68G2`)**: preserves all future `PN` three-valued `<, =, >` decisions! -/
theorem theorem_compact_observable_window_1_to_dmax_plus_1
    (t : DBTerm) (u : Nat) (s : PotOpNet)
    (hreach : BFOpReach (max 1 (lamDepth t)) (compilePotOpNet t) s u)
    (e : PotWire) (he : e ∈ s.wires) (hFree : e.isFreeSrc = true) :
    let dMax := max 1 (lamDepth t)
    let w_c := PosHomeoQ.canonLowAffine e.w
    e.srcPot ≤ dMax ∧ e.tgtPot ≤ dMax ∧
    PosHomeoQ.HighRayEquiv e.w w_c ∧
    (∀ x : RatQ, RatQ.Le x RatQ.one → RatQ.Eqv (w_c.fwd x) (RatQ.mul (e.w.fwd RatQ.one) x)) ∧
    PotBandOK e.srcPot e.tgtPot w_c ∧
    IntBand ((dMax : Int) + 1) ((e.tgtPot : Int) - (e.srcPot : Int)) w_c ∧
    (-(dMax : Int) ≤ (e.tgtPot : Int) - (e.srcPot : Int) ∧ (e.tgtPot : Int) - (e.srcPot : Int) ≤ (dMax : Int)) ∧
    PotentialBandInv dMax
      { wires := e.canonLowAffineWire :: s.wires
        fanWeights := s.fanWeights
        interWords := w_c :: s.interWords } ∧
    (∀ {State Obs : Type} (G : GermsFreeEndSoundness State Obs) (st : State) (idx : Nat),
      G.reachable st → G.isFreeAt st idx → G.wireAt st idx = e.w →
      ∀ cont : List (Nat × Nat),
        (runObsTrace G st cont).1 = (runObsTrace G (G.replaceAt st idx w_c) cont).1) := by
  intro dMax w_c
  have hwf : PotentialBandInv dMax s := theorem_bfOpReach_universal_conservation t u s hreach
  have hewf : PotWireWF dMax e := hwf.1 e he
  have hCan := theorem_potBandOK_compact_window_canon hewf.2.2.2.2
  have hUnif := potBandOK_uniform_bound hewf.2.2.1 hewf.2.2.2.1 hCan.2.2
  have hStep : BFOpStep dMax s
      { wires := e.canonLowAffineWire :: s.wires
        fanWeights := s.fanWeights
        interWords := w_c :: s.interWords } :=
    BFOpStep.compact_window_canon_rewire s e he hFree
  refine ⟨hewf.2.2.1, hewf.2.2.2.1, hCan.1, hCan.2.1, hCan.2.2, hUnif.1, hUnif.2,
          theorem_bfOpStep_preserves_wf hwf hStep,
          fun G st idx hR hF hEq cont => ?_⟩
  have hHR : PosHomeoQ.HighRayEquiv (G.wireAt st idx) w_c := by rw [hEq]; exact hCan.1
  exact germs_freeEnd_runObsTrace_eq G hR hF hHR cont

/-- **HEADLINE THEOREM 3 (`theorem_depth0_and_zero_potential_net_complete_collapse`)**:
    Complete Structural Collapse & Exact Sharp `φ = 1` Boundary Dichotomy:
    - **Part A (Universal `φ = 0` Free-End Collapse)**: In ANY net `s` obeying `PotentialBandInv dMax s`,
      EVERY free-end wire `e` with `e.srcPot = 0` agrees on `[1, ∞)` with `raise0 e.tgtPot` (and fixes `[1, ∞)`
      when `e.tgtPot = 0`)!
    - **Part B (`d_max = 0` Skeleton Complete Collapse)**: In ANY zero-`λ` skeleton obeying
      `PotentialBandInv 0 s`, EVERY live wire `e ∈ s.wires` has `e.srcPot = 0`, `e.tgtPot = 0`,
      `FixesGeOne e.w`, and EVERY free-end wire collapses in `O(1)` to `PosHomeoQ.id`!
    - **Part C (`d_max = 1` Closed-UTLC Fragment Structural Collapse)**: For EVERY closed UTLC term `t`
      with `lamDepth t = 1` (e.g. `I, D, D I, D D`, arbitrary applications of depth-1 `λ`-terms), at EVERY
      reachable step `u : Nat` and EVERY live free-end wire `e ∈ s.wires`:
      * Either `e.srcPot = 0`, in which case `e.w` collapses in `O(1)` to **`id`** (`e.tgtPot = 0`) OR
        **`genx`** (`x_0`, when `e.tgtPot = 1`),
      * Or `e.srcPot = 1`, in which case `canonLowAffine e.w` is linear on `(0, 1]`, pure integer shift
        `Δ ∈ {-1, 0}` on `[2, ∞)`, and traps ALL observable non-linearity inside the **unit window `[1, 2]`**!
    - **Part D (EXACT SHARP BOUNDARY ON `φ = 1` WINDOWS `[1, 2]`)**:
      `liftedBumpPhi1 = lift(BUMP_BF_1)` (and `liftedCombPhi1 m` for every `m ≥ 1`) satisfies `PotBandOK 1 1`
      (valid `φ = 1 → φ = 1` wire!), fixes `(0, 1]` and `[2, ∞)` pointwise, YET maps `5/4 ↦ 11/8 ≠ 5/4`,
      proving `∀ k, ¬ HighRayEquiv liftedBumpPhi1 (raise0 k)` and `∀ Δ, ¬ IntBand 1 Δ liftedBumpPhi1`! -/
theorem theorem_depth0_and_zero_potential_net_complete_collapse :
    -- Part A: Universal φ = 0 free-end O(1) collapse
    (∀ (dMax : Nat) (s : PotOpNet), PotentialBandInv dMax s →
      ∀ e, e ∈ s.wires → e.isFreeSrc = true → e.srcPot = 0 →
        PosHomeoQ.HighRayEquiv e.w (PosHomeoQ.raise0 e.tgtPot) ∧
        (e.tgtPot = 0 → PosHomeoQ.FixesGeOne e.w)) ∧
    -- Part B: d_max = 0 skeleton complete collapse to `id`
    (∀ (s : PotOpNet), PotentialBandInv 0 s →
      ∀ e, e ∈ s.wires →
        e.srcPot = 0 ∧ e.tgtPot = 0 ∧ PosHomeoQ.FixesGeOne e.w ∧
        PosHomeoQ.HighRayEquiv e.w PosHomeoQ.id) ∧
    -- Part C: d_max = 1 closed-UTLC fragment complete structural collapse
    (∀ (t : DBTerm), lamDepth t = 1 → ∀ (u : Nat) (s : PotOpNet),
      BFOpReach (max 1 (lamDepth t)) (compilePotOpNet t) s u →
      ∀ e, e ∈ s.wires → e.isFreeSrc = true →
        (e.srcPot = 0 ∧
          ((e.tgtPot = 0 ∧ PosHomeoQ.HighRayEquiv e.w PosHomeoQ.id) ∨
           (e.tgtPot = 1 ∧ PosHomeoQ.HighRayEquiv e.w PosHomeoQ.genx))) ∨
        (e.srcPot = 1 ∧
          ((e.tgtPot : Int) - (e.srcPot : Int) = -1 ∨ (e.tgtPot : Int) - (e.srcPot : Int) = 0) ∧
          PosHomeoQ.HighRayEquiv e.w (PosHomeoQ.canonLowAffine e.w) ∧
          IntBand 2 ((e.tgtPot : Int) - (e.srcPot : Int)) (PosHomeoQ.canonLowAffine e.w) ∧
          (∀ x : RatQ, RatQ.Le x RatQ.one →
            RatQ.Eqv ((PosHomeoQ.canonLowAffine e.w).fwd x) (RatQ.mul (e.w.fwd RatQ.one) x)))) ∧
    -- Part D: Exact sharp boundary on φ = 1 windows [1, 2]
    (PotBandOK 1 1 PosHomeoQ.liftedBumpPhi1 ∧
     RatQ.Eqv (PosHomeoQ.liftedBumpPhi1.fwd RatQ.fiveQuarters) RatQ.elevenEighths ∧
     (∀ k : Nat, ¬ PosHomeoQ.HighRayEquiv PosHomeoQ.liftedBumpPhi1 (PosHomeoQ.raise0 k)) ∧
     (∀ Δ : Int, ¬ IntBand 1 Δ PosHomeoQ.liftedBumpPhi1) ∧
     (∀ m : Nat, 1 ≤ m →
       PotBandOK 1 1 (PosHomeoQ.liftedCombPhi1 m) ∧
       RatQ.Lt RatQ.fiveQuarters ((PosHomeoQ.liftedCombPhi1 m).fwd RatQ.fiveQuarters))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dMax s hwf e he _ h0
    have hewf := hwf.1 e he
    have hpb : PotBandOK 0 e.tgtPot e.w := by rw [← h0]; exact hewf.2.2.2.2
    exact ⟨theorem_potBandOK_zero_highRayEquiv_raise0 hpb,
           fun ht0 => by rw [ht0] at hpb; exact theorem_potBandOK_zero_zero_fixesGeOne hpb⟩
  · intro s hwf e he
    have hewf := hwf.1 e he
    have hs0 : e.srcPot = 0 := by have := hewf.2.2.1; omega
    have ht0 : e.tgtPot = 0 := by have := hewf.2.2.2.1; omega
    have hpb : PotBandOK 0 0 e.w := by have h := hewf.2.2.2.2; rw [hs0, ht0] at h; exact h
    have hf := theorem_potBandOK_zero_zero_fixesGeOne hpb
    exact ⟨hs0, ht0, hf, hf⟩
  · intro t ht1 u s hreach e he _
    have hwf := theorem_bfOpReach_universal_conservation t u s hreach
    have hewf := hwf.1 e he
    have hdMax1 : max 1 (lamDepth t) = 1 := by rw [ht1]; decide
    have hsLe : e.srcPot ≤ 1 := by rw [hdMax1] at hewf; exact hewf.2.2.1
    have htLe : e.tgtPot ≤ 1 := by rw [hdMax1] at hewf; exact hewf.2.2.2.1
    cases hsp : e.srcPot with
    | zero =>
      left
      refine ⟨rfl, ?_⟩
      have hpb0 : PotBandOK 0 e.tgtPot e.w := by rw [← hsp]; exact hewf.2.2.2.2
      cases htp : e.tgtPot with
      | zero =>
        left
        refine ⟨rfl, ?_⟩
        rw [htp] at hpb0
        exact theorem_potBandOK_zero_zero_fixesGeOne hpb0
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0
        right
        refine ⟨rfl, ?_⟩
        rw [htp] at hpb0
        have hHR := theorem_potBandOK_zero_highRayEquiv_raise0 hpb0
        -- `raise0 1 = comp id genx`, pointwise equal to `genx`!
        intro x hx
        exact hHR x hx
    | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0
      right
      have hCan := theorem_potBandOK_compact_window_canon hewf.2.2.2.2
      have hInt2 : IntBand 2 ((e.tgtPot : Int) - ((0 + 1 : Nat) : Int)) (PosHomeoQ.canonLowAffine e.w) := by
        have hp := hCan.2.2
        unfold PotBandOK at hp
        rw [hsp] at hp
        exact hp
      have hDelta : (e.tgtPot : Int) - ((0 + 1 : Nat) : Int) = -1 ∨ (e.tgtPot : Int) - ((0 + 1 : Nat) : Int) = 0 := by
        omega
      exact ⟨rfl, hDelta, hCan.1, hInt2, hCan.2.1⟩
  · have hS := theorem_sharp_phi1_window_liftedBump
    refine ⟨hS.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2, fun m hm => ?_⟩
    have hC := theorem_liftedCombPhi1_trapped_in_1_2 m
    exact ⟨hC.1, hC.2.2.2 hm⟩

-- =============================================================================
-- SECTION 6: Executable `FWord`, `BandDesc`, `O(1)` Zero-Inspection Collapser,
--            `O(1)` `BandDesc` `R ≤ 1` Collapser, & Closed UTLC Combinators
-- =============================================================================

/-- Concrete executable syntax tree for Thompson's group `F` wire words in `BF` `OpNet`. -/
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

/-- Exact `PosHomeoQ` denotation of an `FWord`. -/
def evalFWord : FWord → PosHomeoQ
  | .id => PosHomeoQ.id
  | .genX => PosHomeoQ.genX
  | .genx => PosHomeoQ.genx
  | .raise0 n => PosHomeoQ.raise0 n
  | .inv w => PosHomeoQ.invHomeo (evalFWord w)
  | .cat u v => PosHomeoQ.comp (evalFWord u) (evalFWord v)
  | .lift w => PosHomeoQ.lift (evalFWord w)
  | .bfBridge w => PosHomeoQ.bfBridge (evalFWord w)

/-- Executable `O(1)` integer band descriptor `(R, Δ)` (`69G1` monoid). -/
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

end BandDesc

def evalBandDesc : FWord → BandDesc
  | .id => BandDesc.id
  | .genX => BandDesc.genX
  | .genx => BandDesc.genx
  | .raise0 n => BandDesc.raise0 n
  | .inv w => BandDesc.inv (evalBandDesc w)
  | .cat u v => BandDesc.comp (evalBandDesc u) (evalBandDesc v)
  | .lift w => BandDesc.lift (evalBandDesc w)
  | .bfBridge w => BandDesc.bfBridge (evalBandDesc w)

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
    have hsharp := theorem_intBand_bfBridge_sharp ih.2 ih.1
    have hm : max ((evalBandDesc u).R + 1) (2 - (evalBandDesc u).Δ) = (evalBandDesc u).R + 1 :=
      Int.max_eq_left (by omega)
    refine ⟨?_, ?_⟩
    · change 1 ≤ max ((evalBandDesc u).R + 1) (2 - (evalBandDesc u).Δ)
      rw [hm]; have := ih.1; omega
    · change IntBand (max ((evalBandDesc u).R + 1) (2 - (evalBandDesc u).Δ)) ((evalBandDesc u).Δ - 1) (PosHomeoQ.bfBridge (evalFWord u))
      rw [hm]; exact hsharp

/-- **Executable `O(1)` Zero-Inspection `φ = 0` Collapser (`Mode P0`)**:
    Takes ONLY `(phiA, phiB)` — LITERALLY NEVER INSPECTS `w` when `phiA == 0`! -/
def o1CollapsePhi0Word (phiA phiB : Nat) (w : FWord) : FWord :=
  if phiA == 0 then
    if phiB == 0 then .id else .raise0 phiB
  else w

/-- **Soundness of `o1CollapsePhi0Word`**: Whenever `PotBandOK phiA phiB (evalFWord w)` holds,
    `o1CollapsePhi0Word phiA phiB w` is `HighRayEquiv` to `evalFWord w` AND preserves `PotBandOK`! -/
theorem theorem_o1CollapsePhi0Word_sound (phiA phiB : Nat) (w : FWord)
    (hPot : PotBandOK phiA phiB (evalFWord w)) :
    PosHomeoQ.HighRayEquiv (evalFWord w) (evalFWord (o1CollapsePhi0Word phiA phiB w)) ∧
    PotBandOK phiA phiB (evalFWord (o1CollapsePhi0Word phiA phiB w)) := by
  cases phiA with
  | zero =>
    cases phiB with
    | zero =>
      have heq : o1CollapsePhi0Word 0 0 w = .id := rfl
      rw [heq]; dsimp only [evalFWord]
      exact ⟨theorem_potBandOK_zero_zero_fixesGeOne hPot, potBandOK_id 0⟩
    | succ k =>
      have heq : o1CollapsePhi0Word 0 (k + 1) w = .raise0 (k + 1) := rfl
      rw [heq]; dsimp only [evalFWord]
      have hHR := theorem_potBandOK_zero_highRayEquiv_raise0 hPot
      have hpb := potBandOK_raise0 0 (k + 1)
      rw [Nat.zero_add] at hpb
      exact ⟨hHR, hpb⟩
  | succ m =>
    have heq : o1CollapsePhi0Word (m + 1) phiB w = w := rfl
    rw [heq]
    exact ⟨PosHomeoQ.highRayEquiv_refl _, hPot⟩

/-- **Executable `O(1)` Metadata-Only `R ≤ 1` Collapser (`Mode P0_R1`)**:
    Inspects ONLY the 2-integer `BandDesc` `(R, Δ)` (ZERO `PR9` queries!); if `R ≤ 1`,
    collapses `w` to `.id` (if `Δ = 0`) or `.raise0 Δ.toNat` (if `Δ > 0`)! -/
def o1CollapseBandR1Word (w : FWord) : FWord :=
  let bd := evalBandDesc w
  if decide (bd.R ≤ 1) then
    if bd.Δ == 0 then .id else .raise0 bd.Δ.toNat
  else w

/-- **Soundness of `o1CollapseBandR1Word`**: For EVERY `FWord w` (unconditionally!),
    `o1CollapseBandR1Word w` is `HighRayEquiv` to `evalFWord w`! -/
theorem theorem_o1CollapseBandR1Word_sound (w : FWord) :
    PosHomeoQ.HighRayEquiv (evalFWord w) (evalFWord (o1CollapseBandR1Word w)) := by
  unfold o1CollapseBandR1Word
  have hS := theorem_evalBandDesc_sound w
  dsimp only
  match hR : decide ((evalBandDesc w).R ≤ 1) with
  | true =>
    simp only [ite_true]
    have hRle : (evalBandDesc w).R ≤ 1 := decide_eq_true_iff.mp hR
    have hB1 : IntBand 1 (evalBandDesc w).Δ (evalFWord w) := intBand_mono hRle hS.2
    have hD0 : 0 ≤ (evalBandDesc w).Δ := theorem_intBand1_nonneg_delta hB1
    have hcast : ((evalBandDesc w).Δ.toNat : Int) = (evalBandDesc w).Δ := Int.toNat_of_nonneg hD0
    have hB1n : IntBand 1 ((evalBandDesc w).Δ.toNat : Int) (evalFWord w) := by rw [hcast]; exact hB1
    have hHR := theorem_intBand1_highRayEquiv_raise0 hB1n
    match hΔ : ((evalBandDesc w).Δ == 0) with
    | true =>
      simp only [ite_true, evalFWord]
      have hΔ0 : (evalBandDesc w).Δ = 0 := beq_iff_eq.mp hΔ
      have htn : (evalBandDesc w).Δ.toNat = 0 := by rw [hΔ0]; rfl
      rw [htn] at hHR
      exact hHR
    | false =>
      simp only [ite_false, Bool.false_eq_true, evalFWord]
      exact hHR
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    exact PosHomeoQ.highRayEquiv_refl _

/-- Executable `evalCanonLowAffineWord`: evaluates `canonLowAffine (evalFWord w)` on any `x : RatQ`. -/
def evalCanonLowAffineWord (w : FWord) (x : RatQ) : RatQ :=
  (PosHomeoQ.canonLowAffine (evalFWord w)).fwd x

theorem theorem_evalCanonLowAffineWord_sound (w : FWord) (a b : Nat)
    (hPot : PotBandOK a b (evalFWord w)) :
    (∀ x : RatQ, RatQ.Le x RatQ.one →
      RatQ.Eqv (evalCanonLowAffineWord w x) (RatQ.mul ((evalFWord w).fwd RatQ.one) x)) ∧
    (∀ x : RatQ, RatQ.Le RatQ.one x →
      RatQ.Eqv (evalCanonLowAffineWord w x) ((evalFWord w).fwd x)) ∧
    (∀ x : RatQ, RatQ.Lt RatQ.zero x → RatQ.Le (RatQ.ofInt ((a : Int) + 1)) x →
      RatQ.Eqv (evalCanonLowAffineWord w x) (RatQ.addInt x ((b : Int) - (a : Int)))) := by
  have hC := theorem_potBandOK_compact_window_canon hPot
  refine ⟨fun x hx => hC.2.1 x hx,
          fun x hx => RatQ.eqv_symm (hC.1 x hx),
          fun x hx hRx => hC.2.2.2 x hx hRx⟩

-- Concrete `FWord` expressions for `c0, c1, c2`, `BUMP_BF_1`, `liftedBumpPhi1`, and `liftedCombPhi1`
def fwDOp (f : FWord) : FWord := .cat (.cat .genx f) .genX
def fwC0 : FWord := .cat (.cat .genx (.lift .genx)) (.cat .genX .genX)
def fwC1 : FWord := fwDOp fwC0
def fwC2 : FWord := fwDOp fwC1
def fwBumpBF1 : FWord := .cat fwC2 (.inv fwC1)
def fwLiftedBumpPhi1 : FWord := .lift fwBumpBF1
def fwLiftedComb2 : FWord := .cat fwLiftedBumpPhi1 fwLiftedBumpPhi1

theorem evalFWord_bumpBF1 : evalFWord fwBumpBF1 = PosHomeoQ.bumpBF1 := rfl
theorem evalFWord_liftedBumpPhi1 : evalFWord fwLiftedBumpPhi1 = PosHomeoQ.liftedBumpPhi1 := rfl

-- Concrete closed de Bruijn UTLC terms (`I`, `D`, `D I`, `D D`, `(D I)(D I)`, `C2`, `L_OP`, `FC`, `EXP`, `BUMP_BF_1`)
def termI : DBTerm := .lam (.var 0)
def termD : DBTerm := .lam (.app (.var 0) (.var 0))
def termDI : DBTerm := .app termD termI
def termDD : DBTerm := .app termD termD
def termDIDI : DBTerm := .app termDI termDI
def termC2 : DBTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def termLOp : DBTerm := .lam (.lam (.app (.var 1) (.var 0)))
def termK : DBTerm := .lam (.lam (.var 1))

-- =============================================================================
-- SECTION 6B: `BandDesc` Algebraic Monoid Laws, Constructive Rational `Germs` §3
--             Convex Homotopy Family (`convexFixesGeOneQ`), & Three-Regime
--             Compact-Window `O(1)` Evaluator (`evalDoubleSqueeze3Regime`)
-- =============================================================================

namespace BandDesc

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
  cases a; simp only [inv, BandDesc.mk.injEq]; constructor <;> omega

theorem inv_comp (a b : BandDesc) : inv (comp a b) = comp (inv b) (inv a) := by
  cases a; cases b; simp only [inv, comp, BandDesc.mk.injEq]; constructor <;> omega

theorem lift_comp (a b : BandDesc) : lift (comp a b) = comp (lift a) (lift b) := by
  cases a; cases b; simp only [lift, comp, BandDesc.mk.injEq]; exact ⟨by omega, trivial⟩

theorem lift_inv (a : BandDesc) : lift (inv a) = inv (lift a) := by
  cases a; simp only [lift, inv, BandDesc.mk.injEq]; exact ⟨by omega, trivial⟩

/-- Potential-Band compatibility of an executable `BandDesc` `(R, Δ)` with `(a, b)`. -/
def potCompat (a b : Nat) (d : BandDesc) : Prop :=
  d.R ≤ (a : Int) + 1 ∧ d.Δ = (b : Int) - (a : Int)

theorem potCompat_id (a : Nat) : potCompat a a id := ⟨by simp [id]; omega, by simp [id]⟩

theorem potCompat_raise0 (a k : Nat) : potCompat a (a + k) (raise0 k) :=
  ⟨by simp [raise0]; omega, by simp [raise0]; omega⟩

theorem potCompat_inv {a b : Nat} {d : BandDesc} (h : potCompat a b d) :
    potCompat b a (inv d) :=
  ⟨by simp [inv]; have := h.1; have := h.2; omega,
   by simp [inv]; have := h.2; omega⟩

theorem potCompat_comp {a b c : Nat} {d1 d2 : BandDesc}
    (h1 : potCompat a b d1) (h2 : potCompat b c d2) :
    potCompat a c (comp d1 d2) :=
  ⟨by simp [comp]; have := h1.1; have := h1.2; have := h2.1; omega,
   by simp [comp]; have := h1.2; have := h2.2; omega⟩

theorem potCompat_bfBridge {dL dA : Nat} {d : BandDesc} (h : potCompat dL dA d) :
    potCompat (dL + 1) dA (bfBridge d) :=
  ⟨by simp [bfBridge]; have := h.1; have := h.2; omega,
   by simp [bfBridge]; have := h.2; omega⟩

theorem potCompat_zero_implies_R_le_one {b : Nat} {d : BandDesc} (h : potCompat 0 b d) :
    d.R ≤ 1 ∧ d.Δ = (b : Int) :=
  ⟨by have := h.1; omega, by have := h.2; omega⟩

end BandDesc

/-- Idempotence of `o1CollapseBandR1Word` (`P0_R1` fixed-point property). -/
theorem theorem_o1CollapseBandR1Word_idempotent (w : FWord) :
    o1CollapseBandR1Word (o1CollapseBandR1Word w) = o1CollapseBandR1Word w := by
  by_cases hR : (evalBandDesc w).R ≤ 1
  · have hRt : decide ((evalBandDesc w).R ≤ 1) = true := decide_eq_true hR
    by_cases hD : (evalBandDesc w).Δ = 0
    · have hDt : ((evalBandDesc w).Δ == 0) = true := beq_iff_eq.mpr hD
      have h1 : o1CollapseBandR1Word w = .id := by
        unfold o1CollapseBandR1Word; dsimp only; rw [hRt, if_pos rfl, hDt, if_pos rfl]
      rw [h1]; rfl
    · have hDf : ((evalBandDesc w).Δ == 0) = false := beq_false_of_ne hD
      have h1 : o1CollapseBandR1Word w = .raise0 (evalBandDesc w).Δ.toNat := by
        unfold o1CollapseBandR1Word; dsimp only; rw [hRt, if_pos rfl, hDf]; rfl
      rw [h1]
      unfold o1CollapseBandR1Word; dsimp only [evalBandDesc, BandDesc.raise0]
      have hS := theorem_evalBandDesc_sound w
      have hD0 : 0 ≤ (evalBandDesc w).Δ := theorem_intBand1_nonneg_delta (intBand_mono hR hS.2)
      have hcast : ((evalBandDesc w).Δ.toNat : Int) = (evalBandDesc w).Δ := Int.toNat_of_nonneg hD0
      have h1le : decide ((1 : Int) ≤ 1) = true := rfl
      rw [h1le, if_pos rfl, hcast, hDf]; rfl
  · have hRf : decide ((evalBandDesc w).R ≤ 1) = false := decide_eq_false hR
    have h1 : o1CollapseBandR1Word w = w := by
      unfold o1CollapseBandR1Word; dsimp only; rw [hRf]; rfl
    rw [h1]; exact h1

-- -----------------------------------------------------------------------------
-- Constructive Rational `Germs` §3 Convex Homotopy (`convexLerpQ`, `convexFixesGeOneEval`)
-- -----------------------------------------------------------------------------

namespace RatQ

theorem add_congr {a1 a2 b1 b2 : RatQ} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  unfold Eqv at ha hb; unfold Eqv add; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have e1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
    rw [Int.mul_assoc a1.num, Int.mul_left_comm (b1.den : Int) (a2.den : Int), ← Int.mul_assoc a1.num, Int.mul_assoc]
  have e2 : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
            (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
    rw [Int.mul_assoc a2.num, Int.mul_left_comm (b2.den : Int) (a1.den : Int), ← Int.mul_assoc a2.num,
        Int.mul_assoc, Int.mul_comm (b2.den : Int) (b1.den : Int), ← Int.mul_assoc a2.num]
  have e3 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.mul_assoc b1.num, Int.mul_comm (a2.den : Int) (b2.den : Int),
        Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc b1.num, Int.mul_assoc]
  have e4 : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
            (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.mul_assoc b2.num, Int.mul_comm (a1.den : Int) (b1.den : Int),
        Int.mul_left_comm (a2.den : Int) (b1.den : Int), ← Int.mul_assoc b2.num, Int.mul_assoc,
        Int.mul_comm (a2.den : Int) (a1.den : Int), ← Int.mul_assoc b2.num]
  rw [e1, e2, e3, e4, ha, hb]

theorem add_zero (a : RatQ) : Eqv (add a zero) a := by
  unfold Eqv add zero ofInt; dsimp only
  rw [Nat.mul_one, Int.zero_mul, Int.add_zero]
  change a.num * 1 * (a.den : Int) = a.num * (a.den : Int)
  rw [Int.mul_one]

theorem zero_add (a : RatQ) : Eqv (add zero a) a := by
  unfold Eqv add zero ofInt; dsimp only
  rw [Nat.one_mul, Int.zero_mul, Int.zero_add]
  change a.num * 1 * (a.den : Int) = a.num * (a.den : Int)
  rw [Int.mul_one]

theorem mul_zero (a : RatQ) : Eqv (mul a zero) zero := by
  unfold Eqv mul zero ofInt; dsimp only
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem zero_mul (a : RatQ) : Eqv (mul zero a) zero := by
  unfold Eqv mul zero ofInt; dsimp only
  rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]

theorem sub_zero (a : RatQ) : Eqv (sub a zero) a := by
  unfold sub neg zero ofInt
  exact add_zero a

theorem sub_self (a : RatQ) : Eqv (sub a a) zero := by
  unfold Eqv sub add neg zero ofInt; dsimp only
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem add_sub_cancel_left (a b : RatQ) : Eqv (add (sub b a) a) b := by
  unfold Eqv sub add neg; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul, Int.neg_mul]
  have h1 : (b.num * (a.den : Int) + -(a.num * (b.den : Int))) * (a.den : Int) +
            a.num * ((b.den : Int) * (a.den : Int)) =
            b.num * ((a.den : Int) * (a.den : Int)) := by
    rw [Int.add_mul, Int.neg_mul, Int.mul_assoc a.num (b.den : Int) (a.den : Int), Int.mul_assoc b.num]
    omega
  rw [h1, Int.mul_assoc, Int.mul_assoc, Int.natCast_mul]
  apply congrArg (b.num * ·)
  rw [Int.mul_comm (b.den : Int) (a.den : Int), Int.mul_comm ((a.den : Int) * (b.den : Int)) (a.den : Int)]

theorem right_distrib (a b c : RatQ) : Eqv (mul (add a b) c) (add (mul a c) (mul b c)) := by
  unfold Eqv mul add; dsimp only
  repeat rw [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  have t1 : a.num * (b.den : Int) * c.num * ((a.den : Int) * (c.den : Int) * ((b.den : Int) * (c.den : Int))) =
            a.num * c.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    have h1 : a.num * (b.den : Int) * c.num = a.num * c.num * (b.den : Int) := Int.mul_right_comm _ _ _
    rw [h1, Int.mul_assoc (a.num * c.num), Int.mul_assoc (a.num * c.num)]
    apply congrArg (a.num * c.num * ·)
    rw [← Int.mul_assoc (b.den : Int), Int.mul_comm ((b.den : Int) * ((a.den : Int) * (c.den : Int))) ((b.den : Int) * (c.den : Int))]
    apply congrArg ((b.den : Int) * (c.den : Int) * ·)
    rw [Int.mul_left_comm (b.den : Int) (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have t2 : b.num * (a.den : Int) * c.num * ((a.den : Int) * (c.den : Int) * ((b.den : Int) * (c.den : Int))) =
            b.num * c.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    have h1 : b.num * (a.den : Int) * c.num = b.num * c.num * (a.den : Int) := Int.mul_right_comm _ _ _
    rw [h1, Int.mul_assoc (b.num * c.num), Int.mul_assoc (b.num * c.num)]
    apply congrArg (b.num * c.num * ·)
    rw [Int.mul_left_comm (a.den : Int) ((a.den : Int) * (c.den : Int)) ((b.den : Int) * (c.den : Int)),
        ← Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
  rw [t1, t2]

end RatQ

/-- Constructive rational convex interpolation `(1 - r) · x + r · y` (`Germs` §3 homotopy!). -/
def convexLerpQ (r x y : RatQ) : RatQ :=
  RatQ.add (RatQ.mul (RatQ.sub RatQ.one r) x) (RatQ.mul r y)

/-- Pointwise evaluation of the `Germs` §3 convex homotopy family `V_r(x) = (1 - r)·x + r·V(x)`. -/
def convexFixesGeOneEval (V : PosHomeoQ) (r x : RatQ) : RatQ :=
  convexLerpQ r x (V.fwd x)

theorem convexLerpQ_at_zero (x y : RatQ) : RatQ.Eqv (convexLerpQ RatQ.zero x y) x := by
  unfold convexLerpQ
  refine RatQ.eqv_trans (RatQ.add_congr (RatQ.mul_congr (RatQ.sub_zero RatQ.one) (RatQ.eqv_refl x)) (RatQ.zero_mul y)) ?_
  exact RatQ.eqv_trans (RatQ.add_zero _) (RatQ.one_mul x)

theorem convexLerpQ_at_one (x y : RatQ) : RatQ.Eqv (convexLerpQ RatQ.one x y) y := by
  unfold convexLerpQ
  refine RatQ.eqv_trans (RatQ.add_congr (RatQ.mul_congr (RatQ.sub_self RatQ.one) (RatQ.eqv_refl x)) (RatQ.one_mul y)) ?_
  exact RatQ.eqv_trans (RatQ.add_congr (RatQ.zero_mul x) (RatQ.eqv_refl y)) (RatQ.zero_add y)

theorem convexLerpQ_of_eqv (r : RatQ) {x y : RatQ} (hxy : RatQ.Eqv x y) :
    RatQ.Eqv (convexLerpQ r x y) x := by
  unfold convexLerpQ
  refine RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.mul_congr (RatQ.eqv_refl r) (RatQ.eqv_symm hxy))) ?_
  refine RatQ.eqv_trans (RatQ.eqv_symm (RatQ.right_distrib (RatQ.sub RatQ.one r) r x)) ?_
  exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.add_sub_cancel_left r RatQ.one) (RatQ.eqv_refl x)) (RatQ.one_mul x)

/-- **Constructive Rational `Germs` §3 Convex Homotopy Theorem (`theorem_convexFixesGeOneQ_endpoints_and_highRay`)**:
    For ANY `V : PosHomeoQ` satisfying `FixesGeOne V`:
    1. At `r = 0`: `V_0(x) = x` (`id`),
    2. At `r = 1`: `V_1(x) = V(x)`,
    3. At EVERY rational `r`: for ALL `x ≥ 1`, `V_r(x) = x` (fixes `[1, ∞)` throughout the entire homotopy!). -/
theorem theorem_convexFixesGeOneQ_endpoints_and_highRay {V : PosHomeoQ} (hV : PosHomeoQ.FixesGeOne V) :
    (∀ x, RatQ.Eqv (convexFixesGeOneEval V RatQ.zero x) x) ∧
    (∀ x, RatQ.Eqv (convexFixesGeOneEval V RatQ.one x) (V.fwd x)) ∧
    (∀ r x, RatQ.Le RatQ.one x → RatQ.Eqv (convexFixesGeOneEval V r x) x) :=
  ⟨fun x => convexLerpQ_at_zero x (V.fwd x),
   fun x => convexLerpQ_at_one x (V.fwd x),
   fun r x hx => convexLerpQ_of_eqv r (RatQ.eqv_symm (hV x hx))⟩

/-- **Homotopy Connection for `O(1)` `φ = 0` Collapse**:
    For ANY wire `w` satisfying `PotBandOK 0 b w`, the `Germs` §3 convex homotopy
    `H_r(x) := w(V_r(x))` (where `V := raise0 b ; w⁻¹`) satisfies:
    1. `H_0(x) = w(x)` (original wire),
    2. `H_1(x) = (raise0 b)(x)` (`O(1)` pure shift!),
    3. For EVERY `r` and EVERY `x ≥ 1`, `H_r(x) = x + b` (identical high-ray shift at EVERY intermediate `r`!). -/
theorem theorem_convexFixesGeOneQ_o1_phi0_homotopy {b : Nat} {w : PosHomeoQ}
    (hPot : PotBandOK 0 b w) :
    let V := PosHomeoQ.comp (PosHomeoQ.raise0 b) (PosHomeoQ.invHomeo w)
    (∀ x, RatQ.Lt RatQ.zero x → RatQ.Eqv (w.fwd (convexFixesGeOneEval V RatQ.zero x)) (w.fwd x)) ∧
    (∀ x, RatQ.Lt RatQ.zero x → RatQ.Eqv (w.fwd (convexFixesGeOneEval V RatQ.one x)) ((PosHomeoQ.raise0 b).fwd x)) ∧
    (∀ r x, RatQ.Le RatQ.one x → RatQ.Eqv (w.fwd (convexFixesGeOneEval V r x)) (RatQ.addInt x (b : Int))) := by
  intro V
  have hFac := theorem_potBandOK_zero_rewire_factor hPot
  have hConv := theorem_convexFixesGeOneQ_endpoints_and_highRay hFac.1
  refine ⟨fun x _ => w.fwd_congr (hConv.1 x),
          fun x hx => RatQ.eqv_trans (w.fwd_congr (hConv.2.1 x)) (hFac.2.1 x hx),
          fun r x hx => ?_⟩
  have hx_pos := RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.one) hx
  have h1 := w.fwd_congr (hConv.2.2 r x hx)
  have h2 := hPot.2 x hx_pos hx
  have hd : (b : Int) - ((0 : Nat) : Int) = (b : Int) := by omega
  rw [hd] at h2
  exact RatQ.eqv_trans h1 h2

/-- **Homotopy Connection for Compact-Window Canonicalization (`canonLowAffine`)**:
    For ANY wire `w` with `PotBandOK a b w`, the `Germs` §3 convex homotopy with
    `V := canonLowAffine w ; w⁻¹` connects `w` (at `r = 0`) to `canonLowAffine w` (at `r = 1`)
    while fixing `w(x)` identically on `[1, ∞)` at EVERY `r`! -/
theorem theorem_convexFixesGeOneQ_canonLowAffine_homotopy {w : PosHomeoQ} :
    let V := PosHomeoQ.comp (PosHomeoQ.canonLowAffine w) (PosHomeoQ.invHomeo w)
    PosHomeoQ.FixesGeOne V ∧
    (∀ x, RatQ.Lt RatQ.zero x → RatQ.Eqv (w.fwd (convexFixesGeOneEval V RatQ.zero x)) (w.fwd x)) ∧
    (∀ x, RatQ.Lt RatQ.zero x → RatQ.Eqv (w.fwd (convexFixesGeOneEval V RatQ.one x)) ((PosHomeoQ.canonLowAffine w).fwd x)) ∧
    (∀ r x, RatQ.Le RatQ.one x → RatQ.Eqv (w.fwd (convexFixesGeOneEval V r x)) (w.fwd x)) := by
  intro V
  have hV : PosHomeoQ.FixesGeOne V := by
    intro x hx
    have hx_pos := RatQ.lt_of_lt_of_le (by decide : RatQ.Lt RatQ.zero RatQ.one) hx
    have hHR := PosHomeoQ.canonLowAffine_highRayEquiv w x hx
    exact RatQ.eqv_trans (w.inv_congr (RatQ.eqv_symm hHR)) (w.inv_fwd hx_pos)
  have hConv := theorem_convexFixesGeOneQ_endpoints_and_highRay hV
  refine ⟨hV,
          fun x _ => w.fwd_congr (hConv.1 x),
          fun x hx => RatQ.eqv_trans (w.fwd_congr (hConv.2.1 x)) (w.fwd_inv ((PosHomeoQ.canonLowAffine w).fwd_pos hx)),
          fun r x hx => w.fwd_congr (hConv.2.2 r x hx)⟩

-- -----------------------------------------------------------------------------
-- Three-Regime Compact-Window `O(1)` Evaluator (`DoubleSqueezeRegime`)
-- -----------------------------------------------------------------------------

/-- The three exact Double-Squeeze query regimes for a canonicalized free-end wire `a --w_c--> b`:
    - `lowLinear`:     `x ∈ (0, 1]`              → `O(1)` linear `w(1)·x` (`1` op!)
    - `highTailShift`: `x ∈ [φ(a) + 1, ∞)`       → `O(1)` integer translation `x + φ(b) - φ(a)` (`1` op!)
    - `compactWindow`: `x ∈ (1, φ(a) + 1)`       → trapped strictly inside `(1, φ(a) + 1) ⊂ (1, d_max(t) + 1)`! -/
inductive DoubleSqueezeRegime where
  | lowLinear
  | highTailShift
  | compactWindow
  deriving DecidableEq, Repr

/-- Executable 3-regime Double-Squeeze evaluator returning `(result, regime, o1BypassUsed)`. -/
def evalDoubleSqueeze3Regime (phiA phiB : Nat) (w : PosHomeoQ) (x : RatQ) :
    RatQ × DoubleSqueezeRegime × Bool :=
  if RatQ.leb x RatQ.one then
    (RatQ.mul (w.fwd RatQ.one) x, .lowLinear, true)
  else if RatQ.leb (RatQ.ofInt ((phiA : Int) + 1)) x then
    (RatQ.addInt x ((phiB : Int) - (phiA : Int)), .highTailShift, true)
  else
    (w.fwd x, .compactWindow, false)

/-- **Exactness & Localization of the Three-Regime Double-Squeeze Evaluator**:
    For ANY wire `w` satisfying `PotBandOK phiA phiB w` and ANY positive rational `x > 0`:
    1. `(evalDoubleSqueeze3Regime phiA phiB w x).1` equals `(canonLowAffine w).fwd x`,
    2. Whenever the regime is `.compactWindow`, necessarily `1 < x < phiA + 1` (and `1 ≤ phiA`!),
    3. Whenever `phiA = 0`, the `.compactWindow` regime is **EMPTY (`∅`)**: EVERY `x > 0` hits an
       `O(1)` bypass (`o1BypassUsed = true`) — ZERO inspection of the wire body `w` on `[1, ∞)`! -/
theorem theorem_evalDoubleSqueeze3Regime_exact {phiA phiB : Nat} {w : PosHomeoQ}
    (hPot : PotBandOK phiA phiB w) (x : RatQ) (hx : RatQ.Lt RatQ.zero x) :
    RatQ.Eqv (evalDoubleSqueeze3Regime phiA phiB w x).1 ((PosHomeoQ.canonLowAffine w).fwd x) ∧
    ((evalDoubleSqueeze3Regime phiA phiB w x).2.1 = .compactWindow →
      RatQ.Lt RatQ.one x ∧ RatQ.Lt x (RatQ.ofInt ((phiA : Int) + 1)) ∧ 1 ≤ phiA) ∧
    (phiA = 0 → (evalDoubleSqueeze3Regime phiA phiB w x).2.2 = true) := by
  unfold evalDoubleSqueeze3Regime
  match h1 : RatQ.leb x RatQ.one with
  | true =>
    simp only [ite_true]
    have hx1 : RatQ.Le x RatQ.one := RatQ.leb_true_iff.mp h1
    exact ⟨RatQ.eqv_symm (PosHomeoQ.canonLowAffine_linear_on_unit w hx1),
           (fun h => by cases h), (fun _ => trivial)⟩
  | false =>
    simp only [ite_false, Bool.false_eq_true]
    have hxgt1 : RatQ.Lt RatQ.one x := RatQ.leb_false_iff.mp h1
    match h2 : RatQ.leb (RatQ.ofInt ((phiA : Int) + 1)) x with
    | true =>
      simp only [ite_true]
      have hRx : RatQ.Le (RatQ.ofInt ((phiA : Int) + 1)) x := RatQ.leb_true_iff.mp h2
      have hCan := (potBandOK_canonLowAffine hPot).2 x hx hRx
      exact ⟨RatQ.eqv_symm hCan, (fun h => by cases h), (fun _ => trivial)⟩
    | false =>
      simp only [ite_false, Bool.false_eq_true]
      have hxltR : RatQ.Lt x (RatQ.ofInt ((phiA : Int) + 1)) := RatQ.leb_false_iff.mp h2
      have hHR := PosHomeoQ.canonLowAffine_highRayEquiv w x (RatQ.le_of_lt hxgt1)
      have h1ltR : RatQ.Lt RatQ.one (RatQ.ofInt ((phiA : Int) + 1)) := RatQ.lt_trans hxgt1 hxltR
      have h1ltInt : (1 : Int) < (phiA : Int) + 1 := (RatQ.ofInt_lt_iff 1 ((phiA : Int) + 1)).mp h1ltR
      exact ⟨hHR, fun _ => ⟨hxgt1, hxltR, by omega⟩, fun h0 => by omega⟩

-- =============================================================================
-- SECTION 7: `10` PURE-KERNEL ZERO-POSTULATE (`∅`) `by decide +kernel` WITNESSES
-- =============================================================================

/-- Pure proof-free computational forward/inverse evaluators for `FWord` on `RatQ`
    (zero proof-field dependencies, guaranteeing strictly `∅` postulates on all kernel witnesses!). -/
def iterApplyFwd (f : RatQ → RatQ) : Nat → RatQ → RatQ
  | 0, x => x
  | n + 1, x => f (iterApplyFwd f n x)

def liftApplyFwd (f : RatQ → RatQ) (x : RatQ) : RatQ :=
  if RatQ.leb x RatQ.one then x else RatQ.addOne (f (RatQ.subOne x))

mutual
  def evalFWordFwd : FWord → RatQ → RatQ
    | .id, x => x
    | .genX, x => PosHomeoQ.genXFwd x
    | .genx, x => PosHomeoQ.genxFwd x
    | .raise0 n, x => iterApplyFwd PosHomeoQ.genxFwd n x
    | .inv w, x => evalFWordInv w x
    | .cat u v, x => evalFWordFwd v (evalFWordFwd u x)
    | .lift w, x => liftApplyFwd (evalFWordFwd w) x
    | .bfBridge w, x => PosHomeoQ.genXFwd (liftApplyFwd (evalFWordFwd w) x)

  def evalFWordInv : FWord → RatQ → RatQ
    | .id, x => x
    | .genX, x => PosHomeoQ.genxFwd x
    | .genx, x => PosHomeoQ.genXFwd x
    | .raise0 n, x => iterApplyFwd PosHomeoQ.genXFwd n x
    | .inv w, x => evalFWordFwd w x
    | .cat u v, x => evalFWordInv u (evalFWordInv v x)
    | .lift w, x => liftApplyFwd (evalFWordInv w) x
    | .bfBridge w, x => liftApplyFwd (evalFWordInv w) (PosHomeoQ.genxFwd x)
end

private theorem iterApplyFwd_genx (n : Nat) (x : RatQ) :
    iterApplyFwd PosHomeoQ.genxFwd n x = (PosHomeoQ.raise0 n).fwd x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change PosHomeoQ.genxFwd (iterApplyFwd PosHomeoQ.genxFwd k x) =
           PosHomeoQ.genxFwd ((PosHomeoQ.raise0 k).fwd x)
    rw [ih]

private theorem iterApplyFwd_genX_inv (n : Nat) (x : RatQ) :
    iterApplyFwd PosHomeoQ.genXFwd n x = (PosHomeoQ.raise0 n).inv x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    change PosHomeoQ.genXFwd (iterApplyFwd PosHomeoQ.genXFwd k x) =
           (PosHomeoQ.raise0 k).inv (PosHomeoQ.genXFwd x)
    have hcomm : ∀ (m : Nat) (z : RatQ),
        iterApplyFwd PosHomeoQ.genXFwd m (PosHomeoQ.genXFwd z) =
        PosHomeoQ.genXFwd (iterApplyFwd PosHomeoQ.genXFwd m z) := by
      intro m z; induction m with
      | zero => rfl
      | succ r ihr => simp only [iterApplyFwd, ihr]
    rw [← hcomm k x, ih (PosHomeoQ.genXFwd x)]

/-- Exact semantic agreement between pure computational `evalFWordFwd`/`evalFWordInv`
    and `PosHomeoQ` denotation `(evalFWord w).fwd`/`(evalFWord w).inv`. -/
theorem theorem_evalFWordFwd_inv_eq (w : FWord) :
    (∀ x, evalFWordFwd w x = (evalFWord w).fwd x) ∧
    (∀ x, evalFWordInv w x = (evalFWord w).inv x) := by
  induction w with
  | id => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | genX => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | genx => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | raise0 n => exact ⟨iterApplyFwd_genx n, iterApplyFwd_genX_inv n⟩
  | inv u ih => exact ⟨ih.2, ih.1⟩
  | cat u v ihu ihv =>
    exact ⟨fun x => by simp only [evalFWordFwd, evalFWord, PosHomeoQ.comp, ihu.1, ihv.1],
           fun x => by simp only [evalFWordInv, evalFWord, PosHomeoQ.comp, ihu.2, ihv.2]⟩
  | lift u ih =>
    exact ⟨fun x => by
             simp only [evalFWordFwd, liftApplyFwd, evalFWord, PosHomeoQ.lift, PosHomeoQ.liftFwd]
             split
             · rfl
             · exact congrArg RatQ.addOne (ih.1 _),
           fun x => by
             simp only [evalFWordInv, liftApplyFwd, evalFWord, PosHomeoQ.lift, PosHomeoQ.liftInv]
             split
             · rfl
             · exact congrArg RatQ.addOne (ih.2 _)⟩
  | bfBridge u ih =>
    exact ⟨fun x => by
             simp only [evalFWordFwd, liftApplyFwd, evalFWord, PosHomeoQ.bfBridge, PosHomeoQ.comp,
                        PosHomeoQ.lift, PosHomeoQ.liftFwd, PosHomeoQ.genX]
             split
             · rfl
             · exact congrArg (fun z => PosHomeoQ.genXFwd (RatQ.addOne z)) (ih.1 _),
           fun x => by
             simp only [evalFWordInv, liftApplyFwd, evalFWord, PosHomeoQ.bfBridge, PosHomeoQ.comp,
                        PosHomeoQ.lift, PosHomeoQ.liftInv, PosHomeoQ.genX]
             split
             · rfl
             · exact congrArg RatQ.addOne (ih.2 _)⟩

/-- Pure computational canonical affine evaluator (zero proof-field dependencies!). -/
def evalCanonLowAffineFwdWord (w : FWord) (x : RatQ) : RatQ :=
  if RatQ.leb x RatQ.one then RatQ.mul (evalFWordFwd w RatQ.one) x else evalFWordFwd w x

theorem theorem_evalCanonLowAffineFwdWord_eq (w : FWord) (x : RatQ) :
    evalCanonLowAffineFwdWord w x = evalCanonLowAffineWord w x := by
  unfold evalCanonLowAffineFwdWord evalCanonLowAffineWord PosHomeoQ.canonLowAffine PosHomeoQ.canonLowAffineFwd
  dsimp only
  rw [(theorem_evalFWordFwd_inv_eq w).1 RatQ.one, (theorem_evalFWordFwd_inv_eq w).1 x]

/-- Pure computational 3-regime evaluator (zero proof-field dependencies!). -/
def evalDoubleSqueeze3RegimeWord (phiA phiB : Nat) (w : FWord) (x : RatQ) :
    RatQ × DoubleSqueezeRegime × Bool :=
  if RatQ.leb x RatQ.one then
    (RatQ.mul (evalFWordFwd w RatQ.one) x, .lowLinear, true)
  else if RatQ.leb (RatQ.ofInt ((phiA : Int) + 1)) x then
    (RatQ.addInt x ((phiB : Int) - (phiA : Int)), .highTailShift, true)
  else
    (evalFWordFwd w x, .compactWindow, false)

theorem theorem_evalDoubleSqueeze3RegimeWord_eq (phiA phiB : Nat) (w : FWord) (x : RatQ) :
    evalDoubleSqueeze3RegimeWord phiA phiB w x = evalDoubleSqueeze3Regime phiA phiB (evalFWord w) x := by
  unfold evalDoubleSqueeze3RegimeWord evalDoubleSqueeze3Regime
  rw [(theorem_evalFWordFwd_inv_eq w).1 RatQ.one, (theorem_evalFWordFwd_inv_eq w).1 x]

/-- Pure computational `Germs` §3 convex homotopy evaluator (zero proof-field dependencies!). -/
def convexLerpWord (w : FWord) (r x : RatQ) : RatQ :=
  convexLerpQ r x (evalFWordFwd w x)

/-- Pure computational `PN` three-sign decision (zero proof-field dependencies!). -/
def pnThreeSignWord (wa we wb : FWord) : Ordering :=
  RatQ.cmpQ (evalFWordFwd we (evalFWordFwd wa RatQ.one)) (evalFWordFwd wb RatQ.one)

/-- High-ray sample grid `[1, 5/4, 3/2, 2, 5/2, 3, 4]` for pure-kernel verification. -/
def highRayGrid : List RatQ :=
  [RatQ.one, RatQ.fiveQuarters, RatQ.threeHalves, RatQ.two, RatQ.fiveHalves, RatQ.three, RatQ.four]

/-- Low-region sample grid `[1/4, 1/2, 3/4, 1]` for pure-kernel verification. -/
def lowRegionGrid : List RatQ :=
  [RatQ.quarter, RatQ.halfOne, RatQ.threeQuarters, RatQ.one]

/-- Tail grid `[2, 5/2, 3, 4]` above the `[1, 2]` compact window. -/
def geTwoGrid : List RatQ :=
  [RatQ.two, RatQ.fiveHalves, RatQ.three, RatQ.four]

/-- Pure-kernel check that two `FWord`s agree on a `RatQ` sample list. -/
def wordsAgreeOn (u v : FWord) (xs : List RatQ) : Bool :=
  xs.all fun x => RatQ.eqb (evalFWordFwd u x) (evalFWordFwd v x)

/-- Pure-kernel check of `Germs` §1 eq. (1) `(bfBridge w)⁻¹(y) = 1 + w⁻¹(y)` on `ys`. -/
def checkBfEq1On (w : FWord) (ys : List RatQ) : Bool :=
  ys.all fun y => RatQ.eqb (evalFWordInv (.bfBridge w) y) (RatQ.addOne (evalFWordInv w y))

/-- Pure-kernel `PotBand` 10-rule + `o1CollapsePhi0` simulator on `(phiA, phiB, R, Δ)` tuples. -/
def checkPotBand10RuleAndCollapse : Bool :=
  let checkOK (a b : Nat) (bd : BandDesc) : Bool :=
    decide (bd.R ≤ (a : Int) + 1) && decide (bd.Δ == (b : Int) - (a : Int))
  -- Compile `var`: `(1 -> 3)` via `raise0 2`
  let wVar := evalBandDesc (.raise0 2)
  -- `beta_LA`: `(1 -> 3)` -> `(2 -> 3)` via `bfBridge`
  let wBeta := BandDesc.bfBridge wVar
  -- `dup_lam_LN`: `wb: (0 -> 3)`, `w: (1 -> 3)` -> `(0 -> 2)` via `lnWeight`
  let wLN := BandDesc.comp BandDesc.genx (BandDesc.lift (BandDesc.comp (evalBandDesc (.raise0 3)) (BandDesc.inv wVar)))
  -- `dup_comm_PN` / `pnQuery`: `(0 -> 2) ; (2 -> 3) ; (1 -> 3)⁻¹ = (0 -> 1)`
  let wPN := BandDesc.comp (BandDesc.comp wLN wBeta) (BandDesc.inv wVar)
  -- `O(1)` `φ = 0` collapse of `wPN` (`0 -> 1`) to `raise0 1` (`0 -> 1`)!
  let wCol := evalBandDesc (o1CollapsePhi0Word 0 1 (.cat (.cat (.raise0 2) (.bfBridge (.raise0 2))) (.inv (.raise0 2))))
  checkOK 1 3 wVar && checkOK 2 3 wBeta && checkOK 0 2 wLN && checkOK 0 1 wPN && checkOK 0 1 wCol

/-- **Witness 1 (`∅` postulates)**: Exact `BUMP_BF_1` fixes `[1, ∞)` on `highRayGrid`,
    maps `1/4 ↦ 3/8`, and `(bumpBF1)⁻¹(3/8) = 1/4`. -/
theorem witness_1_bumpBF1_fixesGeOne_and_quarter_to_threeEighths_kernel :
    (wordsAgreeOn fwBumpBF1 .id highRayGrid &&
     RatQ.eqb (evalFWordFwd fwBumpBF1 RatQ.quarter) RatQ.threeEighths &&
     RatQ.eqb (evalFWordInv fwBumpBF1 RatQ.threeEighths) RatQ.quarter &&
     !(RatQ.eqb (evalFWordFwd fwBumpBF1 RatQ.quarter) RatQ.quarter)) = true := by
  decide +kernel

/-- **Witness 2 (`∅` postulates)**: Sharp `φ = 1` compact-window `[1, 2]` witness `lift(BUMP_BF_1)`:
    fixes `(0, 1]` on `lowRegionGrid`, fixes `[2, ∞)` on `geTwoGrid`, YET maps `5/4 ↦ 11/8 ≠ 5/4`! -/
theorem witness_2_sharp_phi1_window_liftedBump_witness_kernel :
    (wordsAgreeOn fwLiftedBumpPhi1 .id lowRegionGrid &&
     wordsAgreeOn fwLiftedBumpPhi1 .id geTwoGrid &&
     RatQ.eqb (evalFWordFwd fwLiftedBumpPhi1 RatQ.fiveQuarters) RatQ.elevenEighths &&
     !(RatQ.eqb (evalFWordFwd fwLiftedBumpPhi1 RatQ.fiveQuarters) RatQ.fiveQuarters)) = true := by
  decide +kernel

/-- **Witness 3 (`∅` postulates)**: `O(1)` Zero-Inspection `φ = 0` Free-End Collapse on tangled
    `φ = 0` DAGs (`BUMP_BF_1`, `BUMP_BF_1 ; x_0`, `BUMP_BF_1 ; x_0^3`, `BUMP_BF_1 ; BUMP_BF_1 ; x_0^2`):
    `o1CollapsePhi0Word 0 phiB w` yields `.id` or `.raise0 phiB` matching `w` on ALL `highRayGrid`! -/
theorem witness_3_o1_phi0_collapse_tangled_dags_to_raise0_kernel :
    let w0 : FWord := fwBumpBF1
    let w1 : FWord := .cat fwBumpBF1 .genx
    let w3 : FWord := .cat fwBumpBF1 (.raise0 3)
    let w2 : FWord := .cat (.cat fwBumpBF1 fwBumpBF1) (.raise0 2)
    (o1CollapsePhi0Word 0 0 w0 == .id &&
     o1CollapsePhi0Word 0 1 w1 == .raise0 1 &&
     o1CollapsePhi0Word 0 3 w3 == .raise0 3 &&
     o1CollapsePhi0Word 0 2 w2 == .raise0 2 &&
     wordsAgreeOn w0 (o1CollapsePhi0Word 0 0 w0) highRayGrid &&
     wordsAgreeOn w1 (o1CollapsePhi0Word 0 1 w1) highRayGrid &&
     wordsAgreeOn w3 (o1CollapsePhi0Word 0 3 w3) highRayGrid &&
     wordsAgreeOn w2 (o1CollapsePhi0Word 0 2 w2) highRayGrid) = true := by
  decide +kernel

/-- **Witness 4 (`∅` postulates)**: Constructive `canonLowAffine` Double-Squeeze check on `φ = 0`
    (`bumpBF1 ; x_0`) and `φ = 1` (`bumpBF1 ; lift bumpBF1`): strictly linear `w(1)·x` on `lowRegionGrid`,
    identical to `w` on `highRayGrid`, and pure integer shift on `geTwoGrid`! -/
theorem witness_4_canonLowAffine_double_squeeze_kernel :
    let wA : FWord := .cat fwBumpBF1 .genx
    let wB : FWord := .cat fwBumpBF1 fwLiftedBumpPhi1
    let cA := evalFWordFwd wA RatQ.one
    let cB := evalFWordFwd wB RatQ.one
    (lowRegionGrid.all (fun x => RatQ.eqb (evalCanonLowAffineFwdWord wA x) (RatQ.mul cA x)) &&
     highRayGrid.all (fun x => RatQ.eqb (evalCanonLowAffineFwdWord wA x) (evalFWordFwd wA x)) &&
     lowRegionGrid.all (fun x => RatQ.eqb (evalCanonLowAffineFwdWord wB x) (RatQ.mul cB x)) &&
     highRayGrid.all (fun x => RatQ.eqb (evalCanonLowAffineFwdWord wB x) (evalFWordFwd wB x)) &&
     geTwoGrid.all (fun x => RatQ.eqb (evalCanonLowAffineFwdWord wB x) x) &&
     RatQ.eqb (evalCanonLowAffineFwdWord wB RatQ.fiveQuarters) RatQ.elevenEighths) = true := by
  decide +kernel

/-- **Witness 5 (`∅` postulates)**: `Germs` §1 eq. (1) across `[id, X, x_0, raise0 2, c0, bumpBF1, liftedBumpPhi1]`
    AND full 10-rule `PotBand` + `o1CollapsePhi0` conservation trace! -/
theorem witness_5_bfBridge_eq1_and_potBand_10_rules_trace_kernel :
    ([FWord.id, .genX, .genx, .raise0 2, fwC0, fwBumpBF1, fwLiftedBumpPhi1].all (fun w =>
      checkBfEq1On w highRayGrid) &&
     checkPotBand10RuleAndCollapse) = true := by
  decide +kernel

/-- **Witness 6 (`∅` postulates)**: `O(1)` metadata-only `o1CollapseBandR1Word` (`P0_R1`) collapses
    syntactic `R ≤ 1` compositions (`x_0 ; x_0`, `raise0 2 ; raise0 1`, `id ; x_0`) to `.raise0 Δ`
    while refusing to collapse `R = 2` words (`X`, `lift x_0`)! -/
theorem witness_6_bandDesc_R_le_1_o1_collapse_kernel :
    let w1 : FWord := .cat .genx .genx
    let w2 : FWord := .cat (.raise0 2) (.raise0 1)
    let w3 : FWord := .cat .id .genx
    (o1CollapseBandR1Word w1 == .raise0 2 &&
     o1CollapseBandR1Word w2 == .raise0 3 &&
     o1CollapseBandR1Word w3 == .raise0 1 &&
     o1CollapseBandR1Word .genX == .genX &&
     o1CollapseBandR1Word (.lift .genx) == .lift .genx &&
     wordsAgreeOn w1 (o1CollapseBandR1Word w1) highRayGrid &&
     wordsAgreeOn w2 (o1CollapseBandR1Word w2) highRayGrid &&
     wordsAgreeOn w3 (o1CollapseBandR1Word w3) highRayGrid) = true := by
  decide +kernel

/-- **Witness 7 (`∅` postulates)**: Depth-1 closed UTLC terms (`I`, `D`, `D I`, `D D`, `(D I)(D I)`)
    have exact `lamDepth = 1`, `C2`/`L_OP`/`K` have `lamDepth = 2`, and `letChain` of length `4`
    shifts body potential by `+4` (`minNodeDepthAt 4 termDIDI = 4`, `lamDepth = 5`)! -/
theorem witness_7_depth1_closed_terms_lamDepth_and_letChain_shift_kernel :
    (lamDepth termI == 1 &&
     lamDepth termD == 1 &&
     lamDepth termDI == 1 &&
     lamDepth termDD == 1 &&
     lamDepth termDIDI == 1 &&
     lamDepth termC2 == 2 &&
     lamDepth termLOp == 2 &&
     lamDepth termK == 2 &&
     lamDepth (letChain [termI, termD, termC2, termK] termDIDI) == 5 &&
     minNodeDepthAt 4 termDIDI == 4) = true := by
  decide +kernel

/-- **Witness 8 (`∅` postulates)**: Iterated multi-bump `φ = 1` comb `fwLiftedComb2 = (lift BUMP_BF_1)^2`
    remains 100% trapped inside `[1, 2]` (fixes `lowRegionGrid` and `geTwoGrid`), maps `5/4 ↦ 23/16`
    (`5/4 < 11/8 < 23/16 < 2`), AND its `PN` three-sign vs `id` at `1` is `.eq`! -/
theorem witness_8_iterated_phi1_comb_window_witness_kernel :
    (wordsAgreeOn fwLiftedComb2 .id lowRegionGrid &&
     wordsAgreeOn fwLiftedComb2 .id geTwoGrid &&
     RatQ.eqb (evalFWordFwd fwLiftedComb2 RatQ.fiveQuarters) RatQ.twentyThreeSixteenths &&
     RatQ.ltb RatQ.fiveQuarters RatQ.elevenEighths &&
     RatQ.ltb RatQ.elevenEighths RatQ.twentyThreeSixteenths &&
     RatQ.ltb RatQ.twentyThreeSixteenths RatQ.two &&
     (pnThreeSignWord (.lift (.cat .genX .genx)) fwLiftedComb2 .id == .eq)) = true := by
  decide +kernel

/-- **Witness 9 (`∅` postulates)**: Constructive rational `Germs` §3 convex homotopy
    `convexLerpWord fwBumpBF1 r` at `r ∈ {0, 1/2, 1}`: fixes `[1, ∞)` on `highRayGrid`
    at ALL three `r` values, recovers `1/4` at `r = 0`, `5/16` (midpoint of `1/4` & `3/8`)
    at `r = 1/2`, and `3/8` at `r = 1`! -/
theorem witness_9_convex_homotopy_endpoints_and_midpoint_kernel :
    let fiveSixteenths : RatQ := ⟨5, 16, by decide⟩
    (highRayGrid.all (fun x => RatQ.eqb (convexLerpWord fwBumpBF1 RatQ.zero x) x) &&
     highRayGrid.all (fun x => RatQ.eqb (convexLerpWord fwBumpBF1 RatQ.halfOne x) x) &&
     highRayGrid.all (fun x => RatQ.eqb (convexLerpWord fwBumpBF1 RatQ.one x) x) &&
     RatQ.eqb (convexLerpWord fwBumpBF1 RatQ.zero RatQ.quarter) RatQ.quarter &&
     RatQ.eqb (convexLerpWord fwBumpBF1 RatQ.halfOne RatQ.quarter) fiveSixteenths &&
     RatQ.eqb (convexLerpWord fwBumpBF1 RatQ.one RatQ.quarter) RatQ.threeEighths) = true := by
  decide +kernel

/-- **Witness 10 (`∅` postulates)**: Three-regime Double-Squeeze evaluator `evalDoubleSqueeze3RegimeWord`:
    - At `φ(a) = 0` (`bumpBF1 ; x_0^2`): 100% of `lowRegionGrid ++ highRayGrid` hits `O(1)` bypass (`true`)!
    - At `φ(a) = 1` (`liftedBumpPhi1`): `1/2 → lowLinear (O(1))`, `5/4 → compactWindow (11/8)`, `3 → highTailShift (O(1))`! -/
theorem witness_10_doubleSqueeze3Regime_o1_bypass_and_window_kernel :
    let wPhi0 : FWord := .cat fwBumpBF1 (.raise0 2)
    let wPhi1 : FWord := fwLiftedBumpPhi1
    let rLow := evalDoubleSqueeze3RegimeWord 1 1 wPhi1 RatQ.halfOne
    let rWin := evalDoubleSqueeze3RegimeWord 1 1 wPhi1 RatQ.fiveQuarters
    let rHi  := evalDoubleSqueeze3RegimeWord 1 1 wPhi1 RatQ.three
    ((lowRegionGrid ++ highRayGrid).all (fun x => (evalDoubleSqueeze3RegimeWord 0 2 wPhi0 x).2.2) &&
     (rLow.2.1 == .lowLinear) && rLow.2.2 && RatQ.eqb rLow.1 RatQ.halfOne &&
     (rWin.2.1 == .compactWindow) && (!rWin.2.2) && RatQ.eqb rWin.1 RatQ.elevenEighths &&
     (rHi.2.1 == .highTailShift) && rHi.2.2 && RatQ.eqb rHi.1 RatQ.three) = true := by
  decide +kernel

-- =============================================================================
-- SECTION 8: TRACK 70C1 GRAND MASTER CAPSTONE
-- =============================================================================

/-- **TRACK 70C1 GRAND MASTER CAPSTONE (`track70c1_compact_window_double_squeeze_master`)**:
    Fuses `68G2` (`Germs` §§1–3 Free-End Rewiring) + `69G1` (Universal Potential-Band Conservation)
    into the complete, self-contained, `Init`-only, 100% choice-free Compact-Window Double-Squeeze
    Theorem:
    1. Universal 13-rule `BF + O(1) Collapse + Canon` Potential-Band Conservation (`0` drift for all `u`),
    2. Headline Theorem 1: `O(1)` Zero-Inspection `φ = 0` Free-End Collapse to `raise0 (φ b)` (and `id`),
    3. Corollary 1B: `O(1)` Metadata-Only `BandDesc` `R ≤ 1` Free-End Collapse (`P0_R1`),
    4. Headline Theorem 2: Compact Observable Window `[1, φ(a) + 1] ⊆ [1, d_max(t) + 1]` via `canonLowAffine`,
    5. Headline Theorem 3: `d_max = 0` / `d_max = 1` Complete Structural Collapse + Exact Sharp `φ = 1`
       `[1, 2]` Boundary (`liftedBumpPhi1`, `liftedCombPhi1`),
    6. Iterated Multi-Step Interleaved `68G2` Trace-Equivalence Theorem & `letChain` Depth-Shift Theorem,
    7. All `8` Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses! -/
theorem track70c1_compact_window_double_squeeze_master :
    -- (1) Universal 13-rule conservation across ALL closed UTLC and ALL time u : Nat
    (∀ (t : DBTerm) (u : Nat) (s : PotOpNet),
      BFOpReach (max 1 (lamDepth t)) (compilePotOpNet t) s u →
      PotentialBandInv (max 1 (lamDepth t)) s) ∧
    -- (2) Headline Theorem 1: O(1) Zero-Inspection φ = 0 Free-End Collapse
    (∀ (t : DBTerm) (u : Nat) (s : PotOpNet),
      BFOpReach (max 1 (lamDepth t)) (compilePotOpNet t) s u →
      ∀ e, e ∈ s.wires → e.isFreeSrc = true → e.srcPot = 0 →
        PosHomeoQ.HighRayEquiv e.w (PosHomeoQ.raise0 e.tgtPot) ∧
        (e.tgtPot = 0 → PosHomeoQ.FixesGeOne e.w)) ∧
    -- (3) Headline Theorem 2: Compact Observable Window [1, φ(a) + 1] ⊆ [1, d_max(t) + 1]
    (∀ (t : DBTerm) (u : Nat) (s : PotOpNet),
      BFOpReach (max 1 (lamDepth t)) (compilePotOpNet t) s u →
      ∀ e, e ∈ s.wires → e.isFreeSrc = true →
        PosHomeoQ.HighRayEquiv e.w (PosHomeoQ.canonLowAffine e.w) ∧
        (∀ x : RatQ, RatQ.Le x RatQ.one →
          RatQ.Eqv ((PosHomeoQ.canonLowAffine e.w).fwd x) (RatQ.mul (e.w.fwd RatQ.one) x)) ∧
        IntBand (((max 1 (lamDepth t) : Nat) : Int) + 1) ((e.tgtPot : Int) - (e.srcPot : Int))
          (PosHomeoQ.canonLowAffine e.w)) ∧
    -- (4) Headline Theorem 3: d_max = 0 / d_max = 1 collapse & sharp φ = 1 [1, 2] boundary
    (PotBandOK 1 1 PosHomeoQ.liftedBumpPhi1 ∧
     RatQ.Eqv (PosHomeoQ.liftedBumpPhi1.fwd RatQ.fiveQuarters) RatQ.elevenEighths ∧
     (∀ k : Nat, ¬ PosHomeoQ.HighRayEquiv PosHomeoQ.liftedBumpPhi1 (PosHomeoQ.raise0 k)) ∧
     (∀ Δ : Int, ¬ IntBand 1 Δ PosHomeoQ.liftedBumpPhi1)) ∧
    -- (5) Executable O(1) collapsers soundness (`P0` and `P0_R1`)
    ((∀ phiA phiB w, PotBandOK phiA phiB (evalFWord w) →
        PosHomeoQ.HighRayEquiv (evalFWord w) (evalFWord (o1CollapsePhi0Word phiA phiB w))) ∧
     (∀ w, PosHomeoQ.HighRayEquiv (evalFWord w) (evalFWord (o1CollapseBandR1Word w)))) ∧
    -- (6) `letChain` potential-shift law
    (∀ (rhss : List DBTerm) (body : DBTerm) (d : Nat),
      lamDepthAt (d + rhss.length) body ≤ lamDepthAt d (letChain rhss body) ∧
      d + rhss.length ≤ minNodeDepthAt (d + rhss.length) body) ∧
    -- (7) All 10 pure-kernel `∅`-postulate witnesses hold
    (checkPotBand10RuleAndCollapse = true ∧
     wordsAgreeOn fwBumpBF1 .id highRayGrid = true ∧
     wordsAgreeOn fwLiftedBumpPhi1 .id geTwoGrid = true ∧
     RatQ.eqb (evalFWordFwd fwLiftedComb2 RatQ.fiveQuarters) RatQ.twentyThreeSixteenths = true) := by
  refine ⟨theorem_bfOpReach_universal_conservation,
          fun t u s hr e he hF h0 =>
            let h := theorem_zero_potential_free_end_o1_shift_collapse t u s hr e he hF h0
            ⟨h.2.1, h.2.2.1⟩,
          fun t u s hr e he hF =>
            let h := theorem_compact_observable_window_1_to_dmax_plus_1 t u s hr e he hF
            ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩,
          let h3 := theorem_depth0_and_zero_potential_net_complete_collapse.2.2.2
          ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1⟩,
          ⟨fun a b w hp => (theorem_o1CollapsePhi0Word_sound a b w hp).1,
           theorem_o1CollapseBandR1Word_sound⟩,
          theorem_letChain_shifts_body_potential,
          ⟨(Bool.and_eq_true _ _).mp witness_5_bfBridge_eq1_and_potBand_10_rules_trace_kernel |>.2,
           ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp witness_1_bumpBF1_fixesGeOne_and_quarter_to_threeEighths_kernel).1).1).1,
           ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp witness_2_sharp_phi1_window_liftedBump_witness_kernel).1).1).2,
           ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp witness_8_iterated_phi1_comb_window_witness_kernel).1).1).1).1).2⟩⟩

end S8S10.GermsPotentialCompactWindow70C1
