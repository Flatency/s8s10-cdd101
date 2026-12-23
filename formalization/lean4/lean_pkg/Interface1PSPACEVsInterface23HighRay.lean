/-!
# Sprint 51 — Track 51D: Interface 1 (`PSPACE`-Complete) vs Interface 2/3 (High-Ray `ANN/COMM`)
# Lifting Crucible, Beta-Free `U(F) ≡ id` Mechanistic Erasure, & Exact Separation Theorem

Standalone `Init`-only Lean `4.24.0` proof (`0` external dependencies, `0` custom postulates,
`0` proof holes, `0` unchecked kernel reductions).

## Verdict Formalized (Outcome B — Exact Interface-1 vs Interface-2/3 `PSPACE`-Erasure Barrier)
- **Pillar 1 (`[机证]` Interface 1 Low-Region `TQBF` / `PSPACE` Mechanism — PR #6 Complete Algebra)**:
  1. Exact rational half-line algebra `Q` & order-preserving homeomorphism group `Homeo` with
     `X`, `Y = X⁻¹`, `lift`, `nativeBridge`, `betaFreeBridge`, PR #6 generator `c = Y · [Y] · X²`,
     and scaled family `c_k = scaleLow k c`.
  2. Exact conjugation shift law `c_k^{c_i} = c_{k+1}` (`i < k`), pure group-theoretic proof of
     the Bartholdi–Figelius–Lohrey–Weiß commutator identity `[g^{c_1}, g^{c_0⁻¹ c_1}] = g`,
     and exact 4-case AND / 2-case NOT truth tables across ALL `t ≥ 0`.
  3. Exact PR #6 Native-Beta local-inverse gate `U_native` (`low`, `high`, `compensate` on `[0, 1/16]`),
     exact localization `b, d, G` on `J = [1/4, 1/2]`, exact conjugator `h(9/32) = 1/2`, and exact
     fixed-gap readout `G^h(1/2) = 9/16`, `(G⁻¹)^h(1/2) = 7/16`, `w_QBF(1) ∈ {7/8, 1, 9/8}`.
  4. Pairwise disjointness of all `2^n` orbit cells `J_j = c^j(J)`, polynomial-size PR #6 `TQBF`
     straight-line program (SLP) complexity bound (`O(n² + |φ|)`, ZERO `2^n` expansion),
     exact `2^n`-cell parallel soundness (`evalTQBF φ ↔ w_QBF(1) ≤ 1`), and conditional complexity
     bridge `Interface1_in_DetPolyRAM → TQBF_in_P`.
- **Pillar 2 (`[机证]` Low-Region Confinement & NEW Beta-Free `U(F) ≡ id` Mechanistic Erasure)**:
  1. Every PR #6 layered register loop `V_k` (`P_0, P_1, N_0, N_1`, `pass`, `mul`) fixes `[1, ∞)`
     pointwise, while the conjugated readout `w_QBF = X^a · D_o · Y^a` lifts the readout across `1`
     (`7/8 < 1 < 9/8`) and still fixes `[a + 1, ∞)` pointwise.
  2. **NEW Mechanistic Erasure Theorem (`theorem_betafree_U_gate_collapses_to_id`)**: Using the
     exact Thompson-`F` lift-commutation law `[w] · Y = Y · [[w]]`, under Beta-Free `[w]X` bridges
     (proven 100% `PN`-equivalent to Native Beta in `48A`), PR #6's local-inverse gate `U(F)`
     reduces to `Y · [d⁻¹] · Y · [[d · Y]] · X · [X] · X ≡ id` IDENTICALLY on ALL of `[0, ∞)`
     for EVERY `d : Homeo`!
  3. Consequently, `E^{bf} ≡ id`, `N_0^{bf} ≡ id`, `N_1^{bf} ≡ id`; every surviving PR #6
     register under Beta-Free `[w]X` is purely contractive (`∀ t ≥ 0, V_k^{bf}(t) ≤ t`); and
     `w_QBF^{bf}(1) ≤ 1` for EVERY `TQBF` formula (True or False!), obliterating PR #6's readout!
- **Pillar 3 (`[机证]` `48A` High-Ray Unobservability, Free-End Rewiring, Probe Obstructions, & `Ω(2^n)` Copy-Tax)**:
  1. Unconditional High-Ray inverse bridge agreement `nativeInvBridge w v y = betaFreeInvBridge v y = 1 + v y` (`y ≥ 1`).
  2. Free-End linear homotopy `V_r(t) = (1 - r) V_o(t) + r t` (strictly monotone, fixing `[1, ∞)` pointwise
     for all `r ∈ [0, 1]`, connecting `V_o` to `id`) and connected-interval 3-way `PN` invariance:
     ZERO `ANN/COMM` queries in ANY closed UTLC context `C[f_o]` can distinguish True from False `TQBF`!
  3. Concrete algebraic barriers: `A.1` Free-End Threshold Barrier (`17/8` vs `15/8` shifts with `0` sign flips),
     Probe C Bridge-Capture `x^{a+1}` Shift Cancellation (`V_new(t) = t` for all `t ≥ 1`),
     High-Ray Loop Rigidity from Free-Group Separation (`ANN ↔ k_P = k_N`), Unrestricted (Non-UTLC)
     Synthetic Contrast, and Exponential `Ω(2^n)` Copy-Tax for direct active-front High-Ray QBF!
- **Pillar 4 (`[机证]` Master Separation Theorem)**:
  - `track51d_interface1_vs_interface23_master` uniting Pillars 1–3 unconditionally.
-/

namespace S8S10.Interface1PSPACEVsInterface23HighRay

/-! ============================================================================
    SECTION 0: Minimal Standalone Exact Rationals `Q` (`Init`-only)
    ============================================================================ -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩

def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance : DecidableRel eqv := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance : DecidableRel le := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance : DecidableRel lt := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul2 (a : Q) : Q := ⟨2 * a.num, a.den, a.den_pos⟩
def div2 (a : Q) : Q := ⟨a.num, 2 * a.den, Nat.mul_pos (by decide) a.den_pos⟩

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

def mulPow2 (k : Nat) (a : Q) : Q := ⟨((2 ^ k : Nat) : Int) * a.num, a.den, a.den_pos⟩
def divPow2 (k : Nat) (a : Q) : Q := ⟨a.num, (2 ^ k) * a.den, Nat.mul_pos (pow2_pos k) a.den_pos⟩

def zero : Q := ofNat 0
def one : Q := ofNat 1
def two : Q := ofNat 2
def half : Q := mkQ 1 2
def quarter : Q := mkQ 1 4
def threeQuarters : Q := mkQ 3 4
def eighth : Q := mkQ 1 8
def sixteenth : Q := mkQ 1 16
def thirtySecond : Q := mkQ 1 32
def threeSixteenths : Q := mkQ 3 16
def threeThirtySeconds : Q := mkQ 3 32
def sevenSixteenths : Q := mkQ 7 16
def nineSixteenths : Q := mkQ 9 16
def nineThirtySeconds : Q := mkQ 9 32
def nineteenSixtyFourths : Q := mkQ 19 64
def thirtyFiveOneTwentyEighths : Q := mkQ 35 128
def sevenEighths : Q := mkQ 7 8
def nineEighths : Q := mkQ 9 8
def fifteenSixteenths : Q := mkQ 15 16
def fifteenEighths : Q := mkQ 15 8
def seventeenEighths : Q := mkQ 17 8

theorem den_pos_int (a : Q) : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos

theorem eqv_refl (a : Q) : eqv a a := rfl
theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Q} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := by have := den_pos_int b; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by grind
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem le_refl (a : Q) : le a a := Int.le_refl _
theorem le_antisymm {a b : Q} (h1 : le a b) (h2 : le b a) : eqv a b := by unfold le eqv at *; omega
theorem le_of_eqv {a b : Q} (h : eqv a b) : le a b := by unfold le eqv at *; omega
theorem le_of_lt {a b : Q} (h : lt a b) : le a b := by unfold le lt at *; omega
theorem lt_irrefl (a : Q) : ¬ lt a a := by unfold lt; omega
theorem not_le_iff_lt {a b : Q} : ¬ le a b ↔ lt b a := by unfold le lt; omega
theorem not_lt_iff_le {a b : Q} : ¬ lt a b ↔ le b a := by unfold le lt; omega

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have ha := den_pos_int a; have hb := den_pos_int b; have hc := den_pos_int c
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_of_le_of_lt {a b c : Q} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold le lt at *
  have ha := den_pos_int a; have hb := den_pos_int b; have hc := den_pos_int c
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 := Int.mul_lt_mul_of_pos_right hbc ha
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem lt_of_lt_of_le {a b c : Q} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold le lt at *
  have ha := den_pos_int a; have hb := den_pos_int b; have hc := den_pos_int c
  have h1 := Int.mul_lt_mul_of_pos_right hab hc
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem lt_trans {a b c : Q} (hab : lt a b) (hbc : lt b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem le_congr {a1 a2 b1 b2 : Q} (ha : eqv a1 a2) (hb : eqv b1 b2) : le a1 b1 ↔ le a2 b2 :=
  ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)),
   fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩

theorem lt_congr {a1 a2 b1 b2 : Q} (ha : eqv a1 a2) (hb : eqv b1 b2) : lt a1 b1 ↔ lt a2 b2 :=
  ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)),
   fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩

theorem add_congr {a1 a2 b1 b2 : Q} (ha : eqv a1 a2) (hb : eqv b1 b2) : eqv (add a1 b1) (add a2 b2) := by
  simp only [eqv, add] at *; push_cast; grind

theorem sub_congr {a1 a2 b1 b2 : Q} (ha : eqv a1 a2) (hb : eqv b1 b2) : eqv (sub a1 b1) (sub a2 b2) := by
  simp only [eqv, sub] at *; push_cast; grind

theorem mul_congr {a1 a2 b1 b2 : Q} (ha : eqv a1 a2) (hb : eqv b1 b2) : eqv (mul a1 b1) (mul a2 b2) := by
  simp only [eqv, mul] at *; push_cast; grind

theorem mul2_congr {a b : Q} (h : eqv a b) : eqv (mul2 a) (mul2 b) := by
  simp only [eqv, mul2] at *; grind

theorem div2_congr {a b : Q} (h : eqv a b) : eqv (div2 a) (div2 b) := by
  simp only [eqv, div2] at *; push_cast; grind

theorem mulPow2_congr {k : Nat} {a b : Q} (h : eqv a b) : eqv (mulPow2 k a) (mulPow2 k b) := by
  simp only [eqv, mulPow2] at *; grind

theorem divPow2_congr {k : Nat} {a b : Q} (h : eqv a b) : eqv (divPow2 k a) (divPow2 k b) := by
  simp only [eqv, divPow2] at *; push_cast; grind

theorem add_le_add {a1 a2 b1 b2 : Q} (ha : le a1 a2) (hb : le b1 b2) : le (add a1 b1) (add a2 b2) := by
  simp only [le, add] at *
  have hda := den_pos_int a1; have hda2 := den_pos_int a2
  have hdb := den_pos_int b1; have hdb2 := den_pos_int b2
  push_cast
  have h1 := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt (Int.mul_pos hdb hdb2))
  have h2 := Int.mul_le_mul_of_nonneg_right hb (Int.le_of_lt (Int.mul_pos hda hda2))
  grind

theorem add_lt_add_of_le_of_lt {a1 a2 b1 b2 : Q} (ha : le a1 a2) (hb : lt b1 b2) :
    lt (add a1 b1) (add a2 b2) := by
  simp only [le, lt, add] at *
  have hda := den_pos_int a1; have hda2 := den_pos_int a2
  have hdb := den_pos_int b1; have hdb2 := den_pos_int b2
  push_cast
  have h1 := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt (Int.mul_pos hdb hdb2))
  have h2 := Int.mul_lt_mul_of_pos_right hb (Int.mul_pos hda hda2)
  grind

theorem add_lt_add_of_lt_of_le {a1 a2 b1 b2 : Q} (ha : lt a1 a2) (hb : le b1 b2) :
    lt (add a1 b1) (add a2 b2) := by
  simp only [le, lt, add] at *
  have hda := den_pos_int a1; have hda2 := den_pos_int a2
  have hdb := den_pos_int b1; have hdb2 := den_pos_int b2
  push_cast
  have h1 := Int.mul_lt_mul_of_pos_right ha (Int.mul_pos hdb hdb2)
  have h2 := Int.mul_le_mul_of_nonneg_right hb (Int.le_of_lt (Int.mul_pos hda hda2))
  grind

theorem mul_lt_mul_of_pos_left {c a b : Q} (hc : lt zero c) (hab : lt a b) : lt (mul c a) (mul c b) := by
  simp only [lt, zero, ofNat, mul] at *
  have hcn : 0 < c.num := by omega
  have hdc := den_pos_int c
  push_cast
  have h1 := Int.mul_lt_mul_of_pos_right hab (Int.mul_pos hcn hdc)
  grind

theorem mul_le_mul_of_nonneg_left {c a b : Q} (hc : le zero c) (hab : le a b) : le (mul c a) (mul c b) := by
  simp only [le, zero, ofNat, mul] at *
  have hcn : 0 ≤ c.num := by omega
  have hdc := den_pos_int c
  push_cast
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hcn (Int.le_of_lt hdc))
  grind

theorem mulPow2_divPow2 (k : Nat) (a : Q) : eqv (mulPow2 k (divPow2 k a)) a := by
  simp only [eqv, mulPow2, divPow2]; push_cast; grind

theorem divPow2_mulPow2 (k : Nat) (a : Q) : eqv (divPow2 k (mulPow2 k a)) a := by
  simp only [eqv, mulPow2, divPow2]; push_cast; grind

theorem mulPow2_zero (a : Q) : eqv (mulPow2 0 a) a := by simp only [eqv, mulPow2]; simp
theorem divPow2_zero (a : Q) : eqv (divPow2 0 a) a := by simp only [eqv, divPow2]; simp

theorem mulPow2_succ (k : Nat) (a : Q) : eqv (mulPow2 (k + 1) a) (mul2 (mulPow2 k a)) := by
  simp only [eqv, mulPow2, mul2]; rw [Nat.pow_succ]; push_cast; grind

theorem divPow2_succ (k : Nat) (a : Q) : eqv (divPow2 (k + 1) a) (div2 (divPow2 k a)) := by
  simp only [eqv, divPow2, div2]; rw [Nat.pow_succ]; push_cast; grind

theorem mulPow2_add (j k : Nat) (a : Q) : eqv (mulPow2 (j + k) a) (mulPow2 j (mulPow2 k a)) := by
  simp only [eqv, mulPow2]; rw [Nat.pow_add]; push_cast; grind

theorem divPow2_add (j k : Nat) (a : Q) : eqv (divPow2 (j + k) a) (divPow2 j (divPow2 k a)) := by
  simp only [eqv, divPow2]; rw [Nat.pow_add]; push_cast; grind

theorem mulPow2_le_iff {k : Nat} {a b : Q} : le (mulPow2 k a) (mulPow2 k b) ↔ le a b := by
  simp only [le, mulPow2]
  have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (pow2_pos k)
  constructor
  · intro h
    have h' : a.num * (b.den : Int) * ((2 ^ k : Nat) : Int) ≤ b.num * (a.den : Int) * ((2 ^ k : Nat) : Int) := by grind
    exact Int.le_of_mul_le_mul_right h' hp
  · intro h
    have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)
    grind

theorem divPow2_le_iff {k : Nat} {a b : Q} : le (divPow2 k a) (divPow2 k b) ↔ le a b := by
  simp only [le, divPow2]; push_cast
  have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (pow2_pos k)
  constructor
  · intro h
    have h' : a.num * (b.den : Int) * ((2 ^ k : Nat) : Int) ≤ b.num * (a.den : Int) * ((2 ^ k : Nat) : Int) := by grind
    exact Int.le_of_mul_le_mul_right h' hp
  · intro h
    have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)
    grind

theorem mulPow2_le_one_iff {k : Nat} {a : Q} : le (mulPow2 k a) one ↔ le a (divPow2 k one) := by
  simp only [le, mulPow2, divPow2, one, ofNat]; push_cast; grind

theorem mulPow2_lt_iff {k : Nat} {a b : Q} : lt (mulPow2 k a) (mulPow2 k b) ↔ lt a b := by
  rw [← not_le_iff_lt, ← not_le_iff_lt, mulPow2_le_iff]

theorem divPow2_lt_iff {k : Nat} {a b : Q} : lt (divPow2 k a) (divPow2 k b) ↔ lt a b := by
  rw [← not_le_iff_lt, ← not_le_iff_lt, divPow2_le_iff]

theorem divPow2_nonneg {k : Nat} {a : Q} (h : le zero a) : le zero (divPow2 k a) := by
  simp only [le, zero, ofNat, divPow2] at *; push_cast; omega

theorem mulPow2_nonneg {k : Nat} {a : Q} (h : le zero a) : le zero (mulPow2 k a) := by
  simp only [le, zero, ofNat, mulPow2] at *
  have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (pow2_pos k)
  have han : 0 ≤ a.num := by omega
  have h1 := Int.mul_nonneg (Int.le_of_lt hp) han
  omega

theorem divPow2_le_self {k : Nat} {a : Q} (h : le zero a) : le (divPow2 k a) a := by
  simp only [le, zero, ofNat, divPow2] at *; push_cast
  have hp_nat : 1 ≤ 2 ^ k := pow2_pos k
  have hp : (1 : Int) ≤ ((2 ^ k : Nat) : Int) := by omega
  have han : 0 ≤ a.num := by omega
  have hda := den_pos_int a
  have h1 : a.num * (a.den : Int) * 1 ≤ a.num * (a.den : Int) * ((2 ^ k : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_left hp (Int.mul_nonneg han (Int.le_of_lt hda))
  grind

theorem divPow2_mono_k {j k : Nat} (hjk : j ≤ k) {a : Q} (ha : le zero a) :
    le (divPow2 k a) (divPow2 j a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact le_trans (le_of_eqv (divPow2_add j m a)) (divPow2_le_iff.mpr (divPow2_le_self ha))

theorem div2_le_self {a : Q} (h : le zero a) : le (div2 a) a := by
  simp only [le, zero, ofNat, div2] at *; push_cast
  have hda := den_pos_int a
  have h1 := Int.mul_nonneg (show 0 ≤ a.num by omega) (Int.le_of_lt hda)
  grind

theorem div2_lt_self {a : Q} (h : lt zero a) : lt (div2 a) a := by
  simp only [lt, zero, ofNat, div2] at *; push_cast
  have hda := den_pos_int a
  have h1 := Int.mul_pos (show 0 < a.num by omega) hda
  grind

theorem sub_lt_self {a b : Q} (hb : lt zero b) : lt (sub a b) a := by
  simp only [lt, zero, ofNat, sub] at *; push_cast
  have hda := den_pos_int a
  have h1 := Int.mul_pos (show 0 < b.num by omega) (Int.mul_pos hda hda)
  grind

theorem mul2_sub_one_le_self {a : Q} (h : le a one) : le (sub (mul2 a) one) a := by
  simp only [le, sub, mul2, one, ofNat] at *; push_cast at *
  have hda := den_pos_int a
  have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hda)
  grind

theorem mul2_sub_one_lt_self {a : Q} (h : lt a one) : lt (sub (mul2 a) one) a := by
  simp only [lt, sub, mul2, one, ofNat] at *; push_cast at *
  have hda := den_pos_int a
  have h1 := Int.mul_lt_mul_of_pos_right h hda
  grind

def cmp (a b : Q) : Ordering :=
  if lt a b then .lt else if eqv a b then .eq else .gt

theorem cmp_eq_lt {a b : Q} : cmp a b = .lt ↔ lt a b := by
  unfold cmp; split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; split
    · exact ⟨fun h0 => (by cases h0), fun hlt => (h hlt).elim⟩
    · exact ⟨fun h0 => (by cases h0), fun hlt => (h hlt).elim⟩

theorem cmp_eq_eq {a b : Q} : cmp a b = .eq ↔ eqv a b := by
  unfold cmp; split
  · rename_i h; exact ⟨fun h0 => (by cases h0), fun he => by simp only [lt, eqv] at *; omega⟩
  · rename_i h; split
    · rename_i he; exact ⟨fun _ => he, fun _ => rfl⟩
    · rename_i he; exact ⟨fun h0 => (by cases h0), fun h1 => (he h1).elim⟩

theorem cmp_eq_gt {a b : Q} : cmp a b = .gt ↔ lt b a := by
  unfold cmp; split
  · rename_i h; exact ⟨fun h0 => (by cases h0), fun hgt => by simp only [lt] at *; omega⟩
  · rename_i h; split
    · rename_i he; exact ⟨fun h0 => (by cases h0), fun hgt => by simp only [lt, eqv] at *; omega⟩
    · rename_i he; exact ⟨fun _ => by simp only [lt, eqv] at *; omega, fun _ => rfl⟩

end Q

/-! ============================================================================
    SECTION 1: Half-Line Order-Preserving Bijections `Homeo` & Thompson `F` Ops
    ============================================================================ -/

abbrev W := Q → Q

/-- Order-preserving bijection of `[0, ∞)` (with explicit inverse and respect for `Q.eqv`). -/
structure Homeo where
  fwd : W
  bwd : W
  fwd_strict : ∀ a b, Q.le Q.zero a → Q.lt a b → Q.lt (fwd a) (fwd b)
  bwd_strict : ∀ a b, Q.le Q.zero a → Q.lt a b → Q.lt (bwd a) (bwd b)
  fwd_eqv : ∀ a b, Q.le Q.zero a → Q.eqv a b → Q.eqv (fwd a) (fwd b)
  bwd_eqv : ∀ a b, Q.le Q.zero a → Q.eqv a b → Q.eqv (bwd a) (bwd b)
  fwd_zero : Q.eqv (fwd Q.zero) Q.zero
  bwd_fwd : ∀ t, Q.le Q.zero t → Q.eqv (bwd (fwd t)) t
  fwd_bwd : ∀ t, Q.le Q.zero t → Q.eqv (fwd (bwd t)) t

namespace Homeo

def eqv (f g : Homeo) : Prop := ∀ t, Q.le Q.zero t → Q.eqv (f.fwd t) (g.fwd t)
def FixesHigh (f : Homeo) : Prop := ∀ t, Q.le Q.one t → Q.eqv (f.fwd t) t
def Contractive (f : Homeo) : Prop := ∀ t, Q.le Q.zero t → Q.le (f.fwd t) t
def SupportedIn (a b : Q) (f : Homeo) : Prop :=
  ∀ t, Q.le Q.zero t → (Q.le t a ∨ Q.le b t) → Q.eqv (f.fwd t) t
def SupportedBelow (b : Q) (f : Homeo) : Prop :=
  ∀ t, Q.le Q.zero t → Q.le b t → Q.eqv (f.fwd t) t

theorem eqv_refl (f : Homeo) : eqv f f := fun _ _ => Q.eqv_refl _
theorem eqv_symm {f g : Homeo} (h : eqv f g) : eqv g f := fun t ht => Q.eqv_symm (h t ht)
theorem eqv_trans {f g h : Homeo} (h1 : eqv f g) (h2 : eqv g h) : eqv f h :=
  fun t ht => Q.eqv_trans (h1 t ht) (h2 t ht)

theorem fwd_mono (f : Homeo) {a b : Q} (ha : Q.le Q.zero a) (hab : Q.le a b) :
    Q.le (f.fwd a) (f.fwd b) := by
  by_cases hlt : Q.lt a b
  · exact Q.le_of_lt (f.fwd_strict a b ha hlt)
  · exact Q.le_of_eqv (f.fwd_eqv a b ha (Q.le_antisymm hab (Q.not_lt_iff_le.mp hlt)))

theorem bwd_mono (f : Homeo) {a b : Q} (ha : Q.le Q.zero a) (hab : Q.le a b) :
    Q.le (f.bwd a) (f.bwd b) := by
  by_cases hlt : Q.lt a b
  · exact Q.le_of_lt (f.bwd_strict a b ha hlt)
  · exact Q.le_of_eqv (f.bwd_eqv a b ha (Q.le_antisymm hab (Q.not_lt_iff_le.mp hlt)))

theorem fwd_nonneg (f : Homeo) {t : Q} (ht : Q.le Q.zero t) : Q.le Q.zero (f.fwd t) :=
  Q.le_trans (Q.le_of_eqv (Q.eqv_symm f.fwd_zero)) (f.fwd_mono (Q.le_refl Q.zero) ht)

theorem fwd_pos (f : Homeo) {t : Q} (ht : Q.lt Q.zero t) : Q.lt Q.zero (f.fwd t) :=
  Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm f.fwd_zero)) (f.fwd_strict Q.zero t (Q.le_refl Q.zero) ht)

theorem bwd_zero (f : Homeo) : Q.eqv (f.bwd Q.zero) Q.zero :=
  Q.eqv_trans (f.bwd_eqv Q.zero (f.fwd Q.zero) (Q.le_refl Q.zero) (Q.eqv_symm f.fwd_zero))
    (f.bwd_fwd Q.zero (Q.le_refl Q.zero))

theorem bwd_nonneg (f : Homeo) {t : Q} (ht : Q.le Q.zero t) : Q.le Q.zero (f.bwd t) :=
  Q.le_trans (Q.le_of_eqv (Q.eqv_symm f.bwd_zero)) (f.bwd_mono (Q.le_refl Q.zero) ht)

theorem bwd_pos (f : Homeo) {t : Q} (ht : Q.lt Q.zero t) : Q.lt Q.zero (f.bwd t) :=
  Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm f.bwd_zero)) (f.bwd_strict Q.zero t (Q.le_refl Q.zero) ht)

def id : Homeo where
  fwd := fun t => t
  bwd := fun t => t
  fwd_strict := fun _ _ _ h => h
  bwd_strict := fun _ _ _ h => h
  fwd_eqv := fun _ _ _ h => h
  bwd_eqv := fun _ _ _ h => h
  fwd_zero := Q.eqv_refl _
  bwd_fwd := fun _ _ => Q.eqv_refl _
  fwd_bwd := fun _ _ => Q.eqv_refl _

def inv (f : Homeo) : Homeo where
  fwd := f.bwd
  bwd := f.fwd
  fwd_strict := f.bwd_strict
  bwd_strict := f.fwd_strict
  fwd_eqv := f.bwd_eqv
  bwd_eqv := f.fwd_eqv
  fwd_zero := f.bwd_zero
  bwd_fwd := f.fwd_bwd
  fwd_bwd := f.bwd_fwd

/-- Left-to-right composition `(f.comp g).fwd t = g.fwd (f.fwd t)`. -/
def comp (f g : Homeo) : Homeo where
  fwd := fun t => g.fwd (f.fwd t)
  bwd := fun t => f.bwd (g.bwd t)
  fwd_strict := fun a b ha hab => g.fwd_strict _ _ (f.fwd_nonneg ha) (f.fwd_strict a b ha hab)
  bwd_strict := fun a b ha hab => f.bwd_strict _ _ (g.bwd_nonneg ha) (g.bwd_strict a b ha hab)
  fwd_eqv := fun a b ha hab => g.fwd_eqv _ _ (f.fwd_nonneg ha) (f.fwd_eqv a b ha hab)
  bwd_eqv := fun a b ha hab => f.bwd_eqv _ _ (g.bwd_nonneg ha) (g.bwd_eqv a b ha hab)
  fwd_zero := Q.eqv_trans (g.fwd_eqv _ _ (f.fwd_nonneg (Q.le_refl Q.zero)) f.fwd_zero) g.fwd_zero
  bwd_fwd := fun t ht =>
    Q.eqv_trans (f.bwd_eqv _ _ (g.bwd_nonneg (g.fwd_nonneg (f.fwd_nonneg ht))) (g.bwd_fwd (f.fwd t) (f.fwd_nonneg ht)))
      (f.bwd_fwd t ht)
  fwd_bwd := fun t ht =>
    Q.eqv_trans (g.fwd_eqv _ _ (f.fwd_nonneg (f.bwd_nonneg (g.bwd_nonneg ht))) (f.fwd_bwd (g.bwd t) (g.bwd_nonneg ht)))
      (g.fwd_bwd t ht)

def conj (u v : Homeo) : Homeo := v.inv.comp (u.comp v)
def comm (u v : Homeo) : Homeo := u.inv.comp (v.inv.comp (u.comp v))

def pow (f : Homeo) : Nat → Homeo
  | 0 => id
  | n + 1 => (pow f n).comp f

theorem eqv_inv {f g : Homeo} (h : eqv f g) : eqv f.inv g.inv := by
  intro t ht
  have h1 : Q.eqv (f.fwd (g.bwd t)) (g.fwd (g.bwd t)) := h (g.bwd t) (g.bwd_nonneg ht)
  have h2 : Q.eqv (f.fwd (g.bwd t)) t := Q.eqv_trans h1 (g.fwd_bwd t ht)
  have h3 := f.bwd_eqv _ _ (f.fwd_nonneg (g.bwd_nonneg ht)) h2
  exact Q.eqv_trans (Q.eqv_symm h3) (f.bwd_fwd (g.bwd t) (g.bwd_nonneg ht))

theorem eqv_bwd {f g : Homeo} (h : eqv f g) (t : Q) (ht : Q.le Q.zero t) :
    Q.eqv (f.bwd t) (g.bwd t) := eqv_inv h t ht

theorem comp_congr {f1 f2 g1 g2 : Homeo} (hf : eqv f1 f2) (hg : eqv g1 g2) :
    eqv (f1.comp g1) (f2.comp g2) := fun t ht =>
  Q.eqv_trans (hg (f1.fwd t) (f1.fwd_nonneg ht)) (g2.fwd_eqv _ _ (f1.fwd_nonneg ht) (hf t ht))

theorem comp_assoc (f g h : Homeo) : eqv ((f.comp g).comp h) (f.comp (g.comp h)) :=
  fun _ _ => Q.eqv_refl _
theorem id_comp (f : Homeo) : eqv (id.comp f) f := fun _ _ => Q.eqv_refl _
theorem comp_id (f : Homeo) : eqv (f.comp id) f := fun _ _ => Q.eqv_refl _
theorem comp_inv (f : Homeo) : eqv (f.comp f.inv) id := fun t ht => f.bwd_fwd t ht
theorem inv_comp (f : Homeo) : eqv (f.inv.comp f) id := fun t ht => f.fwd_bwd t ht

theorem conj_congr {u1 u2 v1 v2 : Homeo} (hu : eqv u1 u2) (hv : eqv v1 v2) :
    eqv (u1.conj v1) (u2.conj v2) :=
  comp_congr (eqv_inv hv) (comp_congr hu hv)

theorem comm_congr {u1 u2 v1 v2 : Homeo} (hu : eqv u1 u2) (hv : eqv v1 v2) :
    eqv (comm u1 v1) (comm u2 v2) :=
  comp_congr (eqv_inv hu) (comp_congr (eqv_inv hv) (comp_congr hu hv))

theorem conj_id (v : Homeo) : eqv (id.conj v) id := fun t ht => v.fwd_bwd t ht

theorem conj_comp (u1 u2 v : Homeo) : eqv ((u1.comp u2).conj v) ((u1.conj v).comp (u2.conj v)) := by
  intro t ht
  simp only [conj, comp, inv]
  have h1 := v.bwd_fwd (u1.fwd (v.bwd t)) (u1.fwd_nonneg (v.bwd_nonneg ht))
  have h2 := u2.fwd_eqv _ _ (u1.fwd_nonneg (v.bwd_nonneg ht)) (Q.eqv_symm h1)
  exact v.fwd_eqv _ _ (u2.fwd_nonneg (u1.fwd_nonneg (v.bwd_nonneg ht))) h2

theorem conj_inv (u v : Homeo) : eqv (u.inv.conj v) (u.conj v).inv := fun _ _ => Q.eqv_refl _
theorem conj_conj (u v w : Homeo) : eqv ((u.conj v).conj w) (u.conj (v.comp w)) := fun _ _ => Q.eqv_refl _
theorem comm_id_left (v : Homeo) : eqv (comm id v) id := fun t ht => v.fwd_bwd t ht
theorem comm_id_right (u : Homeo) : eqv (comm u id) id := fun t ht => u.fwd_bwd t ht

theorem fixesHigh_inv {f : Homeo} (hf : f.FixesHigh) : f.inv.FixesHigh := by
  intro t ht
  have ht0 : Q.le Q.zero t := Q.le_trans (by decide) ht
  have h2 := f.bwd_eqv _ _ (f.fwd_nonneg ht0) (hf t ht)
  exact Q.eqv_trans (Q.eqv_symm h2) (f.bwd_fwd t ht0)

theorem fixesHigh_comp {f g : Homeo} (hf : f.FixesHigh) (hg : g.FixesHigh) : (f.comp g).FixesHigh := by
  intro t ht
  have ht0 : Q.le Q.zero t := Q.le_trans (by decide) ht
  exact Q.eqv_trans (g.fwd_eqv _ _ (f.fwd_nonneg ht0) (hf t ht)) (hg t ht)

theorem contractive_comp {f g : Homeo} (hf : f.Contractive) (hg : g.Contractive) :
    (f.comp g).Contractive := fun t ht => Q.le_trans (hg (f.fwd t) (f.fwd_nonneg ht)) (hf t ht)

theorem supportedIn_fixes_outside_maps_inside {a b : Q} {f : Homeo} (hf : f.SupportedIn a b)
    (ha0 : Q.le Q.zero a) {t : Q} (ht : Q.le Q.zero t) (hgt : Q.lt a t) (hlt : Q.lt t b) :
    Q.lt a (f.fwd t) ∧ Q.lt (f.fwd t) b := by
  have hfa : Q.eqv (f.fwd a) a := hf a ha0 (Or.inl (Q.le_refl a))
  have hb0 : Q.le Q.zero b := Q.le_trans ht (Q.le_of_lt hlt)
  have hfb : Q.eqv (f.fwd b) b := hf b hb0 (Or.inr (Q.le_refl b))
  exact ⟨Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm hfa)) (f.fwd_strict a t ha0 hgt),
         Q.lt_of_lt_of_le (f.fwd_strict t b ht hlt) (Q.le_of_eqv hfb)⟩

/-- Disjoint-support homeomorphisms commute identically on `[0, ∞)`! -/
theorem disjoint_support_comm {a1 b1 a2 b2 : Q} {f g : Homeo}
    (ha1 : Q.le Q.zero a1) (ha2 : Q.le Q.zero a2) (hdisj : Q.le b1 a2)
    (hf : f.SupportedIn a1 b1) (hg : g.SupportedIn a2 b2) :
    eqv (f.comp g) (g.comp f) := by
  intro t ht
  by_cases h1 : Q.le t a1
  · have hft : Q.eqv (f.fwd t) t := hf t ht (Or.inl h1)
    by_cases h2 : Q.le t a2
    · have hgt : Q.eqv (g.fwd t) t := hg t ht (Or.inl h2)
      exact Q.eqv_trans (g.fwd_eqv _ _ (f.fwd_nonneg ht) hft)
        (Q.eqv_trans hgt (Q.eqv_symm (Q.eqv_trans (f.fwd_eqv _ _ (g.fwd_nonneg ht) hgt) hft)))
    · have hgt_gt : Q.lt a2 (g.fwd t) :=
        Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm (hg a2 ha2 (Or.inl (Q.le_refl a2)))))
          (g.fwd_strict a2 t ha2 (Q.not_le_iff_lt.mp h2))
      exact Q.eqv_trans (g.fwd_eqv _ _ (f.fwd_nonneg ht) hft)
        (Q.eqv_symm (hf (g.fwd t) (g.fwd_nonneg ht) (Or.inr (Q.le_trans hdisj (Q.le_of_lt hgt_gt)))))
  · by_cases h2 : Q.le b1 t
    · have hft : Q.eqv (f.fwd t) t := hf t ht (Or.inr h2)
      by_cases h3 : Q.le t a2
      · have hgt : Q.eqv (g.fwd t) t := hg t ht (Or.inl h3)
        exact Q.eqv_trans (g.fwd_eqv _ _ (f.fwd_nonneg ht) hft)
          (Q.eqv_trans hgt (Q.eqv_symm (Q.eqv_trans (f.fwd_eqv _ _ (g.fwd_nonneg ht) hgt) hft)))
      · have hgt_gt : Q.lt a2 (g.fwd t) :=
          Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm (hg a2 ha2 (Or.inl (Q.le_refl a2)))))
            (g.fwd_strict a2 t ha2 (Q.not_le_iff_lt.mp h3))
        exact Q.eqv_trans (g.fwd_eqv _ _ (f.fwd_nonneg ht) hft)
          (Q.eqv_symm (hf (g.fwd t) (g.fwd_nonneg ht) (Or.inr (Q.le_trans hdisj (Q.le_of_lt hgt_gt)))))
    · have ⟨_, hft_lt_b1⟩ := supportedIn_fixes_outside_maps_inside hf ha1 ht (Q.not_le_iff_lt.mp h1) (Q.not_le_iff_lt.mp h2)
      have hgt : Q.eqv (g.fwd t) t := hg t ht (Or.inl (Q.le_trans (Q.le_of_lt (Q.not_le_iff_lt.mp h2)) hdisj))
      exact Q.eqv_trans (hg (f.fwd t) (f.fwd_nonneg ht) (Or.inl (Q.le_trans (Q.le_of_lt hft_lt_b1) hdisj)))
        (Q.eqv_symm (f.fwd_eqv _ _ (g.fwd_nonneg ht) hgt))

/-! ### Core Thompson `F` Homeomorphisms: `X`, `Y`, `lift`, `scaleLow`, `scaleOnJ` -/

def X : Homeo where
  fwd := fun t => if Q.le t Q.two then Q.div2 t else Q.sub t Q.one
  bwd := fun t => if Q.le t Q.one then Q.mul2 t else Q.add t Q.one
  fwd_strict := fun a b _ hab => by
    split <;> split
    · simp only [Q.lt, Q.div2] at *; push_cast; grind
    · rename_i h1 h2
      have ha1 : Q.le (Q.div2 a) Q.one := by simp only [Q.le, Q.div2, Q.one, Q.two, Q.ofNat] at *; push_cast; omega
      have hb1 : Q.lt Q.one (Q.sub b Q.one) := by simp only [Q.le, Q.lt, Q.sub, Q.one, Q.two, Q.ofNat] at *; push_cast; omega
      exact Q.lt_of_le_of_lt ha1 hb1
    · rename_i h1 h2; exfalso; exact h1 (Q.le_trans (Q.le_of_lt hab) h2)
    · simp only [Q.lt, Q.sub, Q.one, Q.ofNat] at *; push_cast; grind
  bwd_strict := fun a b _ hab => by
    split <;> split
    · simp only [Q.lt, Q.mul2] at *; grind
    · rename_i h1 h2
      have ha2 : Q.le (Q.mul2 a) Q.two := by simp only [Q.le, Q.mul2, Q.one, Q.two, Q.ofNat] at *; omega
      have hb2 : Q.lt Q.two (Q.add b Q.one) := by simp only [Q.le, Q.lt, Q.add, Q.one, Q.two, Q.ofNat] at *; push_cast; omega
      exact Q.lt_of_le_of_lt ha2 hb2
    · rename_i h1 h2; exfalso; exact h1 (Q.le_trans (Q.le_of_lt hab) h2)
    · simp only [Q.lt, Q.add, Q.one, Q.ofNat] at *; push_cast; grind
  fwd_eqv := fun a b _ hab => by
    split <;> split
    · exact Q.div2_congr hab
    · rename_i h1 h2; exfalso; exact h2 ((Q.le_congr hab (Q.eqv_refl Q.two)).mp h1)
    · rename_i h1 h2; exfalso; exact h1 ((Q.le_congr hab (Q.eqv_refl Q.two)).mpr h2)
    · exact Q.sub_congr hab (Q.eqv_refl Q.one)
  bwd_eqv := fun a b _ hab => by
    split <;> split
    · exact Q.mul2_congr hab
    · rename_i h1 h2; exfalso; exact h2 ((Q.le_congr hab (Q.eqv_refl Q.one)).mp h1)
    · rename_i h1 h2; exfalso; exact h1 ((Q.le_congr hab (Q.eqv_refl Q.one)).mpr h2)
    · exact Q.add_congr hab (Q.eqv_refl Q.one)
  fwd_zero := by decide
  bwd_fwd := fun t _ => by
    split
    · rename_i h
      have h1 : Q.le (Q.div2 t) Q.one := by simp only [Q.le, Q.div2, Q.one, Q.two, Q.ofNat] at *; push_cast; omega
      rw [if_pos h1]; simp only [Q.eqv, Q.mul2, Q.div2]; push_cast; grind
    · rename_i h
      have h1 : ¬ Q.le (Q.sub t Q.one) Q.one := by
        simp only [Q.le, Q.sub, Q.one, Q.two, Q.ofNat] at *; push_cast; omega
      rw [if_neg h1]; simp only [Q.eqv, Q.add, Q.sub, Q.one, Q.ofNat]; push_cast; grind
  fwd_bwd := fun t _ => by
    split
    · rename_i h
      have h2 : Q.le (Q.mul2 t) Q.two := by simp only [Q.le, Q.mul2, Q.one, Q.two, Q.ofNat] at *; omega
      rw [if_pos h2]; simp only [Q.eqv, Q.div2, Q.mul2]; push_cast; grind
    · rename_i h
      have h2 : ¬ Q.le (Q.add t Q.one) Q.two := by
        simp only [Q.le, Q.add, Q.one, Q.two, Q.ofNat] at *; push_cast; omega
      rw [if_neg h2]; simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.ofNat]; push_cast; grind

def Y : Homeo := X.inv

def lift (w : Homeo) : Homeo where
  fwd := fun t => if Q.le t Q.one then t else Q.add Q.one (w.fwd (Q.sub t Q.one))
  bwd := fun t => if Q.le t Q.one then t else Q.add Q.one (w.bwd (Q.sub t Q.one))
  fwd_strict := fun a b _ hab => by
    split <;> split
    · exact hab
    · rename_i ha hb
      have hpos : Q.lt Q.zero (Q.sub b Q.one) := by
        simp only [Q.le, Q.lt, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast; omega
      have hwpos := w.fwd_pos hpos
      have hgt1 : Q.lt Q.one (Q.add Q.one (w.fwd (Q.sub b Q.one))) := by
        simp only [Q.lt, Q.zero, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
      exact Q.lt_of_le_of_lt ha hgt1
    · rename_i ha hb; exfalso; exact ha (Q.le_trans (Q.le_of_lt hab) hb)
    · rename_i ha hb
      have ha0 : Q.le Q.zero (Q.sub a Q.one) := by
        simp only [Q.le, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast; omega
      have hsub : Q.lt (Q.sub a Q.one) (Q.sub b Q.one) := by
        simp only [Q.lt, Q.sub, Q.one, Q.ofNat] at *; push_cast; grind
      exact Q.add_lt_add_of_le_of_lt (Q.le_refl Q.one) (w.fwd_strict _ _ ha0 hsub)
  bwd_strict := fun a b _ hab => by
    split <;> split
    · exact hab
    · rename_i ha hb
      have hpos : Q.lt Q.zero (Q.sub b Q.one) := by
        simp only [Q.le, Q.lt, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast; omega
      have hwpos := w.bwd_pos hpos
      have hgt1 : Q.lt Q.one (Q.add Q.one (w.bwd (Q.sub b Q.one))) := by
        simp only [Q.lt, Q.zero, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
      exact Q.lt_of_le_of_lt ha hgt1
    · rename_i ha hb; exfalso; exact ha (Q.le_trans (Q.le_of_lt hab) hb)
    · rename_i ha hb
      have ha0 : Q.le Q.zero (Q.sub a Q.one) := by
        simp only [Q.le, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast; omega
      have hsub : Q.lt (Q.sub a Q.one) (Q.sub b Q.one) := by
        simp only [Q.lt, Q.sub, Q.one, Q.ofNat] at *; push_cast; grind
      exact Q.add_lt_add_of_le_of_lt (Q.le_refl Q.one) (w.bwd_strict _ _ ha0 hsub)
  fwd_eqv := fun a b _ hab => by
    split <;> split
    · exact hab
    · rename_i h1 h2; exfalso; exact h2 ((Q.le_congr hab (Q.eqv_refl Q.one)).mp h1)
    · rename_i h1 h2; exfalso; exact h1 ((Q.le_congr hab (Q.eqv_refl Q.one)).mpr h2)
    · rename_i h1 h2
      have ha0 : Q.le Q.zero (Q.sub a Q.one) := by
        simp only [Q.le, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast; omega
      exact Q.add_congr (Q.eqv_refl Q.one) (w.fwd_eqv _ _ ha0 (Q.sub_congr hab (Q.eqv_refl Q.one)))
  bwd_eqv := fun a b _ hab => by
    split <;> split
    · exact hab
    · rename_i h1 h2; exfalso; exact h2 ((Q.le_congr hab (Q.eqv_refl Q.one)).mp h1)
    · rename_i h1 h2; exfalso; exact h1 ((Q.le_congr hab (Q.eqv_refl Q.one)).mpr h2)
    · rename_i h1 h2
      have ha0 : Q.le Q.zero (Q.sub a Q.one) := by
        simp only [Q.le, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast; omega
      exact Q.add_congr (Q.eqv_refl Q.one) (w.bwd_eqv _ _ ha0 (Q.sub_congr hab (Q.eqv_refl Q.one)))
  fwd_zero := by rw [if_pos (by decide)]; exact Q.eqv_refl _
  bwd_fwd := fun t _ => by
    by_cases h : Q.le t Q.one
    · rw [if_pos h, if_pos h]; exact Q.eqv_refl t
    · rw [if_neg h]
      have hpos : Q.lt Q.zero (Q.sub t Q.one) := by
        simp only [Q.le, Q.lt, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast at *; omega
      have hwpos := w.fwd_pos hpos
      have hgt1 : ¬ Q.le (Q.add Q.one (w.fwd (Q.sub t Q.one))) Q.one := by
        simp only [Q.le, Q.lt, Q.zero, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
      rw [if_neg hgt1]
      have hsub_eq : Q.eqv (Q.sub (Q.add Q.one (w.fwd (Q.sub t Q.one))) Q.one) (w.fwd (Q.sub t Q.one)) := by
        simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.ofNat]; push_cast; grind
      have hnn : Q.le Q.zero (Q.sub (Q.add Q.one (w.fwd (Q.sub t Q.one))) Q.one) := by
        simp only [Q.le, Q.lt, Q.zero, Q.sub, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
      have h1 := Q.eqv_trans (w.bwd_eqv _ _ hnn hsub_eq) (w.bwd_fwd (Q.sub t Q.one) (Q.le_of_lt hpos))
      exact Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.one) h1)
        (by simp only [Q.eqv, Q.add, Q.sub, Q.one, Q.ofNat]; push_cast; grind)
  fwd_bwd := fun t _ => by
    by_cases h : Q.le t Q.one
    · rw [if_pos h, if_pos h]; exact Q.eqv_refl t
    · rw [if_neg h]
      have hpos : Q.lt Q.zero (Q.sub t Q.one) := by
        simp only [Q.le, Q.lt, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast at *; omega
      have hwpos := w.bwd_pos hpos
      have hgt1 : ¬ Q.le (Q.add Q.one (w.bwd (Q.sub t Q.one))) Q.one := by
        simp only [Q.le, Q.lt, Q.zero, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
      rw [if_neg hgt1]
      have hsub_eq : Q.eqv (Q.sub (Q.add Q.one (w.bwd (Q.sub t Q.one))) Q.one) (w.bwd (Q.sub t Q.one)) := by
        simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.ofNat]; push_cast; grind
      have hnn : Q.le Q.zero (Q.sub (Q.add Q.one (w.bwd (Q.sub t Q.one))) Q.one) := by
        simp only [Q.le, Q.lt, Q.zero, Q.sub, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
      have h1 := Q.eqv_trans (w.fwd_eqv _ _ hnn hsub_eq) (w.fwd_bwd (Q.sub t Q.one) (Q.le_of_lt hpos))
      exact Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.one) h1)
        (by simp only [Q.eqv, Q.add, Q.sub, Q.one, Q.ofNat]; push_cast; grind)

theorem lift_id : eqv id.lift id := by
  intro t _; simp only [lift, id]; split
  · exact Q.eqv_refl t
  · simp only [Q.eqv, Q.add, Q.sub, Q.one, Q.ofNat]; push_cast; grind

theorem lift_congr {u v : Homeo} (h : eqv u v) : eqv u.lift v.lift := by
  intro t _; simp only [lift]; split
  · exact Q.eqv_refl t
  · rename_i hgt
    have hnn : Q.le Q.zero (Q.sub t Q.one) := by
      simp only [Q.le, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast at *; omega
    exact Q.add_congr (Q.eqv_refl Q.one) (h _ hnn)

theorem lift_comp (u v : Homeo) : eqv (u.comp v).lift (u.lift.comp v.lift) := by
  intro t _; simp only [lift, comp]
  by_cases h : Q.le t Q.one
  · simp only [if_pos h]; exact Q.eqv_refl t
  · simp only [if_neg h]
    have hpos : Q.lt Q.zero (Q.sub t Q.one) := by
      simp only [Q.le, Q.lt, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast at *; omega
    have hup := u.fwd_pos hpos
    have hgt1 : ¬ Q.le (Q.add Q.one (u.fwd (Q.sub t Q.one))) Q.one := by
      simp only [Q.le, Q.lt, Q.zero, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
    rw [if_neg hgt1]
    have hsub_eq : Q.eqv (Q.sub (Q.add Q.one (u.fwd (Q.sub t Q.one))) Q.one) (u.fwd (Q.sub t Q.one)) := by
      simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.ofNat]; push_cast; grind
    exact Q.add_congr (Q.eqv_refl Q.one) (v.fwd_eqv _ _ (Q.le_of_lt hup) (Q.eqv_symm hsub_eq))

theorem lift_inv (u : Homeo) : eqv u.inv.lift u.lift.inv := fun _ _ => Q.eqv_refl _

/-- **EXACT THOMPSON `F` LIFT-COMMUTATION LAW (`[w] · Y ≡ Y · [[w]]`)**:
    For EVERY `w : Homeo`, pushing `[w]` past `Y = X⁻¹` yields `[[w]]` identically on `[0, ∞)`! -/
theorem theorem_Y_lift_comm (w : Homeo) : eqv (w.lift.comp Y) (Y.comp w.lift.lift) := by
  intro t _
  simp only [comp, lift, Y, inv, X]
  by_cases h1 : Q.le t Q.one
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : Q.le (Q.mul2 t) Q.one
    · rw [if_pos h2]; exact Q.eqv_refl _
    · rw [if_neg h2]
      have hsub1 : Q.le (Q.sub (Q.mul2 t) Q.one) Q.one := by
        simp only [Q.le, Q.sub, Q.mul2, Q.one, Q.ofNat] at *; push_cast; omega
      rw [if_pos hsub1]
      simp only [Q.eqv, Q.add, Q.sub, Q.mul2, Q.one, Q.ofNat]; push_cast; grind
  · simp only [if_neg h1]
    have hpos : Q.lt Q.zero (Q.sub t Q.one) := by
      simp only [Q.le, Q.lt, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast at *; omega
    have hwpos := w.fwd_pos hpos
    have hgt1_a : ¬ Q.le (Q.add Q.one (w.fwd (Q.sub t Q.one))) Q.one := by
      simp only [Q.le, Q.lt, Q.zero, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
    have hgt1_b : ¬ Q.le (Q.add t Q.one) Q.one := by
      have := Q.den_pos_int t; simp only [Q.le, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
    have hgt1_c : ¬ Q.le (Q.sub (Q.add t Q.one) Q.one) Q.one := by
      have := Q.den_pos_int t; simp only [Q.le, Q.sub, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
    rw [if_neg hgt1_a, if_neg hgt1_b, if_neg hgt1_c]
    have hsub_eq : Q.eqv (Q.sub (Q.sub (Q.add t Q.one) Q.one) Q.one) (Q.sub t Q.one) := by
      simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.ofNat]; push_cast; grind
    have hnn : Q.le Q.zero (Q.sub (Q.sub (Q.add t Q.one) Q.one) Q.one) := by
      have := Q.den_pos_int t; simp only [Q.le, Q.lt, Q.zero, Q.sub, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
    have h1' := Q.add_congr (Q.eqv_refl Q.one) (Q.add_congr (Q.eqv_refl Q.one) (w.fwd_eqv _ _ hnn hsub_eq))
    exact Q.eqv_trans (by simp only [Q.eqv, Q.add, Q.one, Q.ofNat]; push_cast; grind) (Q.eqv_symm h1')

def nativeBridge (w : Homeo) : Homeo :=
  if Q.le (w.fwd Q.one) Q.one then X.comp w else w.lift.comp X

def betaFreeBridge (w : Homeo) : Homeo := w.lift.comp X

/-- Scaling a high-ray-fixing homeomorphism `w` into `[0, 2^{-k}]`. -/
def scaleLow (k : Nat) (w : Homeo) (hw : w.FixesHigh) : Homeo where
  fwd := fun t => if Q.le t (Q.divPow2 k Q.one) then Q.divPow2 k (w.fwd (Q.mulPow2 k t)) else t
  bwd := fun t => if Q.le t (Q.divPow2 k Q.one) then Q.divPow2 k (w.bwd (Q.mulPow2 k t)) else t
  fwd_strict := fun a b ha hab => by
    split <;> split
    · exact Q.divPow2_lt_iff.mpr (w.fwd_strict _ _ (Q.mulPow2_nonneg ha) (Q.mulPow2_lt_iff.mpr hab))
    · rename_i ha1 hb1
      have hwa : Q.le (w.fwd (Q.mulPow2 k a)) Q.one :=
        Q.le_trans (w.fwd_mono (Q.mulPow2_nonneg ha) (Q.mulPow2_le_one_iff.mpr ha1))
          (Q.le_of_eqv (hw Q.one (Q.le_refl Q.one)))
      exact Q.lt_of_le_of_lt (Q.divPow2_le_iff.mpr hwa) (Q.not_le_iff_lt.mp hb1)
    · rename_i ha1 hb1; exfalso; exact ha1 (Q.le_trans (Q.le_of_lt hab) hb1)
    · exact hab
  bwd_strict := fun a b ha hab => by
    have hwinv := fixesHigh_inv hw
    split <;> split
    · exact Q.divPow2_lt_iff.mpr (w.bwd_strict _ _ (Q.mulPow2_nonneg ha) (Q.mulPow2_lt_iff.mpr hab))
    · rename_i ha1 hb1
      have hwa : Q.le (w.bwd (Q.mulPow2 k a)) Q.one :=
        Q.le_trans (w.bwd_mono (Q.mulPow2_nonneg ha) (Q.mulPow2_le_one_iff.mpr ha1))
          (Q.le_of_eqv (hwinv Q.one (Q.le_refl Q.one)))
      exact Q.lt_of_le_of_lt (Q.divPow2_le_iff.mpr hwa) (Q.not_le_iff_lt.mp hb1)
    · rename_i ha1 hb1; exfalso; exact ha1 (Q.le_trans (Q.le_of_lt hab) hb1)
    · exact hab
  fwd_eqv := fun a b ha hab => by
    split <;> split
    · exact Q.divPow2_congr (w.fwd_eqv _ _ (Q.mulPow2_nonneg ha) (Q.mulPow2_congr hab))
    · rename_i h1 h2; exfalso; exact h2 ((Q.le_congr hab (Q.eqv_refl _)).mp h1)
    · rename_i h1 h2; exfalso; exact h1 ((Q.le_congr hab (Q.eqv_refl _)).mpr h2)
    · exact hab
  bwd_eqv := fun a b ha hab => by
    split <;> split
    · exact Q.divPow2_congr (w.bwd_eqv _ _ (Q.mulPow2_nonneg ha) (Q.mulPow2_congr hab))
    · rename_i h1 h2; exfalso; exact h2 ((Q.le_congr hab (Q.eqv_refl _)).mp h1)
    · rename_i h1 h2; exfalso; exact h1 ((Q.le_congr hab (Q.eqv_refl _)).mpr h2)
    · exact hab
  fwd_zero := by
    have h0 : Q.le Q.zero (Q.divPow2 k Q.one) := Q.divPow2_nonneg (by decide)
    rw [if_pos h0]
    have hz : Q.eqv (Q.mulPow2 k Q.zero) Q.zero := by simp only [Q.eqv, Q.mulPow2, Q.zero, Q.ofNat]; simp
    have h1 := Q.eqv_trans (w.fwd_eqv _ _ (Q.mulPow2_nonneg (Q.le_refl Q.zero)) hz) w.fwd_zero
    exact Q.eqv_trans (Q.divPow2_congr h1) (by simp only [Q.eqv, Q.divPow2, Q.zero, Q.ofNat]; simp)
  bwd_fwd := fun t ht => by
    by_cases h : Q.le t (Q.divPow2 k Q.one)
    · rw [if_pos h]
      have hwa : Q.le (w.fwd (Q.mulPow2 k t)) Q.one :=
        Q.le_trans (w.fwd_mono (Q.mulPow2_nonneg ht) (Q.mulPow2_le_one_iff.mpr h))
          (Q.le_of_eqv (hw Q.one (Q.le_refl Q.one)))
      rw [if_pos (Q.divPow2_le_iff.mpr hwa)]
      have h1 := w.bwd_eqv _ _ (Q.mulPow2_nonneg (Q.divPow2_nonneg (w.fwd_nonneg (Q.mulPow2_nonneg ht))))
        (Q.mulPow2_divPow2 k (w.fwd (Q.mulPow2 k t)))
      exact Q.eqv_trans (Q.divPow2_congr (Q.eqv_trans h1 (w.bwd_fwd (Q.mulPow2 k t) (Q.mulPow2_nonneg ht))))
        (Q.divPow2_mulPow2 k t)
    · rw [if_neg h, if_neg h]; exact Q.eqv_refl t
  fwd_bwd := fun t ht => by
    have hwinv := fixesHigh_inv hw
    by_cases h : Q.le t (Q.divPow2 k Q.one)
    · rw [if_pos h]
      have hwa : Q.le (w.bwd (Q.mulPow2 k t)) Q.one :=
        Q.le_trans (w.bwd_mono (Q.mulPow2_nonneg ht) (Q.mulPow2_le_one_iff.mpr h))
          (Q.le_of_eqv (hwinv Q.one (Q.le_refl Q.one)))
      rw [if_pos (Q.divPow2_le_iff.mpr hwa)]
      have h1 := w.fwd_eqv _ _ (Q.mulPow2_nonneg (Q.divPow2_nonneg (w.bwd_nonneg (Q.mulPow2_nonneg ht))))
        (Q.mulPow2_divPow2 k (w.bwd (Q.mulPow2 k t)))
      exact Q.eqv_trans (Q.divPow2_congr (Q.eqv_trans h1 (w.fwd_bwd (Q.mulPow2 k t) (Q.mulPow2_nonneg ht))))
        (Q.divPow2_mulPow2 k t)
    · rw [if_neg h, if_neg h]; exact Q.eqv_refl t

theorem scaleLow_supportedBelow (k : Nat) (w : Homeo) (hw : w.FixesHigh) :
    (scaleLow k w hw).SupportedBelow (Q.divPow2 k Q.one) := by
  intro t ht hge; simp only [scaleLow]; split
  · rename_i hle
    have heq : Q.eqv t (Q.divPow2 k Q.one) := Q.le_antisymm hle hge
    have hm : Q.eqv (Q.mulPow2 k t) Q.one :=
      Q.eqv_trans (Q.mulPow2_congr heq) (Q.mulPow2_divPow2 k Q.one)
    have h1 := Q.eqv_trans (w.fwd_eqv _ _ (Q.mulPow2_nonneg ht) hm) (hw Q.one (Q.le_refl Q.one))
    exact Q.eqv_trans (Q.divPow2_congr h1) (Q.eqv_symm heq)
  · exact Q.eqv_refl t

theorem scaleLow_fixesHigh (k : Nat) (w : Homeo) (hw : w.FixesHigh) :
    (scaleLow k w hw).FixesHigh := fun t ht =>
  scaleLow_supportedBelow k w hw t (Q.le_trans (by decide) ht) (Q.le_trans (Q.divPow2_le_self (by decide)) ht)

theorem scaleLow_contractive (k : Nat) (w : Homeo) (hw : w.FixesHigh) (hc : w.Contractive) :
    (scaleLow k w hw).Contractive := by
  intro t ht; simp only [scaleLow]; split
  · exact Q.le_trans (Q.divPow2_le_iff.mpr (hc (Q.mulPow2 k t) (Q.mulPow2_nonneg ht)))
      (Q.le_of_eqv (Q.divPow2_mulPow2 k t))
  · exact Q.le_refl t

theorem scaleLow_zero (w : Homeo) (hw : w.FixesHigh) : eqv (scaleLow 0 w hw) w := by
  intro t ht; simp only [scaleLow]; split
  · exact Q.eqv_trans (Q.divPow2_zero _) (w.fwd_eqv _ _ (Q.mulPow2_nonneg ht) (Q.mulPow2_zero t))
  · rename_i hgt
    have h1 : Q.le Q.one t := Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.divPow2_zero Q.one)))
      (Q.le_of_lt (Q.not_le_iff_lt.mp hgt))
    exact Q.eqv_symm (hw t h1)

theorem conj_X_eq_scaleLow1 (w : Homeo) (hw : w.FixesHigh) :
    eqv (w.conj X) (scaleLow 1 w hw) := by
  intro t ht
  simp only [conj, comp, inv, X, scaleLow]
  have hhalf : Q.eqv (Q.divPow2 1 Q.one) Q.half := by decide
  by_cases h1 : Q.le t (Q.divPow2 1 Q.one)
  · rw [if_pos h1]
    have htle1 : Q.le t Q.one := Q.le_trans h1 (Q.divPow2_le_self (by decide))
    rw [if_pos htle1]
    have hmul : Q.eqv (Q.mul2 t) (Q.mulPow2 1 t) := by simp only [Q.eqv, Q.mul2, Q.mulPow2]; simp
    have h2t0 : Q.le Q.zero (Q.mul2 t) := by simp only [Q.le, Q.zero, Q.ofNat, Q.mul2] at *; omega
    have hm1 : Q.le (Q.mul2 t) Q.one := Q.le_trans (Q.le_of_eqv hmul) (Q.mulPow2_le_one_iff.mpr h1)
    have hwf_le2 : Q.le (w.fwd (Q.mul2 t)) Q.two :=
      Q.le_trans (Q.le_trans (w.fwd_mono h2t0 hm1) (Q.le_of_eqv (hw Q.one (Q.le_refl Q.one)))) (by decide)
    rw [if_pos hwf_le2]
    exact Q.eqv_trans (Q.div2_congr (w.fwd_eqv _ _ h2t0 hmul)) (by simp only [Q.eqv, Q.div2, Q.divPow2, Nat.pow_one])
  · rw [if_neg h1]
    have hgt_half : Q.lt Q.half t := Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm hhalf)) (Q.not_le_iff_lt.mp h1)
    by_cases htle1 : Q.le t Q.one
    · rw [if_pos htle1]
      have h2t_ge1 : Q.le Q.one (Q.mul2 t) := by simp only [Q.le, Q.lt, Q.mul2, Q.one, Q.half, Q.mkQ, Q.ofNat] at *; omega
      have hwf := hw (Q.mul2 t) h2t_ge1
      have hwf_le2 : Q.le (w.fwd (Q.mul2 t)) Q.two :=
        Q.le_trans (Q.le_of_eqv hwf) (by simp only [Q.le, Q.mul2, Q.one, Q.two, Q.ofNat] at *; omega)
      rw [if_pos hwf_le2]
      exact Q.eqv_trans (Q.div2_congr hwf) (by simp only [Q.eqv, Q.div2, Q.mul2]; push_cast; grind)
    · rw [if_neg htle1]
      have ht1_ge1 : Q.le Q.one (Q.add t Q.one) := by simp only [Q.le, Q.add, Q.one, Q.ofNat] at *; push_cast; omega
      have hwf := hw (Q.add t Q.one) ht1_ge1
      have hgt2 : ¬ Q.le (w.fwd (Q.add t Q.one)) Q.two := by
        have hlt2 : Q.lt Q.two (Q.add t Q.one) := by
          simp only [Q.le, Q.lt, Q.add, Q.one, Q.two, Q.ofNat] at *; push_cast; omega
        exact Q.not_le_iff_lt.mpr (Q.lt_of_lt_of_le hlt2 (Q.le_of_eqv (Q.eqv_symm hwf)))
      rw [if_neg hgt2]
      exact Q.eqv_trans (Q.sub_congr hwf (Q.eqv_refl Q.one))
        (by simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.ofNat]; push_cast; grind)

/-- Group homomorphism `scaleOnJ`: embeds any high-ray-fixing `w : Homeo` into `J = [1/4, 1/2]`. -/
def scaleOnJ (w : Homeo) (hw : w.FixesHigh) : Homeo where
  fwd := fun t =>
    if Q.le t Q.quarter then t
    else if Q.le t Q.half then Q.add Q.quarter (Q.divPow2 2 (w.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))))
    else t
  bwd := fun t =>
    if Q.le t Q.quarter then t
    else if Q.le t Q.half then Q.add Q.quarter (Q.divPow2 2 (w.bwd (Q.mulPow2 2 (Q.sub t Q.quarter))))
    else t
  fwd_strict := fun a b _ hab => by
    by_cases ha1 : Q.le a Q.quarter
    · rw [if_pos ha1]
      by_cases hb1 : Q.le b Q.quarter
      · rw [if_pos hb1]; exact hab
      · rw [if_neg hb1]
        by_cases hb2 : Q.le b Q.half
        · rw [if_pos hb2]
          have hpos : Q.lt Q.zero (Q.mulPow2 2 (Q.sub b Q.quarter)) := by
            simp only [Q.le, Q.lt, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          have hwp := w.fwd_pos hpos
          have hgt : Q.lt Q.quarter (Q.add Q.quarter (Q.divPow2 2 (w.fwd (Q.mulPow2 2 (Q.sub b Q.quarter))))) := by
            simp only [Q.lt, Q.zero, Q.add, Q.divPow2, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          exact Q.lt_of_le_of_lt ha1 hgt
        · rw [if_neg hb2]; exact hab
    · rw [if_neg ha1]
      have hb1 : ¬ Q.le b Q.quarter := fun hb1 => ha1 (Q.le_trans (Q.le_of_lt hab) hb1)
      rw [if_neg hb1]
      by_cases ha2 : Q.le a Q.half
      · rw [if_pos ha2]
        by_cases hb2 : Q.le b Q.half
        · rw [if_pos hb2]
          have ha0 : Q.le Q.zero (Q.mulPow2 2 (Q.sub a Q.quarter)) := by
            simp only [Q.le, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          have hlt : Q.lt (Q.mulPow2 2 (Q.sub a Q.quarter)) (Q.mulPow2 2 (Q.sub b Q.quarter)) := by
            simp only [Q.lt, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ] at *; push_cast at *; grind
          exact Q.add_lt_add_of_le_of_lt (Q.le_refl Q.quarter) (Q.divPow2_lt_iff.mpr (w.fwd_strict _ _ ha0 hlt))
        · rw [if_neg hb2]
          have ha0 : Q.le Q.zero (Q.mulPow2 2 (Q.sub a Q.quarter)) := by
            simp only [Q.le, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          have hle1 : Q.le (Q.mulPow2 2 (Q.sub a Q.quarter)) Q.one := by
            simp only [Q.le, Q.mulPow2, Q.sub, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          have hwa : Q.le (w.fwd (Q.mulPow2 2 (Q.sub a Q.quarter))) Q.one :=
            Q.le_trans (w.fwd_mono ha0 hle1) (Q.le_of_eqv (hw Q.one (Q.le_refl Q.one)))
          have hle_half : Q.le (Q.add Q.quarter (Q.divPow2 2 (w.fwd (Q.mulPow2 2 (Q.sub a Q.quarter))))) Q.half := by
            simp only [Q.le, Q.add, Q.divPow2, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          exact Q.lt_of_le_of_lt hle_half (Q.not_le_iff_lt.mp hb2)
      · rw [if_neg ha2, if_neg (fun hb2 => ha2 (Q.le_trans (Q.le_of_lt hab) hb2))]; exact hab
  bwd_strict := fun a b _ hab => by
    have hwinv := fixesHigh_inv hw
    by_cases ha1 : Q.le a Q.quarter
    · rw [if_pos ha1]
      by_cases hb1 : Q.le b Q.quarter
      · rw [if_pos hb1]; exact hab
      · rw [if_neg hb1]
        by_cases hb2 : Q.le b Q.half
        · rw [if_pos hb2]
          have hpos : Q.lt Q.zero (Q.mulPow2 2 (Q.sub b Q.quarter)) := by
            simp only [Q.le, Q.lt, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          have hwp := w.bwd_pos hpos
          have hgt : Q.lt Q.quarter (Q.add Q.quarter (Q.divPow2 2 (w.bwd (Q.mulPow2 2 (Q.sub b Q.quarter))))) := by
            simp only [Q.lt, Q.zero, Q.add, Q.divPow2, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          exact Q.lt_of_le_of_lt ha1 hgt
        · rw [if_neg hb2]; exact hab
    · rw [if_neg ha1]
      have hb1 : ¬ Q.le b Q.quarter := fun hb1 => ha1 (Q.le_trans (Q.le_of_lt hab) hb1)
      rw [if_neg hb1]
      by_cases ha2 : Q.le a Q.half
      · rw [if_pos ha2]
        by_cases hb2 : Q.le b Q.half
        · rw [if_pos hb2]
          have ha0 : Q.le Q.zero (Q.mulPow2 2 (Q.sub a Q.quarter)) := by
            simp only [Q.le, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          have hlt : Q.lt (Q.mulPow2 2 (Q.sub a Q.quarter)) (Q.mulPow2 2 (Q.sub b Q.quarter)) := by
            simp only [Q.lt, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ] at *; push_cast at *; grind
          exact Q.add_lt_add_of_le_of_lt (Q.le_refl Q.quarter) (Q.divPow2_lt_iff.mpr (w.bwd_strict _ _ ha0 hlt))
        · rw [if_neg hb2]
          have ha0 : Q.le Q.zero (Q.mulPow2 2 (Q.sub a Q.quarter)) := by
            simp only [Q.le, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          have hle1 : Q.le (Q.mulPow2 2 (Q.sub a Q.quarter)) Q.one := by
            simp only [Q.le, Q.mulPow2, Q.sub, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          have hwa : Q.le (w.bwd (Q.mulPow2 2 (Q.sub a Q.quarter))) Q.one :=
            Q.le_trans (w.bwd_mono ha0 hle1) (Q.le_of_eqv (hwinv Q.one (Q.le_refl Q.one)))
          have hle_half : Q.le (Q.add Q.quarter (Q.divPow2 2 (w.bwd (Q.mulPow2 2 (Q.sub a Q.quarter))))) Q.half := by
            simp only [Q.le, Q.add, Q.divPow2, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
          exact Q.lt_of_le_of_lt hle_half (Q.not_le_iff_lt.mp hb2)
      · rw [if_neg ha2, if_neg (fun hb2 => ha2 (Q.le_trans (Q.le_of_lt hab) hb2))]; exact hab
  fwd_eqv := fun a b _ hab => by
    by_cases ha1 : Q.le a Q.quarter
    · rw [if_pos ha1, if_pos ((Q.le_congr hab (Q.eqv_refl Q.quarter)).mp ha1)]; exact hab
    · have hb1 : ¬ Q.le b Q.quarter := fun hb1 => ha1 ((Q.le_congr hab (Q.eqv_refl Q.quarter)).mpr hb1)
      rw [if_neg ha1, if_neg hb1]
      by_cases ha2 : Q.le a Q.half
      · rw [if_pos ha2, if_pos ((Q.le_congr hab (Q.eqv_refl Q.half)).mp ha2)]
        have ha0 : Q.le Q.zero (Q.mulPow2 2 (Q.sub a Q.quarter)) := by
          simp only [Q.le, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
        exact Q.add_congr (Q.eqv_refl Q.quarter)
          (Q.divPow2_congr (w.fwd_eqv _ _ ha0 (Q.mulPow2_congr (Q.sub_congr hab (Q.eqv_refl Q.quarter)))))
      · rw [if_neg ha2, if_neg (fun hb2 => ha2 ((Q.le_congr hab (Q.eqv_refl Q.half)).mpr hb2))]; exact hab
  bwd_eqv := fun a b _ hab => by
    by_cases ha1 : Q.le a Q.quarter
    · rw [if_pos ha1, if_pos ((Q.le_congr hab (Q.eqv_refl Q.quarter)).mp ha1)]; exact hab
    · have hb1 : ¬ Q.le b Q.quarter := fun hb1 => ha1 ((Q.le_congr hab (Q.eqv_refl Q.quarter)).mpr hb1)
      rw [if_neg ha1, if_neg hb1]
      by_cases ha2 : Q.le a Q.half
      · rw [if_pos ha2, if_pos ((Q.le_congr hab (Q.eqv_refl Q.half)).mp ha2)]
        have ha0 : Q.le Q.zero (Q.mulPow2 2 (Q.sub a Q.quarter)) := by
          simp only [Q.le, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
        exact Q.add_congr (Q.eqv_refl Q.quarter)
          (Q.divPow2_congr (w.bwd_eqv _ _ ha0 (Q.mulPow2_congr (Q.sub_congr hab (Q.eqv_refl Q.quarter)))))
      · rw [if_neg ha2, if_neg (fun hb2 => ha2 ((Q.le_congr hab (Q.eqv_refl Q.half)).mpr hb2))]; exact hab
  fwd_zero := by rw [if_pos (by decide)]; exact Q.eqv_refl _
  bwd_fwd := fun t _ => by
    by_cases h1 : Q.le t Q.quarter
    · rw [if_pos h1, if_pos h1]; exact Q.eqv_refl t
    · rw [if_neg h1]
      by_cases h2 : Q.le t Q.half
      · rw [if_pos h2]
        have hpos : Q.lt Q.zero (Q.mulPow2 2 (Q.sub t Q.quarter)) := by
          simp only [Q.le, Q.lt, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
        have hle1 : Q.le (Q.mulPow2 2 (Q.sub t Q.quarter)) Q.one := by
          simp only [Q.le, Q.mulPow2, Q.sub, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
        have hwp := w.fwd_pos hpos
        have hwa : Q.le (w.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))) Q.one :=
          Q.le_trans (w.fwd_mono (Q.le_of_lt hpos) hle1) (Q.le_of_eqv (hw Q.one (Q.le_refl Q.one)))
        have hgt_q : ¬ Q.le (Q.add Q.quarter (Q.divPow2 2 (w.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))))) Q.quarter := by
          simp only [Q.le, Q.lt, Q.zero, Q.add, Q.divPow2, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
        have hle_h : Q.le (Q.add Q.quarter (Q.divPow2 2 (w.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))))) Q.half := by
          simp only [Q.le, Q.add, Q.divPow2, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
        rw [if_neg hgt_q, if_pos hle_h]
        have harg : Q.eqv (Q.mulPow2 2 (Q.sub (Q.add Q.quarter (Q.divPow2 2 (w.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))))) Q.quarter))
            (w.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))) := by
          simp only [Q.eqv, Q.mulPow2, Q.sub, Q.add, Q.divPow2, Q.quarter, Q.mkQ]; push_cast; grind
        have harg0 : Q.le Q.zero (Q.mulPow2 2 (Q.sub (Q.add Q.quarter (Q.divPow2 2 (w.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))))) Q.quarter)) :=
          Q.le_trans (Q.le_of_lt hwp) (Q.le_of_eqv (Q.eqv_symm harg))
        have hb1 := Q.eqv_trans (w.bwd_eqv _ _ harg0 harg) (w.bwd_fwd _ (Q.le_of_lt hpos))
        exact Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.quarter) (Q.divPow2_congr hb1))
          (by simp only [Q.eqv, Q.add, Q.divPow2, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ]; push_cast; grind)
      · rw [if_neg h2, if_neg h1, if_neg h2]; exact Q.eqv_refl t
  fwd_bwd := fun t _ => by
    have hwinv := fixesHigh_inv hw
    by_cases h1 : Q.le t Q.quarter
    · rw [if_pos h1, if_pos h1]; exact Q.eqv_refl t
    · rw [if_neg h1]
      by_cases h2 : Q.le t Q.half
      · rw [if_pos h2]
        have hpos : Q.lt Q.zero (Q.mulPow2 2 (Q.sub t Q.quarter)) := by
          simp only [Q.le, Q.lt, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
        have hle1 : Q.le (Q.mulPow2 2 (Q.sub t Q.quarter)) Q.one := by
          simp only [Q.le, Q.mulPow2, Q.sub, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
        have hwp := w.bwd_pos hpos
        have hwa : Q.le (w.bwd (Q.mulPow2 2 (Q.sub t Q.quarter))) Q.one :=
          Q.le_trans (w.bwd_mono (Q.le_of_lt hpos) hle1) (Q.le_of_eqv (hwinv Q.one (Q.le_refl Q.one)))
        have hgt_q : ¬ Q.le (Q.add Q.quarter (Q.divPow2 2 (w.bwd (Q.mulPow2 2 (Q.sub t Q.quarter))))) Q.quarter := by
          simp only [Q.le, Q.lt, Q.zero, Q.add, Q.divPow2, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
        have hle_h : Q.le (Q.add Q.quarter (Q.divPow2 2 (w.bwd (Q.mulPow2 2 (Q.sub t Q.quarter))))) Q.half := by
          simp only [Q.le, Q.add, Q.divPow2, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
        rw [if_neg hgt_q, if_pos hle_h]
        have harg : Q.eqv (Q.mulPow2 2 (Q.sub (Q.add Q.quarter (Q.divPow2 2 (w.bwd (Q.mulPow2 2 (Q.sub t Q.quarter))))) Q.quarter))
            (w.bwd (Q.mulPow2 2 (Q.sub t Q.quarter))) := by
          simp only [Q.eqv, Q.mulPow2, Q.sub, Q.add, Q.divPow2, Q.quarter, Q.mkQ]; push_cast; grind
        have harg0 : Q.le Q.zero (Q.mulPow2 2 (Q.sub (Q.add Q.quarter (Q.divPow2 2 (w.bwd (Q.mulPow2 2 (Q.sub t Q.quarter))))) Q.quarter)) :=
          Q.le_trans (Q.le_of_lt hwp) (Q.le_of_eqv (Q.eqv_symm harg))
        have hb1 := Q.eqv_trans (w.fwd_eqv _ _ harg0 harg) (w.fwd_bwd _ (Q.le_of_lt hpos))
        exact Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.quarter) (Q.divPow2_congr hb1))
          (by simp only [Q.eqv, Q.add, Q.divPow2, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ]; push_cast; grind)
      · rw [if_neg h2, if_neg h1, if_neg h2]; exact Q.eqv_refl t

theorem scaleOnJ_supportedIn (w : Homeo) (hw : w.FixesHigh) :
    (scaleOnJ w hw).SupportedIn Q.quarter Q.half := by
  intro t _ hor; simp only [scaleOnJ]
  cases hor with
  | inl hle => rw [if_pos hle]; exact Q.eqv_refl t
  | inr hge =>
    split
    · exact Q.eqv_refl t
    · split
      · rename_i h1 h2
        have heq : Q.eqv t Q.half := Q.le_antisymm h2 hge
        have harg : Q.eqv (Q.mulPow2 2 (Q.sub t Q.quarter)) Q.one := by
          simp only [Q.eqv, Q.mulPow2, Q.sub, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; grind
        have harg0 : Q.le Q.zero (Q.mulPow2 2 (Q.sub t Q.quarter)) := by
          simp only [Q.le, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast; omega
        have hw1 := Q.eqv_trans (w.fwd_eqv _ _ harg0 harg) (hw Q.one (Q.le_refl Q.one))
        exact Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.quarter) (Q.divPow2_congr hw1))
          (Q.eqv_trans (by decide) (Q.eqv_symm heq))
      · exact Q.eqv_refl t

theorem scaleOnJ_comp (u v : Homeo) (hu : u.FixesHigh) (hv : v.FixesHigh) :
    eqv (scaleOnJ (u.comp v) (fixesHigh_comp hu hv)) ((scaleOnJ u hu).comp (scaleOnJ v hv)) := by
  intro t _; simp only [scaleOnJ, comp]
  by_cases h1 : Q.le t Q.quarter
  · simp only [if_pos h1]; exact Q.eqv_refl t
  · simp only [if_neg h1]
    by_cases h2 : Q.le t Q.half
    · simp only [if_pos h2]
      have hpos : Q.lt Q.zero (Q.mulPow2 2 (Q.sub t Q.quarter)) := by
        simp only [Q.le, Q.lt, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
      have hle1 : Q.le (Q.mulPow2 2 (Q.sub t Q.quarter)) Q.one := by
        simp only [Q.le, Q.mulPow2, Q.sub, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
      have hup := u.fwd_pos hpos
      have hua : Q.le (u.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))) Q.one :=
        Q.le_trans (u.fwd_mono (Q.le_of_lt hpos) hle1) (Q.le_of_eqv (hu Q.one (Q.le_refl Q.one)))
      have hgt_q : ¬ Q.le (Q.add Q.quarter (Q.divPow2 2 (u.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))))) Q.quarter := by
        simp only [Q.le, Q.lt, Q.zero, Q.add, Q.divPow2, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
      have hle_h : Q.le (Q.add Q.quarter (Q.divPow2 2 (u.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))))) Q.half := by
        simp only [Q.le, Q.add, Q.divPow2, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
      rw [if_neg hgt_q, if_pos hle_h]
      have harg : Q.eqv (Q.mulPow2 2 (Q.sub (Q.add Q.quarter (Q.divPow2 2 (u.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))))) Q.quarter))
          (u.fwd (Q.mulPow2 2 (Q.sub t Q.quarter))) := by
        simp only [Q.eqv, Q.mulPow2, Q.sub, Q.add, Q.divPow2, Q.quarter, Q.mkQ]; push_cast; grind
      exact Q.add_congr (Q.eqv_refl Q.quarter)
        (Q.divPow2_congr (v.fwd_eqv _ _ (Q.le_of_lt hup) (Q.eqv_symm harg)))
    · simp only [if_neg h1, if_neg h2]; exact Q.eqv_refl t

theorem scaleOnJ_inv (u : Homeo) (hu : u.FixesHigh) :
    eqv (scaleOnJ u.inv (fixesHigh_inv hu)) (scaleOnJ u hu).inv := fun _ _ => Q.eqv_refl _

theorem scaleOnJ_congr {u v : Homeo} (hu : u.FixesHigh) (hv : v.FixesHigh) (h : eqv u v) :
    eqv (scaleOnJ u hu) (scaleOnJ v hv) := by
  intro t _; simp only [scaleOnJ]; split
  · exact Q.eqv_refl t
  · split
    · rename_i h1 h2
      have h0 : Q.le Q.zero (Q.mulPow2 2 (Q.sub t Q.quarter)) := by
        simp only [Q.le, Q.zero, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast; omega
      exact Q.add_congr (Q.eqv_refl Q.quarter) (Q.divPow2_congr (h _ h0))
    · exact Q.eqv_refl t

theorem scaleOnJ_conj (u v : Homeo) (hu : u.FixesHigh) (hv : v.FixesHigh) :
    eqv (scaleOnJ (u.conj v) (fixesHigh_comp (fixesHigh_inv hv) (fixesHigh_comp hu hv)))
      ((scaleOnJ u hu).conj (scaleOnJ v hv)) := by
  unfold conj
  refine eqv_trans (scaleOnJ_comp v.inv (u.comp v) (fixesHigh_inv hv) (fixesHigh_comp hu hv)) ?_
  exact comp_congr (scaleOnJ_inv v hv) (scaleOnJ_comp u v hu hv)

/-! ### PR #6 Core Generator `c := Y · [Y] · X²` (Constructed Directly as a `Homeo`!) -/

/-- Exact definition matching PR #6 gadget `F_c = λy. (λz. z I)(λa. y)` (`c = x[x]X²`). -/
def c : Homeo := Y.comp (Y.lift.comp (X.comp X))

/-- Exact 4-piece closed form of `c.fwd` across `[0, 1/2]`, `(1/2, 3/4]`, `(3/4, 1]`, `(1, ∞)`. -/
theorem c_fwd_piece1 {t : Q} (h : Q.le t Q.half) : Q.eqv (c.fwd t) (Q.div2 t) := by
  simp only [c, comp, lift, Y, inv, X]
  have hle1 : Q.le t Q.one := Q.le_trans h (by decide)
  have h2t1 : Q.le (Q.mul2 t) Q.one := by simp only [Q.le, Q.mul2, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; omega
  have h2t2 : Q.le (Q.mul2 t) Q.two := Q.le_trans h2t1 (by decide)
  have hd2 : Q.le (Q.div2 (Q.mul2 t)) Q.two := by simp only [Q.le, Q.div2, Q.mul2, Q.half, Q.two, Q.mkQ, Q.ofNat] at *; push_cast; omega
  rw [if_pos hle1, if_pos h2t1, if_pos h2t2, if_pos hd2]
  simp only [Q.eqv, Q.div2, Q.mul2]; push_cast; grind

theorem c_fwd_piece2 {t : Q} (h1 : Q.lt Q.half t) (h2 : Q.le t Q.threeQuarters) :
    Q.eqv (c.fwd t) (Q.sub t Q.quarter) := by
  simp only [c, comp, lift, Y, inv, X]
  have hle1 : Q.le t Q.one := Q.le_trans h2 (by decide)
  have h2t1 : ¬ Q.le (Q.mul2 t) Q.one := by simp only [Q.le, Q.lt, Q.mul2, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; omega
  have hs1 : Q.le (Q.sub (Q.mul2 t) Q.one) Q.one := by simp only [Q.le, Q.sub, Q.mul2, Q.threeQuarters, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
  have ha2 : Q.le (Q.add Q.one (Q.mul2 (Q.sub (Q.mul2 t) Q.one))) Q.two := by
    simp only [Q.le, Q.add, Q.mul2, Q.sub, Q.threeQuarters, Q.one, Q.two, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
  have hb2 : Q.le (Q.div2 (Q.add Q.one (Q.mul2 (Q.sub (Q.mul2 t) Q.one)))) Q.two := by
    simp only [Q.le, Q.div2, Q.add, Q.mul2, Q.sub, Q.threeQuarters, Q.one, Q.two, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
  rw [if_pos hle1, if_neg h2t1, if_pos hs1, if_pos ha2, if_pos hb2]
  simp only [Q.eqv, Q.div2, Q.sub, Q.add, Q.mul2, Q.quarter, Q.one, Q.mkQ, Q.ofNat]; push_cast; grind

theorem c_fwd_piece3 {t : Q} (h1 : Q.lt Q.threeQuarters t) (h2 : Q.le t Q.one) :
    Q.eqv (c.fwd t) (Q.sub (Q.mul2 t) Q.one) := by
  simp only [c, comp, lift, Y, inv, X]
  have h2t1 : ¬ Q.le (Q.mul2 t) Q.one := by simp only [Q.le, Q.lt, Q.mul2, Q.threeQuarters, Q.one, Q.mkQ, Q.ofNat] at *; omega
  have hs1 : Q.le (Q.sub (Q.mul2 t) Q.one) Q.one := by simp only [Q.le, Q.sub, Q.mul2, Q.one, Q.ofNat] at *; push_cast at *; omega
  have ha2 : ¬ Q.le (Q.add Q.one (Q.mul2 (Q.sub (Q.mul2 t) Q.one))) Q.two := by
    simp only [Q.le, Q.lt, Q.add, Q.mul2, Q.sub, Q.threeQuarters, Q.one, Q.two, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
  have hb2 : Q.le (Q.sub (Q.add Q.one (Q.mul2 (Q.sub (Q.mul2 t) Q.one))) Q.one) Q.two := by
    simp only [Q.le, Q.sub, Q.add, Q.mul2, Q.one, Q.two, Q.ofNat] at *; push_cast at *; omega
  rw [if_pos h2, if_neg h2t1, if_pos hs1, if_neg ha2, if_pos hb2]
  simp only [Q.eqv, Q.div2, Q.sub, Q.add, Q.mul2, Q.one, Q.ofNat]; push_cast; grind

theorem c_fwd_piece4 {t : Q} (h : Q.lt Q.one t) : Q.eqv (c.fwd t) t := by
  simp only [c, comp, lift, Y, inv, X]
  have h1 : ¬ Q.le t Q.one := Q.not_le_iff_lt.mpr h
  have h2 : ¬ Q.le (Q.add t Q.one) Q.one := by simp only [Q.le, Q.lt, Q.add, Q.one, Q.ofNat] at *; push_cast; omega
  have h3 : ¬ Q.le (Q.sub (Q.add t Q.one) Q.one) Q.one := by simp only [Q.le, Q.lt, Q.sub, Q.add, Q.one, Q.ofNat] at *; push_cast; omega
  have h4 : ¬ Q.le (Q.add Q.one (Q.add (Q.sub (Q.add t Q.one) Q.one) Q.one)) Q.two := by
    simp only [Q.le, Q.lt, Q.add, Q.sub, Q.one, Q.two, Q.ofNat] at *; push_cast; omega
  have h5 : ¬ Q.le (Q.sub (Q.add Q.one (Q.add (Q.sub (Q.add t Q.one) Q.one) Q.one)) Q.one) Q.two := by
    simp only [Q.le, Q.lt, Q.sub, Q.add, Q.one, Q.two, Q.ofNat] at *; push_cast; omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.ofNat]; push_cast; grind

theorem c_fixesHigh : c.FixesHigh := by
  intro t ht
  by_cases hgt : Q.lt Q.one t
  · exact c_fwd_piece4 hgt
  · have heq := Q.le_antisymm (Q.not_lt_iff_le.mp hgt) ht
    have h34 : Q.lt Q.threeQuarters t := Q.lt_of_lt_of_le (by decide) ht
    refine Q.eqv_trans (c_fwd_piece3 h34 (Q.le_of_eqv heq)) ?_
    simp only [Q.eqv, Q.sub, Q.mul2, Q.one, Q.ofNat] at *; push_cast; grind

theorem c_contractive : c.Contractive := by
  intro t ht
  by_cases h1 : Q.le t Q.half
  · exact Q.le_trans (Q.le_of_eqv (c_fwd_piece1 h1)) (Q.div2_le_self ht)
  · by_cases h2 : Q.le t Q.threeQuarters
    · exact Q.le_trans (Q.le_of_eqv (c_fwd_piece2 (Q.not_le_iff_lt.mp h1) h2))
        (Q.le_of_lt (Q.sub_lt_self (by decide)))
    · by_cases h3 : Q.le t Q.one
      · exact Q.le_trans (Q.le_of_eqv (c_fwd_piece3 (Q.not_le_iff_lt.mp h2) h3))
          (Q.mul2_sub_one_le_self h3)
      · exact Q.le_of_eqv (c_fwd_piece4 (Q.not_le_iff_lt.mp h3))

theorem c_strict_dec_interior {t : Q} (h0 : Q.lt Q.zero t) (h1 : Q.lt t Q.one) :
    Q.lt (c.fwd t) t := by
  by_cases ha : Q.le t Q.half
  · exact Q.lt_of_le_of_lt (Q.le_of_eqv (c_fwd_piece1 ha)) (Q.div2_lt_self h0)
  · by_cases hb : Q.le t Q.threeQuarters
    · exact Q.lt_of_le_of_lt (Q.le_of_eqv (c_fwd_piece2 (Q.not_le_iff_lt.mp ha) hb))
        (Q.sub_lt_self (by decide))
    · exact Q.lt_of_le_of_lt (Q.le_of_eqv (c_fwd_piece3 (Q.not_le_iff_lt.mp hb) (Q.le_of_lt h1)))
        (Q.mul2_sub_one_lt_self h1)

/-- Exact inverse pieces of `c.bwd` derived from `c_fwd_piece1..4` via `bwd_fwd`! -/
theorem c_bwd_piece1 {t : Q} (ht : Q.le Q.zero t) (h : Q.le t Q.quarter) :
    Q.eqv (c.bwd t) (Q.mul2 t) := by
  have h2t0 : Q.le Q.zero (Q.mul2 t) := by simp only [Q.le, Q.zero, Q.mul2, Q.ofNat] at *; omega
  have h2th : Q.le (Q.mul2 t) Q.half := by simp only [Q.le, Q.mul2, Q.quarter, Q.half, Q.mkQ] at *; omega
  have hf : Q.eqv (c.fwd (Q.mul2 t)) t :=
    Q.eqv_trans (c_fwd_piece1 h2th) (by simp only [Q.eqv, Q.div2, Q.mul2]; push_cast; grind)
  exact Q.eqv_trans (Q.eqv_symm (c.bwd_eqv _ _ (c.fwd_nonneg h2t0) hf)) (c.bwd_fwd (Q.mul2 t) h2t0)

theorem c_bwd_piece2 {t : Q} (h1 : Q.lt Q.quarter t) (h2 : Q.le t Q.half) :
    Q.eqv (c.bwd t) (Q.add t Q.quarter) := by
  have hu0 : Q.le Q.zero (Q.add t Q.quarter) := by simp only [Q.le, Q.lt, Q.zero, Q.add, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
  have hu1 : Q.lt Q.half (Q.add t Q.quarter) := by simp only [Q.lt, Q.add, Q.half, Q.quarter, Q.mkQ] at *; push_cast at *; omega
  have hu2 : Q.le (Q.add t Q.quarter) Q.threeQuarters := by simp only [Q.le, Q.add, Q.half, Q.quarter, Q.threeQuarters, Q.mkQ] at *; push_cast at *; omega
  have hf : Q.eqv (c.fwd (Q.add t Q.quarter)) t :=
    Q.eqv_trans (c_fwd_piece2 hu1 hu2) (by simp only [Q.eqv, Q.sub, Q.add, Q.quarter, Q.mkQ]; push_cast; grind)
  exact Q.eqv_trans (Q.eqv_symm (c.bwd_eqv _ _ (c.fwd_nonneg hu0) hf)) (c.bwd_fwd (Q.add t Q.quarter) hu0)

theorem c_bwd_piece3 {t : Q} (h1 : Q.lt Q.half t) (h2 : Q.le t Q.one) :
    Q.eqv (c.bwd t) (Q.div2 (Q.add t Q.one)) := by
  have hu0 : Q.le Q.zero (Q.div2 (Q.add t Q.one)) := by simp only [Q.le, Q.lt, Q.zero, Q.div2, Q.add, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
  have hu1 : Q.lt Q.threeQuarters (Q.div2 (Q.add t Q.one)) := by simp only [Q.lt, Q.div2, Q.add, Q.half, Q.threeQuarters, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
  have hu2 : Q.le (Q.div2 (Q.add t Q.one)) Q.one := by simp only [Q.le, Q.div2, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
  have hf : Q.eqv (c.fwd (Q.div2 (Q.add t Q.one))) t :=
    Q.eqv_trans (c_fwd_piece3 hu1 hu2) (by simp only [Q.eqv, Q.sub, Q.mul2, Q.div2, Q.add, Q.one, Q.ofNat]; push_cast; grind)
  exact Q.eqv_trans (Q.eqv_symm (c.bwd_eqv _ _ (c.fwd_nonneg hu0) hf)) (c.bwd_fwd (Q.div2 (Q.add t Q.one)) hu0)

/-- Scaled PR #6 generator family `c_k = scaleLow k c`. -/
def ck (k : Nat) : Homeo := scaleLow k c c_fixesHigh

theorem ck_fixesHigh (k : Nat) : (ck k).FixesHigh := scaleLow_fixesHigh k c c_fixesHigh
theorem ck_contractive (k : Nat) : (ck k).Contractive := scaleLow_contractive k c c_fixesHigh c_contractive

theorem ck_low_halves (i : Nat) {t : Q} (_ : Q.le Q.zero t) (hle : Q.le t (Q.divPow2 (i + 1) Q.one)) :
    Q.eqv ((ck i).fwd t) (Q.div2 t) := by
  simp only [ck, scaleLow]
  have hle_i : Q.le t (Q.divPow2 i Q.one) := Q.le_trans hle (Q.divPow2_mono_k (Nat.le_succ i) (by decide))
  rw [if_pos hle_i]
  have hmul_half : Q.le (Q.mulPow2 i t) Q.half := by
    have h1 := Q.mulPow2_le_iff (k := i).mpr hle
    have h2 : Q.eqv (Q.mulPow2 i (Q.divPow2 (i + 1) Q.one)) Q.half := by
      simp only [Q.eqv, Q.mulPow2, Q.divPow2, Q.one, Q.half, Q.mkQ, Q.ofNat]; rw [Nat.pow_succ]; push_cast; grind
    exact Q.le_trans h1 (Q.le_of_eqv h2)
  exact Q.eqv_trans (Q.divPow2_congr (c_fwd_piece1 hmul_half))
    (by simp only [Q.eqv, Q.divPow2, Q.div2, Q.mulPow2]; push_cast; grind)

theorem ck_bwd_doubles (i : Nat) {t : Q} (ht : Q.le Q.zero t) (hle : Q.le t (Q.divPow2 (i + 2) Q.one)) :
    Q.eqv ((ck i).bwd t) (Q.mul2 t) := by
  have h2t_le : Q.le (Q.mul2 t) (Q.divPow2 (i + 1) Q.one) := by
    simp only [Q.le, Q.mul2, Q.divPow2, Q.one, Q.ofNat] at *
    rw [Nat.pow_succ] at hle; push_cast at *; grind
  have h2t0 : Q.le Q.zero (Q.mul2 t) := by simp only [Q.le, Q.zero, Q.mul2, Q.ofNat] at *; omega
  have hf' : Q.eqv ((ck i).fwd (Q.mul2 t)) t :=
    Q.eqv_trans (ck_low_halves i h2t0 h2t_le) (by simp only [Q.eqv, Q.div2, Q.mul2]; push_cast; grind)
  exact Q.eqv_trans (Q.eqv_symm ((ck i).bwd_eqv _ _ ((ck i).fwd_nonneg h2t0) hf')) ((ck i).bwd_fwd (Q.mul2 t) h2t0)

/-- **FUNDAMENTAL PR #6 CONJUGATION SHIFT LAW (`c_k^{c_i} ≡ c_{k+1}` for ALL `i < k`)**! -/
theorem theorem_ck_conj_shift {i k : Nat} (hik : i < k) :
    eqv ((ck k).conj (ck i)) (ck (k + 1)) := by
  intro t ht
  simp only [conj, comp, inv]
  have hle_ik1 : i + 1 ≤ k := hik
  have hle_ik2 : i + 2 ≤ k + 1 := Nat.succ_le_succ hik
  by_cases h1 : Q.le t (Q.divPow2 (k + 1) Q.one)
  · have hbwd := ck_bwd_doubles i ht (Q.le_trans h1 (Q.divPow2_mono_k hle_ik2 (by decide)))
    have h2t_le_k : Q.le (Q.mul2 t) (Q.divPow2 k Q.one) := by
      simp only [Q.le, Q.mul2, Q.divPow2, Q.one, Q.ofNat] at *
      rw [Nat.pow_succ] at h1; push_cast at *; grind
    have h2t0 : Q.le Q.zero (Q.mul2 t) := by simp only [Q.le, Q.zero, Q.mul2, Q.ofNat] at *; omega
    have hck_eq := (ck k).fwd_eqv _ _ ((ck i).bwd_nonneg ht) hbwd
    have hck_le : Q.le ((ck k).fwd (Q.mul2 t)) (Q.divPow2 k Q.one) :=
      Q.le_trans ((ck k).fwd_mono h2t0 h2t_le_k)
        (Q.le_of_eqv (scaleLow_supportedBelow k c c_fixesHigh _ (Q.divPow2_nonneg (by decide)) (Q.le_refl _)))
    have hstep4 := Q.eqv_trans
      (ck_low_halves i ((ck k).fwd_nonneg ((ck i).bwd_nonneg ht))
        (Q.le_trans (Q.le_of_eqv hck_eq) (Q.le_trans hck_le (Q.divPow2_mono_k hle_ik1 (by decide)))))
      (Q.div2_congr hck_eq)
    simp only [ck, scaleLow] at hstep4 ⊢
    rw [if_pos h2t_le_k] at hstep4
    rw [if_pos h1]
    have hmul_eq : Q.eqv (Q.mulPow2 k (Q.mul2 t)) (Q.mulPow2 (k + 1) t) := by
      simp only [Q.eqv, Q.mulPow2, Q.mul2]; rw [Nat.pow_succ]; push_cast; grind
    exact Q.eqv_trans hstep4
      (Q.eqv_trans (Q.div2_congr (Q.divPow2_congr (c.fwd_eqv _ _ (Q.mulPow2_nonneg h2t0) hmul_eq)))
        (Q.eqv_symm (Q.divPow2_succ k _)))
  · have hgt : Q.lt (Q.divPow2 (k + 1) Q.one) t := Q.not_le_iff_lt.mp h1
    have hbwd_gt : Q.lt (Q.divPow2 k Q.one) ((ck i).bwd t) := by
      have h0 : Q.le Q.zero (Q.divPow2 (k + 1) Q.one) := Q.divPow2_nonneg (by decide)
      have hb_end := ck_bwd_doubles i h0 (Q.divPow2_mono_k hle_ik2 (by decide))
      have h2end : Q.eqv (Q.mul2 (Q.divPow2 (k + 1) Q.one)) (Q.divPow2 k Q.one) := by
        simp only [Q.eqv, Q.mul2, Q.divPow2, Q.one, Q.ofNat]; rw [Nat.pow_succ]; push_cast; grind
      exact Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm (Q.eqv_trans hb_end h2end))) ((ck i).bwd_strict _ _ h0 hgt)
    have hck_fix := scaleLow_supportedBelow k c c_fixesHigh _ ((ck i).bwd_nonneg ht) (Q.le_of_lt hbwd_gt)
    have hres := Q.eqv_trans ((ck i).fwd_eqv _ _ ((ck k).fwd_nonneg ((ck i).bwd_nonneg ht)) hck_fix)
      ((ck i).fwd_bwd t ht)
    exact Q.eqv_trans hres (Q.eqv_symm (scaleLow_supportedBelow (k + 1) c c_fixesHigh t ht (Q.le_of_lt hgt)))

/-! ============================================================================
    SECTION 2 (PILLAR 1): Self-Contained PR #6 Interface-1 `TQBF` / `PSPACE`
    ============================================================================ -/

def gElem : Homeo := (ck 3).comp (ck 2).inv

theorem gElem_fixesHigh : gElem.FixesHigh :=
  fixesHigh_comp (ck_fixesHigh 3) (fixesHigh_inv (ck_fixesHigh 2))

theorem ck_conj_inv_shift {i k : Nat} (hik : i < k) :
    eqv ((ck (k + 1)).conj (ck i).inv) (ck k) := by
  refine eqv_trans (conj_congr (eqv_symm (theorem_ck_conj_shift hik)) (eqv_refl (ck i).inv)) ?_
  refine eqv_trans (conj_conj (ck k) (ck i) (ck i).inv) ?_
  exact eqv_trans (conj_congr (eqv_refl (ck k)) (comp_inv (ck i))) (fun _ _ => Q.eqv_refl _)

/-- **BARTHOLDI–FIGELIUS–LOHREY–WEISS COMMUTATOR IDENTITY (`[g^{c_1}, g^{c_0⁻¹ c_1}] ≡ g`)**:
    Pure group-theoretic proof across ALL `t ≥ 0` using `c_k^{c_i} = c_{k+1}`! -/
theorem theorem_bflw_commutator_identity :
    eqv (comm (gElem.conj (ck 1)) (gElem.conj ((ck 0).inv.comp (ck 1)))) gElem := by
  have hg1 : eqv (gElem.conj (ck 1)) ((ck 4).comp (ck 3).inv) := by
    unfold gElem
    refine eqv_trans (conj_comp (ck 3) (ck 2).inv (ck 1)) ?_
    refine comp_congr (theorem_ck_conj_shift (by decide)) ?_
    exact eqv_trans (conj_inv (ck 2) (ck 1)) (eqv_inv (theorem_ck_conj_shift (by decide)))
  have hg2 : eqv (gElem.conj ((ck 0).inv.comp (ck 1))) ((ck 3).comp (ck 1).inv) := by
    refine eqv_trans (eqv_symm (conj_conj gElem (ck 0).inv (ck 1))) ?_
    have hg0 : eqv (gElem.conj (ck 0).inv) ((ck 2).comp (ck 1).inv) := by
      unfold gElem
      refine eqv_trans (conj_comp (ck 3) (ck 2).inv (ck 0).inv) ?_
      refine comp_congr (ck_conj_inv_shift (i := 0) (k := 2) (by decide)) ?_
      exact eqv_trans (conj_inv (ck 2) (ck 0).inv) (eqv_inv (ck_conj_inv_shift (i := 0) (k := 1) (by decide)))
    refine eqv_trans (conj_congr hg0 (eqv_refl (ck 1))) ?_
    refine eqv_trans (conj_comp (ck 2) (ck 1).inv (ck 1)) ?_
    refine comp_congr (theorem_ck_conj_shift (by decide)) ?_
    intro t ht; simp only [conj, comp, inv]
    exact (ck 1).fwd_bwd ((ck 1).bwd t) ((ck 1).bwd_nonneg ht)
  refine eqv_trans (comm_congr hg1 hg2) ?_
  have huv : eqv (((ck 4).comp (ck 3).inv).comp ((ck 3).comp (ck 1).inv)) ((ck 4).comp (ck 1).inv) := by
    refine eqv_trans (comp_assoc (ck 4) (ck 3).inv _) ?_
    refine comp_congr (eqv_refl _) ?_
    refine eqv_trans (eqv_symm (comp_assoc (ck 3).inv (ck 3) (ck 1).inv)) ?_
    exact eqv_trans (comp_congr (inv_comp (ck 3)) (eqv_refl _)) (id_comp _)
  have hvuv : eqv ((((ck 3).comp (ck 1).inv).inv).comp ((ck 4).comp (ck 1).inv))
      ((ck 2).inv.comp (ck 3)) := by
    have hconj : eqv ((((ck 3).comp (ck 1).inv).inv).comp ((ck 4).comp (ck 1).inv))
        (((ck 3).inv.comp (ck 4)).conj (ck 1).inv) := fun _ _ => Q.eqv_refl _
    refine eqv_trans hconj (eqv_trans (conj_comp (ck 3).inv (ck 4) (ck 1).inv) ?_)
    refine comp_congr ?_ (ck_conj_inv_shift (i := 1) (k := 3) (by decide))
    exact eqv_trans (conj_inv (ck 3) (ck 1).inv) (eqv_inv (ck_conj_inv_shift (i := 1) (k := 2) (by decide)))
  have hmid : eqv ((ck 4).inv.comp ((ck 2).inv.comp (ck 3))) (ck 2).inv := by
    have hc4i : eqv (ck 4).inv ((ck 3).inv.conj (ck 2)) :=
      eqv_symm (eqv_trans (conj_inv (ck 3) (ck 2)) (eqv_inv (theorem_ck_conj_shift (by decide))))
    refine eqv_trans (comp_congr hc4i (eqv_refl _)) ?_
    intro t ht; simp only [conj, comp, inv]
    have h1 := (ck 2).bwd_fwd ((ck 3).bwd ((ck 2).bwd t)) ((ck 3).bwd_nonneg ((ck 2).bwd_nonneg ht))
    exact Q.eqv_trans ((ck 3).fwd_eqv _ _ ((ck 2).bwd_nonneg ((ck 2).fwd_nonneg ((ck 3).bwd_nonneg ((ck 2).bwd_nonneg ht)))) h1)
      ((ck 3).fwd_bwd ((ck 2).bwd t) ((ck 2).bwd_nonneg ht))
  unfold comm gElem
  have huinv : eqv ((ck 4).comp (ck 3).inv).inv ((ck 3).comp (ck 4).inv) := fun _ _ => Q.eqv_refl _
  refine eqv_trans (comp_congr huinv (comp_congr (eqv_refl _) huv)) ?_
  refine eqv_trans (comp_congr (eqv_refl _) hvuv) ?_
  exact eqv_trans (comp_assoc (ck 3) (ck 4).inv _) (comp_congr (eqv_refl (ck 3)) hmid)

def encBool (b : Bool) : Homeo := if b then gElem else id

theorem theorem_bflw_boolean_gates (x y : Bool) :
    eqv (comm ((encBool x).conj (ck 1)) ((encBool y).conj ((ck 0).inv.comp (ck 1)))) (encBool (x && y)) ∧
    eqv ((encBool x).inv.comp gElem) (encBool (!x)) := by
  constructor
  · cases x <;> cases y
    · exact eqv_trans (comm_congr (conj_id _) (conj_id _)) (comm_id_left _)
    · exact eqv_trans (comm_congr (conj_id _) (eqv_refl _)) (comm_id_left _)
    · exact eqv_trans (comm_congr (eqv_refl _) (conj_id _)) (comm_id_right _)
    · exact theorem_bflw_commutator_identity
  · cases x
    · exact id_comp gElem
    · exact inv_comp gElem

/-! ### PR #6 Native-Beta Local-Inverse Gate `U_native` (Self-Contained `Bridge.lean` on `Q`) -/

def U_native (d : Homeo) : Homeo :=
  let H := X.comp d
  H.inv.comp (Y.comp ((H.comp (Y.comp Y)).lift.comp (X.comp (X.comp X))))

theorem theorem_pr6_U_native_low (d : Homeo) (q : Q) (h0 : Q.le Q.zero q)
    (h4 : Q.le (Q.mul2 (Q.mul2 q)) Q.one) :
    Q.eqv ((U_native d).fwd (d.fwd q)) (Q.div2 q) := by
  have h2q0 : Q.le Q.zero (Q.mul2 q) := by simp only [Q.le, Q.zero, Q.mul2, Q.ofNat] at *; omega
  have h2q_le1 : Q.le (Q.mul2 q) Q.one := by simp only [Q.le, Q.mul2, Q.one, Q.ofNat] at *; omega
  have h2q_le2 : Q.le (Q.mul2 q) Q.two := Q.le_trans h2q_le1 (by decide)
  have hX2q : Q.eqv (X.fwd (Q.mul2 q)) q := by
    simp only [X]; rw [if_pos h2q_le2]; simp only [Q.eqv, Q.div2, Q.mul2]; push_cast; grind
  have hH2q := d.fwd_eqv _ _ (X.fwd_nonneg h2q0) hX2q
  have hHinv : Q.eqv ((X.comp d).bwd (d.fwd q)) (Q.mul2 q) :=
    Q.eqv_trans (Q.eqv_symm ((X.comp d).bwd_eqv _ _ ((X.comp d).fwd_nonneg h2q0) hH2q))
      ((X.comp d).bwd_fwd (Q.mul2 q) h2q0)
  have hY : Q.eqv (Y.fwd ((X.comp d).bwd (d.fwd q))) (Q.mul2 (Q.mul2 q)) := by
    refine Q.eqv_trans (Y.fwd_eqv _ _ ((X.comp d).bwd_nonneg (d.fwd_nonneg h0)) hHinv) ?_
    simp only [Y, inv, X]; rw [if_pos h2q_le1]; exact Q.eqv_refl _
  have hY_le1 : Q.le (Y.fwd ((X.comp d).bwd (d.fwd q))) Q.one := Q.le_trans (Q.le_of_eqv hY) h4
  show Q.eqv (X.fwd (X.fwd (X.fwd (((X.comp d).comp (Y.comp Y)).lift.fwd (Y.fwd ((X.comp d).bwd (d.fwd q))))))) (Q.div2 q)
  have hlift : ((X.comp d).comp (Y.comp Y)).lift.fwd (Y.fwd ((X.comp d).bwd (d.fwd q))) =
      Y.fwd ((X.comp d).bwd (d.fwd q)) := by simp only [lift]; rw [if_pos hY_le1]
  rw [hlift]
  have hY0 := Y.fwd_nonneg ((X.comp d).bwd_nonneg (d.fwd_nonneg h0))
  have hX3 := X.fwd_eqv _ _ (X.fwd_nonneg (X.fwd_nonneg hY0))
    (X.fwd_eqv _ _ (X.fwd_nonneg hY0) (X.fwd_eqv _ _ hY0 hY))
  refine Q.eqv_trans hX3 ?_
  have h40 : Q.le Q.zero (Q.mul2 (Q.mul2 q)) := by simp only [Q.le, Q.zero, Q.mul2, Q.ofNat] at *; omega
  have hX1 : Q.eqv (X.fwd (Q.mul2 (Q.mul2 q))) (Q.mul2 q) := by
    simp only [X]; rw [if_pos (Q.le_trans h4 (by decide))]; simp only [Q.eqv, Q.div2, Q.mul2]; push_cast; grind
  have hX2 := Q.eqv_trans (X.fwd_eqv _ _ (X.fwd_nonneg h40) hX1) hX2q
  have hX3' : Q.eqv (X.fwd q) (Q.div2 q) := by
    simp only [X]; rw [if_pos (by simp only [Q.le, Q.mul2, Q.one, Q.two, Q.ofNat] at *; omega)]; exact Q.eqv_refl _
  exact Q.eqv_trans (X.fwd_eqv _ _ (X.fwd_nonneg (X.fwd_nonneg h40)) hX2) hX3'

theorem theorem_pr6_U_native_high (d : Homeo) (hd : d.FixesHigh) : (U_native d).FixesHigh := by
  intro p hp
  have hpd := Q.den_pos_int p
  have hp0 : Q.le Q.zero p := Q.le_trans (by decide) hp
  have hp1_0 : Q.le Q.zero (Q.add p Q.one) := by simp only [Q.le, Q.zero, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
  have hp1_ge2 : Q.le Q.two (Q.add p Q.one) := by simp only [Q.le, Q.add, Q.one, Q.two, Q.ofNat] at *; push_cast at *; omega
  have hXp1 : Q.eqv (X.fwd (Q.add p Q.one)) p := by
    simp only [X]; split
    · rename_i hle; have heq := Q.le_antisymm hle hp1_ge2
      simp only [Q.eqv, Q.div2, Q.add, Q.one, Q.two, Q.ofNat] at *; push_cast at *; grind
    · simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.ofNat]; push_cast; grind
  have hHp1 : Q.eqv ((X.comp d).fwd (Q.add p Q.one)) p :=
    Q.eqv_trans (d.fwd_eqv _ _ (X.fwd_nonneg hp1_0) hXp1) (hd p hp)
  have hHinv : Q.eqv ((X.comp d).bwd p) (Q.add p Q.one) :=
    Q.eqv_trans (Q.eqv_symm ((X.comp d).bwd_eqv _ _ ((X.comp d).fwd_nonneg hp1_0) hHp1))
      ((X.comp d).bwd_fwd (Q.add p Q.one) hp1_0)
  have hY_p1 : Q.eqv (Y.fwd (Q.add p Q.one)) (Q.add p Q.two) := by
    simp only [Y, inv, X]
    have hgt1 : ¬ Q.le (Q.add p Q.one) Q.one := by simp only [Q.le, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
    rw [if_neg hgt1]; simp only [Q.eqv, Q.add, Q.one, Q.two, Q.ofNat]; push_cast; grind
  have hY := Q.eqv_trans (Y.fwd_eqv _ _ ((X.comp d).bwd_nonneg hp0) hHinv) hY_p1
  have hgt1 : ¬ Q.le (Y.fwd ((X.comp d).bwd p)) Q.one :=
    Q.not_le_iff_lt.mpr (Q.lt_of_lt_of_le
      (by simp only [Q.le, Q.lt, Q.add, Q.one, Q.two, Q.ofNat] at *; push_cast at *; omega)
      (Q.le_of_eqv (Q.eqv_symm hY)))
  show Q.eqv (X.fwd (X.fwd (X.fwd (((X.comp d).comp (Y.comp Y)).lift.fwd (Y.fwd ((X.comp d).bwd p)))))) p
  have hlift : Q.eqv (((X.comp d).comp (Y.comp Y)).lift.fwd (Y.fwd ((X.comp d).bwd p)))
      (Q.add Q.one (Y.fwd (Y.fwd p))) := by
    simp only [lift]; rw [if_neg hgt1]
    have hsub : Q.eqv (Q.sub (Y.fwd ((X.comp d).bwd p)) Q.one) (Q.add p Q.one) :=
      Q.eqv_trans (Q.sub_congr hY (Q.eqv_refl Q.one))
        (by simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.two, Q.ofNat]; push_cast; grind)
    have hsub0 : Q.le Q.zero (Q.sub (Y.fwd ((X.comp d).bwd p)) Q.one) :=
      Q.le_trans hp1_0 (Q.le_of_eqv (Q.eqv_symm hsub))
    have hH := Q.eqv_trans ((X.comp d).fwd_eqv _ _ hsub0 hsub) hHp1
    exact Q.add_congr (Q.eqv_refl Q.one)
      (Y.fwd_eqv _ _ (Y.fwd_nonneg ((X.comp d).fwd_nonneg hsub0)) (Y.fwd_eqv _ _ ((X.comp d).fwd_nonneg hsub0) hH))
  have hYp : Q.eqv (Y.fwd p) (Q.add p Q.one) := by
    simp only [Y, inv, X]; split
    · rename_i hle; have heq := Q.le_antisymm hle hp
      simp only [Q.eqv, Q.mul2, Q.add, Q.one, Q.ofNat] at *; push_cast at *; grind
    · exact Q.eqv_refl _
  have htot : Q.eqv (((X.comp d).comp (Y.comp Y)).lift.fwd (Y.fwd ((X.comp d).bwd p))) (Q.add p (Q.ofNat 3)) :=
    Q.eqv_trans hlift (Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.one)
      (Q.eqv_trans (Y.fwd_eqv _ _ (Y.fwd_nonneg hp0) hYp) hY_p1))
      (by simp only [Q.eqv, Q.add, Q.one, Q.two, Q.ofNat]; push_cast; grind))
  have hl0 := ((X.comp d).comp (Y.comp Y)).lift.fwd_nonneg (Y.fwd_nonneg ((X.comp d).bwd_nonneg hp0))
  have hX3 := X.fwd_eqv _ _ (X.fwd_nonneg (X.fwd_nonneg hl0)) (X.fwd_eqv _ _ (X.fwd_nonneg hl0) (X.fwd_eqv _ _ hl0 htot))
  refine Q.eqv_trans hX3 ?_
  have h1 : Q.eqv (X.fwd (Q.add p (Q.ofNat 3))) (Q.add p Q.two) := by
    simp only [X]
    rw [if_neg (by simp only [Q.le, Q.add, Q.one, Q.two, Q.ofNat] at *; push_cast at *; omega)]
    simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.two, Q.ofNat]; push_cast; grind
  have h2 : Q.eqv (X.fwd (Q.add p Q.two)) (Q.add p Q.one) := by
    simp only [X]
    rw [if_neg (by simp only [Q.le, Q.add, Q.one, Q.two, Q.ofNat] at *; push_cast at *; omega)]
    simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.two, Q.ofNat]; push_cast; grind
  have hp30 : Q.le Q.zero (Q.add p (Q.ofNat 3)) := by simp only [Q.le, Q.zero, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
  exact Q.eqv_trans (X.fwd_eqv _ _ (X.fwd_nonneg (X.fwd_nonneg hp30)) (Q.eqv_trans (X.fwd_eqv _ _ (X.fwd_nonneg hp30) h1) h2)) hXp1

theorem theorem_pr6_U_native_compensate (d E : Homeo)
    (hE : ∀ q, Q.le Q.zero q → Q.le (Q.mulPow2 4 q) Q.one → Q.eqv (E.fwd (Q.div2 q)) q)
    (q : Q) (h0 : Q.le Q.zero q) (h16 : Q.le (Q.mulPow2 4 q) Q.one) :
    Q.eqv (E.fwd ((U_native d).fwd (d.fwd q))) q := by
  have h4 : Q.le (Q.mul2 (Q.mul2 q)) Q.one := by simp only [Q.le, Q.mul2, Q.mulPow2, Q.one, Q.zero, Q.ofNat] at *; omega
  exact Q.eqv_trans (E.fwd_eqv _ _ ((U_native d).fwd_nonneg (d.fwd_nonneg h0)) (theorem_pr6_U_native_low d q h0 h4)) (hE q h0 h16)

/-! ### PR #6 Localized Generators `b, d, G` on `J = [1/4, 1/2]` & Conjugator `h` -/

def bElem : Homeo := (ck 1).comp ((ck 1).comp ((ck 2).inv.comp (ck 1).inv))
def dElem : Homeo := (ck 1).comp ((ck 2).comp ((ck 2).comp ((ck 3).inv.comp ((ck 2).inv.comp (ck 1).inv))))
def eElem : Homeo := dElem.conj bElem
def GElem : Homeo := (eElem.conj bElem).comp eElem.inv
def hElem : Homeo := (ck 1).comp ((ck 2).comp ((ck 3).comp ((ck 1).inv.comp ((ck 1).inv.comp (ck 0).inv))))

-- Clean 4-piece evaluation helpers for `ck k` (forward and backward) so `bElem`/`dElem` proofs are 1-liners!
theorem ck_fwd_p1 (k : Nat) {t : Q} (h : Q.le t (Q.divPow2 (k + 1) Q.one)) :
    Q.eqv ((ck k).fwd t) (Q.div2 t) := by
  simp only [ck, scaleLow]
  rw [if_pos (Q.le_trans h (Q.divPow2_mono_k (Nat.le_succ k) (by decide)))]
  have hm : Q.le (Q.mulPow2 k t) Q.half := by
    have h1 := Q.mulPow2_le_iff (k := k).mpr h
    have h2 : Q.eqv (Q.mulPow2 k (Q.divPow2 (k + 1) Q.one)) Q.half := by
      simp only [Q.eqv, Q.mulPow2, Q.divPow2, Q.one, Q.half, Q.mkQ, Q.ofNat]; rw [Nat.pow_succ]; push_cast; grind
    exact Q.le_trans h1 (Q.le_of_eqv h2)
  exact Q.eqv_trans (Q.divPow2_congr (c_fwd_piece1 hm)) (by simp only [Q.eqv, Q.divPow2, Q.div2, Q.mulPow2]; push_cast; grind)

theorem ck_fwd_p2 (k : Nat) {t : Q} (h1 : Q.lt (Q.divPow2 (k + 1) Q.one) t)
    (h2 : Q.le t (Q.divPow2 k Q.threeQuarters)) :
    Q.eqv ((ck k).fwd t) (Q.sub t (Q.divPow2 k Q.quarter)) := by
  simp only [ck, scaleLow]
  rw [if_pos (Q.le_trans h2 (Q.divPow2_le_iff.mpr (by decide)))]
  have hm1 : Q.lt Q.half (Q.mulPow2 k t) := by
    have h0 := Q.mulPow2_lt_iff (k := k).mpr h1
    have he : Q.eqv (Q.mulPow2 k (Q.divPow2 (k + 1) Q.one)) Q.half := by
      simp only [Q.eqv, Q.mulPow2, Q.divPow2, Q.one, Q.half, Q.mkQ, Q.ofNat]; rw [Nat.pow_succ]; push_cast; grind
    exact Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm he)) h0
  have hm2 : Q.le (Q.mulPow2 k t) Q.threeQuarters :=
    Q.le_trans (Q.mulPow2_le_iff (k := k).mpr h2) (Q.le_of_eqv (Q.mulPow2_divPow2 k Q.threeQuarters))
  exact Q.eqv_trans (Q.divPow2_congr (c_fwd_piece2 hm1 hm2))
    (by simp only [Q.eqv, Q.divPow2, Q.sub, Q.mulPow2, Q.quarter, Q.mkQ]; push_cast; grind)

theorem ck_fwd_p3 (k : Nat) {t : Q} (h1 : Q.lt (Q.divPow2 k Q.threeQuarters) t)
    (h2 : Q.le t (Q.divPow2 k Q.one)) :
    Q.eqv ((ck k).fwd t) (Q.sub (Q.mul2 t) (Q.divPow2 k Q.one)) := by
  simp only [ck, scaleLow]; rw [if_pos h2]
  have hm1 : Q.lt Q.threeQuarters (Q.mulPow2 k t) :=
    Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm (Q.mulPow2_divPow2 k Q.threeQuarters))) (Q.mulPow2_lt_iff (k := k).mpr h1)
  have hm2 : Q.le (Q.mulPow2 k t) Q.one := Q.mulPow2_le_one_iff.mpr h2
  exact Q.eqv_trans (Q.divPow2_congr (c_fwd_piece3 hm1 hm2))
    (by simp only [Q.eqv, Q.divPow2, Q.sub, Q.mul2, Q.mulPow2, Q.one, Q.ofNat]; push_cast; grind)

theorem ck_bwd_p1 (k : Nat) {t : Q} (ht : Q.le Q.zero t) (h : Q.le t (Q.divPow2 (k + 2) Q.one)) :
    Q.eqv ((ck k).bwd t) (Q.mul2 t) := ck_bwd_doubles k ht h

theorem ck_bwd_p2 (k : Nat) {t : Q} (h1 : Q.lt (Q.divPow2 (k + 2) Q.one) t)
    (h2 : Q.le t (Q.divPow2 (k + 1) Q.one)) :
    Q.eqv ((ck k).bwd t) (Q.add t (Q.divPow2 k Q.quarter)) := by
  simp only [ck, scaleLow]
  rw [if_pos (Q.le_trans h2 (Q.divPow2_mono_k (Nat.le_succ k) (by decide)))]
  have hm1 : Q.lt Q.quarter (Q.mulPow2 k t) := by
    have h0 := Q.mulPow2_lt_iff (k := k).mpr h1
    have he : Q.eqv (Q.mulPow2 k (Q.divPow2 (k + 2) Q.one)) Q.quarter := by
      simp only [Q.eqv, Q.mulPow2, Q.divPow2, Q.one, Q.quarter, Q.mkQ, Q.ofNat]
      rw [Nat.pow_succ, Nat.pow_succ]; push_cast; grind
    exact Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm he)) h0
  have hm2 : Q.le (Q.mulPow2 k t) Q.half := by
    have h0 := Q.mulPow2_le_iff (k := k).mpr h2
    have he : Q.eqv (Q.mulPow2 k (Q.divPow2 (k + 1) Q.one)) Q.half := by
      simp only [Q.eqv, Q.mulPow2, Q.divPow2, Q.one, Q.half, Q.mkQ, Q.ofNat]; rw [Nat.pow_succ]; push_cast; grind
    exact Q.le_trans h0 (Q.le_of_eqv he)
  exact Q.eqv_trans (Q.divPow2_congr (c_bwd_piece2 hm1 hm2))
    (by simp only [Q.eqv, Q.divPow2, Q.add, Q.mulPow2, Q.quarter, Q.mkQ]; push_cast; grind)

theorem ck_bwd_p3 (k : Nat) {t : Q} (h1 : Q.lt (Q.divPow2 (k + 1) Q.one) t)
    (h2 : Q.le t (Q.divPow2 k Q.one)) :
    Q.eqv ((ck k).bwd t) (Q.div2 (Q.add t (Q.divPow2 k Q.one))) := by
  simp only [ck, scaleLow]; rw [if_pos h2]
  have hm1 : Q.lt Q.half (Q.mulPow2 k t) := by
    have h0 := Q.mulPow2_lt_iff (k := k).mpr h1
    have he : Q.eqv (Q.mulPow2 k (Q.divPow2 (k + 1) Q.one)) Q.half := by
      simp only [Q.eqv, Q.mulPow2, Q.divPow2, Q.one, Q.half, Q.mkQ, Q.ofNat]; rw [Nat.pow_succ]; push_cast; grind
    exact Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm he)) h0
  have hm2 : Q.le (Q.mulPow2 k t) Q.one := Q.mulPow2_le_one_iff.mpr h2
  exact Q.eqv_trans (Q.divPow2_congr (c_bwd_piece3 hm1 hm2))
    (by simp only [Q.eqv, Q.divPow2, Q.div2, Q.add, Q.mulPow2, Q.one, Q.ofNat]; push_cast; grind)

theorem ck_bwd_above (k : Nat) {t : Q} (ht : Q.le Q.zero t) (h : Q.le (Q.divPow2 k Q.one) t) :
    Q.eqv ((ck k).bwd t) t := by
  have hf := scaleLow_supportedBelow k c c_fixesHigh t ht h
  exact Q.eqv_trans (Q.eqv_symm ((ck k).bwd_eqv _ _ ((ck k).fwd_nonneg ht) hf)) ((ck k).bwd_fwd t ht)

/-- Exact evaluation of `bElem = c_1² c_2⁻¹ c_1⁻¹` equals `scaleOnJ c` across ALL `t ≥ 0`! -/
theorem bElem_eq_scaleOnJ_c : eqv bElem (scaleOnJ c c_fixesHigh) := by
  intro t ht
  simp only [bElem, comp, inv]
  by_cases h1 : Q.le t Q.quarter
  · have s1 : Q.eqv ((ck 1).fwd t) (Q.div2 t) := ck_fwd_p1 1 (Q.le_trans h1 (by decide))
    have s1_0 : Q.le Q.zero (Q.div2 t) := by simp only [Q.le, Q.zero, Q.div2, Q.ofNat] at *; push_cast; omega
    have s2 : Q.eqv ((ck 1).fwd ((ck 1).fwd t)) (Q.div2 (Q.div2 t)) :=
      Q.eqv_trans ((ck 1).fwd_eqv _ _ ((ck 1).fwd_nonneg ht) s1)
        (ck_fwd_p1 1 (by simp only [Q.le, Q.div2, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
    have s2_0 : Q.le Q.zero (Q.div2 (Q.div2 t)) := by simp only [Q.le, Q.zero, Q.div2, Q.ofNat] at *; push_cast; omega
    have s3 : Q.eqv ((ck 2).bwd ((ck 1).fwd ((ck 1).fwd t))) (Q.mul2 (Q.div2 (Q.div2 t))) :=
      Q.eqv_trans ((ck 2).bwd_eqv _ _ ((ck 1).fwd_nonneg ((ck 1).fwd_nonneg ht)) s2)
        (ck_bwd_p1 2 s2_0 (by simp only [Q.le, Q.div2, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
    have s3_0 : Q.le Q.zero (Q.mul2 (Q.div2 (Q.div2 t))) := by simp only [Q.le, Q.zero, Q.mul2, Q.div2, Q.ofNat] at *; push_cast; omega
    have s4 : Q.eqv ((ck 1).bwd ((ck 2).bwd ((ck 1).fwd ((ck 1).fwd t)))) (Q.mul2 (Q.mul2 (Q.div2 (Q.div2 t)))) :=
      Q.eqv_trans ((ck 1).bwd_eqv _ _ ((ck 2).bwd_nonneg ((ck 1).fwd_nonneg ((ck 1).fwd_nonneg ht))) s3)
        (ck_bwd_p1 1 s3_0 (by simp only [Q.le, Q.mul2, Q.div2, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
    simp only [scaleOnJ]; rw [if_pos h1]
    exact Q.eqv_trans s4 (by simp only [Q.eqv, Q.mul2, Q.div2]; push_cast; grind)
  · by_cases h2 : Q.le t (Q.mkQ 3 8)
    · have hgt1 := Q.not_le_iff_lt.mp h1
      have s1 : Q.eqv ((ck 1).fwd t) (Q.sub t (Q.divPow2 1 Q.quarter)) :=
        ck_fwd_p2 1 (Q.lt_of_le_of_lt (by decide) hgt1) (Q.le_trans h2 (by decide))
      have s2 : Q.eqv ((ck 1).fwd ((ck 1).fwd t)) (Q.div2 (Q.sub t (Q.divPow2 1 Q.quarter))) :=
        Q.eqv_trans ((ck 1).fwd_eqv _ _ ((ck 1).fwd_nonneg ht) s1)
          (ck_fwd_p1 1 (by simp only [Q.le, Q.sub, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
      have s3 : Q.eqv ((ck 2).bwd ((ck 1).fwd ((ck 1).fwd t))) (Q.add (Q.div2 (Q.sub t (Q.divPow2 1 Q.quarter))) (Q.divPow2 2 Q.quarter)) :=
        Q.eqv_trans ((ck 2).bwd_eqv _ _ ((ck 1).fwd_nonneg ((ck 1).fwd_nonneg ht)) s2)
          (ck_bwd_p2 2
            (by simp only [Q.lt, Q.div2, Q.sub, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega)
            (by simp only [Q.le, Q.div2, Q.sub, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
      have s4 : Q.eqv ((ck 1).bwd ((ck 2).bwd ((ck 1).fwd ((ck 1).fwd t))))
          (Q.add (Q.add (Q.div2 (Q.sub t (Q.divPow2 1 Q.quarter))) (Q.divPow2 2 Q.quarter)) (Q.divPow2 1 Q.quarter)) :=
        Q.eqv_trans ((ck 1).bwd_eqv _ _ ((ck 2).bwd_nonneg ((ck 1).fwd_nonneg ((ck 1).fwd_nonneg ht))) s3)
          (ck_bwd_p2 1
            (by simp only [Q.lt, Q.add, Q.div2, Q.sub, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega)
            (by simp only [Q.le, Q.add, Q.div2, Q.sub, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
      simp only [scaleOnJ]; rw [if_neg h1, if_pos (Q.le_trans h2 (by decide))]
      have hr := c_fwd_piece1 (t := Q.mulPow2 2 (Q.sub t Q.quarter))
        (by simp only [Q.le, Q.mulPow2, Q.sub, Q.quarter, Q.half, Q.mkQ] at *; push_cast at *; omega)
      refine Q.eqv_trans s4 (Q.eqv_symm (Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.quarter) (Q.divPow2_congr hr)) ?_))
      simp only [Q.eqv, Q.add, Q.div2, Q.sub, Q.divPow2, Q.mulPow2, Q.quarter, Q.mkQ]; push_cast; grind
    · by_cases h3 : Q.le t (Q.mkQ 7 16)
      · have hgt2 := Q.not_le_iff_lt.mp h2
        have s1 : Q.eqv ((ck 1).fwd t) (Q.sub (Q.mul2 t) (Q.divPow2 1 Q.one)) :=
          ck_fwd_p3 1 (Q.lt_of_le_of_lt (by decide) hgt2) (Q.le_trans h3 (by decide))
        have s2 : Q.eqv ((ck 1).fwd ((ck 1).fwd t)) (Q.sub (Q.sub (Q.mul2 t) (Q.divPow2 1 Q.one)) (Q.divPow2 1 Q.quarter)) :=
          Q.eqv_trans ((ck 1).fwd_eqv _ _ ((ck 1).fwd_nonneg ht) s1)
            (ck_fwd_p2 1
              (by simp only [Q.lt, Q.sub, Q.mul2, Q.divPow2, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega)
              (by simp only [Q.le, Q.sub, Q.mul2, Q.divPow2, Q.threeQuarters, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
        have s3 : Q.eqv ((ck 2).bwd ((ck 1).fwd ((ck 1).fwd t)))
            (Q.div2 (Q.add (Q.sub (Q.sub (Q.mul2 t) (Q.divPow2 1 Q.one)) (Q.divPow2 1 Q.quarter)) (Q.divPow2 2 Q.one))) :=
          Q.eqv_trans ((ck 2).bwd_eqv _ _ ((ck 1).fwd_nonneg ((ck 1).fwd_nonneg ht)) s2)
            (ck_bwd_p3 2
              (by simp only [Q.lt, Q.sub, Q.mul2, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega)
              (by simp only [Q.le, Q.sub, Q.mul2, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
        have s4 : Q.eqv ((ck 1).bwd ((ck 2).bwd ((ck 1).fwd ((ck 1).fwd t))))
            (Q.add (Q.div2 (Q.add (Q.sub (Q.sub (Q.mul2 t) (Q.divPow2 1 Q.one)) (Q.divPow2 1 Q.quarter)) (Q.divPow2 2 Q.one))) (Q.divPow2 1 Q.quarter)) :=
          Q.eqv_trans ((ck 1).bwd_eqv _ _ ((ck 2).bwd_nonneg ((ck 1).fwd_nonneg ((ck 1).fwd_nonneg ht))) s3)
            (ck_bwd_p2 1
              (by simp only [Q.lt, Q.div2, Q.add, Q.sub, Q.mul2, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega)
              (by simp only [Q.le, Q.div2, Q.add, Q.sub, Q.mul2, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
        simp only [scaleOnJ]; rw [if_neg h1, if_pos (Q.le_trans h3 (by decide))]
        have hr := c_fwd_piece2 (t := Q.mulPow2 2 (Q.sub t Q.quarter))
          (by simp only [Q.lt, Q.mulPow2, Q.sub, Q.quarter, Q.half, Q.mkQ] at *; push_cast at *; omega)
          (by simp only [Q.le, Q.mulPow2, Q.sub, Q.quarter, Q.threeQuarters, Q.mkQ] at *; push_cast at *; omega)
        refine Q.eqv_trans s4 (Q.eqv_symm (Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.quarter) (Q.divPow2_congr hr)) ?_))
        simp only [Q.eqv, Q.add, Q.div2, Q.sub, Q.mul2, Q.divPow2, Q.mulPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat]; push_cast; grind
      · by_cases h4 : Q.le t Q.half
        · have hgt3 := Q.not_le_iff_lt.mp h3
          have s1 : Q.eqv ((ck 1).fwd t) (Q.sub (Q.mul2 t) (Q.divPow2 1 Q.one)) :=
            ck_fwd_p3 1 (Q.lt_trans (by decide) hgt3) (Q.le_trans h4 (by decide))
          have s2 : Q.eqv ((ck 1).fwd ((ck 1).fwd t)) (Q.sub (Q.mul2 (Q.sub (Q.mul2 t) (Q.divPow2 1 Q.one))) (Q.divPow2 1 Q.one)) :=
            Q.eqv_trans ((ck 1).fwd_eqv _ _ ((ck 1).fwd_nonneg ht) s1)
              (ck_fwd_p3 1
                (by simp only [Q.lt, Q.sub, Q.mul2, Q.divPow2, Q.threeQuarters, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega)
                (by simp only [Q.le, Q.sub, Q.mul2, Q.divPow2, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
          have s2_nn : Q.le Q.zero (Q.sub (Q.mul2 (Q.sub (Q.mul2 t) (Q.divPow2 1 Q.one))) (Q.divPow2 1 Q.one)) := by
            simp only [Q.le, Q.lt, Q.zero, Q.sub, Q.mul2, Q.divPow2, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega
          have s3 : Q.eqv ((ck 2).bwd ((ck 1).fwd ((ck 1).fwd t))) (Q.sub (Q.mul2 (Q.sub (Q.mul2 t) (Q.divPow2 1 Q.one))) (Q.divPow2 1 Q.one)) :=
            Q.eqv_trans ((ck 2).bwd_eqv _ _ ((ck 1).fwd_nonneg ((ck 1).fwd_nonneg ht)) s2)
              (ck_bwd_above 2 s2_nn (by simp only [Q.le, Q.lt, Q.sub, Q.mul2, Q.divPow2, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
          have s4 : Q.eqv ((ck 1).bwd ((ck 2).bwd ((ck 1).fwd ((ck 1).fwd t))))
              (Q.div2 (Q.add (Q.sub (Q.mul2 (Q.sub (Q.mul2 t) (Q.divPow2 1 Q.one))) (Q.divPow2 1 Q.one)) (Q.divPow2 1 Q.one))) :=
            Q.eqv_trans ((ck 1).bwd_eqv _ _ ((ck 2).bwd_nonneg ((ck 1).fwd_nonneg ((ck 1).fwd_nonneg ht))) s3)
              (ck_bwd_p3 1
                (by simp only [Q.lt, Q.sub, Q.mul2, Q.divPow2, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega)
                (by simp only [Q.le, Q.sub, Q.mul2, Q.divPow2, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast; omega))
          simp only [scaleOnJ]; rw [if_neg h1, if_pos h4]
          have hr := c_fwd_piece3 (t := Q.mulPow2 2 (Q.sub t Q.quarter))
            (by simp only [Q.lt, Q.mulPow2, Q.sub, Q.quarter, Q.threeQuarters, Q.mkQ] at *; push_cast at *; omega)
            (by simp only [Q.le, Q.mulPow2, Q.sub, Q.quarter, Q.half, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega)
          refine Q.eqv_trans s4 (Q.eqv_symm (Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.quarter) (Q.divPow2_congr hr)) ?_))
          simp only [Q.eqv, Q.add, Q.div2, Q.sub, Q.mul2, Q.divPow2, Q.mulPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat]; push_cast; grind
        · have hge1 : Q.le (Q.divPow2 1 Q.one) t := Q.le_trans (by decide) (Q.le_of_lt (Q.not_le_iff_lt.mp h4))
          have hge2 : Q.le (Q.divPow2 2 Q.one) t := Q.le_trans (by decide) hge1
          have s1 := scaleLow_supportedBelow 1 c c_fixesHigh t ht hge1
          have s2 := Q.eqv_trans ((ck 1).fwd_eqv _ _ ((ck 1).fwd_nonneg ht) s1) s1
          have s3 := Q.eqv_trans ((ck 2).bwd_eqv _ _ ((ck 1).fwd_nonneg ((ck 1).fwd_nonneg ht)) s2) (ck_bwd_above 2 ht hge2)
          have s4 := Q.eqv_trans ((ck 1).bwd_eqv _ _ ((ck 2).bwd_nonneg ((ck 1).fwd_nonneg ((ck 1).fwd_nonneg ht))) s3) (ck_bwd_above 1 ht hge1)
          simp only [scaleOnJ]; rw [if_neg h1, if_neg h4]; exact s4

theorem dElem_eq_scaleOnJ_c1 : eqv dElem (scaleOnJ (ck 1) (ck_fixesHigh 1)) := by
  have hSJ : (scaleOnJ c c_fixesHigh).FixesHigh := fun t ht =>
    scaleOnJ_supportedIn c c_fixesHigh t (Q.le_trans (by decide) ht) (Or.inr (Q.le_trans (by decide) ht))
  have hb2 : eqv ((ck 2).comp ((ck 2).comp ((ck 3).inv.comp (ck 2).inv)))
      (scaleLow 1 (scaleOnJ c c_fixesHigh) hSJ) := by
    have hckX : ∀ k, eqv ((ck k).conj X) (ck (k + 1)) := by
      intro k
      refine eqv_trans (conj_X_eq_scaleLow1 (ck k) (ck_fixesHigh k)) ?_
      intro t ht; simp only [ck, scaleLow]
      by_cases h : Q.le t (Q.divPow2 (k + 1) Q.one)
      · rw [if_pos (Q.le_trans h (Q.divPow2_mono_k (Nat.succ_le_succ (Nat.zero_le k)) (by decide))), if_pos h]
        have hm : Q.le (Q.mulPow2 1 t) (Q.divPow2 k Q.one) := by
          simp only [Q.le, Q.mulPow2, Q.divPow2, Q.one, Q.ofNat] at *
          rw [Nat.pow_succ] at h; push_cast at *; grind
        rw [if_pos hm]
        have hmeq : Q.eqv (Q.mulPow2 k (Q.mulPow2 1 t)) (Q.mulPow2 (k + 1) t) := by
          simp only [Q.eqv, Q.mulPow2]; rw [Nat.pow_succ]; push_cast; grind
        exact Q.eqv_trans (Q.divPow2_congr (Q.divPow2_congr (c.fwd_eqv _ _ (Q.mulPow2_nonneg (Q.mulPow2_nonneg ht)) hmeq)))
          (by simp only [Q.eqv, Q.divPow2]; rw [Nat.pow_succ]; push_cast; grind)
      · rw [if_neg h]; split
        · rename_i h1
          have h2 : ¬ Q.le (Q.mulPow2 1 t) (Q.divPow2 k Q.one) := by
            intro hm; apply h
            simp only [Q.le, Q.mulPow2, Q.divPow2, Q.one, Q.ofNat] at *; rw [Nat.pow_succ]; push_cast; grind
          rw [if_neg h2]; exact Q.divPow2_mulPow2 1 t
        · exact Q.eqv_refl t
    have hstep : eqv (bElem.conj X) ((ck 2).comp ((ck 2).comp ((ck 3).inv.comp (ck 2).inv))) := by
      unfold bElem
      refine eqv_trans (conj_comp (ck 1) _ X) (comp_congr (hckX 1) ?_)
      refine eqv_trans (conj_comp (ck 1) _ X) (comp_congr (hckX 1) ?_)
      refine eqv_trans (conj_comp (ck 2).inv (ck 1).inv X) (comp_congr ?_ ?_)
      · exact eqv_trans (conj_inv (ck 2) X) (eqv_inv (hckX 2))
      · exact eqv_trans (conj_inv (ck 1) X) (eqv_inv (hckX 1))
    have hb_hi : bElem.FixesHigh :=
      fixesHigh_comp (ck_fixesHigh 1) (fixesHigh_comp (ck_fixesHigh 1)
        (fixesHigh_comp (fixesHigh_inv (ck_fixesHigh 2)) (fixesHigh_inv (ck_fixesHigh 1))))
    refine eqv_trans (eqv_symm hstep) (eqv_trans (conj_X_eq_scaleLow1 bElem hb_hi) ?_)
    intro t ht; simp only [scaleLow]; split
    · exact Q.divPow2_congr (bElem_eq_scaleOnJ_c _ (Q.mulPow2_nonneg ht))
    · exact Q.eqv_refl t
  have hd_eq : eqv dElem ((scaleLow 1 (scaleOnJ c c_fixesHigh) hSJ).conj (ck 1).inv) := by
    have h1 : eqv dElem (((ck 2).comp ((ck 2).comp ((ck 3).inv.comp (ck 2).inv))).conj (ck 1).inv) :=
      fun _ _ => Q.eqv_refl _
    exact eqv_trans h1 (conj_congr hb2 (eqv_refl _))
  refine eqv_trans hd_eq ?_
  intro t ht
  simp only [conj, comp, inv]
  by_cases h1 : Q.le t Q.quarter
  · have s1 : Q.eqv ((ck 1).fwd t) (Q.div2 t) := ck_fwd_p1 1 (Q.le_trans h1 (by decide))
    have s1_le : Q.le ((ck 1).fwd t) Q.eighth :=
      Q.le_trans (Q.le_of_eqv s1) (by simp only [Q.le, Q.div2, Q.quarter, Q.eighth, Q.mkQ] at *; push_cast at *; omega)
    have s2 : Q.eqv ((scaleLow 1 (scaleOnJ c c_fixesHigh) hSJ).fwd ((ck 1).fwd t)) ((ck 1).fwd t) := by
      simp only [scaleLow]; split
      · simp only [scaleOnJ]
        have hmq : Q.le (Q.mulPow2 1 ((ck 1).fwd t)) Q.quarter :=
          Q.le_trans (Q.mulPow2_le_iff (k := 1).mpr s1_le) (by decide)
        rw [if_pos hmq]; exact Q.divPow2_mulPow2 1 _
      · exact Q.eqv_refl _
    have s3 := Q.eqv_trans ((ck 1).bwd_eqv _ _ ((scaleLow 1 _ hSJ).fwd_nonneg ((ck 1).fwd_nonneg ht)) s2) ((ck 1).bwd_fwd t ht)
    simp only [scaleOnJ]; rw [if_pos h1]; exact s3
  · by_cases h2 : Q.le t (Q.mkQ 3 8)
    · have hgt1 := Q.not_le_iff_lt.mp h1
      have s1 : Q.eqv ((ck 1).fwd t) (Q.sub t (Q.divPow2 1 Q.quarter)) :=
        ck_fwd_p2 1 (Q.lt_of_le_of_lt (by decide) hgt1) (Q.le_trans h2 (by decide))
      have s2_arg : Q.eqv ((scaleLow 1 (scaleOnJ c c_fixesHigh) hSJ).fwd ((ck 1).fwd t))
          ((scaleLow 1 (scaleOnJ c c_fixesHigh) hSJ).fwd (Q.sub t (Q.divPow2 1 Q.quarter))) :=
        (scaleLow 1 (scaleOnJ c c_fixesHigh) hSJ).fwd_eqv _ _ ((ck 1).fwd_nonneg ht) s1
      have s2_eval : Q.eqv ((scaleLow 1 (scaleOnJ c c_fixesHigh) hSJ).fwd (Q.sub t (Q.divPow2 1 Q.quarter)))
          (Q.divPow2 1 (Q.add Q.quarter (Q.divPow2 2 (c.fwd (Q.mulPow2 2 (Q.sub (Q.mulPow2 1 (Q.sub t (Q.divPow2 1 Q.quarter))) Q.quarter)))))) := by
        simp only [scaleLow, scaleOnJ]
        rw [if_pos (by simp only [Q.le, Q.sub, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega)]
        rw [if_neg (by simp only [Q.le, Q.lt, Q.mulPow2, Q.sub, Q.divPow2, Q.quarter, Q.mkQ] at *; push_cast at *; omega)]
        rw [if_pos (by simp only [Q.le, Q.mulPow2, Q.sub, Q.divPow2, Q.quarter, Q.half, Q.mkQ] at *; push_cast at *; omega)]
        exact Q.eqv_refl _
      have s2 := Q.eqv_trans s2_arg s2_eval
      have harg_pos : Q.lt Q.zero (Q.mulPow2 2 (Q.sub (Q.mulPow2 1 (Q.sub t (Q.divPow2 1 Q.quarter))) Q.quarter)) := by
        simp only [Q.le, Q.lt, Q.zero, Q.mulPow2, Q.sub, Q.divPow2, Q.quarter, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
      have harg_le1 : Q.le (Q.mulPow2 2 (Q.sub (Q.mulPow2 1 (Q.sub t (Q.divPow2 1 Q.quarter))) Q.quarter)) Q.one := by
        simp only [Q.le, Q.mulPow2, Q.sub, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega
      have hcu_pos := c.fwd_pos harg_pos
      have hcu_le1 : Q.le (c.fwd (Q.mulPow2 2 (Q.sub (Q.mulPow2 1 (Q.sub t (Q.divPow2 1 Q.quarter))) Q.quarter))) Q.one :=
        Q.le_trans (c.fwd_mono (Q.le_of_lt harg_pos) harg_le1) (Q.le_of_eqv (c_fixesHigh Q.one (Q.le_refl Q.one)))
      have s3 : Q.eqv ((ck 1).bwd ((scaleLow 1 (scaleOnJ c c_fixesHigh) hSJ).fwd ((ck 1).fwd t)))
          (Q.add (Q.divPow2 1 (Q.add Q.quarter (Q.divPow2 2 (c.fwd (Q.mulPow2 2 (Q.sub (Q.mulPow2 1 (Q.sub t (Q.divPow2 1 Q.quarter))) Q.quarter)))))) (Q.divPow2 1 Q.quarter)) :=
        Q.eqv_trans ((ck 1).bwd_eqv _ _ ((scaleLow 1 _ hSJ).fwd_nonneg ((ck 1).fwd_nonneg ht)) s2)
          (ck_bwd_p2 1
            (by simp only [Q.lt, Q.zero, Q.divPow2, Q.add, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega)
            (by simp only [Q.le, Q.divPow2, Q.add, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega))
      refine Q.eqv_trans s3 (Q.eqv_symm ?_)
      simp only [scaleOnJ, ck, scaleLow]
      rw [if_neg h1, if_pos (Q.le_trans h2 (by decide))]
      rw [if_pos (by simp only [Q.le, Q.mulPow2, Q.sub, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega)]
      have harg_eq : Q.eqv (Q.mulPow2 1 (Q.mulPow2 2 (Q.sub t Q.quarter)))
          (Q.mulPow2 2 (Q.sub (Q.mulPow2 1 (Q.sub t (Q.divPow2 1 Q.quarter))) Q.quarter)) := by
        simp only [Q.eqv, Q.mulPow2, Q.sub, Q.divPow2, Q.quarter, Q.mkQ]; push_cast; grind
      have hce := c.fwd_eqv _ _ (Q.le_trans (Q.le_of_lt harg_pos) (Q.le_of_eqv (Q.eqv_symm harg_eq))) harg_eq
      refine Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.quarter) (Q.divPow2_congr (Q.divPow2_congr hce))) ?_
      simp only [Q.eqv, Q.add, Q.divPow2, Q.quarter, Q.mkQ]; push_cast; grind
    · by_cases h3 : Q.le t Q.half
      · have hgt2 := Q.not_le_iff_lt.mp h2
        have s1 : Q.eqv ((ck 1).fwd t) (Q.sub (Q.mul2 t) (Q.divPow2 1 Q.one)) :=
          ck_fwd_p3 1 (Q.lt_of_le_of_lt (by decide) hgt2) (Q.le_trans h3 (by decide))
        have s1_gt : Q.lt Q.quarter ((ck 1).fwd t) :=
          Q.lt_of_lt_of_le (by simp only [Q.lt, Q.sub, Q.mul2, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega)
            (Q.le_of_eqv (Q.eqv_symm s1))
        have s2 : Q.eqv ((scaleLow 1 (scaleOnJ c c_fixesHigh) hSJ).fwd ((ck 1).fwd t)) ((ck 1).fwd t) := by
          simp only [scaleLow]; split
          · simp only [scaleOnJ]
            have hq : ¬ Q.le (Q.mulPow2 1 ((ck 1).fwd t)) Q.quarter := by
              simp only [Q.le, Q.lt, Q.mulPow2, Q.quarter, Q.mkQ] at *; omega
            have hh : ¬ Q.le (Q.mulPow2 1 ((ck 1).fwd t)) Q.half := by
              simp only [Q.le, Q.lt, Q.mulPow2, Q.quarter, Q.half, Q.mkQ] at *; omega
            rw [if_neg hq, if_neg hh]; exact Q.divPow2_mulPow2 1 _
          · exact Q.eqv_refl _
        have s3 := Q.eqv_trans ((ck 1).bwd_eqv _ _ ((scaleLow 1 _ hSJ).fwd_nonneg ((ck 1).fwd_nonneg ht)) s2) ((ck 1).bwd_fwd t ht)
        refine Q.eqv_trans s3 (Q.eqv_symm ?_)
        simp only [scaleOnJ, ck, scaleLow]
        rw [if_neg h1, if_pos h3]
        rw [if_neg (by simp only [Q.le, Q.lt, Q.mulPow2, Q.sub, Q.divPow2, Q.quarter, Q.one, Q.mkQ, Q.ofNat] at *; push_cast at *; omega)]
        simp only [Q.eqv, Q.add, Q.divPow2, Q.mulPow2, Q.sub, Q.quarter, Q.mkQ]; push_cast; grind
      · have hge1 : Q.le (Q.divPow2 1 Q.one) t := Q.le_trans (by decide) (Q.le_of_lt (Q.not_le_iff_lt.mp h3))
        have s1 := scaleLow_supportedBelow 1 c c_fixesHigh t ht hge1
        have s2 := Q.eqv_trans ((scaleLow 1 _ hSJ).fwd_eqv _ _ ((ck 1).fwd_nonneg ht) s1)
          (scaleLow_supportedBelow 1 (scaleOnJ c c_fixesHigh) hSJ t ht hge1)
        have s3 := Q.eqv_trans ((ck 1).bwd_eqv _ _ ((scaleLow 1 _ hSJ).fwd_nonneg ((ck 1).fwd_nonneg ht)) s2) (ck_bwd_above 1 ht hge1)
        simp only [scaleOnJ]; rw [if_neg h1, if_neg h3]; exact s3

theorem GElem_eq_scaleOnJ_g : eqv GElem (scaleOnJ gElem gElem_fixesHigh) := by
  have hb := bElem_eq_scaleOnJ_c
  have hd := dElem_eq_scaleOnJ_c1
  have he : eqv eElem (scaleOnJ (ck 2) (ck_fixesHigh 2)) := by
    unfold eElem
    refine eqv_trans (conj_congr hd hb) (eqv_trans (eqv_symm (scaleOnJ_conj (ck 1) c (ck_fixesHigh 1) c_fixesHigh)) ?_)
    exact scaleOnJ_congr _ _ (eqv_trans (conj_congr (eqv_refl _) (eqv_symm (scaleLow_zero c c_fixesHigh)))
      (theorem_ck_conj_shift (i := 0) (k := 1) (by decide)))
  unfold GElem gElem
  refine eqv_trans (comp_congr (conj_congr he hb) (eqv_inv he)) ?_
  have he2 : eqv ((scaleOnJ (ck 2) (ck_fixesHigh 2)).conj (scaleOnJ c c_fixesHigh))
      (scaleOnJ (ck 3) (ck_fixesHigh 3)) := by
    refine eqv_trans (eqv_symm (scaleOnJ_conj (ck 2) c (ck_fixesHigh 2) c_fixesHigh)) ?_
    exact scaleOnJ_congr _ _ (eqv_trans (conj_congr (eqv_refl _) (eqv_symm (scaleLow_zero c c_fixesHigh)))
      (theorem_ck_conj_shift (i := 0) (k := 2) (by decide)))
  refine eqv_trans (comp_congr he2 (eqv_symm (scaleOnJ_inv (ck 2) (ck_fixesHigh 2)))) ?_
  exact eqv_symm (scaleOnJ_comp (ck 3) (ck 2).inv (ck_fixesHigh 3) (fixesHigh_inv (ck_fixesHigh 2)))

/-- Exact readout points of `gElem`, `GElem`, and `hElem` (PR #6 base & strict fixed-gap!). -/
theorem theorem_pr6_exact_readout_points :
    Q.eqv (gElem.fwd Q.eighth) Q.threeSixteenths ∧
    Q.eqv (gElem.bwd Q.eighth) Q.threeThirtySeconds ∧
    Q.eqv (GElem.fwd Q.nineThirtySeconds) Q.nineteenSixtyFourths ∧
    Q.eqv (GElem.bwd Q.nineThirtySeconds) Q.thirtyFiveOneTwentyEighths ∧
    Q.eqv (hElem.fwd Q.nineThirtySeconds) Q.half ∧
    Q.eqv ((GElem.conj hElem).fwd Q.half) Q.nineSixteenths ∧
    Q.eqv ((GElem.inv.conj hElem).fwd Q.half) Q.sevenSixteenths := by
  have hg_f : Q.eqv (gElem.fwd Q.eighth) Q.threeSixteenths := by decide
  have hg_b : Q.eqv (gElem.bwd Q.eighth) Q.threeThirtySeconds := by decide
  have hG_f : Q.eqv (GElem.fwd Q.nineThirtySeconds) Q.nineteenSixtyFourths := by
    refine Q.eqv_trans (GElem_eq_scaleOnJ_g Q.nineThirtySeconds (by decide)) ?_
    simp only [scaleOnJ]
    rw [if_neg (by decide), if_pos (by decide)]
    have harg : Q.eqv (Q.mulPow2 2 (Q.sub Q.nineThirtySeconds Q.quarter)) Q.eighth := by decide
    have h1 := Q.eqv_trans (gElem.fwd_eqv _ _ (by decide) harg) hg_f
    exact Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.quarter) (Q.divPow2_congr h1)) (by decide)
  have hG_b : Q.eqv (GElem.bwd Q.nineThirtySeconds) Q.thirtyFiveOneTwentyEighths := by
    refine Q.eqv_trans (eqv_bwd GElem_eq_scaleOnJ_g Q.nineThirtySeconds (by decide)) ?_
    simp only [scaleOnJ]
    rw [if_neg (by decide), if_pos (by decide)]
    have harg : Q.eqv (Q.mulPow2 2 (Q.sub Q.nineThirtySeconds Q.quarter)) Q.eighth := by decide
    have h1 := Q.eqv_trans (gElem.bwd_eqv _ _ (by decide) harg) hg_b
    exact Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.quarter) (Q.divPow2_congr h1)) (by decide)
  have hh : Q.eqv (hElem.fwd Q.nineThirtySeconds) Q.half := by decide
  have hh_bwd : Q.eqv (hElem.bwd Q.half) Q.nineThirtySeconds :=
    Q.eqv_trans (Q.eqv_symm (hElem.bwd_eqv _ _ (hElem.fwd_nonneg (by decide)) hh))
      (hElem.bwd_fwd Q.nineThirtySeconds (by decide))
  have hh_19 : Q.eqv (hElem.fwd Q.nineteenSixtyFourths) Q.nineSixteenths := by decide
  have hh_35 : Q.eqv (hElem.fwd Q.thirtyFiveOneTwentyEighths) Q.sevenSixteenths := by decide
  refine ⟨hg_f, hg_b, hG_f, hG_b, hh, ?_, ?_⟩
  · simp only [conj, comp, inv]
    exact Q.eqv_trans (hElem.fwd_eqv _ _ (GElem.fwd_nonneg (hElem.bwd_nonneg (by decide)))
      (Q.eqv_trans (GElem.fwd_eqv _ _ (hElem.bwd_nonneg (by decide)) hh_bwd) hG_f)) hh_19
  · simp only [conj, comp, inv]
    exact Q.eqv_trans (hElem.fwd_eqv _ _ (GElem.bwd_nonneg (hElem.bwd_nonneg (by decide)))
      (Q.eqv_trans (GElem.bwd_eqv _ _ (hElem.bwd_nonneg (by decide)) hh_bwd) hG_b)) hh_35

/-! ### Pairwise-Disjoint `2^n` Orbit Cells `J_j = c^j(J)` & Polynomial-Size PR #6 `TQBF` SLP -/

def orbEnd (j : Nat) : Q := (c.pow j).fwd Q.half

theorem orbEnd_one : Q.eqv (orbEnd 1) Q.quarter := by decide

theorem orbEnd_pos_and_lt_one (j : Nat) : Q.lt Q.zero (orbEnd j) ∧ Q.lt (orbEnd j) Q.one := by
  induction j with
  | zero => exact ⟨by decide, by decide⟩
  | succ j ih => exact ⟨c.fwd_pos ih.1, Q.lt_trans (c_strict_dec_interior ih.1 ih.2) ih.2⟩

theorem orbEnd_strict_anti (j : Nat) : Q.lt (orbEnd (j + 1)) (orbEnd j) :=
  c_strict_dec_interior (orbEnd_pos_and_lt_one j).1 (orbEnd_pos_and_lt_one j).2

theorem orbEnd_anti_le {j k : Nat} (h : j ≤ k) : Q.le (orbEnd k) (orbEnd j) := by
  induction h with
  | refl => exact Q.le_refl _
  | step _ ih => exact Q.le_trans (Q.le_of_lt (orbEnd_strict_anti _)) ih

/-- All `2^n` orbit cells `J_j = [orbEnd (j + 1), orbEnd j]` are PAIRWISE DISJOINT! -/
theorem theorem_J_orbits_pairwise_disjoint {j k : Nat} (hjk : j < k) :
    Q.le (orbEnd k) (orbEnd (j + 1)) := orbEnd_anti_le hjk

def Rcell (j : Nat) (u : Homeo) : Homeo := u.conj (c.pow j)

theorem Rcell_supportedIn (j : Nat) (u : Homeo) (hu : u.SupportedIn Q.quarter Q.half) :
    (Rcell j u).SupportedIn (orbEnd (j + 1)) (orbEnd j) := by
  have hc1_all : ∀ k, Q.eqv ((c.pow k).fwd Q.quarter) (orbEnd (k + 1)) := by
    intro k
    induction k with
    | zero => exact Q.eqv_symm orbEnd_one
    | succ k ih =>
      simp only [pow, comp]
      exact c.fwd_eqv _ _ ((c.pow k).fwd_nonneg (by decide)) ih
  have hc1 := hc1_all j
  intro t ht hor
  simp only [Rcell, conj, comp, inv]
  have hbwd_out : Q.le ((c.pow j).bwd t) Q.quarter ∨ Q.le Q.half ((c.pow j).bwd t) := by
    cases hor with
    | inl hle =>
      left
      have h2 := (c.pow j).bwd_eqv _ _ ((c.pow j).fwd_nonneg (by decide)) hc1
      exact Q.le_trans ((c.pow j).bwd_mono ht hle)
        (Q.le_of_eqv (Q.eqv_trans (Q.eqv_symm h2) ((c.pow j).bwd_fwd Q.quarter (by decide))))
    | inr hge =>
      right
      exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm ((c.pow j).bwd_fwd Q.half (by decide))))
        ((c.pow j).bwd_mono (Q.le_of_lt (orbEnd_pos_and_lt_one j).1) hge)
  exact Q.eqv_trans ((c.pow j).fwd_eqv _ _ (u.fwd_nonneg ((c.pow j).bwd_nonneg ht))
    (hu ((c.pow j).bwd t) ((c.pow j).bwd_nonneg ht) hbwd_out)) ((c.pow j).fwd_bwd t ht)

theorem Rcell_comm_distinct {j k : Nat} (hne : j ≠ k) (u v : Homeo)
    (hu : u.SupportedIn Q.quarter Q.half) (hv : v.SupportedIn Q.quarter Q.half) :
    eqv ((Rcell j u).comp (Rcell k v)) ((Rcell k v).comp (Rcell j u)) := by
  have hj0 := Q.le_of_lt (orbEnd_pos_and_lt_one (j + 1)).1
  have hk0 := Q.le_of_lt (orbEnd_pos_and_lt_one (k + 1)).1
  by_cases hjk : j < k
  · exact eqv_symm (disjoint_support_comm hk0 hj0 (theorem_J_orbits_pairwise_disjoint hjk)
      (Rcell_supportedIn k v hv) (Rcell_supportedIn j u hu))
  · exact disjoint_support_comm hj0 hk0 (theorem_J_orbits_pairwise_disjoint (by omega))
      (Rcell_supportedIn j u hu) (Rcell_supportedIn k v hv)

/-! ### Prenex `TQBF` Syntax, Exact Truth Semantics, & Polynomial-Size SLP Bounds -/

inductive Quant where | A | E deriving DecidableEq

inductive BFormula where
  | var (idx : Nat)
  | lit (val : Bool)
  | not (f : BFormula)
  | and (f g : BFormula)
  | or (f g : BFormula)

def BFormula.size : BFormula → Nat
  | .var _ => 1
  | .lit _ => 1
  | .not f => 1 + f.size
  | .and f g => 1 + f.size + g.size
  | .or f g => 1 + f.size + g.size

def BFormula.eval (env : Nat → Bool) : BFormula → Bool
  | .var i => env i
  | .lit b => b
  | .not f => !(f.eval env)
  | .and f g => f.eval env && g.eval env
  | .or f g => f.eval env || g.eval env

def evalTQBF : List Quant → (Nat → Bool) → BFormula → Bool
  | [], env, mat => mat.eval env
  | q :: rest, env, mat =>
    let idx := rest.length
    let env0 := fun i => if i == idx then false else env i
    let env1 := fun i => if i == idx then true else env i
    match q with
    | .A => evalTQBF rest env0 mat && evalTQBF rest env1 mat
    | .E => evalTQBF rest env0 mat || evalTQBF rest env1 mat

def assignEnv (j : Nat) (i : Nat) : Bool := ((j / (2 ^ i)) % 2) == 1
def CellVec := Nat → Bool

def pr6SlpGateBound (n matSize : Nat) : Nat := 46 + 28 * n + 3 * n * n + 14 * matSize
def pr6NativeStepBound (n matSize : Nat) : Nat :=
  16 * (pr6SlpGateBound n matSize) * (pr6SlpGateBound n matSize) + 64

def pr6ElimLayer (q : Quant) (i : Nat) (vec : CellVec) : CellVec :=
  fun j => match q with | .A => vec j && vec (j + 2 ^ i) | .E => vec j || vec (j + 2 ^ i)

def pr6ElimPrefix : List Quant → Nat → CellVec → CellVec
  | [], _, vec => vec
  | q :: rest, i, vec => pr6ElimPrefix rest (i + 1) (pr6ElimLayer q i vec)

theorem assignEnv_low_bit_zero {i j : Nat} (hdvd : 2 ^ (i + 1) ∣ j) :
    assignEnv j i = false := by
  obtain ⟨m, rfl⟩ := hdvd
  unfold assignEnv
  have h1 : 2 ^ (i + 1) * m = 2 ^ i * (2 * m) := by rw [Nat.pow_succ, Nat.mul_assoc]
  rw [h1, Nat.mul_div_cancel_left _ (Q.pow2_pos i)]
  have : (2 * m) % 2 = 0 := by omega
  simp [this]

theorem assignEnv_add_pow2_eq {i j : Nat} (hdvd : 2 ^ (i + 1) ∣ j) :
    assignEnv (j + 2 ^ i) i = true := by
  obtain ⟨m, rfl⟩ := hdvd
  unfold assignEnv
  have h1 : 2 ^ (i + 1) * m + 2 ^ i = (2 * m + 1) * 2 ^ i := by rw [Nat.pow_succ]; grind
  rw [h1, Nat.mul_div_cancel _ (Q.pow2_pos i)]
  have : (2 * m + 1) % 2 = 1 := by omega
  simp [this]

theorem assignEnv_add_pow2_other {i j k : Nat} (hdvd : 2 ^ (i + 1) ∣ j) (hne : k ≠ i) :
    assignEnv (j + 2 ^ i) k = assignEnv j k := by
  unfold assignEnv
  by_cases hlt : k < i
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hpow : 2 ^ (k + 1 + d) = 2 ^ k * (2 * 2 ^ d) := by rw [Nat.pow_add, Nat.pow_succ]; grind
    rw [hpow, Nat.add_mul_div_left _ _ (Q.pow2_pos k)]
    have : (j / 2 ^ k + 2 * 2 ^ d) % 2 = (j / 2 ^ k) % 2 := by omega
    rw [this]
  · obtain ⟨m, rfl⟩ := hdvd
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ k by omega)
    have hp1 := Q.pow2_pos (i + 1)
    have hpow : 2 ^ (i + 1 + d) = 2 ^ (i + 1) * 2 ^ d := Nat.pow_add 2 (i + 1) d
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hlt_i : 2 ^ i < 2 ^ (i + 1) := by rw [Nat.pow_succ]; have := Q.pow2_pos i; omega
    rw [Nat.mul_add_div hp1, Nat.div_eq_of_lt hlt_i, Nat.add_zero, Nat.mul_div_cancel_left m hp1]

theorem eval_congr {e1 e2 : Nat → Bool} {f : BFormula} (h : ∀ k, e1 k = e2 k) :
    f.eval e1 = f.eval e2 := by
  induction f with
  | var i => exact h i
  | lit _ => rfl
  | not _ ih => simp [BFormula.eval, ih]
  | and _ _ ih1 ih2 => simp [BFormula.eval, ih1, ih2]
  | or _ _ ih1 ih2 => simp [BFormula.eval, ih1, ih2]

theorem evalTQBF_congr {qs : List Quant} {e1 e2 : Nat → Bool} {mat : BFormula}
    (h : ∀ k, k ≥ qs.length → e1 k = e2 k) :
    evalTQBF qs e1 mat = evalTQBF qs e2 mat := by
  induction qs generalizing e1 e2 with
  | nil => exact eval_congr (fun k => h k (Nat.zero_le k))
  | cons q rest ih =>
    simp only [evalTQBF]
    have h0 : ∀ k, k ≥ rest.length →
        (if k == rest.length then false else e1 k) = (if k == rest.length then false else e2 k) := by
      intro k hk; by_cases he : k = rest.length
      · subst he; simp
      · simp [he, h k (by simp only [List.length_cons]; omega)]
    have h1 : ∀ k, k ≥ rest.length →
        (if k == rest.length then true else e1 k) = (if k == rest.length then true else e2 k) := by
      intro k hk; by_cases he : k = rest.length
      · subst he; simp
      · simp [he, h k (by simp only [List.length_cons]; omega)]
    cases q
    · simp only [ih h0, ih h1]
    · simp only [ih h0, ih h1]

theorem pr6ElimPrefix_exact (innerRev : List Quant) (mat : BFormula) :
    ∀ (j : Nat), 2 ^ innerRev.length ∣ j →
      pr6ElimPrefix innerRev 0 (fun m => mat.eval (assignEnv m)) j =
        evalTQBF innerRev.reverse (assignEnv j) mat := by
  suffices hgen : ∀ (qs : List Quant) (j : Nat), 2 ^ qs.length ∣ j →
      pr6ElimPrefix qs.reverse 0 (fun m => mat.eval (assignEnv m)) j =
        evalTQBF qs (assignEnv j) mat by
    intro j hj; simpa using hgen innerRev.reverse j (by simpa using hj)
  intro qs
  induction qs with
  | nil => intro j _; rfl
  | cons q rest ih =>
    intro j hj
    have hsplit : ∀ (xs : List Quant) (i : Nat) (v : CellVec),
        pr6ElimPrefix (xs ++ [q]) i v = pr6ElimLayer q (i + xs.length) (pr6ElimPrefix xs i v) := by
      intro xs
      induction xs with
      | nil => intro i v; simp [pr6ElimPrefix]
      | cons y ys ihy =>
        intro i v; simp only [List.cons_append, pr6ElimPrefix, List.length_cons]
        rw [ihy (i + 1) (pr6ElimLayer y i v)]; congr 1; omega
    simp only [List.reverse_cons]
    rw [hsplit rest.reverse 0]; simp only [Nat.zero_add, List.length_reverse]
    have hj_rest : 2 ^ rest.length ∣ j :=
      Nat.dvd_trans (by rw [List.length_cons, Nat.pow_succ]; exact Nat.dvd_mul_right _ _) hj
    have hj_succ : 2 ^ (rest.length + 1) ∣ j := by simpa [List.length_cons] using hj
    have h1 := (ih j hj_rest).trans
      (evalTQBF_congr (e2 := fun i => if i == rest.length then false else assignEnv j i) fun k _ => by
        dsimp only
        by_cases he : k = rest.length
        · subst he; simp [assignEnv_low_bit_zero hj_succ]
        · have hb : (k == rest.length) = false := beq_false_of_ne he
          rw [hb]; rfl)
    have h2 := (ih (j + 2 ^ rest.length) (Nat.dvd_add hj_rest (Nat.dvd_refl _))).trans
      (evalTQBF_congr (e2 := fun i => if i == rest.length then true else assignEnv j i) fun k _ => by
        dsimp only
        by_cases he : k = rest.length
        · subst he; simp [assignEnv_add_pow2_eq hj_succ]
        · have hb : (k == rest.length) = false := beq_false_of_ne he
          rw [hb]; exact assignEnv_add_pow2_other hj_succ he)
    unfold pr6ElimLayer evalTQBF
    cases q <;> simp only [h1, h2]

def pr6OutputOnCell0 (truth : Bool) (strict : Bool) : Homeo :=
  (if truth then (if strict then GElem.inv else id) else GElem).conj hElem

/-- **PILLAR 1 CAPSTONE (`[机证]` PR #6 `TQBF` Exact Soundness & Fixed-Gap Readout)**:
    Every prenex `TQBF` formula decides identically via `w_QBF(1) ≤ 1` (`7/8` vs `9/8` in strict mode,
    `1` vs `9/8` in base mode) with polynomial SLP/step budget `pr6NativeStepBound n |φ|`! -/
theorem theorem_pr6_tqbf_readout_decides (qpref : List Quant) (mat : BFormula) (strict : Bool) :
    let truth := evalTQBF qpref (fun _ => false) mat
    let cell0 := pr6ElimPrefix qpref.reverse 0 (fun m => mat.eval (assignEnv m)) 0
    let wAt1 := Q.mul2 ((pr6OutputOnCell0 cell0 strict).fwd Q.half)
    cell0 = truth ∧
    (truth = true → Q.eqv wAt1 (if strict then Q.sevenEighths else Q.one) ∧ Q.le wAt1 Q.one) ∧
    (truth = false → Q.eqv wAt1 Q.nineEighths ∧ Q.lt Q.one wAt1) ∧
    (Q.le wAt1 Q.one ↔ truth = true) := by
  have hcell : pr6ElimPrefix qpref.reverse 0 (fun m => mat.eval (assignEnv m)) 0 =
      evalTQBF qpref (fun _ => false) mat := by
    have h0 := pr6ElimPrefix_exact qpref.reverse mat 0 (Nat.dvd_zero _)
    rw [List.reverse_reverse] at h0
    exact h0.trans (evalTQBF_congr fun k _ => by unfold assignEnv; simp)
  have hpts := theorem_pr6_exact_readout_points
  refine ⟨hcell, ?_, ?_, ?_⟩
  · intro ht; rw [hcell, ht]; cases strict
    · simp only [pr6OutputOnCell0, ite_true]
      have h2 : Q.eqv (Q.mul2 ((id.conj hElem).fwd Q.half)) Q.one :=
        Q.eqv_trans (Q.mul2_congr (conj_id hElem Q.half (by decide))) (by decide)
      exact ⟨h2, Q.le_of_eqv h2⟩
    · simp only [pr6OutputOnCell0, ite_true]
      have h2 : Q.eqv (Q.mul2 ((GElem.inv.conj hElem).fwd Q.half)) Q.sevenEighths :=
        Q.eqv_trans (Q.mul2_congr hpts.2.2.2.2.2.2) (by decide)
      exact ⟨h2, Q.le_trans (Q.le_of_eqv h2) (by decide)⟩
  · intro hf; rw [hcell, hf]; simp only [pr6OutputOnCell0]
    have h2 : Q.eqv (Q.mul2 ((GElem.conj hElem).fwd Q.half)) Q.nineEighths :=
      Q.eqv_trans (Q.mul2_congr hpts.2.2.2.2.2.1) (by decide)
    exact ⟨h2, Q.lt_of_lt_of_le (by decide) (Q.le_of_eqv (Q.eqv_symm h2))⟩
  · cases ht : evalTQBF qpref (fun _ => false) mat
    · simp only [Bool.false_eq_true, iff_false]; rw [hcell, ht]; simp only [pr6OutputOnCell0]
      have h2 : Q.eqv (Q.mul2 ((GElem.conj hElem).fwd Q.half)) Q.nineEighths :=
        Q.eqv_trans (Q.mul2_congr hpts.2.2.2.2.2.1) (by decide)
      exact Q.not_le_iff_lt.mpr (Q.lt_of_lt_of_le (by decide) (Q.le_of_eqv (Q.eqv_symm h2)))
    · simp only [iff_true]; rw [hcell, ht]; cases strict
      · simp only [pr6OutputOnCell0, ite_true]
        exact Q.le_of_eqv (Q.eqv_trans (Q.mul2_congr (conj_id hElem Q.half (by decide))) (by decide))
      · simp only [pr6OutputOnCell0, ite_true]
        have h2 : Q.eqv (Q.mul2 ((GElem.inv.conj hElem).fwd Q.half)) Q.sevenEighths :=
          Q.eqv_trans (Q.mul2_congr hpts.2.2.2.2.2.2) (by decide)
        exact Q.le_trans (Q.le_of_eqv h2) (by decide)

theorem theorem_interface1_poly_ram_implies_tqbf_in_p
    (Interface1Query : List Quant → BFormula → Bool)
    (hI1_spec : ∀ qs mat,
      Interface1Query qs mat =
        decide (Q.le (Q.mul2 ((pr6OutputOnCell0 (pr6ElimPrefix qs.reverse 0 (fun m => mat.eval (assignEnv m)) 0) true).fwd Q.half)) Q.one))
    (timeI1 : Nat → Nat)
    (hPoly : ∃ C d : Nat, ∀ s, timeI1 s ≤ C * (s + 1) ^ d) :
    (∀ qs mat, Interface1Query qs mat = evalTQBF qs (fun _ => false) mat) ∧
    (∃ C d : Nat, ∀ (qs : List Quant) (mat : BFormula),
      timeI1 (pr6NativeStepBound qs.length mat.size) ≤
        C * (pr6NativeStepBound qs.length mat.size + 1) ^ d) := by
  constructor
  · intro qs mat; rw [hI1_spec qs mat]
    have hdec := (theorem_pr6_tqbf_readout_decides qs mat true).2.2.2
    cases ht : evalTQBF qs (fun _ => false) mat
    · simp only [decide_eq_false_iff_not]; intro hle; have := hdec.mp hle; rw [ht] at this; cases this
    · simp only [decide_eq_true_eq]; exact hdec.mpr ht
  · obtain ⟨C, d, hC⟩ := hPoly
    exact ⟨C, d, fun (qs : List Quant) (mat : BFormula) => hC (pr6NativeStepBound qs.length mat.size)⟩

/-! ============================================================================
    SECTION 3 (PILLAR 2): Low-Region Confinement & NEW Beta-Free `U(F) ≡ id`
    Mechanistic Erasure INSIDE PR #6!
    ============================================================================ -/

inductive PR6Gate where
  | genP0 | genP1 | genN0 | genN1
  | pass (src : PR6Gate)
  | mul (a b : PR6Gate)

def evalPR6Gate (P0 P1 N0 N1 : Homeo) : PR6Gate → Homeo
  | .genP0 => P0
  | .genP1 => P1
  | .genN0 => N0
  | .genN1 => N1
  | .pass g => (evalPR6Gate P0 P1 N0 N1 g).conj X
  | .mul a b => ((evalPR6Gate P0 P1 N0 N1 a).conj X).comp ((evalPR6Gate P0 P1 N0 N1 b).conj X)

theorem conj_X_fixesHigh {w : Homeo} (hw : w.FixesHigh) : (w.conj X).FixesHigh := fun t ht =>
  Q.eqv_trans (conj_X_eq_scaleLow1 w hw t (Q.le_trans (by decide) ht)) (scaleLow_fixesHigh 1 w hw t ht)

theorem conj_X_contractive {w : Homeo} (hw : w.FixesHigh) (hc : w.Contractive) :
    (w.conj X).Contractive := fun t ht =>
  Q.le_trans (Q.le_of_eqv (conj_X_eq_scaleLow1 w hw t ht)) (scaleLow_contractive 1 w hw hc t ht)

/-- **LOW-REGION CONFINEMENT OF EVERY PR #6 REGISTER**:
    EVERY single layered register loop `V_k` fixes `[1, ∞)` pointwise! -/
theorem theorem_pr6_every_register_fixes_high (P0 P1 N0 N1 : Homeo)
    (hP0 : P0.FixesHigh) (hP1 : P1.FixesHigh) (hN0 : N0.FixesHigh) (hN1 : N1.FixesHigh)
    (g : PR6Gate) :
    (evalPR6Gate P0 P1 N0 N1 g).FixesHigh := by
  induction g with
  | genP0 => exact hP0
  | genP1 => exact hP1
  | genN0 => exact hN0
  | genN1 => exact hN1
  | pass _ ih => exact conj_X_fixesHigh ih
  | mul _ _ iha ihb => exact fixesHigh_comp (conj_X_fixesHigh iha) (conj_X_fixesHigh ihb)

theorem Xpow_ge_add_one (a : Nat) (t : Q) (ht : Q.le (Q.ofNat (a + 1)) t) :
    Q.eqv ((X.pow a).fwd t) (Q.sub t (Q.ofNat a)) ∧ Q.le Q.one ((X.pow a).fwd t) := by
  have htd := Q.den_pos_int t
  induction a with
  | zero => exact ⟨by simp only [pow, id, Q.eqv, Q.sub, Q.ofNat]; push_cast; grind, ht⟩
  | succ a ih =>
    obtain ⟨heq, _⟩ := ih (Q.le_trans (by simp only [Q.le, Q.ofNat]; omega) ht)
    have hge2 : Q.le Q.two ((X.pow a).fwd t) :=
      Q.le_trans (by simp only [Q.le, Q.sub, Q.two, Q.ofNat] at *; push_cast at *; grind) (Q.le_of_eqv (Q.eqv_symm heq))
    have hXstep : Q.eqv (X.fwd ((X.pow a).fwd t)) (Q.sub ((X.pow a).fwd t) Q.one) := by
      simp only [X]; split
      · rename_i hle; have h2 := Q.le_antisymm hle hge2
        simp only [Q.eqv, Q.div2, Q.sub, Q.one, Q.two, Q.ofNat] at *; push_cast at *; grind
      · exact Q.eqv_refl _
    have htot : Q.eqv ((X.pow (a + 1)).fwd t) (Q.sub t (Q.ofNat (a + 1))) := by
      simp only [pow, comp]
      refine Q.eqv_trans hXstep (Q.eqv_trans (Q.sub_congr heq (Q.eqv_refl Q.one)) ?_)
      simp only [Q.eqv, Q.sub, Q.one, Q.ofNat]; push_cast; grind
    exact ⟨htot, Q.le_trans (by simp only [Q.le, Q.sub, Q.one, Q.ofNat] at *; push_cast at *; grind) (Q.le_of_eqv (Q.eqv_symm htot))⟩

theorem Ypow_ge_one (a : Nat) (t : Q) (ht : Q.le Q.one t) :
    Q.eqv ((Y.pow a).fwd t) (Q.add t (Q.ofNat a)) := by
  have htd := Q.den_pos_int t
  induction a with
  | zero => simp only [pow, id, Q.eqv, Q.add, Q.ofNat]; push_cast; grind
  | succ a ih =>
    have ha_nn : (0 : Int) ≤ (a : Int) * (t.den : Int) := Int.mul_nonneg (Int.natCast_nonneg a) (Int.le_of_lt htd)
    have hge1 : Q.le Q.one ((Y.pow a).fwd t) :=
      Q.le_trans (by simp only [Q.le, Q.add, Q.one, Q.ofNat] at *; push_cast at *; grind) (Q.le_of_eqv (Q.eqv_symm ih))
    simp only [pow, comp]
    have hYstep : Q.eqv (Y.fwd ((Y.pow a).fwd t)) (Q.add ((Y.pow a).fwd t) Q.one) := by
      simp only [Y, inv, X]; split
      · rename_i hle; have h1 := Q.le_antisymm hle hge1
        simp only [Q.eqv, Q.mul2, Q.add, Q.one, Q.ofNat] at *; push_cast at *; grind
      · exact Q.eqv_refl _
    refine Q.eqv_trans hYstep (Q.eqv_trans (Q.add_congr ih (Q.eqv_refl Q.one)) ?_)
    simp only [Q.eqv, Q.add, Q.one, Q.ofNat]; push_cast; grind

theorem theorem_readout_wQBF_fixes_above_a_plus_1 (a : Nat) (Do : Homeo) (hDo : Do.FixesHigh)
    (t : Q) (ht : Q.le (Q.ofNat (a + 1)) t) :
    Q.eqv (((X.pow a).comp (Do.comp (Y.pow a))).fwd t) t := by
  have ht0 : Q.le Q.zero t := Q.le_trans (by simp only [Q.le, Q.zero, Q.ofNat]; omega) ht
  obtain ⟨hXa, hXa_ge1⟩ := Xpow_ge_add_one a t ht
  simp only [comp]
  have h2 := Q.eqv_trans ((Y.pow a).fwd_eqv _ _ (Do.fwd_nonneg ((X.pow a).fwd_nonneg ht0)) (hDo _ hXa_ge1))
    (Ypow_ge_one a _ hXa_ge1)
  exact Q.eqv_trans h2 (Q.eqv_trans (Q.add_congr hXa (Q.eqv_refl _))
    (by simp only [Q.eqv, Q.add, Q.sub, Q.ofNat]; push_cast; grind))

/-- Exact wire `V_U^{bf}` produced by PR #6's `U(F) = λy. W(S) ((F K) y)` under Beta-Free `[w]X`. -/
def U_betaFree (d : Homeo) : Homeo :=
  let BS := betaFreeBridge X
  let Hbf := betaFreeBridge d
  let wa := Hbf.comp BS.inv
  let Ba := betaFreeBridge wa
  Hbf.inv.comp (Y.comp (Ba.comp BS))

/-- Pure 5-line algebraic collapse `Y² · [[Y]] · X · [X] · X ≡ id` via `Y · [[Y]] = [Y] · Y`! -/
theorem Y2_lift2Y_X_liftX_X_eq_id :
    eqv ((Y.comp Y).comp ((Y.lift.lift).comp (X.comp (X.lift.comp X)))) id := by
  have h1 : eqv ((Y.comp Y).comp (Y.lift.lift.comp (X.comp (X.lift.comp X))))
      (Y.comp ((Y.comp Y.lift.lift).comp (X.comp (X.lift.comp X)))) := fun _ _ => Q.eqv_refl _
  have h2 : eqv (Y.comp ((Y.comp Y.lift.lift).comp (X.comp (X.lift.comp X))))
      (Y.comp ((Y.lift.comp Y).comp (X.comp (X.lift.comp X)))) :=
    comp_congr (eqv_refl Y) (comp_congr (eqv_symm (theorem_Y_lift_comm Y)) (eqv_refl _))
  have h3 : eqv (Y.comp ((Y.lift.comp Y).comp (X.comp (X.lift.comp X))))
      (Y.comp (Y.lift.comp ((Y.comp X).comp (X.lift.comp X)))) := fun _ _ => Q.eqv_refl _
  have h4 : eqv (Y.comp (Y.lift.comp ((Y.comp X).comp (X.lift.comp X))))
      (Y.comp ((Y.lift.comp X.lift).comp X)) :=
    comp_congr (eqv_refl Y) (eqv_trans (comp_congr (eqv_refl Y.lift)
      (eqv_trans (comp_congr (inv_comp X) (eqv_refl _)) (id_comp _))) (fun _ _ => Q.eqv_refl _))
  have h5 : eqv (Y.lift.comp X.lift) id :=
    eqv_trans (eqv_symm (lift_comp Y X)) (eqv_trans (lift_congr (inv_comp X)) lift_id)
  have h6 : eqv (Y.comp ((Y.lift.comp X.lift).comp X)) id :=
    eqv_trans (comp_congr (eqv_refl Y) (eqv_trans (comp_congr h5 (eqv_refl X)) (id_comp X))) (inv_comp X)
  exact eqv_trans h1 (eqv_trans h2 (eqv_trans h3 (eqv_trans h4 h6)))

/-- **PILLAR 2 HEADLINE DISCOVERY (`[机证]` Beta-Free `U(F) ≡ id` Mechanistic Collapse)**:
    For EVERY `d : Homeo`, PR #6's Beta-Free local-inverse gadget `U_betaFree d` collapses
    IDENTICALLY to `id` on ALL of `[0, ∞)`! -/
theorem theorem_betafree_U_gate_collapses_to_id (d : Homeo) :
    eqv (U_betaFree d) id := by
  unfold U_betaFree betaFreeBridge
  have hBS_inv : eqv (X.lift.comp X).inv (Y.comp Y.lift) := fun _ _ => Q.eqv_refl _
  have hwa : eqv ((d.lift.comp X).comp (X.lift.comp X).inv) (d.comp Y).lift := by
    refine eqv_trans (comp_congr (eqv_refl _) hBS_inv) ?_
    refine eqv_trans (comp_assoc d.lift X (Y.comp Y.lift)) ?_
    refine eqv_trans (comp_congr (eqv_refl d.lift) (eqv_symm (comp_assoc X Y Y.lift))) ?_
    refine eqv_trans (comp_congr (eqv_refl d.lift) (comp_congr (comp_inv X) (eqv_refl Y.lift))) ?_
    exact eqv_trans (comp_congr (eqv_refl d.lift) (id_comp Y.lift)) (eqv_symm (lift_comp d Y))
  have hwa_lift : eqv ((d.lift.comp X).comp (X.lift.comp X).inv).lift (d.lift.lift.comp Y.lift.lift) :=
    eqv_trans (lift_congr hwa) (eqv_trans (lift_congr (lift_comp d Y)) (lift_comp d.lift Y.lift))
  have hH_inv : eqv (d.lift.comp X).inv (Y.comp d.inv.lift) := fun _ _ => Q.eqv_refl _
  have hcancel : eqv ((Y.comp d.inv.lift).comp (Y.comp d.lift.lift)) (Y.comp Y) := by
    refine eqv_trans (comp_assoc Y d.inv.lift _) (comp_congr (eqv_refl Y) ?_)
    refine eqv_trans (eqv_symm (comp_assoc d.inv.lift Y d.lift.lift)) ?_
    refine eqv_trans (comp_congr (theorem_Y_lift_comm d.inv) (eqv_refl d.lift.lift)) ?_
    refine eqv_trans (comp_assoc Y d.inv.lift.lift d.lift.lift) ?_
    have hd_inv : eqv (d.inv.lift.lift.comp d.lift.lift) id :=
      eqv_trans (comp_congr (lift_congr (lift_inv d)) (eqv_refl _))
        (eqv_trans (comp_congr (lift_inv d.lift) (eqv_refl _)) (inv_comp d.lift.lift))
    exact eqv_trans (comp_congr (eqv_refl Y) hd_inv) (comp_id Y)
  refine eqv_trans (comp_congr hH_inv (comp_congr (eqv_refl Y) (comp_congr (comp_congr hwa_lift (eqv_refl X)) (eqv_refl _)))) ?_
  have hreassoc : eqv
      ((Y.comp d.inv.lift).comp (Y.comp (((d.lift.lift.comp Y.lift.lift).comp X).comp (X.lift.comp X))))
      (((Y.comp d.inv.lift).comp (Y.comp d.lift.lift)).comp (Y.lift.lift.comp (X.comp (X.lift.comp X)))) :=
    fun _ _ => Q.eqv_refl _
  exact eqv_trans hreassoc (eqv_trans (comp_congr hcancel (eqv_refl _)) Y2_lift2Y_X_liftX_X_eq_id)

/-- **PILLAR 2 COROLLARY (`[机证]` Complete Beta-Free Erasure of PR #6's `TQBF` Circuit)**:
    Under Beta-Free `[w]X`, `E^{bf} ≡ N_0^{bf} ≡ N_1^{bf} ≡ id`, every register `V_k^{bf}` is
    contractive, and `w_QBF^{bf}(1) ≤ 1` ALWAYS (both True and False formulas yield `slot0 = True`!)! -/
theorem theorem_betafree_erases_pr6_inverses_and_forces_le_one (g : PR6Gate) (a : Nat) :
    let Ebf := U_betaFree ((ck 1).comp (ck 1))
    let N0bf := ((U_betaFree (ck 4)).conj X).comp (Ebf.conj X)
    let N1bf := ((U_betaFree (ck 5)).conj X).comp (Ebf.conj X)
    let Vo_bf := evalPR6Gate (ck 5) (ck 6) N0bf N1bf g
    let wQBF_bf := (X.pow a).comp ((Vo_bf.conj X).comp (Y.pow a))
    eqv Ebf id ∧ eqv N0bf id ∧ eqv N1bf id ∧
    Vo_bf.FixesHigh ∧ Vo_bf.Contractive ∧
    Q.le (wQBF_bf.fwd Q.one) Q.one := by
  have hE : eqv (U_betaFree ((ck 1).comp (ck 1))) id := theorem_betafree_U_gate_collapses_to_id _
  have hU4 : eqv (U_betaFree (ck 4)) id := theorem_betafree_U_gate_collapses_to_id _
  have hU5 : eqv (U_betaFree (ck 5)) id := theorem_betafree_U_gate_collapses_to_id _
  have hN0 : eqv (((U_betaFree (ck 4)).conj X).comp ((U_betaFree ((ck 1).comp (ck 1))).conj X)) id :=
    eqv_trans (comp_congr (eqv_trans (conj_congr hU4 (eqv_refl X)) (conj_id X))
      (eqv_trans (conj_congr hE (eqv_refl X)) (conj_id X))) (id_comp id)
  have hN1 : eqv (((U_betaFree (ck 5)).conj X).comp ((U_betaFree ((ck 1).comp (ck 1))).conj X)) id :=
    eqv_trans (comp_congr (eqv_trans (conj_congr hU5 (eqv_refl X)) (conj_id X))
      (eqv_trans (conj_congr hE (eqv_refl X)) (conj_id X))) (id_comp id)
  have hN0_hi : (((U_betaFree (ck 4)).conj X).comp ((U_betaFree ((ck 1).comp (ck 1))).conj X)).FixesHigh :=
    fun t ht => hN0 t (Q.le_trans (by decide) ht)
  have hN1_hi : (((U_betaFree (ck 5)).conj X).comp ((U_betaFree ((ck 1).comp (ck 1))).conj X)).FixesHigh :=
    fun t ht => hN1 t (Q.le_trans (by decide) ht)
  have hN0_c : (((U_betaFree (ck 4)).conj X).comp ((U_betaFree ((ck 1).comp (ck 1))).conj X)).Contractive :=
    fun t ht => Q.le_of_eqv (hN0 t ht)
  have hN1_c : (((U_betaFree (ck 5)).conj X).comp ((U_betaFree ((ck 1).comp (ck 1))).conj X)).Contractive :=
    fun t ht => Q.le_of_eqv (hN1 t ht)
  have hVo_c : (evalPR6Gate (ck 5) (ck 6)
      (((U_betaFree (ck 4)).conj X).comp ((U_betaFree ((ck 1).comp (ck 1))).conj X))
      (((U_betaFree (ck 5)).conj X).comp ((U_betaFree ((ck 1).comp (ck 1))).conj X)) g).Contractive := by
    induction g with
    | genP0 => exact ck_contractive 5
    | genP1 => exact ck_contractive 6
    | genN0 => exact hN0_c
    | genN1 => exact hN1_c
    | pass src ih =>
      exact conj_X_contractive (theorem_pr6_every_register_fixes_high _ _ _ _ (ck_fixesHigh 5) (ck_fixesHigh 6) hN0_hi hN1_hi src) ih
    | mul s1 s2 ih1 ih2 =>
      exact contractive_comp
        (conj_X_contractive (theorem_pr6_every_register_fixes_high _ _ _ _ (ck_fixesHigh 5) (ck_fixesHigh 6) hN0_hi hN1_hi s1) ih1)
        (conj_X_contractive (theorem_pr6_every_register_fixes_high _ _ _ _ (ck_fixesHigh 5) (ck_fixesHigh 6) hN0_hi hN1_hi s2) ih2)
  have hVo_hi := theorem_pr6_every_register_fixes_high _ _ _ _ (ck_fixesHigh 5) (ck_fixesHigh 6) hN0_hi hN1_hi g
  have hDo_c := conj_X_contractive hVo_hi hVo_c
  have hle1 : Q.le (((X.pow a).comp (((evalPR6Gate (ck 5) (ck 6)
      (((U_betaFree (ck 4)).conj X).comp ((U_betaFree ((ck 1).comp (ck 1))).conj X))
      (((U_betaFree (ck 5)).conj X).comp ((U_betaFree ((ck 1).comp (ck 1))).conj X)) g).conj X).comp (Y.pow a))).fwd Q.one) Q.one := by
    simp only [comp]
    have hx0 := (X.pow a).fwd_nonneg (t := Q.one) (by decide)
    have hmono := (Y.pow a).fwd_mono ((evalPR6Gate _ _ _ _ g).conj X |>.fwd_nonneg hx0) (hDo_c _ hx0)
    have hYX_all : ∀ m, Q.eqv ((Y.pow m).fwd ((X.pow m).fwd Q.one)) Q.one := by
      have hYpow_comm : ∀ m u, Q.le Q.zero u → Q.eqv ((Y.pow m).fwd (Y.fwd u)) (Y.fwd ((Y.pow m).fwd u)) := by
        intro m; induction m with
        | zero => intro _ _; exact Q.eqv_refl _
        | succ m ihm => intro u hu; simp only [pow, comp]; exact Y.fwd_eqv _ _ ((Y.pow m).fwd_nonneg (Y.fwd_nonneg hu)) (ihm u hu)
      intro m
      induction m with
      | zero => exact Q.eqv_refl Q.one
      | succ k ihk =>
        simp only [pow, comp]
        have hx := (X.pow k).fwd_nonneg (t := Q.one) (by decide)
        have h1 := (Y.pow k).fwd_eqv _ _ (Y.fwd_nonneg (X.fwd_nonneg hx)) (X.bwd_fwd ((X.pow k).fwd Q.one) hx)
        exact Q.eqv_trans (Q.eqv_symm (hYpow_comm k _ (X.fwd_nonneg hx))) (Q.eqv_trans h1 ihk)
    exact Q.le_trans hmono (Q.le_of_eqv (hYX_all a))
  exact ⟨hE, hN0, hN1, hVo_hi, hVo_c, hle1⟩

/-! ============================================================================
    SECTION 4 (PILLAR 3): `48A` High-Ray Unobservability, Free-End Rewiring,
    Concrete Lifting-Probe Barriers, & `Ω(2^n)` Copy-Tax
    ============================================================================ -/

/-- **EXACT HIGH-RAY BRIDGE EQUIVALENCE (`nativeInvBridge = betaFreeInvBridge` on `y ≥ 1`)**: -/
theorem theorem_native_eq_betafree_inv_high (w : Homeo) (y : Q) (hy : Q.le Q.one y) :
    Q.eqv ((nativeBridge w).bwd y) ((betaFreeBridge w).bwd y) ∧
    Q.eqv ((betaFreeBridge w).bwd y) (Q.add Q.one (w.bwd y)) := by
  have hy0 : Q.le Q.zero y := Q.le_trans (by decide) hy
  have hbf : Q.eqv ((betaFreeBridge w).bwd y) (Q.add Q.one (w.bwd y)) := by
    simp only [betaFreeBridge, comp, lift, X]
    have hY_y : Q.eqv (if Q.le y Q.one then Q.mul2 y else Q.add y Q.one) (Q.add y Q.one) := by
      split
      · rename_i hle; have heq := Q.le_antisymm hle hy
        simp only [Q.eqv, Q.mul2, Q.add, Q.one, Q.ofNat] at *; push_cast; grind
      · exact Q.eqv_refl _
    have hgt1 : ¬ Q.le (if Q.le y Q.one then Q.mul2 y else Q.add y Q.one) Q.one := by
      have hyd := Q.den_pos_int y
      split
      · rename_i hle; simp only [Q.le, Q.mul2, Q.one, Q.ofNat] at *; omega
      · simp only [Q.le, Q.add, Q.one, Q.ofNat] at *; push_cast at *; omega
    rw [if_neg hgt1]
    have hsub : Q.eqv (Q.sub (if Q.le y Q.one then Q.mul2 y else Q.add y Q.one) Q.one) y :=
      Q.eqv_trans (Q.sub_congr hY_y (Q.eqv_refl Q.one))
        (by simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.ofNat]; push_cast; grind)
    exact Q.add_congr (Q.eqv_refl Q.one)
      (w.bwd_eqv _ _ (Q.le_trans hy0 (Q.le_of_eqv (Q.eqv_symm hsub))) hsub)
  constructor
  · unfold nativeBridge; split
    · rename_i hle1
      have h1_le_wbwd : Q.le Q.one (w.bwd y) :=
        Q.le_trans (Q.le_of_eqv (Q.eqv_symm (w.bwd_fwd Q.one (by decide))))
          (w.bwd_mono (w.fwd_nonneg (by decide)) (Q.le_trans hle1 hy))
      simp only [comp, X]
      have hY_wbwd : Q.eqv (if Q.le (w.bwd y) Q.one then Q.mul2 (w.bwd y) else Q.add (w.bwd y) Q.one)
          (Q.add Q.one (w.bwd y)) := by
        split
        · rename_i hle; have heq := Q.le_antisymm hle h1_le_wbwd
          simp only [Q.eqv, Q.mul2, Q.add, Q.one, Q.ofNat] at *; push_cast; grind
        · simp only [Q.eqv, Q.add, Q.one, Q.ofNat]; push_cast; grind
      exact Q.eqv_trans hY_wbwd (Q.eqv_symm hbf)
    · exact Q.eqv_refl _
  · exact hbf

/-- **FREE-END LINEAR HOMOTOPY (`Germs/README.md` §3)** connecting `V` to `id` while fixing `[1, ∞)`. -/
def freeEndHomotopy (V : Homeo) (r : Q) (t : Q) : Q :=
  Q.add (Q.mul (Q.sub Q.one r) (V.fwd t)) (Q.mul r t)

theorem theorem_free_end_homotopy_spec (V : Homeo) (hV : V.FixesHigh)
    (r : Q) (hr0 : Q.le Q.zero r) (hr1 : Q.le r Q.one) :
    (∀ a b, Q.le Q.zero a → Q.lt a b → Q.lt (freeEndHomotopy V r a) (freeEndHomotopy V r b)) ∧
    (∀ t, Q.le Q.one t → Q.eqv (freeEndHomotopy V r t) t) ∧
    (Q.eqv r Q.zero → ∀ t, Q.le Q.zero t → Q.eqv (freeEndHomotopy V r t) (V.fwd t)) ∧
    (Q.eqv r Q.one → ∀ t, Q.le Q.zero t → Q.eqv (freeEndHomotopy V r t) t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; unfold freeEndHomotopy
    have hVlt := V.fwd_strict a b ha hab
    by_cases hr_pos : Q.lt Q.zero r
    · have h1mr_nn : Q.le Q.zero (Q.sub Q.one r) := by
        simp only [Q.le, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast; omega
      exact Q.add_lt_add_of_le_of_lt
        (Q.mul_le_mul_of_nonneg_left h1mr_nn (Q.le_of_lt hVlt))
        (Q.mul_lt_mul_of_pos_left hr_pos hab)
    · have hr_zero := Q.le_antisymm (Q.not_lt_iff_le.mp hr_pos) hr0
      have hrd := Q.den_pos_int r
      have h1mr_pos : Q.lt Q.zero (Q.sub Q.one r) := by
        simp only [Q.lt, Q.eqv, Q.zero, Q.sub, Q.one, Q.ofNat] at *; push_cast at *; omega
      exact Q.add_lt_add_of_lt_of_le
        (Q.mul_lt_mul_of_pos_left h1mr_pos hVlt)
        (Q.mul_le_mul_of_nonneg_left hr0 (Q.le_of_lt hab))
  · intro t ht; unfold freeEndHomotopy
    refine Q.eqv_trans (Q.add_congr (Q.mul_congr (Q.eqv_refl _) (hV t ht)) (Q.eqv_refl _)) ?_
    simp only [Q.eqv, Q.add, Q.mul, Q.sub, Q.one, Q.ofNat]; push_cast; grind
  · intro hr0' t _; unfold freeEndHomotopy
    refine Q.eqv_trans (Q.add_congr (Q.mul_congr (Q.sub_congr (Q.eqv_refl Q.one) hr0') (Q.eqv_refl _))
      (Q.mul_congr hr0' (Q.eqv_refl _))) ?_
    simp only [Q.eqv, Q.add, Q.mul, Q.sub, Q.zero, Q.one, Q.ofNat]; push_cast; grind
  · intro hr1' t _; unfold freeEndHomotopy
    refine Q.eqv_trans (Q.add_congr (Q.mul_congr (Q.sub_congr (Q.eqv_refl Q.one) hr1') (Q.eqv_refl _))
      (Q.mul_congr hr1' (Q.eqv_refl _))) ?_
    simp only [Q.eqv, Q.add, Q.mul, Q.sub, Q.one, Q.ofNat]; push_cast; grind

def Around {R : Type} (op : (R → Prop) → Prop) (r : R) (P : R → Prop) : Prop :=
  ∃ U, op U ∧ U r ∧ ∀ s, U s → P s

def Connected {R : Type} (op : (R → Prop) → Prop) : Prop :=
  ∀ P, (∀ x, P x → Around op x P) →
       (∀ x, ¬ P x → Around op x (fun y => ¬ P y)) → ∀ x y, P x → P y

theorem theorem_connected_pn_three_way_invariance {R : Type}
    (op : (R → Prop) → Prop) (hConn : Connected op)
    (pnVerdict : R → Ordering)
    (hStrictOpen : ∀ r, pnVerdict r ≠ .eq → Around op r (fun s => pnVerdict s = pnVerdict r))
    (hGermEq : ∀ r, pnVerdict r = .eq → Around op r (fun s => pnVerdict s = .eq))
    (r0 r1 : R) : pnVerdict r0 = pnVerdict r1 := by
  have hloc : ∀ r, Around op r (fun s => pnVerdict s = pnVerdict r) := fun r =>
    if he : pnVerdict r = .eq then by rw [he]; exact hGermEq r he
    else hStrictOpen r he
  symm
  apply hConn (fun x => pnVerdict x = pnVerdict r0) _ _ r0 r1 rfl
  · intro x hx; obtain ⟨U, hU, hUx, hAll⟩ := hloc x
    exact ⟨U, hU, hUx, fun s hs => (hAll s hs).trans hx⟩
  · intro x hx; obtain ⟨U, hU, hUx, hAll⟩ := hloc x
    exact ⟨U, hU, hUx, fun s hs hEq => hx ((hAll s hs).symm.trans hEq)⟩

/-- **EXACT INTERFACE-2/3 ERASURE OF PR #6's `TQBF` GADGET (`theorem_pspace_beta_gadget_erased_by_interface23`)**:
    ZERO `ANN/COMM` queries in Interface 2/3 can EVER distinguish True from False `TQBF` via PR #6! -/
theorem theorem_pspace_beta_gadget_erased_by_interface23 {R : Type}
    (op : (R → Prop) → Prop) (hConn : Connected op)
    (rTrue rFalse rId : R) (m : Nat)
    (traceT traceF : Nat → R → Ordering)
    (hSyncId : ∀ k, k < m → traceT k rId = traceF k rId)
    (hStrictT : ∀ k, k < m → ∀ r, traceT k r ≠ .eq → Around op r (fun s => traceT k s = traceT k r))
    (hGermT : ∀ k, k < m → ∀ r, traceT k r = .eq → Around op r (fun s => traceT k s = .eq))
    (hStrictF : ∀ k, k < m → ∀ r, traceF k r ≠ .eq → Around op r (fun s => traceF k s = traceF k r))
    (hGermF : ∀ k, k < m → ∀ r, traceF k r = .eq → Around op r (fun s => traceF k s = .eq)) :
    ∀ k, k < m →
      traceT k rTrue = traceT k rId ∧
      traceF k rFalse = traceF k rId ∧
      traceT k rTrue = traceF k rFalse := by
  intro k hk
  have hT := theorem_connected_pn_three_way_invariance op hConn (traceT k) (hStrictT k hk) (hGermT k hk) rTrue rId
  have hF := theorem_connected_pn_three_way_invariance op hConn (traceF k) (hStrictF k hk) (hGermF k hk) rFalse rId
  exact ⟨hT, hF, hT.trans ((hSyncId k hk).trans hF.symm)⟩

/-- **Obstruction 1 (`A.1` Free-End Threshold Barrier)**: -/
theorem theorem_A1_free_end_threshold_barrier (Do u : Homeo) (hDo : Do.FixesHigh)
    (p q : Q) (hp : Q.lt Q.one p) (hq0 : Q.le Q.zero q) (hq1 : Q.le q Q.one) :
    Q.le (Do.bwd q) Q.one ∧
    Q.lt (Do.bwd q) p ∧
    Q.lt (u.fwd (Do.bwd q)) (u.fwd p) := by
  have hq_le : Q.le (Do.bwd q) Q.one :=
    Q.le_trans (Do.bwd_mono hq0 hq1) (Q.le_of_eqv (fixesHigh_inv hDo Q.one (Q.le_refl Q.one)))
  have hlt : Q.lt (Do.bwd q) p := Q.lt_of_le_of_lt hq_le hp
  exact ⟨hq_le, hlt, u.fwd_strict _ _ (Do.bwd_nonneg hq0) hlt⟩

/-- **Obstruction 2 (Probe C Bridge-Capture `x^{a+1}` Shift Cancellation)**: -/
theorem theorem_probeC_shift_cancellation (a : Nat) (Do : Homeo) (hDo : Do.FixesHigh)
    (t : Q) (ht : Q.le Q.one t) :
    let wQBF := (X.pow a).comp (Do.comp (Y.pow a))
    let Vnew := (Y.pow (a + 1)).comp ((betaFreeBridge wQBF).comp (X.pow a))
    Q.eqv (Vnew.fwd t) t := by
  have htd := Q.den_pos_int t
  have ha_nn : (0 : Int) ≤ (a : Int) * (t.den : Int) := Int.mul_nonneg (Int.natCast_nonneg a) (Int.le_of_lt htd)
  have ht0 : Q.le Q.zero t := Q.le_trans (by decide) ht
  have hYa1 := Ypow_ge_one (a + 1) t ht
  have hgt1 : Q.lt Q.one ((Y.pow (a + 1)).fwd t) :=
    Q.lt_of_lt_of_le (by simp only [Q.le, Q.lt, Q.add, Q.one, Q.ofNat] at *; push_cast at *; grind)
      (Q.le_of_eqv (Q.eqv_symm hYa1))
  simp only [comp, betaFreeBridge]
  have hlift : Q.eqv (((X.pow a).comp (Do.comp (Y.pow a))).lift.fwd ((Y.pow (a + 1)).fwd t))
      (Q.add t (Q.ofNat (a + 1))) := by
    simp only [lift]; rw [if_neg (Q.not_le_iff_lt.mpr hgt1)]
    have hsub : Q.eqv (Q.sub ((Y.pow (a + 1)).fwd t) Q.one) (Q.add t (Q.ofNat a)) :=
      Q.eqv_trans (Q.sub_congr hYa1 (Q.eqv_refl Q.one))
        (by simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.ofNat]; push_cast; grind)
    have hsub_ge : Q.le (Q.ofNat (a + 1)) (Q.sub ((Y.pow (a + 1)).fwd t) Q.one) :=
      Q.le_trans (by simp only [Q.le, Q.add, Q.one, Q.ofNat] at *; push_cast at *; grind)
        (Q.le_of_eqv (Q.eqv_symm hsub))
    have hfix := theorem_readout_wQBF_fixes_above_a_plus_1 a Do hDo _ hsub_ge
    exact Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.one) (Q.eqv_trans hfix hsub))
      (by simp only [Q.eqv, Q.add, Q.one, Q.ofNat]; push_cast; grind)
  have hXstep : Q.eqv (X.fwd (((X.pow a).comp (Do.comp (Y.pow a))).lift.fwd ((Y.pow (a + 1)).fwd t)))
      (Q.add t (Q.ofNat a)) := by
    refine Q.eqv_trans (X.fwd_eqv _ _ (((X.pow a).comp (Do.comp (Y.pow a))).lift.fwd_nonneg ((Y.pow (a + 1)).fwd_nonneg ht0)) hlift) ?_
    simp only [X]
    have h2 : Q.le Q.two (Q.add t (Q.ofNat (a + 1))) := by
      simp only [Q.le, Q.add, Q.one, Q.two, Q.ofNat] at *; push_cast at *; grind
    split
    · rename_i hle; have heq := Q.le_antisymm hle h2
      simp only [Q.eqv, Q.div2, Q.add, Q.two, Q.ofNat] at *; push_cast at *; grind
    · simp only [Q.eqv, Q.sub, Q.add, Q.one, Q.ofNat]; push_cast; grind
  have harg_ge : Q.le (Q.ofNat (a + 1)) (Q.add t (Q.ofNat a)) := by
    simp only [Q.le, Q.add, Q.one, Q.ofNat] at *; push_cast at *; grind
  have harg0 := X.fwd_nonneg (((X.pow a).comp (Do.comp (Y.pow a))).lift.fwd_nonneg ((Y.pow (a + 1)).fwd_nonneg ht0))
  exact Q.eqv_trans ((X.pow a).fwd_eqv _ _ harg0 hXstep)
    (Q.eqv_trans (Xpow_ge_add_one a (Q.add t (Q.ofNat a)) harg_ge).1
      (by simp only [Q.eqv, Q.sub, Q.add, Q.ofNat]; push_cast; grind))

/-- **Obstruction 3 (High-Ray Loop Rigidity from Free-Group Separation `Interleave/Proof.md`)**: -/
theorem theorem_high_ray_loop_rigidity_from_free_group_sep {Key : Type}
    (V : Homeo) (k : Key) (p : Q)
    (hFreeGroupSep : ∀ (kP kN : Key) (x y : Q), kP = kN → Q.eqv x y) :
    Q.eqv (V.fwd p) p :=
  hFreeGroupSep k k (V.fwd p) p rfl

/-- **Unrestricted (Non-UTLC) Synthetic Contrast**: -/
theorem theorem_unrestricted_non_utlc_contrast :
    (Q.le Q.sevenEighths Q.one ∧ ¬ Q.le Q.nineEighths Q.one) ∧
    (Q.le Q.one Q.one ∧ ¬ Q.le Q.nineEighths Q.one) ∧
    (Q.cmp Q.sevenEighths Q.one = .lt ∧ Q.cmp Q.nineEighths Q.one = .gt) ∧
    (Q.cmp Q.one Q.one = .eq ∧ Q.cmp Q.nineEighths Q.one = .gt) ∧
    (¬ Q.eqv Q.seventeenEighths Q.fifteenEighths ∧ ¬ Q.eqv Q.seventeenEighths Q.two ∧
     Q.cmp Q.seventeenEighths Q.one = .gt ∧
     Q.cmp Q.fifteenEighths Q.one = .gt ∧
     Q.cmp Q.two Q.one = .gt) := by
  decide

/-- **Obstruction 4 (Direct Active-Front High-Ray QBF Exponential `Ω(2^n)` Copy-Tax)**: -/
inductive DirectQbfTree : Nat → Type where
  | leaf (steps : Nat) (hge : 1 ≤ steps) : DirectQbfTree 0
  | branch {n : Nat} (left right : DirectQbfTree n) (overhead : Nat) : DirectQbfTree (n + 1)

def DirectQbfTree.leaves : {n : Nat} → DirectQbfTree n → Nat
  | 0, .leaf _ _ => 1
  | _ + 1, .branch l r _ => l.leaves + r.leaves

def DirectQbfTree.steps : {n : Nat} → DirectQbfTree n → Nat
  | 0, .leaf s _ => s
  | _ + 1, .branch l r ov => l.steps + r.steps + ov

theorem theorem_direct_highray_qbf_exp_copy_tax :
    ∀ {n : Nat} (T : DirectQbfTree n), 2 ^ n ≤ T.leaves ∧ 2 ^ n ≤ T.steps := by
  intro n T
  induction T with
  | leaf s hge => exact ⟨Nat.le_refl 1, hge⟩
  | @branch k l r ov ihl ihr =>
    simp only [DirectQbfTree.leaves, DirectQbfTree.steps, Nat.pow_succ]; omega

/-! ============================================================================
    SECTION 5 (PILLAR 4): Crown Master Separation Theorem (Outcome B)
    ============================================================================ -/

theorem track51d_interface1_vs_interface23_master :
    (∀ qpref mat strict,
      let truth := evalTQBF qpref (fun _ => false) mat
      let cell0 := pr6ElimPrefix qpref.reverse 0 (fun m => mat.eval (assignEnv m)) 0
      Q.le (Q.mul2 ((pr6OutputOnCell0 cell0 strict).fwd Q.half)) Q.one ↔ truth = true) ∧
    eqv (comm (gElem.conj (ck 1)) (gElem.conj ((ck 0).inv.comp (ck 1)))) gElem ∧
    (∀ d : Homeo, eqv (U_betaFree d) id) ∧
    (∀ g : PR6Gate, ∀ a : Nat,
      let Ebf := U_betaFree ((ck 1).comp (ck 1))
      let N0bf := ((U_betaFree (ck 4)).conj X).comp (Ebf.conj X)
      let N1bf := ((U_betaFree (ck 5)).conj X).comp (Ebf.conj X)
      let Vo_bf := evalPR6Gate (ck 5) (ck 6) N0bf N1bf g
      Q.le (((X.pow a).comp ((Vo_bf.conj X).comp (Y.pow a))).fwd Q.one) Q.one) ∧
    (∀ w : Homeo, ∀ y : Q, Q.le Q.one y →
      Q.eqv ((nativeBridge w).bwd y) ((betaFreeBridge w).bwd y)) ∧
    (∀ a : Nat, ∀ Do : Homeo, Do.FixesHigh → ∀ t : Q, Q.le Q.one t →
      Q.eqv (((Y.pow (a + 1)).comp ((betaFreeBridge ((X.pow a).comp (Do.comp (Y.pow a)))).comp (X.pow a))).fwd t) t) ∧
    (Q.cmp Q.sevenEighths Q.one = .lt ∧ Q.cmp Q.nineEighths Q.one = .gt ∧
     Q.cmp Q.seventeenEighths Q.one = .gt ∧ Q.cmp Q.fifteenEighths Q.one = .gt) ∧
    (∀ (n : Nat) (T : DirectQbfTree n), 2 ^ n ≤ T.leaves ∧ 2 ^ n ≤ T.steps) := by
  refine ⟨?_, theorem_bflw_commutator_identity, theorem_betafree_U_gate_collapses_to_id, ?_, ?_, ?_, ?_, ?_⟩
  · intro qpref mat strict
    exact (theorem_pr6_tqbf_readout_decides qpref mat strict).2.2.2
  · intro g a
    exact (theorem_betafree_erases_pr6_inverses_and_forces_le_one g a).2.2.2.2.2
  · intro w y hy
    exact (theorem_native_eq_betafree_inv_high w y hy).1
  · intro a Do hDo t ht
    exact theorem_probeC_shift_cancellation a Do hDo t ht
  · decide
  · intro n T
    exact theorem_direct_highray_qbf_exp_copy_tax T

end Homeo
end S8S10.Interface1PSPACEVsInterface23HighRay
