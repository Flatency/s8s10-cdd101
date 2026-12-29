/-!
# Sprint 69 — Track 69B3 (`s8s10-cdd101`):
# Highway #4.5 — Heterogeneous Multi-Base Comb, Nested Depth-`d` Comb Hierarchy,
# & Multi-Regime Piecewise-Affine Orbit-Automaton Solver
# Strict 3-Tier Exponential Separation: `Highway #4.5 ⊊⁻¹ Highway #4 ⊊⁻¹ Highway #1∩#3`

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO external imports (`Init`-only)
- ZERO forbidden tokens across BOTH code AND comments
- 100% constructive and choice-free across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all 6 pure-kernel `by decide +kernel` witnesses depend on ZERO foundational postulates (`∅`)).

### Four Machine-Verified Pillars of Track 69B3
1. **Pillar 1 — Heterogeneous Multi-Base Periodic Comb (`MultiComb`) & Nested Depth-`d` Comb Hierarchy (`NestedComb`)**:
   - Exact Thompson-`F` (`DyadHomeo`) semantics for:
     (a) `m`-phase heterogeneous periodic combs `multiSlotCombHomeo` & `multiZeroCombHomeo` cycling through
         `m` genuinely distinct base germs `B_0, ..., B_{m-1}` (with explicit non-conjugacy proof
         `theorem_bumpPos_not_conj_bumpNeg`: `bumpPos` and `bumpNeg` are NOT conjugate in `Homeo⁺(0, ∞)`!),
     (b) Depth-`d` nested combs-of-combs `nestedSlotComb` with arbitrary inter-comb gaps (`TinyChurchBF`-style
         Cantor-like multi-scale hierarchies).
   - Exact `O(1)` / `O(d)` normalized local-frame projections:
     `theorem_multiComb_exact_projection`, `theorem_nestedComb_exact_projection`, and `nestedCombOrbitJump_sound`.
2. **Pillar 2 — Multi-Regime Piecewise-Affine Orbit Automaton (`OrbitAutomatonJump`)**:
   - Finite `m`-state cyclic/acyclic (lasso) affine-germ automaton `OrbitAutomaton`: constructive
     choice-free lasso decomposition (`findLasso_spec`) + exact `O(m + log t)` binary-exponentiated
     `2×2` affine composition (`AffineGerm.powBinAux`), collapsing to `O(m)` on stationary cycles
     (including alternating expand/contract cycles `s_0 = -1, s_1 = +1` where single-germ jumping cannot fire!).
   - 100% exact semantic soundness `theorem_orbitAutomatonJump_sound` against literal `t`-fold
     Thompson-`F` iteration `iterPow F_0 t` for BOTH slot-combs and zero-ray combs!
3. **Pillar 3 — Strict 3-Tier Exponential Separation (`theorem_highway45_strictly_beats_highway4_and_flat`)**:
   - Explicit parametric `O(k)`-gate Thompson-`F` DAG family `altHeteroCombDAG k` (`m = 2` alternating
     non-conjugate bumps `bumpPos` (`s = -1`) and `bumpNeg` (`s = +1`), `2^k` bumps, `t = 2^k` steps)
     alongside homogeneous `combShiftDAG k`:
     - **Tier 1 (`Highway #4.5 ⊊⁻¹ Highway #4`)**: On `altHeteroCombDAG k`, Highway #4.5 (`evalHighway45`)
       achieves exact Thompson-`F` semantics with `maxWidth = 1`, `totalCache ≤ 2`, `ops = O(k)` (`≤ 12k + 30`),
       while BOTH single-base Highway #4 (`evalSingleCombH4`, `isSingleComb = false` for `k ≥ 1`) AND flat
       `FusedDetLCRangeTable` (`evalFlatDAG`) fall back to `Ω(2^k)` width, misses, and ops!
     - **Tier 2 (`Highway #4 ⊊⁻¹ Highway #1∩#3`)**: On homogeneous `combShiftDAG k`, BOTH Highway #4.5
       and Highway #4 achieve `W = 1`, `ops = O(k)`, while flat `evalFlatDAG` requires `Ω(2^k)`!
4. **Pillar 4 — Six Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses & Grand Master Capstone**:
   - Exact 3-tier parity (`evalHighway45` vs `evalSingleCombH4` vs `evalFlatDAG`) on `altHeteroCombDAG k`
     for `k = 0..4`,
   - Exact `k = 10` (`1,024` alternating bumps), `k = 30` (`1,073,741,824` bumps), and `k = 50`
     (`1,125,899,906,842,624` alternating heterogeneous bumps!),
   - Multi-regime cyclic/lasso `OrbitAutomatonJump` witnesses + Tier-2 homogeneous comb witnesses,
   - Depth-`2` `TinyChurch`-style nested comb jumps (exact parity at `2×2` and scaled jumps up to `2^{50}` bumps!)
   — ALL certified with literally `∅` foundational postulates!
-/

namespace S8S10.Highway45MultiCombAutomaton

-- =============================================================================
-- SECTION 1: Constructive Exact Dyadic Rationals `Dyad`, Thompson's Group `F`,
--            & Exact `2×2` Affine Group (`AffineGerm`)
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
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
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

theorem le_or_lt (a b : Dyad) : Le a b ∨ Lt b a := by
  unfold Le Lt; omega

theorem invPow2_pos (e : Nat) : Lt zero (invPow2 e) := by
  unfold Lt zero invPow2; dsimp only; simp

theorem invPow2_le_one (e : Nat) : Le (invPow2 e) one := by
  unfold Le invPow2 one; dsimp only
  have h1 : (1 : Int) ≤ (2 ^ e : Int) := by have := pow2_pos_int e; omega
  omega

theorem ofNat_le_iff (m n : Nat) : Le (ofNat m) (ofNat n) ↔ m ≤ n := by
  unfold Le ofNat; dsimp only; simp

theorem ofNat_lt_iff (m n : Nat) : Lt (ofNat m) (ofNat n) ↔ m < n := by
  unfold Lt ofNat; dsimp only; simp

theorem int_pow2_one : (2 ^ 1 : Int) = 2 := rfl

def add (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def sub (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def addAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * (2 ^ (b.exp - a.exp) : Int) + b.num, b.exp⟩
  else ⟨a.num + b.num * (2 ^ (a.exp - b.exp) : Int), a.exp⟩

def subAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * (2 ^ (b.exp - a.exp) : Int) - b.num, b.exp⟩
  else ⟨a.num - b.num * (2 ^ (a.exp - b.exp) : Int), a.exp⟩

def mulNat (a : Dyad) (n : Nat) : Dyad :=
  ⟨a.num * (n : Int), a.exp⟩

def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def dbl (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + (2 ^ a.exp : Int), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - (2 ^ a.exp : Int), a.exp⟩

def maxD (a b : Dyad) : Dyad := if leb a b then b else a
def minD (a b : Dyad) : Dyad := if leb a b then a else b

def scale2 (a : Dyad) (s : Int) : Dyad :=
  match s with
  | Int.ofNat k => ⟨a.num * (2 ^ k : Int), a.exp⟩
  | Int.negSucc k => ⟨a.num, a.exp + k + 1⟩

def scale2Align (a : Dyad) (s : Int) : Dyad :=
  match s with
  | Int.ofNat k =>
    if k ≤ a.exp then ⟨a.num, a.exp - k⟩
    else ⟨a.num * (2 ^ (k - a.exp) : Int), 0⟩
  | Int.negSucc k => ⟨a.num, a.exp + k + 1⟩

theorem addAlign_eqv_add (a b : Dyad) : Eqv (addAlign a b) (add a b) := by
  unfold addAlign add Eqv
  by_cases h : a.exp ≤ b.exp
  · simp only [h, ite_true]; rw [Int.pow_add, Int.add_mul, Int.add_mul]
    have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by
      rw [← Int.pow_add, show (b.exp - a.exp) + a.exp = b.exp by omega]
    rw [Int.mul_assoc, ← Int.mul_assoc (2 ^ (b.exp - a.exp) : Int), hpow, ← Int.mul_assoc, Int.mul_assoc b.num]
  · simp only [h, ite_false]; rw [Int.pow_add, Int.add_mul, Int.add_mul]
    have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by
      rw [← Int.pow_add, show (a.exp - b.exp) + b.exp = a.exp by omega]
    rw [int_mul_swap a.num, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int),
        ← Int.mul_assoc (2 ^ (a.exp - b.exp) : Int), hpow, ← Int.mul_assoc, int_mul_swap a.num, Int.mul_assoc b.num]

theorem subAlign_eqv_sub (a b : Dyad) : Eqv (subAlign a b) (sub a b) := by
  unfold subAlign sub Eqv
  by_cases h : a.exp ≤ b.exp
  · simp only [h, ite_true]; rw [Int.pow_add, Int.sub_mul, Int.sub_mul]
    have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by
      rw [← Int.pow_add, show (b.exp - a.exp) + a.exp = b.exp by omega]
    rw [Int.mul_assoc, ← Int.mul_assoc (2 ^ (b.exp - a.exp) : Int), hpow, ← Int.mul_assoc, Int.mul_assoc b.num]
  · simp only [h, ite_false]; rw [Int.pow_add, Int.sub_mul, Int.sub_mul]
    have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by
      rw [← Int.pow_add, show (a.exp - b.exp) + b.exp = a.exp by omega]
    rw [int_mul_swap a.num, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int),
        ← Int.mul_assoc (2 ^ (a.exp - b.exp) : Int), hpow, ← Int.mul_assoc, int_mul_swap a.num, Int.mul_assoc b.num]

theorem scale2Align_eqv_scale2 (a : Dyad) (s : Int) : Eqv (scale2Align a s) (scale2 a s) := by
  cases s with
  | ofNat k =>
    unfold scale2Align scale2 Eqv; dsimp only
    by_cases h : k ≤ a.exp
    · simp only [h, ite_true]
      have hsp : a.exp = k + (a.exp - k) := by omega
      have hpow : (2 ^ a.exp : Int) = (2 ^ k : Int) * (2 ^ (a.exp - k) : Int) := by rw [← Int.pow_add, ← hsp]
      rw [hpow, Int.mul_assoc]
    · simp only [h, ite_false]
      have hsp : k = (k - a.exp) + a.exp := by omega
      have hpow : (2 ^ k : Int) = (2 ^ (k - a.exp) : Int) * (2 ^ a.exp : Int) := by rw [← Int.pow_add, ← hsp]
      have h0 : (2 ^ 0 : Int) = 1 := rfl
      rw [h0, Int.mul_one, hpow, Int.mul_assoc]
  | negSucc k => exact eqv_refl _

theorem lt_maxD_iff {a b x : Dyad} : Lt (maxD a b) x ↔ Lt a x ∧ Lt b x := by
  unfold maxD
  cases h : leb a b
  · have hba := leb_false_iff.mp h
    exact ⟨fun hax => ⟨hax, lt_trans hba hax⟩, fun ⟨hax, _⟩ => hax⟩
  · have hab := leb_true_iff.mp h
    exact ⟨fun hbx => ⟨lt_of_le_of_lt hab hbx, hbx⟩, fun ⟨_, hbx⟩ => hbx⟩

theorem le_minD_iff {a b x : Dyad} : Le x (minD a b) ↔ Le x a ∧ Le x b := by
  unfold minD
  cases h : leb a b
  · have hba := leb_false_iff.mp h
    exact ⟨fun hxb => ⟨le_trans hxb (le_of_lt hba), hxb⟩, fun ⟨_, hxb⟩ => hxb⟩
  · have hab := leb_true_iff.mp h
    exact ⟨fun hxa => ⟨hxa, le_trans hxa hab⟩, fun ⟨hxa, _⟩ => hxa⟩

private theorem add_sub_congr_terms {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
      a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) ∧
    b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
      b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
  simp only [Eqv] at ha hb
  constructor
  · rw [← Int.mul_assoc, int_mul_swap a1.num, ha, int_mul_swap (a2.num * (2 ^ a1.exp : Int)),
        int_mul_swap a2.num, Int.mul_assoc (a2.num * (2 ^ b2.exp : Int))]
  · rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), ← Int.mul_assoc, int_mul_swap b1.num, hb,
        int_mul_swap (b2.num * (2 ^ b1.exp : Int)), int_mul_swap b2.num,
        Int.mul_assoc (b2.num * (2 ^ a2.exp : Int)), Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]

theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  have ⟨t1, t2⟩ := add_sub_congr_terms ha hb
  unfold Eqv add; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul, t1, t2]

theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (sub a1 b1) (sub a2 b2) := by
  have ⟨t1, t2⟩ := add_sub_congr_terms ha hb
  unfold Eqv sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul, t1, t2]

theorem mulNat_zero (a : Dyad) : Eqv (mulNat a 0) zero := by
  unfold Eqv mulNat zero; dsimp only; simp

theorem mulNat_succ (a : Dyad) (n : Nat) : Eqv (mulNat a (n + 1)) (add (mulNat a n) a) := by
  unfold Eqv mulNat add; dsimp only
  have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [hc, Int.pow_add, Int.mul_add, Int.mul_one, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem add_comm (a b : Dyad) : Eqv (add a b) (add b a) := by
  unfold Eqv add; dsimp only; rw [Nat.add_comm a.exp b.exp, Int.add_comm]

theorem add_assoc (a b c : Dyad) : Eqv (add (add a b) c) (add a (add b c)) := by
  unfold Eqv add; dsimp only; rw [Nat.add_assoc]; congr 1
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul, Int.add_assoc]; congr 1
  · exact Int.mul_assoc _ _ _
  · congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    · rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]

theorem add_zero (a : Dyad) : Eqv (add a zero) a := by unfold Eqv add zero; dsimp only; simp
theorem zero_add (a : Dyad) : Eqv (add zero a) a := eqv_trans (add_comm zero a) (add_zero a)
theorem sub_zero (a : Dyad) : Eqv (sub a zero) a := by unfold Eqv sub zero; dsimp only; simp

theorem add_ofNat_ofNat (m n : Nat) : Eqv (add (ofNat m) (ofNat n)) (ofNat (m + n)) := by
  unfold Eqv add ofNat; dsimp only; simp

theorem add_sub_cancel (a b : Dyad) : Eqv (add (sub a b) b) a := by
  unfold Eqv add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.sub_mul]
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
            b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := Int.mul_assoc _ _ _
  rw [h1, Int.sub_add_cancel]; simp only [Int.mul_assoc]; congr 1
  rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]

theorem sub_add_cancel (a b : Dyad) : Eqv (sub (add a b) b) a := by
  unfold Eqv add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.add_mul]
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
            b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := Int.mul_assoc _ _ _
  rw [h1, Int.add_sub_cancel]; simp only [Int.mul_assoc]; congr 1
  rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]

theorem sub_sub_eq_sub_add (a b c : Dyad) : Eqv (sub (sub a b) c) (sub a (add b c)) := by
  unfold Eqv add sub; dsimp only; rw [Nat.add_assoc]; congr 1
  rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.add_mul, Int.sub_sub]; congr 1
  · exact Int.mul_assoc _ _ _
  · congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    · rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]

theorem sub_sub_self_right (c x : Dyad) : Eqv (sub c (sub c x)) x := by
  unfold Eqv sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have t1 : c.num * ((2 ^ c.exp : Int) * (2 ^ x.exp : Int)) * (2 ^ x.exp : Int) =
            c.num * (2 ^ x.exp : Int) * (2 ^ c.exp : Int) * (2 ^ x.exp : Int) := by ac_rfl
  have t2 : x.num * (2 ^ c.exp : Int) * (2 ^ c.exp : Int) * (2 ^ x.exp : Int) =
            x.num * ((2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ x.exp : Int))) := by ac_rfl
  rw [t1, t2]; omega

theorem add_lt_iff_lt_sub {a b c : Dyad} : Lt a (add b c) ↔ Lt (sub a c) b := by
  unfold Lt add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
  have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc]
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]
  rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem add_le_iff_le_sub {a b c : Dyad} : Le (add b c) a ↔ Le b (sub a c) := by
  unfold Le add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
  have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc]
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]
  rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem lt_add_iff_sub_lt {a b c : Dyad} : Lt (add a c) b ↔ Lt a (sub b c) := by
  unfold Lt add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
  have e1 : b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc]
  have e2 : c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  have e3 : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int)]
  rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem le_add_iff_sub_le {a b c : Dyad} : Le a (add b c) ↔ Le (sub a c) b := by
  unfold Le add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
  have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc]
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]
  rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  simp only [Eqv, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  simp only [Eqv, dbl] at h ⊢; rw [Int.mul_assoc, h, ← Int.mul_assoc]

theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by
  simp only [Eqv, addOne] at h ⊢; rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  simp only [Eqv, subOne] at h ⊢; rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem addOne_eqv_add_one (a : Dyad) : Eqv (addOne a) (add a one) := by
  unfold Eqv addOne add one; dsimp only; simp

theorem subOne_eqv_sub_one (a : Dyad) : Eqv (subOne a) (sub a one) := by
  unfold Eqv subOne sub one; dsimp only; simp

theorem half_eqv_scale2_neg1 (a : Dyad) : Eqv (half a) (scale2 a (-1)) := rfl

theorem dbl_eqv_scale2_pos1 (a : Dyad) : Eqv (dbl a) (scale2 a 1) := by
  unfold Eqv dbl scale2; dsimp only; rw [int_pow2_one, Int.mul_comm 2 a.num]

theorem scale2_congr (s : Int) {a b : Dyad} (h : Eqv a b) : Eqv (scale2 a s) (scale2 b s) := by
  cases s with
  | ofNat k =>
    simp only [Eqv, scale2] at h ⊢
    rw [int_mul_swap a.num, h, int_mul_swap b.num]
  | negSucc k =>
    simp only [Eqv, scale2] at h ⊢
    have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem scale2_lt_iff (s : Int) {a b : Dyad} : Lt (scale2 a s) (scale2 b s) ↔ Lt a b := by
  cases s with
  | ofNat k =>
    simp only [Lt, scale2]
    rw [int_mul_swap a.num, int_mul_swap b.num]
    exact ⟨fun h => int_mul_lt_cancel_right_pos (pow2_pos_int k) h,
           fun h => Int.mul_lt_mul_of_pos_right h (pow2_pos_int k)⟩
  | negSucc k =>
    simp only [Lt, scale2]
    have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc]
    exact ⟨fun h => int_mul_lt_cancel_right_pos (pow2_pos_int (k + 1)) h,
           fun h => Int.mul_lt_mul_of_pos_right h (pow2_pos_int (k + 1))⟩

theorem scale2_le_iff (s : Int) {a b : Dyad} : Le (scale2 a s) (scale2 b s) ↔ Le a b := by
  cases s with
  | ofNat k =>
    simp only [Le, scale2]
    rw [int_mul_swap a.num, int_mul_swap b.num]
    exact ⟨fun h => int_mul_le_cancel_right_pos (pow2_pos_int k) h,
           fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int k))⟩
  | negSucc k =>
    simp only [Le, scale2]
    have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc]
    exact ⟨fun h => int_mul_le_cancel_right_pos (pow2_pos_int (k + 1)) h,
           fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int (k + 1)))⟩

theorem scale2_zero (a : Dyad) : Eqv (scale2 a 0) a := by
  unfold Eqv scale2; dsimp only; simp

theorem scale2_zero_val (s : Int) : Eqv (scale2 zero s) zero := by
  cases s <;> unfold Eqv scale2 zero <;> dsimp only <;> simp

theorem scale2_one_neg (k : Nat) : Eqv (scale2 one (-(k : Int))) (invPow2 k) := by
  cases k with
  | zero => exact scale2_zero one
  | succ m =>
    have h : -((m + 1 : Nat) : Int) = Int.negSucc m := rfl
    rw [h]; unfold Eqv scale2 one invPow2; dsimp only; simp [Nat.zero_add]

theorem scale2_invPow2_pos (k : Nat) : Eqv (scale2 (invPow2 k) (k : Int)) one := by
  unfold Eqv scale2 invPow2 one; dsimp only; simp

theorem scale2_add (a b : Dyad) (s : Int) :
    Eqv (scale2 (add a b) s) (add (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold Eqv scale2 add; dsimp only
    rw [Int.add_mul, Int.mul_assoc, int_mul_swap a.num, int_mul_swap b.num, ← Int.mul_assoc a.num]
  | negSucc k =>
    unfold Eqv scale2 add; dsimp only
    have hp1 : (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) =
               (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; congr 1; omega
    have hp2 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    have hp3 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    rw [hp1, hp2, hp3, Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl

theorem scale2_sub (a b : Dyad) (s : Int) :
    Eqv (scale2 (sub a b) s) (sub (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold Eqv scale2 sub; dsimp only
    rw [Int.sub_mul, Int.mul_assoc, int_mul_swap a.num, int_mul_swap b.num, ← Int.mul_assoc a.num]
  | negSucc k =>
    unfold Eqv scale2 sub; dsimp only
    have hp1 : (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) =
               (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; congr 1; omega
    have hp2 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    have hp3 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    rw [hp1, hp2, hp3, Int.sub_mul, Int.sub_mul]
    congr 1 <;> ac_rfl

theorem scale2_scale2 (a : Dyad) (s1 s2 : Int) :
    Eqv (scale2 (scale2 a s1) s2) (scale2 a (s1 + s2)) := by
  cases s1 with
  | ofNat k =>
    cases s2 with
    | ofNat m =>
      have hsum : Int.ofNat k + Int.ofNat m = Int.ofNat (k + m) := rfl
      rw [hsum]; unfold scale2 Eqv; dsimp only; rw [Int.pow_add]; ac_rfl
    | negSucc m =>
      by_cases hkm : m + 1 ≤ k
      · have hsum : Int.ofNat k + Int.negSucc m = Int.ofNat (k - (m + 1)) := by
          change (k : Int) + -((m + 1 : Nat) : Int) = ((k - (m + 1) : Nat) : Int); omega
        rw [hsum]; unfold scale2 Eqv; dsimp only
        have hp1 : (2 ^ k : Int) = (2 ^ (k - (m + 1)) : Int) * (2 ^ (m + 1) : Int) := by
          rw [← Int.pow_add]; congr 1; omega
        have hp2 : (2 ^ (a.exp + m + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (m + 1) : Int) := by
          rw [← Int.pow_add]; rfl
        rw [hp1, hp2]; simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
      · have hsum : Int.ofNat k + Int.negSucc m = Int.negSucc (m - k) := by
          change (k : Int) + -((m + 1 : Nat) : Int) = -((m - k + 1 : Nat) : Int); omega
        rw [hsum]; unfold scale2 Eqv; dsimp only
        have hp : (2 ^ (a.exp + m + 1) : Int) = (2 ^ (a.exp + (m - k) + 1) : Int) * (2 ^ k : Int) := by
          rw [← Int.pow_add]; congr 1; omega
        rw [hp]; simp only [Int.mul_assoc]; congr 1; exact Int.mul_comm _ _
  | negSucc j =>
    cases s2 with
    | ofNat m =>
      by_cases hjm : j + 1 ≤ m
      · have hsum : Int.negSucc j + Int.ofNat m = Int.ofNat (m - (j + 1)) := by
          change -((j + 1 : Nat) : Int) + (m : Int) = ((m - (j + 1) : Nat) : Int); omega
        rw [hsum]; unfold scale2 Eqv; dsimp only
        have hp1 : (2 ^ m : Int) = (2 ^ (m - (j + 1)) : Int) * (2 ^ (j + 1) : Int) := by
          rw [← Int.pow_add]; congr 1; omega
        have hp2 : (2 ^ (a.exp + j + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (j + 1) : Int) := by
          rw [← Int.pow_add]; rfl
        rw [hp1, hp2]; simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
      · have hsum : Int.negSucc j + Int.ofNat m = Int.negSucc (j - m) := by
          change -((j + 1 : Nat) : Int) + (m : Int) = -((j - m + 1 : Nat) : Int); omega
        rw [hsum]; unfold scale2 Eqv; dsimp only
        have hp : (2 ^ (a.exp + j + 1) : Int) = (2 ^ (a.exp + (j - m) + 1) : Int) * (2 ^ m : Int) := by
          rw [← Int.pow_add]; congr 1; omega
        rw [hp]; simp only [Int.mul_assoc]; congr 1; exact Int.mul_comm _ _
    | negSucc m =>
      have hsum : Int.negSucc j + Int.negSucc m = Int.negSucc (j + m + 1) := by
        change -((j + 1 : Nat) : Int) + -((m + 1 : Nat) : Int) = -((j + m + 2 : Nat) : Int); omega
      rw [hsum]; unfold scale2 Eqv; dsimp only
      have hexp : a.exp + j + 1 + m + 1 = a.exp + (j + m + 1) + 1 := by omega
      rw [hexp]

theorem scale2_scale2_neg (a : Dyad) (s : Int) : Eqv (scale2 (scale2 a s) (-s)) a := by
  have h := scale2_scale2 a s (-s)
  have hz : s + -s = 0 := by omega
  rw [hz] at h; exact eqv_trans h (scale2_zero a)

theorem scale2_inj {d : Dyad} {s1 s2 : Int} (hd : Lt zero d)
    (hsc : Eqv (scale2 d s1) (scale2 d s2)) : s1 = s2 := by
  have h1 := eqv_trans (scale2_congr (-s2) hsc) (scale2_scale2_neg d s2)
  have h2 := eqv_trans (eqv_symm (scale2_scale2 d s1 (-s2))) h1
  have hd_pos : (0 : Int) < d.num := by
    unfold Lt zero at hd; dsimp only at hd
    simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at hd; exact hd
  cases hdiff : s1 + -s2 with
  | ofNat m =>
    cases m with
    | zero => change s1 + -s2 = 0 at hdiff; omega
    | succ m' =>
      rw [hdiff] at h2; unfold Eqv scale2 at h2; dsimp only at h2
      have hpow : (2 : Int) ≤ (2 ^ (m' + 1) : Int) := by rw [Int.pow_succ]; have := pow2_pos_int m'; omega
      have hmul : d.num * (2 ^ (m' + 1) : Int) = d.num := int_mul_cancel_right_pos (pow2_pos_int d.exp) h2
      have hgt : d.num * 2 ≤ d.num * (2 ^ (m' + 1) : Int) := Int.mul_le_mul_of_nonneg_left hpow (by omega)
      omega
  | negSucc m' =>
    rw [hdiff] at h2; unfold Eqv scale2 at h2; dsimp only at h2
    have hp : (2 ^ (d.exp + m' + 1) : Int) = (2 ^ d.exp : Int) * (2 ^ (m' + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    rw [hp, ← Int.mul_assoc] at h2
    have hmul : d.num = d.num * (2 ^ (m' + 1) : Int) :=
      int_mul_cancel_right_pos (pow2_pos_int d.exp) (by rw [h2]; ac_rfl)
    have hpow : (2 : Int) ≤ (2 ^ (m' + 1) : Int) := by rw [Int.pow_succ]; have := pow2_pos_int m'; omega
    have hgt : d.num * 2 ≤ d.num * (2 ^ (m' + 1) : Int) := Int.mul_le_mul_of_nonneg_left hpow (by omega)
    omega

end Dyad

-- =============================================================================
-- Exact `2×2` Dyadic-Affine Group (`AffineGerm`) & `O(log t)` Binary Exponentiation
-- =============================================================================

/-- Exact 1D dyadic-affine germ `u ↦ 2^{slope} * u + offset` (equivalently `2×2` upper-triangular
    affine matrix `[[2^slope, offset], [0, 1]]`). -/
structure AffineGerm where
  slope  : Int
  offset : Dyad
  deriving DecidableEq, Repr

namespace AffineGerm

def id : AffineGerm := ⟨0, Dyad.zero⟩

/-- Mathematical evaluation `2^{g.slope} * u + g.offset`. -/
def apply (g : AffineGerm) (u : Dyad) : Dyad :=
  Dyad.add (Dyad.scale2 u g.slope) g.offset

/-- Aligned executable evaluation (prevents exponent growth on aligned terms!). -/
def applyAlign (g : AffineGerm) (u : Dyad) : Dyad :=
  Dyad.addAlign (Dyad.scale2Align u g.slope) g.offset

theorem applyAlign_eqv_apply (g : AffineGerm) (u : Dyad) :
    Dyad.Eqv (g.applyAlign u) (g.apply u) :=
  Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _)
    (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 u g.slope) (Dyad.eqv_refl _))

theorem apply_congr (g : AffineGerm) {u v : Dyad} (h : Dyad.Eqv u v) :
    Dyad.Eqv (g.apply u) (g.apply v) :=
  Dyad.add_congr (Dyad.scale2_congr g.slope h) (Dyad.eqv_refl _)

theorem apply_id (u : Dyad) : Dyad.Eqv (id.apply u) u :=
  Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero u)

/-- Left-to-right `2×2` affine composition `(g1 ; g2)(u) = g2(g1(u))`. -/
def comp (g1 g2 : AffineGerm) : AffineGerm where
  slope  := g1.slope + g2.slope
  offset := Dyad.addAlign (Dyad.scale2Align g1.offset g2.slope) g2.offset

theorem comp_apply_eqv (g1 g2 : AffineGerm) (u : Dyad) :
    Dyad.Eqv ((comp g1 g2).apply u) (g2.apply (g1.apply u)) := by
  have hL : Dyad.Eqv ((comp g1 g2).apply u)
      (Dyad.add (Dyad.scale2 u (g1.slope + g2.slope))
        (Dyad.add (Dyad.scale2 g1.offset g2.slope) g2.offset)) :=
    Dyad.add_congr (Dyad.eqv_refl _)
      (Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _)
        (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.eqv_refl _)))
  have hR : Dyad.Eqv (g2.apply (g1.apply u))
      (Dyad.add (Dyad.add (Dyad.scale2 (Dyad.scale2 u g1.slope) g2.slope)
                          (Dyad.scale2 g1.offset g2.slope)) g2.offset) :=
    Dyad.add_congr (Dyad.scale2_add _ _ g2.slope) (Dyad.eqv_refl _)
  exact Dyad.eqv_trans hL
    (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _))
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.add_congr (Dyad.eqv_symm (Dyad.scale2_scale2 u g1.slope g2.slope))
        (Dyad.eqv_refl _)) (Dyad.eqv_refl _)) (Dyad.eqv_symm hR)))

/-- Literal unary `t`-fold composition `iter g t = g^t`. -/
def iter (g : AffineGerm) : Nat → AffineGerm
  | 0 => id
  | t + 1 => comp (iter g t) g

theorem iter_apply_add (g : AffineGerm) (a b : Nat) (u : Dyad) :
    Dyad.Eqv ((iter g (a + b)).apply u) ((iter g b).apply ((iter g a).apply u)) := by
  induction b with
  | zero => exact Dyad.eqv_symm (apply_id _)
  | succ m ih =>
    have h1 := comp_apply_eqv (iter g (a + m)) g u
    have h2 := comp_apply_eqv (iter g m) g ((iter g a).apply u)
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (g.apply_congr ih) (Dyad.eqv_symm h2))

theorem iter_comp_comm_apply (g : AffineGerm) (n : Nat) (u : Dyad) :
    Dyad.Eqv ((iter g n).apply (g.apply u)) (g.apply ((iter g n).apply u)) := by
  have h1 := iter_apply_add g 1 n u
  have h2 := iter_apply_add g n 1 u
  have h1n : 1 + n = n + 1 := Nat.add_comm 1 n
  rw [h1n] at h1
  have hg1 : ∀ v, Dyad.Eqv ((iter g 1).apply v) (g.apply v) := fun v =>
    Dyad.eqv_trans (comp_apply_eqv id g v) (g.apply_congr (apply_id v))
  exact Dyad.eqv_trans ((iter g n).apply_congr (Dyad.eqv_symm (hg1 u)))
    (Dyad.eqv_trans (Dyad.eqv_symm h1) (Dyad.eqv_trans h2 (hg1 _)))

/-- Exact `O(1)` stationary power (`g.slope = 0`): `(0, c)^t = (0, t * c)`! -/
def powStationary (c : Dyad) (t : Nat) : AffineGerm :=
  if c.num == 0 then id else ⟨0, Dyad.mulNat c t⟩

theorem powStationary_sound (c : Dyad) (t : Nat) (u : Dyad) :
    Dyad.Eqv ((powStationary c t).apply u) ((iter ⟨0, c⟩ t).apply u) := by
  have hmul : ∀ n v, Dyad.Eqv ((AffineGerm.mk 0 (Dyad.mulNat c n)).apply v) ((iter ⟨0, c⟩ n).apply v) := by
    intro n
    induction n with
    | zero =>
      intro v
      have h1 : Dyad.Eqv ((AffineGerm.mk 0 (Dyad.mulNat c 0)).apply v) v :=
        Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero v) (Dyad.mulNat_zero c)) (Dyad.add_zero v)
      exact Dyad.eqv_trans h1 (Dyad.eqv_symm (apply_id v))
    | succ m ih =>
      intro v
      have hL : Dyad.Eqv ((AffineGerm.mk 0 (Dyad.mulNat c (m + 1))).apply v)
                         (Dyad.add (Dyad.add v (Dyad.mulNat c m)) c) :=
        Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero v) (Dyad.mulNat_succ c m))
          (Dyad.eqv_symm (Dyad.add_assoc v (Dyad.mulNat c m) c))
      have hR : Dyad.Eqv ((iter ⟨0, c⟩ (m + 1)).apply v)
                         (Dyad.add ((iter ⟨0, c⟩ m).apply v) c) :=
        Dyad.eqv_trans (comp_apply_eqv (iter ⟨0, c⟩ m) ⟨0, c⟩ v)
          (Dyad.add_congr (Dyad.scale2_zero _) (Dyad.eqv_refl c))
      have hih : Dyad.Eqv (Dyad.add v (Dyad.mulNat c m)) ((iter ⟨0, c⟩ m).apply v) :=
        Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_symm (Dyad.scale2_zero v)) (Dyad.eqv_refl _)) (ih v)
      exact Dyad.eqv_trans hL (Dyad.eqv_trans (Dyad.add_congr hih (Dyad.eqv_refl c)) (Dyad.eqv_symm hR))
  unfold powStationary
  cases hc : (c.num == 0) with
  | false => exact hmul t u
  | true =>
    have hc0 : c.num = 0 := beq_iff_eq.mp hc
    have hcz : Dyad.Eqv (Dyad.mulNat c t) Dyad.zero := by
      unfold Dyad.Eqv Dyad.mulNat Dyad.zero; dsimp only; rw [hc0]; simp
    have hid : Dyad.Eqv (id.apply u) ((AffineGerm.mk 0 (Dyad.mulNat c t)).apply u) :=
      Dyad.eqv_trans (apply_id u)
        (Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero u) hcz) (Dyad.add_zero u)))
    exact Dyad.eqv_trans hid (hmul t u)

/-- Pure structurally recursive `O(log t)` binary exponentiation of `2×2` affine germs!
    For any `t < 2 ^ bits`, computes `acc ; base^t` in `≤ bits` squarings/multiplications! -/
def powBinAux : Nat → AffineGerm → AffineGerm → Nat → AffineGerm
  | 0, _, acc, _ => acc
  | bits + 1, base, acc, t =>
    if t = 0 then acc
    else
      let acc' := if t % 2 = 1 then comp acc base else acc
      powBinAux bits (comp base base) acc' (t / 2)

/-- Exact binary-exponentiated `AffineGerm` power with `O(1)` stationary fast-path! -/
def powFast (bits : Nat) (g : AffineGerm) (t : Nat) : AffineGerm :=
  if g.slope == 0 then powStationary g.offset t
  else powBinAux bits g id t

theorem powBinAux_sound :
    ∀ (bits : Nat) (base acc : AffineGerm) (t : Nat) (u : Dyad),
      t < 2 ^ bits →
      Dyad.Eqv ((powBinAux bits base acc t).apply u)
               ((iter base t).apply (acc.apply u)) := by
  intro bits
  induction bits with
  | zero =>
    intro base acc t u ht
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    unfold powBinAux; exact Dyad.eqv_symm (apply_id _)
  | succ b ih =>
    intro base acc t u ht
    unfold powBinAux
    by_cases ht0 : t = 0
    · subst ht0; simp only [ite_true]; exact Dyad.eqv_symm (apply_id _)
    · simp only [ht0, ite_false]
      have hhalf : t / 2 < 2 ^ b := by rw [Nat.pow_succ] at ht; omega
      have hsq : ∀ n v, Dyad.Eqv ((iter (comp base base) n).apply v) ((iter base (2 * n)).apply v) := by
        intro n
        induction n with
        | zero => intro v; exact Dyad.eqv_refl _
        | succ m ihm =>
          intro v
          have hL := Dyad.eqv_trans (comp_apply_eqv (iter (comp base base) m) (comp base base) v)
            (Dyad.eqv_trans (comp_apply_eqv base base _) (base.apply_congr (base.apply_congr (ihm v))))
          have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
          rw [h2m]
          have hR1 := comp_apply_eqv (iter base (2 * m + 1)) base v
          have hR2 := comp_apply_eqv (iter base (2 * m)) base v
          exact Dyad.eqv_trans hL (Dyad.eqv_symm (Dyad.eqv_trans hR1 (base.apply_congr hR2)))
      by_cases hmod : t % 2 = 1
      · simp only [hmod, ite_true]
        have h1 := ih (comp base base) (comp acc base) (t / 2) u hhalf
        have h2 := Dyad.eqv_trans h1 (hsq (t / 2) ((comp acc base).apply u))
        have h3 := Dyad.eqv_trans h2 ((iter base (2 * (t / 2))).apply_congr (comp_apply_eqv acc base u))
        have h4 := Dyad.eqv_trans h3 (iter_comp_comm_apply base (2 * (t / 2)) (acc.apply u))
        have h5 : Dyad.Eqv ((powBinAux b (comp base base) (comp acc base) (t / 2)).apply u)
                           ((iter base (2 * (t / 2) + 1)).apply (acc.apply u)) :=
          Dyad.eqv_trans h4 (Dyad.eqv_symm (comp_apply_eqv (iter base (2 * (t / 2))) base (acc.apply u)))
        have hteq : 2 * (t / 2) + 1 = t := by omega
        rw [hteq] at h5; exact h5
      · simp only [hmod, ite_false]
        have h1 := ih (comp base base) acc (t / 2) u hhalf
        have h2 := Dyad.eqv_trans h1 (hsq (t / 2) (acc.apply u))
        have hteq : 2 * (t / 2) = t := by omega
        rw [hteq] at h2; exact h2

theorem powFast_sound (bits : Nat) (g : AffineGerm) (t : Nat) (u : Dyad) (ht : t < 2 ^ bits) :
    Dyad.Eqv ((powFast bits g t).apply u) ((iter g t).apply u) := by
  unfold powFast
  cases hs : (g.slope == 0) with
  | true =>
    have hs0 : g.slope = 0 := beq_iff_eq.mp hs
    cases g with
    | mk sl off =>
      dsimp only at hs0 ⊢; subst hs0
      exact powStationary_sound off t u
  | false =>
    exact Dyad.eqv_trans (powBinAux_sound bits g id t u ht) ((iter g t).apply_congr (apply_id u))

end AffineGerm

-- =============================================================================
-- Thompson's Group `F` Homeomorphisms (`DyadHomeo` & `DyadBijection`)
-- =============================================================================

structure DyadHomeo where
  fwd : Dyad → Dyad
  congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)

/-- Strictly increasing bijective element of Thompson's group `F` on `(0, ∞)`. -/
structure DyadBijection where
  fwd : DyadHomeo
  inv : DyadHomeo
  leftInv : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv (inv.fwd (fwd.fwd x)) x
  rightInv : ∀ y, Dyad.Lt Dyad.zero y → Dyad.Eqv (fwd.fwd (inv.fwd y)) y
  posPres : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (fwd.fwd x)
  invPosPres : ∀ y, Dyad.Lt Dyad.zero y → Dyad.Lt Dyad.zero (inv.fwd y)
  monoLt : ∀ {x y}, Dyad.Lt Dyad.zero x → Dyad.Lt x y → Dyad.Lt (fwd.fwd x) (fwd.fwd y)

namespace DyadHomeo

def id : DyadHomeo where
  fwd x := x
  congr h := h

/-- Left-to-right composition `(u ; v)(x) = v(u(x))`, matching S8S10 `OpNet` wire order. -/
def comp (u v : DyadHomeo) : DyadHomeo where
  fwd x := v.fwd (u.fwd x)
  congr h := v.congr (u.congr h)

/-- Exact `t`-fold iterate `iterPow h t = h^t`. -/
def iterPow (h : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | t + 1 => comp (iterPow h t) h

/-- Exact conjugation `conj wInv wFwd g = wInv ; g ; wFwd`. -/
def conj (wInv wFwd g : DyadHomeo) : DyadHomeo :=
  comp wInv (comp g wFwd)

/-- Thompson's generator `x_0`: `2x` on `(0, 1]`, `x + 1` on `(1, ∞)`. -/
def genx : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
  congr := by
    intro x y hxy
    have hiff : Dyad.leb x Dyad.one = Dyad.leb y Dyad.one := by
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · rfl
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx)
          ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy)
          ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · rfl
    rw [hiff]
    cases Dyad.leb y Dyad.one with
    | true => exact Dyad.dbl_congr hxy
    | false => exact Dyad.addOne_congr hxy

/-- Thompson's inverse generator `X_0 = x_0^{-1}`: `x/2` on `(0, 2]`, `x - 1` on `(2, ∞)`. -/
def genX : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
  congr := by
    intro x y hxy
    have hiff : Dyad.leb x Dyad.two = Dyad.leb y Dyad.two := by
      cases hx : Dyad.leb x Dyad.two <;> cases hy : Dyad.leb y Dyad.two
      · rfl
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx)
          ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy)
          ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · rfl
    rw [hiff]
    cases Dyad.leb y Dyad.two with
    | true => exact Dyad.half_congr hxy
    | false => exact Dyad.subOne_congr hxy

/-- Right-shift lift `lift h`: `id` on `(0, 1]`, `1 + h(x - 1)` on `(1, ∞)`. -/
def lift (h : DyadHomeo) : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then x else Dyad.addOne (h.fwd (Dyad.subOne x))
  congr := by
    intro x y hxy
    have hiff : Dyad.leb x Dyad.one = Dyad.leb y Dyad.one := by
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · rfl
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx)
          ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy)
          ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · rfl
    rw [hiff]
    cases Dyad.leb y Dyad.one with
    | true => exact hxy
    | false => exact Dyad.addOne_congr (h.congr (Dyad.subOne_congr hxy))

theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) :
    Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by
  unfold genx; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem genx_of_gt_one {x : Dyad} (h : Dyad.Lt Dyad.one x) :
    Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by
  unfold genx; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _

theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) :
    Dyad.Eqv (genX.fwd x) (Dyad.half x) := by
  unfold genX; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem genX_of_gt_two {x : Dyad} (h : Dyad.Lt Dyad.two x) :
    Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  unfold genX; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _

theorem lift_of_le_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((lift h).fwd x) x := by
  unfold lift; dsimp only; rw [Dyad.leb_true_iff.mpr hx]; exact Dyad.eqv_refl _

theorem lift_of_gt_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.one x) :
    Dyad.Eqv ((lift h).fwd x) (Dyad.addOne (h.fwd (Dyad.subOne x))) := by
  unfold lift; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; exact Dyad.eqv_refl _

theorem genx_genX_cancel (x : Dyad) : Dyad.Eqv (genX.fwd (genx.fwd x)) x := by
  cases Dyad.le_or_lt x Dyad.one with
  | inl hle =>
    have h1 := genx_of_le_one hle
    have h2 : Dyad.Le (Dyad.dbl x) Dyad.two := by
      unfold Dyad.Le Dyad.one at hle; unfold Dyad.Le Dyad.dbl Dyad.two; dsimp only at hle ⊢; omega
    have h3 := genX_of_le_two ((Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp h2)
    have h4 : Dyad.Eqv (Dyad.half (Dyad.dbl x)) x := by
      unfold Dyad.Eqv Dyad.half Dyad.dbl; dsimp only; rw [Int.pow_succ]; ac_rfl
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.half_congr h1) h4)
  | inr hgt =>
    have h1 := genx_of_gt_one hgt
    have h2 : Dyad.Lt Dyad.two (Dyad.addOne x) := by
      unfold Dyad.Lt Dyad.one at hgt; unfold Dyad.Lt Dyad.addOne Dyad.two; dsimp only at hgt ⊢; omega
    have h3 := genX_of_gt_two ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp h2)
    have h4 : Dyad.Eqv (Dyad.subOne (Dyad.addOne x)) x := by
      unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; rw [Int.add_sub_cancel]
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.subOne_congr h1) h4)

theorem genX_genx_cancel (x : Dyad) : Dyad.Eqv (genx.fwd (genX.fwd x)) x := by
  cases Dyad.le_or_lt x Dyad.two with
  | inl hle =>
    have h1 := genX_of_le_two hle
    have h2 : Dyad.Le (Dyad.half x) Dyad.one := by
      unfold Dyad.Le Dyad.two at hle; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hle ⊢
      rw [Int.pow_succ]; omega
    have h3 := genx_of_le_one ((Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp h2)
    have h4 : Dyad.Eqv (Dyad.dbl (Dyad.half x)) x := by
      unfold Dyad.Eqv Dyad.half Dyad.dbl; dsimp only; rw [Int.pow_succ]; ac_rfl
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.dbl_congr h1) h4)
  | inr hgt =>
    have h1 := genX_of_gt_two hgt
    have h2 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
      unfold Dyad.Lt Dyad.two at hgt; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hgt ⊢; omega
    have h3 := genx_of_gt_one ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp h2)
    have h4 : Dyad.Eqv (Dyad.addOne (Dyad.subOne x)) x := by
      unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; rw [Int.sub_add_cancel]
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.addOne_congr h1) h4)

theorem genx_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genx.fwd x) := by
  cases Dyad.le_or_lt x Dyad.one with
  | inl hle =>
    have h1 := genx_of_le_one hle
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp (by
      unfold Dyad.Lt Dyad.zero at hx; unfold Dyad.Lt Dyad.zero Dyad.dbl; dsimp only at hx ⊢; omega)
  | inr hgt =>
    have h1 := genx_of_gt_one hgt
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp (by
      unfold Dyad.Lt Dyad.one at hgt; unfold Dyad.Lt Dyad.zero Dyad.addOne; dsimp only at hgt ⊢
      have := Dyad.pow2_pos_int x.exp; omega)

theorem genX_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (genX.fwd x) := by
  cases Dyad.le_or_lt x Dyad.two with
  | inl hle =>
    have h1 := genX_of_le_two hle
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp (by
      unfold Dyad.Lt Dyad.zero at hx; unfold Dyad.Lt Dyad.zero Dyad.half; dsimp only at hx ⊢; omega)
  | inr hgt =>
    have h1 := genX_of_gt_two hgt
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp (by
      unfold Dyad.Lt Dyad.two at hgt; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hgt ⊢
      have := Dyad.pow2_pos_int x.exp; omega)

theorem genX_monoLt {x y : Dyad} (hxy : Dyad.Lt x y) : Dyad.Lt (genX.fwd x) (genX.fwd y) := by
  cases Dyad.le_or_lt x Dyad.two with
  | inl hx2 =>
    have hfx := genX_of_le_two hx2
    cases Dyad.le_or_lt y Dyad.two with
    | inl hy2 =>
      have hfy := genX_of_le_two hy2
      exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm hfy)).mp (by
        unfold Dyad.Lt at hxy; unfold Dyad.Lt Dyad.half; dsimp only at hxy ⊢
        rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
        exact Int.mul_lt_mul_of_pos_right hxy (by decide))
    | inr hy2 =>
      have hfy := genX_of_gt_two hy2
      have hle1 : Dyad.Le (Dyad.half x) Dyad.one := by
        unfold Dyad.Le Dyad.two at hx2; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hx2 ⊢
        rw [Int.pow_succ]; omega
      have hgt1 : Dyad.Lt Dyad.one (Dyad.subOne y) := by
        unfold Dyad.Lt Dyad.two at hy2; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hy2 ⊢; omega
      exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm hfy)).mp (Dyad.lt_of_le_of_lt hle1 hgt1)
  | inr hx2 =>
    have hfx := genX_of_gt_two hx2
    have hy2 := Dyad.lt_trans hx2 hxy
    have hfy := genX_of_gt_two hy2
    exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm hfy)).mp (by
      unfold Dyad.Lt at hxy; unfold Dyad.Lt Dyad.subOne; dsimp only at hxy ⊢
      rw [Int.sub_mul, Int.sub_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ y.exp : Int)]; omega)

theorem iterPow_add (h : DyadHomeo) (a b : Nat) (x : Dyad) :
    Dyad.Eqv ((iterPow h (a + b)).fwd x) ((iterPow h b).fwd ((iterPow h a).fwd x)) := by
  induction b with
  | zero => exact Dyad.eqv_refl _
  | succ m ih =>
    change Dyad.Eqv (h.fwd ((iterPow h (a + m)).fwd x)) (h.fwd ((iterPow h m).fwd ((iterPow h a).fwd x)))
    exact h.congr ih

theorem iterPow_congr_fn {h1 h2 : DyadHomeo} (heq : ∀ x, Dyad.Eqv (h1.fwd x) (h2.fwd x)) :
    ∀ (t : Nat) (x : Dyad), Dyad.Eqv ((iterPow h1 t).fwd x) ((iterPow h2 t).fwd x) := by
  intro t
  induction t with
  | zero => intro x; exact Dyad.eqv_refl x
  | succ m ih =>
    intro x
    change Dyad.Eqv (h1.fwd ((iterPow h1 m).fwd x)) (h2.fwd ((iterPow h2 m).fwd x))
    exact Dyad.eqv_trans (heq _) (h2.congr (ih x))

theorem iterPow_pow2_succ (h : DyadHomeo) (k : Nat) (x : Dyad) :
    Dyad.Eqv ((iterPow h (2 ^ (k + 1))).fwd x) ((comp (iterPow h (2 ^ k)) (iterPow h (2 ^ k))).fwd x) := by
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  rw [h2]; exact iterPow_add h (2 ^ k) (2 ^ k) x

theorem iterPow_genx_gt_one :
    ∀ (s : Nat) (x : Dyad), Dyad.Lt Dyad.one x →
      Dyad.Eqv ((iterPow genx s).fwd x) (Dyad.add x (Dyad.ofNat s)) := by
  intro s
  induction s with
  | zero => intro x _; exact Dyad.eqv_symm (Dyad.add_zero x)
  | succ m ih =>
    intro x hx
    have hih := ih x hx
    have hgt1 : Dyad.Lt Dyad.one (Dyad.add x (Dyad.ofNat m)) := by
      have h1 : Dyad.Le x (Dyad.add x (Dyad.ofNat m)) := by
        unfold Dyad.Le Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
        rw [Int.add_mul]
        have hpos := Dyad.pow2_pos_int x.exp
        have hm' : (0 : Int) ≤ (m : Int) * (2 ^ x.exp : Int) * (2 ^ x.exp : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt hpos)) (Int.le_of_lt hpos)
        omega
      exact Dyad.lt_of_lt_of_le hx h1
    have hgt1' := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hih)).mp hgt1
    change Dyad.Eqv (genx.fwd ((iterPow genx m).fwd x)) (Dyad.add x (Dyad.ofNat (m + 1)))
    have hstep := Dyad.eqv_trans (genx_of_gt_one hgt1') (Dyad.addOne_congr hih)
    have hstep2 := Dyad.eqv_trans hstep (Dyad.addOne_eqv_add_one _)
    have hassoc := Dyad.eqv_trans hstep2 (Dyad.add_assoc x (Dyad.ofNat m) Dyad.one)
    exact Dyad.eqv_trans hassoc (Dyad.add_congr (Dyad.eqv_refl x) (Dyad.add_ofNat_ofNat m 1))

theorem iterPow_genX_gt_succ :
    ∀ (s : Nat) (x : Dyad), Dyad.Lt (Dyad.ofNat (s + 1)) x →
      Dyad.Eqv ((iterPow genX s).fwd x) (Dyad.sub x (Dyad.ofNat s)) := by
  intro s
  induction s with
  | zero => intro x _; exact Dyad.eqv_symm (Dyad.sub_zero x)
  | succ m ih =>
    intro x hx
    have hxm : Dyad.Lt (Dyad.ofNat (m + 1)) x :=
      Dyad.lt_trans ((Dyad.ofNat_lt_iff (m + 1) (m + 2)).mpr (by omega)) hx
    have hih := ih x hxm
    have hgt2 : Dyad.Lt Dyad.two (Dyad.sub x (Dyad.ofNat m)) := by
      have h1 : Dyad.Eqv (Dyad.add Dyad.two (Dyad.ofNat m)) (Dyad.ofNat (m + 2)) := by
        have h2 := Dyad.add_ofNat_ofNat 2 m; rw [show 2 + m = m + 2 by omega] at h2; exact h2
      have hlt' : Dyad.Lt (Dyad.add Dyad.two (Dyad.ofNat m)) x :=
        (Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hx
      exact (Dyad.lt_add_iff_sub_lt (a := Dyad.two) (b := x) (c := Dyad.ofNat m)).mp hlt'
    have hgt2' := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hih)).mp hgt2
    change Dyad.Eqv (genX.fwd ((iterPow genX m).fwd x)) (Dyad.sub x (Dyad.ofNat (m + 1)))
    have hstep := Dyad.eqv_trans (genX_of_gt_two hgt2') (Dyad.subOne_congr hih)
    have hstep2 := Dyad.eqv_trans hstep (Dyad.subOne_eqv_sub_one _)
    have hassoc := Dyad.eqv_trans hstep2 (Dyad.sub_sub_eq_sub_add x (Dyad.ofNat m) Dyad.one)
    exact Dyad.eqv_trans hassoc (Dyad.sub_congr (Dyad.eqv_refl x) (Dyad.add_ofNat_ofNat m 1))

theorem iterPow_genX_le_one :
    ∀ (s : Nat) (x : Dyad), Dyad.Le x Dyad.one →
      Dyad.Eqv ((iterPow genX s).fwd x) (Dyad.scale2 x (-(s : Int))) := by
  intro s
  induction s with
  | zero => intro x _; exact Dyad.eqv_symm (Dyad.scale2_zero x)
  | succ m ih =>
    intro x hx
    have hih := ih x hx
    have hle1 : Dyad.Le (Dyad.scale2 x (-(m : Int))) Dyad.one := by
      have hsc := (Dyad.scale2_le_iff (-(m : Int))).mpr hx
      exact Dyad.le_trans hsc (Dyad.le_trans (Dyad.le_of_eqv (Dyad.scale2_one_neg m)) (Dyad.invPow2_le_one m))
    have hle2 : Dyad.Le ((iterPow genX m).fwd x) Dyad.two :=
      Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm hih) (Dyad.eqv_refl _)).mp hle1)
        (by unfold Dyad.Le Dyad.one Dyad.two; decide)
    change Dyad.Eqv (genX.fwd ((iterPow genX m).fwd x)) (Dyad.scale2 x (-((m + 1 : Nat) : Int)))
    have h1 := Dyad.eqv_trans (genX_of_le_two hle2) (Dyad.half_congr hih)
    have h2 := Dyad.eqv_trans h1 (Dyad.half_eqv_scale2_neg1 _)
    have h3 := Dyad.eqv_trans h2 (Dyad.scale2_scale2 x (-(m : Int)) (-1))
    have hexp : -(m : Int) + -1 = -((m + 1 : Nat) : Int) := by omega
    rw [hexp] at h3; exact h3

theorem iterPow_genx_genX_cancel (s : Nat) (x : Dyad) :
    Dyad.Eqv ((iterPow genX s).fwd ((iterPow genx s).fwd x)) x := by
  induction s with
  | zero => exact Dyad.eqv_refl x
  | succ m ih =>
    have h1 : Dyad.Eqv ((iterPow genX (m + 1)).fwd ((iterPow genx (m + 1)).fwd x))
        ((iterPow genX m).fwd (genX.fwd (genx.fwd ((iterPow genx m).fwd x)))) := by
      have hsp := iterPow_add genX 1 m ((iterPow genx (m + 1)).fwd x)
      rw [Nat.add_comm 1 m] at hsp; exact hsp
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans ((iterPow genX m).congr (genx_genX_cancel _)) ih)

theorem iterPow_genX_genx_cancel (s : Nat) (x : Dyad) :
    Dyad.Eqv ((iterPow genx s).fwd ((iterPow genX s).fwd x)) x := by
  induction s with
  | zero => exact Dyad.eqv_refl x
  | succ m ih =>
    have h1 : Dyad.Eqv ((iterPow genx (m + 1)).fwd ((iterPow genX (m + 1)).fwd x))
        ((iterPow genx m).fwd (genx.fwd (genX.fwd ((iterPow genX m).fwd x)))) := by
      have hsp := iterPow_add genx 1 m ((iterPow genX (m + 1)).fwd x)
      rw [Nat.add_comm 1 m] at hsp; exact hsp
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans ((iterPow genx m).congr (genX_genx_cancel _)) ih)

theorem iterPow_genX_pos (s : Nat) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) :
    Dyad.Lt Dyad.zero ((iterPow genX s).fwd x) := by
  induction s with | zero => exact hx | succ m ih => exact genX_pos ih

theorem iterPow_genx_pos (s : Nat) {x : Dyad} (hx : Dyad.Lt Dyad.zero x) :
    Dyad.Lt Dyad.zero ((iterPow genx s).fwd x) := by
  induction s with | zero => exact hx | succ m ih => exact genx_pos ih

theorem iterPow_genX_monoLt (s : Nat) {x y : Dyad} (hxy : Dyad.Lt x y) :
    Dyad.Lt ((iterPow genX s).fwd x) ((iterPow genX s).fwd y) := by
  induction s with | zero => exact hxy | succ m ih => exact genX_monoLt ih

def genXPowBijection (c : Nat) : DyadBijection where
  fwd := iterPow genX c
  inv := iterPow genx c
  leftInv x _ := iterPow_genX_genx_cancel c x
  rightInv y _ := iterPow_genx_genX_cancel c y
  posPres _ hx := iterPow_genX_pos c hx
  invPosPres _ hy := iterPow_genx_pos c hy
  monoLt _ hxy := iterPow_genX_monoLt c hxy

end DyadHomeo

-- =============================================================================
-- SECTION 2: PILLAR 1 — HETEROGENEOUS MULTI-BASE PERIODIC COMBS (`MultiComb`),
--            NON-CONJUGACY OF ALTERNATING BUMPS (`bumpPos ≇ bumpNeg`), &
--            NESTED DEPTH-`d` COMB HIERARCHY (`NestedComb`)
-- =============================================================================

/-- Predicate: `G` is supported strictly inside `(0, 1]`. -/
def SupportedInUnit (G : DyadHomeo) : Prop :=
  (∀ y, Dyad.Lt Dyad.one y → Dyad.Eqv (G.fwd y) y) ∧
  (∀ u, Dyad.Lt Dyad.zero u → Dyad.Le u Dyad.one →
    Dyad.Lt Dyad.zero (G.fwd u) ∧ Dyad.Le (G.fwd u) Dyad.one)

/-- Predicate: `G` is supported strictly inside `(1, 1 + w]`. -/
def SupportedInSlotBand (w : Nat) (G : DyadHomeo) : Prop :=
  (∀ y, Dyad.Le y Dyad.one ∨ Dyad.Lt (Dyad.ofNat (1 + w)) y → Dyad.Eqv (G.fwd y) y) ∧
  (∀ u, Dyad.Lt Dyad.one u → Dyad.Le u (Dyad.ofNat (1 + w)) →
    Dyad.Lt Dyad.one (G.fwd u) ∧ Dyad.Le (G.fwd u) (Dyad.ofNat (1 + w)))

/-- Predicate: `G` is supported in the zero-ray band `(2^{-w}, 1]`. -/
def SupportedInZeroBand (w : Nat) (G : DyadHomeo) : Prop :=
  SupportedInUnit G ∧
  (∀ u, Dyad.Lt Dyad.zero u → Dyad.Le u (Dyad.invPow2 w) → Dyad.Eqv (G.fwd u) u) ∧
  (∀ u, Dyad.Lt (Dyad.invPow2 w) u → Dyad.Le u Dyad.one →
    Dyad.Lt (Dyad.invPow2 w) (G.fwd u) ∧ Dyad.Le (G.fwd u) Dyad.one)

theorem supportedInSlotBand_weaken {w1 w2 : Nat} {G : DyadHomeo}
    (hle : w1 ≤ w2) (hG : SupportedInSlotBand w1 G) : SupportedInSlotBand w2 G := by
  constructor
  · intro y hy
    cases hy with
    | inl h1 => exact hG.1 y (Or.inl h1)
    | inr hgt => exact hG.1 y (Or.inr (Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff _ _).mpr (by omega)) hgt))
  · intro u hlo hhi
    cases Dyad.le_or_lt u (Dyad.ofNat (1 + w1)) with
    | inl hle1 =>
      have h := hG.2 u hlo hle1
      exact ⟨h.1, Dyad.le_trans h.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega))⟩
    | inr hgt1 =>
      have heq := hG.1 u (Or.inr hgt1)
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hlo,
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hhi⟩

def slotConj (s : Nat) (G : DyadHomeo) : DyadHomeo :=
  DyadHomeo.conj (DyadHomeo.iterPow DyadHomeo.genX s) (DyadHomeo.iterPow DyadHomeo.genx s) G

def zeroConj (c : Nat) (G : DyadHomeo) : DyadHomeo :=
  DyadHomeo.conj (DyadHomeo.iterPow DyadHomeo.genx c) (DyadHomeo.iterPow DyadHomeo.genX c) G

theorem iterPow_genx_one (s : Nat) :
    Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genx s).fwd Dyad.one) (Dyad.ofNat (s + 1)) := by
  induction s with
  | zero => exact Dyad.eqv_refl Dyad.one
  | succ m ih =>
    cases m with
    | zero =>
      have h1 := DyadHomeo.genx_of_le_one (Dyad.le_refl Dyad.one)
      exact Dyad.eqv_trans h1 (by unfold Dyad.Eqv Dyad.dbl Dyad.one Dyad.ofNat; decide)
    | succ m' =>
      have hgt1 : Dyad.Lt Dyad.one (Dyad.ofNat (m' + 2)) := (Dyad.ofNat_lt_iff 1 (m' + 2)).mpr (by omega)
      have hgt1' := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ih)).mp hgt1
      change Dyad.Eqv (DyadHomeo.genx.fwd ((DyadHomeo.iterPow DyadHomeo.genx (m' + 1)).fwd Dyad.one))
                      (Dyad.ofNat (m' + 3))
      have h1 := Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hgt1') (Dyad.addOne_congr ih)
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.addOne_eqv_add_one _) (Dyad.add_ofNat_ofNat (m' + 2) 1))

/-- Exact zero-ray conjugate localization `(w⁻¹ ; G ; w)` (ZERO dependence on `w` above `1`). -/
theorem theorem_zero_ray_conjugate_exact
    (w : DyadBijection) (c : Nat)
    (hwZero : ∀ u, Dyad.Lt Dyad.zero u → Dyad.Le u Dyad.one →
      Dyad.Eqv (w.fwd.fwd u) (Dyad.scale2 u (-(c : Int))))
    (G : DyadHomeo) (hG : SupportedInUnit G) :
    let C := DyadHomeo.conj w.inv w.fwd G
    (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.invPow2 c) →
      Dyad.Eqv (C.fwd x) (Dyad.scale2 (G.fwd (Dyad.scale2 x (c : Int))) (-(c : Int)))) ∧
    (∀ x, Dyad.Lt (Dyad.invPow2 c) x → Dyad.Eqv (C.fwd x) x) ∧
    SupportedInUnit C := by
  dsimp only
  let C := DyadHomeo.conj w.inv w.fwd G
  have hInvScale : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.invPow2 c) →
      Dyad.Eqv (w.inv.fwd x) (Dyad.scale2 x (c : Int)) := by
    intro x hxpos hxle
    let u := Dyad.scale2 x (c : Int)
    have hupos : Dyad.Lt Dyad.zero u :=
      (Dyad.lt_congr (Dyad.scale2_zero_val (c : Int)) (Dyad.eqv_refl u)).mp ((Dyad.scale2_lt_iff (c : Int)).mpr hxpos)
    have hule1 : Dyad.Le u Dyad.one :=
      Dyad.le_trans ((Dyad.scale2_le_iff (c : Int)).mpr hxle) (Dyad.le_of_eqv (Dyad.scale2_invPow2_pos c))
    have hwu : Dyad.Eqv (w.fwd.fwd u) x :=
      Dyad.eqv_trans (hwZero u hupos hule1) (Dyad.scale2_scale2_neg x (c : Int))
    exact Dyad.eqv_trans (w.inv.congr (Dyad.eqv_symm hwu)) (w.leftInv u hupos)
  have hIn : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.invPow2 c) →
      Dyad.Eqv (C.fwd x) (Dyad.scale2 (G.fwd (Dyad.scale2 x (c : Int))) (-(c : Int))) := by
    intro x hxpos hxle
    have hwinv := hInvScale x hxpos hxle
    let u := Dyad.scale2 x (c : Int)
    have hupos : Dyad.Lt Dyad.zero u :=
      (Dyad.lt_congr (Dyad.scale2_zero_val (c : Int)) (Dyad.eqv_refl u)).mp ((Dyad.scale2_lt_iff (c : Int)).mpr hxpos)
    have hule1 : Dyad.Le u Dyad.one :=
      Dyad.le_trans ((Dyad.scale2_le_iff (c : Int)).mpr hxle) (Dyad.le_of_eqv (Dyad.scale2_invPow2_pos c))
    have hGu := hG.2 u hupos hule1
    exact Dyad.eqv_trans (w.fwd.congr (G.congr hwinv)) (hwZero (G.fwd u) hGu.1 hGu.2)
  have hOut : ∀ x, Dyad.Lt (Dyad.invPow2 c) x → Dyad.Eqv (C.fwd x) x := by
    intro x hxgt
    have hxpos : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.invPow2_pos c) hxgt
    have hw1 : Dyad.Eqv (w.fwd.fwd Dyad.one) (Dyad.invPow2 c) :=
      Dyad.eqv_trans (hwZero Dyad.one (by unfold Dyad.Lt Dyad.zero Dyad.one; decide) (Dyad.le_refl _))
        (Dyad.scale2_one_neg c)
    have hwinv_gt1 : Dyad.Lt Dyad.one (w.inv.fwd x) := by
      cases Dyad.le_or_lt (w.inv.fwd x) Dyad.one with
      | inr hgt => exact hgt
      | inl hle =>
        have hpos_wi := w.invPosPres x hxpos
        have hw_wi_le : Dyad.Le (w.fwd.fwd (w.inv.fwd x)) (w.fwd.fwd Dyad.one) := by
          cases Dyad.le_or_lt Dyad.one (w.inv.fwd x) with
          | inl hge => exact Dyad.le_of_eqv (w.fwd.congr (Dyad.eqv_of_le_of_le hle hge))
          | inr hlt => exact Dyad.le_of_lt (w.monoLt hpos_wi hlt)
        have hx_le_c : Dyad.Le x (Dyad.invPow2 c) :=
          Dyad.le_trans (Dyad.le_of_eqv (Dyad.eqv_symm (w.rightInv x hxpos)))
            (Dyad.le_trans hw_wi_le (Dyad.le_of_eqv hw1))
        exact False.elim (Dyad.not_le_of_lt hxgt hx_le_c)
    exact Dyad.eqv_trans (w.fwd.congr (hG.1 (w.inv.fwd x) hwinv_gt1)) (w.rightInv x hxpos)
  refine ⟨hIn, hOut, ?_, ?_⟩
  · intro y hy1; exact hOut y (Dyad.lt_of_le_of_lt (Dyad.invPow2_le_one c) hy1)
  · intro u hupos hule1
    cases Dyad.le_or_lt u (Dyad.invPow2 c) with
    | inl hle =>
      have heq := hIn u hupos hle
      let v := Dyad.scale2 u (c : Int)
      have hvpos : Dyad.Lt Dyad.zero v :=
        (Dyad.lt_congr (Dyad.scale2_zero_val (c : Int)) (Dyad.eqv_refl v)).mp ((Dyad.scale2_lt_iff (c : Int)).mpr hupos)
      have hvle1 : Dyad.Le v Dyad.one :=
        Dyad.le_trans ((Dyad.scale2_le_iff (c : Int)).mpr hle) (Dyad.le_of_eqv (Dyad.scale2_invPow2_pos c))
      have hGv := hG.2 v hvpos hvle1
      have hpos_s : Dyad.Lt Dyad.zero (Dyad.scale2 (G.fwd v) (-(c : Int))) :=
        (Dyad.lt_congr (Dyad.scale2_zero_val (-(c : Int))) (Dyad.eqv_refl _)).mp
          ((Dyad.scale2_lt_iff (-(c : Int))).mpr hGv.1)
      have hle_s : Dyad.Le (Dyad.scale2 (G.fwd v) (-(c : Int))) Dyad.one :=
        Dyad.le_trans ((Dyad.scale2_le_iff (-(c : Int))).mpr hGv.2)
          (Dyad.le_trans (Dyad.le_of_eqv (Dyad.scale2_one_neg c)) (Dyad.invPow2_le_one c))
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hpos_s,
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hle_s⟩
    | inr hgt =>
      have heq := hOut u hgt
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hupos,
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hule1⟩

/-- Exact slot-shift conjugate normalization `(X_0^s ; G ; x_0^s)`. -/
theorem theorem_slot_shift_conjugate_exact (s w : Nat) (G : DyadHomeo) (hG : SupportedInSlotBand w G) :
    (∀ x, Dyad.Lt (Dyad.ofNat (s + 1)) x → Dyad.Le x (Dyad.ofNat (s + 1 + w)) →
      Dyad.Eqv ((slotConj s G).fwd x) (Dyad.add (G.fwd (Dyad.sub x (Dyad.ofNat s))) (Dyad.ofNat s))) ∧
    (∀ x, Dyad.Le x (Dyad.ofNat (s + 1)) ∨ Dyad.Lt (Dyad.ofNat (s + 1 + w)) x →
      Dyad.Eqv ((slotConj s G).fwd x) x) ∧
    SupportedInSlotBand (s + w) (slotConj s G) := by
  have hIn : ∀ x, Dyad.Lt (Dyad.ofNat (s + 1)) x → Dyad.Le x (Dyad.ofNat (s + 1 + w)) →
      Dyad.Eqv ((slotConj s G).fwd x) (Dyad.add (G.fwd (Dyad.sub x (Dyad.ofNat s))) (Dyad.ofNat s)) := by
    intro x hlo hhi
    have hX := DyadHomeo.iterPow_genX_gt_succ s x hlo
    have hu_lo : Dyad.Lt Dyad.one (Dyad.sub x (Dyad.ofNat s)) := by
      have h1 : Dyad.Eqv (Dyad.add Dyad.one (Dyad.ofNat s)) (Dyad.ofNat (s + 1)) := by
        have := Dyad.add_ofNat_ofNat 1 s; rw [Nat.add_comm] at this; exact this
      exact (Dyad.lt_add_iff_sub_lt (a := Dyad.one) (b := x) (c := Dyad.ofNat s)).mp
        ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hlo)
    have hu_hi : Dyad.Le (Dyad.sub x (Dyad.ofNat s)) (Dyad.ofNat (1 + w)) := by
      have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s)) (Dyad.ofNat (s + 1 + w)) := by
        have := Dyad.add_ofNat_ofNat (1 + w) s; rw [show 1 + w + s = s + 1 + w by omega] at this; exact this
      exact (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat (1 + w)) (c := Dyad.ofNat s)).mp
        ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm h1)).mp hhi)
    have hGu := hG.2 (Dyad.sub x (Dyad.ofNat s)) hu_lo hu_hi
    have hGeq : Dyad.Eqv (G.fwd ((DyadHomeo.iterPow DyadHomeo.genX s).fwd x))
                         (G.fwd (Dyad.sub x (Dyad.ofNat s))) := G.congr hX
    have hGu1 : Dyad.Lt Dyad.one (G.fwd ((DyadHomeo.iterPow DyadHomeo.genX s).fwd x)) :=
      (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hGeq)).mp hGu.1
    exact Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one s _ hGu1)
      (Dyad.add_congr hGeq (Dyad.eqv_refl _))
  have hOut : ∀ x, Dyad.Le x (Dyad.ofNat (s + 1)) ∨ Dyad.Lt (Dyad.ofNat (s + 1 + w)) x →
      Dyad.Eqv ((slotConj s G).fwd x) x := by
    intro x hcase
    cases hcase with
    | inl hle =>
      have hX_s1 : Dyad.Eqv ((DyadHomeo.iterPow DyadHomeo.genX s).fwd (Dyad.ofNat (s + 1))) Dyad.one :=
        Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX s).congr (Dyad.eqv_symm (iterPow_genx_one s)))
          (DyadHomeo.iterPow_genx_genX_cancel s Dyad.one)
      have hXle1 : Dyad.Le ((DyadHomeo.iterPow DyadHomeo.genX s).fwd x) Dyad.one := by
        cases Dyad.le_or_lt (Dyad.ofNat (s + 1)) x with
        | inl hge =>
          exact Dyad.le_of_eqv (Dyad.eqv_trans
            ((DyadHomeo.iterPow DyadHomeo.genX s).congr (Dyad.eqv_of_le_of_le hle hge)) hX_s1)
        | inr hlt =>
          exact Dyad.le_trans (Dyad.le_of_lt (DyadHomeo.iterPow_genX_monoLt s hlt)) (Dyad.le_of_eqv hX_s1)
      exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx s).congr (hG.1 _ (Or.inl hXle1)))
        (DyadHomeo.iterPow_genX_genx_cancel s x)
    | inr hgt =>
      have hlo : Dyad.Lt (Dyad.ofNat (s + 1)) x :=
        Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff (s + 1) (s + 1 + w)).mpr (by omega)) hgt
      have hX := DyadHomeo.iterPow_genX_gt_succ s x hlo
      have hu_gt : Dyad.Lt (Dyad.ofNat (1 + w)) (Dyad.sub x (Dyad.ofNat s)) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s)) (Dyad.ofNat (s + 1 + w)) := by
          have := Dyad.add_ofNat_ofNat (1 + w) s; rw [show 1 + w + s = s + 1 + w by omega] at this; exact this
        exact (Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat (1 + w)) (b := x) (c := Dyad.ofNat s)).mp
          ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hgt)
      exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx s).congr
        (hG.1 _ (Or.inr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hX)).mp hu_gt))))
        (DyadHomeo.iterPow_genX_genx_cancel s x)
  refine ⟨hIn, hOut, ?_, ?_⟩
  · intro y hy
    cases hy with
    | inl hle1 => exact hOut y (Or.inl (Dyad.le_trans hle1 ((Dyad.ofNat_le_iff 1 (s + 1)).mpr (by omega))))
    | inr hgt =>
      have hrew : 1 + (s + w) = s + 1 + w := by omega
      rw [hrew] at hgt; exact hOut y (Or.inr hgt)
  · intro u hlo1 hhi
    have hrew : 1 + (s + w) = s + 1 + w := by omega
    rw [hrew] at hhi
    cases Dyad.le_or_lt u (Dyad.ofNat (s + 1)) with
    | inl hle =>
      have heq := hOut u (Or.inl hle)
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hlo1,
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (by rw [hrew]; exact hhi)⟩
    | inr hgt =>
      have heq := hIn u hgt hhi
      have hu_lo : Dyad.Lt Dyad.one (Dyad.sub u (Dyad.ofNat s)) := by
        have h1 : Dyad.Eqv (Dyad.add Dyad.one (Dyad.ofNat s)) (Dyad.ofNat (s + 1)) := by
          have := Dyad.add_ofNat_ofNat 1 s; rw [Nat.add_comm] at this; exact this
        exact (Dyad.lt_add_iff_sub_lt (a := Dyad.one) (b := u) (c := Dyad.ofNat s)).mp
          ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl u)).mp hgt)
      have hu_hi : Dyad.Le (Dyad.sub u (Dyad.ofNat s)) (Dyad.ofNat (1 + w)) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s)) (Dyad.ofNat (s + 1 + w)) := by
          have := Dyad.add_ofNat_ofNat (1 + w) s; rw [show 1 + w + s = s + 1 + w by omega] at this; exact this
        exact (Dyad.le_add_iff_sub_le (a := u) (b := Dyad.ofNat (1 + w)) (c := Dyad.ofNat s)).mp
          ((Dyad.le_congr (Dyad.eqv_refl u) (Dyad.eqv_symm h1)).mp hhi)
      have hGu := hG.2 _ hu_lo hu_hi
      have hadd_lo : Dyad.Lt Dyad.one (Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat s))) (Dyad.ofNat s)) := by
        have h1 : Dyad.Lt (Dyad.add Dyad.one (Dyad.ofNat s))
                          (Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat s))) (Dyad.ofNat s)) :=
          (Dyad.lt_add_iff_sub_lt (a := Dyad.one)
            (b := Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat s))) (Dyad.ofNat s)) (c := Dyad.ofNat s)).mpr
            ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hGu.1)
        have h0 : Dyad.Le Dyad.one (Dyad.add Dyad.one (Dyad.ofNat s)) :=
          Dyad.le_trans ((Dyad.ofNat_le_iff 1 (1 + s)).mpr (by omega))
            (Dyad.le_of_eqv (Dyad.eqv_symm (Dyad.add_ofNat_ofNat 1 s)))
        exact Dyad.lt_of_le_of_lt h0 h1
      have hadd_hi : Dyad.Le (Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat s))) (Dyad.ofNat s))
                             (Dyad.ofNat (1 + (s + w))) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s)) (Dyad.ofNat (1 + (s + w))) := by
          have := Dyad.add_ofNat_ofNat (1 + w) s; rw [show 1 + w + s = 1 + (s + w) by omega] at this; exact this
        have h2 : Dyad.Le (Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat s))) (Dyad.ofNat s))
                          (Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s)) :=
          (Dyad.add_le_iff_le_sub (a := Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat s))
            (b := G.fwd (Dyad.sub u (Dyad.ofNat s))) (c := Dyad.ofNat s)).mpr
            ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hGu.2)
        exact Dyad.le_trans h2 (Dyad.le_of_eqv h1)
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hadd_lo,
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hadd_hi⟩

/-- Recursive `2^k`-bump slot-shifted comb. -/
def slotCombHomeo (B0 : DyadHomeo) (δ : Nat) : Nat → DyadHomeo
  | 0 => B0
  | k + 1 => DyadHomeo.comp (slotCombHomeo B0 δ k) (slotConj (δ * 2 ^ k) (slotCombHomeo B0 δ k))

/-- Recursive `2^k`-bump zero-ray comb. -/
def zeroCombHomeo (B0 : DyadHomeo) (δ : Nat) : Nat → DyadHomeo
  | 0 => B0
  | k + 1 => DyadHomeo.comp (zeroCombHomeo B0 δ k) (zeroConj (δ * 2 ^ k) (zeroCombHomeo B0 δ k))

theorem slotCombHomeo_eval_eqv (B0 : DyadHomeo) (δ : Nat) (hB0 : SupportedInSlotBand δ B0) :
    ∀ k : Nat,
      SupportedInSlotBand (δ * 2 ^ k) (slotCombHomeo B0 δ k) ∧
      ∀ (r : Nat) (x : Dyad), r < 2 ^ k →
        Dyad.Lt (Dyad.ofNat (1 + r * δ)) x → Dyad.Le x (Dyad.ofNat (1 + (r + 1) * δ)) →
        Dyad.Eqv ((slotCombHomeo B0 δ k).fwd x)
                 (Dyad.add (B0.fwd (Dyad.sub x (Dyad.ofNat (r * δ)))) (Dyad.ofNat (r * δ))) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simpa using hB0, ?_⟩
    intro r x hr _ _
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp only [Nat.zero_mul, slotCombHomeo]
    exact Dyad.eqv_trans (B0.congr (Dyad.eqv_symm (Dyad.sub_zero x))) (Dyad.eqv_symm (Dyad.add_zero _))
  | succ m ih =>
    rcases ih with ⟨hSupp_m, hEval_m⟩
    have hConj := theorem_slot_shift_conjugate_exact (δ * 2 ^ m) (δ * 2 ^ m) (slotCombHomeo B0 δ m) hSupp_m
    have hpow2 : δ * 2 ^ (m + 1) = δ * 2 ^ m + δ * 2 ^ m := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    have hSupp_succ : SupportedInSlotBand (δ * 2 ^ (m + 1)) (slotCombHomeo B0 δ (m + 1)) := by
      rw [hpow2]; unfold slotCombHomeo
      constructor
      · intro y hy
        cases hy with
        | inl hle1 =>
          exact Dyad.eqv_trans ((slotConj _ _).congr (hSupp_m.1 y (Or.inl hle1))) (hConj.2.2.1 y (Or.inl hle1))
        | inr hgt =>
          have hgt1 : Dyad.Lt (Dyad.ofNat (1 + δ * 2 ^ m)) y :=
            Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff _ _).mpr (by omega)) hgt
          exact Dyad.eqv_trans ((slotConj _ _).congr (hSupp_m.1 y (Or.inr hgt1))) (hConj.2.2.1 y (Or.inr hgt))
      · intro u hlo hhi
        cases Dyad.le_or_lt u (Dyad.ofNat (1 + δ * 2 ^ m)) with
        | inl hle =>
          have hu1 := hSupp_m.2 u hlo hle
          have h2 := hConj.2.1 ((slotCombHomeo B0 δ m).fwd u)
            (Or.inl (Dyad.le_trans hu1.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega))))
          exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h2)).mp hu1.1,
                 (Dyad.le_congr (Dyad.eqv_symm h2) (Dyad.eqv_refl _)).mp
                   (Dyad.le_trans hu1.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega)))⟩
        | inr hgt =>
          have hu2 := hConj.2.2.2 u hlo hhi
          have h3 := (slotConj (δ * 2 ^ m) (slotCombHomeo B0 δ m)).congr (hSupp_m.1 u (Or.inr hgt))
          exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h3)).mp hu2.1,
                 (Dyad.le_congr (Dyad.eqv_symm h3) (Dyad.eqv_refl _)).mp hu2.2⟩
    refine ⟨hSupp_succ, ?_⟩
    intro r x hr hlo hhi
    unfold slotCombHomeo DyadHomeo.comp; dsimp only
    by_cases hrm : r < 2 ^ m
    · have hx_hi_m : Dyad.Le x (Dyad.ofNat (1 + δ * 2 ^ m)) :=
        Dyad.le_trans hhi ((Dyad.ofNat_le_iff _ _).mpr (by
          have : (r + 1) * δ ≤ 2 ^ m * δ := Nat.mul_le_mul_right δ hrm
          rw [Nat.mul_comm (2 ^ m) δ] at this; omega))
      have hx_lo_1 : Dyad.Lt Dyad.one x :=
        Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff 1 (1 + r * δ)).mpr (by omega)) hlo
      have hy1 := hSupp_m.2 x hx_lo_1 hx_hi_m
      have hOut2 := hConj.2.1 ((slotCombHomeo B0 δ m).fwd x)
        (Or.inl (Dyad.le_trans hy1.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega))))
      exact Dyad.eqv_trans hOut2 (hEval_m r x hrm hlo hhi)
    · have hr2 : r - 2 ^ m < 2 ^ m := by rw [Nat.pow_succ] at hr; omega
      have hrm_le : 2 ^ m ≤ r := by omega
      have hx_gt_m : Dyad.Lt (Dyad.ofNat (1 + δ * 2 ^ m)) x :=
        Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff _ _).mpr (by
          have : 2 ^ m * δ ≤ r * δ := Nat.mul_le_mul_right δ hrm_le
          rw [Nat.mul_comm (2 ^ m) δ] at this; omega)) hlo
      have hId1 := hSupp_m.1 x (Or.inr hx_gt_m)
      have hx_lo_s : Dyad.Lt (Dyad.ofNat (δ * 2 ^ m + 1)) x := by rw [Nat.add_comm]; exact hx_gt_m
      have hx_hi_s : Dyad.Le x (Dyad.ofNat (δ * 2 ^ m + 1 + δ * 2 ^ m)) :=
        Dyad.le_trans hhi ((Dyad.ofNat_le_iff _ _).mpr (by
          have : (r + 1) * δ ≤ 2 ^ (m + 1) * δ := Nat.mul_le_mul_right δ hr
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ m * 2) δ] at this
          have h2 : δ * (2 ^ m * 2) = δ * 2 ^ m + δ * 2 ^ m := by rw [← Nat.mul_assoc, Nat.mul_two]
          omega))
      have hStep2 := Dyad.eqv_trans ((slotConj _ _).congr hId1) (hConj.1 x hx_lo_s hx_hi_s)
      let r' := r - 2 ^ m; let s := δ * 2 ^ m
      have hr_eq : r' * δ + s = r * δ := by
        dsimp only [r', s]; rw [Nat.sub_mul, Nat.mul_comm δ (2 ^ m)]
        have : 2 ^ m * δ ≤ r * δ := Nat.mul_le_mul_right δ hrm_le; omega
      have hlo' : Dyad.Lt (Dyad.ofNat (1 + r' * δ)) (Dyad.sub x (Dyad.ofNat s)) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + r' * δ)) (Dyad.ofNat s)) (Dyad.ofNat (1 + r * δ)) := by
          have := Dyad.add_ofNat_ofNat (1 + r' * δ) s; rw [show 1 + r' * δ + s = 1 + r * δ by omega] at this; exact this
        exact (Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat (1 + r' * δ)) (b := x) (c := Dyad.ofNat s)).mp
          ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hlo)
      have hhi' : Dyad.Le (Dyad.sub x (Dyad.ofNat s)) (Dyad.ofNat (1 + (r' + 1) * δ)) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + (r' + 1) * δ)) (Dyad.ofNat s)) (Dyad.ofNat (1 + (r + 1) * δ)) := by
          have := Dyad.add_ofNat_ofNat (1 + (r' + 1) * δ) s
          have hmul : (r' + 1) * δ + s = (r + 1) * δ := by rw [Nat.succ_mul, Nat.succ_mul]; omega
          rw [show 1 + (r' + 1) * δ + s = 1 + (r + 1) * δ by omega] at this; exact this
        exact (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat (1 + (r' + 1) * δ)) (c := Dyad.ofNat s)).mp
          ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm h1)).mp hhi)
      have hInner := hEval_m r' (Dyad.sub x (Dyad.ofNat s)) hr2 hlo' hhi'
      have hSubEq : Dyad.Eqv (Dyad.sub (Dyad.sub x (Dyad.ofNat s)) (Dyad.ofNat (r' * δ)))
                             (Dyad.sub x (Dyad.ofNat (r * δ))) :=
        Dyad.eqv_trans (Dyad.sub_sub_eq_sub_add x (Dyad.ofNat s) (Dyad.ofNat (r' * δ)))
          (Dyad.sub_congr (Dyad.eqv_refl x) (by
            have := Dyad.add_ofNat_ofNat s (r' * δ); rw [show s + r' * δ = r * δ by omega] at this; exact this))
      have hAddEq : ∀ y, Dyad.Eqv (Dyad.add (Dyad.add y (Dyad.ofNat (r' * δ))) (Dyad.ofNat s))
                                  (Dyad.add y (Dyad.ofNat (r * δ))) := fun y =>
        Dyad.eqv_trans (Dyad.add_assoc y _ _)
          (Dyad.add_congr (Dyad.eqv_refl y) (by
            have := Dyad.add_ofNat_ofNat (r' * δ) s; rw [hr_eq] at this; exact this))
      exact Dyad.eqv_trans hStep2
        (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans hInner (Dyad.add_congr (B0.congr hSubEq) (Dyad.eqv_refl _)))
          (Dyad.eqv_refl _)) (hAddEq _))

theorem zeroCombHomeo_eval_eqv (B0 : DyadHomeo) (δ : Nat) (hB0 : SupportedInZeroBand δ B0) :
    ∀ k : Nat,
      SupportedInZeroBand (δ * 2 ^ k) (zeroCombHomeo B0 δ k) ∧
      ∀ (r : Nat) (x : Dyad), r < 2 ^ k →
        Dyad.Lt (Dyad.invPow2 ((r + 1) * δ)) x → Dyad.Le x (Dyad.invPow2 (r * δ)) →
        Dyad.Eqv ((zeroCombHomeo B0 δ k).fwd x)
                 (Dyad.scale2 (B0.fwd (Dyad.scale2 x ((r * δ : Nat) : Int))) (-((r * δ : Nat) : Int))) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simpa using hB0, ?_⟩
    intro r x hr _ _
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp only [Nat.zero_mul, zeroCombHomeo]
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    have hn0 : -(0 : Int) = 0 := rfl
    rw [h0, hn0]
    exact Dyad.eqv_trans (B0.congr (Dyad.eqv_symm (Dyad.scale2_zero x))) (Dyad.eqv_symm (Dyad.scale2_zero _))
  | succ m ih =>
    rcases ih with ⟨hSupp_m, hEval_m⟩
    let s := δ * 2 ^ m
    have hZero := theorem_zero_ray_conjugate_exact (DyadHomeo.genXPowBijection s) s
      (fun u _ hu1 => DyadHomeo.iterPow_genX_le_one s u hu1) (zeroCombHomeo B0 δ m) hSupp_m.1
    have hpow2 : δ * 2 ^ (m + 1) = s + s := by
      dsimp only [s]; rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    have hinv_mono : ∀ {a b : Nat}, a ≤ b → Dyad.Le (Dyad.invPow2 b) (Dyad.invPow2 a) := by
      intro a b hab; unfold Dyad.Le Dyad.invPow2; dsimp only; simp only [Int.one_mul]
      have hnat : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
      have h1 : ((2 ^ a : Nat) : Int) = (2 ^ a : Int) := by simp
      have h2 : ((2 ^ b : Nat) : Int) = (2 ^ b : Int) := by simp
      omega
    have hscale_inv : ∀ a b : Nat, Dyad.Eqv (Dyad.scale2 (Dyad.invPow2 (a + b)) (b : Int)) (Dyad.invPow2 a) := by
      intro a b; unfold Dyad.Eqv Dyad.scale2 Dyad.invPow2; dsimp only; rw [Int.pow_add]; ac_rfl
    have hscale_inv_neg : ∀ a b : Nat, Dyad.Eqv (Dyad.scale2 (Dyad.invPow2 a) (-(b : Int))) (Dyad.invPow2 (a + b)) := by
      intro a b
      exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_congr (-(b : Int)) (hscale_inv a b)))
        (Dyad.scale2_scale2_neg (Dyad.invPow2 (a + b)) (b : Int))
    have hSupp_succ : SupportedInZeroBand (δ * 2 ^ (m + 1)) (zeroCombHomeo B0 δ (m + 1)) := by
      rw [hpow2]; unfold zeroCombHomeo
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro y hy1
        exact Dyad.eqv_trans ((zeroConj s _).congr (hSupp_m.1.1 y hy1)) (hZero.2.2.1 y hy1)
      · intro u hupos hu1
        have hu1' := hSupp_m.1.2 u hupos hu1; exact hZero.2.2.2 _ hu1'.1 hu1'.2
      · intro u hupos hule
        have hule_s : Dyad.Le u (Dyad.invPow2 s) := Dyad.le_trans hule (hinv_mono (by omega))
        have h2 := Dyad.eqv_trans ((zeroConj s _).congr (hSupp_m.2.1 u hupos hule_s)) (hZero.1 u hupos hule_s)
        let v := Dyad.scale2 u (s : Int)
        have hvpos : Dyad.Lt Dyad.zero v :=
          (Dyad.lt_congr (Dyad.scale2_zero_val (s : Int)) (Dyad.eqv_refl v)).mp ((Dyad.scale2_lt_iff (s : Int)).mpr hupos)
        have hvle : Dyad.Le v (Dyad.invPow2 s) :=
          Dyad.le_trans ((Dyad.scale2_le_iff (s : Int)).mpr hule) (Dyad.le_of_eqv (hscale_inv s s))
        exact Dyad.eqv_trans h2 (Dyad.eqv_trans (Dyad.scale2_congr (-(s : Int)) (hSupp_m.2.1 v hvpos hvle))
          (Dyad.scale2_scale2_neg u (s : Int)))
      · intro u hlo hhi
        cases Dyad.le_or_lt u (Dyad.invPow2 s) with
        | inl hle_s =>
          have hupos : Dyad.Lt Dyad.zero u := Dyad.lt_trans (Dyad.invPow2_pos (s + s)) hlo
          have h2 := Dyad.eqv_trans ((zeroConj s _).congr (hSupp_m.2.1 u hupos hle_s)) (hZero.1 u hupos hle_s)
          let v := Dyad.scale2 u (s : Int)
          have hvlo : Dyad.Lt (Dyad.invPow2 s) v :=
            (Dyad.lt_congr (hscale_inv s s) (Dyad.eqv_refl v)).mp ((Dyad.scale2_lt_iff (s : Int)).mpr hlo)
          have hvhi : Dyad.Le v Dyad.one :=
            Dyad.le_trans ((Dyad.scale2_le_iff (s : Int)).mpr hle_s) (Dyad.le_of_eqv (Dyad.scale2_invPow2_pos s))
          have hGv := hSupp_m.2.2 v hvlo hvhi
          have hres_lo : Dyad.Lt (Dyad.invPow2 (s + s)) (Dyad.scale2 ((zeroCombHomeo B0 δ m).fwd v) (-(s : Int))) :=
            (Dyad.lt_congr (hscale_inv_neg s s) (Dyad.eqv_refl _)).mp ((Dyad.scale2_lt_iff (-(s : Int))).mpr hGv.1)
          have hres_hi : Dyad.Le (Dyad.scale2 ((zeroCombHomeo B0 δ m).fwd v) (-(s : Int))) Dyad.one :=
            Dyad.le_trans ((Dyad.scale2_le_iff (-(s : Int))).mpr hGv.2)
              (Dyad.le_trans (Dyad.le_of_eqv (Dyad.scale2_one_neg s)) (Dyad.invPow2_le_one s))
          exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h2)).mp hres_lo,
                 (Dyad.le_congr (Dyad.eqv_symm h2) (Dyad.eqv_refl _)).mp hres_hi⟩
        | inr hgt_s =>
          have hy := hSupp_m.2.2 u hgt_s hhi
          have h2 := hZero.2.1 ((zeroCombHomeo B0 δ m).fwd u) hy.1
          exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h2)).mp
                   (Dyad.lt_of_le_of_lt (hinv_mono (a := s) (b := s + s) (by omega)) hy.1),
                 (Dyad.le_congr (Dyad.eqv_symm h2) (Dyad.eqv_refl _)).mp hy.2⟩
    refine ⟨hSupp_succ, ?_⟩
    intro r x hr hlo hhi
    unfold zeroCombHomeo DyadHomeo.comp; dsimp only
    by_cases hrm : r < 2 ^ m
    · have hx_gt_s : Dyad.Lt (Dyad.invPow2 s) x :=
        Dyad.lt_of_le_of_lt (hinv_mono (by
          dsimp only [s]; have : (r + 1) * δ ≤ 2 ^ m * δ := Nat.mul_le_mul_right δ hrm
          rw [Nat.mul_comm (2 ^ m) δ] at this; exact this)) hlo
      have hx_le1 : Dyad.Le x Dyad.one := Dyad.le_trans hhi (Dyad.invPow2_le_one (r * δ))
      have hy := hSupp_m.2.2 x hx_gt_s hx_le1
      exact Dyad.eqv_trans (hZero.2.1 ((zeroCombHomeo B0 δ m).fwd x) hy.1) (hEval_m r x hrm hlo hhi)
    · have hr2 : r - 2 ^ m < 2 ^ m := by rw [Nat.pow_succ] at hr; omega
      have hrm_le : 2 ^ m ≤ r := by omega
      have hx_le_s : Dyad.Le x (Dyad.invPow2 s) :=
        Dyad.le_trans hhi (hinv_mono (by
          dsimp only [s]; have : 2 ^ m * δ ≤ r * δ := Nat.mul_le_mul_right δ hrm_le
          rw [Nat.mul_comm (2 ^ m) δ] at this; exact this))
      have hxpos : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.invPow2_pos ((r + 1) * δ)) hlo
      have h2 := Dyad.eqv_trans ((zeroConj s _).congr (hSupp_m.2.1 x hxpos hx_le_s)) (hZero.1 x hxpos hx_le_s)
      let r' := r - 2 ^ m
      have hr_eq : r' * δ + s = r * δ := by
        dsimp only [r', s]; rw [Nat.sub_mul, Nat.mul_comm δ (2 ^ m)]
        have : 2 ^ m * δ ≤ r * δ := Nat.mul_le_mul_right δ hrm_le; omega
      have hlo' : Dyad.Lt (Dyad.invPow2 ((r' + 1) * δ)) (Dyad.scale2 x (s : Int)) := by
        have h1' : (r' + 1) * δ + s = (r + 1) * δ := by rw [Nat.succ_mul, Nat.succ_mul]; omega
        rw [← h1'] at hlo
        exact (Dyad.lt_congr (hscale_inv ((r' + 1) * δ) s) (Dyad.eqv_refl _)).mp
          ((Dyad.scale2_lt_iff (s : Int)).mpr hlo)
      have hhi' : Dyad.Le (Dyad.scale2 x (s : Int)) (Dyad.invPow2 (r' * δ)) := by
        rw [← hr_eq] at hhi
        exact Dyad.le_trans ((Dyad.scale2_le_iff (s : Int)).mpr hhi) (Dyad.le_of_eqv (hscale_inv (r' * δ) s))
      have hInner := hEval_m r' (Dyad.scale2 x (s : Int)) hr2 hlo' hhi'
      have hScIn : Dyad.Eqv (Dyad.scale2 (Dyad.scale2 x (s : Int)) ((r' * δ : Nat) : Int))
                            (Dyad.scale2 x ((r * δ : Nat) : Int)) := by
        have := Dyad.scale2_scale2 x (s : Int) ((r' * δ : Nat) : Int)
        have hexp : (s : Int) + ((r' * δ : Nat) : Int) = ((r * δ : Nat) : Int) := by omega
        rw [hexp] at this; exact this
      have hScOut : ∀ y, Dyad.Eqv (Dyad.scale2 (Dyad.scale2 y (-((r' * δ : Nat) : Int))) (-(s : Int)))
                                  (Dyad.scale2 y (-((r * δ : Nat) : Int))) := fun y => by
        have := Dyad.scale2_scale2 y (-((r' * δ : Nat) : Int)) (-(s : Int))
        have hexp : -((r' * δ : Nat) : Int) + -(s : Int) = -((r * δ : Nat) : Int) := by omega
        rw [hexp] at this; exact this
      exact Dyad.eqv_trans h2
        (Dyad.eqv_trans (Dyad.scale2_congr (-(s : Int))
          (Dyad.eqv_trans hInner (Dyad.scale2_congr (-((r' * δ : Nat) : Int)) (B0.congr hScIn))))
          (hScOut _))

-- =============================================================================
-- Pillar 1(a): Heterogeneous `m`-Phase Multi-Base Periodic Comb (`MultiComb`)
-- =============================================================================

/-- One `m`-phase slot-shifted heterogeneous period block `[B_0, B_1, ..., B_{m-1}]`,
    placing `B_p` on band `(1 + p * δ, 1 + (p + 1) * δ]` for `p < m`. -/
def phaseBlockHomeo (δ : Nat) : List DyadHomeo → DyadHomeo
  | [] => DyadHomeo.id
  | B :: rest => DyadHomeo.comp B (slotConj δ (phaseBlockHomeo δ rest))

/-- `m`-phase heterogeneous `m * 2^k`-bump slot-shifted comb `HComb(B_0, ..., B_{m-1}; δ, k)`. -/
def multiSlotCombHomeo (Bs : List DyadHomeo) (δ k : Nat) : DyadHomeo :=
  slotCombHomeo (phaseBlockHomeo δ Bs) (Bs.length * δ) k

/-- One `m`-phase zero-ray heterogeneous period block `[B_0, B_1, ..., B_{m-1}]`,
    placing `B_p` on zero-ray band `(2^{-(p + 1) * δ}, 2^{-p * δ}]` for `p < m`. -/
def zeroPhaseBlockHomeo (δ : Nat) : List DyadHomeo → DyadHomeo
  | [] => DyadHomeo.id
  | B :: rest => DyadHomeo.comp B (zeroConj δ (zeroPhaseBlockHomeo δ rest))

/-- `m`-phase heterogeneous `m * 2^k`-bump zero-ray comb. -/
def multiZeroCombHomeo (Bs : List DyadHomeo) (δ k : Nat) : DyadHomeo :=
  zeroCombHomeo (zeroPhaseBlockHomeo δ Bs) (Bs.length * δ) k

theorem phaseBlockHomeo_eval_eqv (δ : Nat) (Bs : List DyadHomeo)
    (hBs : ∀ B ∈ Bs, SupportedInSlotBand δ B) :
    SupportedInSlotBand (Bs.length * δ) (phaseBlockHomeo δ Bs) ∧
    ∀ (p : Nat) (x : Dyad), p < Bs.length →
      Dyad.Lt (Dyad.ofNat (1 + p * δ)) x → Dyad.Le x (Dyad.ofNat (1 + (p + 1) * δ)) →
      Dyad.Eqv ((phaseBlockHomeo δ Bs).fwd x)
               (Dyad.add ((Bs.getD p DyadHomeo.id).fwd (Dyad.sub x (Dyad.ofNat (p * δ)))) (Dyad.ofNat (p * δ))) := by
  induction Bs with
  | nil =>
    refine ⟨⟨fun _ _ => Dyad.eqv_refl _, fun _ hlo hhi => ⟨hlo, hhi⟩⟩, ?_⟩
    intro p _ hp; exact False.elim (Nat.not_lt_zero _ hp)
  | cons B rest ih =>
    have hB : SupportedInSlotBand δ B := hBs B (List.Mem.head rest)
    have ⟨hSuppR, hEvalR⟩ := ih (fun G hG => hBs G (List.Mem.tail B hG))
    have hConj := theorem_slot_shift_conjugate_exact δ (rest.length * δ) (phaseBlockHomeo δ rest) hSuppR
    have hlen : (B :: rest).length * δ = δ + rest.length * δ := by
      simp only [List.length_cons, Nat.succ_mul]; omega
    have hSupp : SupportedInSlotBand ((B :: rest).length * δ) (phaseBlockHomeo δ (B :: rest)) := by
      rw [hlen]; unfold phaseBlockHomeo
      constructor
      · intro y hy
        cases hy with
        | inl hle1 =>
          exact Dyad.eqv_trans ((slotConj _ _).congr (hB.1 y (Or.inl hle1))) (hConj.2.2.1 y (Or.inl hle1))
        | inr hgt =>
          have hgt1 : Dyad.Lt (Dyad.ofNat (1 + δ)) y :=
            Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff _ _).mpr (by omega)) hgt
          exact Dyad.eqv_trans ((slotConj _ _).congr (hB.1 y (Or.inr hgt1))) (hConj.2.2.1 y (Or.inr hgt))
      · intro u hlo hhi
        cases Dyad.le_or_lt u (Dyad.ofNat (1 + δ)) with
        | inl hle =>
          have hu1 := hB.2 u hlo hle
          have h2 := hConj.2.1 (B.fwd u) (Or.inl (Dyad.le_trans hu1.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega))))
          exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h2)).mp hu1.1,
                 (Dyad.le_congr (Dyad.eqv_symm h2) (Dyad.eqv_refl _)).mp
                   (Dyad.le_trans hu1.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega)))⟩
        | inr hgt =>
          have hu2 := hConj.2.2.2 u hlo hhi
          have h3 := (slotConj δ (phaseBlockHomeo δ rest)).congr (hB.1 u (Or.inr hgt))
          exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h3)).mp hu2.1,
                 (Dyad.le_congr (Dyad.eqv_symm h3) (Dyad.eqv_refl _)).mp hu2.2⟩
    refine ⟨hSupp, ?_⟩
    intro p x hp hlo hhi
    unfold phaseBlockHomeo DyadHomeo.comp; dsimp only
    cases p with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero, List.getD_cons_zero] at hlo hhi ⊢
      have hlo1 : Dyad.Lt Dyad.one x := hlo
      have hhi1 : Dyad.Le x (Dyad.ofNat (1 + δ)) := by
        have hrew : 1 + 1 * δ = 1 + δ := by omega
        rw [hrew] at hhi; exact hhi
      have hy := hB.2 x hlo1 hhi1
      have hOut := hConj.2.1 (B.fwd x) (Or.inl (Dyad.le_trans hy.2 ((Dyad.ofNat_le_iff _ _).mpr (by omega))))
      exact Dyad.eqv_trans hOut (Dyad.eqv_trans (B.congr (Dyad.eqv_symm (Dyad.sub_zero x))) (Dyad.eqv_symm (Dyad.add_zero _)))
    | succ p' =>
      simp only [List.getD_cons_succ]
      have hp' : p' < rest.length := by simp only [List.length_cons] at hp; omega
      have hx_gt : Dyad.Lt (Dyad.ofNat (1 + δ)) x :=
        Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff _ _).mpr (by rw [Nat.succ_mul]; omega)) hlo
      have hBid := hB.1 x (Or.inr hx_gt)
      have hx_lo_s : Dyad.Lt (Dyad.ofNat (δ + 1)) x := by rw [Nat.add_comm]; exact hx_gt
      have hx_hi_s : Dyad.Le x (Dyad.ofNat (δ + 1 + rest.length * δ)) :=
        Dyad.le_trans hhi ((Dyad.ofNat_le_iff _ _).mpr (by
          have : (p' + 1) * δ ≤ rest.length * δ := Nat.mul_le_mul_right δ hp'
          rw [Nat.succ_mul (p' + 1) δ]; omega))
      have hStep2 := Dyad.eqv_trans ((slotConj δ _).congr hBid) (hConj.1 x hx_lo_s hx_hi_s)
      have hlo' : Dyad.Lt (Dyad.ofNat (1 + p' * δ)) (Dyad.sub x (Dyad.ofNat δ)) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + p' * δ)) (Dyad.ofNat δ)) (Dyad.ofNat (1 + (p' + 1) * δ)) := by
          have := Dyad.add_ofNat_ofNat (1 + p' * δ) δ
          rw [show 1 + p' * δ + δ = 1 + (p' + 1) * δ by rw [Nat.succ_mul]; omega] at this; exact this
        exact (Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat (1 + p' * δ)) (b := x) (c := Dyad.ofNat δ)).mp
          ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hlo)
      have hhi' : Dyad.Le (Dyad.sub x (Dyad.ofNat δ)) (Dyad.ofNat (1 + (p' + 1) * δ)) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + (p' + 1) * δ)) (Dyad.ofNat δ)) (Dyad.ofNat (1 + (p' + 1 + 1) * δ)) := by
          have := Dyad.add_ofNat_ofNat (1 + (p' + 1) * δ) δ
          rw [show 1 + (p' + 1) * δ + δ = 1 + (p' + 1 + 1) * δ by rw [Nat.succ_mul (p' + 1) δ]; omega] at this; exact this
        exact (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat (1 + (p' + 1) * δ)) (c := Dyad.ofNat δ)).mp
          ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm h1)).mp hhi)
      have hInner := hEvalR p' (Dyad.sub x (Dyad.ofNat δ)) hp' hlo' hhi'
      have hSubEq : Dyad.Eqv (Dyad.sub (Dyad.sub x (Dyad.ofNat δ)) (Dyad.ofNat (p' * δ)))
                             (Dyad.sub x (Dyad.ofNat ((p' + 1) * δ))) :=
        Dyad.eqv_trans (Dyad.sub_sub_eq_sub_add x (Dyad.ofNat δ) (Dyad.ofNat (p' * δ)))
          (Dyad.sub_congr (Dyad.eqv_refl x) (by
            have := Dyad.add_ofNat_ofNat δ (p' * δ)
            rw [show δ + p' * δ = (p' + 1) * δ by rw [Nat.succ_mul]; omega] at this; exact this))
      have hAddEq : ∀ y, Dyad.Eqv (Dyad.add (Dyad.add y (Dyad.ofNat (p' * δ))) (Dyad.ofNat δ))
                                  (Dyad.add y (Dyad.ofNat ((p' + 1) * δ))) := fun y =>
        Dyad.eqv_trans (Dyad.add_assoc y _ _)
          (Dyad.add_congr (Dyad.eqv_refl y) (by
            have := Dyad.add_ofNat_ofNat (p' * δ) δ
            rw [show p' * δ + δ = (p' + 1) * δ by rw [Nat.succ_mul]] at this; exact this))
      exact Dyad.eqv_trans hStep2
        (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans hInner
          (Dyad.add_congr ((rest.getD p' DyadHomeo.id).congr hSubEq) (Dyad.eqv_refl _))) (Dyad.eqv_refl _))
          (hAddEq _))

theorem zeroPhaseBlockHomeo_eval_eqv (δ : Nat) (Bs : List DyadHomeo)
    (hBs : ∀ B ∈ Bs, SupportedInZeroBand δ B) :
    SupportedInZeroBand (Bs.length * δ) (zeroPhaseBlockHomeo δ Bs) ∧
    ∀ (p : Nat) (x : Dyad), p < Bs.length →
      Dyad.Lt (Dyad.invPow2 ((p + 1) * δ)) x → Dyad.Le x (Dyad.invPow2 (p * δ)) →
      Dyad.Eqv ((zeroPhaseBlockHomeo δ Bs).fwd x)
               (Dyad.scale2 ((Bs.getD p DyadHomeo.id).fwd (Dyad.scale2 x ((p * δ : Nat) : Int))) (-((p * δ : Nat) : Int))) := by
  have hinv_mono : ∀ {a b : Nat}, a ≤ b → Dyad.Le (Dyad.invPow2 b) (Dyad.invPow2 a) := by
    intro a b hab; unfold Dyad.Le Dyad.invPow2; dsimp only; simp only [Int.one_mul]
    have hnat : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
    have h1 : ((2 ^ a : Nat) : Int) = (2 ^ a : Int) := by simp
    have h2 : ((2 ^ b : Nat) : Int) = (2 ^ b : Int) := by simp
    omega
  have hscale_inv : ∀ a b : Nat, Dyad.Eqv (Dyad.scale2 (Dyad.invPow2 (a + b)) (b : Int)) (Dyad.invPow2 a) := by
    intro a b; unfold Dyad.Eqv Dyad.scale2 Dyad.invPow2; dsimp only; rw [Int.pow_add]; ac_rfl
  have hscale_inv_neg : ∀ a b : Nat, Dyad.Eqv (Dyad.scale2 (Dyad.invPow2 a) (-(b : Int))) (Dyad.invPow2 (a + b)) := by
    intro a b
    exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_congr (-(b : Int)) (hscale_inv a b)))
      (Dyad.scale2_scale2_neg (Dyad.invPow2 (a + b)) (b : Int))
  induction Bs with
  | nil =>
    refine ⟨⟨⟨fun _ _ => Dyad.eqv_refl _, fun _ h0 h1 => ⟨h0, h1⟩⟩,
             fun _ _ _ => Dyad.eqv_refl _, fun _ hlo hhi => ⟨hlo, hhi⟩⟩, ?_⟩
    intro p _ hp; exact False.elim (Nat.not_lt_zero _ hp)
  | cons B rest ih =>
    have hB : SupportedInZeroBand δ B := hBs B (List.Mem.head rest)
    have ⟨hSuppR, hEvalR⟩ := ih (fun G hG => hBs G (List.Mem.tail B hG))
    have hZero := theorem_zero_ray_conjugate_exact (DyadHomeo.genXPowBijection δ) δ
      (fun u _ hu1 => DyadHomeo.iterPow_genX_le_one δ u hu1) (zeroPhaseBlockHomeo δ rest) hSuppR.1
    have hlen : (B :: rest).length * δ = rest.length * δ + δ := by
      simp only [List.length_cons, Nat.succ_mul]
    have hSupp : SupportedInZeroBand ((B :: rest).length * δ) (zeroPhaseBlockHomeo δ (B :: rest)) := by
      rw [hlen]; unfold zeroPhaseBlockHomeo
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro y hy1
        exact Dyad.eqv_trans ((zeroConj δ _).congr (hB.1.1 y hy1)) (hZero.2.2.1 y hy1)
      · intro u hupos hu1
        have hu1' := hB.1.2 u hupos hu1; exact hZero.2.2.2 _ hu1'.1 hu1'.2
      · intro u hupos hule
        have hule_d : Dyad.Le u (Dyad.invPow2 δ) := Dyad.le_trans hule (hinv_mono (by omega))
        have h2 := Dyad.eqv_trans ((zeroConj δ _).congr (hB.2.1 u hupos hule_d)) (hZero.1 u hupos hule_d)
        let v := Dyad.scale2 u (δ : Int)
        have hvpos : Dyad.Lt Dyad.zero v :=
          (Dyad.lt_congr (Dyad.scale2_zero_val (δ : Int)) (Dyad.eqv_refl v)).mp ((Dyad.scale2_lt_iff (δ : Int)).mpr hupos)
        have hvle : Dyad.Le v (Dyad.invPow2 (rest.length * δ)) :=
          Dyad.le_trans ((Dyad.scale2_le_iff (δ : Int)).mpr hule) (Dyad.le_of_eqv (hscale_inv (rest.length * δ) δ))
        exact Dyad.eqv_trans h2 (Dyad.eqv_trans (Dyad.scale2_congr (-(δ : Int)) (hSuppR.2.1 v hvpos hvle))
          (Dyad.scale2_scale2_neg u (δ : Int)))
      · intro u hlo hhi
        cases Dyad.le_or_lt u (Dyad.invPow2 δ) with
        | inl hle_d =>
          have hupos : Dyad.Lt Dyad.zero u := Dyad.lt_trans (Dyad.invPow2_pos (rest.length * δ + δ)) hlo
          have h2 := Dyad.eqv_trans ((zeroConj δ _).congr (hB.2.1 u hupos hle_d)) (hZero.1 u hupos hle_d)
          let v := Dyad.scale2 u (δ : Int)
          have hvlo : Dyad.Lt (Dyad.invPow2 (rest.length * δ)) v :=
            (Dyad.lt_congr (hscale_inv (rest.length * δ) δ) (Dyad.eqv_refl v)).mp ((Dyad.scale2_lt_iff (δ : Int)).mpr hlo)
          have hvhi : Dyad.Le v Dyad.one :=
            Dyad.le_trans ((Dyad.scale2_le_iff (δ : Int)).mpr hle_d) (Dyad.le_of_eqv (Dyad.scale2_invPow2_pos δ))
          have hGv := hSuppR.2.2 v hvlo hvhi
          have hres_lo : Dyad.Lt (Dyad.invPow2 (rest.length * δ + δ)) (Dyad.scale2 ((zeroPhaseBlockHomeo δ rest).fwd v) (-(δ : Int))) :=
            (Dyad.lt_congr (hscale_inv_neg (rest.length * δ) δ) (Dyad.eqv_refl _)).mp ((Dyad.scale2_lt_iff (-(δ : Int))).mpr hGv.1)
          have hres_hi : Dyad.Le (Dyad.scale2 ((zeroPhaseBlockHomeo δ rest).fwd v) (-(δ : Int))) Dyad.one :=
            Dyad.le_trans ((Dyad.scale2_le_iff (-(δ : Int))).mpr hGv.2)
              (Dyad.le_trans (Dyad.le_of_eqv (Dyad.scale2_one_neg δ)) (Dyad.invPow2_le_one δ))
          exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h2)).mp hres_lo,
                 (Dyad.le_congr (Dyad.eqv_symm h2) (Dyad.eqv_refl _)).mp hres_hi⟩
        | inr hgt_d =>
          have hy := hB.2.2 u hgt_d hhi
          have h2 := hZero.2.1 (B.fwd u) hy.1
          exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h2)).mp
                   (Dyad.lt_of_le_of_lt (hinv_mono (by omega)) hy.1),
                 (Dyad.le_congr (Dyad.eqv_symm h2) (Dyad.eqv_refl _)).mp hy.2⟩
    refine ⟨hSupp, ?_⟩
    intro p x hp hlo hhi
    unfold zeroPhaseBlockHomeo DyadHomeo.comp; dsimp only
    cases p with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, List.getD_cons_zero] at hlo hhi ⊢
      have hxle1 : Dyad.Le x Dyad.one := hhi
      have hy := hB.2.2 x hlo hxle1
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      have hn0 : -(0 : Int) = 0 := rfl
      rw [h0, hn0]
      exact Dyad.eqv_trans (hZero.2.1 (B.fwd x) hy.1)
        (Dyad.eqv_trans (B.congr (Dyad.eqv_symm (Dyad.scale2_zero x))) (Dyad.eqv_symm (Dyad.scale2_zero _)))
    | succ p' =>
      simp only [List.getD_cons_succ]
      have hp' : p' < rest.length := by simp only [List.length_cons] at hp; omega
      have hx_le_d : Dyad.Le x (Dyad.invPow2 δ) :=
        Dyad.le_trans hhi (hinv_mono (by rw [Nat.succ_mul]; omega))
      have hxpos : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.invPow2_pos ((p' + 1 + 1) * δ)) hlo
      have h2 := Dyad.eqv_trans ((zeroConj δ _).congr (hB.2.1 x hxpos hx_le_d)) (hZero.1 x hxpos hx_le_d)
      have hlo' : Dyad.Lt (Dyad.invPow2 ((p' + 1) * δ)) (Dyad.scale2 x (δ : Int)) := by
        have h1' : (p' + 1) * δ + δ = (p' + 1 + 1) * δ := by rw [Nat.succ_mul (p' + 1) δ]
        rw [← h1'] at hlo
        exact (Dyad.lt_congr (hscale_inv ((p' + 1) * δ) δ) (Dyad.eqv_refl _)).mp
          ((Dyad.scale2_lt_iff (δ : Int)).mpr hlo)
      have hhi' : Dyad.Le (Dyad.scale2 x (δ : Int)) (Dyad.invPow2 (p' * δ)) := by
        have h1' : p' * δ + δ = (p' + 1) * δ := by rw [Nat.succ_mul]
        rw [← h1'] at hhi
        exact Dyad.le_trans ((Dyad.scale2_le_iff (δ : Int)).mpr hhi) (Dyad.le_of_eqv (hscale_inv (p' * δ) δ))
      have hInner := hEvalR p' (Dyad.scale2 x (δ : Int)) hp' hlo' hhi'
      have hScIn : Dyad.Eqv (Dyad.scale2 (Dyad.scale2 x (δ : Int)) ((p' * δ : Nat) : Int))
                            (Dyad.scale2 x (((p' + 1) * δ : Nat) : Int)) := by
        have := Dyad.scale2_scale2 x (δ : Int) ((p' * δ : Nat) : Int)
        have hexp : (δ : Int) + ((p' * δ : Nat) : Int) = (((p' + 1) * δ : Nat) : Int) := by
          rw [Nat.succ_mul]; omega
        rw [hexp] at this; exact this
      have hScOut : ∀ y, Dyad.Eqv (Dyad.scale2 (Dyad.scale2 y (-((p' * δ : Nat) : Int))) (-(δ : Int)))
                                  (Dyad.scale2 y (-(((p' + 1) * δ : Nat) : Int))) := fun y => by
        have := Dyad.scale2_scale2 y (-((p' * δ : Nat) : Int)) (-(δ : Int))
        have hexp : -((p' * δ : Nat) : Int) + -(δ : Int) = -(((p' + 1) * δ : Nat) : Int) := by
          rw [Nat.succ_mul]; omega
        rw [hexp] at this; exact this
      exact Dyad.eqv_trans h2
        (Dyad.eqv_trans (Dyad.scale2_congr (-(δ : Int))
          (Dyad.eqv_trans hInner (Dyad.scale2_congr (-((p' * δ : Nat) : Int)) ((rest.getD p' DyadHomeo.id).congr hScIn))))
          (hScOut _))

/-- **PILLAR 1A HEADLINE THEOREM (`theorem_multiComb_exact_projection`)**:
    Exact `O(1)` normalized local-frame projection for BOTH:
    1. `m`-phase heterogeneous slot-shifted combs `multiSlotCombHomeo Bs δ k` (`m * 2^k` bumps), AND
    2. `m`-phase heterogeneous zero-ray combs `multiZeroCombHomeo Bs δ k` (`m * 2^k` bumps)!
    For ANY `r < m * 2^k`, band `r` projects directly to base bump `Bs.getD (r % m) id`! -/
theorem theorem_multiComb_exact_projection :
    -- (1) Slot-shifted `m`-phase heterogeneous comb projection
    (∀ (Bs : List DyadHomeo) (δ k : Nat),
      0 < Bs.length → (∀ B ∈ Bs, SupportedInSlotBand δ B) →
      SupportedInSlotBand (Bs.length * δ * 2 ^ k) (multiSlotCombHomeo Bs δ k) ∧
      ∀ (r : Nat) (x : Dyad), r < Bs.length * 2 ^ k →
        Dyad.Lt (Dyad.ofNat (1 + r * δ)) x → Dyad.Le x (Dyad.ofNat (1 + (r + 1) * δ)) →
        Dyad.Eqv ((multiSlotCombHomeo Bs δ k).fwd x)
                 (Dyad.add ((Bs.getD (r % Bs.length) DyadHomeo.id).fwd (Dyad.sub x (Dyad.ofNat (r * δ))))
                           (Dyad.ofNat (r * δ)))) ∧
    -- (2) Zero-ray `m`-phase heterogeneous comb projection
    (∀ (Bs : List DyadHomeo) (δ k : Nat),
      0 < Bs.length → (∀ B ∈ Bs, SupportedInZeroBand δ B) →
      SupportedInZeroBand (Bs.length * δ * 2 ^ k) (multiZeroCombHomeo Bs δ k) ∧
      ∀ (r : Nat) (x : Dyad), r < Bs.length * 2 ^ k →
        Dyad.Lt (Dyad.invPow2 ((r + 1) * δ)) x → Dyad.Le x (Dyad.invPow2 (r * δ)) →
        Dyad.Eqv ((multiZeroCombHomeo Bs δ k).fwd x)
                 (Dyad.scale2 ((Bs.getD (r % Bs.length) DyadHomeo.id).fwd (Dyad.scale2 x ((r * δ : Nat) : Int)))
                              (-((r * δ : Nat) : Int)))) := by
  constructor
  · intro Bs δ k hm hBs
    have ⟨hBlkSupp, hBlkEval⟩ := phaseBlockHomeo_eval_eqv δ Bs hBs
    have ⟨hCombSupp, hCombEval⟩ := slotCombHomeo_eval_eqv (phaseBlockHomeo δ Bs) (Bs.length * δ) hBlkSupp k
    refine ⟨hCombSupp, ?_⟩
    intro r x hr hlo hhi
    let m := Bs.length
    let q := r / m
    let p := r % m
    have hdiv : q * m + p = r := by
      have := Nat.div_add_mod r m; rw [Nat.mul_comm] at this; exact this
    have hp : p < m := Nat.mod_lt r hm
    have hq : q < 2 ^ k := by
      have hmul : q * m < 2 ^ k * m := by
        dsimp only [m] at hdiv ⊢; rw [Nat.mul_comm (2 ^ k) Bs.length]; omega
      by_cases hq' : q < 2 ^ k
      · exact hq'
      · have : 2 ^ k * m ≤ q * m := Nat.mul_le_mul_right m (by omega); omega
    have hq_lo : Dyad.Lt (Dyad.ofNat (1 + q * (m * δ))) x :=
      Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff _ _).mpr (by
        have : q * m ≤ r := by omega
        have := Nat.mul_le_mul_right δ this
        rw [Nat.mul_assoc] at this; omega)) hlo
    have hq_hi : Dyad.Le x (Dyad.ofNat (1 + (q + 1) * (m * δ))) :=
      Dyad.le_trans hhi ((Dyad.ofNat_le_iff _ _).mpr (by
        have : r + 1 ≤ (q + 1) * m := by rw [Nat.succ_mul]; omega
        have := Nat.mul_le_mul_right δ this
        rw [Nat.mul_assoc] at this; omega))
    have hOut1 := hCombEval q x hq hq_lo hq_hi
    let x' := Dyad.sub x (Dyad.ofNat (q * (m * δ)))
    have hqp_eq : q * (m * δ) + p * δ = r * δ := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, hdiv]
    have hx'_lo : Dyad.Lt (Dyad.ofNat (1 + p * δ)) x' := by
      have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + p * δ)) (Dyad.ofNat (q * (m * δ)))) (Dyad.ofNat (1 + r * δ)) := by
        have := Dyad.add_ofNat_ofNat (1 + p * δ) (q * (m * δ))
        rw [show 1 + p * δ + q * (m * δ) = 1 + r * δ by omega] at this; exact this
      exact (Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat (1 + p * δ)) (b := x) (c := Dyad.ofNat (q * (m * δ)))).mp
        ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hlo)
    have hx'_hi : Dyad.Le x' (Dyad.ofNat (1 + (p + 1) * δ)) := by
      have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + (p + 1) * δ)) (Dyad.ofNat (q * (m * δ)))) (Dyad.ofNat (1 + (r + 1) * δ)) := by
        have := Dyad.add_ofNat_ofNat (1 + (p + 1) * δ) (q * (m * δ))
        rw [show 1 + (p + 1) * δ + q * (m * δ) = 1 + (r + 1) * δ by rw [Nat.succ_mul, Nat.succ_mul]; omega] at this
        exact this
      exact (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat (1 + (p + 1) * δ)) (c := Dyad.ofNat (q * (m * δ)))).mp
        ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm h1)).mp hhi)
    have hOut2 := hBlkEval p x' hp hx'_lo hx'_hi
    have hSub : Dyad.Eqv (Dyad.sub x' (Dyad.ofNat (p * δ))) (Dyad.sub x (Dyad.ofNat (r * δ))) :=
      Dyad.eqv_trans (Dyad.sub_sub_eq_sub_add x _ _)
        (Dyad.sub_congr (Dyad.eqv_refl x) (by
          have := Dyad.add_ofNat_ofNat (q * (m * δ)) (p * δ); rw [hqp_eq] at this; exact this))
    have hAdd : ∀ y, Dyad.Eqv (Dyad.add (Dyad.add y (Dyad.ofNat (p * δ))) (Dyad.ofNat (q * (m * δ))))
                              (Dyad.add y (Dyad.ofNat (r * δ))) := fun y =>
      Dyad.eqv_trans (Dyad.add_assoc y _ _)
        (Dyad.add_congr (Dyad.eqv_refl y) (by
          have := Dyad.add_ofNat_ofNat (p * δ) (q * (m * δ))
          rw [show p * δ + q * (m * δ) = r * δ by omega] at this; exact this))
    exact Dyad.eqv_trans hOut1
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans hOut2
        (Dyad.add_congr ((Bs.getD p DyadHomeo.id).congr hSub) (Dyad.eqv_refl _))) (Dyad.eqv_refl _))
        (hAdd _))
  · intro Bs δ k hm hBs
    have ⟨hBlkSupp, hBlkEval⟩ := zeroPhaseBlockHomeo_eval_eqv δ Bs hBs
    have ⟨hCombSupp, hCombEval⟩ := zeroCombHomeo_eval_eqv (zeroPhaseBlockHomeo δ Bs) (Bs.length * δ) hBlkSupp k
    refine ⟨hCombSupp, ?_⟩
    intro r x hr hlo hhi
    let m := Bs.length
    let q := r / m
    let p := r % m
    have hdiv : q * m + p = r := by
      have := Nat.div_add_mod r m; rw [Nat.mul_comm] at this; exact this
    have hp : p < m := Nat.mod_lt r hm
    have hq : q < 2 ^ k := by
      have hmul : q * m < 2 ^ k * m := by
        dsimp only [m] at hdiv ⊢; rw [Nat.mul_comm (2 ^ k) Bs.length]; omega
      by_cases hq' : q < 2 ^ k
      · exact hq'
      · have : 2 ^ k * m ≤ q * m := Nat.mul_le_mul_right m (by omega); omega
    have hinv_mono : ∀ {a b : Nat}, a ≤ b → Dyad.Le (Dyad.invPow2 b) (Dyad.invPow2 a) := by
      intro a b hab; unfold Dyad.Le Dyad.invPow2; dsimp only; simp only [Int.one_mul]
      have hnat : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
      have h1 : ((2 ^ a : Nat) : Int) = (2 ^ a : Int) := by simp
      have h2 : ((2 ^ b : Nat) : Int) = (2 ^ b : Int) := by simp
      omega
    have hscale_inv : ∀ a b : Nat, Dyad.Eqv (Dyad.scale2 (Dyad.invPow2 (a + b)) (b : Int)) (Dyad.invPow2 a) := by
      intro a b; unfold Dyad.Eqv Dyad.scale2 Dyad.invPow2; dsimp only; rw [Int.pow_add]; ac_rfl
    have hqp_eq : q * (m * δ) + p * δ = r * δ := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, hdiv]
    have hq_lo : Dyad.Lt (Dyad.invPow2 ((q + 1) * (m * δ))) x :=
      Dyad.lt_of_le_of_lt (hinv_mono (by
        have : r + 1 ≤ (q + 1) * m := by rw [Nat.succ_mul]; omega
        have := Nat.mul_le_mul_right δ this; rw [Nat.mul_assoc] at this; exact this)) hlo
    have hq_hi : Dyad.Le x (Dyad.invPow2 (q * (m * δ))) :=
      Dyad.le_trans hhi (hinv_mono (by
        have : q * m ≤ r := by omega
        have := Nat.mul_le_mul_right δ this; rw [Nat.mul_assoc] at this; exact this))
    have hOut1 := hCombEval q x hq hq_lo hq_hi
    let x' := Dyad.scale2 x ((q * (m * δ) : Nat) : Int)
    have hx'_lo : Dyad.Lt (Dyad.invPow2 ((p + 1) * δ)) x' := by
      have hsum : (p + 1) * δ + q * (m * δ) = (r + 1) * δ := by rw [Nat.succ_mul, Nat.succ_mul]; omega
      rw [← hsum] at hlo
      exact (Dyad.lt_congr (hscale_inv ((p + 1) * δ) (q * (m * δ))) (Dyad.eqv_refl x')).mp
        ((Dyad.scale2_lt_iff ((q * (m * δ) : Nat) : Int)).mpr hlo)
    have hx'_hi : Dyad.Le x' (Dyad.invPow2 (p * δ)) := by
      have hsum : p * δ + q * (m * δ) = r * δ := by omega
      rw [← hsum] at hhi
      exact Dyad.le_trans ((Dyad.scale2_le_iff ((q * (m * δ) : Nat) : Int)).mpr hhi)
        (Dyad.le_of_eqv (hscale_inv (p * δ) (q * (m * δ))))
    have hOut2 := hBlkEval p x' hp hx'_lo hx'_hi
    have hScIn : Dyad.Eqv (Dyad.scale2 x' ((p * δ : Nat) : Int)) (Dyad.scale2 x ((r * δ : Nat) : Int)) := by
      have := Dyad.scale2_scale2 x ((q * (m * δ) : Nat) : Int) ((p * δ : Nat) : Int)
      have hexp : ((q * (m * δ) : Nat) : Int) + ((p * δ : Nat) : Int) = ((r * δ : Nat) : Int) := by omega
      rw [hexp] at this; exact this
    have hScOut : ∀ y, Dyad.Eqv (Dyad.scale2 (Dyad.scale2 y (-((p * δ : Nat) : Int))) (-((q * (m * δ) : Nat) : Int)))
                                (Dyad.scale2 y (-((r * δ : Nat) : Int))) := fun y => by
      have := Dyad.scale2_scale2 y (-((p * δ : Nat) : Int)) (-((q * (m * δ) : Nat) : Int))
      have hexp : -((p * δ : Nat) : Int) + -((q * (m * δ) : Nat) : Int) = -((r * δ : Nat) : Int) := by omega
      rw [hexp] at this; exact this
    exact Dyad.eqv_trans hOut1
      (Dyad.eqv_trans (Dyad.scale2_congr (-((q * (m * δ) : Nat) : Int))
        (Dyad.eqv_trans hOut2 (Dyad.scale2_congr (-((p * δ : Nat) : Int)) ((Bs.getD p DyadHomeo.id).congr hScIn))))
        (hScOut _))

-- =============================================================================
-- Concrete Genuinely Non-Conjugate Alternating Base Bumps: `bumpPos` & `bumpNeg`
-- =============================================================================

/-- Positive contracting-top base bump `bumpPos = lift (genx ; lift genX)` (`SupportedInSlotBand 2`):
    - `(1, 3/2]`: `2x - 1` (slope `+1`)
    - `(3/2, 2]`: `x + 1/2` (slope `0`)
    - `(2, 3]`: `x/2 + 3/2` (slope `-1`, contracting!)
    Satisfies `bumpPos(x) ≥ x` everywhere and `bumpPos(2) = 5/2 > 2`. -/
def bumpPos : DyadHomeo :=
  DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX))

/-- Negative expanding-top base bump `bumpNeg = lift (lift genx ; genX) = bumpPos⁻¹` (`SupportedInSlotBand 2`):
    - `(1, 2]`: `x/2 + 1/2` (slope `-1`)
    - `(2, 5/2]`: `x - 1/2` (slope `0`)
    - `(5/2, 3]`: `2x - 3` (slope `+1`, expanding!)
    Satisfies `bumpNeg(x) ≤ x` everywhere and `bumpNeg(2) = 3/2 < 2`! -/
def bumpNeg : DyadHomeo :=
  DyadHomeo.lift (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX)

theorem bumpPos_on_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (bumpPos.fwd x) x :=
  DyadHomeo.lift_of_le_one _ h

theorem bumpPos_on_1_to_3half {x : Dyad} (hlo : Dyad.Lt Dyad.one x) (hhi : Dyad.Le x ⟨3, 1⟩) :
    Dyad.Eqv (bumpPos.fwd x) (Dyad.sub (Dyad.dbl x) Dyad.one) := by
  unfold bumpPos
  have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) hlo
  have hsub_le_half : Dyad.Le (Dyad.subOne x) ⟨1, 1⟩ := by
    unfold Dyad.Le at hhi; unfold Dyad.Le Dyad.subOne; dsimp only at hhi ⊢
    rw [Int.sub_mul, Dyad.int_pow2_one]; rw [Dyad.int_pow2_one] at hhi; omega
  have hsub_le1 : Dyad.Le (Dyad.subOne x) Dyad.one :=
    Dyad.le_trans hsub_le_half (by unfold Dyad.Le Dyad.one; decide)
  have hgx := DyadHomeo.genx_of_le_one hsub_le1
  have hdbl_le1 : Dyad.Le (DyadHomeo.genx.fwd (Dyad.subOne x)) Dyad.one :=
    Dyad.le_trans (Dyad.le_of_eqv hgx) (by
      unfold Dyad.Le at hsub_le_half; unfold Dyad.Le Dyad.dbl Dyad.one; dsimp only at hsub_le_half ⊢
      rw [Dyad.int_pow2_one] at hsub_le_half; omega)
  have hcomp := Dyad.eqv_trans (DyadHomeo.lift_of_le_one DyadHomeo.genX hdbl_le1) hgx
  have halg : Dyad.Eqv (Dyad.addOne (Dyad.dbl (Dyad.subOne x))) (Dyad.sub (Dyad.dbl x) Dyad.one) := by
    unfold Dyad.Eqv Dyad.addOne Dyad.dbl Dyad.subOne Dyad.sub Dyad.one; dsimp only
    simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul]; congr 1; omega
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_congr hcomp)) halg

theorem bumpPos_on_3half_to_2 {x : Dyad} (hlo : Dyad.Lt ⟨3, 1⟩ x) (hhi : Dyad.Le x Dyad.two) :
    Dyad.Eqv (bumpPos.fwd x) (Dyad.add x ⟨1, 1⟩) := by
  unfold bumpPos
  have hgt1 : Dyad.Lt Dyad.one x := Dyad.lt_trans (by unfold Dyad.Lt Dyad.one; decide) hlo
  have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) hgt1
  have hsub_le1 : Dyad.Le (Dyad.subOne x) Dyad.one := by
    unfold Dyad.Le Dyad.two at hhi; unfold Dyad.Le Dyad.subOne Dyad.one; dsimp only at hhi ⊢; omega
  have hgx := DyadHomeo.genx_of_le_one hsub_le1
  have hdbl_gt1 : Dyad.Lt Dyad.one (Dyad.dbl (Dyad.subOne x)) := by
    unfold Dyad.Lt at hlo; unfold Dyad.Lt Dyad.one Dyad.dbl Dyad.subOne; dsimp only at hlo ⊢
    rw [Dyad.int_pow2_one] at hlo; omega
  have hdbl_le2 : Dyad.Le (Dyad.dbl (Dyad.subOne x)) Dyad.two := by
    unfold Dyad.Le Dyad.one at hsub_le1; unfold Dyad.Le Dyad.two Dyad.dbl; dsimp only at hsub_le1 ⊢; omega
  have hlgX := DyadHomeo.lift_of_gt_one DyadHomeo.genX ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgx)).mp hdbl_gt1)
  have hsub2_le2 : Dyad.Le (Dyad.subOne (DyadHomeo.genx.fwd (Dyad.subOne x))) Dyad.two := by
    have hle1 : Dyad.Le (Dyad.subOne (Dyad.dbl (Dyad.subOne x))) Dyad.one := by
      unfold Dyad.Le Dyad.two Dyad.dbl Dyad.subOne at hdbl_le2
      unfold Dyad.Le Dyad.subOne Dyad.dbl Dyad.one; dsimp only at hdbl_le2 ⊢; omega
    exact Dyad.le_trans ((Dyad.le_congr (Dyad.subOne_congr hgx) (Dyad.eqv_refl _)).mpr hle1)
      (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  have h2 := Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hlgX
    (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genX_of_le_two hsub2_le2) (Dyad.half_congr (Dyad.subOne_congr hgx))))))
  have halg : Dyad.Eqv (Dyad.addOne (Dyad.addOne (Dyad.half (Dyad.subOne (Dyad.dbl (Dyad.subOne x))))))
                       (Dyad.add x ⟨1, 1⟩) := by
    unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.subOne Dyad.dbl Dyad.add; dsimp only
    rw [Int.pow_succ, Dyad.int_pow2_one]; congr 1; omega
  exact Dyad.eqv_trans h2 halg

theorem bumpPos_on_2_to_3 {x : Dyad} (hlo : Dyad.Lt Dyad.two x) (hhi : Dyad.Le x Dyad.three) :
    Dyad.Eqv (bumpPos.fwd x) (AffineGerm.apply ⟨-1, ⟨3, 1⟩⟩ x) := by
  unfold bumpPos
  have hgt1 : Dyad.Lt Dyad.one x := Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.two; decide) hlo
  have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) hgt1
  have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
    unfold Dyad.Lt Dyad.two at hlo; unfold Dyad.Lt Dyad.one Dyad.subOne; dsimp only at hlo ⊢; omega
  have hgx_eq_x : Dyad.Eqv (DyadHomeo.genx.fwd (Dyad.subOne x)) x :=
    Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hsub_gt1)
      (by unfold Dyad.Eqv Dyad.addOne Dyad.subOne; dsimp only; rw [Int.sub_add_cancel])
  have hlgX := DyadHomeo.lift_of_gt_one DyadHomeo.genX ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgx_eq_x)).mp hgt1)
  have hsub_le2 : Dyad.Le (Dyad.subOne (DyadHomeo.genx.fwd (Dyad.subOne x))) Dyad.two := by
    have hle : Dyad.Le (Dyad.subOne x) Dyad.two := by
      unfold Dyad.Le Dyad.three at hhi; unfold Dyad.Le Dyad.subOne Dyad.two; dsimp only at hhi ⊢; omega
    exact (Dyad.le_congr (Dyad.subOne_congr hgx_eq_x) (Dyad.eqv_refl _)).mpr hle
  have h2 := Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hlgX
    (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genX_of_le_two hsub_le2) (Dyad.half_congr (Dyad.subOne_congr hgx_eq_x))))))
  have halg : Dyad.Eqv (Dyad.addOne (Dyad.addOne (Dyad.half (Dyad.subOne x))))
                       (AffineGerm.apply ⟨-1, ⟨3, 1⟩⟩ x) := by
    have hn1 : (-1 : Int) = Int.negSucc 0 := rfl
    unfold AffineGerm.apply; dsimp only; rw [hn1]
    unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.subOne Dyad.add Dyad.scale2; dsimp only
    simp only [Nat.add_zero, Int.pow_succ, Int.pow_zero]
    rw [Int.mul_comm (2 ^ x.exp * 2 : Int) 2, ← Int.mul_assoc]; congr 1; omega
  exact Dyad.eqv_trans h2 halg

theorem bumpPos_on_gt_3 {x : Dyad} (h : Dyad.Lt Dyad.three x) : Dyad.Eqv (bumpPos.fwd x) x := by
  unfold bumpPos
  have hgt1 : Dyad.Lt Dyad.one x := Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.three; decide) h
  have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) hgt1
  have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
    unfold Dyad.Lt Dyad.three at h; unfold Dyad.Lt Dyad.one Dyad.subOne; dsimp only at h ⊢
    have := Dyad.pow2_pos_int x.exp; omega
  have hgx_eq_x : Dyad.Eqv (DyadHomeo.genx.fwd (Dyad.subOne x)) x :=
    Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hsub_gt1)
      (by unfold Dyad.Eqv Dyad.addOne Dyad.subOne; dsimp only; rw [Int.sub_add_cancel])
  have hlgX := DyadHomeo.lift_of_gt_one DyadHomeo.genX ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hgx_eq_x)).mp hgt1)
  have hsub_gt2 : Dyad.Lt Dyad.two (Dyad.subOne (DyadHomeo.genx.fwd (Dyad.subOne x))) := by
    have hgt : Dyad.Lt Dyad.two (Dyad.subOne x) := by
      unfold Dyad.Lt Dyad.three at h; unfold Dyad.Lt Dyad.subOne Dyad.two; dsimp only at h ⊢; omega
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.subOne_congr hgx_eq_x)).mpr hgt
  have h2 := Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hlgX
    (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hsub_gt2) (Dyad.subOne_congr (Dyad.subOne_congr hgx_eq_x))))))
  have halg : Dyad.Eqv (Dyad.addOne (Dyad.addOne (Dyad.subOne (Dyad.subOne x)))) x := by
    unfold Dyad.Eqv Dyad.addOne Dyad.subOne; dsimp only; congr 1; omega
  exact Dyad.eqv_trans h2 halg

theorem bumpPos_supportedInSlotBand : SupportedInSlotBand 2 bumpPos := by
  constructor
  · intro y hy; cases hy with | inl h => exact bumpPos_on_le_one h | inr h => exact bumpPos_on_gt_3 h
  · intro u hlo hhi
    cases Dyad.le_or_lt u ⟨3, 1⟩ with
    | inl h32 =>
      have heq := bumpPos_on_1_to_3half hlo h32
      have h1 : Dyad.Lt Dyad.one (Dyad.sub (Dyad.dbl u) Dyad.one) := by
        unfold Dyad.Lt Dyad.one at hlo; unfold Dyad.Lt Dyad.one Dyad.sub Dyad.dbl; dsimp only at hlo ⊢
        simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul] at hlo ⊢; omega
      have h2 : Dyad.Le (Dyad.sub (Dyad.dbl u) Dyad.one) (Dyad.ofNat 3) := by
        unfold Dyad.Le at h32; unfold Dyad.Le Dyad.sub Dyad.dbl Dyad.one Dyad.ofNat; dsimp only at h32 ⊢
        rw [Dyad.int_pow2_one] at h32; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul]
        have := Dyad.pow2_pos_int u.exp; omega
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp h1,
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp h2⟩
    | inr h32 =>
      cases Dyad.le_or_lt u Dyad.two with
      | inl h2 =>
        have heq := bumpPos_on_3half_to_2 h32 h2
        have h1 : Dyad.Lt Dyad.one (Dyad.add u ⟨1, 1⟩) := by
          unfold Dyad.Lt Dyad.one at hlo; unfold Dyad.Lt Dyad.one Dyad.add; dsimp only at hlo ⊢
          rw [Dyad.int_pow2_one, Int.pow_succ]; simp only [Int.pow_zero, Int.mul_one, Int.one_mul] at hlo ⊢
          have := Dyad.pow2_pos_int u.exp; omega
        have h2' : Dyad.Le (Dyad.add u ⟨1, 1⟩) (Dyad.ofNat 3) := by
          unfold Dyad.Le Dyad.two at h2; unfold Dyad.Le Dyad.add Dyad.ofNat; dsimp only at h2 ⊢
          rw [Dyad.int_pow2_one, Int.pow_succ]; simp only [Int.pow_zero, Int.mul_one, Int.one_mul] at h2 ⊢
          have := Dyad.pow2_pos_int u.exp; omega
        exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp h1,
               (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp h2'⟩
      | inr h2 =>
        have heq := bumpPos_on_2_to_3 h2 hhi
        have hn1 : (-1 : Int) = Int.negSucc 0 := rfl
        have h1 : Dyad.Lt Dyad.one (AffineGerm.apply ⟨-1, ⟨3, 1⟩⟩ u) := by
          unfold AffineGerm.apply; dsimp only; rw [hn1]
          unfold Dyad.Lt Dyad.two at h2; unfold Dyad.Lt Dyad.one Dyad.add Dyad.scale2; dsimp only at h2 ⊢
          simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul, Int.pow_succ] at h2 ⊢
          have := Dyad.pow2_pos_int u.exp; omega
        have h2' : Dyad.Le (AffineGerm.apply ⟨-1, ⟨3, 1⟩⟩ u) (Dyad.ofNat 3) := by
          unfold AffineGerm.apply; dsimp only; rw [hn1]
          unfold Dyad.Le Dyad.ofNat at hhi; unfold Dyad.Le Dyad.ofNat Dyad.add Dyad.scale2; dsimp only at hhi ⊢
          simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.pow_succ] at hhi ⊢; omega
        exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp h1,
               (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp h2'⟩

-- Exact piecewise characterization of `bumpNeg = lift (lift genx ; genX)`!

theorem bumpNeg_on_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (bumpNeg.fwd x) x :=
  DyadHomeo.lift_of_le_one _ h

theorem bumpNeg_on_1_to_2 {x : Dyad} (hlo : Dyad.Lt Dyad.one x) (hhi : Dyad.Le x Dyad.two) :
    Dyad.Eqv (bumpNeg.fwd x) (AffineGerm.apply ⟨-1, ⟨1, 1⟩⟩ x) := by
  unfold bumpNeg
  have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX) hlo
  have hsub_le1 : Dyad.Le (Dyad.subOne x) Dyad.one := by
    unfold Dyad.Le Dyad.two at hhi; unfold Dyad.Le Dyad.subOne Dyad.one; dsimp only at hhi ⊢; omega
  have hlgx := DyadHomeo.lift_of_le_one DyadHomeo.genx hsub_le1
  have hle2 : Dyad.Le ((DyadHomeo.lift DyadHomeo.genx).fwd (Dyad.subOne x)) Dyad.two :=
    Dyad.le_trans (Dyad.le_of_eqv hlgx) (Dyad.le_trans hsub_le1 (by unfold Dyad.Le Dyad.one Dyad.two; decide))
  have hgX := Dyad.eqv_trans (DyadHomeo.genX_of_le_two hle2) (Dyad.half_congr hlgx)
  have h2 := Dyad.eqv_trans h1 (Dyad.addOne_congr hgX)
  have halg : Dyad.Eqv (Dyad.addOne (Dyad.half (Dyad.subOne x))) (AffineGerm.apply ⟨-1, ⟨1, 1⟩⟩ x) := by
    have hn1 : (-1 : Int) = Int.negSucc 0 := rfl
    unfold AffineGerm.apply; dsimp only; rw [hn1]
    unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.subOne Dyad.add Dyad.scale2; dsimp only
    simp only [Nat.add_zero, Int.pow_succ, Int.pow_zero]
    rw [Int.mul_comm (2 ^ x.exp * 2 : Int) 2, ← Int.mul_assoc]; congr 1; omega
  exact Dyad.eqv_trans h2 halg

theorem bumpNeg_on_2_to_5half {x : Dyad} (hlo : Dyad.Lt Dyad.two x) (hhi : Dyad.Le x ⟨5, 1⟩) :
    Dyad.Eqv (bumpNeg.fwd x) (Dyad.sub x ⟨1, 1⟩) := by
  unfold bumpNeg
  have hgt1 : Dyad.Lt Dyad.one x := Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.two; decide) hlo
  have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX) hgt1
  have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
    unfold Dyad.Lt Dyad.two at hlo; unfold Dyad.Lt Dyad.one Dyad.subOne; dsimp only at hlo ⊢; omega
  have hlgx := DyadHomeo.lift_of_gt_one DyadHomeo.genx hsub_gt1
  have hsub2_le_half : Dyad.Le (Dyad.subOne (Dyad.subOne x)) ⟨1, 1⟩ := by
    unfold Dyad.Le at hhi; unfold Dyad.Le Dyad.subOne; dsimp only at hhi ⊢
    rw [Dyad.int_pow2_one] at hhi ⊢; omega
  have hsub2_le1 : Dyad.Le (Dyad.subOne (Dyad.subOne x)) Dyad.one :=
    Dyad.le_trans hsub2_le_half (by unfold Dyad.Le Dyad.one; decide)
  have hgx := DyadHomeo.genx_of_le_one hsub2_le1
  have hmid : Dyad.Eqv ((DyadHomeo.lift DyadHomeo.genx).fwd (Dyad.subOne x))
                       (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.subOne x)))) :=
    Dyad.eqv_trans hlgx (Dyad.addOne_congr hgx)
  have hle2 : Dyad.Le ((DyadHomeo.lift DyadHomeo.genx).fwd (Dyad.subOne x)) Dyad.two :=
    Dyad.le_trans (Dyad.le_of_eqv hmid) (by
      unfold Dyad.Le at hsub2_le_half; unfold Dyad.Le Dyad.addOne Dyad.dbl Dyad.two; dsimp only at hsub2_le_half ⊢
      rw [Dyad.int_pow2_one] at hsub2_le_half; omega)
  have h2 := Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genX_of_le_two hle2) (Dyad.half_congr hmid)))
  have halg : Dyad.Eqv (Dyad.addOne (Dyad.half (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.subOne x))))))
                       (Dyad.sub x ⟨1, 1⟩) := by
    unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.dbl Dyad.subOne Dyad.sub; dsimp only
    rw [Int.pow_succ, Dyad.int_pow2_one]; congr 1; omega
  exact Dyad.eqv_trans h2 halg

theorem bumpNeg_on_5half_to_3 {x : Dyad} (hlo : Dyad.Lt ⟨5, 1⟩ x) (hhi : Dyad.Le x Dyad.three) :
    Dyad.Eqv (bumpNeg.fwd x) (AffineGerm.apply ⟨1, ⟨-3, 0⟩⟩ x) := by
  unfold bumpNeg
  have hgt1 : Dyad.Lt Dyad.one x := Dyad.lt_trans (by unfold Dyad.Lt Dyad.one; decide) hlo
  have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX) hgt1
  have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
    unfold Dyad.Lt at hlo; unfold Dyad.Lt Dyad.one Dyad.subOne; dsimp only at hlo ⊢
    rw [Dyad.int_pow2_one] at hlo; have := Dyad.pow2_pos_int x.exp; omega
  have hlgx := DyadHomeo.lift_of_gt_one DyadHomeo.genx hsub_gt1
  have hsub2_le1 : Dyad.Le (Dyad.subOne (Dyad.subOne x)) Dyad.one := by
    unfold Dyad.Le Dyad.three at hhi; unfold Dyad.Le Dyad.subOne Dyad.one; dsimp only at hhi ⊢; omega
  have hmid : Dyad.Eqv ((DyadHomeo.lift DyadHomeo.genx).fwd (Dyad.subOne x))
                       (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.subOne x)))) :=
    Dyad.eqv_trans hlgx (Dyad.addOne_congr (DyadHomeo.genx_of_le_one hsub2_le1))
  have hgt2 : Dyad.Lt Dyad.two ((DyadHomeo.lift DyadHomeo.genx).fwd (Dyad.subOne x)) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hmid)).mp (by
      unfold Dyad.Lt at hlo; unfold Dyad.Lt Dyad.two Dyad.addOne Dyad.dbl Dyad.subOne; dsimp only at hlo ⊢
      rw [Dyad.int_pow2_one] at hlo; simp only [Int.pow_zero, Int.mul_one]
      have := Dyad.pow2_pos_int x.exp; omega)
  have h2 := Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hgt2) (Dyad.subOne_congr hmid)))
  have halg : Dyad.Eqv (Dyad.addOne (Dyad.subOne (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.subOne x))))))
                       (AffineGerm.apply ⟨1, ⟨-3, 0⟩⟩ x) := by
    unfold AffineGerm.apply Dyad.Eqv Dyad.addOne Dyad.subOne Dyad.dbl Dyad.add Dyad.scale2; dsimp only
    simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Dyad.int_pow2_one]; congr 1; omega
  exact Dyad.eqv_trans h2 halg

theorem bumpNeg_on_gt_3 {x : Dyad} (h : Dyad.Lt Dyad.three x) : Dyad.Eqv (bumpNeg.fwd x) x := by
  unfold bumpNeg
  have hgt1 : Dyad.Lt Dyad.one x := Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.three; decide) h
  have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX) hgt1
  have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
    unfold Dyad.Lt Dyad.three at h; unfold Dyad.Lt Dyad.one Dyad.subOne; dsimp only at h ⊢
    have := Dyad.pow2_pos_int x.exp; omega
  have hlgx := DyadHomeo.lift_of_gt_one DyadHomeo.genx hsub_gt1
  have hsub2_gt1 : Dyad.Lt Dyad.one (Dyad.subOne (Dyad.subOne x)) := by
    unfold Dyad.Lt Dyad.three at h; unfold Dyad.Lt Dyad.one Dyad.subOne; dsimp only at h ⊢; omega
  have hmid : Dyad.Eqv ((DyadHomeo.lift DyadHomeo.genx).fwd (Dyad.subOne x)) x :=
    Dyad.eqv_trans hlgx (Dyad.eqv_trans (Dyad.addOne_congr (DyadHomeo.genx_of_gt_one hsub2_gt1))
      (by unfold Dyad.Eqv Dyad.addOne Dyad.subOne; dsimp only; congr 1; omega))
  have hgt2 : Dyad.Lt Dyad.two ((DyadHomeo.lift DyadHomeo.genx).fwd (Dyad.subOne x)) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hmid)).mp (Dyad.lt_trans (by unfold Dyad.Lt Dyad.two Dyad.three; decide) h)
  have h2 := Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hgt2) (Dyad.subOne_congr hmid)))
  have halg : Dyad.Eqv (Dyad.addOne (Dyad.subOne x)) x := by
    unfold Dyad.Eqv Dyad.addOne Dyad.subOne; dsimp only; rw [Int.sub_add_cancel]
  exact Dyad.eqv_trans h2 halg

theorem bumpNeg_supportedInSlotBand : SupportedInSlotBand 2 bumpNeg := by
  constructor
  · intro y hy; cases hy with | inl h => exact bumpNeg_on_le_one h | inr h => exact bumpNeg_on_gt_3 h
  · intro u hlo hhi
    cases Dyad.le_or_lt u Dyad.two with
    | inl h2 =>
      have heq := bumpNeg_on_1_to_2 hlo h2
      have hn1 : (-1 : Int) = Int.negSucc 0 := rfl
      have h1 : Dyad.Lt Dyad.one (AffineGerm.apply ⟨-1, ⟨1, 1⟩⟩ u) := by
        unfold AffineGerm.apply; dsimp only; rw [hn1]
        unfold Dyad.Lt Dyad.one at hlo; unfold Dyad.Lt Dyad.one Dyad.add Dyad.scale2; dsimp only at hlo ⊢
        simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul, Int.pow_succ] at hlo ⊢; omega
      have h2' : Dyad.Le (AffineGerm.apply ⟨-1, ⟨1, 1⟩⟩ u) (Dyad.ofNat 3) := by
        unfold AffineGerm.apply; dsimp only; rw [hn1]
        unfold Dyad.Le Dyad.two at h2; unfold Dyad.Le Dyad.ofNat Dyad.add Dyad.scale2; dsimp only at h2 ⊢
        simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.pow_succ] at h2 ⊢
        have := Dyad.pow2_pos_int u.exp; omega
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp h1,
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp h2'⟩
    | inr h2 =>
      cases Dyad.le_or_lt u ⟨5, 1⟩ with
      | inl h52 =>
        have heq := bumpNeg_on_2_to_5half h2 h52
        have h1 : Dyad.Lt Dyad.one (Dyad.sub u ⟨1, 1⟩) := by
          unfold Dyad.Lt Dyad.two at h2; unfold Dyad.Lt Dyad.one Dyad.sub; dsimp only at h2 ⊢
          rw [Dyad.int_pow2_one, Int.pow_succ]; simp only [Int.pow_zero, Int.mul_one, Int.one_mul] at h2 ⊢
          have := Dyad.pow2_pos_int u.exp; omega
        have h2' : Dyad.Le (Dyad.sub u ⟨1, 1⟩) (Dyad.ofNat 3) := by
          unfold Dyad.Le at h52; unfold Dyad.Le Dyad.sub Dyad.ofNat; dsimp only at h52 ⊢
          rw [Dyad.int_pow2_one] at h52 ⊢; rw [Int.pow_succ]; simp only [Int.pow_zero, Int.mul_one]
          have := Dyad.pow2_pos_int u.exp; omega
        exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp h1,
               (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp h2'⟩
      | inr h52 =>
        have heq := bumpNeg_on_5half_to_3 h52 hhi
        have h1 : Dyad.Lt Dyad.one (AffineGerm.apply ⟨1, ⟨-3, 0⟩⟩ u) := by
          unfold AffineGerm.apply Dyad.Lt Dyad.one Dyad.add Dyad.scale2; dsimp only
          unfold Dyad.Lt at h52; dsimp only at h52
          rw [Dyad.int_pow2_one] at h52 ⊢; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul]
          have := Dyad.pow2_pos_int u.exp; omega
        have h2' : Dyad.Le (AffineGerm.apply ⟨1, ⟨-3, 0⟩⟩ u) (Dyad.ofNat 3) := by
          unfold AffineGerm.apply Dyad.Le Dyad.ofNat Dyad.add Dyad.scale2; dsimp only
          unfold Dyad.Le Dyad.ofNat at hhi; dsimp only at hhi
          rw [Dyad.int_pow2_one]; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one] at hhi ⊢; omega
        exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp h1,
               (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp h2'⟩

theorem bumpNeg_le_id (y : Dyad) : Dyad.Le (bumpNeg.fwd y) y := by
  cases Dyad.le_or_lt y Dyad.one with
  | inl h1 => exact Dyad.le_of_eqv (bumpNeg_on_le_one h1)
  | inr h1 =>
    cases Dyad.le_or_lt y Dyad.two with
    | inl h2 =>
      have heq := bumpNeg_on_1_to_2 h1 h2
      have hle : Dyad.Le (AffineGerm.apply ⟨-1, ⟨1, 1⟩⟩ y) y := by
        have hn1 : (-1 : Int) = Int.negSucc 0 := rfl
        unfold AffineGerm.apply; dsimp only; rw [hn1]
        unfold Dyad.Lt Dyad.one at h1; unfold Dyad.Le Dyad.add Dyad.scale2; dsimp only at h1 ⊢
        simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul, Int.pow_succ] at h1 ⊢
        rw [Int.add_mul]
        have hp := Dyad.pow2_pos_int y.exp
        have hpos : (2 ^ y.exp : Int) * (2 ^ y.exp : Int) < y.num * (2 ^ y.exp : Int) :=
          Int.mul_lt_mul_of_pos_right h1 hp
        have hrew1 : y.num * 2 * (2 ^ y.exp : Int) = 2 * (y.num * (2 ^ y.exp : Int)) := by ac_rfl
        have hrew2 : (2 ^ y.exp : Int) * 2 * (2 ^ y.exp : Int) = 2 * ((2 ^ y.exp : Int) * (2 ^ y.exp : Int)) := by ac_rfl
        have hrew3 : y.num * ((2 ^ y.exp : Int) * 2 * 2) = 4 * (y.num * (2 ^ y.exp : Int)) := by
          have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
        rw [hrew1, hrew2, hrew3]; omega
      exact (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl y)).mp hle
    | inr h2 =>
      cases Dyad.le_or_lt y ⟨5, 1⟩ with
      | inl h52 =>
        have heq := bumpNeg_on_2_to_5half h2 h52
        have hle : Dyad.Le (Dyad.sub y ⟨1, 1⟩) y := by
          unfold Dyad.Le Dyad.sub; dsimp only; rw [Dyad.int_pow2_one, Int.pow_succ]
          have hp := Dyad.pow2_pos_int y.exp
          have hsq : (0 : Int) < (2 ^ y.exp : Int) * (2 ^ y.exp : Int) := Int.mul_pos hp hp
          rw [Int.sub_mul, Int.one_mul]; have : y.num * 2 * (2 ^ y.exp : Int) = y.num * ((2 ^ y.exp : Int) * 2) := by ac_rfl
          rw [this]; omega
        exact (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl y)).mp hle
      | inr h52 =>
        cases Dyad.le_or_lt y Dyad.three with
        | inl h3 =>
          have heq := bumpNeg_on_5half_to_3 h52 h3
          have hle : Dyad.Le (AffineGerm.apply ⟨1, ⟨-3, 0⟩⟩ y) y := by
            unfold Dyad.Le Dyad.three at h3; unfold AffineGerm.apply Dyad.Le Dyad.add Dyad.scale2; dsimp only at h3 ⊢
            simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Dyad.int_pow2_one] at h3 ⊢
            rw [Int.add_mul]
            have hp := Dyad.pow2_pos_int y.exp
            have hm := Int.mul_le_mul_of_nonneg_right h3 (Int.le_of_lt hp)
            have h1 : y.num * 2 * (2 ^ y.exp : Int) = 2 * (y.num * (2 ^ y.exp : Int)) := by ac_rfl
            have h2' : -3 * (2 ^ y.exp : Int) * (2 ^ y.exp : Int) = -3 * ((2 ^ y.exp : Int) * (2 ^ y.exp : Int)) := by ac_rfl
            have h3' : 3 * (2 ^ y.exp : Int) * (2 ^ y.exp : Int) = 3 * ((2 ^ y.exp : Int) * (2 ^ y.exp : Int)) := by ac_rfl
            rw [h1, h2']; rw [h3'] at hm; omega
          exact (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl y)).mp hle
        | inr h3 => exact Dyad.le_of_eqv (bumpNeg_on_gt_3 h3)

/-- **GENUINE NON-CONJUGACY THEOREM (`theorem_bumpPos_not_conj_bumpNeg`)**:
    `bumpPos` and `bumpNeg` are NOT conjugate in `Homeo⁺(0, ∞)` (hence NOT conjugate in Thompson's
    group `F`!): NO strictly monotone bijection `w` satisfies `w⁻¹ ; bumpPos ; w ≈ bumpNeg`!
    Proof: `bumpPos(2) = 5/2 > 2` implies `(w⁻¹ ; bumpPos ; w)(w(2)) = w(5/2) > w(2)`, contradicting
    `bumpNeg(y) ≤ y` for ALL `y`! -/
theorem theorem_bumpPos_not_conj_bumpNeg (w : DyadBijection) :
    ¬ (∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv ((DyadHomeo.conj w.inv w.fwd bumpPos).fwd x) (bumpNeg.fwd x)) := by
  intro hConj
  let y := w.fwd.fwd Dyad.two
  have h2pos : Dyad.Lt Dyad.zero Dyad.two := by unfold Dyad.Lt Dyad.zero Dyad.two; decide
  have hypos : Dyad.Lt Dyad.zero y := w.posPres Dyad.two h2pos
  have hb2 : Dyad.Eqv (bumpPos.fwd Dyad.two) ⟨5, 1⟩ :=
    Dyad.eqv_trans (bumpPos_on_3half_to_2 (by unfold Dyad.Lt Dyad.two; decide) (Dyad.le_refl _))
      (by unfold Dyad.Eqv Dyad.add Dyad.two; decide)
  have h2lt : Dyad.Lt Dyad.two ⟨5, 1⟩ := by unfold Dyad.Lt Dyad.two; decide
  have hC : Dyad.Eqv ((DyadHomeo.conj w.inv w.fwd bumpPos).fwd y) (w.fwd.fwd ⟨5, 1⟩) :=
    w.fwd.congr (Dyad.eqv_trans (bumpPos.congr (w.leftInv Dyad.two h2pos)) hb2)
  have hgt : Dyad.Lt y ((DyadHomeo.conj w.inv w.fwd bumpPos).fwd y) :=
    (Dyad.lt_congr (Dyad.eqv_refl y) (Dyad.eqv_symm hC)).mp (w.monoLt h2pos h2lt)
  have hgt_neg : Dyad.Lt y (bumpNeg.fwd y) :=
    (Dyad.lt_congr (Dyad.eqv_refl y) (hConj y hypos)).mp hgt
  exact Dyad.not_le_of_lt hgt_neg (bumpNeg_le_id y)

-- =============================================================================
-- Pillar 1(b): Nested Depth-`d` Comb Hierarchy (`NestedComb`, `TinyChurchBF`-Style!)
-- =============================================================================

/-- One nesting layer `(expK, gap)`: places `2^expK` copies of the inner comb, each separated
    by an inter-comb dead-zone gap of width `gap` (genuinely non-flat Cantor-like multi-scale comb
    whenever `gap > 0`!). -/
structure NestedLayer where
  expK : Nat
  gap  : Nat
  deriving DecidableEq, Repr

/-- Total slot-band width of a depth-`d` nested comb hierarchy (`outer :: inner`). -/
def nestedWidth (δ : Nat) : List NestedLayer → Nat
  | [] => δ
  | L :: rest => (nestedWidth δ rest + L.gap) * 2 ^ L.expK

/-- Exact Thompson-`F` homeomorphism of a depth-`d` nested comb hierarchy (`TinyChurchBF`-style!). -/
def nestedSlotComb (B0 : DyadHomeo) (δ : Nat) : List NestedLayer → DyadHomeo
  | [] => B0
  | L :: rest => slotCombHomeo (nestedSlotComb B0 δ rest) (nestedWidth δ rest + L.gap) L.expK

/-- Exact leaf-band offset for a depth-`d` multi-index path `idxs = [r_0, ..., r_{d-1}]`. -/
def nestedOffset (δ : Nat) : List NestedLayer → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | L :: rest, r :: rs => r * (nestedWidth δ rest + L.gap) + nestedOffset δ rest rs

/-- Validity predicate for a depth-`d` multi-index path `idxs`. -/
def ValidNestedPath : List NestedLayer → List Nat → Prop
  | [], [] => True
  | L :: rest, r :: rs => r < 2 ^ L.expK ∧ ValidNestedPath rest rs
  | _, _ => False

theorem nestedOffset_bound (δ : Nat) :
    ∀ (levels : List NestedLayer) (idxs : List Nat),
      ValidNestedPath levels idxs →
      nestedOffset δ levels idxs + δ ≤ nestedWidth δ levels := by
  intro levels
  induction levels with
  | nil =>
    intro idxs h; cases idxs with
    | nil => simp [nestedOffset, nestedWidth]
    | cons _ _ => exact False.elim h
  | cons L rest ih =>
    intro idxs h; cases idxs with
    | nil => exact False.elim h
    | cons r rs =>
      rcases h with ⟨hr, hrs⟩
      have hih := ih rs hrs
      change r * (nestedWidth δ rest + L.gap) + nestedOffset δ rest rs + δ ≤ (nestedWidth δ rest + L.gap) * 2 ^ L.expK
      have h1 : (r + 1) * (nestedWidth δ rest + L.gap) ≤ 2 ^ L.expK * (nestedWidth δ rest + L.gap) :=
        Nat.mul_le_mul_right _ hr
      rw [Nat.succ_mul] at h1
      rw [Nat.mul_comm (2 ^ L.expK)] at h1
      omega

/-- **PILLAR 1B HEADLINE THEOREM (`theorem_nestedComb_exact_projection`)**:
    For ANY base bump `B0` supported in `(1, 1 + δ]` and ANY depth-`d` nesting schedule
    `levels : List NestedLayer` (with arbitrary inter-comb gaps `L.gap ≥ 0`):
    1. `nestedSlotComb B0 δ levels` is `SupportedInSlotBand (nestedWidth δ levels)`;
    2. **Exact `O(d)` Leaf Projection**: For ANY valid depth-`d` path `idxs` and ANY `x` in leaf band
       `(1 + off, 1 + off + δ]` (`off = nestedOffset δ levels idxs`),
       `(nestedSlotComb B0 δ levels)(x) ≈ B0(x - off) + off`!
    3. **Exact Inter-Comb Dead-Zone Identity**: At ANY outer layer `L :: rest` and index `r < 2^L.expK`,
       on the dead-zone gap `(1 + r*(w + gap) + w, 1 + (r+1)*(w + gap)]`, the nested comb acts as
       strict `id` (`f(x) ≈ x`)! -/
theorem theorem_nestedComb_exact_projection (B0 : DyadHomeo) (δ : Nat) (hB0 : SupportedInSlotBand δ B0) :
    ∀ (levels : List NestedLayer),
      SupportedInSlotBand (nestedWidth δ levels) (nestedSlotComb B0 δ levels) ∧
      (∀ (idxs : List Nat) (x : Dyad), ValidNestedPath levels idxs →
        let off := nestedOffset δ levels idxs
        Dyad.Lt (Dyad.ofNat (1 + off)) x → Dyad.Le x (Dyad.ofNat (1 + off + δ)) →
        Dyad.Eqv ((nestedSlotComb B0 δ levels).fwd x)
                 (Dyad.add (B0.fwd (Dyad.sub x (Dyad.ofNat off))) (Dyad.ofNat off))) ∧
      (match levels with
       | [] => True
       | L :: rest =>
         let w := nestedWidth δ rest
         let s := w + L.gap
         ∀ (r : Nat) (x : Dyad), r < 2 ^ L.expK →
           Dyad.Lt (Dyad.ofNat (1 + r * s + w)) x → Dyad.Le x (Dyad.ofNat (1 + (r + 1) * s)) →
           Dyad.Eqv ((nestedSlotComb B0 δ (L :: rest)).fwd x) x) := by
  intro levels
  induction levels with
  | nil =>
    refine ⟨hB0, ?_, trivial⟩
    intro idxs x hv; dsimp only; intro _ _
    cases idxs with
    | cons _ _ => exact False.elim hv
    | nil =>
      dsimp only [nestedOffset, nestedSlotComb]
      exact Dyad.eqv_trans (B0.congr (Dyad.eqv_symm (Dyad.sub_zero x))) (Dyad.eqv_symm (Dyad.add_zero _))
  | cons L rest ih =>
    rcases ih with ⟨hSuppR, hEvalR, _⟩
    let w := nestedWidth δ rest
    let s := w + L.gap
    have hPad : SupportedInSlotBand s (nestedSlotComb B0 δ rest) :=
      supportedInSlotBand_weaken (by dsimp only [s]; omega) hSuppR
    have ⟨hCombSupp, hCombEval⟩ := slotCombHomeo_eval_eqv (nestedSlotComb B0 δ rest) s hPad L.expK
    refine ⟨hCombSupp, ?_, ?_⟩
    · intro idxs x hv; dsimp only; intro hlo hhi
      cases idxs with
      | nil => exact False.elim hv
      | cons r rs =>
        rcases hv with ⟨hr, hrs⟩
        change Dyad.Lt (Dyad.ofNat (1 + (r * s + nestedOffset δ rest rs))) x at hlo
        change Dyad.Le x (Dyad.ofNat (1 + (r * s + nestedOffset δ rest rs) + δ)) at hhi
        change Dyad.Eqv ((nestedSlotComb B0 δ (L :: rest)).fwd x)
                        (Dyad.add (B0.fwd (Dyad.sub x (Dyad.ofNat (r * s + nestedOffset δ rest rs))))
                                  (Dyad.ofNat (r * s + nestedOffset δ rest rs)))
        let offR := nestedOffset δ rest rs
        have hboundR : offR + δ ≤ w := nestedOffset_bound δ rest rs hrs
        have hlo_r : Dyad.Lt (Dyad.ofNat (1 + r * s)) x :=
          Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff _ _).mpr (by omega)) hlo
        have hhi_r : Dyad.Le x (Dyad.ofNat (1 + (r + 1) * s)) :=
          Dyad.le_trans hhi ((Dyad.ofNat_le_iff _ _).mpr (by rw [Nat.succ_mul]; dsimp only [s]; omega))
        have hOut1 := hCombEval r x hr hlo_r hhi_r
        let x' := Dyad.sub x (Dyad.ofNat (r * s))
        have hx'_lo : Dyad.Lt (Dyad.ofNat (1 + offR)) x' := by
          have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + offR)) (Dyad.ofNat (r * s)))
                             (Dyad.ofNat (1 + (r * s + offR))) := by
            have := Dyad.add_ofNat_ofNat (1 + offR) (r * s)
            rw [show 1 + offR + r * s = 1 + (r * s + offR) by omega] at this; exact this
          exact (Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat (1 + offR)) (b := x) (c := Dyad.ofNat (r * s))).mp
            ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hlo)
        have hx'_hi : Dyad.Le x' (Dyad.ofNat (1 + offR + δ)) := by
          have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + offR + δ)) (Dyad.ofNat (r * s)))
                             (Dyad.ofNat (1 + (r * s + offR) + δ)) := by
            have := Dyad.add_ofNat_ofNat (1 + offR + δ) (r * s)
            rw [show 1 + offR + δ + r * s = 1 + (r * s + offR) + δ by omega] at this; exact this
          exact (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat (1 + offR + δ)) (c := Dyad.ofNat (r * s))).mp
            ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm h1)).mp hhi)
        have hOut2 := hEvalR rs x' hrs hx'_lo hx'_hi
        have hSub : Dyad.Eqv (Dyad.sub x' (Dyad.ofNat offR)) (Dyad.sub x (Dyad.ofNat (r * s + offR))) :=
          Dyad.eqv_trans (Dyad.sub_sub_eq_sub_add x _ _)
            (Dyad.sub_congr (Dyad.eqv_refl x) (Dyad.add_ofNat_ofNat (r * s) offR))
        have hAdd : ∀ y, Dyad.Eqv (Dyad.add (Dyad.add y (Dyad.ofNat offR)) (Dyad.ofNat (r * s)))
                                  (Dyad.add y (Dyad.ofNat (r * s + offR))) := fun y =>
          Dyad.eqv_trans (Dyad.add_assoc y _ _)
            (Dyad.add_congr (Dyad.eqv_refl y) (by
              have := Dyad.add_ofNat_ofNat offR (r * s)
              rw [show offR + r * s = r * s + offR by omega] at this; exact this))
        exact Dyad.eqv_trans hOut1
          (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans hOut2 (Dyad.add_congr (B0.congr hSub) (Dyad.eqv_refl _)))
            (Dyad.eqv_refl _)) (hAdd _))
    · dsimp only
      intro r x hr hlo hhi
      have hlo_r : Dyad.Lt (Dyad.ofNat (1 + r * s)) x :=
        Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff _ _).mpr (by dsimp only [s, w]; omega)) hlo
      have hOut1 := hCombEval r x hr hlo_r hhi
      have hgt_w : Dyad.Lt (Dyad.ofNat (1 + w)) (Dyad.sub x (Dyad.ofNat (r * s))) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + w)) (Dyad.ofNat (r * s)))
                           (Dyad.ofNat (1 + r * s + w)) := by
          have := Dyad.add_ofNat_ofNat (1 + w) (r * s)
          rw [show 1 + w + r * s = 1 + r * s + w by omega] at this; exact this
        exact (Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat (1 + w)) (b := x) (c := Dyad.ofNat (r * s))).mp
          ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hlo)
      have hId := hSuppR.1 _ (Or.inr hgt_w)
      exact Dyad.eqv_trans hOut1 (Dyad.eqv_trans (Dyad.add_congr hId (Dyad.eqv_refl _)) (Dyad.add_sub_cancel x _))

-- =============================================================================
-- SECTION 3: PILLAR 2 — MULTI-REGIME PIECEWISE-AFFINE ORBIT AUTOMATON
--            (`OrbitAutomatonJump`, `O(m + log t)` / `O(m)` Stationary Fast-Path)
--            & DEPTH-2 `TinyChurch`-STYLE NESTED COMB ORBIT JUMP
-- =============================================================================

/-- One state of a finite deterministic piecewise-affine orbit automaton:
    applies exact affine germ `germ` on the normalized local frame, then transitions to `nextState`. -/
structure AutomatonState where
  germ      : AffineGerm
  nextState : Nat
  deriving DecidableEq, Repr

/-- Finite `m`-state deterministic cyclic / acyclic (lasso) affine-germ automaton `A`. -/
structure OrbitAutomaton where
  states : List AutomatonState
  deriving DecidableEq, Repr

namespace OrbitAutomaton

def Valid (A : OrbitAutomaton) : Prop :=
  0 < A.states.length ∧ ∀ st ∈ A.states, st.nextState < A.states.length

def stateAt (A : OrbitAutomaton) (q : Nat) : AutomatonState :=
  A.states.getD q ⟨AffineGerm.id, 0⟩

def next (A : OrbitAutomaton) (q : Nat) : Nat :=
  (A.stateAt q).nextState

theorem next_lt {A : OrbitAutomaton} (hA : A.Valid) {q : Nat} (hq : q < A.states.length) :
    A.next q < A.states.length := by
  unfold next stateAt
  have hget : A.states.getD q ⟨AffineGerm.id, 0⟩ = A.states[q] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; rfl
  rw [hget]
  exact hA.2 A.states[q] (List.getElem_mem hq)

/-- State reached after `t` transitions from `q0`. -/
def stepState (A : OrbitAutomaton) (q0 : Nat) : Nat → Nat
  | 0 => q0
  | t + 1 => A.next (stepState A q0 t)

theorem stepState_lt {A : OrbitAutomaton} (hA : A.Valid) {q0 : Nat} (hq : q0 < A.states.length) :
    ∀ t, A.stepState q0 t < A.states.length := by
  intro t
  induction t with
  | zero => exact hq
  | succ m ih => exact next_lt hA ih

theorem stepState_add (A : OrbitAutomaton) (q0 a b : Nat) :
    A.stepState q0 (a + b) = A.stepState (A.stepState q0 a) b := by
  induction b with
  | zero => rfl
  | succ m ih =>
    change A.next (A.stepState q0 (a + m)) = A.next (A.stepState (A.stepState q0 a) m)
    rw [ih]

theorem stepState_mul_cycle (A : OrbitAutomaton) (qCyc lam : Nat)
    (hCyc : A.stepState qCyc lam = qCyc) :
    ∀ q, A.stepState qCyc (q * lam) = qCyc := by
  intro q
  induction q with
  | zero => simp [stepState]
  | succ m ih =>
    rw [Nat.succ_mul, stepState_add, ih, hCyc]

/-- Literal step-by-step evaluation of `t` transitions of automaton `A` starting at `(q0, u)`. -/
def evalLiteral (A : OrbitAutomaton) (q0 : Nat) : Nat → Dyad → Dyad
  | 0, u => u
  | t + 1, u => (A.stateAt (A.stepState q0 t)).germ.apply (evalLiteral A q0 t u)

/-- Exact composed `2×2` affine germ over `t` consecutive automaton transitions (`O(t)`). -/
def composeRun (A : OrbitAutomaton) (q0 : Nat) : Nat → AffineGerm
  | 0 => AffineGerm.id
  | t + 1 => AffineGerm.comp (composeRun A q0 t) (A.stateAt (A.stepState q0 t)).germ

theorem composeRun_apply_eqv (A : OrbitAutomaton) (q0 : Nat) :
    ∀ (t : Nat) (u : Dyad), Dyad.Eqv ((A.composeRun q0 t).apply u) (A.evalLiteral q0 t u) := by
  intro t
  induction t with
  | zero => intro u; exact AffineGerm.apply_id u
  | succ m ih =>
    intro u
    unfold composeRun evalLiteral
    exact Dyad.eqv_trans (AffineGerm.comp_apply_eqv _ _ u) ((A.stateAt (A.stepState q0 m)).germ.apply_congr (ih u))

theorem composeRun_add_apply_eqv (A : OrbitAutomaton) (q0 a b : Nat) (u : Dyad) :
    Dyad.Eqv ((A.composeRun q0 (a + b)).apply u)
             ((A.composeRun (A.stepState q0 a) b).apply ((A.composeRun q0 a).apply u)) := by
  induction b with
  | zero => exact Dyad.eqv_symm (AffineGerm.apply_id _)
  | succ m ih =>
    have hL : Dyad.Eqv ((A.composeRun q0 (a + (m + 1))).apply u)
                       ((A.stateAt (A.stepState q0 (a + m))).germ.apply ((A.composeRun q0 (a + m)).apply u)) :=
      AffineGerm.comp_apply_eqv (A.composeRun q0 (a + m)) (A.stateAt (A.stepState q0 (a + m))).germ u
    have hR := AffineGerm.comp_apply_eqv (A.composeRun (A.stepState q0 a) m)
      (A.stateAt (A.stepState (A.stepState q0 a) m)).germ ((A.composeRun q0 a).apply u)
    rw [stepState_add] at hL
    exact Dyad.eqv_trans hL (Dyad.eqv_trans ((A.stateAt _).germ.apply_congr ih) (Dyad.eqv_symm hR))

theorem composeRun_mul_cycle_eqv (A : OrbitAutomaton) (qCyc lam : Nat)
    (hCyc : A.stepState qCyc lam = qCyc) :
    ∀ (q : Nat) (u : Dyad),
      Dyad.Eqv ((A.composeRun qCyc (q * lam)).apply u)
               ((AffineGerm.iter (A.composeRun qCyc lam) q).apply u) := by
  intro q
  induction q with
  | zero => intro u; simp [composeRun, AffineGerm.iter]; exact Dyad.eqv_refl _
  | succ m ih =>
    intro u
    rw [Nat.succ_mul]
    have h1 := composeRun_add_apply_eqv A qCyc (m * lam) lam u
    rw [stepState_mul_cycle A qCyc lam hCyc m] at h1
    have h2 := Dyad.eqv_trans h1 ((A.composeRun qCyc lam).apply_congr (ih u))
    exact Dyad.eqv_trans h2 (Dyad.eqv_symm (AffineGerm.comp_apply_eqv _ _ u))

-- =============================================================================
-- 100% Constructive Choice-Free Lasso Decomposition (`findLasso` & `findLasso_spec`)
-- =============================================================================

/-- Constructive linear search for `x` in `l`, returning its 0-based index from head. -/
def indexOfNat (x : Nat) : List Nat → Option Nat
  | [] => none
  | hd :: tl => if hd = x then some 0 else (indexOfNat x tl).map (· + 1)

theorem indexOfNat_some {x : Nat} :
    ∀ {l : List Nat} {d : Nat}, indexOfNat x l = some d → d < l.length ∧ l.getD d 0 = x := by
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    intro d h; unfold indexOfNat at h
    by_cases hhd : hd = x
    · simp only [hhd, ite_true, Option.some.injEq] at h; subst h
      exact ⟨Nat.zero_lt_succ _, by simp [hhd]⟩
    · simp only [hhd, ite_false] at h
      cases htl : indexOfNat x tl with
      | none => rw [htl] at h; cases h
      | some d' =>
        rw [htl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have ⟨hlt, hget⟩ := ih htl
        exact ⟨Nat.succ_lt_succ hlt, by simpa using hget⟩

theorem indexOfNat_none {x : Nat} :
    ∀ {l : List Nat}, indexOfNat x l = none → x ∉ l := by
  intro l
  induction l with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    intro h hm; unfold indexOfNat at h
    by_cases hhd : hd = x
    · simp only [hhd, ite_true] at h; cases h
    · simp only [hhd, ite_false] at h
      have htl : indexOfNat x tl = none := by
        cases h1 : indexOfNat x tl with
        | none => rfl
        | some d' => rw [h1] at h; cases h
      cases hm with
      | head => exact hhd rfl
      | tail _ hmem => exact ih htl hmem

/-- Constructive pairwise-distinctness predicate on `List Nat`. -/
def ListNodup : List Nat → Prop
  | [] => True
  | hd :: tl => hd ∉ tl ∧ ListNodup tl

/-- Constructive lasso walker: tracks `seen = [step(idx-1), ..., step(0)]` and stops on first repeat. -/
def findLassoAux (A : OrbitAutomaton) : Nat → Nat → Nat → List Nat → Nat × Nat
  | 0, idx, _, _ => (0, idx)
  | fuel + 1, idx, curr, seen =>
    match indexOfNat curr seen with
    | some d => (idx - 1 - d, d + 1)
    | none => findLassoAux A fuel (idx + 1) (A.next curr) (curr :: seen)

/-- Constructive `O(m)` lasso detector returning `(prefixLen μ, cycleLen λ)`. -/
def findLasso (A : OrbitAutomaton) (q0 : Nat) : Nat × Nat :=
  findLassoAux A (A.states.length + 1) 0 q0 []

theorem listNodup_length_le_of_lt :
    ∀ (m : Nat) (l : List Nat), ListNodup l → (∀ x ∈ l, x < m) → l.length ≤ m := by
  intro m
  induction m with
  | zero =>
    intro l _ hlt
    cases l with
    | nil => exact Nat.le_refl 0
    | cons hd _ => exact False.elim (Nat.not_lt_zero _ (hlt hd (List.Mem.head _)))
  | succ m' ih =>
    intro l hnd hlt
    cases l with
    | nil => exact Nat.zero_le _
    | cons hd tl =>
      rcases hnd with ⟨hnot, hnd_tl⟩
      let shrink (x : Nat) : Nat := if x < hd then x else x - 1
      have hsh_inj : ∀ a b, a ≠ hd → b ≠ hd → shrink a = shrink b → a = b := by
        intro a b ha hb heq; dsimp only [shrink] at heq
        by_cases h1 : a < hd <;> by_cases h2 : b < hd <;> simp [h1, h2] at heq <;> omega
      have hnd_map : ∀ xs : List Nat, ListNodup xs → (∀ x ∈ xs, x ≠ hd) → ListNodup (xs.map shrink) := by
        intro xs
        induction xs with
        | nil => intro _ _; trivial
        | cons a as ihas =>
          intro ⟨hnot_a, hnd_a⟩ hne_a
          refine ⟨?_, ihas hnd_a (fun x hx => hne_a x (List.Mem.tail a hx))⟩
          intro hmem
          have ⟨b, hb, heq⟩ := List.mem_map.mp hmem
          have hab := hsh_inj b a (hne_a b (List.Mem.tail a hb)) (hne_a a (List.Mem.head as)) heq
          subst hab; exact hnot_a hb
      have htl_ne : ∀ x ∈ tl, x ≠ hd := fun x hx heq => hnot (heq ▸ hx)
      have htl_lt : ∀ y ∈ tl.map shrink, y < m' := by
        intro y hy
        have ⟨x, hx, heq⟩ := List.mem_map.mp hy
        have hx_lt := hlt x (List.Mem.tail hd hx)
        have hx_ne := htl_ne x hx
        have hhd_lt := hlt hd (List.Mem.head tl)
        rw [← heq]; dsimp only [shrink]
        by_cases h1 : x < hd <;> simp [h1] <;> omega
      have h1 := ih (tl.map shrink) (hnd_map tl hnd_tl htl_ne) htl_lt
      rw [List.length_map] at h1
      simp only [List.length_cons]; omega

theorem findLassoAux_spec (A : OrbitAutomaton) (hA : A.Valid) (q0 : Nat) (hq0 : q0 < A.states.length) :
    ∀ (fuel idx : Nat) (seen : List Nat),
      seen.length = idx →
      idx + fuel = A.states.length + 1 →
      ListNodup seen →
      (∀ d, d < idx → seen.getD d 0 = A.stepState q0 (idx - 1 - d)) →
      let (mu, lam) := findLassoAux A fuel idx (A.stepState q0 idx) seen
      1 ≤ lam ∧ mu + lam ≤ A.states.length ∧ A.stepState (A.stepState q0 mu) lam = A.stepState q0 mu := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx seen hlen hsum hnd hseen
    have hlt_all : ∀ x ∈ seen, x < A.states.length := by
      intro x hx
      have ⟨d, hd, hget⟩ := List.mem_iff_getElem.mp hx
      have hgd : seen.getD d 0 = x := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]; exact hget
      rw [← hgd, hseen d (by omega)]
      exact stepState_lt hA hq0 _
    have hle := listNodup_length_le_of_lt A.states.length seen hnd hlt_all
    omega
  | succ f ih =>
    intro idx seen hlen hsum hnd hseen
    unfold findLassoAux
    cases hidx : indexOfNat (A.stepState q0 idx) seen with
    | some d =>
      dsimp only
      have ⟨hd_lt, hd_eq⟩ := indexOfNat_some hidx
      have hget := hseen d (by omega)
      rw [hget] at hd_eq
      have hadd : idx - 1 - d + (d + 1) = idx := by omega
      refine ⟨by omega, by omega, ?_⟩
      rw [← stepState_add, hadd, hd_eq]
    | none =>
      have hnot := indexOfNat_none hidx
      have hnext : A.next (A.stepState q0 idx) = A.stepState q0 (idx + 1) := rfl
      rw [hnext]
      apply ih (idx + 1) (A.stepState q0 idx :: seen) (by simp [hlen]) (by omega) ⟨hnot, hnd⟩
      intro d hd
      cases d with
      | zero => simp
      | succ d' =>
        simp only [List.getD_cons_succ]
        have hrew : idx + 1 - 1 - (d' + 1) = idx - 1 - d' := by omega
        rw [hrew]; exact hseen d' (by omega)

/-- **CONSTRUCTIVE LASSO THEOREM (`findLasso_spec`)**:
    For ANY valid `m`-state deterministic automaton `A` and ANY start state `q0 < m`,
    `findLasso A q0 = (μ, λ)` finds the exact acyclic prefix `μ` and cycle period `λ ≥ 1`
    with `μ + λ ≤ m` and `stepState A (stepState A q0 μ) λ = stepState A q0 μ`! -/
theorem findLasso_spec (A : OrbitAutomaton) (hA : A.Valid) (q0 : Nat) (hq0 : q0 < A.states.length) :
    let (mu, lam) := findLasso A q0
    1 ≤ lam ∧ mu + lam ≤ A.states.length ∧
    A.stepState (A.stepState q0 mu) lam = A.stepState q0 mu :=
  findLassoAux_spec A hA q0 hq0 (A.states.length + 1) 0 [] rfl (by omega) trivial
    (fun _ hd => False.elim (Nat.not_lt_zero _ hd))

/-- **EXECUTABLE `O(m + log t)` MULTI-REGIME AUTOMATON JUMP (`automatonJumpGerm`)**:
    Decomposes `A` from `q0` into acyclic prefix `μ` + cycle `λ` (`O(m)`), composes the cycle
    monodromy `gCyc` (`O(m)`), raises `gCyc^q` via `AffineGerm.powFast` (`O(1)` when stationary
    `gCyc.slope = 0`, `O(log t)` binary exponentiation otherwise!), and appends the tail `rem < λ`! -/
def automatonJumpGerm (A : OrbitAutomaton) (q0 t bits : Nat) : AffineGerm :=
  let (mu, lam) := findLasso A q0
  if t ≤ mu then
    A.composeRun q0 t
  else
    let gPref := A.composeRun q0 mu
    let qCyc := A.stepState q0 mu
    let gCyc := A.composeRun qCyc lam
    let tRem := t - mu
    let q := tRem / lam
    let rem := tRem % lam
    let gPow := AffineGerm.powFast bits gCyc q
    let gTail := A.composeRun qCyc rem
    AffineGerm.comp (AffineGerm.comp gPref gPow) gTail

/-- **EXACT AUTOMATON JUMP SOUNDNESS (`automatonJumpGerm_sound`)**:
    For ANY valid `m`-state automaton `A`, ANY start state `q0 < m`, ANY `t < 2 ^ bits`, and ANY `u`:
    `automatonJumpGerm A q0 t bits` matches literal `t`-step automaton evaluation `evalLiteral A q0 t u`! -/
theorem automatonJumpGerm_sound (A : OrbitAutomaton) (hA : A.Valid) (q0 t bits : Nat)
    (hq0 : q0 < A.states.length) (ht : t < 2 ^ bits) (u : Dyad) :
    Dyad.Eqv ((automatonJumpGerm A q0 t bits).apply u) (A.evalLiteral q0 t u) := by
  have hL := findLasso_spec A hA q0 hq0
  unfold automatonJumpGerm
  generalize hfl : findLasso A q0 = fl at hL ⊢
  rcases fl with ⟨mu, lam⟩
  rcases hL with ⟨hlam, _, hCyc⟩
  dsimp only
  by_cases htm : t ≤ mu
  · simp only [htm, ite_true]; exact composeRun_apply_eqv A q0 t u
  · simp only [htm, ite_false]
    let qCyc := A.stepState q0 mu
    let gPref := A.composeRun q0 mu
    let gCyc := A.composeRun qCyc lam
    let tRem := t - mu
    let q := tRem / lam
    let rem := tRem % lam
    have hq_lt : q < 2 ^ bits := by
      have hq_le : q ≤ tRem := Nat.div_le_self tRem lam
      omega
    have ht_split : mu + (q * lam + rem) = t := by
      have hdm := Nat.div_add_mod tRem lam
      dsimp only [tRem, q, rem] at hdm ⊢
      rw [Nat.mul_comm] at hdm; omega
    have h1 := AffineGerm.comp_apply_eqv (AffineGerm.comp gPref (AffineGerm.powFast bits gCyc q)) (A.composeRun qCyc rem) u
    have h2 := AffineGerm.comp_apply_eqv gPref (AffineGerm.powFast bits gCyc q) u
    have h3 := AffineGerm.powFast_sound bits gCyc q (gPref.apply u) hq_lt
    have h4 := Dyad.eqv_symm (composeRun_mul_cycle_eqv A qCyc lam hCyc q (gPref.apply u))
    have hMid := Dyad.eqv_trans h2 (Dyad.eqv_trans h3 h4)
    have hTail := Dyad.eqv_trans h1 ((A.composeRun qCyc rem).apply_congr hMid)
    have hJoin1 : Dyad.Eqv ((A.composeRun qCyc rem).apply ((A.composeRun qCyc (q * lam)).apply (gPref.apply u)))
                           ((A.composeRun qCyc (q * lam + rem)).apply (gPref.apply u)) := by
      have ha := composeRun_add_apply_eqv A qCyc (q * lam) rem (gPref.apply u)
      rw [stepState_mul_cycle A qCyc lam hCyc q] at ha
      exact Dyad.eqv_symm ha
    have hJoin2 : Dyad.Eqv ((A.composeRun qCyc (q * lam + rem)).apply (gPref.apply u))
                           ((A.composeRun q0 (mu + (q * lam + rem))).apply u) :=
      Dyad.eqv_symm (composeRun_add_apply_eqv A q0 mu (q * lam + rem) u)
    have hAll := Dyad.eqv_trans hTail (Dyad.eqv_trans hJoin1 hJoin2)
    rw [ht_split] at hAll
    exact Dyad.eqv_trans hAll (composeRun_apply_eqv A q0 t u)

end OrbitAutomaton

/-- Exact `O(m + log t)` symbolic slot-comb automaton jump for `(multiSlotCombHomeo Bs δ k ; x_0^δ)^t`. -/
def multiSlotCombOrbitJump (A : OrbitAutomaton) (q0 δ r t bits : Nat) (u : Dyad) : Dyad :=
  Dyad.addAlign ((OrbitAutomaton.automatonJumpGerm A q0 t bits).applyAlign u) (Dyad.ofNat ((r + t) * δ))

/-- Exact `O(m + log t)` symbolic zero-ray comb automaton jump for `(multiZeroCombHomeo Bs δ k ; X_0^δ)^t`. -/
def multiZeroCombOrbitJump (A : OrbitAutomaton) (q0 δ r t bits : Nat) (u : Dyad) : Dyad :=
  Dyad.scale2Align ((OrbitAutomaton.automatonJumpGerm A q0 t bits).applyAlign u) (-(((r + t) * δ : Nat) : Int))

/-- **PILLAR 2A (`multiSlotCombOrbitJump_sound`)**:
    100% exact soundness of `multiSlotCombOrbitJump` against literal `t`-fold Thompson-`F` iteration
    `(multiSlotCombHomeo Bs δ k ; x_0^δ)^t` for ANY heterogeneous `m`-phase comb and ANY valid
    finite affine-germ automaton `A` (cyclic or acyclic/lasso, contracting, expanding, or alternating!). -/
theorem multiSlotCombOrbitJump_sound
    (Bs : List DyadHomeo) (δ k : Nat) (hBsPos : 0 < Bs.length) (hBs : ∀ B ∈ Bs, SupportedInSlotBand δ B)
    (A : OrbitAutomaton) (hA : A.Valid) (q0 : Nat) (hq0 : q0 < A.states.length)
    (r t bits : Nat) (u : Dyad)
    (hrt : r + t ≤ Bs.length * 2 ^ k) (hbits : t < 2 ^ bits)
    (hOrbit : ∀ j, j < t →
      let uj := A.evalLiteral q0 j u
      Dyad.Lt Dyad.one uj ∧ Dyad.Le uj (Dyad.ofNat (1 + δ)) ∧
      Dyad.Eqv ((Bs.getD ((r + j) % Bs.length) DyadHomeo.id).fwd uj)
               ((A.stateAt (A.stepState q0 j)).germ.apply uj)) :
    let F0 := DyadHomeo.comp (multiSlotCombHomeo Bs δ k) (DyadHomeo.iterPow DyadHomeo.genx δ)
    Dyad.Eqv ((DyadHomeo.iterPow F0 t).fwd (Dyad.add u (Dyad.ofNat (r * δ))))
             (multiSlotCombOrbitJump A q0 δ r t bits u) := by
  dsimp only
  let F0 := DyadHomeo.comp (multiSlotCombHomeo Bs δ k) (DyadHomeo.iterPow DyadHomeo.genx δ)
  have hLit : ∀ n, n ≤ t →
      Dyad.Eqv ((DyadHomeo.iterPow F0 n).fwd (Dyad.add u (Dyad.ofNat (r * δ))))
               (Dyad.add (A.evalLiteral q0 n u) (Dyad.ofNat ((r + n) * δ))) := by
    intro n
    induction n with
    | zero => intro _; simp [DyadHomeo.iterPow, DyadHomeo.id, OrbitAutomaton.evalLiteral]; exact Dyad.eqv_refl _
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hstep := hOrbit m (by omega)
      let um := A.evalLiteral q0 m u
      have hlo : Dyad.Lt (Dyad.ofNat (1 + (r + m) * δ)) (Dyad.add um (Dyad.ofNat ((r + m) * δ))) := by
        have h1 : Dyad.Eqv (Dyad.add Dyad.one (Dyad.ofNat ((r + m) * δ))) (Dyad.ofNat (1 + (r + m) * δ)) :=
          Dyad.add_ofNat_ofNat 1 ((r + m) * δ)
        exact (Dyad.lt_congr h1 (Dyad.eqv_refl _)).mp
          ((Dyad.lt_add_iff_sub_lt (a := Dyad.one) (b := Dyad.add um (Dyad.ofNat ((r + m) * δ)))
            (c := Dyad.ofNat ((r + m) * δ))).mpr
            ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hstep.1))
      have hhi : Dyad.Le (Dyad.add um (Dyad.ofNat ((r + m) * δ))) (Dyad.ofNat (1 + (r + m + 1) * δ)) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + δ)) (Dyad.ofNat ((r + m) * δ)))
                           (Dyad.ofNat (1 + (r + m + 1) * δ)) := by
          have := Dyad.add_ofNat_ofNat (1 + δ) ((r + m) * δ)
          rw [show 1 + δ + (r + m) * δ = 1 + (r + m + 1) * δ by rw [Nat.succ_mul]; omega] at this; exact this
        exact Dyad.le_trans
          ((Dyad.add_le_iff_le_sub (a := Dyad.add (Dyad.ofNat (1 + δ)) (Dyad.ofNat ((r + m) * δ)))
            (b := um) (c := Dyad.ofNat ((r + m) * δ))).mpr
            ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hstep.2.1))
          (Dyad.le_of_eqv h1)
      have hProj := (theorem_multiComb_exact_projection.1 Bs δ k hBsPos hBs).2 (r + m)
        (Dyad.add um (Dyad.ofNat ((r + m) * δ))) (by omega) hlo hhi
      have hB_eq : Dyad.Eqv ((multiSlotCombHomeo Bs δ k).fwd (Dyad.add um (Dyad.ofNat ((r + m) * δ))))
                            (Dyad.add (A.evalLiteral q0 (m + 1) u) (Dyad.ofNat ((r + m) * δ))) :=
        Dyad.eqv_trans hProj (Dyad.add_congr (Dyad.eqv_trans
          ((Bs.getD ((r + m) % Bs.length) DyadHomeo.id).congr (Dyad.sub_add_cancel um _)) hstep.2.2) (Dyad.eqv_refl _))
      have hBmem : Bs.getD ((r + m) % Bs.length) DyadHomeo.id ∈ Bs := by
        have hlt := Nat.mod_lt (r + m) hBsPos
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      have hgt1_next : Dyad.Lt Dyad.one (A.evalLiteral q0 (m + 1) u) :=
        (Dyad.lt_congr (Dyad.eqv_refl _) hstep.2.2).mp ((hBs _ hBmem).2 um hstep.1 hstep.2.1).1
      have hgt1_y : Dyad.Lt Dyad.one ((multiSlotCombHomeo Bs δ k).fwd (Dyad.add um (Dyad.ofNat ((r + m) * δ)))) := by
        have h1 : Dyad.Lt Dyad.one (Dyad.add (A.evalLiteral q0 (m + 1) u) (Dyad.ofNat ((r + m) * δ))) := by
          have hle0 : Dyad.Le Dyad.one (Dyad.add Dyad.one (Dyad.ofNat ((r + m) * δ))) :=
            Dyad.le_trans ((Dyad.ofNat_le_iff 1 (1 + (r + m) * δ)).mpr (by omega))
              (Dyad.le_of_eqv (Dyad.eqv_symm (Dyad.add_ofNat_ofNat 1 _)))
          have hlt := (Dyad.lt_add_iff_sub_lt (a := Dyad.one)
            (b := Dyad.add (A.evalLiteral q0 (m + 1) u) (Dyad.ofNat ((r + m) * δ)))
            (c := Dyad.ofNat ((r + m) * δ))).mpr
            ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hgt1_next)
          exact Dyad.lt_of_le_of_lt hle0 hlt
        exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hB_eq)).mp h1
      have hStep := Dyad.eqv_trans (F0.congr hih)
        (Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one δ _ hgt1_y) (Dyad.add_congr hB_eq (Dyad.eqv_refl _)))
      have hAssoc := Dyad.eqv_trans hStep (Dyad.add_assoc _ (Dyad.ofNat ((r + m) * δ)) (Dyad.ofNat δ))
      have hSum : Dyad.Eqv (Dyad.add (Dyad.ofNat ((r + m) * δ)) (Dyad.ofNat δ))
                           (Dyad.ofNat ((r + (m + 1)) * δ)) := by
        have := Dyad.add_ofNat_ofNat ((r + m) * δ) δ
        rw [show (r + m) * δ + δ = (r + (m + 1)) * δ by rw [show r + (m + 1) = (r + m) + 1 by omega, Nat.succ_mul]] at this
        exact this
      exact Dyad.eqv_trans hAssoc (Dyad.add_congr (Dyad.eqv_refl _) hSum)
  have hMain := hLit t (Nat.le_refl t)
  have hJump := OrbitAutomaton.automatonJumpGerm_sound A hA q0 t bits hq0 hbits u
  have hAlign : Dyad.Eqv (multiSlotCombOrbitJump A q0 δ r t bits u)
                         (Dyad.add ((OrbitAutomaton.automatonJumpGerm A q0 t bits).apply u) (Dyad.ofNat ((r + t) * δ))) :=
    Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (AffineGerm.applyAlign_eqv_apply _ u) (Dyad.eqv_refl _))
  exact Dyad.eqv_trans hMain (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_symm hJump) (Dyad.eqv_refl _)) (Dyad.eqv_symm hAlign))

/-- **PILLAR 2B (`multiZeroCombOrbitJump_sound`)**:
    Dual 100% exact soundness of `multiZeroCombOrbitJump` against literal `t`-fold Thompson-`F`
    iteration `(multiZeroCombHomeo Bs δ k ; X_0^δ)^t`! -/
theorem multiZeroCombOrbitJump_sound
    (Bs : List DyadHomeo) (δ k : Nat) (hBsPos : 0 < Bs.length) (hBs : ∀ B ∈ Bs, SupportedInZeroBand δ B)
    (A : OrbitAutomaton) (hA : A.Valid) (q0 : Nat) (hq0 : q0 < A.states.length)
    (r t bits : Nat) (u : Dyad)
    (hrt : r + t ≤ Bs.length * 2 ^ k) (hbits : t < 2 ^ bits)
    (hOrbit : ∀ j, j < t →
      let uj := A.evalLiteral q0 j u
      Dyad.Lt (Dyad.invPow2 δ) uj ∧ Dyad.Le uj Dyad.one ∧
      Dyad.Eqv ((Bs.getD ((r + j) % Bs.length) DyadHomeo.id).fwd uj)
               ((A.stateAt (A.stepState q0 j)).germ.apply uj)) :
    let F0 := DyadHomeo.comp (multiZeroCombHomeo Bs δ k) (DyadHomeo.iterPow DyadHomeo.genX δ)
    Dyad.Eqv ((DyadHomeo.iterPow F0 t).fwd (Dyad.scale2 u (-((r * δ : Nat) : Int))))
             (multiZeroCombOrbitJump A q0 δ r t bits u) := by
  dsimp only
  let F0 := DyadHomeo.comp (multiZeroCombHomeo Bs δ k) (DyadHomeo.iterPow DyadHomeo.genX δ)
  have hscale_inv : ∀ a b : Nat, Dyad.Eqv (Dyad.scale2 (Dyad.invPow2 a) (-(b : Int))) (Dyad.invPow2 (a + b)) := by
    intro a b
    have h1 : Dyad.Eqv (Dyad.scale2 (Dyad.invPow2 (a + b)) (b : Int)) (Dyad.invPow2 a) := by
      unfold Dyad.Eqv Dyad.scale2 Dyad.invPow2; dsimp only; rw [Int.pow_add]; ac_rfl
    exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_congr (-(b : Int)) h1))
      (Dyad.scale2_scale2_neg (Dyad.invPow2 (a + b)) (b : Int))
  have hLit : ∀ n, n ≤ t →
      Dyad.Eqv ((DyadHomeo.iterPow F0 n).fwd (Dyad.scale2 u (-((r * δ : Nat) : Int))))
               (Dyad.scale2 (A.evalLiteral q0 n u) (-(((r + n) * δ : Nat) : Int))) := by
    intro n
    induction n with
    | zero => intro _; simp [DyadHomeo.iterPow, DyadHomeo.id, OrbitAutomaton.evalLiteral]; exact Dyad.eqv_refl _
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hstep := hOrbit m (by omega)
      let um := A.evalLiteral q0 m u
      have hlo : Dyad.Lt (Dyad.invPow2 ((r + m + 1) * δ)) (Dyad.scale2 um (-(((r + m) * δ : Nat) : Int))) := by
        have h1 := (Dyad.scale2_lt_iff (-(((r + m) * δ : Nat) : Int))).mpr hstep.1
        have h2 := hscale_inv δ ((r + m) * δ)
        rw [show δ + (r + m) * δ = (r + m + 1) * δ by rw [Nat.succ_mul]; omega] at h2
        exact (Dyad.lt_congr h2 (Dyad.eqv_refl _)).mp h1
      have hhi : Dyad.Le (Dyad.scale2 um (-(((r + m) * δ : Nat) : Int))) (Dyad.invPow2 ((r + m) * δ)) :=
        Dyad.le_trans ((Dyad.scale2_le_iff (-(((r + m) * δ : Nat) : Int))).mpr hstep.2.1)
          (Dyad.le_of_eqv (Dyad.scale2_one_neg ((r + m) * δ)))
      have hProj := (theorem_multiComb_exact_projection.2 Bs δ k hBsPos hBs).2 (r + m) _ (by omega) hlo hhi
      have hScCancel : Dyad.Eqv (Dyad.scale2 (Dyad.scale2 um (-(((r + m) * δ : Nat) : Int))) (((r + m) * δ : Nat) : Int)) um := by
        have := Dyad.scale2_scale2 um (-(((r + m) * δ : Nat) : Int)) (((r + m) * δ : Nat) : Int)
        have hz : -(((r + m) * δ : Nat) : Int) + (((r + m) * δ : Nat) : Int) = 0 := by omega
        rw [hz] at this; exact Dyad.eqv_trans this (Dyad.scale2_zero um)
      have hB_eq : Dyad.Eqv ((multiZeroCombHomeo Bs δ k).fwd (Dyad.scale2 um (-(((r + m) * δ : Nat) : Int))))
                            (Dyad.scale2 (A.evalLiteral q0 (m + 1) u) (-(((r + m) * δ : Nat) : Int))) :=
        Dyad.eqv_trans hProj (Dyad.scale2_congr _ (Dyad.eqv_trans
          ((Bs.getD ((r + m) % Bs.length) DyadHomeo.id).congr hScCancel) hstep.2.2))
      have hBmem : Bs.getD ((r + m) % Bs.length) DyadHomeo.id ∈ Bs := by
        have hlt := Nat.mod_lt (r + m) hBsPos
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      have hle1_next : Dyad.Le (A.evalLiteral q0 (m + 1) u) Dyad.one :=
        (Dyad.le_congr hstep.2.2 (Dyad.eqv_refl _)).mp ((hBs _ hBmem).2.2 um hstep.1 hstep.2.1).2
      have hle1_y : Dyad.Le ((multiZeroCombHomeo Bs δ k).fwd (Dyad.scale2 um (-(((r + m) * δ : Nat) : Int)))) Dyad.one :=
        (Dyad.le_congr (Dyad.eqv_symm hB_eq) (Dyad.eqv_refl _)).mp
          (Dyad.le_trans ((Dyad.scale2_le_iff _).mpr hle1_next)
            (Dyad.le_trans (Dyad.le_of_eqv (Dyad.scale2_one_neg _)) (Dyad.invPow2_le_one _)))
      have hStep := Dyad.eqv_trans (F0.congr hih)
        (Dyad.eqv_trans (DyadHomeo.iterPow_genX_le_one δ _ hle1_y) (Dyad.scale2_congr _ hB_eq))
      have hSc2 := Dyad.eqv_trans hStep (Dyad.scale2_scale2 (A.evalLiteral q0 (m + 1) u) (-(((r + m) * δ : Nat) : Int)) (-(δ : Int)))
      have hexp1 : -(((r + m) * δ : Nat) : Int) + -(δ : Int) = -(((r + (m + 1)) * δ : Nat) : Int) := by
        have : (r + m) * δ + δ = (r + (m + 1)) * δ := by rw [show r + (m + 1) = (r + m) + 1 by omega, Nat.succ_mul]
        omega
      rw [hexp1] at hSc2; exact hSc2
  have hMain := hLit t (Nat.le_refl t)
  have hJump := OrbitAutomaton.automatonJumpGerm_sound A hA q0 t bits hq0 hbits u
  have hAlign : Dyad.Eqv (multiZeroCombOrbitJump A q0 δ r t bits u)
                         (Dyad.scale2 ((OrbitAutomaton.automatonJumpGerm A q0 t bits).apply u) (-(((r + t) * δ : Nat) : Int))) :=
    Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_congr _ (AffineGerm.applyAlign_eqv_apply _ u))
  exact Dyad.eqv_trans hMain (Dyad.eqv_trans (Dyad.scale2_congr _ (Dyad.eqv_symm hJump)) (Dyad.eqv_symm hAlign))

/-- **PILLAR 2 HEADLINE THEOREM (`theorem_orbitAutomatonJump_sound`)**:
    Unifies 100% exact semantic soundness of the finite `m`-state multi-regime piecewise-affine
    orbit automaton (`OrbitAutomatonJump`, `O(m + log t)` binary-exponentiated `2×2` affine
    composition, `O(m)` on stationary cycles including alternating expand/contract cycles!)
    against literal `t`-fold Thompson-`F` iteration `iterPow F_0 t`! -/
theorem theorem_orbitAutomatonJump_sound :
    -- (1) Constructive lasso decomposition (`findLasso_spec`)
    (∀ (A : OrbitAutomaton) (q0 : Nat), A.Valid → q0 < A.states.length →
      let (mu, lam) := OrbitAutomaton.findLasso A q0
      1 ≤ lam ∧ mu + lam ≤ A.states.length ∧ A.stepState (A.stepState q0 mu) lam = A.stepState q0 mu) ∧
    -- (2) Abstract `O(m + log t)` affine-germ automaton soundness
    (∀ (A : OrbitAutomaton) (q0 t bits : Nat) (u : Dyad), A.Valid → q0 < A.states.length → t < 2 ^ bits →
      Dyad.Eqv ((OrbitAutomaton.automatonJumpGerm A q0 t bits).apply u) (A.evalLiteral q0 t u)) ∧
    -- (3) Exact Thompson-`F` multi-phase slot-comb orbit-automaton soundness
    (∀ (Bs : List DyadHomeo) (δ k : Nat), 0 < Bs.length → (∀ B ∈ Bs, SupportedInSlotBand δ B) →
      ∀ (A : OrbitAutomaton) (q0 r t bits : Nat) (u : Dyad),
        A.Valid → q0 < A.states.length → r + t ≤ Bs.length * 2 ^ k → t < 2 ^ bits →
        (∀ j, j < t →
          let uj := A.evalLiteral q0 j u
          Dyad.Lt Dyad.one uj ∧ Dyad.Le uj (Dyad.ofNat (1 + δ)) ∧
          Dyad.Eqv ((Bs.getD ((r + j) % Bs.length) DyadHomeo.id).fwd uj)
                   ((A.stateAt (A.stepState q0 j)).germ.apply uj)) →
        Dyad.Eqv ((DyadHomeo.iterPow (DyadHomeo.comp (multiSlotCombHomeo Bs δ k) (DyadHomeo.iterPow DyadHomeo.genx δ)) t).fwd
                    (Dyad.add u (Dyad.ofNat (r * δ))))
                 (multiSlotCombOrbitJump A q0 δ r t bits u)) ∧
    -- (4) Exact Thompson-`F` multi-phase zero-ray comb orbit-automaton soundness
    (∀ (Bs : List DyadHomeo) (δ k : Nat), 0 < Bs.length → (∀ B ∈ Bs, SupportedInZeroBand δ B) →
      ∀ (A : OrbitAutomaton) (q0 r t bits : Nat) (u : Dyad),
        A.Valid → q0 < A.states.length → r + t ≤ Bs.length * 2 ^ k → t < 2 ^ bits →
        (∀ j, j < t →
          let uj := A.evalLiteral q0 j u
          Dyad.Lt (Dyad.invPow2 δ) uj ∧ Dyad.Le uj Dyad.one ∧
          Dyad.Eqv ((Bs.getD ((r + j) % Bs.length) DyadHomeo.id).fwd uj)
                   ((A.stateAt (A.stepState q0 j)).germ.apply uj)) →
        Dyad.Eqv ((DyadHomeo.iterPow (DyadHomeo.comp (multiZeroCombHomeo Bs δ k) (DyadHomeo.iterPow DyadHomeo.genX δ)) t).fwd
                    (Dyad.scale2 u (-((r * δ : Nat) : Int))))
                 (multiZeroCombOrbitJump A q0 δ r t bits u)) :=
  ⟨fun A q0 hA hq => OrbitAutomaton.findLasso_spec A hA q0 hq,
   fun A q0 t bits u hA hq ht => OrbitAutomaton.automatonJumpGerm_sound A hA q0 t bits hq ht u,
   fun Bs δ k hP hB A q0 r t bits u hA hq hrt hb hO =>
     multiSlotCombOrbitJump_sound Bs δ k hP hB A hA q0 hq r t bits u hrt hb hO,
   fun Bs δ k hP hB A q0 r t bits u hA hq hrt hb hO =>
     multiZeroCombOrbitJump_sound Bs δ k hP hB A hA q0 hq r t bits u hrt hb hO⟩

-- =============================================================================
-- Depth-2 `TinyChurch`-Style Nested Comb Orbit Jump (`nestedDepth2OrbitJump_sound`)
-- =============================================================================

/-- Exact `O(log(tOut * 2^kIn))` (`O(1)` when `g.slope = 0`) symbolic jump across `tOut` complete
    outer super-bands of a depth-2 `TinyChurch`-style nested comb `[⟨kOut, gSteps * δ⟩, ⟨kIn, 0⟩]`:
    each outer super-band executes `2^kIn` active inner bumps followed by `gSteps` dead-zone gap steps! -/
def nestedDepth2OrbitJump (g : AffineGerm) (δ kIn gSteps tOut bits : Nat) (u : Dyad) : Dyad :=
  Dyad.addAlign ((AffineGerm.powFast bits g (tOut * 2 ^ kIn)).applyAlign u)
                (Dyad.ofNat (tOut * (2 ^ kIn + gSteps) * δ))

theorem nestedDepth2OrbitJump_sound
    (B0 : DyadHomeo) (δ kOut kIn gSteps tOut bits : Nat)
    (hB0 : SupportedInSlotBand δ B0)
    (g : AffineGerm) (u : Dyad)
    (htOut : tOut ≤ 2 ^ kOut) (hbits : tOut * 2 ^ kIn < 2 ^ bits)
    (hOrbit : ∀ j, j < tOut * 2 ^ kIn →
      let uj := (AffineGerm.iter g j).apply u
      Dyad.Lt Dyad.one uj ∧ Dyad.Le uj (Dyad.ofNat (1 + δ)) ∧
      Dyad.Eqv (B0.fwd uj) (g.apply uj)) :
    let levels : List NestedLayer := [⟨kOut, gSteps * δ⟩, ⟨kIn, 0⟩]
    let F0 := DyadHomeo.comp (nestedSlotComb B0 δ levels) (DyadHomeo.iterPow DyadHomeo.genx δ)
    Dyad.Eqv ((DyadHomeo.iterPow F0 (tOut * (2 ^ kIn + gSteps))).fwd u)
             (nestedDepth2OrbitJump g δ kIn gSteps tOut bits u) := by
  dsimp only
  let levels : List NestedLayer := [⟨kOut, gSteps * δ⟩, ⟨kIn, 0⟩]
  let C := nestedSlotComb B0 δ levels
  let F0 := DyadHomeo.comp C (DyadHomeo.iterPow DyadHomeo.genx δ)
  have hProj := theorem_nestedComb_exact_projection B0 δ hB0 levels
  have hwIn : nestedWidth δ [⟨kIn, 0⟩] = δ * 2 ^ kIn := by simp [nestedWidth]
  have hStride : nestedWidth δ [⟨kIn, 0⟩] + gSteps * δ = (2 ^ kIn + gSteps) * δ := by
    rw [hwIn, Nat.add_mul, Nat.mul_comm δ (2 ^ kIn)]
  -- Helper: traversing one complete outer super-band `rOut < tOut` (`2^kIn` active + `gSteps` gap steps)!
  have hOneBlock : ∀ (rOut : Nat), rOut < tOut →
      let baseOff := rOut * (2 ^ kIn + gSteps) * δ
      let uStart := (AffineGerm.iter g (rOut * 2 ^ kIn)).apply u
      let uEnd := (AffineGerm.iter g ((rOut + 1) * 2 ^ kIn)).apply u
      Dyad.Eqv ((DyadHomeo.iterPow F0 (2 ^ kIn + gSteps)).fwd (Dyad.add uStart (Dyad.ofNat baseOff)))
               (Dyad.add uEnd (Dyad.ofNat ((rOut + 1) * (2 ^ kIn + gSteps) * δ))) := by
    intro rOut hrOut
    dsimp only
    let baseOff := rOut * (2 ^ kIn + gSteps) * δ
    let uStart := (AffineGerm.iter g (rOut * 2 ^ kIn)).apply u
    -- Phase 1: `2^kIn` active inner bumps `rIn = 0 .. 2^kIn - 1`
    have hActive : ∀ n, n ≤ 2 ^ kIn →
        Dyad.Eqv ((DyadHomeo.iterPow F0 n).fwd (Dyad.add uStart (Dyad.ofNat baseOff)))
                 (Dyad.add ((AffineGerm.iter g (rOut * 2 ^ kIn + n)).apply u) (Dyad.ofNat (baseOff + n * δ))) := by
      intro n
      induction n with
      | zero => intro _; simp [DyadHomeo.iterPow, DyadHomeo.id, uStart]; exact Dyad.eqv_refl _
      | succ m ih =>
        intro hm
        have hih := ih (by omega)
        have hidx_lt : rOut * 2 ^ kIn + m < tOut * 2 ^ kIn := by
          have : (rOut + 1) * 2 ^ kIn ≤ tOut * 2 ^ kIn := Nat.mul_le_mul_right _ hrOut
          rw [Nat.succ_mul] at this; omega
        have hst := hOrbit (rOut * 2 ^ kIn + m) hidx_lt
        let um := (AffineGerm.iter g (rOut * 2 ^ kIn + m)).apply u
        have hoff_eq : nestedOffset δ levels [rOut, m] = baseOff + m * δ := by
          simp only [levels, nestedOffset, nestedWidth, Nat.add_zero]
          rw [Nat.mul_comm δ (2 ^ kIn), ← Nat.add_mul]
          dsimp only [baseOff]; rw [Nat.mul_assoc]
        have hvp : ValidNestedPath levels [rOut, m] :=
          ⟨by dsimp only [levels]; omega, by dsimp only [levels]; omega, trivial⟩
        let off := nestedOffset δ levels [rOut, m]
        have hlo : Dyad.Lt (Dyad.ofNat (1 + off)) (Dyad.add um (Dyad.ofNat (baseOff + m * δ))) := by
          rw [show off = baseOff + m * δ from hoff_eq]
          have h1 := Dyad.add_ofNat_ofNat 1 (baseOff + m * δ)
          exact (Dyad.lt_congr h1 (Dyad.eqv_refl _)).mp
            ((Dyad.lt_add_iff_sub_lt (a := Dyad.one) (b := Dyad.add um (Dyad.ofNat (baseOff + m * δ)))
              (c := Dyad.ofNat (baseOff + m * δ))).mpr
              ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hst.1))
        have hhi : Dyad.Le (Dyad.add um (Dyad.ofNat (baseOff + m * δ))) (Dyad.ofNat (1 + off + δ)) := by
          rw [show off = baseOff + m * δ from hoff_eq]
          have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + δ)) (Dyad.ofNat (baseOff + m * δ)))
                             (Dyad.ofNat (1 + (baseOff + m * δ) + δ)) := by
            have := Dyad.add_ofNat_ofNat (1 + δ) (baseOff + m * δ)
            rw [show 1 + δ + (baseOff + m * δ) = 1 + (baseOff + m * δ) + δ by omega] at this; exact this
          exact Dyad.le_trans
            ((Dyad.add_le_iff_le_sub (a := Dyad.add (Dyad.ofNat (1 + δ)) (Dyad.ofNat (baseOff + m * δ)))
              (b := um) (c := Dyad.ofNat (baseOff + m * δ))).mpr
              ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hst.2.1))
            (Dyad.le_of_eqv h1)
        have hLeaf := hProj.2.1 [rOut, m] (Dyad.add um (Dyad.ofNat (baseOff + m * δ))) hvp hlo hhi
        rw [hoff_eq] at hLeaf
        have hCeq : Dyad.Eqv (C.fwd (Dyad.add um (Dyad.ofNat (baseOff + m * δ))))
                             (Dyad.add ((AffineGerm.iter g (rOut * 2 ^ kIn + (m + 1))).apply u) (Dyad.ofNat (baseOff + m * δ))) := by
          have h1 := Dyad.eqv_trans hLeaf
            (Dyad.add_congr (Dyad.eqv_trans (B0.congr (Dyad.sub_add_cancel um _)) hst.2.2) (Dyad.eqv_refl _))
          have h2 := Dyad.eqv_symm (AffineGerm.comp_apply_eqv (AffineGerm.iter g (rOut * 2 ^ kIn + m)) g u)
          exact Dyad.eqv_trans h1 (Dyad.add_congr h2 (Dyad.eqv_refl _))
        have hgt1_g : Dyad.Lt Dyad.one (g.apply um) :=
          (Dyad.lt_congr (Dyad.eqv_refl _) hst.2.2).mp (hB0.2 um hst.1 hst.2.1).1
        have hgt1_next : Dyad.Lt Dyad.one ((AffineGerm.iter g (rOut * 2 ^ kIn + (m + 1))).apply u) :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (AffineGerm.comp_apply_eqv (AffineGerm.iter g (rOut * 2 ^ kIn + m)) g u))).mp hgt1_g
        have hgt1_y : Dyad.Lt Dyad.one (C.fwd (Dyad.add um (Dyad.ofNat (baseOff + m * δ)))) := by
          have hle0 : Dyad.Le Dyad.one (Dyad.add Dyad.one (Dyad.ofNat (baseOff + m * δ))) :=
            Dyad.le_trans ((Dyad.ofNat_le_iff 1 (1 + (baseOff + m * δ))).mpr (by omega))
              (Dyad.le_of_eqv (Dyad.eqv_symm (Dyad.add_ofNat_ofNat 1 _)))
          have hlt := (Dyad.lt_add_iff_sub_lt (a := Dyad.one)
            (b := Dyad.add ((AffineGerm.iter g (rOut * 2 ^ kIn + (m + 1))).apply u) (Dyad.ofNat (baseOff + m * δ)))
            (c := Dyad.ofNat (baseOff + m * δ))).mpr
            ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hgt1_next)
          exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hCeq)).mp (Dyad.lt_of_le_of_lt hle0 hlt)
        have hStep := Dyad.eqv_trans (F0.congr hih)
          (Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one δ _ hgt1_y) (Dyad.add_congr hCeq (Dyad.eqv_refl _)))
        have hSum : Dyad.Eqv (Dyad.add (Dyad.ofNat (baseOff + m * δ)) (Dyad.ofNat δ))
                             (Dyad.ofNat (baseOff + (m + 1) * δ)) := by
          have := Dyad.add_ofNat_ofNat (baseOff + m * δ) δ
          rw [show baseOff + m * δ + δ = baseOff + (m + 1) * δ by rw [Nat.succ_mul]; omega] at this; exact this
        exact Dyad.eqv_trans (Dyad.eqv_trans hStep (Dyad.add_assoc _ _ _)) (Dyad.add_congr (Dyad.eqv_refl _) hSum)
    -- Phase 2: `gSteps` dead-zone gap steps (strict `id` by `hProj.2.2`, purely shifting `+δ`!)
    let uEnd := (AffineGerm.iter g ((rOut + 1) * 2 ^ kIn)).apply u
    have hLastIdx : rOut * 2 ^ kIn + (2 ^ kIn - 1) < tOut * 2 ^ kIn := by
      have hp : 0 < 2 ^ kIn := Nat.pow_pos (by decide)
      have : (rOut + 1) * 2 ^ kIn ≤ tOut * 2 ^ kIn := Nat.mul_le_mul_right _ hrOut
      rw [Nat.succ_mul] at this; omega
    have huEnd_bnd : Dyad.Lt Dyad.one uEnd ∧ Dyad.Le uEnd (Dyad.ofNat (1 + δ)) := by
      have hp : 0 < 2 ^ kIn := Nat.pow_pos (by decide)
      have hst := hOrbit (rOut * 2 ^ kIn + (2 ^ kIn - 1)) hLastIdx
      have hB := hB0.2 _ hst.1 hst.2.1
      have hidx : rOut * 2 ^ kIn + (2 ^ kIn - 1) + 1 = (rOut + 1) * 2 ^ kIn := by rw [Nat.succ_mul]; omega
      have heq : Dyad.Eqv (B0.fwd ((AffineGerm.iter g (rOut * 2 ^ kIn + (2 ^ kIn - 1))).apply u)) uEnd := by
        have h1 := Dyad.eqv_trans hst.2.2
          (Dyad.eqv_symm (AffineGerm.comp_apply_eqv (AffineGerm.iter g (rOut * 2 ^ kIn + (2 ^ kIn - 1))) g u))
        dsimp only [uEnd]; rw [← hidx]; exact h1
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) heq).mp hB.1, (Dyad.le_congr heq (Dyad.eqv_refl _)).mp hB.2⟩
    have hGap : ∀ n, n ≤ gSteps →
        Dyad.Eqv ((DyadHomeo.iterPow F0 n).fwd (Dyad.add uEnd (Dyad.ofNat (baseOff + 2 ^ kIn * δ))))
                 (Dyad.add uEnd (Dyad.ofNat (baseOff + (2 ^ kIn + n) * δ))) := by
      intro n
      induction n with
      | zero => intro _; simp [DyadHomeo.iterPow, DyadHomeo.id]; exact Dyad.eqv_refl _
      | succ m ih =>
        intro hm
        have hih := ih (by omega)
        let sh := baseOff + (2 ^ kIn + m) * δ
        have hlo_g : Dyad.Lt (Dyad.ofNat (1 + rOut * (nestedWidth δ [⟨kIn, 0⟩] + gSteps * δ) + nestedWidth δ [⟨kIn, 0⟩]))
                             (Dyad.add uEnd (Dyad.ofNat sh)) := by
          have hrew : 1 + rOut * (nestedWidth δ [⟨kIn, 0⟩] + gSteps * δ) + nestedWidth δ [⟨kIn, 0⟩] =
                      1 + (baseOff + 2 ^ kIn * δ) := by
            rw [hStride, hwIn]; dsimp only [baseOff]; rw [Nat.mul_assoc, Nat.mul_comm δ (2 ^ kIn)]; omega
          rw [hrew]
          have h1 : Dyad.Le (Dyad.ofNat (1 + (baseOff + 2 ^ kIn * δ))) (Dyad.add Dyad.one (Dyad.ofNat sh)) :=
            Dyad.le_trans ((Dyad.ofNat_le_iff _ _).mpr (by dsimp only [sh]; rw [Nat.add_mul]; omega))
              (Dyad.le_of_eqv (Dyad.eqv_symm (Dyad.add_ofNat_ofNat 1 sh)))
          have hlt := (Dyad.lt_add_iff_sub_lt (a := Dyad.one) (b := Dyad.add uEnd (Dyad.ofNat sh))
            (c := Dyad.ofNat sh)).mpr
            ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp huEnd_bnd.1)
          exact Dyad.lt_of_le_of_lt h1 hlt
        have hhi_g : Dyad.Le (Dyad.add uEnd (Dyad.ofNat sh))
                             (Dyad.ofNat (1 + (rOut + 1) * (nestedWidth δ [⟨kIn, 0⟩] + gSteps * δ))) := by
          have h1 : Dyad.Eqv (Dyad.add (Dyad.ofNat (1 + δ)) (Dyad.ofNat sh)) (Dyad.ofNat (1 + δ + sh)) :=
            Dyad.add_ofNat_ofNat (1 + δ) sh
          have hle1 : Dyad.Le (Dyad.add uEnd (Dyad.ofNat sh)) (Dyad.ofNat (1 + δ + sh)) :=
            Dyad.le_trans ((Dyad.add_le_iff_le_sub (a := Dyad.add (Dyad.ofNat (1 + δ)) (Dyad.ofNat sh))
              (b := uEnd) (c := Dyad.ofNat sh)).mpr
              ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp huEnd_bnd.2))
              (Dyad.le_of_eqv h1)
          have hle2 : 1 + δ + sh ≤ 1 + (rOut + 1) * (nestedWidth δ [⟨kIn, 0⟩] + gSteps * δ) := by
            rw [hStride]; dsimp only [sh, baseOff]
            rw [Nat.succ_mul rOut, Nat.add_mul, Nat.add_mul]
            have hassoc : rOut * (2 ^ kIn * δ + gSteps * δ) = rOut * (2 ^ kIn + gSteps) * δ := by
              rw [← Nat.add_mul, Nat.mul_assoc]
            rw [hassoc]
            have hmd : (m + 1) * δ ≤ gSteps * δ := Nat.mul_le_mul_right δ hm
            rw [Nat.succ_mul] at hmd; omega
          exact Dyad.le_trans hle1 ((Dyad.ofNat_le_iff _ _).mpr hle2)
        have hCid : Dyad.Eqv (C.fwd (Dyad.add uEnd (Dyad.ofNat sh))) (Dyad.add uEnd (Dyad.ofNat sh)) :=
          hProj.2.2 rOut (Dyad.add uEnd (Dyad.ofNat sh)) (by dsimp only [levels]; omega) hlo_g hhi_g
        have hgt1_y : Dyad.Lt Dyad.one (C.fwd (Dyad.add uEnd (Dyad.ofNat sh))) := by
          have hle0 : Dyad.Le Dyad.one (Dyad.add Dyad.one (Dyad.ofNat sh)) :=
            Dyad.le_trans ((Dyad.ofNat_le_iff 1 (1 + sh)).mpr (by omega))
              (Dyad.le_of_eqv (Dyad.eqv_symm (Dyad.add_ofNat_ofNat 1 sh)))
          have hlt := (Dyad.lt_add_iff_sub_lt (a := Dyad.one) (b := Dyad.add uEnd (Dyad.ofNat sh))
            (c := Dyad.ofNat sh)).mpr
            ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp huEnd_bnd.1)
          exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hCid)).mp (Dyad.lt_of_le_of_lt hle0 hlt)
        have hStep := Dyad.eqv_trans (F0.congr hih)
          (Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one δ _ hgt1_y) (Dyad.add_congr hCid (Dyad.eqv_refl _)))
        have hSum : Dyad.Eqv (Dyad.add (Dyad.ofNat sh) (Dyad.ofNat δ))
                             (Dyad.ofNat (baseOff + (2 ^ kIn + (m + 1)) * δ)) := by
          have := Dyad.add_ofNat_ofNat sh δ
          rw [show sh + δ = baseOff + (2 ^ kIn + (m + 1)) * δ by
            dsimp only [sh]; rw [show 2 ^ kIn + (m + 1) = (2 ^ kIn + m) + 1 by omega, Nat.succ_mul]; omega] at this
          exact this
        exact Dyad.eqv_trans (Dyad.eqv_trans hStep (Dyad.add_assoc _ _ _)) (Dyad.add_congr (Dyad.eqv_refl _) hSum)
    -- Join Phase 1 + Phase 2!
    have hA1 := hActive (2 ^ kIn) (Nat.le_refl _)
    have hidx_eq : rOut * 2 ^ kIn + 2 ^ kIn = (rOut + 1) * 2 ^ kIn := by rw [Nat.succ_mul]
    rw [hidx_eq] at hA1
    have hG1 := hGap gSteps (Nat.le_refl _)
    have hOffEq : baseOff + (2 ^ kIn + gSteps) * δ = (rOut + 1) * (2 ^ kIn + gSteps) * δ := by
      dsimp only [baseOff]; rw [Nat.succ_mul rOut (2 ^ kIn + gSteps), Nat.add_mul (rOut * (2 ^ kIn + gSteps)) (2 ^ kIn + gSteps) δ]
    rw [hOffEq] at hG1
    exact Dyad.eqv_trans (DyadHomeo.iterPow_add F0 (2 ^ kIn) gSteps _)
      (Dyad.eqv_trans ((DyadHomeo.iterPow F0 gSteps).congr hA1) hG1)
  -- Induction over outer super-bands `n ≤ tOut`!
  have hOuter : ∀ n, n ≤ tOut →
      Dyad.Eqv ((DyadHomeo.iterPow F0 (n * (2 ^ kIn + gSteps))).fwd u)
               (Dyad.add ((AffineGerm.iter g (n * 2 ^ kIn)).apply u) (Dyad.ofNat (n * (2 ^ kIn + gSteps) * δ))) := by
    intro n
    induction n with
    | zero =>
      intro _; simp only [Nat.zero_mul, DyadHomeo.iterPow, DyadHomeo.id, AffineGerm.iter]
      exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_zero _) (AffineGerm.apply_id u))
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hadd := DyadHomeo.iterPow_add F0 (m * (2 ^ kIn + gSteps)) (2 ^ kIn + gSteps) u
      rw [← Nat.succ_mul m (2 ^ kIn + gSteps)] at hadd
      exact Dyad.eqv_trans hadd (Dyad.eqv_trans ((DyadHomeo.iterPow F0 (2 ^ kIn + gSteps)).congr hih) (hOneBlock m (by omega)))
  have hFinal := hOuter tOut (Nat.le_refl tOut)
  have hPow := AffineGerm.powFast_sound bits g (tOut * 2 ^ kIn) u hbits
  have hAlign : Dyad.Eqv (nestedDepth2OrbitJump g δ kIn gSteps tOut bits u)
                         (Dyad.add ((AffineGerm.powFast bits g (tOut * 2 ^ kIn)).apply u)
                                   (Dyad.ofNat (tOut * (2 ^ kIn + gSteps) * δ))) :=
    Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (AffineGerm.applyAlign_eqv_apply _ u) (Dyad.eqv_refl _))
  exact Dyad.eqv_trans hFinal (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_symm hPow) (Dyad.eqv_refl _)) (Dyad.eqv_symm hAlign))

-- =============================================================================
-- SECTION 4: THOMPSON-`F` WIRE DAGS, FLAT `FusedDetLCRangeTable` (`evalFlatDAG`),
--            `altHeteroCombDAG k` (HETEROGENEOUS 2-PHASE) & `combShiftDAG k`
--            (HOMOGENEOUS 1-PHASE), & UNCONDITIONAL `Ω(2^k)` LOWER BOUNDS
-- =============================================================================

/-- Exact affine dyadic piece `(lo, hi]` with `x ↦ 2^slope * x + offset`. -/
structure MergedBitPiece where
  lo     : Dyad
  hi     : Option Dyad
  slope  : Int
  offset : Dyad
  deriving DecidableEq, Repr

namespace MergedBitPiece

def InDom (pc : MergedBitPiece) (x : Dyad) : Prop :=
  Dyad.Lt pc.lo x ∧ match pc.hi with | none => True | some u => Dyad.Le x u

def inDomBool (pc : MergedBitPiece) (x : Dyad) : Bool :=
  Dyad.ltb pc.lo x && match pc.hi with | none => true | some u => Dyad.leb x u

theorem inDomBool_true_iff (pc : MergedBitPiece) (x : Dyad) :
    pc.inDomBool x = true ↔ pc.InDom x := by
  unfold inDomBool InDom; rw [Bool.and_eq_true, Dyad.ltb_true_iff]
  cases pc.hi with | none => simp | some u => simp [Dyad.leb_true_iff]

theorem inDom_congr (pc : MergedBitPiece) {x y : Dyad} (h : Dyad.Eqv x y) :
    pc.InDom x ↔ pc.InDom y := by
  unfold InDom
  have h1 := Dyad.lt_congr (Dyad.eqv_refl pc.lo) h
  cases pc.hi with
  | none => exact ⟨fun ⟨a, _⟩ => ⟨h1.mp a, trivial⟩, fun ⟨a, _⟩ => ⟨h1.mpr a, trivial⟩⟩
  | some u =>
    have h2 := Dyad.le_congr h (Dyad.eqv_refl u)
    exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩

def apply (pc : MergedBitPiece) (x : Dyad) : Dyad :=
  Dyad.addAlign (Dyad.scale2Align x pc.slope) pc.offset

theorem apply_eqv_std (pc : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv (pc.apply x) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) :=
  Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 x pc.slope) (Dyad.eqv_refl _))

theorem apply_congr (pc : MergedBitPiece) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (pc.apply x) (pc.apply y) :=
  Dyad.eqv_trans (pc.apply_eqv_std x)
    (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_congr pc.slope h) (Dyad.eqv_refl _))
      (Dyad.eqv_symm (pc.apply_eqv_std y)))

def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop :=
  ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)

def pullbackPt (pc : MergedBitPiece) (y : Dyad) : Dyad :=
  Dyad.scale2Align (Dyad.subAlign y pc.offset) (-pc.slope)

theorem pullbackPt_eqv (pc : MergedBitPiece) (y : Dyad) :
    Dyad.Eqv (pc.pullbackPt y) (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) :=
  Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_congr _ (Dyad.subAlign_eqv_sub _ _))

theorem lt_apply_iff_pullback_lt (pc : MergedBitPiece) (y x : Dyad) :
    Dyad.Lt y (pc.apply x) ↔ Dyad.Lt (pc.pullbackPt y) x := by
  have h1 := Dyad.lt_congr (Dyad.eqv_refl y) (pc.apply_eqv_std x)
  rw [h1, Dyad.add_lt_iff_lt_sub]
  have h2 := (Dyad.scale2_lt_iff (-pc.slope) (a := Dyad.sub y pc.offset) (b := Dyad.scale2 x pc.slope)).symm
  rw [h2]; exact Dyad.lt_congr (Dyad.eqv_symm (pc.pullbackPt_eqv y)) (Dyad.scale2_scale2_neg x pc.slope)

theorem apply_le_iff_le_pullback (pc : MergedBitPiece) (x y : Dyad) :
    Dyad.Le (pc.apply x) y ↔ Dyad.Le x (pc.pullbackPt y) := by
  have h1 := Dyad.le_congr (pc.apply_eqv_std x) (Dyad.eqv_refl y)
  rw [h1, Dyad.add_le_iff_le_sub]
  have h2 := (Dyad.scale2_le_iff (-pc.slope) (a := Dyad.scale2 x pc.slope) (b := Dyad.sub y pc.offset)).symm
  rw [h2]; exact Dyad.le_congr (Dyad.scale2_scale2_neg x pc.slope) (Dyad.eqv_symm (pc.pullbackPt_eqv y))

def comp (p1 p2 : MergedBitPiece) : MergedBitPiece where
  lo := Dyad.maxD p1.lo (p1.pullbackPt p2.lo)
  hi := match p1.hi, p2.hi with
    | none, none => none
    | some u1, none => some u1
    | none, some u2 => some (p1.pullbackPt u2)
    | some u1, some u2 => some (Dyad.minD u1 (p1.pullbackPt u2))
  slope := p1.slope + p2.slope
  offset := Dyad.addAlign (Dyad.scale2Align p1.offset p2.slope) p2.offset

theorem comp_inDom_iff (p1 p2 : MergedBitPiece) (x : Dyad) :
    (comp p1 p2).InDom x ↔ p1.InDom x ∧ p2.InDom (p1.apply x) := by
  unfold comp InDom; dsimp only
  rw [Dyad.lt_maxD_iff, ← lt_apply_iff_pullback_lt]
  cases p1.hi <;> cases p2.hi
  · exact ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨⟨a, trivial⟩, b, trivial⟩, fun ⟨⟨a, _⟩, b, _⟩ => ⟨⟨a, b⟩, trivial⟩⟩
  · simp only [apply_le_iff_le_pullback, and_true]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  · simp only [and_true]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  · simp only [Dyad.le_minD_iff, apply_le_iff_le_pullback]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

theorem comp_apply_eqv (p1 p2 : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv ((comp p1 p2).apply x) (p2.apply (p1.apply x)) := by
  have h1 := (comp p1 p2).apply_eqv_std x
  have h2 := AffineGerm.comp_apply_eqv ⟨p1.slope, p1.offset⟩ ⟨p2.slope, p2.offset⟩ x
  have h3 := Dyad.eqv_trans h1 h2
  have h4 := Dyad.eqv_trans (p2.apply_eqv_std (p1.apply x))
    (Dyad.add_congr (Dyad.scale2_congr p2.slope (p1.apply_eqv_std x)) (Dyad.eqv_refl _))
  exact Dyad.eqv_trans h3 (Dyad.eqv_symm h4)

theorem comp_sound {p1 p2 : MergedBitPiece} {h1 h2 : DyadHomeo}
    (hs1 : p1.Sound h1) (hs2 : p2.Sound h2) :
    (comp p1 p2).Sound (DyadHomeo.comp h1 h2) := by
  intro x hx
  have ⟨hx1, hx2⟩ := (comp_inDom_iff p1 p2 x).mp hx
  have he1 := hs1 x hx1
  have he2 := hs2 (h1.fwd x) ((p2.inDom_congr (Dyad.eqv_symm he1)).mp hx2)
  exact Dyad.eqv_trans he2 (Dyad.eqv_trans (p2.apply_congr he1) (Dyad.eqv_symm (comp_apply_eqv p1 p2 x)))

def pieceId : MergedBitPiece := ⟨Dyad.zero, none, 0, Dyad.zero⟩
def pieceGenxLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 1, Dyad.zero⟩
def pieceGenxHigh : MergedBitPiece := ⟨Dyad.one, none, 0, Dyad.one⟩
def pieceGenXLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.two, -1, Dyad.zero⟩
def pieceGenXHigh : MergedBitPiece := ⟨Dyad.two, none, 0, ⟨-1, 0⟩⟩
def pieceLiftLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 0, Dyad.zero⟩

def pieceGenx (x : Dyad) : MergedBitPiece := if Dyad.leb x Dyad.one then pieceGenxLow else pieceGenxHigh
def pieceGenX (x : Dyad) : MergedBitPiece := if Dyad.leb x Dyad.two then pieceGenXLow else pieceGenXHigh

def liftPiece (pc : MergedBitPiece) : MergedBitPiece where
  lo := Dyad.maxD Dyad.one (Dyad.addOne pc.lo)
  hi := pc.hi.map Dyad.addOne
  slope := pc.slope
  offset := Dyad.addAlign (Dyad.subAlign Dyad.one (Dyad.scale2Align Dyad.one pc.slope)) pc.offset

theorem pieceId_sound : pieceId.Sound DyadHomeo.id := fun x _ =>
  Dyad.eqv_symm (Dyad.eqv_trans (pieceId.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x)))

theorem pieceGenxLow_sound : pieceGenxLow.Sound DyadHomeo.genx := fun x ⟨_, hle⟩ =>
  Dyad.eqv_trans (DyadHomeo.genx_of_le_one hle)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxLow.apply_eqv_std x)
      (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.eqv_symm (Dyad.dbl_eqv_scale2_pos1 x)))))

theorem pieceGenxHigh_sound : pieceGenxHigh.Sound DyadHomeo.genx := fun x ⟨hgt, _⟩ =>
  Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hgt) (Dyad.eqv_trans (Dyad.addOne_eqv_add_one x)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxHigh.apply_eqv_std x)
      (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl Dyad.one)))))

theorem pieceGenXLow_sound : pieceGenXLow.Sound DyadHomeo.genX := fun x ⟨_, hle⟩ =>
  Dyad.eqv_trans (DyadHomeo.genX_of_le_two hle)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXLow.apply_eqv_std x)
      (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.eqv_symm (Dyad.half_eqv_scale2_neg1 x)))))

theorem pieceGenXHigh_sound : pieceGenXHigh.Sound DyadHomeo.genX := fun x ⟨hgt, _⟩ => by
  have h2 : Dyad.Eqv (Dyad.subOne x) (Dyad.add x ⟨-1, 0⟩) := by
    unfold Dyad.Eqv Dyad.subOne Dyad.add; dsimp only
    simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.neg_mul, Int.one_mul]
    have hneg : x.num + -(2 ^ x.exp : Int) = x.num - (2 ^ x.exp : Int) := by omega
    rw [hneg]
  exact Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hgt) (Dyad.eqv_trans h2
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXHigh.apply_eqv_std x) (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl _)))))

theorem pieceLiftLow_sound (h : DyadHomeo) : pieceLiftLow.Sound (DyadHomeo.lift h) := fun x ⟨_, hle⟩ =>
  Dyad.eqv_trans (DyadHomeo.lift_of_le_one h hle)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceLiftLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x))))

theorem liftPiece_inDom {pc : MergedBitPiece} {x : Dyad}
    (hgt : Dyad.Lt Dyad.one x) (hsub : pc.InDom (Dyad.subOne x)) : (liftPiece pc).InDom x := by
  unfold liftPiece InDom; dsimp only; rw [Dyad.lt_maxD_iff]
  have hlo : Dyad.Lt (Dyad.addOne pc.lo) x :=
    (Dyad.lt_congr (Dyad.eqv_symm (Dyad.addOne_eqv_add_one pc.lo)) (Dyad.eqv_refl x)).mp
      ((Dyad.lt_add_iff_sub_lt (a := pc.lo) (b := x) (c := Dyad.one)).mpr
        ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.subOne_eqv_sub_one x)).mp hsub.1))
  refine ⟨⟨hgt, hlo⟩, ?_⟩
  cases hhi : pc.hi with
  | none => trivial
  | some u =>
    dsimp only [Option.map]
    have hsu : Dyad.Le (Dyad.subOne x) u := by have := hsub.2; rw [hhi] at this; exact this
    exact (Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm (Dyad.addOne_eqv_add_one u))).mp
      ((Dyad.le_add_iff_sub_le (a := x) (b := u) (c := Dyad.one)).mpr
        ((Dyad.le_congr (Dyad.subOne_eqv_sub_one x) (Dyad.eqv_refl u)).mp hsu))

theorem liftPiece_sound {pc : MergedBitPiece} {h : DyadHomeo} (hs : pc.Sound h) :
    (liftPiece pc).Sound (DyadHomeo.lift h) := by
  intro x hx; unfold liftPiece InDom at hx; dsimp only at hx; rw [Dyad.lt_maxD_iff] at hx
  have hlo : Dyad.Lt pc.lo (Dyad.subOne x) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.subOne_eqv_sub_one x))).mp
      ((Dyad.lt_add_iff_sub_lt (a := pc.lo) (b := x) (c := Dyad.one)).mp
        ((Dyad.lt_congr (Dyad.addOne_eqv_add_one pc.lo) (Dyad.eqv_refl x)).mp hx.1.2))
  have hsub_dom : pc.InDom (Dyad.subOne x) := by
    refine ⟨hlo, ?_⟩
    cases hhi : pc.hi with
    | none => trivial
    | some u =>
      have hxu : Dyad.Le x (Dyad.addOne u) := by have := hx.2; rw [hhi] at this; exact this
      exact (Dyad.le_congr (Dyad.eqv_symm (Dyad.subOne_eqv_sub_one x)) (Dyad.eqv_refl u)).mp
        ((Dyad.le_add_iff_sub_le (a := x) (b := u) (c := Dyad.one)).mp
          ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.addOne_eqv_add_one u)).mp hxu))
  have hL : Dyad.Eqv ((DyadHomeo.lift h).fwd x) (Dyad.add (pc.apply (Dyad.subOne x)) Dyad.one) :=
    Dyad.eqv_trans (DyadHomeo.lift_of_gt_one h hx.1.1)
      (Dyad.eqv_trans (Dyad.addOne_congr (hs (Dyad.subOne x) hsub_dom)) (Dyad.addOne_eqv_add_one _))
  have hL2 : Dyad.Eqv (Dyad.add (pc.apply (Dyad.subOne x)) Dyad.one)
      (Dyad.add (Dyad.add (Dyad.sub (Dyad.scale2 x pc.slope) (Dyad.scale2 Dyad.one pc.slope)) pc.offset) Dyad.one) :=
    Dyad.add_congr (Dyad.eqv_trans (pc.apply_eqv_std _)
      (Dyad.add_congr (Dyad.eqv_trans (Dyad.scale2_congr pc.slope (Dyad.subOne_eqv_sub_one x))
        (Dyad.scale2_sub x Dyad.one pc.slope)) (Dyad.eqv_refl _))) (Dyad.eqv_refl _)
  have hR : Dyad.Eqv ((liftPiece pc).apply x)
      (Dyad.add (Dyad.scale2 x pc.slope)
        (Dyad.add (Dyad.sub Dyad.one (Dyad.scale2 Dyad.one pc.slope)) pc.offset)) :=
    Dyad.eqv_trans ((liftPiece pc).apply_eqv_std x)
      (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _)
        (Dyad.add_congr (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _)
          (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2Align_eqv_scale2 _ _))) (Dyad.eqv_refl _))))
  have hAlg : ∀ a b c d : Dyad,
      Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub a b) c) d) (Dyad.add a (Dyad.add (Dyad.sub d b) c)) := by
    intro a b c d
    have h1 : Dyad.Eqv (Dyad.add (Dyad.sub a b) d) (Dyad.add a (Dyad.sub d b)) := by
      unfold Dyad.Eqv Dyad.add Dyad.sub; dsimp only
      have hexp : a.exp + b.exp + d.exp = a.exp + (d.exp + b.exp) := by omega
      rw [hexp]; congr 1; rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul]
      have t1 : a.num * (2 ^ b.exp : Int) * (2 ^ d.exp : Int) = a.num * ((2 ^ d.exp : Int) * (2 ^ b.exp : Int)) := by ac_rfl
      have t2 : b.num * (2 ^ a.exp : Int) * (2 ^ d.exp : Int) = b.num * (2 ^ d.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
      have t3 : d.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = d.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
      rw [t1, t2, t3]; omega
    exact Dyad.eqv_trans (Dyad.eqv_trans (Dyad.add_assoc _ c d)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm c d))
        (Dyad.eqv_symm (Dyad.add_assoc _ d c))))
      (Dyad.eqv_trans (Dyad.add_congr h1 (Dyad.eqv_refl c)) (Dyad.add_assoc a _ c))
  exact Dyad.eqv_trans hL (Dyad.eqv_trans hL2 (Dyad.eqv_trans (hAlg _ _ _ _) (Dyad.eqv_symm hR)))

theorem apply_sub_eqv (pc : MergedBitPiece) (a b : Dyad) :
    Dyad.Eqv (Dyad.sub (pc.apply b) (pc.apply a)) (Dyad.scale2 (Dyad.sub b a) pc.slope) := by
  have h1 := Dyad.sub_congr (pc.apply_eqv_std b) (pc.apply_eqv_std a)
  have h2 : ∀ x y z : Dyad, Dyad.Eqv (Dyad.sub (Dyad.add x z) (Dyad.add y z)) (Dyad.sub x y) := fun x y z =>
    Dyad.eqv_trans (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.add_comm y z))
      (Dyad.eqv_symm (Dyad.sub_sub_eq_sub_add (Dyad.add x z) z y)))
      (Dyad.sub_congr (Dyad.sub_add_cancel x z) (Dyad.eqv_refl y))
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans (h2 _ _ _) (Dyad.eqv_symm (Dyad.scale2_sub b a pc.slope)))

end MergedBitPiece

-- =============================================================================
-- Executable Thompson-`F` Wire DAG (`DAGGate`), `evalDAG`, & Flat `evalFlatDAG`
-- =============================================================================

inductive DAGGate where
  | id   : DAGGate
  | genx : DAGGate
  | genX : DAGGate
  | lift : Nat → DAGGate
  | cat  : Nat → Nat → DAGGate
  deriving DecidableEq, Repr

def DAGWF (dag : List DAGGate) : Prop :=
  ∀ i, i < dag.length →
    match dag.getD i .id with
    | .id => True | .genx => True | .genX => True
    | .lift u => u < i | .cat u v => u < i ∧ v < i

def evalDAGAux (dag : List DAGGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, v =>
    match dag.getD v .id with
    | .id => DyadHomeo.id
    | .genx => DyadHomeo.genx
    | .genX => DyadHomeo.genX
    | .lift u => DyadHomeo.lift (evalDAGAux dag fuel u)
    | .cat u v' => DyadHomeo.comp (evalDAGAux dag fuel u) (evalDAGAux dag fuel v')

def evalDAG (dag : List DAGGate) (v : Nat) : DyadHomeo := evalDAGAux dag (v + 1) v

theorem evalDAGAux_eq_of_ge (dag : List DAGGate) (hwf : DAGWF dag) :
    ∀ fuel1 fuel2 v, v < dag.length → v < fuel1 → v < fuel2 →
      evalDAGAux dag fuel1 v = evalDAGAux dag fuel2 v := by
  intro fuel1
  induction fuel1 with
  | zero => intro _ v _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ f1 ih =>
    intro fuel2 v hv h1 h2
    cases fuel2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ f2 =>
      unfold evalDAGAux; have hg := hwf v hv
      cases hgd : dag.getD v .id with
      | id => rfl | genx => rfl | genX => rfl
      | lift u => rw [hgd] at hg; dsimp only at hg ⊢; rw [ih f2 u (Nat.lt_trans hg hv) (by omega) (by omega)]
      | cat u w =>
        rw [hgd] at hg; dsimp only at hg ⊢
        rw [ih f2 u (Nat.lt_trans hg.1 hv) (by omega) (by omega),
            ih f2 w (Nat.lt_trans hg.2 hv) (by omega) (by omega)]

theorem evalDAG_unfold (dag : List DAGGate) (hwf : DAGWF dag) (v : Nat) (hv : v < dag.length) :
    evalDAG dag v =
      match dag.getD v .id with
      | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX
      | .lift u => DyadHomeo.lift (evalDAG dag u)
      | .cat u w => DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
  have hg := hwf v hv
  change (match dag.getD v .id with
    | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX
    | .lift u => DyadHomeo.lift (evalDAGAux dag v u)
    | .cat u w => DyadHomeo.comp (evalDAGAux dag v u) (evalDAGAux dag v w)) = _
  cases hgd : dag.getD v .id with
  | id => rfl | genx => rfl | genX => rfl
  | lift u =>
    rw [hgd] at hg; dsimp only at hg ⊢; unfold evalDAG
    rw [evalDAGAux_eq_of_ge dag hwf v (u + 1) u (Nat.lt_trans hg hv) hg (Nat.lt_succ_self u)]
  | cat u w =>
    rw [hgd] at hg; dsimp only at hg ⊢; unfold evalDAG
    rw [evalDAGAux_eq_of_ge dag hwf v (u + 1) u (Nat.lt_trans hg.1 hv) hg.1 (Nat.lt_succ_self u),
        evalDAGAux_eq_of_ge dag hwf v (w + 1) w (Nat.lt_trans hg.2 hv) hg.2 (Nat.lt_succ_self w)]

theorem evalDAGAux_pos (dag : List DAGGate) :
    ∀ (m g : Nat) (z : Dyad), Dyad.Lt Dyad.zero z → Dyad.Lt Dyad.zero ((evalDAGAux dag m g).fwd z) := by
  intro m
  induction m with
  | zero => intro _ z hz; exact hz
  | succ m'' ihm'' =>
    intro g z hz; unfold evalDAGAux
    cases dag.getD g .id with
    | id => exact hz | genx => exact DyadHomeo.genx_pos hz | genX => exact DyadHomeo.genX_pos hz
    | lift u' =>
      cases Dyad.le_or_lt z Dyad.one with
      | inl hle' => exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ hle'))).mp hz
      | inr hgt' =>
        have hsub' : Dyad.Lt Dyad.zero (Dyad.subOne z) := by
          unfold Dyad.Lt Dyad.one at hgt'; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hgt' ⊢; omega
        have hrec := ihm'' u' (Dyad.subOne z) hsub'
        have hadd : Dyad.Lt Dyad.zero (Dyad.addOne ((evalDAGAux dag m'' u').fwd (Dyad.subOne z))) := by
          unfold Dyad.Lt Dyad.zero at hrec; unfold Dyad.Lt Dyad.zero Dyad.addOne; dsimp only at hrec ⊢
          have := Dyad.pow2_pos_int ((evalDAGAux dag m'' u').fwd (Dyad.subOne z)).exp; omega
        exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hgt'))).mp hadd
    | cat u' w' => exact ihm'' w' _ (ihm'' u' z hz)

def buildListAux {α : Type} (f : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | start, count + 1 => f start :: buildListAux f (start + 1) count

def buildList {α : Type} (f : Nat → α) (n : Nat) : List α := buildListAux f 0 n

theorem buildListAux_length {α : Type} (f : Nat → α) (start count : Nat) :
    (buildListAux f start count).length = count := by
  induction count generalizing start with | zero => rfl | succ m ih => simp [buildListAux, ih]

theorem buildList_length {α : Type} (f : Nat → α) (n : Nat) : (buildList f n).length = n :=
  buildListAux_length f 0 n

theorem buildListAux_getD {α : Type} (f : Nat → α) (d : α) (start count i : Nat) (hi : i < count) :
    (buildListAux f start count).getD i d = f (start + i) := by
  induction count generalizing start i with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ m ih =>
    cases i with
    | zero => simp [buildListAux]
    | succ j => simp only [buildListAux, List.getD_cons_succ]; rw [ih (start + 1) j (by omega)]; congr 1; omega

theorem buildList_getD {α : Type} (f : Nat → α) (d : α) (n i : Nat) (hi : i < n) :
    (buildList f n).getD i d = f i := by
  unfold buildList; rw [buildListAux_getD f d 0 n i hi, Nat.zero_add]

-- Constructive `Bool`-predicate pigeonhole lower bound on `List MergedBitPiece` (ZERO choice!)
def findCoveredIdx (cov : MergedBitPiece → Nat → Bool) (p : MergedBitPiece) : Nat → Option Nat
  | 0 => none
  | m + 1 => if cov p m then some m else findCoveredIdx cov p m

theorem findCoveredIdx_some {cov : MergedBitPiece → Nat → Bool} {p : MergedBitPiece} :
    ∀ {n i0}, findCoveredIdx cov p n = some i0 → i0 < n ∧ cov p i0 = true := by
  intro n
  induction n with
  | zero => intro _ h; cases h
  | succ m ih =>
    intro i0 h; unfold findCoveredIdx at h
    cases hc : cov p m with
    | true => rw [hc] at h; simp only [ite_true, Option.some.injEq] at h; subst h; exact ⟨Nat.lt_succ_self m, hc⟩
    | false =>
      rw [hc] at h; simp only [Bool.false_eq_true, ite_false] at h
      have ⟨hlt, hcv⟩ := ih h; exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self m), hcv⟩

theorem findCoveredIdx_none {cov : MergedBitPiece → Nat → Bool} {p : MergedBitPiece} :
    ∀ {n}, findCoveredIdx cov p n = none → ∀ i, i < n → cov p i = false := by
  intro n
  induction n with
  | zero => intro _ i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    intro h i hi; unfold findCoveredIdx at h
    cases hc : cov p m with
    | true => rw [hc] at h; simp at h
    | false =>
      rw [hc] at h; simp only [Bool.false_eq_true, ite_false] at h
      by_cases him : i = m
      · subst him; exact hc
      · exact ih h i (by omega)

theorem list_length_ge_of_disjoint_covers (pcs : List MergedBitPiece) :
    ∀ (cov : MergedBitPiece → Nat → Bool) (n : Nat),
      (∀ p ∈ pcs, ∀ i j, i < j → j < n → cov p i = true → cov p j = true → False) →
      (∀ i, i < n → ∃ p ∈ pcs, cov p i = true) →
      n ≤ pcs.length := by
  induction pcs with
  | nil =>
    intro cov n _ hall; cases n with
    | zero => exact Nat.le_refl 0
    | succ m => rcases hall 0 (Nat.zero_lt_succ m) with ⟨_, hm, _⟩; cases hm
  | cons hd tl ih =>
    intro cov n hDisj hall
    cases hf : findCoveredIdx cov hd n with
    | none =>
      have hnone := findCoveredIdx_none hf
      exact Nat.le_trans (ih cov n (fun p hp => hDisj p (List.Mem.tail hd hp))
        (fun i hi => by
          rcases hall i hi with ⟨p, hmem, hcov⟩
          cases hmem with
          | head => rw [hnone i hi] at hcov; cases hcov
          | tail _ hp => exact ⟨p, hp, hcov⟩)) (Nat.le_succ _)
    | some i0 =>
      have ⟨hi0_lt, hi0_cov⟩ := findCoveredIdx_some hf
      let shift (i : Nat) : Nat := if i < i0 then i else i + 1
      have hsh_mono : ∀ i j, i < j → shift i < shift j := fun i j hij => by
        dsimp only [shift]; by_cases hi : i < i0 <;> by_cases hj : j < i0 <;> simp [hi, hj] <;> omega
      have hsh_lt : ∀ i, i < n - 1 → shift i < n := fun i hi => by
        dsimp only [shift]; by_cases h : i < i0 <;> simp [h] <;> omega
      have hsh_ne : ∀ i, shift i ≠ i0 := fun i => by
        dsimp only [shift]; by_cases h : i < i0 <;> simp [h] <;> omega
      have htl := ih (fun p i => cov p (shift i)) (n - 1)
        (fun p hp i j hij hjn => hDisj p (List.Mem.tail hd hp) (shift i) (shift j) (hsh_mono i j hij) (hsh_lt j hjn))
        (fun i hi => by
          rcases hall (shift i) (hsh_lt i hi) with ⟨p, hmem, hcov⟩
          cases hmem with
          | head =>
            have hne := hsh_ne i
            by_cases hlt : shift i < i0
            · exact False.elim (hDisj hd (List.Mem.head tl) (shift i) i0 hlt hi0_lt hcov hi0_cov)
            · exact False.elim (hDisj hd (List.Mem.head tl) i0 (shift i) (by omega) (hsh_lt i hi) hi0_cov hcov)
          | tail _ hp => exact ⟨p, hp, hcov⟩)
      simp only [List.length_cons]; omega

-- =============================================================================
-- Executable Flat `FusedDetLCRangeTable` (`evalFlatDAG`) & Generic `Ω(2^k)` Lower Bound
-- =============================================================================

def cacheGet : List (List MergedBitPiece) → Nat → List MergedBitPiece
  | [], _ => []
  | hd :: _, 0 => hd
  | _ :: tl, n + 1 => cacheGet tl n

def cacheInsert : List (List MergedBitPiece) → Nat → MergedBitPiece → List (List MergedBitPiece)
  | [], 0, pc => [[pc]]
  | [], n + 1, pc => [] :: cacheInsert [] n pc
  | hd :: tl, 0, pc => (pc :: hd) :: tl
  | hd :: tl, n + 1, pc => hd :: cacheInsert tl n pc

theorem cacheGet_insert (bs : List (List MergedBitPiece)) (v : Nat) (pc : MergedBitPiece) (w : Nat) :
    cacheGet (cacheInsert bs v pc) w = if w = v then pc :: cacheGet bs w else cacheGet bs w := by
  induction v generalizing bs w with
  | zero =>
    cases bs with
    | nil =>
      cases w with
      | zero => rw [if_pos rfl]; rfl
      | succ w' => rw [if_neg (Nat.succ_ne_zero w')]; rfl
    | cons hd tl =>
      cases w with
      | zero => rw [if_pos rfl]; rfl
      | succ w' => rw [if_neg (Nat.succ_ne_zero w')]; rfl
  | succ v' ih =>
    cases bs with
    | nil =>
      cases w with
      | zero => rw [if_neg (Nat.zero_ne_add_one v')]; rfl
      | succ w' =>
        change cacheGet (cacheInsert [] v' pc) w' = _
        rw [ih [] w']
        by_cases hwv : w' = v'
        · subst hwv; rw [if_pos rfl, if_pos rfl]; rfl
        · rw [if_neg hwv, if_neg (by omega)]; rfl
    | cons hd tl =>
      cases w with
      | zero => rw [if_neg (Nat.zero_ne_add_one v')]; rfl
      | succ w' =>
        change cacheGet (cacheInsert tl v' pc) w' = _
        rw [ih tl w']
        by_cases hwv : w' = v'
        · subst hwv; rw [if_pos rfl, if_pos rfl]; rfl
        · rw [if_neg hwv, if_neg (by omega)]; rfl

structure DAGCache where
  buckets : List (List MergedBitPiece)

def DAGCache.get (c : DAGCache) (v : Nat) : List MergedBitPiece := cacheGet c.buckets v

instance : CoeFun DAGCache (fun _ => Nat → List MergedBitPiece) where
  coe := DAGCache.get

def emptyCache : DAGCache := ⟨[]⟩
def insertAt (c : DAGCache) (v : Nat) (pc : MergedBitPiece) : DAGCache := ⟨cacheInsert c.buckets v pc⟩

theorem emptyCache_apply (v : Nat) : emptyCache v = [] := rfl
theorem insertAt_apply (c : DAGCache) (v : Nat) (pc : MergedBitPiece) (w : Nat) :
    (insertAt c v pc) w = if w = v then pc :: c w else c w := cacheGet_insert c.buckets v pc w

def findCoveringPiece (pcs : List MergedBitPiece) (x : Dyad) : Option MergedBitPiece :=
  match pcs with
  | [] => none
  | pc :: rest => if pc.inDomBool x then some pc else findCoveringPiece rest x

theorem findCoveringPiece_some {pcs : List MergedBitPiece} {x : Dyad} {pc : MergedBitPiece}
    (h : findCoveringPiece pcs x = some pc) : pc ∈ pcs ∧ pc.InDom x := by
  induction pcs with
  | nil => cases h
  | cons hd tl ih =>
    unfold findCoveringPiece at h
    cases hb : hd.inDomBool x with
    | true =>
      rw [hb] at h; simp only [ite_true, Option.some.injEq] at h; subst h
      exact ⟨List.Mem.head tl, (MergedBitPiece.inDomBool_true_iff hd x).mp hb⟩
    | false =>
      rw [hb] at h; simp only [Bool.false_eq_true, ite_false] at h
      have ⟨hm, hd'⟩ := ih h; exact ⟨List.Mem.tail hd hm, hd'⟩

theorem findCoveringPiece_none_of_all_not {pcs : List MergedBitPiece} {x : Dyad}
    (h : ∀ pc ∈ pcs, ¬ pc.InDom x) : findCoveringPiece pcs x = none := by
  cases hf : findCoveringPiece pcs x with
  | none => rfl
  | some pc => have ⟨hm, hd⟩ := findCoveringPiece_some hf; exact False.elim (h pc hm hd)

def maxWidth (c : DAGCache) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.max (maxWidth c n) (c n).length

def totalCacheEntries (c : DAGCache) : Nat → Nat
  | 0 => 0
  | n + 1 => totalCacheEntries c n + (c n).length

theorem width_le_maxWidth (c : DAGCache) : ∀ n v, v < n → (c v).length ≤ maxWidth c n := by
  intro n; induction n with
  | zero => intro _ hv; exact False.elim (Nat.not_lt_zero _ hv)
  | succ m ih =>
    intro v hv; unfold maxWidth
    by_cases hvm : v = m
    · subst hvm; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih v (by omega)) (Nat.le_max_left _ _)

theorem maxWidth_le_of_all_le (c : DAGCache) (B : Nat) :
    ∀ n, (∀ v, v < n → (c v).length ≤ B) → maxWidth c n ≤ B := by
  intro n; induction n with
  | zero => intro _; exact Nat.zero_le B
  | succ m ih =>
    intro hall; unfold maxWidth
    exact Nat.max_le.mpr ⟨ih (fun v hv => hall v (Nat.lt_trans hv (Nat.lt_succ_self m))), hall m (Nat.lt_succ_self m)⟩

theorem totalCacheEntries_empty (n : Nat) : totalCacheEntries emptyCache n = 0 := by
  induction n with | zero => rfl | succ m ih => change totalCacheEntries emptyCache m + 0 = 0; omega

theorem totalCacheEntries_insertAt_eq_of_le (c : DAGCache) (v : Nat) (p : MergedBitPiece) :
    ∀ k, k ≤ v → totalCacheEntries (insertAt c v p) k = totalCacheEntries c k := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k' ih =>
    intro hk
    change totalCacheEntries (insertAt c v p) k' + (insertAt c v p k').length = totalCacheEntries c k' + (c k').length
    rw [ih (by omega)]; rw [insertAt_apply]; simp [show k' ≠ v by omega]

theorem totalCacheEntries_insertAt_le (c : DAGCache) (v : Nat) (p : MergedBitPiece) :
    ∀ n, totalCacheEntries (insertAt c v p) n ≤ totalCacheEntries c n + 1 := by
  intro n; induction n with
  | zero => exact Nat.zero_le 1
  | succ m ih =>
    change totalCacheEntries (insertAt c v p) m + (insertAt c v p m).length ≤ totalCacheEntries c m + (c m).length + 1
    by_cases hmv : m = v
    · subst hmv; rw [totalCacheEntries_insertAt_eq_of_le c m p m (Nat.le_refl m)]
      rw [insertAt_apply]; simp only [ite_true, List.length_cons]; omega
    · have hEq : insertAt c v p m = c m := by rw [insertAt_apply]; simp [hmv]
      rw [hEq]; omega

theorem totalCacheEntries_insertAt_empty (v : Nat) (pc : MergedBitPiece) (n : Nat) :
    totalCacheEntries (insertAt emptyCache v pc) n ≤ 1 := by
  have h1 := totalCacheEntries_insertAt_le emptyCache v pc n
  rw [totalCacheEntries_empty n] at h1; omega

theorem totalCacheEntries_insertAt_two (v1 v2 : Nat) (p1 p2 : MergedBitPiece) (_ : v1 ≠ v2) (n : Nat) :
    totalCacheEntries (insertAt (insertAt emptyCache v1 p1) v2 p2) n ≤ 2 := by
  have h1 := totalCacheEntries_insertAt_le (insertAt emptyCache v1 p1) v2 p2 n
  have h2 := totalCacheEntries_insertAt_empty v1 p1 n; omega

def CacheSound (dag : List DAGGate) (c : DAGCache) : Prop :=
  ∀ v, v < dag.length → ∀ pc ∈ c v, pc.Sound (evalDAG dag v)

def CacheExtends (c1 c2 : DAGCache) : Prop := ∀ v pc, pc ∈ c1 v → pc ∈ c2 v

theorem cacheSound_empty (dag : List DAGGate) : CacheSound dag emptyCache := fun _ _ _ h => by cases h
theorem cacheExtends_refl (c : DAGCache) : CacheExtends c c := fun _ _ h => h
theorem cacheExtends_trans {c1 c2 c3 : DAGCache} (h12 : CacheExtends c1 c2) (h23 : CacheExtends c2 c3) :
    CacheExtends c1 c3 := fun v pc h => h23 v pc (h12 v pc h)

theorem cacheExtends_insertAt (c : DAGCache) (v : Nat) (pc : MergedBitPiece) :
    CacheExtends c (insertAt c v pc) := fun w p hp => by
  rw [insertAt_apply]; by_cases hwv : w = v
  · subst hwv; simp [hp]
  · simp [hwv, hp]

theorem cacheSound_insertAt {dag : List DAGGate} {c : DAGCache} {v : Nat} {pc : MergedBitPiece}
    (hc : CacheSound dag c) (hp : pc.Sound (evalDAG dag v)) : CacheSound dag (insertAt c v pc) := by
  intro w hw p hm; rw [insertAt_apply] at hm
  by_cases hwv : w = v
  · subst hwv; simp only [ite_true, List.mem_cons] at hm
    cases hm with | inl heq => subst heq; exact hp | inr htail => exact hc w hw p htail
  · simp only [hwv, ite_false] at hm; exact hc w hw p hm

structure FlatEvalRes where
  piece  : MergedBitPiece
  out    : Dyad
  cache  : DAGCache
  ops    : Nat
  misses : Nat

def evalFlatDAG (dag : List DAGGate) : Nat → DAGCache → Nat → Dyad → FlatEvalRes
  | 0, c, _, x => ⟨MergedBitPiece.pieceId, x, c, 1, 0⟩
  | fuel + 1, c, v, x =>
    match findCoveringPiece (c v) x with
    | some pc => ⟨pc, pc.apply x, c, 1, 0⟩
    | none =>
      match dag.getD v .id with
      | .id => let pc := MergedBitPiece.pieceId; ⟨pc, pc.apply x, insertAt c v pc, 1, 1⟩
      | .genx => let pc := MergedBitPiece.pieceGenx x; ⟨pc, pc.apply x, insertAt c v pc, 1, 1⟩
      | .genX => let pc := MergedBitPiece.pieceGenX x; ⟨pc, pc.apply x, insertAt c v pc, 1, 1⟩
      | .lift u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceLiftLow; ⟨pc, pc.apply x, insertAt c v pc, 1, 1⟩
        else
          let r1 := evalFlatDAG dag fuel c u (Dyad.subOne x)
          let pc := MergedBitPiece.liftPiece r1.piece
          ⟨pc, pc.apply x, insertAt r1.cache v pc, 1 + r1.ops, 1 + r1.misses⟩
      | .cat u w =>
        let r1 := evalFlatDAG dag fuel c u x
        let r2 := evalFlatDAG dag fuel r1.cache w r1.out
        let pc := MergedBitPiece.comp r1.piece r2.piece
        ⟨pc, r2.out, insertAt r2.cache v pc, 1 + r1.ops + r2.ops, 1 + r1.misses + r2.misses⟩

theorem evalFlatDAG_cat_miss (dag : List DAGGate) (f : Nat) (c : DAGCache) (v u w : Nat) (x : Dyad)
    (hm : findCoveringPiece (c v) x = none) (hg : dag.getD v .id = .cat u w) :
    evalFlatDAG dag (f + 1) c v x =
      let r1 := evalFlatDAG dag f c u x
      let r2 := evalFlatDAG dag f r1.cache w r1.out
      let pc := MergedBitPiece.comp r1.piece r2.piece
      ⟨pc, r2.out, insertAt r2.cache v pc, 1 + r1.ops + r2.ops, 1 + r1.misses + r2.misses⟩ := by
  dsimp only [evalFlatDAG]; rw [hm, hg]

theorem evalFlatDAG_preserves_gt (dag : List DAGGate) (hwf : DAGWF dag) :
    ∀ fuel c v x w, v < dag.length → v < w → (evalFlatDAG dag fuel c v x).cache w = c w := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ f ih =>
    intro c v x w hv hvw; unfold evalFlatDAG
    cases findCoveringPiece (c v) x with
    | some _ => rfl
    | none =>
      have hg := hwf v hv; have hne : w ≠ v := by omega
      cases hgd : dag.getD v .id with
      | id => rw [insertAt_apply]; simp [hne]
      | genx => rw [insertAt_apply]; simp [hne]
      | genX => rw [insertAt_apply]; simp [hne]
      | lift u =>
        rw [hgd] at hg; dsimp only at hg ⊢
        cases Dyad.leb x Dyad.one with
        | true => simp only [ite_true]; rw [insertAt_apply]; simp [hne]
        | false =>
          simp only [Bool.false_eq_true, ite_false]; rw [insertAt_apply]; simp only [hne, ite_false]
          exact ih c u (Dyad.subOne x) w (Nat.lt_trans hg hv) (Nat.lt_trans hg hvw)
      | cat u v' =>
        rw [hgd] at hg; dsimp only at hg ⊢
        rw [insertAt_apply]; simp only [hne, ite_false]
        have h1 := ih c u x w (Nat.lt_trans hg.1 hv) (Nat.lt_trans hg.1 hvw)
        have h2 := ih (evalFlatDAG dag f c u x).cache v' (evalFlatDAG dag f c u x).out w
          (Nat.lt_trans hg.2 hv) (Nat.lt_trans hg.2 hvw)
        rw [h2, h1]

theorem evalFlatDAG_spec (dag : List DAGGate) (hwf : DAGWF dag) :
    ∀ fuel c v x, v < dag.length → v < fuel → Dyad.Lt Dyad.zero x → CacheSound dag c →
      let res := evalFlatDAG dag fuel c v x
      res.piece.InDom x ∧ res.piece.Sound (evalDAG dag v) ∧ Dyad.Eqv res.out ((evalDAG dag v).fwd x) ∧
      res.piece ∈ res.cache v ∧ CacheSound dag res.cache ∧ CacheExtends c res.cache ∧ 1 ≤ res.ops := by
  intro fuel; induction fuel with
  | zero => intro _ v _ _ hf; exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    intro c v x hv hf hx hc; unfold evalFlatDAG
    cases hfind : findCoveringPiece (c v) x with
    | some pc =>
      dsimp only; have ⟨hmem, hdom⟩ := findCoveringPiece_some hfind; have hs := hc v hv pc hmem
      exact ⟨hdom, hs, Dyad.eqv_symm (hs x hdom), hmem, hc, cacheExtends_refl c, Nat.le_refl 1⟩
    | none =>
      dsimp only; have hgate := hwf v hv; have hev := evalDAG_unfold dag hwf v hv
      cases hgd : dag.getD v .id with
      | id =>
        rw [hgd] at hev; dsimp only at hev ⊢; rw [hev]
        have hdom : MergedBitPiece.pieceId.InDom x := ⟨hx, trivial⟩
        refine ⟨hdom, MergedBitPiece.pieceId_sound, Dyad.eqv_symm (MergedBitPiece.pieceId_sound x hdom),
                by rw [insertAt_apply]; simp, cacheSound_insertAt hc (hev ▸ MergedBitPiece.pieceId_sound),
                cacheExtends_insertAt c v _, Nat.le_refl 1⟩
      | genx =>
        rw [hgd] at hev; dsimp only at hev ⊢; rw [hev]; unfold MergedBitPiece.pieceGenx
        cases hle : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hdom : MergedBitPiece.pieceGenxLow.InDom x := ⟨hx, Dyad.leb_true_iff.mp hle⟩
          refine ⟨hdom, MergedBitPiece.pieceGenxLow_sound, Dyad.eqv_symm (MergedBitPiece.pieceGenxLow_sound x hdom),
                  by rw [insertAt_apply]; simp, cacheSound_insertAt hc (hev ▸ MergedBitPiece.pieceGenxLow_sound),
                  cacheExtends_insertAt c v _, Nat.le_refl 1⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hdom : MergedBitPiece.pieceGenxHigh.InDom x := ⟨Dyad.leb_false_iff.mp hle, trivial⟩
          refine ⟨hdom, MergedBitPiece.pieceGenxHigh_sound, Dyad.eqv_symm (MergedBitPiece.pieceGenxHigh_sound x hdom),
                  by rw [insertAt_apply]; simp, cacheSound_insertAt hc (hev ▸ MergedBitPiece.pieceGenxHigh_sound),
                  cacheExtends_insertAt c v _, Nat.le_refl 1⟩
      | genX =>
        rw [hgd] at hev; dsimp only at hev ⊢; rw [hev]; unfold MergedBitPiece.pieceGenX
        cases hle : Dyad.leb x Dyad.two with
        | true =>
          simp only [ite_true]
          have hdom : MergedBitPiece.pieceGenXLow.InDom x := ⟨hx, Dyad.leb_true_iff.mp hle⟩
          refine ⟨hdom, MergedBitPiece.pieceGenXLow_sound, Dyad.eqv_symm (MergedBitPiece.pieceGenXLow_sound x hdom),
                  by rw [insertAt_apply]; simp, cacheSound_insertAt hc (hev ▸ MergedBitPiece.pieceGenXLow_sound),
                  cacheExtends_insertAt c v _, Nat.le_refl 1⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hdom : MergedBitPiece.pieceGenXHigh.InDom x := ⟨Dyad.leb_false_iff.mp hle, trivial⟩
          refine ⟨hdom, MergedBitPiece.pieceGenXHigh_sound, Dyad.eqv_symm (MergedBitPiece.pieceGenXHigh_sound x hdom),
                  by rw [insertAt_apply]; simp, cacheSound_insertAt hc (hev ▸ MergedBitPiece.pieceGenXHigh_sound),
                  cacheExtends_insertAt c v _, Nat.le_refl 1⟩
      | lift u =>
        rw [hgd] at hgate hev; dsimp only at hev ⊢; rw [hev]
        cases hle : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hdom : MergedBitPiece.pieceLiftLow.InDom x := ⟨hx, Dyad.leb_true_iff.mp hle⟩
          refine ⟨hdom, MergedBitPiece.pieceLiftLow_sound _, Dyad.eqv_symm (MergedBitPiece.pieceLiftLow_sound _ x hdom),
                  by rw [insertAt_apply]; simp, cacheSound_insertAt hc (hev ▸ MergedBitPiece.pieceLiftLow_sound _),
                  cacheExtends_insertAt c v _, Nat.le_refl 1⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hgt1 := Dyad.leb_false_iff.mp hle
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            unfold Dyad.Lt Dyad.one at hgt1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hgt1 ⊢; omega
          have hr1 := ih c u (Dyad.subOne x) (Nat.lt_trans hgate hv) (by omega) hsub_pos hc
          generalize hr1eq : evalFlatDAG dag f c u (Dyad.subOne x) = r1 at hr1 ⊢
          rcases hr1 with ⟨hdom1, hs1, _, _, hc1, hext1, _⟩
          have hdom := MergedBitPiece.liftPiece_inDom hgt1 hdom1
          have hs := MergedBitPiece.liftPiece_sound hs1
          refine ⟨hdom, hs, Dyad.eqv_symm (hs x hdom), by rw [insertAt_apply]; simp,
                  cacheSound_insertAt hc1 (hev ▸ hs),
                  cacheExtends_trans hext1 (cacheExtends_insertAt r1.cache v _), by omega⟩
      | cat u w =>
        rw [hgd] at hgate hev; dsimp only at hev ⊢; rw [hev]
        have hr1 := ih c u x (Nat.lt_trans hgate.1 hv) (by omega) hx hc
        generalize hr1eq : evalFlatDAG dag f c u x = r1 at hr1 ⊢
        rcases hr1 with ⟨hdom1, hs1, hout1, _, hc1, hext1, _⟩
        have hr1_pos : Dyad.Lt Dyad.zero r1.out :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout1)).mp (evalDAGAux_pos dag (u + 1) u x hx)
        have hr2 := ih r1.cache w r1.out (Nat.lt_trans hgate.2 hv) (by omega) hr1_pos hc1
        generalize hr2eq : evalFlatDAG dag f r1.cache w r1.out = r2 at hr2 ⊢
        rcases hr2 with ⟨hdom2, hs2, hout2, _, hc2, hext2, _⟩
        have hdom1_app : Dyad.Eqv r1.out (r1.piece.apply x) := Dyad.eqv_trans hout1 (hs1 x hdom1)
        have hdom : (MergedBitPiece.comp r1.piece r2.piece).InDom x :=
          (MergedBitPiece.comp_inDom_iff r1.piece r2.piece x).mpr ⟨hdom1, (r2.piece.inDom_congr hdom1_app).mp hdom2⟩
        have hs := MergedBitPiece.comp_sound hs1 hs2
        refine ⟨hdom, hs, Dyad.eqv_trans hout2 ((evalDAG dag w).congr hout1), by rw [insertAt_apply]; simp,
                cacheSound_insertAt hc2 (hev ▸ hs),
                cacheExtends_trans hext1 (cacheExtends_trans hext2 (cacheExtends_insertAt r2.cache v _)), by omega⟩

/-- Generic cache-freshness invariant for ANY squaring tower `iterG 0 .. iterG k`. -/
def GenIterUncached (iterG : Nat → Nat) (pt : Nat → Dyad) (k : Nat) (c : DAGCache) (r : Nat) : Prop :=
  ∀ m, m ≤ k → ∀ pc ∈ c (iterG m), ∀ i, r ≤ i → i < 2 ^ k → ¬ pc.InDom (pt i)

/-- **GENERIC `Ω(2^k)` FLAT `FusedDetLCRangeTable` LOWER BOUND THEOREM (`flatDAG_generic_iterPow2_exp_lower`)**:
    Applies uniformly to BOTH `altHeteroCombDAG k` (heterogeneous 2-phase) AND `combShiftDAG k`
    (homogeneous 1-phase)! Whenever a well-formed DAG has a `stepG = cat combG shiftG` and a
    `k`-level squaring tower `iterG 0 = stepG`, `iterG (j+1) = cat (iterG j) (iterG j)` whose orbit
    `pt 0, ..., pt (2^k)` satisfies soundness-only non-collinearity on `stepG` AND `combG`,
    flat `evalFlatDAG` unconditionally incurs `W_flat ≥ 2^k`, `ops_flat ≥ 2^k`, `misses_flat ≥ 2^k`! -/
theorem flatDAG_generic_iterPow2_exp_lower
    (dag : List DAGGate) (hwf : DAGWF dag) (k : Nat)
    (combG shiftG : Nat) (iterG : Nat → Nat) (pt : Nat → Dyad)
    (hLen : ∀ j, j ≤ k → iterG j < dag.length)
    (hMono : ∀ j, j < k → iterG j < iterG (j + 1))
    (hStepGate : dag.getD (iterG 0) .id = .cat combG shiftG)
    (hIterGate : ∀ j, j < k → dag.getD (iterG (j + 1)) .id = .cat (iterG j) (iterG j))
    (hPtPos : ∀ r, Dyad.Lt Dyad.zero (pt r))
    (hOrbit : ∀ j r, j ≤ k → r + 2 ^ j ≤ 2 ^ k →
      Dyad.Eqv ((evalDAG dag (iterG j)).fwd (pt r)) (pt (r + 2 ^ j)))
    (hNoStep : ∀ r1 r2, r1 < r2 → r2 < 2 ^ k →
      ∀ pc : MergedBitPiece, pc.Sound (evalDAG dag (iterG 0)) → pc.InDom (pt r1) → pc.InDom (pt r2) → False)
    (hNoComb : ∀ r1 r2, r1 < r2 → r2 < 2 ^ k →
      ∀ pc : MergedBitPiece, pc.Sound (evalDAG dag combG) → pc.InDom (pt r1) → pc.InDom (pt r2) → False) :
    let res := evalFlatDAG dag dag.length emptyCache (iterG k) (pt 0)
    Dyad.Eqv res.out (pt (2 ^ k)) ∧
    2 ^ k ≤ (res.cache combG).length ∧
    2 ^ k ≤ (res.cache (iterG 0)).length ∧
    2 ^ k ≤ maxWidth res.cache dag.length ∧
    2 ^ k ≤ res.ops ∧
    2 ^ k ≤ res.misses := by
  have hStepWF := hwf (iterG 0) (hLen 0 (Nat.zero_le k))
  rw [hStepGate] at hStepWF
  have hCombLt : combG < iterG 0 := hStepWF.1
  have hShiftLt : shiftG < iterG 0 := hStepWF.2
  have hIterMono : ∀ a b, a < b → b ≤ k → iterG a < iterG b := by
    intro a b hab hb
    induction b with
    | zero => exact False.elim (Nat.not_lt_zero _ hab)
    | succ m ih =>
      by_cases ham : a = m
      · rw [ham]; exact hMono m (by omega)
      · exact Nat.lt_trans (ih (by omega) (by omega)) (hMono m (by omega))
  have hInd : ∀ (j fuel r : Nat) (c : DAGCache) (x : Dyad),
      j ≤ k → iterG j < fuel → r + 2 ^ j ≤ 2 ^ k →
      Dyad.Eqv x (pt r) → CacheSound dag c → GenIterUncached iterG pt k c r →
      let res := evalFlatDAG dag fuel c (iterG j) x
      Dyad.Eqv res.out (pt (r + 2 ^ j)) ∧
      (∀ i, r < i → i < 2 ^ k → ¬ res.piece.InDom (pt i)) ∧
      (∀ i, i < 2 ^ j → ∃ pc ∈ res.cache (iterG 0), pc.InDom (pt (r + i))) ∧
      (∀ i, i < 2 ^ j → ∃ pc ∈ res.cache combG, pc.InDom (pt (r + i))) ∧
      2 ^ j ≤ res.ops ∧ 2 ^ j ≤ res.misses ∧
      CacheSound dag res.cache ∧ CacheExtends c res.cache ∧
      GenIterUncached iterG pt k res.cache (r + 2 ^ j) := by
    intro j
    induction j with
    | zero =>
      intro fuel r c x _ hf hr hx hc hunc
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ hf)
      | succ f =>
        have hxpos : Dyad.Lt Dyad.zero x := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hx)).mp (hPtPos r)
        have hmiss : findCoveringPiece (c (iterG 0)) x = none :=
          findCoveringPiece_none_of_all_not (fun pc hm hd =>
            hunc 0 (Nat.zero_le k) pc hm r (Nat.le_refl r) (by simp at hr; omega) ((pc.inDom_congr hx).mp hd))
        have hsp := evalFlatDAG_spec dag hwf (f + 1) c (iterG 0) x (hLen 0 (Nat.zero_le k)) hf hxpos hc
        have hunf := evalFlatDAG_cat_miss dag f c (iterG 0) combG shiftG x hmiss hStepGate
        have hr1 := evalFlatDAG_spec dag hwf f c combG x (Nat.lt_trans hCombLt (hLen 0 (Nat.zero_le k))) (by omega) hxpos hc
        let r1 := evalFlatDAG dag f c combG x
        have hr1_pos : Dyad.Lt Dyad.zero r1.out :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hr1.2.2.1)).mp (evalDAGAux_pos dag (combG + 1) combG x hxpos)
        have hr2 := evalFlatDAG_spec dag hwf f r1.cache shiftG r1.out
          (Nat.lt_trans hShiftLt (hLen 0 (Nat.zero_le k))) (by omega) hr1_pos hr1.2.2.2.2.1
        let r2 := evalFlatDAG dag f r1.cache shiftG r1.out
        let res := evalFlatDAG dag (f + 1) c (iterG 0) x
        have hout : Dyad.Eqv res.out (pt (r + 1)) :=
          Dyad.eqv_trans hsp.2.2.1 (Dyad.eqv_trans ((evalDAG dag (iterG 0)).congr hx) (hOrbit 0 r (Nat.zero_le k) hr))
        have hno2 : ∀ i, r < i → i < 2 ^ k → ¬ res.piece.InDom (pt i) := fun i hri hik hd =>
          hNoStep r i hri hik res.piece hsp.2.1 ((res.piece.inDom_congr hx).mp hsp.1) hd
        have hcov_step : ∀ i, i < 2 ^ 0 → ∃ pc ∈ res.cache (iterG 0), pc.InDom (pt (r + i)) := by
          intro i hi; have hi0 : i = 0 := by simp at hi; omega
          subst hi0; rw [Nat.add_zero]; exact ⟨res.piece, hsp.2.2.2.1, (res.piece.inDom_congr hx).mp hsp.1⟩
        have hcov_comb : ∀ i, i < 2 ^ 0 → ∃ pc ∈ res.cache combG, pc.InDom (pt (r + i)) := by
          intro i hi; have hi0 : i = 0 := by simp at hi; omega
          subst hi0; rw [Nat.add_zero]
          have hm2 : r1.piece ∈ r2.cache combG := hr2.2.2.2.2.2.1 combG r1.piece hr1.2.2.2.1
          have hm3 : r1.piece ∈ res.cache combG := by
            dsimp only [res]; rw [hunf]; dsimp only
            exact cacheExtends_insertAt r2.cache (iterG 0) _ combG r1.piece hm2
          exact ⟨r1.piece, hm3, (r1.piece.inDom_congr hx).mp hr1.1⟩
        have hunc' : GenIterUncached iterG pt k res.cache (r + 2 ^ 0) := by
          intro m hm pc hmem i hi hik hdom
          dsimp only [res] at hmem; rw [hunf] at hmem; dsimp only at hmem; rw [insertAt_apply] at hmem
          cases m with
          | zero =>
            simp only [ite_true, List.mem_cons] at hmem
            cases hmem with
            | inl heq =>
              have hres_pc : res.piece = MergedBitPiece.comp r1.piece r2.piece := by dsimp only [res]; rw [hunf]
              rw [← hres_pc] at heq; subst heq; exact hno2 i (by simp at hi; omega) hik hdom
            | inr htail =>
              have hp2 := evalFlatDAG_preserves_gt dag hwf f r1.cache shiftG r1.out (iterG 0)
                (Nat.lt_trans hShiftLt (hLen 0 (Nat.zero_le k))) hShiftLt
              have hp1 := evalFlatDAG_preserves_gt dag hwf f c combG x (iterG 0)
                (Nat.lt_trans hCombLt (hLen 0 (Nat.zero_le k))) hCombLt
              rw [hp2, hp1] at htail
              exact hunc 0 hm pc htail i (by simp at hi; omega) hik hdom
          | succ m' =>
            have hgt0 : iterG 0 < iterG (m' + 1) := hIterMono 0 (m' + 1) (Nat.zero_lt_succ m') hm
            have hne : iterG (m' + 1) ≠ iterG 0 := by omega
            simp only [hne, ite_false] at hmem
            have hp2 := evalFlatDAG_preserves_gt dag hwf f r1.cache shiftG r1.out (iterG (m' + 1))
              (Nat.lt_trans hShiftLt (hLen 0 (Nat.zero_le k))) (Nat.lt_trans hShiftLt hgt0)
            have hp1 := evalFlatDAG_preserves_gt dag hwf f c combG x (iterG (m' + 1))
              (Nat.lt_trans hCombLt (hLen 0 (Nat.zero_le k))) (Nat.lt_trans hCombLt hgt0)
            rw [hp2, hp1] at hmem
            exact hunc (m' + 1) hm pc hmem i (by simp at hi; omega) hik hdom
        exact ⟨hout, hno2, hcov_step, hcov_comb,
               by rw [hunf]; change 2 ^ 0 ≤ 1 + r1.ops + r2.ops; omega,
               by rw [hunf]; change 2 ^ 0 ≤ 1 + r1.misses + r2.misses; omega,
               hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hunc'⟩
    | succ m ih =>
      intro fuel r c x hm hf hr hx hc hunc
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ hf)
      | succ f =>
        have hxpos : Dyad.Lt Dyad.zero x := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hx)).mp (hPtPos r)
        have hpow_pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
        have hr_lt : r < 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two] at hr; omega
        have hmiss : findCoveringPiece (c (iterG (m + 1))) x = none :=
          findCoveringPiece_none_of_all_not (fun pc hmem hd =>
            hunc (m + 1) hm pc hmem r (Nat.le_refl r) hr_lt ((pc.inDom_congr hx).mp hd))
        have hgd := hIterGate m (by omega)
        have hsp := evalFlatDAG_spec dag hwf (f + 1) c (iterG (m + 1)) x (hLen (m + 1) hm) hf hxpos hc
        have hunf := evalFlatDAG_cat_miss dag f c (iterG (m + 1)) (iterG m) (iterG m) x hmiss hgd
        have hlt_m := hMono m (by omega)
        have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
        have hr1 := ih f r c x (by omega) (by omega) (by omega) hx hc hunc
        let r1 := evalFlatDAG dag f c (iterG m) x
        rcases hr1 with ⟨hout1, hno1, hst1, hcb1, hops1, hmis1, hc1, hext1, hunc1⟩
        have hr2 := ih f (r + 2 ^ m) r1.cache r1.out (by omega) (by omega) (by omega) hout1 hc1 hunc1
        let r2 := evalFlatDAG dag f r1.cache (iterG m) r1.out
        rcases hr2 with ⟨hout2, _, hst2, hcb2, hops2, hmis2, hc2, hext2, hunc2⟩
        let res := evalFlatDAG dag (f + 1) c (iterG (m + 1)) x
        have hout : Dyad.Eqv res.out (pt (r + 2 ^ (m + 1))) := by
          dsimp only [res]; rw [hunf]; dsimp only; rw [h2m, ← Nat.add_assoc]; exact hout2
        have hno2 : ∀ i, r < i → i < 2 ^ k → ¬ res.piece.InDom (pt i) := fun i hri hik hd => by
          dsimp only [res] at hd; rw [hunf] at hd; dsimp only at hd
          exact hno1 i hri hik ((MergedBitPiece.comp_inDom_iff r1.piece r2.piece (pt i)).mp hd).1
        have hcov_step : ∀ i, i < 2 ^ (m + 1) → ∃ pc ∈ res.cache (iterG 0), pc.InDom (pt (r + i)) := by
          intro i hi; dsimp only [res]; rw [hunf]; dsimp only
          by_cases him : i < 2 ^ m
          · rcases hst1 i him with ⟨pc, hm1, hd1⟩
            exact ⟨pc, cacheExtends_insertAt r2.cache (iterG (m + 1)) _ (iterG 0) pc (hext2 (iterG 0) pc hm1), hd1⟩
          · rcases hst2 (i - 2 ^ m) (by omega) with ⟨pc, hm2, hd2⟩
            rw [show r + 2 ^ m + (i - 2 ^ m) = r + i by omega] at hd2
            exact ⟨pc, cacheExtends_insertAt r2.cache (iterG (m + 1)) _ (iterG 0) pc hm2, hd2⟩
        have hcov_comb : ∀ i, i < 2 ^ (m + 1) → ∃ pc ∈ res.cache combG, pc.InDom (pt (r + i)) := by
          intro i hi; dsimp only [res]; rw [hunf]; dsimp only
          by_cases him : i < 2 ^ m
          · rcases hcb1 i him with ⟨pc, hm1, hd1⟩
            exact ⟨pc, cacheExtends_insertAt r2.cache (iterG (m + 1)) _ combG pc (hext2 combG pc hm1), hd1⟩
          · rcases hcb2 (i - 2 ^ m) (by omega) with ⟨pc, hm2, hd2⟩
            rw [show r + 2 ^ m + (i - 2 ^ m) = r + i by omega] at hd2
            exact ⟨pc, cacheExtends_insertAt r2.cache (iterG (m + 1)) _ combG pc hm2, hd2⟩
        have hunc' : GenIterUncached iterG pt k res.cache (r + 2 ^ (m + 1)) := by
          intro m' hm' pc hmem i hi hik hd
          dsimp only [res] at hmem; rw [hunf] at hmem; dsimp only at hmem; rw [insertAt_apply] at hmem
          by_cases heqm : iterG m' = iterG (m + 1)
          · rw [heqm] at hmem; simp only [ite_true, List.mem_cons] at hmem
            cases hmem with
            | inl heqpc =>
              have hpc : res.piece = MergedBitPiece.comp r1.piece r2.piece := by dsimp only [res]; rw [hunf]
              rw [← hpc] at heqpc; subst heqpc; exact hno2 i (by omega) hik hd
            | inr htail => rw [← heqm] at htail; exact hunc2 m' hm' pc htail i (by omega) hik hd
          · simp only [heqm, ite_false] at hmem; exact hunc2 m' hm' pc hmem i (by omega) hik hd
        exact ⟨hout, hno2, hcov_step, hcov_comb,
               by rw [hunf, h2m]; change 2 ^ m + 2 ^ m ≤ 1 + (evalFlatDAG dag f c (iterG m) x).ops + (evalFlatDAG dag f r1.cache (iterG m) r1.out).ops; omega,
               by rw [hunf, h2m]; change 2 ^ m + 2 ^ m ≤ 1 + (evalFlatDAG dag f c (iterG m) x).misses + (evalFlatDAG dag f r1.cache (iterG m) r1.out).misses; omega,
               hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hunc'⟩
  dsimp only
  have h := hInd k dag.length 0 emptyCache (pt 0) (Nat.le_refl k) (hLen k (Nat.le_refl k))
    (by simp) (Dyad.eqv_refl _) (cacheSound_empty dag) (fun _ _ _ hm => by cases hm)
  rcases h with ⟨hout, _, hst, hcb, hops, hmis, hcs, _, _⟩
  rw [Nat.zero_add] at hout
  have hcomb_len : 2 ^ k ≤ ((evalFlatDAG dag dag.length emptyCache (iterG k) (pt 0)).cache combG).length := by
    apply list_length_ge_of_disjoint_covers _ (fun pc i => pc.inDomBool (pt i)) (2 ^ k)
    · intro p hp i j hij hjk hci hcj
      exact hNoComb i j hij hjk p (hcs combG (Nat.lt_trans hCombLt (hLen 0 (Nat.zero_le k))) p hp)
        ((MergedBitPiece.inDomBool_true_iff p (pt i)).mp hci) ((MergedBitPiece.inDomBool_true_iff p (pt j)).mp hcj)
    · intro i hi; rcases hcb i hi with ⟨p, hp, hd⟩; rw [Nat.zero_add] at hd
      exact ⟨p, hp, (MergedBitPiece.inDomBool_true_iff p (pt i)).mpr hd⟩
  have hstep_len : 2 ^ k ≤ ((evalFlatDAG dag dag.length emptyCache (iterG k) (pt 0)).cache (iterG 0)).length := by
    apply list_length_ge_of_disjoint_covers _ (fun pc i => pc.inDomBool (pt i)) (2 ^ k)
    · intro p hp i j hij hjk hci hcj
      exact hNoStep i j hij hjk p (hcs (iterG 0) (hLen 0 (Nat.zero_le k)) p hp)
        ((MergedBitPiece.inDomBool_true_iff p (pt i)).mp hci) ((MergedBitPiece.inDomBool_true_iff p (pt j)).mp hcj)
    · intro i hi; rcases hst i hi with ⟨p, hp, hd⟩; rw [Nat.zero_add] at hd
      exact ⟨p, hp, (MergedBitPiece.inDomBool_true_iff p (pt i)).mpr hd⟩
  exact ⟨hout, hcomb_len, hstep_len,
         Nat.le_trans hstep_len (width_le_maxWidth _ dag.length (iterG 0) (hLen 0 (Nat.zero_le k))),
         hops, hmis⟩

-- =============================================================================
-- Concrete Parametric Family 1: `altHeteroCombDAG k` (`m = 2` Alternating
-- Heterogeneous Comb of `2^k` Bumps `bumpPos` (`s = -1`) & `bumpNeg` (`s = +1`))
-- =============================================================================

def altxPow : Nat → Nat | 0 => 8 | j + 1 => 13 + 2 * j
def altXPow : Nat → Nat | 0 => 9 | j + 1 => 14 + 2 * j
def altCombLvl (m : Nat) : Nat → Nat | 0 => 12 | j + 1 => 13 + 2 * m + 3 * j + 2

def altCombRoot : Nat → Nat
  | 0 => 4
  | m + 1 => altCombLvl m m

def altStepGate : Nat → Nat
  | 0 => 13
  | m + 1 => 13 + 5 * m

def altIterGate (k : Nat) : Nat → Nat
  | 0 => altStepGate k
  | j + 1 => altStepGate k + j + 1

def altHeteroBaseGate : Nat → DAGGate
  | 0 => .genx | 1 => .genX | 2 => .lift 1 | 3 => .cat 0 2 | 4 => .lift 3
  | 5 => .lift 0 | 6 => .cat 5 1 | 7 => .lift 6 | 8 => .cat 0 0 | 9 => .cat 1 1
  | 10 => .cat 9 7 | 11 => .cat 10 8 | _ => .cat 4 11

def altHeteroGate : Nat → Nat → DAGGate
  | 0, i => if i < 13 then altHeteroBaseGate i else .cat 4 8
  | m + 1, i =>
    if i < 13 then altHeteroBaseGate i
    else if i < 13 + 2 * m then
      let d := i - 13; let j := d / 2
      if d % 2 = 0 then .cat (altxPow j) (altxPow j) else .cat (altXPow j) (altXPow j)
    else if i < 13 + 5 * m then
      let d := i - (13 + 2 * m); let j := d / 3; let r := d % 3
      if r = 0 then .cat (altXPow (j + 1)) (altCombLvl m j)
      else if r = 1 then .cat (13 + 2 * m + 3 * j) (altxPow (j + 1))
      else .cat (altCombLvl m j) (13 + 2 * m + 3 * j + 1)
    else if i = 13 + 5 * m then .cat (altCombLvl m m) 8
    else let j := i - (13 + 5 * m + 1); .cat (altIterGate (m + 1) j) (altIterGate (m + 1) j)

def altHeteroDAGLen : Nat → Nat
  | 0 => 14
  | m + 1 => 15 + 6 * m

/-- Explicit `O(k)`-gate Thompson-`F` DAG family `altHeteroCombDAG k` (`14` gates at `k=0`,
    `6*k + 9` gates at `k ≥ 1`) with `2^k` alternating non-conjugate bumps and `t = 2^k` steps! -/
def altHeteroCombDAG (k : Nat) : List DAGGate :=
  buildList (altHeteroGate k) (altHeteroDAGLen k)

theorem altHeteroCombDAG_length (k : Nat) : (altHeteroCombDAG k).length = altHeteroDAGLen k :=
  buildList_length (altHeteroGate k) (altHeteroDAGLen k)

theorem altHeteroCombDAG_getD (k i : Nat) (hi : i < altHeteroDAGLen k) :
    (altHeteroCombDAG k).getD i .id = altHeteroGate k i :=
  buildList_getD (altHeteroGate k) .id (altHeteroDAGLen k) i hi

theorem altHeteroGate_xPow (m j : Nat) (hj : j < m) :
    altHeteroGate (m + 1) (13 + 2 * j) = .cat (altxPow j) (altxPow j) := by
  dsimp only [altHeteroGate]
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), show (13 + 2 * j - 13) / 2 = j by omega]

theorem altHeteroGate_XPow (m j : Nat) (hj : j < m) :
    altHeteroGate (m + 1) (14 + 2 * j) = .cat (altXPow j) (altXPow j) := by
  dsimp only [altHeteroGate]
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), show (14 + 2 * j - 13) / 2 = j by omega]

theorem altHeteroGate_comb0 (m j : Nat) (hj : j < m) :
    altHeteroGate (m + 1) (13 + 2 * m + 3 * j) = .cat (altXPow (j + 1)) (altCombLvl m j) := by
  dsimp only [altHeteroGate]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega), show (13 + 2 * m + 3 * j - (13 + 2 * m)) / 3 = j by omega]

theorem altHeteroGate_comb1 (m j : Nat) (hj : j < m) :
    altHeteroGate (m + 1) (13 + 2 * m + 3 * j + 1) = .cat (13 + 2 * m + 3 * j) (altxPow (j + 1)) := by
  dsimp only [altHeteroGate]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), show (13 + 2 * m + 3 * j + 1 - (13 + 2 * m)) / 3 = j by omega]

theorem altHeteroGate_comb2 (m j : Nat) (hj : j < m) :
    altHeteroGate (m + 1) (13 + 2 * m + 3 * j + 2) = .cat (altCombLvl m j) (13 + 2 * m + 3 * j + 1) := by
  dsimp only [altHeteroGate]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), show (13 + 2 * m + 3 * j + 2 - (13 + 2 * m)) / 3 = j by omega]

theorem altHeteroGate_step (m : Nat) :
    altHeteroGate (m + 1) (13 + 5 * m) = .cat (altCombLvl m m) 8 := by
  dsimp only [altHeteroGate]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem altHeteroGate_iter (m j : Nat) :
    altHeteroGate (m + 1) (13 + 5 * m + j + 1) = .cat (altIterGate (m + 1) j) (altIterGate (m + 1) j) := by
  dsimp only [altHeteroGate]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show 13 + 5 * m + j + 1 - (13 + 5 * m + 1) = j by omega]

theorem altCombLvl_lt (m j : Nat) : altCombLvl m j < 13 + 2 * m + 3 * j := by
  cases j with | zero => dsimp only [altCombLvl]; omega | succ t => dsimp only [altCombLvl]; omega

theorem altHeteroBaseGate_wf (i : Nat) (hi : i < 13) :
    match altHeteroBaseGate i with
    | .id => True | .genx => True | .genX => True
    | .lift u => u < i | .cat u v => u < i ∧ v < i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · trivial
  · trivial
  · dsimp only [altHeteroBaseGate]; decide
  · dsimp only [altHeteroBaseGate]; decide
  · dsimp only [altHeteroBaseGate]; decide
  · dsimp only [altHeteroBaseGate]; decide
  · dsimp only [altHeteroBaseGate]; decide
  · dsimp only [altHeteroBaseGate]; decide
  · dsimp only [altHeteroBaseGate]; decide
  · dsimp only [altHeteroBaseGate]; decide
  · dsimp only [altHeteroBaseGate]; decide
  · dsimp only [altHeteroBaseGate]; decide
  · dsimp only [altHeteroBaseGate]; decide
  · exact False.elim (by omega)

theorem altHeteroCombDAG_wf (k : Nat) : DAGWF (altHeteroCombDAG k) := by
  intro i hi; rw [altHeteroCombDAG_length] at hi; rw [altHeteroCombDAG_getD k i hi]
  cases k with
  | zero =>
    dsimp only [altHeteroGate, altHeteroDAGLen] at hi ⊢
    by_cases h13 : i < 13
    · rw [if_pos h13]; exact altHeteroBaseGate_wf i h13
    · rw [if_neg h13]; dsimp only; exact ⟨by omega, by omega⟩
  | succ m =>
    dsimp only [altHeteroGate, altHeteroDAGLen] at hi ⊢
    by_cases h13 : i < 13
    · rw [if_pos h13]; exact altHeteroBaseGate_wf i h13
    · rw [if_neg h13]
      by_cases hp : i < 13 + 2 * m
      · rw [if_pos hp]
        have hx : altxPow ((i - 13) / 2) < 13 + 2 * ((i - 13) / 2) := by
          cases (i - 13) / 2 <;> dsimp only [altxPow] <;> omega
        have hX : altXPow ((i - 13) / 2) < 13 + 2 * ((i - 13) / 2) := by
          cases (i - 13) / 2 <;> dsimp only [altXPow] <;> omega
        by_cases hm : (i - 13) % 2 = 0
        · rw [if_pos hm]; dsimp only; exact ⟨by omega, by omega⟩
        · rw [if_neg hm]; dsimp only; exact ⟨by omega, by omega⟩
      · rw [if_neg hp]
        by_cases hc : i < 13 + 5 * m
        · rw [if_pos hc]
          let j := (i - (13 + 2 * m)) / 3
          have hX : altXPow (j + 1) < 13 + 2 * m := by dsimp only [altXPow, j]; omega
          have hx : altxPow (j + 1) < 13 + 2 * m := by dsimp only [altxPow, j]; omega
          have hcl := altCombLvl_lt m j
          by_cases hr0 : (i - (13 + 2 * m)) % 3 = 0
          · rw [if_pos hr0]; dsimp only [j] at hX hcl ⊢; exact ⟨by omega, by omega⟩
          · rw [if_neg hr0]
            by_cases hr1 : (i - (13 + 2 * m)) % 3 = 1
            · rw [if_pos hr1]; dsimp only [j] at hx ⊢; exact ⟨by omega, by omega⟩
            · rw [if_neg hr1]; dsimp only [j] at hcl ⊢; exact ⟨by omega, by omega⟩
        · rw [if_neg hc]
          by_cases hs : i = 13 + 5 * m
          · rw [if_pos hs]; have := altCombLvl_lt m m; dsimp only; exact ⟨by omega, by omega⟩
          · rw [if_neg hs]; dsimp only
            have hit : altIterGate (m + 1) (i - (13 + 5 * m + 1)) < i := by
              cases hsub : i - (13 + 5 * m + 1) <;> dsimp only [altIterGate, altStepGate] <;> omega
            exact ⟨hit, hit⟩

-- Semantic correspondence of `altHeteroCombDAG k` with `multiSlotCombHomeo [bumpPos, bumpNeg] 2`!

theorem altHeteroCombDAG_base_getD (k i : Nat) (hi : i < 13) :
    (altHeteroCombDAG k).getD i .id = altHeteroBaseGate i := by
  have hlt : i < altHeteroDAGLen k := by cases k <;> dsimp only [altHeteroDAGLen] <;> omega
  rw [altHeteroCombDAG_getD k i hlt]; cases k <;> dsimp only [altHeteroGate] <;> simp [hi]

theorem evalDAG_altHetero_base_le9 (k : Nat) :
    evalDAG (altHeteroCombDAG k) 4 = bumpPos ∧
    evalDAG (altHeteroCombDAG k) 7 = bumpNeg ∧
    evalDAG (altHeteroCombDAG k) 8 = DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx ∧
    evalDAG (altHeteroCombDAG k) 9 = DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX := by
  have hwf := altHeteroCombDAG_wf k
  have hlen := altHeteroCombDAG_length k
  have h13 : 13 ≤ altHeteroDAGLen k := by cases k <;> dsimp only [altHeteroDAGLen] <;> omega
  have hlt : ∀ i, i < 13 → i < (altHeteroCombDAG k).length := fun i hi => by rw [hlen]; omega
  have hg := altHeteroCombDAG_base_getD k
  have h0 : evalDAG (altHeteroCombDAG k) 0 = DyadHomeo.genx := by rw [evalDAG_unfold _ hwf 0 (hlt 0 (by decide)), hg 0 (by decide)]; rfl
  have h1 : evalDAG (altHeteroCombDAG k) 1 = DyadHomeo.genX := by rw [evalDAG_unfold _ hwf 1 (hlt 1 (by decide)), hg 1 (by decide)]; rfl
  have h2 : evalDAG (altHeteroCombDAG k) 2 = DyadHomeo.lift DyadHomeo.genX := by
    rw [evalDAG_unfold _ hwf 2 (hlt 2 (by decide)), hg 2 (by decide)]; dsimp only [altHeteroBaseGate]; rw [h1]
  have h3 : evalDAG (altHeteroCombDAG k) 3 = DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX) := by
    rw [evalDAG_unfold _ hwf 3 (hlt 3 (by decide)), hg 3 (by decide)]; dsimp only [altHeteroBaseGate]; rw [h0, h2]
  have h4 : evalDAG (altHeteroCombDAG k) 4 = bumpPos := by
    rw [evalDAG_unfold _ hwf 4 (hlt 4 (by decide)), hg 4 (by decide)]; dsimp only [altHeteroBaseGate]; rw [h3]; rfl
  have h5 : evalDAG (altHeteroCombDAG k) 5 = DyadHomeo.lift DyadHomeo.genx := by
    rw [evalDAG_unfold _ hwf 5 (hlt 5 (by decide)), hg 5 (by decide)]; dsimp only [altHeteroBaseGate]; rw [h0]
  have h6 : evalDAG (altHeteroCombDAG k) 6 = DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX := by
    rw [evalDAG_unfold _ hwf 6 (hlt 6 (by decide)), hg 6 (by decide)]; dsimp only [altHeteroBaseGate]; rw [h5, h1]
  have h7 : evalDAG (altHeteroCombDAG k) 7 = bumpNeg := by
    rw [evalDAG_unfold _ hwf 7 (hlt 7 (by decide)), hg 7 (by decide)]; dsimp only [altHeteroBaseGate]; rw [h6]; rfl
  have h8 : evalDAG (altHeteroCombDAG k) 8 = DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx := by
    rw [evalDAG_unfold _ hwf 8 (hlt 8 (by decide)), hg 8 (by decide)]; dsimp only [altHeteroBaseGate]; rw [h0]
  have h9 : evalDAG (altHeteroCombDAG k) 9 = DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX := by
    rw [evalDAG_unfold _ hwf 9 (hlt 9 (by decide)), hg 9 (by decide)]; dsimp only [altHeteroBaseGate]; rw [h1]
  exact ⟨h4, h7, h8, h9⟩

theorem DyadHomeo.comp_fwd (u v : DyadHomeo) (x : Dyad) : (DyadHomeo.comp u v).fwd x = v.fwd (u.fwd x) := rfl
theorem DyadHomeo.id_fwd (x : Dyad) : DyadHomeo.id.fwd x = x := rfl

theorem evalDAG_altHetero_base (k : Nat) :
    evalDAG (altHeteroCombDAG k) 4 = bumpPos ∧
    evalDAG (altHeteroCombDAG k) 7 = bumpNeg ∧
    evalDAG (altHeteroCombDAG k) 8 = DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx ∧
    evalDAG (altHeteroCombDAG k) 9 = DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX ∧
    (∀ x, Dyad.Eqv ((evalDAG (altHeteroCombDAG k) 12).fwd x) ((phaseBlockHomeo 2 [bumpPos, bumpNeg]).fwd x)) := by
  have ⟨h4, h7, h8, h9⟩ := evalDAG_altHetero_base_le9 k
  have hwf := altHeteroCombDAG_wf k
  have hlen := altHeteroCombDAG_length k
  have h13 : 13 ≤ altHeteroDAGLen k := by cases k <;> dsimp only [altHeteroDAGLen] <;> omega
  have hlt : ∀ i, i < 13 → i < (altHeteroCombDAG k).length := fun i hi => by rw [hlen]; omega
  have hg := altHeteroCombDAG_base_getD k
  have h10 : evalDAG (altHeteroCombDAG k) 10 = DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX) bumpNeg := by
    rw [evalDAG_unfold _ hwf 10 (hlt 10 (by decide)), hg 10 (by decide)]; dsimp only [altHeteroBaseGate]; rw [h9, h7]
  have h11 : evalDAG (altHeteroCombDAG k) 11 =
      DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX) bumpNeg)
                     (DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx) := by
    rw [evalDAG_unfold _ hwf 11 (hlt 11 (by decide)), hg 11 (by decide)]; dsimp only [altHeteroBaseGate]; rw [h10, h8]
  have h12 : evalDAG (altHeteroCombDAG k) 12 =
      DyadHomeo.comp bumpPos
        (DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX) bumpNeg)
                        (DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx)) := by
    rw [evalDAG_unfold _ hwf 12 (hlt 12 (by decide)), hg 12 (by decide)]; dsimp only [altHeteroBaseGate]; rw [h4, h11]
  refine ⟨h4, h7, h8, h9, fun x => ?_⟩
  rw [h12]
  simp only [phaseBlockHomeo, slotConj, DyadHomeo.conj, DyadHomeo.iterPow, DyadHomeo.comp_fwd, DyadHomeo.id_fwd]
  have hid : ∀ z, Dyad.Eqv (DyadHomeo.genx.fwd (DyadHomeo.genx.fwd (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd z)))) z := fun z =>
    Dyad.eqv_trans (DyadHomeo.genx.congr (DyadHomeo.genX_genx_cancel _)) (DyadHomeo.genX_genx_cancel z)
  exact DyadHomeo.genx.congr (DyadHomeo.genx.congr (Dyad.eqv_symm (hid _)))

theorem evalDAG_altHetero_xPow (m : Nat) :
    ∀ j, j ≤ m → ∀ x, Dyad.Eqv ((evalDAG (altHeteroCombDAG (m + 1)) (altxPow j)).fwd x)
                               ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ (j + 1))).fwd x) := by
  have hwf := altHeteroCombDAG_wf (m + 1); have hlen := altHeteroCombDAG_length (m + 1)
  intro j; induction j with
  | zero =>
    intro _ x; dsimp only [altxPow]; rw [(evalDAG_altHetero_base (m + 1)).2.2.1]; exact Dyad.eqv_refl _
  | succ t ih =>
    intro ht x
    have hidx : altxPow (t + 1) < altHeteroDAGLen (m + 1) := by dsimp only [altxPow, altHeteroDAGLen]; omega
    rw [evalDAG_unfold _ hwf (altxPow (t + 1)) (by omega), altHeteroCombDAG_getD (m + 1) _ hidx]
    have hg : altHeteroGate (m + 1) (altxPow (t + 1)) = .cat (altxPow t) (altxPow t) := altHeteroGate_xPow m t (by omega)
    rw [hg]; dsimp only
    have h1 := ih (by omega) x
    have h2 := Dyad.eqv_trans (ih (by omega) _) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ (t + 1))).congr h1)
    exact Dyad.eqv_trans h2 (Dyad.eqv_symm (DyadHomeo.iterPow_pow2_succ DyadHomeo.genx (t + 1) x))

theorem evalDAG_altHetero_XPow (m : Nat) :
    ∀ j, j ≤ m → ∀ x, Dyad.Eqv ((evalDAG (altHeteroCombDAG (m + 1)) (altXPow j)).fwd x)
                               ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ (j + 1))).fwd x) := by
  have hwf := altHeteroCombDAG_wf (m + 1); have hlen := altHeteroCombDAG_length (m + 1)
  intro j; induction j with
  | zero =>
    intro _ x; dsimp only [altXPow]; rw [(evalDAG_altHetero_base (m + 1)).2.2.2.1]; exact Dyad.eqv_refl _
  | succ t ih =>
    intro ht x
    have hidx : altXPow (t + 1) < altHeteroDAGLen (m + 1) := by dsimp only [altXPow, altHeteroDAGLen]; omega
    rw [evalDAG_unfold _ hwf (altXPow (t + 1)) (by omega), altHeteroCombDAG_getD (m + 1) _ hidx]
    have hg : altHeteroGate (m + 1) (altXPow (t + 1)) = .cat (altXPow t) (altXPow t) := altHeteroGate_XPow m t (by omega)
    rw [hg]; dsimp only
    have h1 := ih (by omega) x
    have h2 := Dyad.eqv_trans (ih (by omega) _) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ (t + 1))).congr h1)
    exact Dyad.eqv_trans h2 (Dyad.eqv_symm (DyadHomeo.iterPow_pow2_succ DyadHomeo.genX (t + 1) x))

theorem evalDAG_altHetero_combLvl (m : Nat) :
    ∀ j, j ≤ m → ∀ x, Dyad.Eqv ((evalDAG (altHeteroCombDAG (m + 1)) (altCombLvl m j)).fwd x)
                               ((multiSlotCombHomeo [bumpPos, bumpNeg] 2 j).fwd x) := by
  have hwf := altHeteroCombDAG_wf (m + 1); have hlen := altHeteroCombDAG_length (m + 1)
  intro j; induction j with
  | zero =>
    intro _ x; dsimp only [altCombLvl]; unfold multiSlotCombHomeo slotCombHomeo
    exact (evalDAG_altHetero_base (m + 1)).2.2.2.2 x
  | succ t ih =>
    intro ht x
    let g0 := 13 + 2 * m + 3 * t; let g1 := g0 + 1; let g2 := g0 + 2
    have hg0 : evalDAG (altHeteroCombDAG (m + 1)) g0 =
        DyadHomeo.comp (evalDAG (altHeteroCombDAG (m + 1)) (altXPow (t + 1))) (evalDAG (altHeteroCombDAG (m + 1)) (altCombLvl m t)) := by
      rw [evalDAG_unfold _ hwf g0 (by rw [hlen]; dsimp only [altHeteroDAGLen, g0]; omega),
          altHeteroCombDAG_getD (m + 1) g0 (by dsimp only [altHeteroDAGLen, g0]; omega),
          altHeteroGate_comb0 m t (by omega)]
    have hg1 : evalDAG (altHeteroCombDAG (m + 1)) g1 =
        DyadHomeo.comp (evalDAG (altHeteroCombDAG (m + 1)) g0) (evalDAG (altHeteroCombDAG (m + 1)) (altxPow (t + 1))) := by
      rw [evalDAG_unfold _ hwf g1 (by rw [hlen]; dsimp only [altHeteroDAGLen, g1, g0]; omega),
          altHeteroCombDAG_getD (m + 1) g1 (by dsimp only [altHeteroDAGLen, g1, g0]; omega),
          altHeteroGate_comb1 m t (by omega)]
    have hg2 : evalDAG (altHeteroCombDAG (m + 1)) g2 =
        DyadHomeo.comp (evalDAG (altHeteroCombDAG (m + 1)) (altCombLvl m t)) (evalDAG (altHeteroCombDAG (m + 1)) g1) := by
      rw [evalDAG_unfold _ hwf g2 (by rw [hlen]; dsimp only [altHeteroDAGLen, g2, g0]; omega),
          altHeteroCombDAG_getD (m + 1) g2 (by dsimp only [altHeteroDAGLen, g2, g0]; omega),
          altHeteroGate_comb2 m t (by omega)]
    change Dyad.Eqv ((evalDAG (altHeteroCombDAG (m + 1)) g2).fwd x) _
    rw [hg2, hg1, hg0]
    unfold multiSlotCombHomeo slotCombHomeo slotConj DyadHomeo.conj DyadHomeo.comp; dsimp only [List.length]
    have hpow : 2 * 2 * 2 ^ t = 2 ^ (t + 1 + 1) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    rw [hpow]
    have hs1 := ih (by omega) x
    have hs2 := Dyad.eqv_trans (evalDAG_altHetero_XPow m (t + 1) ht _)
      ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ (t + 1 + 1))).congr hs1)
    have hs3 := Dyad.eqv_trans (ih (by omega) _)
      ((slotCombHomeo (phaseBlockHomeo 2 [bumpPos, bumpNeg]) (2 * 2) t).congr hs2)
    exact Dyad.eqv_trans (evalDAG_altHetero_xPow m (t + 1) ht _)
      ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ (t + 1 + 1))).congr hs3)

theorem evalDAG_altHetero_stepGate (k : Nat) (x : Dyad) :
    Dyad.Eqv ((evalDAG (altHeteroCombDAG k) (altStepGate k)).fwd x)
      ((DyadHomeo.comp (evalDAG (altHeteroCombDAG k) (altCombRoot k)) (DyadHomeo.iterPow DyadHomeo.genx 2)).fwd x) := by
  have hwf := altHeteroCombDAG_wf k; have hlen := altHeteroCombDAG_length k
  have h8 := (evalDAG_altHetero_base k).2.2.1
  cases k with
  | zero =>
    dsimp only [altStepGate, altCombRoot]
    rw [evalDAG_unfold _ hwf 13 (by rw [hlen]; decide), altHeteroCombDAG_getD 0 13 (by decide)]
    dsimp only [altHeteroGate]; rw [if_neg (by omega)]; dsimp only; rw [h8]; exact Dyad.eqv_refl _
  | succ m =>
    dsimp only [altStepGate, altCombRoot]
    rw [evalDAG_unfold _ hwf (13 + 5 * m) (by rw [hlen]; dsimp only [altHeteroDAGLen]; omega),
        altHeteroCombDAG_getD (m + 1) (13 + 5 * m) (by dsimp only [altHeteroDAGLen]; omega),
        altHeteroGate_step m]; dsimp only; rw [h8]; exact Dyad.eqv_refl _

theorem evalDAG_altHetero_iterGate (k : Nat) :
    ∀ j, j ≤ k → ∀ x, Dyad.Eqv ((evalDAG (altHeteroCombDAG k) (altIterGate k j)).fwd x)
                               ((DyadHomeo.iterPow (evalDAG (altHeteroCombDAG k) (altStepGate k)) (2 ^ j)).fwd x) := by
  have hwf := altHeteroCombDAG_wf k; have hlen := altHeteroCombDAG_length k
  intro j; induction j with
  | zero => intro _ x; exact Dyad.eqv_refl _
  | succ t ih =>
    intro ht x
    cases k with
    | zero => exact False.elim (by omega)
    | succ m =>
      have hidx : altIterGate (m + 1) (t + 1) < altHeteroDAGLen (m + 1) := by
        dsimp only [altIterGate, altStepGate, altHeteroDAGLen]; omega
      rw [evalDAG_unfold _ hwf _ (by rw [hlen]; exact hidx), altHeteroCombDAG_getD (m + 1) _ hidx]
      have hg := altHeteroGate_iter m t
      change Dyad.Eqv ((match altHeteroGate (m + 1) (13 + 5 * m + t + 1) with
        | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX
        | .lift u => DyadHomeo.lift (evalDAG (altHeteroCombDAG (m + 1)) u)
        | .cat u w => DyadHomeo.comp (evalDAG (altHeteroCombDAG (m + 1)) u) (evalDAG (altHeteroCombDAG (m + 1)) w)).fwd x) _
      rw [hg]; dsimp only
      have h1 := ih (by omega) x
      have h2 := Dyad.eqv_trans (ih (by omega) _)
        ((DyadHomeo.iterPow (evalDAG (altHeteroCombDAG (m + 1)) (altStepGate (m + 1))) (2 ^ t)).congr h1)
      exact Dyad.eqv_trans h2 (Dyad.eqv_symm (DyadHomeo.iterPow_pow2_succ _ t x))

-- Exact alternating 2-phase orbit `altOrbitPt r` & 2-state `altAutomaton`!

/-- Alternating 2-phase orbit point (`exp ≤ 3` for ALL `r`, even `r = 2^{50}`!):
    - even `r`: `2*r + 9/4 = ⟨8*r + 9, 2⟩` (`bumpPos` contracting regime `s = -1`),
    - odd `r`:  `2*r + 21/8 = ⟨16*r + 21, 3⟩` (`bumpNeg` expanding regime `s = +1`)! -/
def altOrbitPt (r : Nat) : Dyad :=
  if r % 2 = 0 then ⟨8 * (r : Int) + 9, 2⟩ else ⟨16 * (r : Int) + 21, 3⟩

/-- Concrete 2-state alternating expand/contract orbit automaton (`s_0 = -1, s_1 = +1`). -/
def altAutomaton : OrbitAutomaton :=
  ⟨[⟨⟨-1, ⟨3, 1⟩⟩, 1⟩, ⟨⟨1, ⟨-3, 0⟩⟩, 0⟩]⟩

theorem altAutomaton_valid : altAutomaton.Valid := by
  refine ⟨by decide, ?_⟩
  intro st hst; unfold altAutomaton at hst; simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
  cases hst with | inl h => subst h; decide | inr h => subst h; decide

theorem altAutomaton_stepState (j : Nat) : altAutomaton.stepState 0 j = j % 2 := by
  induction j with
  | zero => rfl
  | succ m ih =>
    unfold OrbitAutomaton.stepState; rw [ih]
    by_cases hm : m % 2 = 0
    · rw [hm]; have : (m + 1) % 2 = 1 := by omega
      rw [this]; rfl
    · have hm1 : m % 2 = 1 := by omega
      rw [hm1]; have : (m + 1) % 2 = 0 := by omega
      rw [this]; rfl

theorem altAutomaton_evalLiteral (j : Nat) :
    Dyad.Eqv (altAutomaton.evalLiteral 0 j ⟨9, 2⟩) (if j % 2 = 0 then ⟨9, 2⟩ else ⟨21, 3⟩) := by
  induction j with
  | zero => exact Dyad.eqv_refl _
  | succ m ih =>
    unfold OrbitAutomaton.evalLiteral; rw [altAutomaton_stepState m]
    by_cases hm : m % 2 = 0
    · rw [hm] at ih ⊢; simp only [ite_true] at ih
      have hm1 : (m + 1) % 2 = 1 := by omega
      rw [hm1]; simp only [show (1 : Nat) ≠ 0 by decide, ite_false]
      exact Dyad.eqv_trans ((altAutomaton.stateAt 0).germ.apply_congr ih) (by unfold Dyad.Eqv OrbitAutomaton.stateAt altAutomaton AffineGerm.apply Dyad.add Dyad.scale2; decide)
    · have hm1 : m % 2 = 1 := by omega
      rw [hm1] at ih ⊢; simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at ih
      have hm0 : (m + 1) % 2 = 0 := by omega
      rw [hm0]; simp only [ite_true]
      exact Dyad.eqv_trans ((altAutomaton.stateAt 1).germ.apply_congr ih) (by unfold Dyad.Eqv OrbitAutomaton.stateAt altAutomaton AffineGerm.apply Dyad.add Dyad.scale2; decide)

theorem altOrbitPt_pos (r : Nat) : Dyad.Lt Dyad.zero (altOrbitPt r) := by
  unfold altOrbitPt Dyad.Lt Dyad.zero; by_cases h : r % 2 = 0 <;> simp [h] <;> omega

theorem altOrbitPt_eqv_add (r : Nat) :
    Dyad.Eqv (altOrbitPt r) (Dyad.add (if r % 2 = 0 then ⟨9, 2⟩ else ⟨21, 3⟩) (Dyad.ofNat (r * 2))) := by
  unfold altOrbitPt Dyad.Eqv Dyad.add Dyad.ofNat
  by_cases h : r % 2 = 0 <;> simp only [h, ite_true, ite_false, Nat.add_zero, Int.pow_zero, Int.mul_one]
  · have hc : ((r * 2 : Nat) : Int) = 2 * (r : Int) := by omega
    rw [hc]; change (8 * (r : Int) + 9) * 4 = (9 + 2 * (r : Int) * 4) * 4; omega
  · have hc : ((r * 2 : Nat) : Int) = 2 * (r : Int) := by omega
    rw [hc]; change (16 * (r : Int) + 21) * 8 = (21 + 2 * (r : Int) * 8) * 8; omega

theorem evalDAG_altHetero_iterGate_orbit (k j r : Nat) (hj : j ≤ k) (hr : r + 2 ^ j ≤ 2 ^ k) :
    Dyad.Eqv ((evalDAG (altHeteroCombDAG k) (altIterGate k j)).fwd (altOrbitPt r)) (altOrbitPt (r + 2 ^ j)) := by
  cases k with
  | zero =>
    have hj0 : j = 0 := by omega
    have hr0 : r = 0 := by subst hj0; simp at hr; omega
    subst hj0 hr0
    have hs := evalDAG_altHetero_stepGate 0 (altOrbitPt 0)
    have h4 := (evalDAG_altHetero_base 0).1
    dsimp only [altIterGate, altCombRoot] at hs ⊢; rw [h4] at hs
    have hb : Dyad.Eqv (bumpPos.fwd ⟨9, 2⟩) ⟨21, 3⟩ :=
      Dyad.eqv_trans (bumpPos_on_2_to_3 (by unfold Dyad.Lt Dyad.two; decide) (by unfold Dyad.Le Dyad.three; decide))
        (by unfold Dyad.Eqv AffineGerm.apply Dyad.add Dyad.scale2; decide)
    have hgt1 : Dyad.Lt Dyad.one (bumpPos.fwd ⟨9, 2⟩) :=
      (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hb)).mp (by unfold Dyad.Lt Dyad.one; decide)
    have h2 := Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one 2 _ hgt1) (Dyad.add_congr hb (Dyad.eqv_refl _))
    exact Dyad.eqv_trans hs (Dyad.eqv_trans h2 (by unfold Dyad.Eqv Dyad.add Dyad.ofNat altOrbitPt; decide))
  | succ m =>
    let Bs : List DyadHomeo := [bumpPos, bumpNeg]
    have hBsPos : 0 < Bs.length := by decide
    have hBs : ∀ B ∈ Bs, SupportedInSlotBand 2 B := by
      intro B hB; simp only [Bs, List.mem_cons, List.not_mem_nil, or_false] at hB
      cases hB with | inl h => subst h; exact bumpPos_supportedInSlotBand | inr h => subst h; exact bumpNeg_supportedInSlotBand
    let F0 := DyadHomeo.comp (multiSlotCombHomeo Bs 2 m) (DyadHomeo.iterPow DyadHomeo.genx 2)
    have hStepEq : ∀ z, Dyad.Eqv ((evalDAG (altHeteroCombDAG (m + 1)) (altStepGate (m + 1))).fwd z) (F0.fwd z) := fun z =>
      Dyad.eqv_trans (evalDAG_altHetero_stepGate (m + 1) z)
        ((DyadHomeo.iterPow DyadHomeo.genx 2).congr (evalDAG_altHetero_combLvl m m (Nat.le_refl m) z))
    have h1 := Dyad.eqv_trans (evalDAG_altHetero_iterGate (m + 1) j hj (altOrbitPt r))
      (DyadHomeo.iterPow_congr_fn hStepEq (2 ^ j) (altOrbitPt r))
    have hPow : 2 ^ (m + 1) = Bs.length * 2 ^ m := by dsimp only [Bs, List.length]; rw [Nat.pow_succ, Nat.mul_comm]
    have hOrbValid : ∀ t, t ≤ 2 ^ (m + 1) →
        ∀ i, i < t →
          let ui := altAutomaton.evalLiteral 0 i ⟨9, 2⟩
          Dyad.Lt Dyad.one ui ∧ Dyad.Le ui (Dyad.ofNat 3) ∧
          Dyad.Eqv ((Bs.getD ((0 + i) % Bs.length) DyadHomeo.id).fwd ui)
                   ((altAutomaton.stateAt (altAutomaton.stepState 0 i)).germ.apply ui) := by
      intro t _ i _
      have hev := altAutomaton_evalLiteral i
      rw [altAutomaton_stepState i, Nat.zero_add]; dsimp only [Bs, List.length]
      by_cases hi : i % 2 = 0
      · rw [hi] at hev ⊢; simp only [ite_true] at hev
        have hlo : Dyad.Lt Dyad.two (altAutomaton.evalLiteral 0 i ⟨9, 2⟩) :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hev)).mp (by unfold Dyad.Lt Dyad.two; decide)
        have hhi : Dyad.Le (altAutomaton.evalLiteral 0 i ⟨9, 2⟩) Dyad.three :=
          (Dyad.le_congr (Dyad.eqv_symm hev) (Dyad.eqv_refl _)).mp (by unfold Dyad.Le Dyad.three; decide)
        exact ⟨Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.two; decide) hlo, hhi, bumpPos_on_2_to_3 hlo hhi⟩
      · have hi1 : i % 2 = 1 := by omega
        rw [hi1] at hev ⊢; simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at hev
        have hlo : Dyad.Lt ⟨5, 1⟩ (altAutomaton.evalLiteral 0 i ⟨9, 2⟩) :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hev)).mp (by unfold Dyad.Lt; decide)
        have hhi : Dyad.Le (altAutomaton.evalLiteral 0 i ⟨9, 2⟩) Dyad.three :=
          (Dyad.le_congr (Dyad.eqv_symm hev) (Dyad.eqv_refl _)).mp (by unfold Dyad.Le Dyad.three; decide)
        exact ⟨Dyad.lt_trans (by unfold Dyad.Lt Dyad.one; decide) hlo, hhi, bumpNeg_on_5half_to_3 hlo hhi⟩
    have hJumpEq : ∀ t, t ≤ 2 ^ (m + 1) →
        Dyad.Eqv ((DyadHomeo.iterPow F0 t).fwd (Dyad.add ⟨9, 2⟩ (Dyad.ofNat (0 * 2)))) (altOrbitPt t) := by
      intro t ht
      have hJ := multiSlotCombOrbitJump_sound Bs 2 m hBsPos hBs altAutomaton altAutomaton_valid 0 (by decide)
        0 t (m + 2) ⟨9, 2⟩ (by rw [← hPow]; omega)
        (by rw [Nat.pow_succ]; have : 0 < 2 ^ (m + 1) := Nat.pow_pos (by decide); omega) (hOrbValid t ht)
      have hAl : Dyad.Eqv (multiSlotCombOrbitJump altAutomaton 0 2 0 t (m + 2) ⟨9, 2⟩)
                          (Dyad.add (altAutomaton.evalLiteral 0 t ⟨9, 2⟩) (Dyad.ofNat (t * 2))) :=
        Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.eqv_trans (AffineGerm.applyAlign_eqv_apply _ _)
          (OrbitAutomaton.automatonJumpGerm_sound altAutomaton altAutomaton_valid 0 t (m + 2) (by decide)
            (by rw [Nat.pow_succ]; have : 0 < 2 ^ (m + 1) := Nat.pow_pos (by decide); omega) ⟨9, 2⟩)) (by simp; exact Dyad.eqv_refl _))
      exact Dyad.eqv_trans hJ (Dyad.eqv_trans hAl (Dyad.eqv_trans
        (Dyad.add_congr (altAutomaton_evalLiteral t) (Dyad.eqv_refl _)) (Dyad.eqv_symm (altOrbitPt_eqv_add t))))
    have hStart := Dyad.eqv_symm (hJumpEq r (Nat.le_trans (Nat.le_add_right r (2 ^ j)) hr))
    have hComb := Dyad.eqv_trans ((DyadHomeo.iterPow F0 (2 ^ j)).congr hStart)
      (Dyad.eqv_symm (DyadHomeo.iterPow_add F0 r (2 ^ j) _))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans hComb (hJumpEq (r + 2 ^ j) hr))

/-- **NON-COLLINEARITY ON `altHeteroCombDAG k` (`∀ r1 < r2 < 2^k`)**:
    NO single sound affine piece for `altCombRoot k` can cover two distinct `altOrbitPt`s
    (holds for BOTH even and odd `r1`, since adjacent bands strictly alternate slopes `-1` and `+1`!)! -/
theorem altCombRoot_no_piece_covers_two_orbitPts (k r1 r2 : Nat) (h12 : r1 < r2) (hr2 : r2 < 2 ^ k)
    (pc : MergedBitPiece) (hS : pc.Sound (evalDAG (altHeteroCombDAG k) (altCombRoot k)))
    (hd1 : pc.InDom (altOrbitPt r1)) (hd2 : pc.InDom (altOrbitPt r2)) : False := by
  cases k with
  | zero => simp at hr2; omega
  | succ m =>
    let Bs : List DyadHomeo := [bumpPos, bumpNeg]
    have hBsPos : 0 < Bs.length := by decide
    have hBs : ∀ B ∈ Bs, SupportedInSlotBand 2 B := by
      intro B hB; simp only [Bs, List.mem_cons, List.not_mem_nil, or_false] at hB
      cases hB with | inl h => subst h; exact bumpPos_supportedInSlotBand | inr h => subst h; exact bumpNeg_supportedInSlotBand
    have hPow : 2 ^ (m + 1) = Bs.length * 2 ^ m := by dsimp only [Bs, List.length]; rw [Nat.pow_succ, Nat.mul_comm]
    have hEval : ∀ r x, r < 2 ^ (m + 1) →
        Dyad.Lt (Dyad.ofNat (1 + r * 2)) x → Dyad.Le x (Dyad.ofNat (1 + (r + 1) * 2)) →
        Dyad.Eqv ((evalDAG (altHeteroCombDAG (m + 1)) (altCombRoot (m + 1))).fwd x)
                 (Dyad.add ((Bs.getD (r % 2) DyadHomeo.id).fwd (Dyad.sub x (Dyad.ofNat (r * 2)))) (Dyad.ofNat (r * 2))) :=
      fun r x hr hlo hhi =>
        Dyad.eqv_trans (evalDAG_altHetero_combLvl m m (Nat.le_refl m) x)
          ((theorem_multiComb_exact_projection.1 Bs 2 m hBsPos hBs).2 r x (by rw [← hPow]; exact hr) hlo hhi)
    have hInBetween : ∀ z, Dyad.Le (altOrbitPt r1) z → Dyad.Le z (altOrbitPt r2) → pc.InDom z := fun z h1 h2 => by
      refine ⟨Dyad.lt_of_lt_of_le hd1.1 h1, ?_⟩
      cases hhi : pc.hi with
      | none => trivial
      | some u => have h2u : Dyad.Le (altOrbitPt r2) u := by have := hd2.2; rw [hhi] at this; exact this
                  exact Dyad.le_trans h2 h2u
    have hr1_next : r1 + 1 ≤ r2 := h12
    have hLeR2 : ∀ z, Dyad.Le z (altOrbitPt (r1 + 1)) → Dyad.Le z (altOrbitPt r2) := by
      intro z hz; apply Dyad.le_trans hz
      unfold altOrbitPt Dyad.Le
      by_cases h1 : (r1 + 1) % 2 = 0 <;> by_cases h2 : r2 % 2 = 0 <;> simp only [h1, h2, ite_true, ite_false]
      · change (8 * ((r1 + 1 : Nat) : Int) + 9) * 4 ≤ (8 * (r2 : Int) + 9) * 4; omega
      · change (8 * ((r1 + 1 : Nat) : Int) + 9) * 8 ≤ (16 * (r2 : Int) + 21) * 4; omega
      · have hlt : r1 + 1 < r2 := by omega
        change (16 * ((r1 + 1 : Nat) : Int) + 21) * 4 ≤ (8 * (r2 : Int) + 9) * 8; omega
      · change (16 * ((r1 + 1 : Nat) : Int) + 21) * 8 ≤ (16 * (r2 : Int) + 21) * 8; omega
    by_cases hpar : r1 % 2 = 0
    · -- EVEN `r1`: band `r1` has `bumpPos` (slope `-1` on `[pA, pB]`), band `r1 + 1` has `bumpNeg` (slope `+1` on `[pC, pD]`)!
      let pA : Dyad := ⟨8 * (r1 : Int) + 9, 2⟩
      let pB : Dyad := Dyad.ofNat (2 * r1 + 3)
      let pC : Dyad := ⟨4 * (r1 : Int) + 9, 1⟩
      let pD : Dyad := ⟨16 * (r1 : Int) + 37, 3⟩
      have hpA_eq : altOrbitPt r1 = pA := by unfold altOrbitPt; rw [if_pos hpar]
      have hpD_eq : altOrbitPt (r1 + 1) = pD := by
        unfold altOrbitPt; rw [if_neg (by omega)]; dsimp only [pD]; exact congrArg (fun n => Dyad.mk n 3) (by omega)
      have hdA : pc.InDom pA := hpA_eq ▸ hd1
      have hdB : pc.InDom pB := hInBetween pB (by rw [hpA_eq]; unfold Dyad.Le pA pB Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change 8 * (r1 : Int) + 9 ≤ ((2 * r1 + 3 : Nat) : Int) * 4; omega)
        (hLeR2 pB (by rw [hpD_eq]; unfold Dyad.Le pB pD Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change ((2 * r1 + 3 : Nat) : Int) * 8 ≤ 16 * (r1 : Int) + 37; omega))
      have hdC : pc.InDom pC := hInBetween pC (by rw [hpA_eq]; unfold Dyad.Le pA pC; dsimp only; change (8 * (r1 : Int) + 9) * 2 ≤ (4 * (r1 : Int) + 9) * 4; omega)
        (hLeR2 pC (by rw [hpD_eq]; unfold Dyad.Le pC pD; dsimp only; change (4 * (r1 : Int) + 9) * 8 ≤ (16 * (r1 : Int) + 37) * 2; omega))
      have hdD : pc.InDom pD := hInBetween pD (by rw [hpA_eq]; unfold Dyad.Le pA pD; dsimp only; change (8 * (r1 : Int) + 9) * 8 ≤ (16 * (r1 : Int) + 37) * 4; omega)
        (hLeR2 pD (by rw [hpD_eq]; exact Dyad.le_refl _))
      have hvalA : Dyad.Eqv (pc.apply pA) ⟨16 * (r1 : Int) + 21, 3⟩ := by
        have hlo : Dyad.Lt (Dyad.ofNat (1 + r1 * 2)) pA := by unfold Dyad.Lt Dyad.ofNat pA; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change ((1 + r1 * 2 : Nat) : Int) * 4 < 8 * (r1 : Int) + 9; omega
        have hhi : Dyad.Le pA (Dyad.ofNat (1 + (r1 + 1) * 2)) := by unfold Dyad.Le Dyad.ofNat pA; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change 8 * (r1 : Int) + 9 ≤ ((1 + (r1 + 1) * 2 : Nat) : Int) * 4; omega
        have h1 := Dyad.eqv_trans (Dyad.eqv_symm (hS pA hdA)) (hEval r1 pA (by omega) hlo hhi)
        rw [hpar] at h1; dsimp only [Bs, List.getD_cons_zero] at h1
        have hsub : Dyad.Eqv (Dyad.sub pA (Dyad.ofNat (r1 * 2))) ⟨9, 2⟩ := by
          unfold Dyad.Eqv Dyad.sub pA Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
          have hc : ((r1 * 2 : Nat) : Int) = 2 * (r1 : Int) := by omega
          rw [hc]; change (8 * (r1 : Int) + 9 - 2 * (r1 : Int) * 4) * 4 = 9 * 4; omega
        have hb : Dyad.Eqv (bumpPos.fwd ⟨9, 2⟩) ⟨21, 3⟩ :=
          Dyad.eqv_trans (bumpPos_on_2_to_3 (by unfold Dyad.Lt Dyad.two; decide) (by unfold Dyad.Le Dyad.three; decide))
            (by unfold Dyad.Eqv AffineGerm.apply Dyad.add Dyad.scale2; decide)
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpPos.congr hsub) hb) (Dyad.eqv_refl _))
          (by unfold Dyad.Eqv Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
              have hc : ((r1 * 2 : Nat) : Int) = 2 * (r1 : Int) := by omega
              rw [hc]; change (21 + 2 * (r1 : Int) * 8) * 8 = (16 * (r1 : Int) + 21) * 8; omega))
      have hvalB : Dyad.Eqv (pc.apply pB) pB := by
        have hlo : Dyad.Lt (Dyad.ofNat (1 + r1 * 2)) pB := (Dyad.ofNat_lt_iff _ _).mpr (by omega)
        have hhi : Dyad.Le pB (Dyad.ofNat (1 + (r1 + 1) * 2)) := (Dyad.ofNat_le_iff _ _).mpr (by omega)
        have h1 := Dyad.eqv_trans (Dyad.eqv_symm (hS pB hdB)) (hEval r1 pB (by omega) hlo hhi)
        rw [hpar] at h1; dsimp only [Bs, List.getD_cons_zero] at h1
        have hsub : Dyad.Eqv (Dyad.sub pB (Dyad.ofNat (r1 * 2))) Dyad.three := by
          unfold Dyad.Eqv Dyad.sub pB Dyad.ofNat Dyad.three; dsimp only; simp; omega
        have hb : Dyad.Eqv (bumpPos.fwd Dyad.three) Dyad.three :=
          Dyad.eqv_trans (bumpPos_on_2_to_3 (by unfold Dyad.Lt Dyad.two Dyad.three; decide) (Dyad.le_refl _))
            (by unfold Dyad.Eqv AffineGerm.apply Dyad.add Dyad.scale2 Dyad.three; decide)
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpPos.congr hsub) hb) (Dyad.eqv_refl _))
          (by unfold pB Dyad.Eqv Dyad.add Dyad.three Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; omega))
      have hvalC : Dyad.Eqv (pc.apply pC) (Dyad.ofNat (2 * r1 + 4)) := by
        have hlo : Dyad.Lt (Dyad.ofNat (1 + (r1 + 1) * 2)) pC := by unfold Dyad.Lt Dyad.ofNat pC; dsimp only; simp only [Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]; omega
        have hhi : Dyad.Le pC (Dyad.ofNat (1 + (r1 + 1 + 1) * 2)) := by unfold Dyad.Le Dyad.ofNat pC; dsimp only; simp only [Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]; omega
        have h1 := Dyad.eqv_trans (Dyad.eqv_symm (hS pC hdC)) (hEval (r1 + 1) pC (by omega) hlo hhi)
        rw [show (r1 + 1) % 2 = 1 by omega] at h1; dsimp only [Bs, List.getD_cons_succ, List.getD_cons_zero] at h1
        have hsub : Dyad.Eqv (Dyad.sub pC (Dyad.ofNat ((r1 + 1) * 2))) ⟨5, 1⟩ := by
          unfold Dyad.Eqv Dyad.sub pC Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]; omega
        have hb : Dyad.Eqv (bumpNeg.fwd ⟨5, 1⟩) Dyad.two :=
          Dyad.eqv_trans (bumpNeg_on_2_to_5half (by unfold Dyad.Lt Dyad.two; decide) (Dyad.le_refl _))
            (by unfold Dyad.Eqv Dyad.sub Dyad.two; decide)
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpNeg.congr hsub) hb) (Dyad.eqv_refl _))
          (by unfold Dyad.Eqv Dyad.add Dyad.two Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; omega))
      have hvalD : Dyad.Eqv (pc.apply pD) ⟨8 * (r1 : Int) + 17, 2⟩ := by
        have hlo : Dyad.Lt (Dyad.ofNat (1 + (r1 + 1) * 2)) pD := by unfold Dyad.Lt Dyad.ofNat pD; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change ((1 + (r1 + 1) * 2 : Nat) : Int) * 8 < 16 * (r1 : Int) + 37; omega
        have hhi : Dyad.Le pD (Dyad.ofNat (1 + (r1 + 1 + 1) * 2)) := by unfold Dyad.Le Dyad.ofNat pD; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change 16 * (r1 : Int) + 37 ≤ ((1 + (r1 + 1 + 1) * 2 : Nat) : Int) * 8; omega
        have h1 := Dyad.eqv_trans (Dyad.eqv_symm (hS pD hdD)) (hEval (r1 + 1) pD (by omega) hlo hhi)
        rw [show (r1 + 1) % 2 = 1 by omega] at h1; dsimp only [Bs, List.getD_cons_succ, List.getD_cons_zero] at h1
        have hsub : Dyad.Eqv (Dyad.sub pD (Dyad.ofNat ((r1 + 1) * 2))) ⟨21, 3⟩ := by
          unfold Dyad.Eqv Dyad.sub pD Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
          have hc : (((r1 + 1) * 2 : Nat) : Int) = 2 * (r1 : Int) + 2 := by omega
          rw [hc]; change (16 * (r1 : Int) + 37 - (2 * (r1 : Int) + 2) * 8) * 8 = 21 * 8; omega
        have hb : Dyad.Eqv (bumpNeg.fwd ⟨21, 3⟩) ⟨9, 2⟩ :=
          Dyad.eqv_trans (bumpNeg_on_5half_to_3 (by unfold Dyad.Lt; decide) (by unfold Dyad.Le Dyad.three; decide))
            (by unfold Dyad.Eqv AffineGerm.apply Dyad.add Dyad.scale2; decide)
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpNeg.congr hsub) hb) (Dyad.eqv_refl _))
          (by unfold Dyad.Eqv Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
              have hc : (((r1 + 1) * 2 : Nat) : Int) = 2 * (r1 : Int) + 2 := by omega
              rw [hc]; change (9 + (2 * (r1 : Int) + 2) * 4) * 4 = (8 * (r1 : Int) + 17) * 4; omega))
      have hSlAB : Dyad.Eqv (Dyad.scale2 (Dyad.sub pB pA) pc.slope) (Dyad.scale2 (Dyad.sub pB pA) (-1)) :=
        Dyad.eqv_trans (Dyad.eqv_symm (MergedBitPiece.apply_sub_eqv pc pA pB))
          (Dyad.eqv_trans (Dyad.sub_congr hvalB hvalA) (by
            have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]
            unfold Dyad.Eqv Dyad.sub Dyad.scale2 pB pA Dyad.ofNat; dsimp only
            simp only [Nat.zero_add, Nat.add_zero, Int.pow_zero, Int.mul_one]
            change (((2 * r1 + 3 : Nat) : Int) * 8 - (16 * (r1 : Int) + 21)) * 8 = (((2 * r1 + 3 : Nat) : Int) * 4 - (8 * (r1 : Int) + 9)) * 8; omega))
      have hSlCD : Dyad.Eqv (Dyad.scale2 (Dyad.sub pD pC) pc.slope) (Dyad.scale2 (Dyad.sub pD pC) 1) :=
        Dyad.eqv_trans (Dyad.eqv_symm (MergedBitPiece.apply_sub_eqv pc pC pD))
          (Dyad.eqv_trans (Dyad.sub_congr hvalD hvalC) (by
            unfold Dyad.Eqv Dyad.sub Dyad.scale2 pD pC Dyad.ofNat; dsimp only
            simp only [Nat.add_zero, Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]
            change (8 * (r1 : Int) + 17 - ((2 * r1 + 4 : Nat) : Int) * 4) * 16 = ((16 * (r1 : Int) + 37) * 2 - (4 * (r1 : Int) + 9) * 8) * 2 * 4; omega))
      have hs1 := Dyad.scale2_inj (by unfold Dyad.Lt Dyad.zero Dyad.sub pB pA Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul]; change 0 < ((2 * r1 + 3 : Nat) : Int) * 4 - (8 * (r1 : Int) + 9); omega) hSlAB
      have hs2 := Dyad.scale2_inj (by unfold Dyad.Lt Dyad.zero Dyad.sub pD pC; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul]; change 0 < (16 * (r1 : Int) + 37) * 2 - (4 * (r1 : Int) + 9) * 8; omega) hSlCD
      omega
    · -- ODD `r1`: band `r1` has `bumpNeg` (slope `+1` on `[pA, pB]`), band `r1 + 1` has `bumpPos` (slope `-1` on `[pC, pD]`)!
      have hodd : r1 % 2 = 1 := by omega
      let pA : Dyad := ⟨16 * (r1 : Int) + 21, 3⟩
      let pB : Dyad := Dyad.ofNat (2 * r1 + 3)
      let pC : Dyad := Dyad.ofNat (2 * r1 + 4)
      let pD : Dyad := ⟨8 * (r1 : Int) + 17, 2⟩
      have hpA_eq : altOrbitPt r1 = pA := by unfold altOrbitPt; rw [if_neg hpar]
      have hpD_eq : altOrbitPt (r1 + 1) = pD := by
        unfold altOrbitPt; rw [if_pos (by omega)]; dsimp only [pD]; exact congrArg (fun n => Dyad.mk n 2) (by omega)
      have hdA : pc.InDom pA := hpA_eq ▸ hd1
      have hdB : pc.InDom pB := hInBetween pB (by rw [hpA_eq]; unfold Dyad.Le pA pB Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change 16 * (r1 : Int) + 21 ≤ ((2 * r1 + 3 : Nat) : Int) * 8; omega)
        (hLeR2 pB (by rw [hpD_eq]; unfold Dyad.Le pB pD Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change ((2 * r1 + 3 : Nat) : Int) * 4 ≤ 8 * (r1 : Int) + 17; omega))
      have hdC : pc.InDom pC := hInBetween pC (by rw [hpA_eq]; unfold Dyad.Le pA pC Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change 16 * (r1 : Int) + 21 ≤ ((2 * r1 + 4 : Nat) : Int) * 8; omega)
        (hLeR2 pC (by rw [hpD_eq]; unfold Dyad.Le pC pD Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change ((2 * r1 + 4 : Nat) : Int) * 4 ≤ 8 * (r1 : Int) + 17; omega))
      have hdD : pc.InDom pD := hInBetween pD (by rw [hpA_eq]; unfold Dyad.Le pA pD; dsimp only; change (16 * (r1 : Int) + 21) * 4 ≤ (8 * (r1 : Int) + 17) * 8; omega)
        (hLeR2 pD (by rw [hpD_eq]; exact Dyad.le_refl _))
      have hvalA : Dyad.Eqv (pc.apply pA) ⟨8 * (r1 : Int) + 9, 2⟩ := by
        have hlo : Dyad.Lt (Dyad.ofNat (1 + r1 * 2)) pA := by unfold Dyad.Lt Dyad.ofNat pA; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change ((1 + r1 * 2 : Nat) : Int) * 8 < 16 * (r1 : Int) + 21; omega
        have hhi : Dyad.Le pA (Dyad.ofNat (1 + (r1 + 1) * 2)) := by unfold Dyad.Le Dyad.ofNat pA; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change 16 * (r1 : Int) + 21 ≤ ((1 + (r1 + 1) * 2 : Nat) : Int) * 8; omega
        have h1 := Dyad.eqv_trans (Dyad.eqv_symm (hS pA hdA)) (hEval r1 pA (by omega) hlo hhi)
        rw [hodd] at h1; dsimp only [Bs, List.getD_cons_succ, List.getD_cons_zero] at h1
        have hsub : Dyad.Eqv (Dyad.sub pA (Dyad.ofNat (r1 * 2))) ⟨21, 3⟩ := by
          unfold Dyad.Eqv Dyad.sub pA Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
          have hc : ((r1 * 2 : Nat) : Int) = 2 * (r1 : Int) := by omega
          rw [hc]; change (16 * (r1 : Int) + 21 - 2 * (r1 : Int) * 8) * 8 = 21 * 8; omega
        have hb : Dyad.Eqv (bumpNeg.fwd ⟨21, 3⟩) ⟨9, 2⟩ :=
          Dyad.eqv_trans (bumpNeg_on_5half_to_3 (by unfold Dyad.Lt; decide) (by unfold Dyad.Le Dyad.three; decide))
            (by unfold Dyad.Eqv AffineGerm.apply Dyad.add Dyad.scale2; decide)
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpNeg.congr hsub) hb) (Dyad.eqv_refl _))
          (by unfold Dyad.Eqv Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
              have hc : ((r1 * 2 : Nat) : Int) = 2 * (r1 : Int) := by omega
              rw [hc]; change (9 + 2 * (r1 : Int) * 4) * 4 = (8 * (r1 : Int) + 9) * 4; omega))
      have hvalB : Dyad.Eqv (pc.apply pB) pB := by
        have hlo : Dyad.Lt (Dyad.ofNat (1 + r1 * 2)) pB := (Dyad.ofNat_lt_iff _ _).mpr (by omega)
        have hhi : Dyad.Le pB (Dyad.ofNat (1 + (r1 + 1) * 2)) := (Dyad.ofNat_le_iff _ _).mpr (by omega)
        have h1 := Dyad.eqv_trans (Dyad.eqv_symm (hS pB hdB)) (hEval r1 pB (by omega) hlo hhi)
        rw [hodd] at h1; dsimp only [Bs, List.getD_cons_succ, List.getD_cons_zero] at h1
        have hsub : Dyad.Eqv (Dyad.sub pB (Dyad.ofNat (r1 * 2))) Dyad.three := by
          unfold Dyad.Eqv Dyad.sub pB Dyad.ofNat Dyad.three; dsimp only; simp; omega
        have hb : Dyad.Eqv (bumpNeg.fwd Dyad.three) Dyad.three :=
          Dyad.eqv_trans (bumpNeg_on_5half_to_3 (by unfold Dyad.Lt Dyad.three; decide) (Dyad.le_refl _))
            (by unfold Dyad.Eqv AffineGerm.apply Dyad.add Dyad.scale2 Dyad.three; decide)
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpNeg.congr hsub) hb) (Dyad.eqv_refl _))
          (by unfold pB Dyad.Eqv Dyad.add Dyad.three Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; omega))
      have hvalC : Dyad.Eqv (pc.apply pC) ⟨4 * (r1 : Int) + 9, 1⟩ := by
        have hlo : Dyad.Lt (Dyad.ofNat (1 + (r1 + 1) * 2)) pC := (Dyad.ofNat_lt_iff _ _).mpr (by omega)
        have hhi : Dyad.Le pC (Dyad.ofNat (1 + (r1 + 1 + 1) * 2)) := (Dyad.ofNat_le_iff _ _).mpr (by omega)
        have h1 := Dyad.eqv_trans (Dyad.eqv_symm (hS pC hdC)) (hEval (r1 + 1) pC (by omega) hlo hhi)
        rw [show (r1 + 1) % 2 = 0 by omega] at h1; dsimp only [Bs, List.getD_cons_zero] at h1
        have hsub : Dyad.Eqv (Dyad.sub pC (Dyad.ofNat ((r1 + 1) * 2))) Dyad.two := by
          unfold Dyad.Eqv Dyad.sub pC Dyad.ofNat Dyad.two; dsimp only; simp; omega
        have hb : Dyad.Eqv (bumpPos.fwd Dyad.two) ⟨5, 1⟩ :=
          Dyad.eqv_trans (bumpPos_on_3half_to_2 (by unfold Dyad.Lt Dyad.two; decide) (Dyad.le_refl _))
            (by unfold Dyad.Eqv Dyad.add Dyad.two; decide)
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpPos.congr hsub) hb) (Dyad.eqv_refl _))
          (by unfold Dyad.Eqv Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]; omega))
      have hvalD : Dyad.Eqv (pc.apply pD) ⟨16 * (r1 : Int) + 37, 3⟩ := by
        have hlo : Dyad.Lt (Dyad.ofNat (1 + (r1 + 1) * 2)) pD := by unfold Dyad.Lt Dyad.ofNat pD; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change ((1 + (r1 + 1) * 2 : Nat) : Int) * 4 < 8 * (r1 : Int) + 17; omega
        have hhi : Dyad.Le pD (Dyad.ofNat (1 + (r1 + 1 + 1) * 2)) := by unfold Dyad.Le Dyad.ofNat pD; dsimp only; simp only [Int.pow_zero, Int.mul_one]; change 8 * (r1 : Int) + 17 ≤ ((1 + (r1 + 1 + 1) * 2 : Nat) : Int) * 4; omega
        have h1 := Dyad.eqv_trans (Dyad.eqv_symm (hS pD hdD)) (hEval (r1 + 1) pD (by omega) hlo hhi)
        rw [show (r1 + 1) % 2 = 0 by omega] at h1; dsimp only [Bs, List.getD_cons_zero] at h1
        have hsub : Dyad.Eqv (Dyad.sub pD (Dyad.ofNat ((r1 + 1) * 2))) ⟨9, 2⟩ := by
          unfold Dyad.Eqv Dyad.sub pD Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
          have hc : (((r1 + 1) * 2 : Nat) : Int) = 2 * (r1 : Int) + 2 := by omega
          rw [hc]; change (8 * (r1 : Int) + 17 - (2 * (r1 : Int) + 2) * 4) * 4 = 9 * 4; omega
        have hb : Dyad.Eqv (bumpPos.fwd ⟨9, 2⟩) ⟨21, 3⟩ :=
          Dyad.eqv_trans (bumpPos_on_2_to_3 (by unfold Dyad.Lt Dyad.two; decide) (by unfold Dyad.Le Dyad.three; decide))
            (by unfold Dyad.Eqv AffineGerm.apply Dyad.add Dyad.scale2; decide)
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpPos.congr hsub) hb) (Dyad.eqv_refl _))
          (by unfold Dyad.Eqv Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
              have hc : (((r1 + 1) * 2 : Nat) : Int) = 2 * (r1 : Int) + 2 := by omega
              rw [hc]; change (21 + (2 * (r1 : Int) + 2) * 8) * 8 = (16 * (r1 : Int) + 37) * 8; omega))
      have hSlAB : Dyad.Eqv (Dyad.scale2 (Dyad.sub pB pA) pc.slope) (Dyad.scale2 (Dyad.sub pB pA) 1) :=
        Dyad.eqv_trans (Dyad.eqv_symm (MergedBitPiece.apply_sub_eqv pc pA pB))
          (Dyad.eqv_trans (Dyad.sub_congr hvalB hvalA) (by
            unfold Dyad.Eqv Dyad.sub Dyad.scale2 pB pA Dyad.ofNat; dsimp only
            simp only [Nat.zero_add, Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]
            change (((2 * r1 + 3 : Nat) : Int) * 4 - (8 * (r1 : Int) + 9)) * 8 = (((2 * r1 + 3 : Nat) : Int) * 8 - (16 * (r1 : Int) + 21)) * 2 * 4; omega))
      have hSlCD : Dyad.Eqv (Dyad.scale2 (Dyad.sub pD pC) pc.slope) (Dyad.scale2 (Dyad.sub pD pC) (-1)) :=
        Dyad.eqv_trans (Dyad.eqv_symm (MergedBitPiece.apply_sub_eqv pc pC pD))
          (Dyad.eqv_trans (Dyad.sub_congr hvalD hvalC) (by
            have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]
            unfold Dyad.Eqv Dyad.sub Dyad.scale2 pD pC Dyad.ofNat; dsimp only
            simp only [Nat.add_zero, Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]
            change ((16 * (r1 : Int) + 37) * 2 - (4 * (r1 : Int) + 9) * 8) * 8 = (8 * (r1 : Int) + 17 - ((2 * r1 + 4 : Nat) : Int) * 4) * 16; omega))
      have hs1 := Dyad.scale2_inj (by unfold Dyad.Lt Dyad.zero Dyad.sub pB pA Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul]; change 0 < ((2 * r1 + 3 : Nat) : Int) * 8 - (16 * (r1 : Int) + 21); omega) hSlAB
      have hs2 := Dyad.scale2_inj (by unfold Dyad.Lt Dyad.zero Dyad.sub pD pC Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul]; change 0 < 8 * (r1 : Int) + 17 - ((2 * r1 + 4 : Nat) : Int) * 4; omega) hSlCD
      omega

theorem altStepGate_no_piece_covers_two_orbitPts (k r1 r2 : Nat) (h12 : r1 < r2) (hr2 : r2 < 2 ^ k)
    (pc : MergedBitPiece) (hS : pc.Sound (evalDAG (altHeteroCombDAG k) (altStepGate k)))
    (hd1 : pc.InDom (altOrbitPt r1)) (hd2 : pc.InDom (altOrbitPt r2)) : False := by
  let pc'' : MergedBitPiece := ⟨Dyad.maxD Dyad.one pc.lo, pc.hi, pc.slope, Dyad.sub pc.offset Dyad.two⟩
  have hS'' : pc''.Sound (evalDAG (altHeteroCombDAG k) (altCombRoot k)) := by
    intro x hx
    have hlo := Dyad.lt_maxD_iff.mp hx.1
    have hstep := hS x ⟨hlo.2, hx.2⟩
    have hev := evalDAG_altHetero_stepGate k x
    have hgt1_c : Dyad.Lt Dyad.one ((evalDAG (altHeteroCombDAG k) (altCombRoot k)).fwd x) := by
      cases k with
      | zero =>
        dsimp only [altCombRoot]; rw [(evalDAG_altHetero_base 0).1]
        cases Dyad.le_or_lt x Dyad.three with
        | inl h3 => exact (bumpPos_supportedInSlotBand.2 x hlo.1 h3).1
        | inr h3 => exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (bumpPos_on_gt_3 h3))).mp hlo.1
      | succ m =>
        have hsup := (theorem_multiComb_exact_projection.1 [bumpPos, bumpNeg] 2 m (by decide) (by
          intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          cases hB with | inl h => subst h; exact bumpPos_supportedInSlotBand | inr h => subst h; exact bumpNeg_supportedInSlotBand)).1
        have heqc := evalDAG_altHetero_combLvl m m (Nat.le_refl m) x
        cases Dyad.le_or_lt x (Dyad.ofNat (1 + [bumpPos, bumpNeg].length * 2 * 2 ^ m)) with
        | inl hle => exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heqc)).mp (hsup.2 x hlo.1 hle).1
        | inr hgt => exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.eqv_trans heqc (hsup.1 x (Or.inr hgt))))).mp hlo.1
    have hadd2 : Dyad.Eqv ((evalDAG (altHeteroCombDAG k) (altStepGate k)).fwd x)
                          (Dyad.add ((evalDAG (altHeteroCombDAG k) (altCombRoot k)).fwd x) Dyad.two) :=
      Dyad.eqv_trans hev (DyadHomeo.iterPow_genx_gt_one 2 _ hgt1_c)
    have hL := Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ Dyad.two))
      (Dyad.sub_congr (Dyad.eqv_trans (Dyad.eqv_symm hadd2) hstep) (Dyad.eqv_refl Dyad.two))
    have h3 : ∀ a b c : Dyad, Dyad.Eqv (Dyad.sub (Dyad.add a b) c) (Dyad.add a (Dyad.sub b c)) := fun a b c => by
      unfold Dyad.Eqv Dyad.add Dyad.sub; dsimp only; rw [Nat.add_assoc]; congr 1
      rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
      have t1 : a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) = a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
      have t2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
      have t3 : c.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
      rw [t1, t2, t3]; omega
    exact Dyad.eqv_trans hL (Dyad.eqv_trans (Dyad.sub_congr (pc.apply_eqv_std x) (Dyad.eqv_refl Dyad.two))
      (Dyad.eqv_trans (h3 _ _ _) (Dyad.eqv_symm (pc''.apply_eqv_std x))))
  have hgt1_pt : ∀ r, Dyad.Lt Dyad.one (altOrbitPt r) := fun r => by
    unfold Dyad.Lt Dyad.one altOrbitPt; by_cases h : r % 2 = 0 <;> simp only [h, ite_true, ite_false, Int.pow_zero, Int.mul_one]
    · change 4 < 8 * (r : Int) + 9; omega
    · change 8 < 16 * (r : Int) + 21; omega
  exact altCombRoot_no_piece_covers_two_orbitPts k r1 r2 h12 hr2 pc'' hS''
    ⟨Dyad.lt_maxD_iff.mpr ⟨hgt1_pt r1, hd1.1⟩, hd1.2⟩ ⟨Dyad.lt_maxD_iff.mpr ⟨hgt1_pt r2, hd2.1⟩, hd2.2⟩

/-- **UNCONDITIONAL `Ω(2^k)` LOWER BOUND ON FLAT `evalFlatDAG` FOR `altHeteroCombDAG k` (`∀ k`)**! -/
theorem flatDAG_altHetero_exp_lower (k : Nat) :
    let dag := altHeteroCombDAG k
    let res := evalFlatDAG dag dag.length emptyCache (altIterGate k k) ⟨9, 2⟩
    Dyad.Eqv res.out (altOrbitPt (2 ^ k)) ∧
    2 ^ k ≤ (res.cache (altCombRoot k)).length ∧
    2 ^ k ≤ (res.cache (altStepGate k)).length ∧
    2 ^ k ≤ maxWidth res.cache dag.length ∧
    2 ^ k ≤ res.ops ∧
    2 ^ k ≤ res.misses := by
  exact flatDAG_generic_iterPow2_exp_lower (altHeteroCombDAG k) (altHeteroCombDAG_wf k) k
    (altCombRoot k) 8 (altIterGate k) altOrbitPt
    (fun j hj => by rw [altHeteroCombDAG_length]; cases k with
      | zero => have hj0 : j = 0 := by omega
                subst hj0; decide
      | succ m => cases j <;> dsimp only [altIterGate, altStepGate, altHeteroDAGLen] <;> omega)
    (fun j hj => by cases j <;> dsimp only [altIterGate, altStepGate] <;> omega)
    (by cases k with
      | zero => dsimp only [altIterGate, altStepGate, altCombRoot]; rw [altHeteroCombDAG_getD 0 13 (by decide)]; rfl
      | succ m => dsimp only [altIterGate, altStepGate, altCombRoot]; rw [altHeteroCombDAG_getD (m + 1) (13 + 5 * m) (by dsimp only [altHeteroDAGLen]; omega)]; exact altHeteroGate_step m)
    (fun j hj => by cases k with
      | zero => omega
      | succ m =>
        rw [altHeteroCombDAG_getD (m + 1) (altIterGate (m + 1) (j + 1)) (by dsimp only [altIterGate, altStepGate, altHeteroDAGLen]; omega)]
        exact altHeteroGate_iter m j)
    altOrbitPt_pos
    (fun j r hj hr => evalDAG_altHetero_iterGate_orbit k j r hj hr)
    (fun r1 r2 h12 hr2 => altStepGate_no_piece_covers_two_orbitPts k r1 r2 h12 hr2)
    (fun r1 r2 h12 hr2 => altCombRoot_no_piece_covers_two_orbitPts k r1 r2 h12 hr2)

-- =============================================================================
-- SECTION 5: HOMOGENEOUS `combShiftDAG k`, SINGLE-BASE HIGHWAY #4 (`evalSingleCombH4`),
--            HIGHWAY #4.5 (`evalHighway45`), & STRICT 3-TIER EXPONENTIAL SEPARATION
--            (`theorem_highway45_strictly_beats_highway4_and_flat`)
-- =============================================================================

-- Homogeneous 1-phase `combShiftDAG k` (`6 * k + 7` gates, `2^k` copies of `bumpPos`)
def xPowGate : Nat → Nat | 0 => 0 | j + 1 => 6 + 2 * j
def XPowGate : Nat → Nat | 0 => 1 | j + 1 => 7 + 2 * j
def combGate (k : Nat) : Nat → Nat | 0 => 4 | j + 1 => 6 + 2 * k + 3 * j + 2
def stepGate (k : Nat) : Nat := 6 + 5 * k
def iterGate (k : Nat) : Nat → Nat | 0 => stepGate k | j + 1 => stepGate k + j + 1

def combShiftGate (k i : Nat) : DAGGate :=
  if i = 0 then .genx
  else if i = 1 then .genX
  else if i = 2 then .lift 1
  else if i = 3 then .cat 0 2
  else if i = 4 then .lift 3
  else if i = 5 then .cat 0 0
  else if i < 6 + 2 * k then
    let d := i - 6; let j := d / 2
    if d % 2 = 0 then .cat (xPowGate j) (xPowGate j) else .cat (XPowGate j) (XPowGate j)
  else if i < 6 + 5 * k then
    let d := i - (6 + 2 * k); let j := d / 3; let r := d % 3
    if r = 0 then .cat (XPowGate (j + 1)) (combGate k j)
    else if r = 1 then .cat (6 + 2 * k + 3 * j) (xPowGate (j + 1))
    else .cat (combGate k j) (6 + 2 * k + 3 * j + 1)
  else if i = 6 + 5 * k then .cat (combGate k k) 5
  else let j := i - (6 + 5 * k + 1); .cat (iterGate k j) (iterGate k j)

def combShiftDAG (k : Nat) : List DAGGate := buildList (combShiftGate k) (6 * k + 7)
theorem combShiftDAG_length (k : Nat) : (combShiftDAG k).length = 6 * k + 7 := buildList_length _ _
theorem combShiftDAG_getD (k i : Nat) (hi : i < 6 * k + 7) :
    (combShiftDAG k).getD i .id = combShiftGate k i := buildList_getD (combShiftGate k) .id (6 * k + 7) i hi

theorem combShiftGate_xPow (k m : Nat) (hm : m < k) : combShiftGate k (6 + 2 * m) = .cat (xPowGate m) (xPowGate m) := by
  unfold combShiftGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_pos (by omega), show (6 + 2 * m - 6) / 2 = m by omega]

theorem combShiftGate_XPow (k m : Nat) (hm : m < k) : combShiftGate k (7 + 2 * m) = .cat (XPowGate m) (XPowGate m) := by
  unfold combShiftGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_neg (by omega), show (7 + 2 * m - 6) / 2 = m by omega]

theorem combShiftGate_comb0 (k m : Nat) (hm : m < k) : combShiftGate k (6 + 2 * k + 3 * m) = .cat (XPowGate (m + 1)) (combGate k m) := by
  unfold combShiftGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_pos (by omega), show (6 + 2 * k + 3 * m - (6 + 2 * k)) / 3 = m by omega]

theorem combShiftGate_comb1 (k m : Nat) (hm : m < k) : combShiftGate k (6 + 2 * k + 3 * m + 1) = .cat (6 + 2 * k + 3 * m) (xPowGate (m + 1)) := by
  unfold combShiftGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_neg (by omega), if_pos (by omega), show (6 + 2 * k + 3 * m + 1 - (6 + 2 * k)) / 3 = m by omega]

theorem combShiftGate_comb2 (k m : Nat) (hm : m < k) : combShiftGate k (6 + 2 * k + 3 * m + 2) = .cat (combGate k m) (6 + 2 * k + 3 * m + 1) := by
  unfold combShiftGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_neg (by omega), if_neg (by omega), show (6 + 2 * k + 3 * m + 2 - (6 + 2 * k)) / 3 = m by omega]

theorem combShiftGate_step (k : Nat) : combShiftGate k (6 + 5 * k) = .cat (combGate k k) 5 := by
  unfold combShiftGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem combShiftGate_iter (k m : Nat) : combShiftGate k (6 + 5 * k + m + 1) = .cat (iterGate k m) (iterGate k m) := by
  unfold combShiftGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  dsimp only; rw [show 6 + 5 * k + m + 1 - (6 + 5 * k + 1) = m by omega]

theorem combGate_lt (k j : Nat) : combGate k j < 6 + 2 * k + 3 * j := by
  cases j <;> dsimp only [combGate] <;> omega

theorem combShiftDAG_wf (k : Nat) : DAGWF (combShiftDAG k) := by
  intro i hi; rw [combShiftDAG_length] at hi; rw [combShiftDAG_getD k i hi]; unfold combShiftGate
  by_cases h0 : i = 0; · rw [if_pos h0]; trivial
  rw [if_neg h0]
  by_cases h1 : i = 1; · rw [if_pos h1]; trivial
  rw [if_neg h1]
  by_cases h2 : i = 2; · rw [if_pos h2]; dsimp only; omega
  rw [if_neg h2]
  by_cases h3 : i = 3; · rw [if_pos h3]; dsimp only; exact ⟨by omega, by omega⟩
  rw [if_neg h3]
  by_cases h4 : i = 4; · rw [if_pos h4]; dsimp only; omega
  rw [if_neg h4]
  by_cases h5 : i = 5; · rw [if_pos h5]; dsimp only; exact ⟨by omega, by omega⟩
  rw [if_neg h5]
  by_cases h6 : i < 6 + 2 * k
  · rw [if_pos h6]
    have hx : xPowGate ((i - 6) / 2) < 6 + 2 * ((i - 6) / 2) := by cases (i - 6) / 2 <;> dsimp only [xPowGate] <;> omega
    have hX : XPowGate ((i - 6) / 2) < 6 + 2 * ((i - 6) / 2) := by cases (i - 6) / 2 <;> dsimp only [XPowGate] <;> omega
    by_cases hm : (i - 6) % 2 = 0
    · rw [if_pos hm]; dsimp only; exact ⟨by omega, by omega⟩
    · rw [if_neg hm]; dsimp only; exact ⟨by omega, by omega⟩
  · rw [if_neg h6]
    by_cases h7 : i < 6 + 5 * k
    · rw [if_pos h7]; let j := (i - (6 + 2 * k)) / 3
      have hX : XPowGate (j + 1) < 6 + 2 * k := by dsimp only [XPowGate, j]; omega
      have hx : xPowGate (j + 1) < 6 + 2 * k := by dsimp only [xPowGate, j]; omega
      have hc := combGate_lt k j
      by_cases hr0 : (i - (6 + 2 * k)) % 3 = 0
      · rw [if_pos hr0]; dsimp only [j] at hX hc ⊢; exact ⟨by omega, by omega⟩
      · rw [if_neg hr0]
        by_cases hr1 : (i - (6 + 2 * k)) % 3 = 1
        · rw [if_pos hr1]; dsimp only [j] at hx ⊢; exact ⟨by omega, by omega⟩
        · rw [if_neg hr1]; dsimp only [j] at hc ⊢; exact ⟨by omega, by omega⟩
    · rw [if_neg h7]
      by_cases h8 : i = 6 + 5 * k
      · rw [if_pos h8]; have := combGate_lt k k; dsimp only; exact ⟨by omega, by omega⟩
      · rw [if_neg h8]; dsimp only
        have hit : iterGate k (i - (6 + 5 * k + 1)) < i := by cases hsub : i - (6 + 5 * k + 1) <;> dsimp only [iterGate, stepGate] <;> omega
        exact ⟨hit, hit⟩

def homogOrbitPt (r : Nat) : Dyad := ⟨(2 * (r : Int) + 3) * (2 ^ (r + 1) : Int) - 1, r + 1⟩
theorem homogOrbitPt_zero : homogOrbitPt 0 = ⟨5, 1⟩ := rfl
theorem homogOrbitPt_pos (r : Nat) : Dyad.Lt Dyad.zero (homogOrbitPt r) := by
  unfold Dyad.Lt Dyad.zero homogOrbitPt; dsimp only; simp only [Int.zero_mul, Int.pow_zero, Int.mul_one]
  have hp : (2 : Int) ≤ (2 ^ (r + 1) : Int) := by rw [Int.pow_succ]; have := Dyad.pow2_pos_int r; omega
  have h1 : (3 : Int) * 2 ≤ (2 * (r : Int) + 3) * (2 ^ (r + 1) : Int) :=
    Int.mul_le_mul (by omega) hp (by decide) (by omega)
  omega

theorem evalDAG_combShift_base (k : Nat) :
    evalDAG (combShiftDAG k) 4 = bumpPos ∧
    evalDAG (combShiftDAG k) 5 = DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx := by
  have hwf := combShiftDAG_wf k; have hlen := combShiftDAG_length k
  have h0 : evalDAG (combShiftDAG k) 0 = DyadHomeo.genx := by rw [evalDAG_unfold _ hwf 0 (by omega), combShiftDAG_getD k 0 (by omega)]; rfl
  have h1 : evalDAG (combShiftDAG k) 1 = DyadHomeo.genX := by rw [evalDAG_unfold _ hwf 1 (by omega), combShiftDAG_getD k 1 (by omega)]; rfl
  have h2 : evalDAG (combShiftDAG k) 2 = DyadHomeo.lift DyadHomeo.genX := by
    rw [evalDAG_unfold _ hwf 2 (by omega), combShiftDAG_getD k 2 (by omega)]; change DyadHomeo.lift (evalDAG _ 1) = _; rw [h1]
  have h3 : evalDAG (combShiftDAG k) 3 = DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX) := by
    rw [evalDAG_unfold _ hwf 3 (by omega), combShiftDAG_getD k 3 (by omega)]; change DyadHomeo.comp (evalDAG _ 0) (evalDAG _ 2) = _; rw [h0, h2]
  have h4 : evalDAG (combShiftDAG k) 4 = bumpPos := by
    rw [evalDAG_unfold _ hwf 4 (by omega), combShiftDAG_getD k 4 (by omega)]; change DyadHomeo.lift (evalDAG _ 3) = _; rw [h3]; rfl
  have h5 : evalDAG (combShiftDAG k) 5 = DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx := by
    rw [evalDAG_unfold _ hwf 5 (by omega), combShiftDAG_getD k 5 (by omega)]; change DyadHomeo.comp (evalDAG _ 0) (evalDAG _ 0) = _; rw [h0]
  exact ⟨h4, h5⟩

theorem evalDAG_combShift_combGate (k : Nat) :
    ∀ j, j ≤ k → ∀ x, Dyad.Eqv ((evalDAG (combShiftDAG k) (combGate k j)).fwd x)
                               ((slotCombHomeo bumpPos 2 j).fwd x) := by
  have hwf := combShiftDAG_wf k; have hlen := combShiftDAG_length k
  have hxP : ∀ j, j ≤ k → ∀ x, Dyad.Eqv ((evalDAG (combShiftDAG k) (xPowGate j)).fwd x) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ j)).fwd x) := by
    intro j; induction j with
    | zero => intro _ x; dsimp only [xPowGate]; rw [evalDAG_unfold _ hwf 0 (by omega), combShiftDAG_getD k 0 (by omega)]; exact Dyad.eqv_refl _
    | succ m ih =>
      intro hm x; dsimp only [xPowGate]
      rw [evalDAG_unfold _ hwf (6 + 2 * m) (by omega), combShiftDAG_getD k _ (by omega), combShiftGate_xPow k m (by omega)]; dsimp only
      exact Dyad.eqv_trans (Dyad.eqv_trans (ih (by omega) _) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ m)).congr (ih (by omega) x)))
        (Dyad.eqv_symm (DyadHomeo.iterPow_pow2_succ DyadHomeo.genx m x))
  have hXP : ∀ j, j ≤ k → ∀ x, Dyad.Eqv ((evalDAG (combShiftDAG k) (XPowGate j)).fwd x) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ j)).fwd x) := by
    intro j; induction j with
    | zero => intro _ x; dsimp only [XPowGate]; rw [evalDAG_unfold _ hwf 1 (by omega), combShiftDAG_getD k 1 (by omega)]; exact Dyad.eqv_refl _
    | succ m ih =>
      intro hm x; dsimp only [XPowGate]
      rw [evalDAG_unfold _ hwf (7 + 2 * m) (by omega), combShiftDAG_getD k _ (by omega), combShiftGate_XPow k m (by omega)]; dsimp only
      exact Dyad.eqv_trans (Dyad.eqv_trans (ih (by omega) _) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ m)).congr (ih (by omega) x)))
        (Dyad.eqv_symm (DyadHomeo.iterPow_pow2_succ DyadHomeo.genX m x))
  intro j; induction j with
  | zero => intro _ x; unfold combGate slotCombHomeo; rw [(evalDAG_combShift_base k).1]; exact Dyad.eqv_refl _
  | succ m ih =>
    intro hm x; let g0 := 6 + 2 * k + 3 * m; let g1 := g0 + 1; let g2 := g0 + 2
    have hg0 : evalDAG (combShiftDAG k) g0 = DyadHomeo.comp (evalDAG (combShiftDAG k) (XPowGate (m + 1))) (evalDAG (combShiftDAG k) (combGate k m)) := by
      rw [evalDAG_unfold _ hwf g0 (by dsimp only [g0]; omega), combShiftDAG_getD k g0 (by dsimp only [g0]; omega), combShiftGate_comb0 k m (by omega)]
    have hg1 : evalDAG (combShiftDAG k) g1 = DyadHomeo.comp (evalDAG (combShiftDAG k) g0) (evalDAG (combShiftDAG k) (xPowGate (m + 1))) := by
      rw [evalDAG_unfold _ hwf g1 (by dsimp only [g1, g0]; omega), combShiftDAG_getD k g1 (by dsimp only [g1, g0]; omega), combShiftGate_comb1 k m (by omega)]
    have hg2 : evalDAG (combShiftDAG k) g2 = DyadHomeo.comp (evalDAG (combShiftDAG k) (combGate k m)) (evalDAG (combShiftDAG k) g1) := by
      rw [evalDAG_unfold _ hwf g2 (by dsimp only [g2, g0]; omega), combShiftDAG_getD k g2 (by dsimp only [g2, g0]; omega), combShiftGate_comb2 k m (by omega)]
    change Dyad.Eqv ((evalDAG (combShiftDAG k) g2).fwd x) _
    rw [hg2, hg1, hg0]; unfold slotCombHomeo slotConj DyadHomeo.conj DyadHomeo.comp; dsimp only
    rw [show 2 * 2 ^ m = 2 ^ (m + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    exact Dyad.eqv_trans (hxP (m + 1) hm _) ((DyadHomeo.iterPow DyadHomeo.genx (2 ^ (m + 1))).congr
      (Dyad.eqv_trans (ih (by omega) _) ((slotCombHomeo bumpPos 2 m).congr
        (Dyad.eqv_trans (hXP (m + 1) hm _) ((DyadHomeo.iterPow DyadHomeo.genX (2 ^ (m + 1))).congr (ih (by omega) x))))))

theorem evalDAG_combShift_stepGate (k : Nat) (x : Dyad) :
    Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGate k)).fwd x)
             ((DyadHomeo.comp (slotCombHomeo bumpPos 2 k) (DyadHomeo.iterPow DyadHomeo.genx 2)).fwd x) := by
  have hwf := combShiftDAG_wf k; have hlen := combShiftDAG_length k
  rw [evalDAG_unfold _ hwf (stepGate k) (by unfold stepGate; omega), combShiftDAG_getD k (stepGate k) (by unfold stepGate; omega)]
  unfold stepGate; rw [combShiftGate_step k]; dsimp only; rw [(evalDAG_combShift_base k).2]
  exact DyadHomeo.genx.congr (DyadHomeo.genx.congr (evalDAG_combShift_combGate k k (Nat.le_refl k) x))

theorem evalDAG_combShift_iterGate_orbit (k j r : Nat) (hj : j ≤ k) (hr : r + 2 ^ j ≤ 2 ^ k) :
    Dyad.Eqv ((evalDAG (combShiftDAG k) (iterGate k j)).fwd (homogOrbitPt r)) (homogOrbitPt (r + 2 ^ j)) := by
  have hwf := combShiftDAG_wf k; have hlen := combShiftDAG_length k
  have hOne : ∀ i, i < 2 ^ k → Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGate k)).fwd (homogOrbitPt i)) (homogOrbitPt (i + 1)) := by
    intro i hi
    have hlo : Dyad.Lt (Dyad.ofNat (1 + i * 2)) (homogOrbitPt i) := by
      unfold Dyad.Lt Dyad.ofNat homogOrbitPt; dsimp only; simp only [Int.pow_zero, Int.mul_one]
      have hp : (2 : Int) ≤ (2 ^ (i + 1) : Int) := by rw [Int.pow_succ]; have := Dyad.pow2_pos_int i; omega
      have hc : ((1 + i * 2 : Nat) : Int) = (2 * (i : Int) + 3) - 2 := by omega
      rw [hc, Int.sub_mul]; omega
    have hhi : Dyad.Le (homogOrbitPt i) (Dyad.ofNat (1 + (i + 1) * 2)) := by
      unfold Dyad.Le Dyad.ofNat homogOrbitPt; dsimp only; simp only [Int.pow_zero, Int.mul_one]
      have hc : ((1 + (i + 1) * 2 : Nat) : Int) = 2 * (i : Int) + 3 := by omega
      rw [hc]; omega
    have hC := (slotCombHomeo_eval_eqv bumpPos 2 bumpPos_supportedInSlotBand k).2 i (homogOrbitPt i) hi hlo hhi
    have hsub : Dyad.Eqv (Dyad.sub (homogOrbitPt i) (Dyad.ofNat (i * 2))) ⟨3 * (2 ^ (i + 1) : Int) - 1, i + 1⟩ := by
      unfold Dyad.Eqv Dyad.sub homogOrbitPt Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
      have hc : ((i * 2 : Nat) : Int) = 2 * (i : Int) := by omega
      rw [hc, Int.add_mul]; congr 1; omega
    have hgt2 : Dyad.Lt Dyad.two ⟨3 * (2 ^ (i + 1) : Int) - 1, i + 1⟩ := by
      unfold Dyad.Lt Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]
      have hp : (2 : Int) ≤ (2 ^ (i + 1) : Int) := by rw [Int.pow_succ]; have := Dyad.pow2_pos_int i; omega
      omega
    have hle3 : Dyad.Le ⟨3 * (2 ^ (i + 1) : Int) - 1, i + 1⟩ Dyad.three := by
      unfold Dyad.Le Dyad.three; dsimp only; simp only [Int.pow_zero, Int.mul_one]; omega
    have hb : Dyad.Eqv (bumpPos.fwd ⟨3 * (2 ^ (i + 1) : Int) - 1, i + 1⟩) ⟨3 * (2 ^ (i + 2) : Int) - 1, i + 2⟩ :=
      Dyad.eqv_trans (bumpPos_on_2_to_3 hgt2 hle3) (by
        have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; unfold AffineGerm.apply; dsimp only; rw [hn1]
        unfold Dyad.Eqv Dyad.add Dyad.scale2; dsimp only
        simp only [Nat.add_zero, Int.pow_succ, Int.pow_zero]
        have hlin : (3 * (2 ^ i * 2 : Int) - 1) * (1 * 2) + 3 * (2 ^ i * 2 * 2) = (3 * (2 ^ i * 2 * 2) - 1) * 2 := by omega
        rw [hlin, Int.mul_assoc]; congr 1; ac_rfl)
    have hCval : Dyad.Eqv ((slotCombHomeo bumpPos 2 k).fwd (homogOrbitPt i)) ⟨(2 * (i : Int) + 3) * (2 ^ (i + 2) : Int) - 1, i + 2⟩ :=
      Dyad.eqv_trans hC (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpPos.congr hsub) hb) (Dyad.eqv_refl _)) (by
        unfold Dyad.Eqv Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
        congr 1; have hc : ((i * 2 : Nat) : Int) = 2 * (i : Int) := by omega
        rw [hc, Int.add_mul]; omega))
    have hgt1 : Dyad.Lt Dyad.one ((slotCombHomeo bumpPos 2 k).fwd (homogOrbitPt i)) :=
      (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hCval)).mp (by
        unfold Dyad.Lt Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one]
        have hp : (2 : Int) ≤ (2 ^ (i + 2) : Int) := by rw [Int.pow_succ]; have := Dyad.pow2_pos_int (i + 1); omega
        have h2 : (2 : Int) * (2 ^ (i + 2) : Int) ≤ (2 * (i : Int) + 3) * (2 ^ (i + 2) : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (Dyad.pow2_pos_int (i + 2)))
        omega)
    exact Dyad.eqv_trans (evalDAG_combShift_stepGate k (homogOrbitPt i))
      (Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one 2 _ hgt1)
        (Dyad.eqv_trans (Dyad.add_congr hCval (Dyad.eqv_refl _)) (by
          unfold Dyad.Eqv Dyad.add Dyad.ofNat homogOrbitPt; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
          change ((2 * (i : Int) + 3) * (2 ^ (i + 2) : Int) - 1 + 2 * (2 ^ (i + 2) : Int)) * (2 ^ (i + 2) : Int) =
                 ((2 * ((i + 1 : Nat) : Int) + 3) * (2 ^ (i + 2) : Int) - 1) * (2 ^ (i + 2) : Int)
          congr 1; have hc : (2 * ((i + 1 : Nat) : Int) + 3) = (2 * (i : Int) + 3) + 2 := by omega
          rw [hc, Int.add_mul (2 * (i : Int) + 3) 2]; omega)))
  induction j generalizing r with
  | zero => exact hOne r (by simp at hr; omega)
  | succ m ih =>
    have hidx : iterGate k (m + 1) < 6 * k + 7 := by dsimp only [iterGate, stepGate]; omega
    rw [evalDAG_unfold _ hwf (iterGate k (m + 1)) (by rw [hlen]; exact hidx), combShiftDAG_getD k _ hidx]
    change Dyad.Eqv ((match combShiftGate k (6 + 5 * k + m + 1) with
      | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX
      | .lift u => DyadHomeo.lift (evalDAG (combShiftDAG k) u)
      | .cat u w => DyadHomeo.comp (evalDAG (combShiftDAG k) u) (evalDAG (combShiftDAG k) w)).fwd (homogOrbitPt r)) _
    rw [combShiftGate_iter k m]; dsimp only
    have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [h2m] at hr
    have h1 := ih r (by omega) (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right (2 ^ m) (2 ^ m)) r) hr)
    have h2 := ih (r + 2 ^ m) (by omega) (by rw [Nat.add_assoc]; exact hr)
    rw [h2m, ← Nat.add_assoc]
    exact Dyad.eqv_trans ((evalDAG (combShiftDAG k) (iterGate k m)).congr h1) h2

theorem combShift_no_piece_covers_two_orbitPts (k r1 r2 : Nat) (h12 : r1 < r2) (hr2 : r2 < 2 ^ k)
    (pc : MergedBitPiece) (hS : pc.Sound (evalDAG (combShiftDAG k) (combGate k k)))
    (hd1 : pc.InDom (homogOrbitPt r1)) (hd2 : pc.InDom (homogOrbitPt r2)) : False := by
  let pA := homogOrbitPt r1; let pB := Dyad.ofNat (2 * r1 + 3); let pC : Dyad := ⟨4 * (r1 : Int) + 7, 1⟩
  have hAB : Dyad.Lt pA pB := by
    unfold Dyad.Lt pA pB homogOrbitPt Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]
    rw [show ((2 * r1 + 3 : Nat) : Int) = 2 * (r1 : Int) + 3 by omega]; omega
  have hBC : Dyad.Lt pB pC := by unfold Dyad.Lt pB pC Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Dyad.int_pow2_one]; omega
  have hCr2 : Dyad.Lt pC (homogOrbitPt r2) := by
    have h1 : Dyad.Lt (Dyad.ofNat (2 * r2 + 2)) (homogOrbitPt r2) := by
      unfold Dyad.Lt Dyad.ofNat homogOrbitPt; dsimp only; simp only [Int.pow_zero, Int.mul_one]
      have hp : (2 : Int) ≤ (2 ^ (r2 + 1) : Int) := by rw [Int.pow_succ]; have := Dyad.pow2_pos_int r2; omega
      rw [show ((2 * r2 + 2 : Nat) : Int) = (2 * (r2 : Int) + 3) - 1 by omega, Int.sub_mul, Int.one_mul]; omega
    exact Dyad.lt_of_le_of_lt (by unfold Dyad.Le pC Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Dyad.int_pow2_one]; omega) h1
  have hInBetween : ∀ z, Dyad.Lt pA z → Dyad.Lt z (homogOrbitPt r2) → pc.InDom z := fun z h1 h2 => by
    refine ⟨Dyad.lt_trans hd1.1 h1, ?_⟩
    cases hhi : pc.hi with
    | none => trivial
    | some u => have h2u : Dyad.Le (homogOrbitPt r2) u := by have := hd2.2; rw [hhi] at this; exact this
                exact Dyad.le_trans (Dyad.le_of_lt h2) h2u
  have hdB := hInBetween pB hAB (Dyad.lt_trans hBC hCr2)
  have hdC := hInBetween pC (Dyad.lt_trans hAB hBC) hCr2
  have hEval := fun r x hr hlo hhi => Dyad.eqv_trans (evalDAG_combShift_combGate k k (Nat.le_refl k) x)
    ((slotCombHomeo_eval_eqv bumpPos 2 bumpPos_supportedInSlotBand k).2 r x hr hlo hhi)
  have hvalA : Dyad.Eqv (pc.apply pA) ⟨(2 * (r1 : Int) + 3) * (2 ^ (r1 + 2) : Int) - 1, r1 + 2⟩ := by
    have hlo : Dyad.Lt (Dyad.ofNat (1 + r1 * 2)) pA := by
      unfold Dyad.Lt Dyad.ofNat pA homogOrbitPt; dsimp only; simp only [Int.pow_zero, Int.mul_one]
      have hp : (2 : Int) ≤ (2 ^ (r1 + 1) : Int) := by rw [Int.pow_succ]; have := Dyad.pow2_pos_int r1; omega
      rw [show ((1 + r1 * 2 : Nat) : Int) = (2 * (r1 : Int) + 3) - 2 by omega, Int.sub_mul]; omega
    have hhi : Dyad.Le pA (Dyad.ofNat (1 + (r1 + 1) * 2)) := by
      unfold Dyad.Le Dyad.ofNat pA homogOrbitPt; dsimp only; simp only [Int.pow_zero, Int.mul_one]
      rw [show ((1 + (r1 + 1) * 2 : Nat) : Int) = 2 * (r1 : Int) + 3 by omega]; omega
    have hsub : Dyad.Eqv (Dyad.sub pA (Dyad.ofNat (r1 * 2))) ⟨3 * (2 ^ (r1 + 1) : Int) - 1, r1 + 1⟩ := by
      unfold Dyad.Eqv Dyad.sub pA homogOrbitPt Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
      rw [show ((r1 * 2 : Nat) : Int) = 2 * (r1 : Int) by omega, Int.add_mul]; congr 1; omega
    have hb : Dyad.Eqv (bumpPos.fwd ⟨3 * (2 ^ (r1 + 1) : Int) - 1, r1 + 1⟩) ⟨3 * (2 ^ (r1 + 2) : Int) - 1, r1 + 2⟩ :=
      Dyad.eqv_trans (bumpPos_on_2_to_3
        (by unfold Dyad.Lt Dyad.two; dsimp only; simp only [Int.pow_zero, Int.mul_one]
            have hp : (2 : Int) ≤ (2 ^ (r1 + 1) : Int) := by rw [Int.pow_succ]; have := Dyad.pow2_pos_int r1; omega
            omega)
        (by unfold Dyad.Le Dyad.three; dsimp only; simp only [Int.pow_zero, Int.mul_one]; omega))
        (by have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; unfold AffineGerm.apply; dsimp only; rw [hn1]
            unfold Dyad.Eqv Dyad.add Dyad.scale2; dsimp only
            simp only [Nat.add_zero, Int.pow_succ, Int.pow_zero]
            have hlin : (3 * (2 ^ r1 * 2 : Int) - 1) * (1 * 2) + 3 * (2 ^ r1 * 2 * 2) = (3 * (2 ^ r1 * 2 * 2) - 1) * 2 := by omega
            rw [hlin, Int.mul_assoc]; congr 1; ac_rfl)
    exact Dyad.eqv_trans (Dyad.eqv_symm (hS pA hd1)) (Dyad.eqv_trans (hEval r1 pA (by omega) hlo hhi)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpPos.congr hsub) hb) (Dyad.eqv_refl _)) (by
        unfold Dyad.Eqv Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
        congr 1; rw [show ((r1 * 2 : Nat) : Int) = 2 * (r1 : Int) by omega, Int.add_mul]; omega)))
  have hvalB : Dyad.Eqv (pc.apply pB) pB := by
    have h1 := Dyad.eqv_trans (Dyad.eqv_symm (hS pB hdB))
      (hEval r1 pB (by omega) ((Dyad.ofNat_lt_iff _ _).mpr (by omega)) ((Dyad.ofNat_le_iff _ _).mpr (by omega)))
    have hsub : Dyad.Eqv (Dyad.sub pB (Dyad.ofNat (r1 * 2))) Dyad.three := by
      unfold Dyad.Eqv Dyad.sub pB Dyad.ofNat Dyad.three; dsimp only; simp; omega
    have hb : Dyad.Eqv (bumpPos.fwd Dyad.three) Dyad.three :=
      Dyad.eqv_trans (bumpPos_on_2_to_3 (by unfold Dyad.Lt Dyad.two Dyad.three; decide) (Dyad.le_refl _))
        (by unfold Dyad.Eqv AffineGerm.apply Dyad.add Dyad.scale2 Dyad.three; decide)
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpPos.congr hsub) hb) (Dyad.eqv_refl _))
      (by unfold pB Dyad.Eqv Dyad.add Dyad.three Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; omega))
  have hvalC : Dyad.Eqv (pc.apply pC) (Dyad.ofNat (2 * r1 + 4)) := by
    have hlo : Dyad.Lt (Dyad.ofNat (1 + (r1 + 1) * 2)) pC := by unfold Dyad.Lt Dyad.ofNat pC; dsimp only; simp only [Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]; omega
    have hhi : Dyad.Le pC (Dyad.ofNat (1 + (r1 + 1 + 1) * 2)) := by unfold Dyad.Le Dyad.ofNat pC; dsimp only; simp only [Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]; omega
    have h1 := Dyad.eqv_trans (Dyad.eqv_symm (hS pC hdC)) (hEval (r1 + 1) pC (by omega) hlo hhi)
    have hsub : Dyad.Eqv (Dyad.sub pC (Dyad.ofNat ((r1 + 1) * 2))) ⟨3, 1⟩ := by
      unfold Dyad.Eqv Dyad.sub pC Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]; omega
    have hb : Dyad.Eqv (bumpPos.fwd ⟨3, 1⟩) Dyad.two :=
      Dyad.eqv_trans (bumpPos_on_1_to_3half (by unfold Dyad.Lt Dyad.one; decide) (Dyad.le_refl _))
        (by unfold Dyad.Eqv Dyad.sub Dyad.dbl Dyad.one Dyad.two; decide)
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (bumpPos.congr hsub) hb) (Dyad.eqv_refl _))
      (by unfold Dyad.Eqv Dyad.add Dyad.two Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; omega))
  have hSlAB : Dyad.Eqv (Dyad.scale2 (Dyad.sub pB pA) pc.slope) (Dyad.scale2 (Dyad.sub pB pA) (-1)) :=
    Dyad.eqv_trans (Dyad.eqv_symm (MergedBitPiece.apply_sub_eqv pc pA pB)) (Dyad.eqv_trans (Dyad.sub_congr hvalB hvalA) (by
      have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]
      unfold Dyad.Eqv Dyad.sub Dyad.scale2 pB pA homogOrbitPt Dyad.ofNat; dsimp only
      rw [show ((2 * r1 + 3 : Nat) : Int) = 2 * (r1 : Int) + 3 by omega]
      simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]
      have h1 : (2 * (r1 : Int) + 3) * (2 ^ r1 * 2 * 2) - ((2 * (r1 : Int) + 3) * (2 ^ r1 * 2 * 2) - 1) = 1 := by omega
      have h2 : (2 * (r1 : Int) + 3) * (2 ^ r1 * 2) - ((2 * (r1 : Int) + 3) * (2 ^ r1 * 2) - 1) = 1 := by omega
      rw [h1, h2]))
  have hSlBC : Dyad.Eqv (Dyad.scale2 (Dyad.sub pC pB) pc.slope) (Dyad.scale2 (Dyad.sub pC pB) 1) :=
    Dyad.eqv_trans (Dyad.eqv_symm (MergedBitPiece.apply_sub_eqv pc pB pC)) (Dyad.eqv_trans (Dyad.sub_congr hvalC hvalB) (by
      unfold Dyad.Eqv Dyad.sub Dyad.scale2 pC pB Dyad.ofNat; dsimp only
      simp only [Nat.add_zero, Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]; omega))
  have hs1 := Dyad.scale2_inj (by unfold Dyad.Lt Dyad.zero Dyad.sub pB pA homogOrbitPt Dyad.ofNat; dsimp only; rw [show ((2 * r1 + 3 : Nat) : Int) = 2 * (r1 : Int) + 3 by omega]; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul]; omega) hSlAB
  have hs2 := Dyad.scale2_inj (by unfold Dyad.Lt Dyad.zero Dyad.sub pC pB Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Dyad.int_pow2_one, Int.mul_one, Int.zero_mul]; omega) hSlBC
  omega

theorem flatDAG_combShift_exp_lower (k : Nat) :
    let dag := combShiftDAG k
    let res := evalFlatDAG dag dag.length emptyCache (iterGate k k) ⟨5, 1⟩
    Dyad.Eqv res.out (homogOrbitPt (2 ^ k)) ∧
    2 ^ k ≤ (res.cache (combGate k k)).length ∧
    2 ^ k ≤ (res.cache (stepGate k)).length ∧
    2 ^ k ≤ maxWidth res.cache dag.length ∧
    2 ^ k ≤ res.ops ∧
    2 ^ k ≤ res.misses := by
  have hNoStep : ∀ r1 r2, r1 < r2 → r2 < 2 ^ k →
      ∀ pc : MergedBitPiece, pc.Sound (evalDAG (combShiftDAG k) (stepGate k)) →
      pc.InDom (homogOrbitPt r1) → pc.InDom (homogOrbitPt r2) → False := by
    intro r1 r2 h12 hr2 pc hS hd1 hd2
    let pc'' : MergedBitPiece := ⟨Dyad.maxD Dyad.one pc.lo, pc.hi, pc.slope, Dyad.sub pc.offset Dyad.two⟩
    have hS'' : pc''.Sound (evalDAG (combShiftDAG k) (combGate k k)) := by
      intro x hx; have hlo := Dyad.lt_maxD_iff.mp hx.1
      have hsup := (slotCombHomeo_eval_eqv bumpPos 2 bumpPos_supportedInSlotBand k).1
      have hgt1_c : Dyad.Lt Dyad.one ((slotCombHomeo bumpPos 2 k).fwd x) := by
        cases Dyad.le_or_lt x (Dyad.ofNat (1 + 2 * 2 ^ k)) with
        | inl hle => exact (hsup.2 x hlo.1 hle).1
        | inr hgt => exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (hsup.1 x (Or.inr hgt)))).mp hlo.1
      have hadd2 : Dyad.Eqv ((evalDAG (combShiftDAG k) (stepGate k)).fwd x)
                            (Dyad.add ((evalDAG (combShiftDAG k) (combGate k k)).fwd x) Dyad.two) :=
        Dyad.eqv_trans (evalDAG_combShift_stepGate k x) (Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one 2 _ hgt1_c)
          (Dyad.add_congr (Dyad.eqv_symm (evalDAG_combShift_combGate k k (Nat.le_refl k) x)) (Dyad.eqv_refl Dyad.two)))
      have hL := Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ Dyad.two))
        (Dyad.sub_congr (Dyad.eqv_trans (Dyad.eqv_symm hadd2) (hS x ⟨hlo.2, hx.2⟩)) (Dyad.eqv_refl Dyad.two))
      have h3 : ∀ a b c : Dyad, Dyad.Eqv (Dyad.sub (Dyad.add a b) c) (Dyad.add a (Dyad.sub b c)) := fun a b c => by
        unfold Dyad.Eqv Dyad.add Dyad.sub; dsimp only; rw [Nat.add_assoc]; congr 1
        rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
        have t1 : a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) = a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
        have t2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
        have t3 : c.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
        rw [t1, t2, t3]; omega
      exact Dyad.eqv_trans hL (Dyad.eqv_trans (Dyad.sub_congr (pc.apply_eqv_std x) (Dyad.eqv_refl Dyad.two))
        (Dyad.eqv_trans (h3 _ _ _) (Dyad.eqv_symm (pc''.apply_eqv_std x))))
    have hgt1 : ∀ r, Dyad.Lt Dyad.one (homogOrbitPt r) := fun r => by
      unfold Dyad.Lt Dyad.one homogOrbitPt; dsimp only; simp only [Int.pow_zero, Int.mul_one]
      have hp : (2 : Int) ≤ (2 ^ (r + 1) : Int) := by rw [Int.pow_succ]; have := Dyad.pow2_pos_int r; omega
      have h2 : (2 : Int) * (2 ^ (r + 1) : Int) ≤ (2 * (r : Int) + 3) * (2 ^ (r + 1) : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (Dyad.pow2_pos_int (r + 1)))
      omega
    exact combShift_no_piece_covers_two_orbitPts k r1 r2 h12 hr2 pc'' hS''
      ⟨Dyad.lt_maxD_iff.mpr ⟨hgt1 r1, hd1.1⟩, hd1.2⟩ ⟨Dyad.lt_maxD_iff.mpr ⟨hgt1 r2, hd2.1⟩, hd2.2⟩
  exact flatDAG_generic_iterPow2_exp_lower (combShiftDAG k) (combShiftDAG_wf k) k
    (combGate k k) 5 (iterGate k) homogOrbitPt
    (fun j hj => by rw [combShiftDAG_length]; cases j <;> dsimp only [iterGate, stepGate] <;> omega)
    (fun j _ => by cases j <;> dsimp only [iterGate, stepGate] <;> omega)
    (by dsimp only [iterGate]; rw [combShiftDAG_getD k (stepGate k) (by unfold stepGate; omega)]; exact combShiftGate_step k)
    (fun j _ => by rw [combShiftDAG_getD k (iterGate k (j + 1)) (by dsimp only [iterGate, stepGate]; omega)]; exact combShiftGate_iter k j)
    homogOrbitPt_pos
    (fun j r hj hr => evalDAG_combShift_iterGate_orbit k j r hj hr)
    hNoStep
    (fun r1 r2 h12 hr2 => combShift_no_piece_covers_two_orbitPts k r1 r2 h12 hr2)

-- =============================================================================
-- Executable Solvers: Single-Base Highway #4 (`evalSingleCombH4`) vs
-- Highway #4.5 Multi-Comb Automaton Solver (`evalHighway45`)
-- =============================================================================

inductive CombDyad where
  | exact    : Dyad → CombDyad
  | germSlot : Nat → Nat → CombDyad
  deriving DecidableEq, Repr

def combDyadToDyad : CombDyad → Dyad
  | .exact d => d
  | .germSlot slot depth => ⟨((slot + 1 : Nat) : Int) * (2 ^ depth : Int) - 1, depth⟩

theorem combDyadToDyad_germSlot_homog (r : Nat) :
    combDyadToDyad (.germSlot (2 * r + 2) (r + 1)) = homogOrbitPt r := by
  unfold combDyadToDyad homogOrbitPt; dsimp only; rw [show ((2 * r + 2 + 1 : Nat) : Int) = 2 * (r : Int) + 3 by omega]

def detectPow2Tower (dag : List DAGGate) : Nat → Nat → Nat × Nat × Nat
  | 0, v => (v, 0, 1)
  | fuel + 1, v =>
    match dag.getD v .id with
    | .cat u w =>
      if u = w then
        let (base, s, ops) := detectPow2Tower dag fuel u
        (base, s + 1, ops + 1)
      else (v, 0, 1)
    | _ => (v, 0, 1)

def isGenxSqGate (dag : List DAGGate) (v : Nat) : Bool :=
  match dag.getD v .id with
  | .cat a b => dag.getD a .id == .genx && dag.getD b .id == .genx
  | _ => false

def isGenXSqGate (dag : List DAGGate) (v : Nat) : Bool :=
  match dag.getD v .id with
  | .cat a b => dag.getD a .id == .genX && dag.getD b .id == .genX
  | _ => false

/-- Single-base Highway #4 (`68B3`) comb detector: requires `sub1 = sub2` at EVERY doubling level down to stride 2. -/
def detectSlotCombStep (dag : List DAGGate) : Nat → Nat → Nat × Nat × Nat × Nat × Nat × Nat
  | 0, v => (v, 0, 1, 0, 0, 1)
  | fuel + 1, v =>
    match dag.getD v .id with
    | .cat sub1 g1 =>
      match dag.getD g1 .id with
      | .cat g0 shx =>
        match dag.getD g0 .id with
        | .cat shX sub2 =>
          if sub1 = sub2 then
            let (base, d, pX, px, str, ops) := detectSlotCombStep dag fuel sub1
            if d = 0 then
              match dag.getD shX .id, dag.getD shx .id with
              | .cat a1 a2, .cat b1 b2 =>
                if a1 = a2 ∧ b1 = b2 ∧ dag.getD a1 .id = .genX ∧ dag.getD b1 .id = .genx then
                  (base, 1, shX, shx, 2, ops + 6)
                else (v, 0, 1, 0, 0, ops + 4)
              | _, _ => (v, 0, 1, 0, 0, ops + 4)
            else
              match dag.getD shX .id, dag.getD shx .id with
              | .cat a1 a2, .cat b1 b2 =>
                if a1 = pX ∧ a2 = pX ∧ b1 = px ∧ b2 = px then
                  (base, d + 1, shX, shx, str, ops + 6)
                else (v, 0, 1, 0, 0, ops + 4)
              | _, _ => (v, 0, 1, 0, 0, ops + 4)
          else (v, 0, 1, 0, 0, 3)
        | _ => (v, 0, 1, 0, 0, 3)
      | _ => (v, 0, 1, 0, 0, 2)
    | _ => (v, 0, 1, 0, 0, 1)

/-- Highway #4.5 heterogeneous 2-phase multi-comb detector (`O(k)` ops!):
    detects `2^d` doublings of ANY 2-phase heterogeneous block `cat B0 (cat (cat X_0^2 B1) x_0^2)` (`B0 ≠ B1`),
    returning `(some (B0, B1, d, shX, shx), ops)` (capacity = `2 * 2^d = 2^{d+1}` alternating bumps!). -/
def detectHeteroCombStep (dag : List DAGGate) : Nat → Nat → Option (Nat × Nat × Nat × Nat × Nat) × Nat
  | 0, _ => (none, 1)
  | fuel + 1, v =>
    match dag.getD v .id with
    | .cat sub1 g1 =>
      match dag.getD g1 .id with
      | .cat g0 shx =>
        match dag.getD g0 .id with
        | .cat shX sub2 =>
          if sub1 = sub2 then
            match detectHeteroCombStep dag fuel sub1 with
            | (some (b0, b1, d, pX, px), ops) =>
              match dag.getD shX .id, dag.getD shx .id with
              | .cat a1 a2, .cat b1' b2' =>
                if a1 = pX ∧ a2 = pX ∧ b1' = px ∧ b2' = px then
                  (some (b0, b1, d + 1, shX, shx), ops + 6)
                else (none, ops + 4)
              | _, _ => (none, ops + 4)
            | (none, ops) => (none, ops + 3)
          else
            if isGenXSqGate dag shX && isGenxSqGate dag shx then
              (some (sub1, sub2, 0, shX, shx), 6)
            else (none, 3)
        | _ => (none, 3)
      | _ => (none, 2)
    | _ => (none, 1)

structure SolverRes where
  out          : CombDyad
  cache        : DAGCache
  ops          : Nat
  misses       : Nat
  jumps        : Nat
  stepsSkipped : Nat
  isSingleComb : Bool
  isHeteroComb : Bool

/-- **SINGLE-BASE HIGHWAY #4 SOLVER (`evalSingleCombH4` — Faithful Sprint 68B3 Baseline)**:
    Recognizes homogeneous 1-base combs via `detectSlotCombStep`, and falls back to `evalFlatDAG`
    whenever `isSingleComb = false` (including ALL heterogeneous 2-phase combs!). -/
def evalSingleCombH4 (dag : List DAGGate) (v : Nat) (x : CombDyad) : SolverRes :=
  let (stepG, expS, ops1) := detectPow2Tower dag dag.length v
  match dag.getD stepG .id with
  | .cat combG shiftG =>
    if isGenxSqGate dag shiftG then
      let (baseG, combK, _, _, str, ops2) := detectSlotCombStep dag dag.length combG
      match x with
      | .germSlot slot depth =>
        if slot = 2 ∧ 1 ≤ depth ∧ (combK = 0 ∨ str = 2) ∧ expS ≤ combK then
          let rBase := evalFlatDAG dag dag.length emptyCache baseG ⟨5, 1⟩
          let pc := rBase.piece
          if pc.lo == Dyad.two && pc.hi == some Dyad.three && pc.slope == -1 && pc.offset == ⟨3, 1⟩ then
            let t := 2 ^ expS
            ⟨.germSlot (slot + 2 * t) (depth + t), insertAt emptyCache baseG pc, ops1 + ops2 + 6, 1, 1, t, true, false⟩
          else
            let rF := evalFlatDAG dag dag.length emptyCache v (combDyadToDyad x)
            ⟨.exact rF.out, rF.cache, ops1 + ops2 + rF.ops, rF.misses, 0, 0, false, false⟩
        else
          let rF := evalFlatDAG dag dag.length emptyCache v (combDyadToDyad x)
          ⟨.exact rF.out, rF.cache, ops1 + ops2 + rF.ops, rF.misses, 0, 0, false, false⟩
      | .exact u0 =>
        -- Genuine single-base Highway #4 check: fails whenever `detectSlotCombStep` returns `combK < expS`
        -- (in particular `combK = 0` on ALL heterogeneous 2-phase combs `altHeteroCombDAG (m + 1)`!)
        if 1 ≤ expS ∧ expS ≤ combK ∧ str = 2 ∧ Dyad.ltb Dyad.one u0 ∧ Dyad.leb u0 Dyad.three then
          let rBase := evalFlatDAG dag dag.length emptyCache baseG u0
          let pc := rBase.piece
          if pc.inDomBool u0 && Dyad.eqvb (pc.apply u0) u0 then
            let t := 2 ^ expS
            ⟨.exact (Dyad.addAlign u0 (Dyad.ofNat (t * 2))), insertAt emptyCache baseG pc, ops1 + ops2 + 6, 1, 1, t, true, false⟩
          else
            let rF := evalFlatDAG dag dag.length emptyCache v u0
            ⟨.exact rF.out, rF.cache, ops1 + ops2 + rF.ops, rF.misses, 0, 0, false, false⟩
        else
          let rF := evalFlatDAG dag dag.length emptyCache v u0
          ⟨.exact rF.out, rF.cache, ops1 + ops2 + rF.ops, rF.misses, 0, 0, false, false⟩
    else
      let rF := evalFlatDAG dag dag.length emptyCache v (combDyadToDyad x)
      ⟨.exact rF.out, rF.cache, ops1 + rF.ops, rF.misses, 0, 0, false, false⟩
  | _ =>
    let rF := evalFlatDAG dag dag.length emptyCache v (combDyadToDyad x)
    ⟨.exact rF.out, rF.cache, ops1 + rF.ops, rF.misses, 0, 0, false, false⟩

/-- **HIGHWAY #4.5 HETEROGENEOUS MULTI-COMB & ORBIT-AUTOMATON SOLVER (`evalHighway45`)**:
    1. Subsumes Highway #4 on homogeneous 1-phase combs (`W_h45 = 1`, `ops = 7k + 8`);
    2. Recognizes `2^k`-bump 2-phase heterogeneous combs via `detectHeteroCombStep` (`O(k)` ops),
       probes each distinct base bump `B0, B1` ONCE (`maxWidth = 1`, `totalCache ≤ 2`), builds
       the 2-state `OrbitAutomaton`, verifies its cycle closure certificate, and executes
       `multiSlotCombOrbitJump` (`O(1)` stationary / `O(log t)` binary-exponentiated affine jump!)
       across all `t = 2^k` alternating steps!
    3. Cleanly handles `k = 0` (`1` step) and falls back to `evalFlatDAG` on general DAGs. -/
def evalHighway45 (dag : List DAGGate) (v : Nat) (x : CombDyad) : SolverRes :=
  let (stepG, expS, ops1) := detectPow2Tower dag dag.length v
  match dag.getD stepG .id with
  | .cat combG shiftG =>
    if isGenxSqGate dag shiftG then
      match x with
      | .germSlot slot depth =>
        let (baseG, combK, _, _, str, ops2) := detectSlotCombStep dag dag.length combG
        if slot = 2 ∧ 1 ≤ depth ∧ (combK = 0 ∨ str = 2) ∧ expS ≤ combK then
          let rBase := evalFlatDAG dag dag.length emptyCache baseG ⟨5, 1⟩
          let pc := rBase.piece
          if pc.lo == Dyad.two && pc.hi == some Dyad.three && pc.slope == -1 && pc.offset == ⟨3, 1⟩ then
            let t := 2 ^ expS
            ⟨.germSlot (slot + 2 * t) (depth + t), insertAt emptyCache baseG pc, ops1 + ops2 + 6, 1, 1, t, true, false⟩
          else
            let rF := evalFlatDAG dag dag.length emptyCache v (combDyadToDyad x)
            ⟨.exact rF.out, rF.cache, ops1 + ops2 + rF.ops, rF.misses, 0, 0, false, false⟩
        else
          let rF := evalFlatDAG dag dag.length emptyCache v (combDyadToDyad x)
          ⟨.exact rF.out, rF.cache, ops1 + ops2 + rF.ops, rF.misses, 0, 0, false, false⟩
      | .exact u0 =>
        if Dyad.ltb Dyad.one u0 && Dyad.leb u0 Dyad.three then
          if expS = 0 then
            let r0 := evalFlatDAG dag dag.length emptyCache combG u0
            let pc0 := r0.piece
            let u1 := pc0.apply u0
            if Dyad.ltb Dyad.one u1 && pc0.inDomBool u0 then
              ⟨.exact (Dyad.addAlign u1 Dyad.two), insertAt emptyCache combG pc0, ops1 + 8, 1, 1, 1, false, true⟩
            else
              let rF := evalFlatDAG dag dag.length emptyCache v u0
              ⟨.exact rF.out, rF.cache, ops1 + rF.ops, rF.misses, 0, 0, false, false⟩
          else
            let (det, ops2) := detectHeteroCombStep dag dag.length combG
            match det with
            | some (b0, b1, d, _, _) =>
              if expS ≤ d + 1 then
                let r0 := evalFlatDAG dag dag.length emptyCache b0 u0
                let pc0 := r0.piece
                let u1 := pc0.apply u0
                let r1 := evalFlatDAG dag dag.length emptyCache b1 u1
                let pc1 := r1.piece
                let u2 := pc1.apply u1
                if Dyad.ltb Dyad.one u1 && Dyad.leb u1 Dyad.three &&
                   pc0.inDomBool u0 && pc1.inDomBool u1 && Dyad.eqvb u2 u0 then
                  let A : OrbitAutomaton := ⟨[⟨⟨pc0.slope, pc0.offset⟩, 1⟩, ⟨⟨pc1.slope, pc1.offset⟩, 0⟩]⟩
                  let t := 2 ^ expS
                  let outD := multiSlotCombOrbitJump A 0 2 0 t (expS + 1) u0
                  let c2 := insertAt (insertAt emptyCache b0 pc0) b1 pc1
                  ⟨.exact outD, c2, ops1 + ops2 + 12, 2, 1, t, false, true⟩
                else
                  let rF := evalFlatDAG dag dag.length emptyCache v u0
                  ⟨.exact rF.out, rF.cache, ops1 + ops2 + rF.ops, rF.misses, 0, 0, false, false⟩
              else
                let rF := evalFlatDAG dag dag.length emptyCache v u0
                ⟨.exact rF.out, rF.cache, ops1 + ops2 + rF.ops, rF.misses, 0, 0, false, false⟩
            | none =>
              let rF := evalFlatDAG dag dag.length emptyCache v u0
              ⟨.exact rF.out, rF.cache, ops1 + ops2 + rF.ops, rF.misses, 0, 0, false, false⟩
        else
          let rF := evalFlatDAG dag dag.length emptyCache v u0
          ⟨.exact rF.out, rF.cache, ops1 + rF.ops, rF.misses, 0, 0, false, false⟩
    else
      let rF := evalFlatDAG dag dag.length emptyCache v (combDyadToDyad x)
      ⟨.exact rF.out, rF.cache, ops1 + rF.ops, rF.misses, 0, 0, false, false⟩
  | _ =>
    let rF := evalFlatDAG dag dag.length emptyCache v (combDyadToDyad x)
    ⟨.exact rF.out, rF.cache, ops1 + rF.ops, rF.misses, 0, 0, false, false⟩

-- Exact structural detector proofs on BOTH `altHeteroCombDAG k` and `combShiftDAG k`!

theorem detectPow2Tower_altHetero (k : Nat) :
    ∀ j fuel, j ≤ k → j < fuel →
      detectPow2Tower (altHeteroCombDAG k) fuel (altIterGate k j) = (altStepGate k, j, j + 1) := by
  intro j; induction j with
  | zero =>
    intro fuel _ hf; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      unfold detectPow2Tower; dsimp only [altIterGate]
      cases k with
      | zero =>
        dsimp only [altStepGate]; rw [altHeteroCombDAG_getD 0 13 (by decide)]; dsimp only [altHeteroGate]; simp
      | succ m =>
        dsimp only [altStepGate]
        rw [altHeteroCombDAG_getD (m + 1) (13 + 5 * m) (by dsimp only [altHeteroDAGLen]; omega), altHeteroGate_step m]
        dsimp only
        have hne : altCombLvl m m ≠ 8 := by cases m <;> dsimp only [altCombLvl] <;> omega
        simp [hne]
  | succ t ih =>
    intro fuel ht hf; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      cases k with
      | zero => omega
      | succ m =>
        have hgd : (altHeteroCombDAG (m + 1)).getD (altIterGate (m + 1) (t + 1)) .id =
            .cat (altIterGate (m + 1) t) (altIterGate (m + 1) t) := by
          rw [altHeteroCombDAG_getD (m + 1) _ (by dsimp only [altIterGate, altStepGate, altHeteroDAGLen]; omega)]
          exact altHeteroGate_iter m t
        unfold detectPow2Tower; rw [hgd]; dsimp only; simp only [ite_true]; rw [ih f (by omega) (by omega)]

/-- Proof that single-base Highway #4's `detectSlotCombStep` FAILS (`combK = 0`) on `altHeteroCombDAG (m + 1)`! -/
theorem detectSlotCombStep_altHetero_fails (m : Nat) :
    ∀ j fuel, j ≤ m → j < fuel →
      (detectSlotCombStep (altHeteroCombDAG (m + 1)) fuel (altCombLvl m j)).2.1 = 0 := by
  intro j; induction j with
  | zero =>
    intro fuel _ hf; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      unfold detectSlotCombStep; dsimp only [altCombLvl]
      rw [altHeteroCombDAG_base_getD (m + 1) 12 (by omega)]; dsimp only [altHeteroBaseGate]
      rw [altHeteroCombDAG_base_getD (m + 1) 11 (by omega)]; dsimp only [altHeteroBaseGate]
      rw [altHeteroCombDAG_base_getD (m + 1) 10 (by omega)]; dsimp only [altHeteroBaseGate]
      rw [if_neg (by decide)]
  | succ t ih =>
    intro fuel ht hf; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      let g0 := 13 + 2 * m + 3 * t; let g1 := g0 + 1; let g2 := g0 + 2
      have hg2 : (altHeteroCombDAG (m + 1)).getD g2 .id = .cat (altCombLvl m t) g1 := by
        rw [altHeteroCombDAG_getD (m + 1) g2 (by dsimp only [altHeteroDAGLen, g2, g0]; omega)]; exact altHeteroGate_comb2 m t (by omega)
      have hg1 : (altHeteroCombDAG (m + 1)).getD g1 .id = .cat g0 (altxPow (t + 1)) := by
        rw [altHeteroCombDAG_getD (m + 1) g1 (by dsimp only [altHeteroDAGLen, g1, g0]; omega)]; exact altHeteroGate_comb1 m t (by omega)
      have hg0 : (altHeteroCombDAG (m + 1)).getD g0 .id = .cat (altXPow (t + 1)) (altCombLvl m t) := by
        rw [altHeteroCombDAG_getD (m + 1) g0 (by dsimp only [altHeteroDAGLen, g0]; omega)]; exact altHeteroGate_comb0 m t (by omega)
      have hgX : (altHeteroCombDAG (m + 1)).getD (altXPow (t + 1)) .id = .cat (altXPow t) (altXPow t) := by
        rw [altHeteroCombDAG_getD (m + 1) _ (by dsimp only [altXPow, altHeteroDAGLen]; omega)]; exact altHeteroGate_XPow m t (by omega)
      have hgx : (altHeteroCombDAG (m + 1)).getD (altxPow (t + 1)) .id = .cat (altxPow t) (altxPow t) := by
        rw [altHeteroCombDAG_getD (m + 1) _ (by dsimp only [altxPow, altHeteroDAGLen]; omega)]; exact altHeteroGate_xPow m t (by omega)
      have hgX_notGenX : (altHeteroCombDAG (m + 1)).getD (altXPow t) .id ≠ .genX := by
        cases t with
        | zero => dsimp only [altXPow]; rw [altHeteroCombDAG_base_getD (m + 1) 9 (by omega)]; decide
        | succ t' =>
          dsimp only [altXPow]
          rw [altHeteroCombDAG_getD (m + 1) _ (by dsimp only [altHeteroDAGLen]; omega), altHeteroGate_XPow m t' (by omega)]
          intro h; cases h
      change (detectSlotCombStep (altHeteroCombDAG (m + 1)) (f + 1) g2).2.1 = 0
      unfold detectSlotCombStep; rw [hg2]; dsimp only; rw [hg1]; dsimp only; rw [hg0]; dsimp only; simp only [ite_true]
      have hih := ih f (by omega) (by omega)
      generalize hrec : detectSlotCombStep (altHeteroCombDAG (m + 1)) f (altCombLvl m t) = res at hih ⊢
      rcases res with ⟨b, d, pX, px, str, ops⟩; dsimp only at hih ⊢; subst hih; simp only [ite_true]
      rw [hgX, hgx]; dsimp only
      have hne : ¬ (altXPow t = altXPow t ∧ altxPow t = altxPow t ∧
                    (altHeteroCombDAG (m + 1)).getD (altXPow t) .id = .genX ∧
                    (altHeteroCombDAG (m + 1)).getD (altxPow t) .id = .genx) := fun ⟨_, _, h, _⟩ => hgX_notGenX h
      rw [if_neg hne]

/-- Proof that Highway #4.5's `detectHeteroCombStep` SUCCEEDS in `6 * j + 6` ops on `altHeteroCombDAG (m + 1)`! -/
theorem detectHeteroCombStep_altHetero (m : Nat) :
    ∀ j fuel, j ≤ m → j < fuel →
      detectHeteroCombStep (altHeteroCombDAG (m + 1)) fuel (altCombLvl m j) =
        (some (4, 7, j, altXPow j, altxPow j), 6 * j + 6) := by
  intro j; induction j with
  | zero =>
    intro fuel _ hf; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      unfold detectHeteroCombStep; dsimp only [altCombLvl]
      rw [altHeteroCombDAG_base_getD (m + 1) 12 (by omega)]; dsimp only [altHeteroBaseGate]
      rw [altHeteroCombDAG_base_getD (m + 1) 11 (by omega)]; dsimp only [altHeteroBaseGate]
      rw [altHeteroCombDAG_base_getD (m + 1) 10 (by omega)]; dsimp only [altHeteroBaseGate]
      have hXsq : isGenXSqGate (altHeteroCombDAG (m + 1)) 9 = true := by
        unfold isGenXSqGate; rw [altHeteroCombDAG_base_getD (m + 1) 9 (by omega)]; dsimp only [altHeteroBaseGate]
        rw [altHeteroCombDAG_base_getD (m + 1) 1 (by omega)]; rfl
      have hxsq : isGenxSqGate (altHeteroCombDAG (m + 1)) 8 = true := by
        unfold isGenxSqGate; rw [altHeteroCombDAG_base_getD (m + 1) 8 (by omega)]; dsimp only [altHeteroBaseGate]
        rw [altHeteroCombDAG_base_getD (m + 1) 0 (by omega)]; rfl
      simp only [show (4 : Nat) ≠ 7 by decide, ite_false, hXsq, hxsq, Bool.and_self, ite_true]; rfl
  | succ t ih =>
    intro fuel ht hf; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      let g0 := 13 + 2 * m + 3 * t; let g1 := g0 + 1; let g2 := g0 + 2
      have hg2 : (altHeteroCombDAG (m + 1)).getD g2 .id = .cat (altCombLvl m t) g1 := by
        rw [altHeteroCombDAG_getD (m + 1) g2 (by dsimp only [altHeteroDAGLen, g2, g0]; omega)]; exact altHeteroGate_comb2 m t (by omega)
      have hg1 : (altHeteroCombDAG (m + 1)).getD g1 .id = .cat g0 (altxPow (t + 1)) := by
        rw [altHeteroCombDAG_getD (m + 1) g1 (by dsimp only [altHeteroDAGLen, g1, g0]; omega)]; exact altHeteroGate_comb1 m t (by omega)
      have hg0 : (altHeteroCombDAG (m + 1)).getD g0 .id = .cat (altXPow (t + 1)) (altCombLvl m t) := by
        rw [altHeteroCombDAG_getD (m + 1) g0 (by dsimp only [altHeteroDAGLen, g0]; omega)]; exact altHeteroGate_comb0 m t (by omega)
      have hgX : (altHeteroCombDAG (m + 1)).getD (altXPow (t + 1)) .id = .cat (altXPow t) (altXPow t) := by
        rw [altHeteroCombDAG_getD (m + 1) _ (by dsimp only [altXPow, altHeteroDAGLen]; omega)]; exact altHeteroGate_XPow m t (by omega)
      have hgx : (altHeteroCombDAG (m + 1)).getD (altxPow (t + 1)) .id = .cat (altxPow t) (altxPow t) := by
        rw [altHeteroCombDAG_getD (m + 1) _ (by dsimp only [altxPow, altHeteroDAGLen]; omega)]; exact altHeteroGate_xPow m t (by omega)
      change detectHeteroCombStep (altHeteroCombDAG (m + 1)) (f + 1) g2 = _
      unfold detectHeteroCombStep; rw [hg2]; dsimp only; rw [hg1]; dsimp only; rw [hg0]; dsimp only; simp only [ite_true]
      rw [ih f (by omega) (by omega)]; dsimp only; rw [hgX, hgx]; dsimp only; simp only [and_self, ite_true]
      rw [show 6 * t + 6 + 6 = 6 * (t + 1) + 6 by omega]

/-- Single-probe exact pieces of `bumpPos` (gate 4) at `9/4` and `bumpNeg` (gate 7) at `21/8`! -/
theorem evalFlatDAG_altHetero_base4_at_9fourth (k : Nat) :
    (evalFlatDAG (altHeteroCombDAG k) (altHeteroCombDAG k).length emptyCache 4 ⟨9, 2⟩).piece =
      ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩ := by
  have hlen := altHeteroCombDAG_length k
  have hge : 5 ≤ altHeteroDAGLen k := by cases k <;> dsimp only [altHeteroDAGLen] <;> omega
  have hg : ∀ i, i < 13 → (altHeteroCombDAG k).getD i .id = altHeteroBaseGate i := altHeteroCombDAG_base_getD k
  have hce : ∀ v, emptyCache v = [] := fun _ => rfl
  let f := altHeteroDAGLen k - 5
  have hfl : altHeteroDAGLen k = f + 5 := by omega
  rw [hlen, hfl]
  let x1 := Dyad.subOne ⟨9, 2⟩; let p0 := MergedBitPiece.pieceGenx x1; let c0 := insertAt emptyCache 0 p0
  let y0 := p0.apply x1; let x2 := Dyad.subOne y0; let p1 := MergedBitPiece.pieceGenX x2
  have hr0 : evalFlatDAG (altHeteroCombDAG k) (f + 3) emptyCache 0 x1 = ⟨p0, y0, c0, 1, 1⟩ := by
    unfold evalFlatDAG; rw [hce]; unfold findCoveringPiece; dsimp only; rw [hg 0 (by omega)]; rfl
  have hr1 : evalFlatDAG (altHeteroCombDAG k) (f + 2) c0 1 x2 = ⟨p1, p1.apply x2, insertAt c0 1 p1, 1, 1⟩ := by
    have hc01 : c0 1 = [] := rfl
    unfold evalFlatDAG; rw [hc01]; unfold findCoveringPiece; dsimp only; rw [hg 1 (by omega)]; rfl
  have hr2 : evalFlatDAG (altHeteroCombDAG k) (f + 3) c0 2 y0 =
      ⟨MergedBitPiece.liftPiece p1, (MergedBitPiece.liftPiece p1).apply y0, insertAt (insertAt c0 1 p1) 2 (MergedBitPiece.liftPiece p1), 2, 2⟩ := by
    have hc02 : c0 2 = [] := rfl; have hle2 : Dyad.leb y0 Dyad.one = false := by decide
    unfold evalFlatDAG; rw [hc02]; unfold findCoveringPiece; dsimp only; rw [hg 2 (by omega)]; dsimp only [altHeteroBaseGate]
    rw [hle2]; simp only [Bool.false_eq_true, ite_false]; rw [hr1]; rfl
  have hr3 : (evalFlatDAG (altHeteroCombDAG k) (f + 4) emptyCache 3 x1).piece = MergedBitPiece.comp p0 (MergedBitPiece.liftPiece p1) := by
    unfold evalFlatDAG; rw [hce]; unfold findCoveringPiece; dsimp only
    rw [hg 3 (by omega)]; dsimp only [altHeteroBaseGate]; rw [hr0]; dsimp only; rw [hr2]
  have hle1 : Dyad.leb ⟨9, 2⟩ Dyad.one = false := by decide
  unfold evalFlatDAG; rw [hce]; unfold findCoveringPiece; dsimp only
  rw [hg 4 (by omega)]; dsimp only [altHeteroBaseGate]; rw [hle1]; simp only [Bool.false_eq_true, ite_false]
  change MergedBitPiece.liftPiece (evalFlatDAG (altHeteroCombDAG k) (f + 4) emptyCache 3 x1).piece = _
  rw [hr3]; decide

theorem evalFlatDAG_altHetero_base7_at_21eighth (k : Nat) :
    (evalFlatDAG (altHeteroCombDAG k) (altHeteroCombDAG k).length emptyCache 7 ⟨21, 3⟩).piece =
      ⟨⟨5, 1⟩, some Dyad.three, 1, ⟨-3, 0⟩⟩ := by
  have hlen := altHeteroCombDAG_length k
  have hge : 5 ≤ altHeteroDAGLen k := by cases k <;> dsimp only [altHeteroDAGLen] <;> omega
  have hg : ∀ i, i < 13 → (altHeteroCombDAG k).getD i .id = altHeteroBaseGate i := altHeteroCombDAG_base_getD k
  have hce : ∀ v, emptyCache v = [] := fun _ => rfl
  let f := altHeteroDAGLen k - 5
  have hfl : altHeteroDAGLen k = f + 5 := by omega
  rw [hlen, hfl]
  let x1 := Dyad.subOne ⟨21, 3⟩; let x2 := Dyad.subOne x1
  let p0 := MergedBitPiece.pieceGenx x2; let c0 := insertAt emptyCache 0 p0
  let p5 := MergedBitPiece.liftPiece p0; let y5 := p5.apply x1; let c5 := insertAt c0 5 p5
  let p1 := MergedBitPiece.pieceGenX y5
  have hr0 : evalFlatDAG (altHeteroCombDAG k) (f + 2) emptyCache 0 x2 = ⟨p0, p0.apply x2, c0, 1, 1⟩ := by
    unfold evalFlatDAG; rw [hce]; unfold findCoveringPiece; dsimp only; rw [hg 0 (by omega)]; rfl
  have hr5 : evalFlatDAG (altHeteroCombDAG k) (f + 3) emptyCache 5 x1 = ⟨p5, y5, c5, 2, 2⟩ := by
    have hle5 : Dyad.leb x1 Dyad.one = false := by decide
    unfold evalFlatDAG; rw [hce]; unfold findCoveringPiece; dsimp only
    rw [hg 5 (by omega)]; dsimp only [altHeteroBaseGate]; rw [hle5]; simp only [Bool.false_eq_true, ite_false]; rw [hr0]; rfl
  have hr1 : evalFlatDAG (altHeteroCombDAG k) (f + 3) c5 1 y5 = ⟨p1, p1.apply y5, insertAt c5 1 p1, 1, 1⟩ := by
    have hc51 : c5 1 = [] := rfl
    unfold evalFlatDAG; rw [hc51]; unfold findCoveringPiece; dsimp only; rw [hg 1 (by omega)]; rfl
  have hr6 : (evalFlatDAG (altHeteroCombDAG k) (f + 4) emptyCache 6 x1).piece = MergedBitPiece.comp p5 p1 := by
    unfold evalFlatDAG; rw [hce]; unfold findCoveringPiece; dsimp only
    rw [hg 6 (by omega)]; dsimp only [altHeteroBaseGate]; rw [hr5]; dsimp only; rw [hr1]
  have hle7 : Dyad.leb ⟨21, 3⟩ Dyad.one = false := by decide
  unfold evalFlatDAG; rw [hce]; unfold findCoveringPiece; dsimp only
  rw [hg 7 (by omega)]; dsimp only [altHeteroBaseGate]; rw [hle7]; simp only [Bool.false_eq_true, ite_false]
  change MergedBitPiece.liftPiece (evalFlatDAG (altHeteroCombDAG k) (f + 4) emptyCache 6 x1).piece = _
  rw [hr6]; decide

/-- **HIGHWAY #4.5 EXACT `O(k)` TIME, `maxWidth = 1`, `totalCache ≤ 2` ON `altHeteroCombDAG k` (`∀ k`)**! -/
theorem evalHighway45_altHetero_spec (k : Nat) :
    let dag := altHeteroCombDAG k
    let res := evalHighway45 dag (altIterGate k k) (.exact ⟨9, 2⟩)
    Dyad.Eqv (combDyadToDyad res.out) ((evalDAG dag (altIterGate k k)).fwd ⟨9, 2⟩) ∧
    Dyad.Eqv (combDyadToDyad res.out) (altOrbitPt (2 ^ k)) ∧
    maxWidth res.cache dag.length = 1 ∧
    totalCacheEntries res.cache dag.length ≤ 2 ∧
    res.ops ≤ 7 * k + 13 ∧
    res.jumps = 1 ∧
    res.stepsSkipped = 2 ^ k ∧
    res.isHeteroComb = true := by
  dsimp only; let dag := altHeteroCombDAG k
  have hlen := altHeteroCombDAG_length k
  have hpow := detectPow2Tower_altHetero k k dag.length (Nat.le_refl k)
    (by dsimp only [dag]; rw [hlen]; cases k <;> dsimp only [altHeteroDAGLen] <;> omega)
  have hxsq8 : isGenxSqGate dag 8 = true := by
    unfold isGenxSqGate; dsimp only [dag]
    rw [altHeteroCombDAG_base_getD k 8 (by omega)]; dsimp only [altHeteroBaseGate]
    rw [altHeteroCombDAG_base_getD k 0 (by omega)]; rfl
  have hOrb := evalDAG_altHetero_iterGate_orbit k k 0 (Nat.le_refl k) (by simp)
  rw [Nat.zero_add] at hOrb
  have h0eq : altOrbitPt 0 = ⟨9, 2⟩ := rfl
  rw [h0eq] at hOrb
  cases k with
  | zero =>
    have hgdStep : dag.getD 13 .id = .cat 4 8 := by dsimp only [dag]; rw [altHeteroCombDAG_getD 0 13 (by decide)]; rfl
    have hb4 := evalFlatDAG_altHetero_base4_at_9fourth 0
    have hEval : evalHighway45 dag (altIterGate 0 0) (.exact ⟨9, 2⟩) =
        ⟨.exact (Dyad.addAlign ((MergedBitPiece.mk Dyad.two (some Dyad.three) (-1) ⟨3, 1⟩).apply ⟨9, 2⟩) Dyad.two),
         insertAt emptyCache 4 ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩, 9, 1, 1, 1, false, true⟩ := by
      unfold evalHighway45; rw [hpow]; dsimp only [altStepGate]
      rw [hgdStep]; dsimp only; rw [if_pos hxsq8]
      have hchk1 : (Dyad.ltb Dyad.one ⟨9, 2⟩ && Dyad.leb ⟨9, 2⟩ Dyad.three) = true := by decide
      rw [if_pos hchk1, if_pos rfl]
      have hb4' : (evalFlatDAG dag dag.length emptyCache 4 ⟨9, 2⟩).piece = ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩ := hb4
      rw [hb4']
      have hchk2 : (Dyad.ltb Dyad.one ((MergedBitPiece.mk Dyad.two (some Dyad.three) (-1) ⟨3, 1⟩).apply ⟨9, 2⟩) &&
                    (MergedBitPiece.mk Dyad.two (some Dyad.three) (-1) ⟨3, 1⟩).inDomBool ⟨9, 2⟩) = true := by decide
      rw [if_pos hchk2]
    rw [hEval]; dsimp only
    have hout : Dyad.Eqv (combDyadToDyad (.exact (Dyad.addAlign ((MergedBitPiece.mk Dyad.two (some Dyad.three) (-1) ⟨3, 1⟩).apply ⟨9, 2⟩) Dyad.two))) (altOrbitPt 1) := by
      unfold combDyadToDyad Dyad.Eqv MergedBitPiece.apply Dyad.addAlign Dyad.scale2Align Dyad.two altOrbitPt; decide
    have hW : maxWidth (insertAt emptyCache 4 ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩) dag.length = 1 := by
      have hle : maxWidth (insertAt emptyCache 4 ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩) dag.length ≤ 1 :=
        maxWidth_le_of_all_le _ 1 _ (fun v _ => by rw [insertAt_apply, emptyCache_apply]; by_cases h4 : v = 4 <;> simp [h4])
      have hge : 1 ≤ maxWidth (insertAt emptyCache 4 ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩) dag.length := by
        have := width_le_maxWidth (insertAt emptyCache 4 ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩) dag.length 4 (by dsimp only [dag]; rw [hlen]; decide)
        rw [insertAt_apply, emptyCache_apply] at this; simp at this; exact this
      omega
    exact ⟨Dyad.eqv_trans hout (Dyad.eqv_symm hOrb), hout, hW,
           Nat.le_trans (totalCacheEntries_insertAt_empty 4 _ _) (by decide), by decide, rfl, rfl, rfl⟩
  | succ m =>
    have hgdStep : dag.getD (altStepGate (m + 1)) .id = .cat (altCombLvl m m) 8 := by
      dsimp only [dag]; rw [altHeteroCombDAG_getD (m + 1) _ (by dsimp only [altStepGate, altHeteroDAGLen]; omega)]; exact altHeteroGate_step m
    have hdet := detectHeteroCombStep_altHetero m m dag.length (Nat.le_refl m)
      (by dsimp only [dag]; rw [hlen]; dsimp only [altHeteroDAGLen]; omega)
    have hb4 := evalFlatDAG_altHetero_base4_at_9fourth (m + 1)
    have hb7 := evalFlatDAG_altHetero_base7_at_21eighth (m + 1)
    let pc0 : MergedBitPiece := ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩
    let pc1 : MergedBitPiece := ⟨⟨5, 1⟩, some Dyad.three, 1, ⟨-3, 0⟩⟩
    have hu1_eq : pc0.apply ⟨9, 2⟩ = ⟨21, 3⟩ := by decide
    have hEval : evalHighway45 dag (altIterGate (m + 1) (m + 1)) (.exact ⟨9, 2⟩) =
        ⟨.exact (multiSlotCombOrbitJump altAutomaton 0 2 0 (2 ^ (m + 1)) (m + 2) ⟨9, 2⟩),
         insertAt (insertAt emptyCache 4 pc0) 7 pc1,
         (m + 1 + 1) + (6 * m + 6) + 12, 2, 1, 2 ^ (m + 1), false, true⟩ := by
      unfold evalHighway45; rw [hpow]; dsimp only; rw [hgdStep]; dsimp only; rw [hxsq8]; simp only [ite_true]
      have hchk1 : (Dyad.ltb Dyad.one ⟨9, 2⟩ && Dyad.leb ⟨9, 2⟩ Dyad.three) = true := by decide
      rw [hchk1]; simp only [ite_true, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
      rw [hdet]; dsimp only; simp only [Nat.le_refl, ite_true]
      rw [hb4]; dsimp only; change (if (Dyad.ltb Dyad.one (pc0.apply ⟨9, 2⟩) && Dyad.leb (pc0.apply ⟨9, 2⟩) Dyad.three &&
        pc0.inDomBool ⟨9, 2⟩ &&
        (evalFlatDAG dag dag.length emptyCache 7 (pc0.apply ⟨9, 2⟩)).piece.inDomBool (pc0.apply ⟨9, 2⟩) &&
        Dyad.eqvb ((evalFlatDAG dag dag.length emptyCache 7 (pc0.apply ⟨9, 2⟩)).piece.apply (pc0.apply ⟨9, 2⟩)) ⟨9, 2⟩) = true
        then _ else _) = _
      rw [hu1_eq, hb7]; dsimp only
      have hchk2 : (Dyad.ltb Dyad.one ⟨21, 3⟩ && Dyad.leb ⟨21, 3⟩ Dyad.three &&
                    pc0.inDomBool ⟨9, 2⟩ && pc1.inDomBool ⟨21, 3⟩ && Dyad.eqvb (pc1.apply ⟨21, 3⟩) ⟨9, 2⟩) = true := by decide
      rw [hchk2]; simp only [ite_true]; rfl
    rw [hEval]; dsimp only
    have hltBits : 2 ^ (m + 1) < 2 ^ (m + 2) := by rw [Nat.pow_succ 2 (m + 1)]; have : 0 < 2 ^ (m + 1) := Nat.pow_pos (by decide); omega
    have hout : Dyad.Eqv (multiSlotCombOrbitJump altAutomaton 0 2 0 (2 ^ (m + 1)) (m + 2) ⟨9, 2⟩) (altOrbitPt (2 ^ (m + 1))) := by
      have h1 : Dyad.Eqv (multiSlotCombOrbitJump altAutomaton 0 2 0 (2 ^ (m + 1)) (m + 2) ⟨9, 2⟩)
                         (Dyad.add (altAutomaton.evalLiteral 0 (2 ^ (m + 1)) ⟨9, 2⟩) (Dyad.ofNat (2 ^ (m + 1) * 2))) :=
        Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.eqv_trans (AffineGerm.applyAlign_eqv_apply _ _)
          (OrbitAutomaton.automatonJumpGerm_sound altAutomaton altAutomaton_valid 0 (2 ^ (m + 1)) (m + 2) (by decide) hltBits ⟨9, 2⟩))
          (by rw [Nat.zero_add]; exact Dyad.eqv_refl _))
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_congr (altAutomaton_evalLiteral (2 ^ (m + 1))) (Dyad.eqv_refl _))
        (Dyad.eqv_symm (altOrbitPt_eqv_add (2 ^ (m + 1)))))
    have hW : maxWidth (insertAt (insertAt emptyCache 4 pc0) 7 pc1) dag.length = 1 := by
      have hle : maxWidth (insertAt (insertAt emptyCache 4 pc0) 7 pc1) dag.length ≤ 1 :=
        maxWidth_le_of_all_le _ 1 _ (fun v _ => by
          rw [insertAt_apply, insertAt_apply, emptyCache_apply]; by_cases h7 : v = 7
          · subst h7; simp
          · by_cases h4 : v = 4 <;> simp [h7, h4])
      have hge : 1 ≤ maxWidth (insertAt (insertAt emptyCache 4 pc0) 7 pc1) dag.length := by
        have := width_le_maxWidth (insertAt (insertAt emptyCache 4 pc0) 7 pc1) dag.length 7
          (by dsimp only [dag]; rw [hlen]; dsimp only [altHeteroDAGLen]; omega)
        rw [insertAt_apply, insertAt_apply, emptyCache_apply] at this; simp at this; exact this
      omega
    exact ⟨Dyad.eqv_trans hout (Dyad.eqv_symm hOrb), hout, hW,
           totalCacheEntries_insertAt_two 4 7 pc0 pc1 (by decide) _, by omega, rfl, rfl, rfl⟩

/-- **SINGLE-BASE HIGHWAY #4 FAILS ON `altHeteroCombDAG k` (`isSingleComb = false`, `Ω(2^k)` fallback!)**! -/
theorem evalSingleCombH4_altHetero_exp_lower (k : Nat) :
    let dag := altHeteroCombDAG k
    let res := evalSingleCombH4 dag (altIterGate k k) (.exact ⟨9, 2⟩)
    res.isSingleComb = false ∧
    Dyad.Eqv (combDyadToDyad res.out) (altOrbitPt (2 ^ k)) ∧
    2 ^ k ≤ maxWidth res.cache dag.length ∧
    2 ^ k ≤ res.ops ∧
    2 ^ k ≤ res.misses := by
  dsimp only; let dag := altHeteroCombDAG k
  have hlen := altHeteroCombDAG_length k
  have hpow := detectPow2Tower_altHetero k k dag.length (Nat.le_refl k)
    (by dsimp only [dag]; rw [hlen]; cases k <;> dsimp only [altHeteroDAGLen] <;> omega)
  have hxsq8 : isGenxSqGate dag 8 = true := by
    unfold isGenxSqGate; dsimp only [dag]
    rw [altHeteroCombDAG_base_getD k 8 (by omega)]; dsimp only [altHeteroBaseGate]
    rw [altHeteroCombDAG_base_getD k 0 (by omega)]; rfl
  have hgdStep : dag.getD (altStepGate k) .id = .cat (altCombRoot k) 8 := by
    cases k with
    | zero => dsimp only [dag, altStepGate, altCombRoot]; rw [altHeteroCombDAG_getD 0 13 (by decide)]; rfl
    | succ m => dsimp only [dag, altStepGate, altCombRoot]; rw [altHeteroCombDAG_getD (m + 1) _ (by dsimp only [altHeteroDAGLen]; omega)]; exact altHeteroGate_step m
  have hfl := flatDAG_altHetero_exp_lower k
  unfold evalSingleCombH4; rw [hpow]; dsimp only; rw [hgdStep]; dsimp only; rw [hxsq8]; simp only [ite_true]
  cases k with
  | zero =>
    have hfail : ¬ (1 ≤ 0 ∧ 0 ≤ (detectSlotCombStep dag dag.length (altCombRoot 0)).2.1 ∧
                    (detectSlotCombStep dag dag.length (altCombRoot 0)).2.2.2.2.1 = 2 ∧
                    Dyad.ltb Dyad.one ⟨9, 2⟩ = true ∧ Dyad.leb ⟨9, 2⟩ Dyad.three = true) := fun ⟨h, _⟩ => by omega
    rw [if_neg hfail]; dsimp only
    exact ⟨rfl, hfl.1, hfl.2.2.2.1, by have := hfl.2.2.2.2.1; omega, hfl.2.2.2.2.2⟩
  | succ m =>
    have hcomb0 := detectSlotCombStep_altHetero_fails m m dag.length (Nat.le_refl m)
      (by dsimp only [dag]; rw [hlen]; dsimp only [altHeteroDAGLen]; omega)
    dsimp only [altCombRoot]
    have hfail : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ (detectSlotCombStep dag dag.length (altCombLvl m m)).2.1 ∧
                    (detectSlotCombStep dag dag.length (altCombLvl m m)).2.2.2.2.1 = 2 ∧
                    Dyad.ltb Dyad.one ⟨9, 2⟩ = true ∧ Dyad.leb ⟨9, 2⟩ Dyad.three = true) := by
      intro ⟨_, hle, _⟩; dsimp only [dag] at hle; rw [hcomb0] at hle; omega
    rw [if_neg hfail]; dsimp only
    exact ⟨rfl, hfl.1, hfl.2.2.2.1, by have := hfl.2.2.2.2.1; omega, hfl.2.2.2.2.2⟩

-- Tier-2 Homogeneous `combShiftDAG k` specification for BOTH `evalSingleCombH4` AND `evalHighway45`!

theorem detectPow2Tower_combShift (k : Nat) :
    ∀ j fuel, j ≤ k → j < fuel →
      detectPow2Tower (combShiftDAG k) fuel (iterGate k j) = (stepGate k, j, j + 1) := by
  intro j; induction j with
  | zero =>
    intro fuel _ hf; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      unfold detectPow2Tower; dsimp only [iterGate]
      rw [combShiftDAG_getD k (stepGate k) (by unfold stepGate; omega)]
      have hst : combShiftGate k (stepGate k) = .cat (combGate k k) 5 := combShiftGate_step k
      rw [hst]; dsimp only
      have hne5 : combGate k k ≠ 5 := by cases k <;> dsimp only [combGate] <;> omega
      simp [hne5]
  | succ m ih =>
    intro fuel hm hf; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      unfold detectPow2Tower
      rw [combShiftDAG_getD k (iterGate k (m + 1)) (by dsimp only [iterGate, stepGate]; omega)]
      have hit : combShiftGate k (iterGate k (m + 1)) = .cat (iterGate k m) (iterGate k m) := combShiftGate_iter k m
      rw [hit]; dsimp only; simp only [ite_true]; rw [ih f (by omega) (by omega)]

theorem detectSlotCombStep_combShift (k : Nat) :
    ∀ j fuel, j ≤ k → j < fuel →
      detectSlotCombStep (combShiftDAG k) fuel (combGate k j) =
        (4, j, XPowGate j, xPowGate j, if j = 0 then 0 else 2, 6 * j + 1) := by
  intro j; induction j with
  | zero =>
    intro fuel _ hf; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f => unfold detectSlotCombStep combGate; rw [combShiftDAG_getD k 4 (by omega)]; rfl
  | succ m ih =>
    intro fuel hm hf; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      let g0 := 6 + 2 * k + 3 * m; let g1 := g0 + 1; let g2 := g0 + 2
      change detectSlotCombStep (combShiftDAG k) (f + 1) g2 = _
      unfold detectSlotCombStep
      rw [combShiftDAG_getD k g2 (by dsimp only [g2, g0]; omega), combShiftGate_comb2 k m (by omega)]; dsimp only
      rw [combShiftDAG_getD k g1 (by dsimp only [g1, g0]; omega), combShiftGate_comb1 k m (by omega)]; dsimp only
      rw [combShiftDAG_getD k g0 (by dsimp only [g0]; omega), combShiftGate_comb0 k m (by omega)]; dsimp only
      simp only [ite_true]; rw [ih f (by omega) (by omega)]; dsimp only
      have hXg : combShiftGate k (XPowGate (m + 1)) = .cat (XPowGate m) (XPowGate m) := combShiftGate_XPow k m (by omega)
      have hxg : combShiftGate k (xPowGate (m + 1)) = .cat (xPowGate m) (xPowGate m) := combShiftGate_xPow k m (by omega)
      rw [combShiftDAG_getD k (XPowGate (m + 1)) (by dsimp only [XPowGate]; omega), hXg,
          combShiftDAG_getD k (xPowGate (m + 1)) (by dsimp only [xPowGate]; omega), hxg]; dsimp only
      cases m with
      | zero =>
        rw [if_pos rfl]; dsimp only [XPowGate, xPowGate]
        rw [combShiftDAG_getD k 0 (by omega), combShiftDAG_getD k 1 (by omega)]
        have h0 : combShiftGate k 0 = .genx := rfl
        have h1 : combShiftGate k 1 = .genX := rfl
        rw [h0, h1, if_pos ⟨rfl, rfl, rfl, rfl⟩]; rfl
      | succ m' =>
        rw [if_neg (Nat.succ_ne_zero m'), if_pos ⟨rfl, rfl, rfl, rfl⟩, if_neg (Nat.succ_ne_zero m'), if_neg (Nat.succ_ne_zero (m' + 1))]
        rw [show 6 * (m' + 1) + 1 + 6 = 6 * (m' + 1 + 1) + 1 by omega]

theorem evalFlatDAG_combShift_base4_at_5half (k : Nat) :
    (evalFlatDAG (combShiftDAG k) (combShiftDAG k).length emptyCache 4 ⟨5, 1⟩).piece =
      ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩ := by
  rw [combShiftDAG_length]
  have hce : ∀ v, emptyCache v = [] := fun _ => rfl
  have hg4 : (combShiftDAG k).getD 4 .id = .lift 3 := by rw [combShiftDAG_getD k 4 (by omega)]; rfl
  have hg3 : (combShiftDAG k).getD 3 .id = .cat 0 2 := by rw [combShiftDAG_getD k 3 (by omega)]; rfl
  have hg2 : (combShiftDAG k).getD 2 .id = .lift 1 := by rw [combShiftDAG_getD k 2 (by omega)]; rfl
  have hg1 : (combShiftDAG k).getD 1 .id = .genX := by rw [combShiftDAG_getD k 1 (by omega)]; rfl
  have hg0 : (combShiftDAG k).getD 0 .id = .genx := by rw [combShiftDAG_getD k 0 (by omega)]; rfl
  let x1 := Dyad.subOne ⟨5, 1⟩; let p0 := MergedBitPiece.pieceGenx x1; let c0 := insertAt emptyCache 0 p0
  let y0 := p0.apply x1; let x2 := Dyad.subOne y0; let p1 := MergedBitPiece.pieceGenX x2
  have hr0 : evalFlatDAG (combShiftDAG k) (6 * k + 5) emptyCache 0 x1 = ⟨p0, y0, c0, 1, 1⟩ := by
    unfold evalFlatDAG; rw [hce]; unfold findCoveringPiece; dsimp only; rw [hg0]
  have hr1 : evalFlatDAG (combShiftDAG k) (6 * k + 4) c0 1 x2 = ⟨p1, p1.apply x2, insertAt c0 1 p1, 1, 1⟩ := by
    have hc01 : c0 1 = [] := rfl
    unfold evalFlatDAG; rw [hc01]; unfold findCoveringPiece; dsimp only; rw [hg1]
  have hr2 : evalFlatDAG (combShiftDAG k) (6 * k + 5) c0 2 y0 =
      ⟨MergedBitPiece.liftPiece p1, (MergedBitPiece.liftPiece p1).apply y0, insertAt (insertAt c0 1 p1) 2 (MergedBitPiece.liftPiece p1), 2, 2⟩ := by
    have hc02 : c0 2 = [] := rfl; have hle2 : Dyad.leb y0 Dyad.one = false := by decide
    unfold evalFlatDAG; rw [hc02]; unfold findCoveringPiece; dsimp only; rw [hg2]; dsimp only
    rw [hle2]; simp only [Bool.false_eq_true, ite_false]; rw [hr1]; rfl
  have hr3 : (evalFlatDAG (combShiftDAG k) (6 * k + 6) emptyCache 3 x1).piece = MergedBitPiece.comp p0 (MergedBitPiece.liftPiece p1) := by
    unfold evalFlatDAG; rw [hce]; unfold findCoveringPiece; dsimp only
    rw [hg3]; dsimp only; rw [hr0]; dsimp only; rw [hr2]
  have hle1 : Dyad.leb ⟨5, 1⟩ Dyad.one = false := by decide
  unfold evalFlatDAG; rw [hce]; unfold findCoveringPiece; dsimp only
  rw [hg4]; dsimp only; rw [hle1]; simp only [Bool.false_eq_true, ite_false]
  change MergedBitPiece.liftPiece (evalFlatDAG (combShiftDAG k) (6 * k + 6) emptyCache 3 x1).piece = _
  rw [hr3]; decide

theorem evalSingleCombH4_and_H45_combShift_spec (k : Nat) :
    let dag := combShiftDAG k
    let rH4 := evalSingleCombH4 dag (iterGate k k) (.germSlot 2 1)
    let rH45 := evalHighway45 dag (iterGate k k) (.germSlot 2 1)
    rH45.out = rH4.out ∧
    Dyad.Eqv (combDyadToDyad rH4.out) ((evalDAG dag (iterGate k k)).fwd ⟨5, 1⟩) ∧
    maxWidth rH4.cache dag.length = 1 ∧ maxWidth rH45.cache dag.length = 1 ∧
    rH4.ops = 7 * k + 8 ∧ rH45.ops = 7 * k + 8 ∧
    rH4.isSingleComb = true ∧ rH45.isSingleComb = true := by
  dsimp only; let dag := combShiftDAG k; have hlen := combShiftDAG_length k
  have hpow := detectPow2Tower_combShift k k dag.length (Nat.le_refl k) (by dsimp only [dag]; rw [hlen]; omega)
  have hgd : dag.getD (stepGate k) .id = .cat (combGate k k) 5 := by
    dsimp only [dag]; rw [combShiftDAG_getD k (stepGate k) (by unfold stepGate; omega)]; exact combShiftGate_step k
  have hsq5 : isGenxSqGate dag 5 = true := by
    unfold isGenxSqGate; dsimp only [dag]
    have hc5 : combShiftGate k 5 = .cat 0 0 := rfl
    rw [combShiftDAG_getD k 5 (by omega), hc5]; dsimp only; rw [combShiftDAG_getD k 0 (by omega)]; rfl
  have hcomb := detectSlotCombStep_combShift k k dag.length (Nat.le_refl k) (by dsimp only [dag]; rw [hlen]; omega)
  have hbase := evalFlatDAG_combShift_base4_at_5half k
  have hcond : True ∧ 1 ≤ 1 ∧ (k = 0 ∨ (if k = 0 then 0 else 2) = 2) ∧ k ≤ k :=
    ⟨trivial, Nat.le_refl 1, by cases k with | zero => exact Or.inl rfl | succ m => exact Or.inr (by rw [if_neg (Nat.succ_ne_zero m)]), Nat.le_refl k⟩
  have hchk : (Dyad.two == Dyad.two && (some Dyad.three == some Dyad.three) &&
               ((-1 : Int) == -1) && (({ num := 3, exp := 1 } : Dyad) == { num := 3, exp := 1 })) = true := by decide
  have hEqH4 : evalSingleCombH4 dag (iterGate k k) (.germSlot 2 1) =
      ⟨.germSlot (2 + 2 * 2 ^ k) (1 + 2 ^ k), insertAt emptyCache 4 ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩,
       (k + 1) + (6 * k + 1) + 6, 1, 1, 2 ^ k, true, false⟩ := by
    unfold evalSingleCombH4; rw [hpow]; dsimp only; rw [hgd]; dsimp only; rw [hsq5]; simp only [ite_true]
    rw [hcomb]; dsimp only; rw [if_pos hcond, hbase]; dsimp only; rw [if_pos hchk]
  have hEqH45 : evalHighway45 dag (iterGate k k) (.germSlot 2 1) =
      ⟨.germSlot (2 + 2 * 2 ^ k) (1 + 2 ^ k), insertAt emptyCache 4 ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩,
       (k + 1) + (6 * k + 1) + 6, 1, 1, 2 ^ k, true, false⟩ := by
    unfold evalHighway45; rw [hpow]; dsimp only; rw [hgd]; dsimp only; rw [hsq5]; simp only [ite_true]
    rw [hcomb]; dsimp only; rw [if_pos hcond, hbase]; dsimp only; rw [if_pos hchk]
  rw [hEqH4, hEqH45]; dsimp only
  have hsem : Dyad.Eqv (combDyadToDyad (.germSlot (2 + 2 * 2 ^ k) (1 + 2 ^ k))) ((evalDAG dag (iterGate k k)).fwd ⟨5, 1⟩) := by
    rw [Nat.add_comm 2 (2 * 2 ^ k), Nat.add_comm 1 (2 ^ k), combDyadToDyad_germSlot_homog (2 ^ k)]
    have horb := evalDAG_combShift_iterGate_orbit k k 0 (Nat.le_refl k) (by simp)
    rw [Nat.zero_add, homogOrbitPt_zero] at horb; exact Dyad.eqv_symm horb
  have hW : maxWidth (insertAt emptyCache 4 ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩) dag.length = 1 := by
    have hle := maxWidth_le_of_all_le (insertAt emptyCache 4 ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩) 1 dag.length
      (fun v _ => by rw [insertAt_apply, emptyCache_apply]; by_cases h4 : v = 4 <;> simp [h4])
    have hge : 1 ≤ maxWidth (insertAt emptyCache 4 ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩) dag.length := by
      have := width_le_maxWidth (insertAt emptyCache 4 ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩) dag.length 4
        (by dsimp only [dag]; rw [hlen]; omega)
      rw [insertAt_apply, emptyCache_apply] at this; simp at this; exact this
    omega
  exact ⟨rfl, hsem, hW, hW, by omega, by omega, rfl, rfl⟩

/-- **PILLAR 3 HEADLINE THEOREM (`theorem_highway45_strictly_beats_highway4_and_flat`)**:
    100% choice-free machine-verified **STRICT 3-TIER EXPONENTIAL SEPARATION**:
    **`Highway #4.5 ⊊⁻¹ Highway #4 ⊊⁻¹ Highway #1∩#3`**!
    1. **Tier 1 (`Highway #4.5 ⊊⁻¹ Highway #4` on `altHeteroCombDAG k`, `∀ k`)**:
       - Exact Thompson-`F` parity across ALL THREE solvers (`evalHighway45 ≡ evalSingleCombH4 ≡ evalFlatDAG ≡ evalDAG`);
       - Highway #4.5: `maxWidth = 1 ≤ 2`, `totalCache ≤ 2`, `ops ≤ 7 * k + 13` (`O(k)`), `1` `OrbitAutomatonJump`;
       - Single-Base Highway #4 (`evalSingleCombH4`): `isSingleComb = false` (`detectSlotCombStep` returns `combK = 0` for `k ≥ 1`),
         forcing `2^k ≤ W_h4`, `2^k ≤ ops_h4`, `2^k ≤ misses_h4`, and `∀ k ≥ 7, ops_h45 < ops_h4`;
       - Flat `FusedDetLCRangeTable` (`evalFlatDAG`): `2^k ≤ W_flat`, `2^k ≤ ops_flat`, `2^k ≤ misses_flat`;
    2. **Tier 2 (`Highway #4 ⊊⁻¹ Highway #1∩#3` on `combShiftDAG k`, `∀ k`)**:
       - Exact parity across ALL THREE solvers;
       - BOTH Highway #4.5 AND Single-Base Highway #4: `W = 1`, `ops = 7 * k + 8` (`O(k)`), `isSingleComb = true`;
       - Flat `evalFlatDAG`: `2^k ≤ W_flat`, `2^k ≤ ops_flat`, `2^k ≤ misses_flat`, and `∀ k ≥ 7, ops_h4 < ops_flat`! -/
theorem theorem_highway45_strictly_beats_highway4_and_flat (k : Nat) :
    -- Tier 1: Heterogeneous 2-phase `altHeteroCombDAG k` (`Highway #4.5` exponentially beats BOTH `Highway #4` & `Flat`!)
    (let dag := altHeteroCombDAG k
     let rH45 := evalHighway45 dag (altIterGate k k) (.exact ⟨9, 2⟩)
     let rH4 := evalSingleCombH4 dag (altIterGate k k) (.exact ⟨9, 2⟩)
     let rFl := evalFlatDAG dag dag.length emptyCache (altIterGate k k) ⟨9, 2⟩
     DAGWF dag ∧
     Dyad.Eqv (combDyadToDyad rH45.out) ((evalDAG dag (altIterGate k k)).fwd ⟨9, 2⟩) ∧
     Dyad.Eqv (combDyadToDyad rH45.out) (combDyadToDyad rH4.out) ∧
     Dyad.Eqv (combDyadToDyad rH45.out) rFl.out ∧
     maxWidth rH45.cache dag.length ≤ 2 ∧ totalCacheEntries rH45.cache dag.length ≤ 2 ∧ rH45.ops ≤ 7 * k + 13 ∧
     rH4.isSingleComb = false ∧
     2 ^ k ≤ maxWidth rH4.cache dag.length ∧ 2 ^ k ≤ rH4.ops ∧ 2 ^ k ≤ rH4.misses ∧
     2 ^ k ≤ maxWidth rFl.cache dag.length ∧ 2 ^ k ≤ rFl.ops ∧ 2 ^ k ≤ rFl.misses ∧
     (7 ≤ k → rH45.ops < rH4.ops ∧ rH45.ops < rFl.ops)) ∧
    -- Tier 2: Homogeneous 1-phase `combShiftDAG k` (`Highway #4.5` & `Highway #4` BOTH exponentially beat `Flat`!)
    (let dag := combShiftDAG k
     let rH45 := evalHighway45 dag (iterGate k k) (.germSlot 2 1)
     let rH4 := evalSingleCombH4 dag (iterGate k k) (.germSlot 2 1)
     let rFl := evalFlatDAG dag dag.length emptyCache (iterGate k k) ⟨5, 1⟩
     DAGWF dag ∧
     Dyad.Eqv (combDyadToDyad rH45.out) rFl.out ∧
     Dyad.Eqv (combDyadToDyad rH4.out) rFl.out ∧
     maxWidth rH45.cache dag.length = 1 ∧ maxWidth rH4.cache dag.length = 1 ∧
     rH45.ops = 7 * k + 8 ∧ rH4.ops = 7 * k + 8 ∧
     2 ^ k ≤ maxWidth rFl.cache dag.length ∧ 2 ^ k ≤ rFl.ops ∧ 2 ^ k ≤ rFl.misses ∧
     (7 ≤ k → rH4.ops < rFl.ops)) := by
  have hpow7 : ∀ n, 7 ≤ n → 7 * n + 13 < 2 ^ n := by
    intro n; induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro hm; by_cases h7 : m = 6
      · subst h7; decide
      · have hih := ih (by omega); rw [Nat.pow_succ]; omega
  constructor
  · dsimp only
    have h45 := evalHighway45_altHetero_spec k
    have h4 := evalSingleCombH4_altHetero_exp_lower k
    have hfl := flatDAG_altHetero_exp_lower k
    refine ⟨altHeteroCombDAG_wf k, h45.1, Dyad.eqv_trans h45.2.1 (Dyad.eqv_symm h4.2.1),
            Dyad.eqv_trans h45.2.1 (Dyad.eqv_symm hfl.1), by omega, h45.2.2.2.1, h45.2.2.2.2.1,
            h4.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2, hfl.2.2.2.1, hfl.2.2.2.2.1, hfl.2.2.2.2.2, ?_⟩
    intro hk7; have hp := hpow7 k hk7; exact ⟨by omega, by omega⟩
  · dsimp only
    have h4s := evalSingleCombH4_and_H45_combShift_spec k
    have hfl := flatDAG_combShift_exp_lower k
    have horb := evalDAG_combShift_iterGate_orbit k k 0 (Nat.le_refl k) (by simp)
    rw [Nat.zero_add, homogOrbitPt_zero] at horb
    have hpar4 : Dyad.Eqv (combDyadToDyad (evalSingleCombH4 (combShiftDAG k) (iterGate k k) (.germSlot 2 1)).out)
                          (evalFlatDAG (combShiftDAG k) (combShiftDAG k).length emptyCache (iterGate k k) ⟨5, 1⟩).out :=
      Dyad.eqv_trans h4s.2.1 (Dyad.eqv_trans horb (Dyad.eqv_symm hfl.1))
    have hpar45 : Dyad.Eqv (combDyadToDyad (evalHighway45 (combShiftDAG k) (iterGate k k) (.germSlot 2 1)).out)
                           (evalFlatDAG (combShiftDAG k) (combShiftDAG k).length emptyCache (iterGate k k) ⟨5, 1⟩).out := by
      rw [h4s.1]; exact hpar4
    refine ⟨combShiftDAG_wf k, hpar45, hpar4, h4s.2.2.2.1, h4s.2.2.1, h4s.2.2.2.2.2.1, h4s.2.2.2.2.1,
            hfl.2.2.2.1, hfl.2.2.2.2.1, hfl.2.2.2.2.2, ?_⟩
    intro hk7; have hp := hpow7 k hk7; omega

-- =============================================================================
-- SECTION 6: PILLAR 4 — SIX PURE-KERNEL `∅`-POSTULATE `by decide +kernel` WITNESSES
--            & TRACK 69B3 GRAND MASTER CAPSTONE
-- =============================================================================

/-- Pure-kernel (`∅` postulates) checker 1: Exact 3-tier parity (`evalHighway45` vs `evalSingleCombH4`
    vs `evalFlatDAG`) on `altHeteroCombDAG k` for ALL `k = 0, 1, 2, 3, 4` (`1, 2, 4, 8, 16` bumps)! -/
def checkH45VsH4VsFlatParityK0ToK4 : Bool :=
  let chk (k : Nat) : Bool :=
    let dag := altHeteroCombDAG k
    let r45 := evalHighway45 dag (altIterGate k k) (.exact ⟨9, 2⟩)
    let r4  := evalSingleCombH4 dag (altIterGate k k) (.exact ⟨9, 2⟩)
    let rFl := evalFlatDAG dag dag.length emptyCache (altIterGate k k) ⟨9, 2⟩
    Dyad.eqvb (combDyadToDyad r45.out) (combDyadToDyad r4.out) &&
    Dyad.eqvb (combDyadToDyad r45.out) rFl.out &&
    Dyad.eqvb (combDyadToDyad r45.out) (altOrbitPt (2 ^ k)) &&
    (maxWidth r45.cache dag.length == 1) &&
    (totalCacheEntries r45.cache dag.length ≤ 2) &&
    (r45.isHeteroComb == true) &&
    (r4.isSingleComb == false) &&
    (2 ^ k ≤ maxWidth r4.cache dag.length) &&
    (2 ^ k ≤ maxWidth rFl.cache dag.length) &&
    (2 ^ k ≤ rFl.ops)
  chk 0 && chk 1 && chk 2 && chk 3 && chk 4

/-- Pure-kernel (`∅` postulates) checker 2: `k = 10` (`1,024` alternating heterogeneous bumps, `69` gates)! -/
def checkH45K10AltHeteroWitness : Bool :=
  let dag := altHeteroCombDAG 10
  let r45 := evalHighway45 dag (altIterGate 10 10) (.exact ⟨9, 2⟩)
  (dag.length == 69) &&
  Dyad.eqvb (combDyadToDyad r45.out) ⟨8201, 2⟩ &&
  (maxWidth r45.cache dag.length == 1) &&
  (totalCacheEntries r45.cache dag.length == 2) &&
  (r45.ops == 83) &&
  (r45.jumps == 1) &&
  (r45.stepsSkipped == 1024)

/-- Pure-kernel (`∅` postulates) checker 3: `k = 30` (`1,073,741,824` alternating bumps, `189` gates)! -/
def checkH45K30AltHeteroWitness : Bool :=
  let dag := altHeteroCombDAG 30
  let r45 := evalHighway45 dag (altIterGate 30 30) (.exact ⟨9, 2⟩)
  (dag.length == 189) &&
  Dyad.eqvb (combDyadToDyad r45.out) ⟨8589934601, 2⟩ &&
  (maxWidth r45.cache dag.length == 1) &&
  (totalCacheEntries r45.cache dag.length == 2) &&
  (r45.ops == 223) &&
  (r45.jumps == 1) &&
  (r45.stepsSkipped == 1073741824)

/-- Pure-kernel (`∅` postulates) checker 4: `k = 50` (`1,125,899,906,842,624` alternating bumps, `309` gates)! -/
def checkH45K50AltHeteroWitness : Bool :=
  let dag := altHeteroCombDAG 50
  let r45 := evalHighway45 dag (altIterGate 50 50) (.exact ⟨9, 2⟩)
  (dag.length == 309) &&
  Dyad.eqvb (combDyadToDyad r45.out) ⟨9007199254741001, 2⟩ &&
  (maxWidth r45.cache dag.length == 1) &&
  (totalCacheEntries r45.cache dag.length == 2) &&
  (r45.ops == 363) &&
  (r45.jumps == 1) &&
  (r45.stepsSkipped == 1125899906842624)

/-- Pure-kernel (`∅` postulates) checker 5: Multi-regime `OrbitAutomatonJump` (3-state mixed expand/contract
    cycle `s = (-1, +1, -1)` + 4-state lasso automaton with 2-step acyclic transient prefix + 2-state
    alternating cycle up to `t = 2^{50}`) AND Tier-2 homogeneous `combShiftDAG` (`k = 0, 1, 10, 30`)! -/
def checkMultiRegimeAutomatonAndTier2 : Bool :=
  -- (a) 3-state mixed expand/contract cycle (`s0=-1, s1=+1, s2=-1`, net slope `-1`)
  let aut3 : OrbitAutomaton := ⟨[⟨⟨-1, ⟨3, 1⟩⟩, 1⟩, ⟨⟨1, ⟨-3, 0⟩⟩, 2⟩, ⟨⟨-1, ⟨3, 1⟩⟩, 0⟩]⟩
  let ok3 :=
    Dyad.eqvb ((OrbitAutomaton.automatonJumpGerm aut3 0 9 5).applyAlign ⟨9, 2⟩) (aut3.evalLiteral 0 9 ⟨9, 2⟩) &&
    Dyad.eqvb ((OrbitAutomaton.automatonJumpGerm aut3 0 11 5).applyAlign ⟨9, 2⟩) (aut3.evalLiteral 0 11 ⟨9, 2⟩)
  -- (b) 4-state lasso automaton: 2-step acyclic transient (`0 → 1 → 2`) into 2-state alternating cycle (`2 ↔ 3`)!
  let lasso4 : OrbitAutomaton :=
    ⟨[⟨⟨0, ⟨1, 2⟩⟩, 1⟩, ⟨⟨-1, ⟨1, 0⟩⟩, 2⟩, ⟨⟨-1, ⟨3, 1⟩⟩, 3⟩, ⟨⟨1, ⟨-3, 0⟩⟩, 2⟩]⟩
  let okLasso :=
    (OrbitAutomaton.findLasso lasso4 0 == (2, 2)) &&
    Dyad.eqvb ((OrbitAutomaton.automatonJumpGerm lasso4 0 1 4).applyAlign ⟨9, 2⟩) (lasso4.evalLiteral 0 1 ⟨9, 2⟩) &&
    Dyad.eqvb ((OrbitAutomaton.automatonJumpGerm lasso4 0 10 5).applyAlign ⟨9, 2⟩) (lasso4.evalLiteral 0 10 ⟨9, 2⟩) &&
    Dyad.eqvb ((OrbitAutomaton.automatonJumpGerm lasso4 0 11 5).applyAlign ⟨9, 2⟩) (lasso4.evalLiteral 0 11 ⟨9, 2⟩) &&
    Dyad.eqvb ((OrbitAutomaton.automatonJumpGerm lasso4 0 (2 ^ 50 + 2) 52).applyAlign ⟨9, 2⟩) (lasso4.evalLiteral 0 2 ⟨9, 2⟩)
  -- (c) Tier-2 homogeneous `combShiftDAG`: Highway #4 & #4.5 match Flat on `k = 0, 1` & crush `k = 10, 30`
  let rH4_1 := evalSingleCombH4 (combShiftDAG 1) (iterGate 1 1) (.germSlot 2 1)
  let rFl_1 := evalFlatDAG (combShiftDAG 1) (combShiftDAG 1).length emptyCache (iterGate 1 1) ⟨5, 1⟩
  let rH4_30 := evalSingleCombH4 (combShiftDAG 30) (iterGate 30 30) (.germSlot 2 1)
  let rH45_30 := evalHighway45 (combShiftDAG 30) (iterGate 30 30) (.germSlot 2 1)
  let okTier2 :=
    Dyad.eqvb (combDyadToDyad rH4_1.out) rFl_1.out &&
    (rH4_30.out == rH45_30.out) &&
    (rH4_30.ops == 218) && (rH45_30.ops == 218) &&
    (rH4_30.isSingleComb == true) && (rH45_30.isSingleComb == true)
  ok3 && okLasso && okTier2

-- Pure data-only (`∅`-postulate) computational mirror of `nestedSlotComb` for `by decide +kernel` witness 6!
def genxFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
def genXFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
def liftFwd (f : Dyad → Dyad) (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then x else Dyad.addOne (f (Dyad.subOne x))
def iterFwd (f : Dyad → Dyad) : Nat → Dyad → Dyad | 0, x => x | n + 1, x => f (iterFwd f n x)
def slotConjFwd (s : Nat) (f : Dyad → Dyad) (x : Dyad) : Dyad := iterFwd genxFwd s (f (iterFwd genXFwd s x))
def slotCombFwd (f : Dyad → Dyad) (δ : Nat) : Nat → Dyad → Dyad
  | 0, x => f x
  | k + 1, x => slotConjFwd (δ * 2 ^ k) (slotCombFwd f δ k) (slotCombFwd f δ k x)
def nestedSlotCombFwd (f : Dyad → Dyad) (δ : Nat) : List NestedLayer → Dyad → Dyad
  | [], x => f x
  | L :: rest, x => slotCombFwd (nestedSlotCombFwd f δ rest) (nestedWidth δ rest + L.gap) L.expK x
def bumpPosFwd : Dyad → Dyad := liftFwd (fun x => liftFwd genXFwd (genxFwd x))

theorem iterFwd_eq_iterPow (h : DyadHomeo) (f : Dyad → Dyad) (hf : ∀ x, f x = h.fwd x) :
    ∀ n x, iterFwd f n x = (DyadHomeo.iterPow h n).fwd x := by
  intro n; induction n with
  | zero => intro x; rfl
  | succ m ih => intro x; change f (iterFwd f m x) = h.fwd ((DyadHomeo.iterPow h m).fwd x); rw [ih x, hf]

theorem slotCombFwd_eq_slotCombHomeo (B : DyadHomeo) (f : Dyad → Dyad) (hf : ∀ x, f x = B.fwd x) (δ : Nat) :
    ∀ k x, slotCombFwd f δ k x = (slotCombHomeo B δ k).fwd x := by
  intro k; induction k with
  | zero => intro x; exact hf x
  | succ m ih =>
    intro x
    change iterFwd genxFwd (δ * 2 ^ m) (slotCombFwd f δ m (iterFwd genXFwd (δ * 2 ^ m) (slotCombFwd f δ m x))) =
           (DyadHomeo.iterPow DyadHomeo.genx (δ * 2 ^ m)).fwd ((slotCombHomeo B δ m).fwd
             ((DyadHomeo.iterPow DyadHomeo.genX (δ * 2 ^ m)).fwd ((slotCombHomeo B δ m).fwd x)))
    rw [ih x, iterFwd_eq_iterPow DyadHomeo.genX genXFwd (fun _ => rfl), ih,
        iterFwd_eq_iterPow DyadHomeo.genx genxFwd (fun _ => rfl)]

theorem nestedSlotCombFwd_eq_nestedSlotComb (δ : Nat) (levels : List NestedLayer) (x : Dyad) :
    nestedSlotCombFwd bumpPosFwd δ levels x = (nestedSlotComb bumpPos δ levels).fwd x := by
  induction levels generalizing x with
  | nil => rfl
  | cons L rest ih =>
    exact slotCombFwd_eq_slotCombHomeo (nestedSlotComb bumpPos δ rest) (nestedSlotCombFwd bumpPosFwd δ rest) ih _ L.expK x

/-- Pure-kernel (`∅` postulates) checker 6: Depth-2 `TinyChurch`-style nested comb jumps:
    1. Bit-exact parity between literal Thompson-`F` iteration (`nestedSlotCombFwd`, proven pointwise equal
       to `(nestedSlotComb bumpPos 2 [⟨2, 2⟩, ⟨1, 0⟩]).fwd` via `nestedSlotCombFwd_eq_nestedSlotComb`!)
       and `nestedDepth2OrbitJump`;
    2. Scaled depth-2 `TinyChurch` nested comb jumps on drift germ `g = ⟨0, ⟨1, 2⟩⟩` at
       `(kOut = 10, kIn = 10)` (`2^{20} = 1,048,576` nested bumps!) AND `(kOut = 25, kIn = 25)`
       (`2^{50} = 1,125,899,906,842,624` nested bumps!) in `O(1)` kernel ops! -/
def checkNestedDepth2TinyChurchWitness : Bool :=
  -- Literal vs symbolic parity on depth-2 `TinyChurch` nested comb `kOut = 2, kIn = 1, gap = 2 = 1 * δ` (`8` nested bumps + `4` dead-zone gaps)
  let levels : List NestedLayer := [⟨2, 2⟩, ⟨1, 0⟩]
  let F0 : Dyad → Dyad := fun x => iterFwd genxFwd 2 (nestedSlotCombFwd bumpPosFwd 2 levels x)
  let gPos : AffineGerm := ⟨-1, ⟨3, 1⟩⟩
  let lit1 := iterFwd F0 (2 * (2 + 1)) ⟨5, 1⟩
  let sym1 := nestedDepth2OrbitJump gPos 2 1 1 2 5 ⟨5, 1⟩
  let okLit := Dyad.eqvb lit1 sym1
  -- Direct gap-identity check in dead-zone `(1 + 0 * 6 + 4, 1 + 1 * 6] = (5, 7]`!
  let okGap := Dyad.eqvb (nestedSlotCombFwd bumpPosFwd 2 levels ⟨11, 1⟩) ⟨11, 1⟩
  -- Scaled `kOut = 10, kIn = 10` (`2^{20}` nested bumps + `1,024` gaps!) & `kOut = 25, kIn = 25` (`2^{50}` nested bumps!)
  let gStat : AffineGerm := ⟨0, ⟨1, 2⟩⟩  -- drift germ `+1/4` per active bump, stationary `slope = 0`!
  let j20 := nestedDepth2OrbitJump gStat 2 10 1 1024 22 ⟨9, 2⟩
  let j50 := nestedDepth2OrbitJump gStat 2 25 1 (2 ^ 25) 52 ⟨9, 2⟩
  let ok20 := Dyad.eqvb j20 ⟨9 + 1024 * 1024 + 4 * (1024 * 1025 * 2), 2⟩
  let ok50 := Dyad.eqvb j50 ⟨9 + (2 ^ 50 : Int) + 4 * ((2 ^ 25 : Int) * (2 ^ 25 + 1) * 2), 2⟩
  okLit && okGap && ok20 && ok50

/-- Pure-kernel (`∅` postulates) witness 1: Exact 3-tier parity (`k = 0, 1, 2, 3, 4`)! -/
theorem witness_h45_vs_h4_vs_flat_parity_k0_to_k4 : checkH45VsH4VsFlatParityK0ToK4 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness 2: `k = 10` (`1,024` alternating heterogeneous bumps)! -/
theorem witness_h45_k10_1024_alt_hetero_bumps : checkH45K10AltHeteroWitness = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness 3: `k = 30` (`1,073,741,824` alternating bumps)! -/
theorem witness_h45_k30_1billion_alt_hetero_bumps : checkH45K30AltHeteroWitness = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness 4: `k = 50` (`1,125,899,906,842,624` alternating bumps)! -/
theorem witness_h45_k50_1quadrillion_alt_hetero_bumps : checkH45K50AltHeteroWitness = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness 5: Multi-regime cyclic & lasso `OrbitAutomatonJump` + Tier-2! -/
theorem witness_multi_regime_automaton_and_tier2 : checkMultiRegimeAutomatonAndTier2 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness 6: Depth-2 `TinyChurch`-style nested comb jumps (up to `2^{50}` bumps)! -/
theorem witness_nested_depth2_tinychurch_comb_jumps : checkNestedDepth2TinyChurchWitness = true := by decide +kernel

/-- **TRACK 69B3 GRAND MASTER CAPSTONE (`track69b3_highway45_multicomb_automaton_master`)**:
    100% choice-free machine-verified unification of ALL FOUR Track 69B3 pillars:
    1. **Pillar 1**: Exact `O(1)`/`O(d)` projection on `m`-phase heterogeneous combs (`multiSlotCombHomeo`,
       `multiZeroCombHomeo`), genuine non-conjugacy `bumpPos ≇ bumpNeg` in `Homeo⁺(0, ∞)`, and exact
       depth-`d` nested comb projection + dead-zone gap identity (`theorem_nestedComb_exact_projection`);
    2. **Pillar 2**: Constructive lasso decomposition + `O(m + log t)` (`O(m)` stationary) multi-regime
       `OrbitAutomatonJump` soundness against literal `iterPow F_0 t` (`theorem_orbitAutomatonJump_sound`)
       plus depth-2 `TinyChurch` nested comb orbit jumping (`nestedDepth2OrbitJump_sound`);
    3. **Pillar 3**: Strict 3-tier exponential separation **`Highway #4.5 ⊊⁻¹ Highway #4 ⊊⁻¹ Highway #1∩#3`**
       (`theorem_highway45_strictly_beats_highway4_and_flat`) across `altHeteroCombDAG k` & `combShiftDAG k`;
    4. **Pillar 4**: All **6** pure-kernel `∅`-postulate `by decide +kernel` witnesses (`k = 0..4`, `k = 10`,
       `k = 30`, `k = 50`, multi-regime cyclic/lasso automata, and depth-2 `TinyChurch` jumps up to `2^{50}`)! -/
theorem track69b3_highway45_multicomb_automaton_master :
    -- (1) Pillar 1: Non-conjugacy of `bumpPos` & `bumpNeg` + MultiComb + NestedComb exact projection
    ((∀ w : DyadBijection, ¬ (∀ x, Dyad.Lt Dyad.zero x →
        Dyad.Eqv ((DyadHomeo.conj w.inv w.fwd bumpPos).fwd x) (bumpNeg.fwd x))) ∧
     (∀ (Bs : List DyadHomeo) (δ k : Nat), 0 < Bs.length → (∀ B ∈ Bs, SupportedInSlotBand δ B) →
        ∀ (r : Nat) (x : Dyad), r < Bs.length * 2 ^ k →
          Dyad.Lt (Dyad.ofNat (1 + r * δ)) x → Dyad.Le x (Dyad.ofNat (1 + (r + 1) * δ)) →
          Dyad.Eqv ((multiSlotCombHomeo Bs δ k).fwd x)
                   (Dyad.add ((Bs.getD (r % Bs.length) DyadHomeo.id).fwd (Dyad.sub x (Dyad.ofNat (r * δ)))) (Dyad.ofNat (r * δ)))) ∧
     (∀ (B0 : DyadHomeo) (δ : Nat), SupportedInSlotBand δ B0 →
        ∀ (levels : List NestedLayer) (idxs : List Nat) (x : Dyad), ValidNestedPath levels idxs →
          let off := nestedOffset δ levels idxs
          Dyad.Lt (Dyad.ofNat (1 + off)) x → Dyad.Le x (Dyad.ofNat (1 + off + δ)) →
          Dyad.Eqv ((nestedSlotComb B0 δ levels).fwd x) (Dyad.add (B0.fwd (Dyad.sub x (Dyad.ofNat off))) (Dyad.ofNat off)))) ∧
    -- (2) Pillar 2: Multi-Regime `OrbitAutomatonJump` exact soundness against literal `iterPow F_0 t`
    ((∀ (A : OrbitAutomaton) (q0 t bits : Nat) (u : Dyad), A.Valid → q0 < A.states.length → t < 2 ^ bits →
        Dyad.Eqv ((OrbitAutomaton.automatonJumpGerm A q0 t bits).apply u) (A.evalLiteral q0 t u)) ∧
     (∀ (Bs : List DyadHomeo) (δ k : Nat), 0 < Bs.length → (∀ B ∈ Bs, SupportedInSlotBand δ B) →
        ∀ (A : OrbitAutomaton) (q0 r t bits : Nat) (u : Dyad),
          A.Valid → q0 < A.states.length → r + t ≤ Bs.length * 2 ^ k → t < 2 ^ bits →
          (∀ j, j < t →
            let uj := A.evalLiteral q0 j u
            Dyad.Lt Dyad.one uj ∧ Dyad.Le uj (Dyad.ofNat (1 + δ)) ∧
            Dyad.Eqv ((Bs.getD ((r + j) % Bs.length) DyadHomeo.id).fwd uj)
                     ((A.stateAt (A.stepState q0 j)).germ.apply uj)) →
          Dyad.Eqv ((DyadHomeo.iterPow (DyadHomeo.comp (multiSlotCombHomeo Bs δ k) (DyadHomeo.iterPow DyadHomeo.genx δ)) t).fwd
                      (Dyad.add u (Dyad.ofNat (r * δ))))
                   (multiSlotCombOrbitJump A q0 δ r t bits u))) ∧
    -- (3) Pillar 3: Strict 3-Tier Exponential Separation `Highway #4.5 ⊊⁻¹ Highway #4 ⊊⁻¹ Highway #1∩#3` (`∀ k`)
    (∀ k : Nat,
      let dAlt := altHeteroCombDAG k
      let r45 := evalHighway45 dAlt (altIterGate k k) (.exact ⟨9, 2⟩)
      let r4  := evalSingleCombH4 dAlt (altIterGate k k) (.exact ⟨9, 2⟩)
      let rFl := evalFlatDAG dAlt dAlt.length emptyCache (altIterGate k k) ⟨9, 2⟩
      let dHom := combShiftDAG k
      let h4 := evalSingleCombH4 dHom (iterGate k k) (.germSlot 2 1)
      let hFl := evalFlatDAG dHom dHom.length emptyCache (iterGate k k) ⟨5, 1⟩
      DAGWF dAlt ∧
      Dyad.Eqv (combDyadToDyad r45.out) ((evalDAG dAlt (altIterGate k k)).fwd ⟨9, 2⟩) ∧
      maxWidth r45.cache dAlt.length ≤ 2 ∧ totalCacheEntries r45.cache dAlt.length ≤ 2 ∧ r45.ops ≤ 7 * k + 13 ∧
      r4.isSingleComb = false ∧
      2 ^ k ≤ maxWidth r4.cache dAlt.length ∧ 2 ^ k ≤ r4.ops ∧
      2 ^ k ≤ maxWidth rFl.cache dAlt.length ∧ 2 ^ k ≤ rFl.ops ∧
      maxWidth h4.cache dHom.length = 1 ∧ h4.ops = 7 * k + 8 ∧
      2 ^ k ≤ maxWidth hFl.cache dHom.length ∧ 2 ^ k ≤ hFl.ops ∧
      (7 ≤ k → r45.ops < r4.ops ∧ r45.ops < rFl.ops ∧ h4.ops < hFl.ops)) ∧
    -- (4) Pillar 4: Six Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses
    (checkH45VsH4VsFlatParityK0ToK4 = true ∧
     checkH45K10AltHeteroWitness = true ∧
     checkH45K30AltHeteroWitness = true ∧
     checkH45K50AltHeteroWitness = true ∧
     checkMultiRegimeAutomatonAndTier2 = true ∧
     checkNestedDepth2TinyChurchWitness = true) := by
  refine ⟨⟨theorem_bumpPos_not_conj_bumpNeg,
           fun Bs δ k hP hB => (theorem_multiComb_exact_projection.1 Bs δ k hP hB).2,
           fun B0 δ hB0 levels => (theorem_nestedComb_exact_projection B0 δ hB0 levels).2.1⟩,
          ⟨theorem_orbitAutomatonJump_sound.2.1, theorem_orbitAutomatonJump_sound.2.2.1⟩,
          fun k => ?_,
          ⟨witness_h45_vs_h4_vs_flat_parity_k0_to_k4,
           witness_h45_k10_1024_alt_hetero_bumps,
           witness_h45_k30_1billion_alt_hetero_bumps,
           witness_h45_k50_1quadrillion_alt_hetero_bumps,
           witness_multi_regime_automaton_and_tier2,
           witness_nested_depth2_tinychurch_comb_jumps⟩⟩
  have hSep := theorem_highway45_strictly_beats_highway4_and_flat k
  rcases hSep with ⟨hT1, hT2⟩
  exact ⟨hT1.1, hT1.2.1, hT1.2.2.2.2.1, hT1.2.2.2.2.2.1, hT1.2.2.2.2.2.2.1,
         hT1.2.2.2.2.2.2.2.1, hT1.2.2.2.2.2.2.2.2.1, hT1.2.2.2.2.2.2.2.2.2.1,
         hT1.2.2.2.2.2.2.2.2.2.2.2.1, hT1.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hT2.2.2.2.2.1, hT2.2.2.2.2.2.2.1, hT2.2.2.2.2.2.2.2.1, hT2.2.2.2.2.2.2.2.2.1,
         fun hk7 => ⟨(hT1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk7).1,
                     (hT1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk7).2,
                     hT2.2.2.2.2.2.2.2.2.2.2 hk7⟩⟩

end S8S10.Highway45MultiCombAutomaton
