/-!
# Sprint 69 — Track 69B5 (`s8s10-cdd101`):
# Highway #5 — Multi-Nonterminal `PieceSLP` Solver Exponentially Beating Single-Nonterminal
# Highway #4 & Flat `FusedDetLCRangeTable` on `ThueMorseComb`, `FibComb`, & `SignedBflwComb`
Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside imports (`Init`-only), ZERO forbidden tokens across BOTH code AND comments,
- 100% constructive and choice-free across EVERY declaration in the module
  (every declaration depends strictly on a subset of `{propext, Quot.sound}`; all 8 `by decide +kernel` witnesses use `∅`).

### Headline Results Verified in This Module
1. **`theorem_pieceSLP_disjoint_routing_exact_and_O_depth`**: Multi-nonterminal `PieceSLP` grammar
   (`B_1`, `B_2 = B_1^2`, `B_1⁻¹`, plus `DisjShiftComp(A, B, δ)` with `O(1)` span/count/minPref metadata);
   single-point `evalPieceSLP` routes to AT MOST ONE child per gate (`children ≤ height`, `ops ≤ height + 1`,
   `W = O(1)`) with 100% exact equality to Thompson-`F` semantics (`evalSLPHo` & `evalDAG`).
2. **`theorem_pieceSLP_signed_and_tm_orbit_jump_exact`**: Exact `O(k)` compressed `t`-step orbit
   evaluation via `slpPrefixSummary` + exact `2×2` affine germ matrix product (`GermMat2`) across
   `SignedBflw` (balanced `(2^{k-1}, 2^{k-1})`, `netDelta = 0`, `minPref ≥ -1`, `O(1)` block cancellation),
   `ThueMorse` (`(2^{k-1}, 2^{k-1})`, `netDelta = 3 * 2^{k-1}`), and `Fib` (`(Fib(k-2), Fib(k-1))`, `netDelta = Fib(k+1)`).
3. **`theorem_highway5_exponentially_beats_highway4_on_thueMorse_and_fib`**: Concrete `O(k)`-gate wire
   DAGs (`homogCombDAG`, `thueMorseCombDAG`, `fibCombDAG`, `signedBflwCombDAG`) establishing the strict
   three-tier hierarchy **`Highway #5 (PieceSLP) ⊊⁻¹ Highway #4 ⊊⁻¹ Highway #1∩#3`**:
   Highway #5 achieves `W = 1, O(k)` on all 4 families, while Highway #4 fails both syntactically
   (`isSingleComb = false`) and semantically on all 3 breaker families, forcing Highway #4 & Flat into
   `Ω(2^k)` (Thue–Morse & Signed BFLW) and `Ω(Fib(k))` (Fibonacci).
4. **8 Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses & Grand Master Capstone**:
   Small-`k` parity (`Highway #5 == Highway #4 == Flat`) plus `10^9`-scale `ThueMorseCombDAG(30)` (`1.07B`),
   `FibCombDAG(45)` (`1.13B`), `SignedBflwCombDAG(30)` (`1.07B` canceling to `netDelta = 0`), and midpoints.
-/

namespace S8S10.PieceSLPMultiNonterminalSolver

-- =============================================================================
-- SECTION 1: Constructive Exact Dyadic Rationals `Dyad`, Thompson's Group `F`,
--            Disjoint Support Intervals, & Three Concrete Base Germs `{B_1, B_2, B_1⁻¹}`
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
def Eqv (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)
def Le (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)
def Lt (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)
def eqvb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int))
def leb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int))
def ltb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int))
theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := decide_eq_true_iff
theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := decide_eq_true_iff
theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by unfold leb Lt; rw [decide_eq_false_iff_not, Int.not_le]
theorem ltb_false_iff {a b : Dyad} : ltb a b = false ↔ Le b a := by unfold ltb Le; rw [decide_eq_false_iff_not, Int.not_lt]
theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 ^ e : Int) := by
  induction e with | zero => decide | succ k ih => rw [Int.pow_succ]; omega
theorem int_mul_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 : (x - y) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp h1 <;> omega
theorem int_mul_le_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have := Int.mul_lt_mul_of_pos_right (by omega : y < x) hc; omega
theorem int_mul_lt_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have := Int.mul_le_mul_of_nonneg_right (by omega : y ≤ x) (Int.le_of_lt hc); omega
private theorem int_mul_swap (x y z : Int) : x * y * z = x * z * y := by
  rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]
theorem eqv_refl (a : Dyad) : Eqv a a := rfl
theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm
theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  simp only [Eqv] at h1 h2 ⊢; apply int_mul_cancel_right_pos (pow2_pos_int b.exp)
  rw [int_mul_swap a.num, h1, int_mul_swap b.num, h2, int_mul_swap c.num]
theorem le_refl (a : Dyad) : Le a a := Int.le_refl _
theorem le_of_eqv {a b : Dyad} (h : Eqv a b) : Le a b := by unfold Eqv at h; unfold Le; omega
theorem le_of_lt {a b : Dyad} (h : Lt a b) : Le a b := by unfold Lt at h; unfold Le; omega
theorem eqv_of_le_of_le {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by unfold Le at h1 h2; unfold Eqv; omega
theorem le_trans {a b c : Dyad} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  simp only [Le] at h1 h2 ⊢; apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  rw [int_mul_swap a.num, int_mul_swap c.num]; exact Int.le_trans h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_of_le_of_lt {a b c : Dyad} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  unfold Le at h1; simp only [Lt] at h2 ⊢; apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_lt_mul_of_pos_right h2 (pow2_pos_int a.exp)
  rw [int_mul_swap a.num, int_mul_swap c.num]; exact Int.lt_of_le_of_lt h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_of_lt_of_le {a b c : Dyad} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  simp only [Lt] at h1 ⊢; unfold Le at h2; apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_lt_mul_of_pos_right h1 (pow2_pos_int c.exp)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  rw [int_mul_swap a.num, int_mul_swap c.num]; exact Int.lt_of_lt_of_le h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_trans {a b c : Dyad} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := lt_of_lt_of_le h1 (le_of_lt h2)
theorem le_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Le a1 b1 ↔ Le a2 b2 :=
  ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)),
   fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩
theorem lt_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Lt a1 b1 ↔ Lt a2 b2 :=
  ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)),
   fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩
theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by unfold Lt; omega
theorem not_le_of_lt {a b : Dyad} (h : Lt a b) : ¬ Le b a := fun h2 => lt_irrefl (lt_of_lt_of_le h h2)
theorem le_or_lt (a b : Dyad) : Le a b ∨ Lt b a := by unfold Le Lt; omega
theorem leb_congr_left {x y c : Dyad} (h : Eqv x y) : leb x c = leb y c := by
  cases hx : leb x c <;> cases hy : leb y c
  · rfl
  · exact False.elim (not_le_of_lt ((lt_congr (eqv_refl _) h).mp (leb_false_iff.mp hx)) (leb_true_iff.mp hy))
  · exact False.elim (not_le_of_lt ((lt_congr (eqv_refl _) (eqv_symm h)).mp (leb_false_iff.mp hy)) (leb_true_iff.mp hx))
  · rfl
theorem ofNat_le_iff (m n : Nat) : Le (ofNat m) (ofNat n) ↔ m ≤ n := by unfold Le ofNat; dsimp only; simp
theorem ofNat_lt_iff (m n : Nat) : Lt (ofNat m) (ofNat n) ↔ m < n := by unfold Lt ofNat; dsimp only; simp
theorem int_pow2_one : (2 ^ 1 : Int) = 2 := rfl
def add (a b : Dyad) : Dyad := ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
def sub (a b : Dyad) : Dyad := ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
def mul (a b : Dyad) : Dyad := ⟨a.num * b.num, a.exp + b.exp⟩
def addAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * (2 ^ (b.exp - a.exp) : Int) + b.num, b.exp⟩
  else ⟨a.num + b.num * (2 ^ (a.exp - b.exp) : Int), a.exp⟩
def subAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * (2 ^ (b.exp - a.exp) : Int) - b.num, b.exp⟩
  else ⟨a.num - b.num * (2 ^ (a.exp - b.exp) : Int), a.exp⟩
def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def dbl (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + (2 ^ a.exp : Int), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - (2 ^ a.exp : Int), a.exp⟩
def maxD (a b : Dyad) : Dyad := if leb a b then b else a
def minD (a b : Dyad) : Dyad := if leb a b then a else b
def scale2 (a : Dyad) (s : Int) : Dyad :=
  match s with | Int.ofNat k => ⟨a.num * (2 ^ k : Int), a.exp⟩ | Int.negSucc k => ⟨a.num, a.exp + k + 1⟩
def scale2Align (a : Dyad) (s : Int) : Dyad :=
  match s with
  | Int.ofNat k => if k ≤ a.exp then ⟨a.num, a.exp - k⟩ else ⟨a.num * (2 ^ (k - a.exp) : Int), 0⟩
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
        ← Int.mul_assoc (2 ^ (a.exp - b.exp) : Int), hpow]; congr 1 <;> ac_rfl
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
        ← Int.mul_assoc (2 ^ (a.exp - b.exp) : Int), hpow]; congr 1 <;> ac_rfl
theorem scale2Align_eqv_scale2 (a : Dyad) (s : Int) : Eqv (scale2Align a s) (scale2 a s) := by
  cases s with
  | ofNat k =>
    unfold scale2Align scale2 Eqv
    by_cases h : k ≤ a.exp
    · simp only [h, ite_true]
      have hpow : (2 ^ k : Int) * (2 ^ (a.exp - k) : Int) = (2 ^ a.exp : Int) := by
        rw [← Int.pow_add, show k + (a.exp - k) = a.exp by omega]
      rw [Int.mul_assoc, hpow]
    · simp only [h, ite_false]
      have hpow : (2 ^ (k - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ k : Int) := by
        rw [← Int.pow_add, show (k - a.exp) + a.exp = k by omega]
      rw [Int.pow_zero, Int.mul_one, Int.mul_assoc, hpow]
  | negSucc k => exact eqv_refl _
theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (add a1 b1) (add a2 b2) := by
  unfold Eqv at ha hb ⊢; unfold add; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  rw [show a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) by ac_rfl,
      show b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) by ac_rfl,
      show a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) = (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) by ac_rfl,
      show b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) = (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) by ac_rfl, ha, hb]
theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (sub a1 b1) (sub a2 b2) := by
  unfold Eqv at ha hb ⊢; unfold sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul]
  rw [show a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) by ac_rfl,
      show b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) by ac_rfl,
      show a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) = (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) by ac_rfl,
      show b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) = (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) by ac_rfl, ha, hb]
theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by
  unfold Eqv at h ⊢; unfold addOne; dsimp only; rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  unfold Eqv at h ⊢; unfold subOne; dsimp only; rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  unfold Eqv at h ⊢; unfold half; dsimp only; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]
theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  unfold Eqv at h ⊢; unfold dbl; dsimp only; rw [Int.mul_assoc, Int.mul_assoc, h]
theorem scale2_congr (s : Int) {a b : Dyad} (h : Eqv a b) : Eqv (scale2 a s) (scale2 b s) := by
  cases s with
  | ofNat k => unfold Eqv at h ⊢; unfold scale2; dsimp only; rw [int_mul_swap a.num, int_mul_swap b.num, h]
  | negSucc k =>
    unfold Eqv at h ⊢; unfold scale2; dsimp only
    rw [show (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
        show (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
        ← Int.mul_assoc, ← Int.mul_assoc, h]
theorem addOne_eqv_add_one (a : Dyad) : Eqv (addOne a) (add a one) := by unfold Eqv addOne add one; dsimp only; simp
theorem subOne_eqv_sub_one (a : Dyad) : Eqv (subOne a) (sub a one) := by unfold Eqv subOne sub one; dsimp only; simp
theorem half_eqv_scale2_neg1 (a : Dyad) : Eqv (half a) (scale2 a (-1)) := rfl
theorem dbl_eqv_scale2_pos1 (a : Dyad) : Eqv (dbl a) (scale2 a 1) := by
  unfold Eqv dbl scale2; dsimp only; rw [int_pow2_one, Int.mul_comm 2 a.num]
theorem add_zero (a : Dyad) : Eqv (add a zero) a := by unfold Eqv add zero; dsimp only; simp
theorem sub_zero (a : Dyad) : Eqv (sub a zero) a := by unfold Eqv sub zero; dsimp only; simp
theorem add_comm (a b : Dyad) : Eqv (add a b) (add b a) := by unfold Eqv add; dsimp only; rw [Nat.add_comm a.exp b.exp, Int.add_comm]
theorem add_ofNat_ofNat (m n : Nat) : Eqv (add (ofNat m) (ofNat n)) (ofNat (m + n)) := by unfold Eqv add ofNat; dsimp only; simp
theorem add_assoc (a b c : Dyad) : Eqv (add (add a b) c) (add a (add b c)) := by
  unfold Eqv add; dsimp only; rw [Nat.add_assoc a.exp b.exp c.exp]; congr 1
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul,
      show a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) = a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) by ac_rfl,
      show b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) by ac_rfl,
      show c.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) by ac_rfl, Int.add_assoc]
theorem sub_add_cancel (a b : Dyad) : Eqv (sub (add a b) b) a := by
  unfold Eqv sub add; dsimp only; rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul, Int.add_mul,
      show b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) by ac_rfl, Int.add_sub_cancel]; ac_rfl
theorem add_sub_cancel (a b : Dyad) : Eqv (add (sub a b) b) a := by
  unfold Eqv sub add; dsimp only; rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.sub_mul, Int.add_mul, Int.sub_mul,
      show b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) by ac_rfl, Int.sub_add_cancel]; ac_rfl
theorem sub_sub_eq_sub_add (a b c : Dyad) : Eqv (sub (sub a b) c) (sub a (add b c)) := by
  unfold Eqv sub add; dsimp only; rw [Nat.add_assoc]; congr 1; rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.add_mul,
      show a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) = a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) by ac_rfl,
      show b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) by ac_rfl,
      show c.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) by ac_rfl]; omega
theorem lt_add_iff_sub_lt {a b c : Dyad} : Lt (add a c) b ↔ Lt a (sub b c) := by
  unfold Lt add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul,
      show a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) by ac_rfl,
      show c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) by ac_rfl,
      show b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) by ac_rfl]
  exact ⟨fun h => by omega, fun h => by omega⟩
theorem le_add_iff_sub_le {a b c : Dyad} : Le a (add b c) ↔ Le (sub a c) b := by
  unfold Le add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul,
      show a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) by ac_rfl,
      show b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) by ac_rfl,
      show c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) by ac_rfl]
  exact ⟨fun h => by omega, fun h => by omega⟩
theorem add_lt_iff_lt_sub {a b c : Dyad} : Lt a (add b c) ↔ Lt (sub a c) b := by
  unfold Lt add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul,
      show a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) by ac_rfl,
      show b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) by ac_rfl,
      show c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) by ac_rfl]
  exact ⟨fun h => by omega, fun h => by omega⟩
theorem add_le_iff_le_sub {a b c : Dyad} : Le (add a c) b ↔ Le a (sub b c) := by
  unfold Le add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul,
      show a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) by ac_rfl,
      show c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) by ac_rfl,
      show b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) by ac_rfl]
  exact ⟨fun h => by omega, fun h => by omega⟩
theorem lt_maxD_iff {a b x : Dyad} : Lt (maxD a b) x ↔ Lt a x ∧ Lt b x := by
  unfold maxD; cases h : leb a b with
  | true => simp only [ite_true]; exact ⟨fun hbx => ⟨lt_of_le_of_lt (leb_true_iff.mp h) hbx, hbx⟩, fun h' => h'.2⟩
  | false => simp only [Bool.false_eq_true, ite_false]; exact ⟨fun hax => ⟨hax, lt_trans (leb_false_iff.mp h) hax⟩, fun h' => h'.1⟩
theorem le_minD_iff {a b x : Dyad} : Le x (minD a b) ↔ Le x a ∧ Le x b := by
  unfold minD; cases h : leb a b with
  | true => simp only [ite_true]; exact ⟨fun hxa => ⟨hxa, le_trans hxa (leb_true_iff.mp h)⟩, fun h' => h'.1⟩
  | false => simp only [Bool.false_eq_true, ite_false]; exact ⟨fun hxb => ⟨le_trans hxb (le_of_lt (leb_false_iff.mp h)), hxb⟩, fun h' => h'.2⟩
theorem scale2_zero (a : Dyad) : Eqv (scale2 a 0) a := by unfold Eqv scale2; dsimp only; simp
theorem scale2_add (a b : Dyad) (s : Int) : Eqv (scale2 (add a b) s) (add (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold Eqv scale2 add; dsimp only; rw [Int.add_mul]; congr 1
    rw [show a.num * (2 ^ b.exp : Int) * (2 ^ k : Int) = a.num * (2 ^ k : Int) * (2 ^ b.exp : Int) by ac_rfl,
        show b.num * (2 ^ a.exp : Int) * (2 ^ k : Int) = b.num * (2 ^ k : Int) * (2 ^ a.exp : Int) by ac_rfl]
  | negSucc k =>
    unfold Eqv scale2 add; dsimp only
    rw [show (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) = (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add]; congr 1; omega,
        show (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
        show (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
        Int.add_mul, Int.add_mul]; congr 1 <;> ac_rfl
theorem scale2_sub (a b : Dyad) (s : Int) : Eqv (scale2 (sub a b) s) (sub (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold Eqv scale2 sub; dsimp only; rw [Int.sub_mul]; congr 1
    rw [show a.num * (2 ^ b.exp : Int) * (2 ^ k : Int) = a.num * (2 ^ k : Int) * (2 ^ b.exp : Int) by ac_rfl,
        show b.num * (2 ^ a.exp : Int) * (2 ^ k : Int) = b.num * (2 ^ k : Int) * (2 ^ a.exp : Int) by ac_rfl]
  | negSucc k =>
    unfold Eqv scale2 sub; dsimp only
    rw [show (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) = (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add]; congr 1; omega,
        show (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
        show (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
        Int.sub_mul, Int.sub_mul]; congr 1 <;> ac_rfl
theorem scale2_scale2 (a : Dyad) (s1 s2 : Int) : Eqv (scale2 (scale2 a s1) s2) (scale2 a (s1 + s2)) := by
  cases s1 with
  | ofNat k1 => cases s2 with
    | ofNat k2 =>
      change Eqv (scale2 (scale2 a (Int.ofNat k1)) (Int.ofNat k2)) (scale2 a (Int.ofNat (k1 + k2)))
      unfold Eqv scale2; dsimp only; rw [Int.pow_add]; ac_rfl
    | negSucc k2 =>
      by_cases hle : k2 + 1 ≤ k1
      · rw [show Int.ofNat k1 + Int.negSucc k2 = Int.ofNat (k1 - (k2 + 1)) by change (k1 : Int) + -((k2 + 1 : Nat) : Int) = ((k1 - (k2 + 1) : Nat) : Int); omega]
        unfold Eqv scale2; dsimp only
        rw [show (2 ^ (a.exp + k2 + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k2 + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
            ← show (2 ^ (k1 - (k2 + 1)) : Int) * (2 ^ (k2 + 1) : Int) = (2 ^ k1 : Int) by rw [← Int.pow_add, show k1 - (k2 + 1) + (k2 + 1) = k1 by omega]]; ac_rfl
      · rw [show Int.ofNat k1 + Int.negSucc k2 = Int.negSucc (k2 - k1) by change (k1 : Int) + -((k2 + 1 : Nat) : Int) = -((k2 - k1 + 1 : Nat) : Int); omega]
        unfold Eqv scale2; dsimp only
        rw [show (2 ^ (a.exp + k2 + 1) : Int) = (2 ^ k1 : Int) * (2 ^ (a.exp + (k2 - k1) + 1) : Int) by rw [← Int.pow_add]; congr 1; omega]; ac_rfl
  | negSucc k1 => cases s2 with
    | ofNat k2 =>
      by_cases hle : k1 + 1 ≤ k2
      · rw [show Int.negSucc k1 + Int.ofNat k2 = Int.ofNat (k2 - (k1 + 1)) by change -((k1 + 1 : Nat) : Int) + (k2 : Int) = ((k2 - (k1 + 1) : Nat) : Int); omega]
        unfold Eqv scale2; dsimp only
        rw [show (2 ^ (a.exp + k1 + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k1 + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
            ← show (2 ^ (k2 - (k1 + 1)) : Int) * (2 ^ (k1 + 1) : Int) = (2 ^ k2 : Int) by rw [← Int.pow_add, show k2 - (k1 + 1) + (k1 + 1) = k2 by omega]]; ac_rfl
      · rw [show Int.negSucc k1 + Int.ofNat k2 = Int.negSucc (k1 - k2) by change -((k1 + 1 : Nat) : Int) + (k2 : Int) = -((k1 - k2 + 1 : Nat) : Int); omega]
        unfold Eqv scale2; dsimp only
        rw [show (2 ^ (a.exp + k1 + 1) : Int) = (2 ^ k2 : Int) * (2 ^ (a.exp + (k1 - k2) + 1) : Int) by rw [← Int.pow_add]; congr 1; omega]; ac_rfl
    | negSucc k2 =>
      rw [show Int.negSucc k1 + Int.negSucc k2 = Int.negSucc (k1 + k2 + 1) by change -((k1 + 1 : Nat) : Int) + -((k2 + 1 : Nat) : Int) = -((k1 + k2 + 1 + 1 : Nat) : Int); omega]
      unfold Eqv scale2; dsimp only; rw [show a.exp + k1 + 1 + k2 + 1 = a.exp + (k1 + k2 + 1) + 1 by omega]
theorem scale2_scale2_neg (a : Dyad) (s : Int) : Eqv (scale2 (scale2 a s) (-s)) a := by
  have h1 := scale2_scale2 a s (-s); rw [Int.add_right_neg] at h1; exact eqv_trans h1 (scale2_zero a)
theorem scale2_lt_iff (s : Int) {a b : Dyad} : Lt (scale2 a s) (scale2 b s) ↔ Lt a b := by
  cases s with
  | ofNat k =>
    unfold Lt scale2; dsimp only; rw [int_mul_swap a.num, int_mul_swap b.num]
    exact ⟨int_mul_lt_cancel_right_pos (pow2_pos_int k), fun h => Int.mul_lt_mul_of_pos_right h (pow2_pos_int k)⟩
  | negSucc k =>
    unfold Lt scale2; dsimp only
    rw [show (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
        show (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
        ← Int.mul_assoc, ← Int.mul_assoc]
    exact ⟨int_mul_lt_cancel_right_pos (pow2_pos_int (k + 1)), fun h => Int.mul_lt_mul_of_pos_right h (pow2_pos_int (k + 1))⟩
theorem scale2_le_iff (s : Int) {a b : Dyad} : Le (scale2 a s) (scale2 b s) ↔ Le a b := by
  cases s with
  | ofNat k =>
    unfold Le scale2; dsimp only; rw [int_mul_swap a.num, int_mul_swap b.num]
    exact ⟨int_mul_le_cancel_right_pos (pow2_pos_int k), fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int k))⟩
  | negSucc k =>
    unfold Le scale2; dsimp only
    rw [show (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
        show (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc],
        ← Int.mul_assoc, ← Int.mul_assoc]
    exact ⟨int_mul_le_cancel_right_pos (pow2_pos_int (k + 1)), fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int (k + 1)))⟩
theorem scale2_inj {d : Dyad} {s1 s2 : Int} (hd : Lt zero d) (hsc : Eqv (scale2 d s1) (scale2 d s2)) : s1 = s2 := by
  have h2 := eqv_trans (eqv_symm (scale2_scale2 d s1 (-s2))) (eqv_trans (scale2_congr (-s2) hsc) (scale2_scale2_neg d s2))
  have hd_pos : (0 : Int) < d.num := by unfold Lt zero at hd; dsimp only at hd; simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at hd; exact hd
  cases hdiff : s1 + -s2 with
  | ofNat m => cases m with
    | zero => change s1 + -s2 = 0 at hdiff; omega
    | succ m' =>
      rw [hdiff] at h2; unfold Eqv scale2 at h2; dsimp only at h2
      have hpow : (2 : Int) ≤ (2 ^ (m' + 1) : Int) := by rw [Int.pow_succ]; have := pow2_pos_int m'; omega
      have hmul := int_mul_cancel_right_pos (pow2_pos_int d.exp) h2
      have := Int.mul_le_mul_of_nonneg_left hpow (by omega : (0 : Int) ≤ d.num); omega
  | negSucc m' =>
    rw [hdiff] at h2; unfold Eqv scale2 at h2; dsimp only at h2
    have h2' : d.num * (2 ^ d.exp : Int) = (d.num * (2 ^ (m' + 1) : Int)) * (2 ^ d.exp : Int) := by
      rw [h2, show (2 ^ (d.exp + m' + 1) : Int) = (2 ^ d.exp : Int) * (2 ^ (m' + 1) : Int) by rw [← Int.pow_add, Nat.add_assoc]]; ac_rfl
    have hmul := int_mul_cancel_right_pos (pow2_pos_int d.exp) h2'
    have hpow : (2 : Int) ≤ (2 ^ (m' + 1) : Int) := by rw [Int.pow_succ]; have := pow2_pos_int m'; omega
    have := Int.mul_le_mul_of_nonneg_left hpow (by omega : (0 : Int) ≤ d.num); omega
theorem scale2_one_mul (a : Dyad) (s : Int) : Eqv (mul (scale2 one s) a) (scale2 a s) := by
  cases s with
  | ofNat k => unfold Eqv mul scale2 one; dsimp only; rw [Nat.zero_add, Int.one_mul, Int.mul_comm (2 ^ k : Int) a.num]
  | negSucc k => unfold Eqv mul scale2 one; dsimp only; rw [Int.one_mul]; congr 2; omega
theorem mul_assoc (a b c : Dyad) : Eqv (mul (mul a b) c) (mul a (mul b c)) := by
  unfold Eqv mul; dsimp only; rw [Nat.add_assoc]; ac_rfl

end Dyad

-- =============================================================================
-- Thompson's Group `F` Homeomorphisms (`DyadHomeo`), Slot Conjugation, & Disjoint Support
-- =============================================================================

/-- Proof-free forward evaluators for Thompson's group `F` generators & lifts (zero postulates `∅`). -/
def genxFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
def genXFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
def liftFwd (f : Dyad → Dyad) (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then x else Dyad.addOne (f (Dyad.subOne x))

/-- Respectful dyadic map `Dyad → Dyad` representing an element of Thompson's group `F`. -/
structure DyadHomeo where
  fwd   : Dyad → Dyad
  congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)

namespace DyadHomeo
def id : DyadHomeo := ⟨fun x => x, fun h => h⟩
def comp (h1 h2 : DyadHomeo) : DyadHomeo := ⟨fun x => h2.fwd (h1.fwd x), fun h => h2.congr (h1.congr h)⟩

/-- Generator `x_0`: `2x` on `(0, 1]`, `x + 1` on `(1, ∞)`. -/
def genx : DyadHomeo := ⟨genxFwd, fun {x y} h => by
  unfold genxFwd; rw [Dyad.leb_congr_left h]; cases Dyad.leb y Dyad.one
  · exact Dyad.addOne_congr h
  · exact Dyad.dbl_congr h⟩

/-- Inverse generator `X_0 = x_0⁻¹`: `x / 2` on `(0, 2]`, `x - 1` on `(2, ∞)`. -/
def genX : DyadHomeo := ⟨genXFwd, fun {x y} h => by
  unfold genXFwd; rw [Dyad.leb_congr_left h]; cases Dyad.leb y Dyad.two
  · exact Dyad.subOne_congr h
  · exact Dyad.half_congr h⟩

/-- Right-shift lift `lift h`: `x` on `(0, 1]`, `1 + h(x - 1)` on `(1, ∞)`. -/
def lift (h : DyadHomeo) : DyadHomeo := ⟨liftFwd h.fwd, fun {x y} hxy => by
  unfold liftFwd; rw [Dyad.leb_congr_left hxy]; cases Dyad.leb y Dyad.one
  · exact Dyad.addOne_congr (h.congr (Dyad.subOne_congr hxy))
  · exact hxy⟩
def conj (wInv wFwd G : DyadHomeo) : DyadHomeo := comp wInv (comp G wFwd)
def iterPow (h : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | n + 1 => comp (iterPow h n) h
theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by
  unfold genx genxFwd; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genx_of_gt_one {x : Dyad} (h : Dyad.Lt Dyad.one x) : Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by
  unfold genx genxFwd; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) : Dyad.Eqv (genX.fwd x) (Dyad.half x) := by
  unfold genX genXFwd; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_gt_two {x : Dyad} (h : Dyad.Lt Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  unfold genX genXFwd; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
theorem lift_of_le_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.one) : Dyad.Eqv ((lift h).fwd x) x := by
  unfold lift liftFwd; dsimp only; rw [Dyad.leb_true_iff.mpr hx]; exact Dyad.eqv_refl _
theorem lift_of_gt_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.one x) :
    Dyad.Eqv ((lift h).fwd x) (Dyad.addOne (h.fwd (Dyad.subOne x))) := by
  unfold lift liftFwd; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; exact Dyad.eqv_refl _
theorem genx_genX_cancel (x : Dyad) : Dyad.Eqv (genX.fwd (genx.fwd x)) x := by
  cases Dyad.le_or_lt x Dyad.one with
  | inl hle =>
    have h1 := genx_of_le_one hle
    have h2 : Dyad.Le (Dyad.dbl x) Dyad.two := by unfold Dyad.Le Dyad.one at hle; unfold Dyad.Le Dyad.dbl Dyad.two; dsimp only at hle ⊢; omega
    have h3 := genX_of_le_two ((Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp h2)
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.half_congr h1) (by unfold Dyad.Eqv Dyad.half Dyad.dbl; dsimp only; rw [Int.pow_succ]; ac_rfl))
  | inr hgt =>
    have h1 := genx_of_gt_one hgt
    have h2 : Dyad.Lt Dyad.two (Dyad.addOne x) := by unfold Dyad.Lt Dyad.one at hgt; unfold Dyad.Lt Dyad.addOne Dyad.two; dsimp only at hgt ⊢; omega
    have h3 := genX_of_gt_two ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp h2)
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.subOne_congr h1) (by unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; rw [Int.add_sub_cancel]))
theorem genX_genx_cancel (x : Dyad) : Dyad.Eqv (genx.fwd (genX.fwd x)) x := by
  cases Dyad.le_or_lt x Dyad.two with
  | inl hle =>
    have h1 := genX_of_le_two hle
    have h2 : Dyad.Le (Dyad.half x) Dyad.one := by unfold Dyad.Le Dyad.two at hle; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hle ⊢; rw [Int.pow_succ]; omega
    have h3 := genx_of_le_one ((Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp h2)
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.dbl_congr h1) (by unfold Dyad.Eqv Dyad.half Dyad.dbl; dsimp only; rw [Int.pow_succ]; ac_rfl))
  | inr hgt =>
    have h1 := genX_of_gt_two hgt
    have h2 : Dyad.Lt Dyad.one (Dyad.subOne x) := by unfold Dyad.Lt Dyad.two at hgt; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hgt ⊢; omega
    have h3 := genx_of_gt_one ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp h2)
    exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.addOne_congr h1) (by unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; rw [Int.sub_add_cancel]))
theorem genX_monoLt {x y : Dyad} (hxy : Dyad.Lt x y) : Dyad.Lt (genX.fwd x) (genX.fwd y) := by
  cases Dyad.le_or_lt x Dyad.two with
  | inl hx2 =>
    have hfx := genX_of_le_two hx2
    cases Dyad.le_or_lt y Dyad.two with
    | inl hy2 =>
      exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm (genX_of_le_two hy2))).mp (by
        unfold Dyad.Lt at hxy; unfold Dyad.Lt Dyad.half; dsimp only at hxy ⊢
        rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]; exact Int.mul_lt_mul_of_pos_right hxy (by decide))
    | inr hy2 =>
      exact (Dyad.lt_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm (genX_of_gt_two hy2))).mp (Dyad.lt_of_le_of_lt (b := Dyad.one)
        (by unfold Dyad.Le Dyad.two at hx2; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hx2 ⊢; rw [Int.pow_succ]; omega)
        (by unfold Dyad.Lt Dyad.two at hy2; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hy2 ⊢; omega))
  | inr hx2 =>
    exact (Dyad.lt_congr (Dyad.eqv_symm (genX_of_gt_two hx2)) (Dyad.eqv_symm (genX_of_gt_two (Dyad.lt_trans hx2 hxy)))).mp (by
      unfold Dyad.Lt at hxy; unfold Dyad.Lt Dyad.subOne; dsimp only at hxy ⊢
      rw [Int.sub_mul, Int.sub_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ y.exp : Int)]; omega)
theorem iterPow_add (h : DyadHomeo) (a b : Nat) (x : Dyad) :
    Dyad.Eqv ((iterPow h (a + b)).fwd x) ((iterPow h b).fwd ((iterPow h a).fwd x)) := by
  induction b with | zero => exact Dyad.eqv_refl _ | succ m ih => exact h.congr ih
theorem iterPow_genx_gt_one : ∀ (s : Nat) (x : Dyad), Dyad.Lt Dyad.one x →
    Dyad.Eqv ((iterPow genx s).fwd x) (Dyad.add x (Dyad.ofNat s)) := by
  intro s; induction s with
  | zero => intro x _; exact Dyad.eqv_symm (Dyad.add_zero x)
  | succ m ih =>
    intro x hx; have hih := ih x hx
    have hle : Dyad.Le x (Dyad.add x (Dyad.ofNat m)) := by
      unfold Dyad.Le Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]; rw [Int.add_mul]
      have hpos := Dyad.pow2_pos_int x.exp
      have := Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ m) (Int.le_of_lt hpos)) (Int.le_of_lt hpos); omega
    have hgt1' := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hih)).mp (Dyad.lt_of_lt_of_le hx hle)
    exact Dyad.eqv_trans (Dyad.eqv_trans (genx_of_gt_one hgt1') (Dyad.addOne_congr hih))
      (Dyad.eqv_trans (Dyad.eqv_trans (Dyad.addOne_eqv_add_one _) (Dyad.add_assoc x (Dyad.ofNat m) Dyad.one))
        (Dyad.add_congr (Dyad.eqv_refl x) (Dyad.add_ofNat_ofNat m 1)))
theorem iterPow_genX_gt_succ : ∀ (s : Nat) (x : Dyad), Dyad.Lt (Dyad.ofNat (s + 1)) x →
    Dyad.Eqv ((iterPow genX s).fwd x) (Dyad.sub x (Dyad.ofNat s)) := by
  intro s; induction s with
  | zero => intro x _; exact Dyad.eqv_symm (Dyad.sub_zero x)
  | succ m ih =>
    intro x hx
    have hih := ih x (Dyad.lt_trans ((Dyad.ofNat_lt_iff (m + 1) (m + 2)).mpr (by omega)) hx)
    have h1 : Dyad.Eqv (Dyad.add Dyad.two (Dyad.ofNat m)) (Dyad.ofNat (m + 2)) := by
      have h2 := Dyad.add_ofNat_ofNat 2 m; rw [show 2 + m = m + 2 by omega] at h2; exact h2
    have hgt2 := (Dyad.lt_add_iff_sub_lt (a := Dyad.two) (b := x) (c := Dyad.ofNat m)).mp
      ((Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl x)).mp hx)
    have hgt2' := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hih)).mp hgt2
    exact Dyad.eqv_trans (Dyad.eqv_trans (genX_of_gt_two hgt2') (Dyad.subOne_congr hih))
      (Dyad.eqv_trans (Dyad.eqv_trans (Dyad.subOne_eqv_sub_one _) (Dyad.sub_sub_eq_sub_add x (Dyad.ofNat m) Dyad.one))
        (Dyad.sub_congr (Dyad.eqv_refl x) (Dyad.add_ofNat_ofNat m 1)))
theorem iterPow_genx_genX_cancel (s : Nat) (x : Dyad) : Dyad.Eqv ((iterPow genX s).fwd ((iterPow genx s).fwd x)) x := by
  induction s with
  | zero => exact Dyad.eqv_refl x
  | succ m ih =>
    have hsp := iterPow_add genX 1 m ((iterPow genx (m + 1)).fwd x); rw [show 1 + m = m + 1 by omega] at hsp
    exact Dyad.eqv_trans hsp (Dyad.eqv_trans ((iterPow genX m).congr (genx_genX_cancel _)) ih)
theorem iterPow_genX_genx_cancel (s : Nat) (x : Dyad) : Dyad.Eqv ((iterPow genx s).fwd ((iterPow genX s).fwd x)) x := by
  induction s with
  | zero => exact Dyad.eqv_refl x
  | succ m ih =>
    have hsp := iterPow_add genx 1 m ((iterPow genX (m + 1)).fwd x); rw [show 1 + m = m + 1 by omega] at hsp
    exact Dyad.eqv_trans hsp (Dyad.eqv_trans ((iterPow genx m).congr (genX_genx_cancel _)) ih)
theorem iterPow_genX_monoLt (s : Nat) {x y : Dyad} (hxy : Dyad.Lt x y) :
    Dyad.Lt ((iterPow genX s).fwd x) ((iterPow genX s).fwd y) := by
  induction s with | zero => exact hxy | succ _ ih => exact genX_monoLt ih
theorem iterPow_genx_one (s : Nat) : Dyad.Eqv ((iterPow genx s).fwd Dyad.one) (Dyad.ofNat (s + 1)) := by
  induction s with
  | zero => exact Dyad.eqv_refl Dyad.one
  | succ m ih => cases m with
    | zero => exact Dyad.eqv_trans (genx_of_le_one (Dyad.le_refl Dyad.one)) (by unfold Dyad.Eqv Dyad.dbl Dyad.one Dyad.ofNat; decide)
    | succ m' =>
      have hgt1' := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ih)).mp ((Dyad.ofNat_lt_iff 1 (m' + 2)).mpr (by omega))
      exact Dyad.eqv_trans (Dyad.eqv_trans (genx_of_gt_one hgt1') (Dyad.addOne_congr ih))
        (Dyad.eqv_trans (Dyad.addOne_eqv_add_one _) (Dyad.add_ofNat_ofNat (m' + 2) 1))

end DyadHomeo

/-- Slot-shift conjugation by `x_0^s`: `(X_0^s ; G ; x_0^s)`. -/
def slotConj (s : Nat) (G : DyadHomeo) : DyadHomeo :=
  DyadHomeo.conj (DyadHomeo.iterPow DyadHomeo.genX s) (DyadHomeo.iterPow DyadHomeo.genx s) G

/-- Certified interval support predicate: `G` is supported strictly inside `(lo, hi]`. -/
def SupportedInInterval (lo hi : Nat) (G : DyadHomeo) : Prop :=
  (∀ y, Dyad.Le y (Dyad.ofNat lo) ∨ Dyad.Lt (Dyad.ofNat hi) y → Dyad.Eqv (G.fwd y) y) ∧
  (∀ u, Dyad.Lt (Dyad.ofNat lo) u → Dyad.Le u (Dyad.ofNat hi) →
    Dyad.Lt (Dyad.ofNat lo) (G.fwd u) ∧ Dyad.Le (G.fwd u) (Dyad.ofNat hi))

/-- Exact slot-shift conjugation on ANY certified support interval `(lo, hi]` with `1 ≤ lo ≤ hi`. -/
theorem slotConj_interval_exact (lo hi δ : Nat) (hlo1 : 1 ≤ lo) (hlohi : lo ≤ hi)
    (G : DyadHomeo) (hG : SupportedInInterval lo hi G) :
    (∀ x, Dyad.Lt (Dyad.ofNat (lo + δ)) x → Dyad.Le x (Dyad.ofNat (hi + δ)) →
      Dyad.Eqv ((slotConj δ G).fwd x) (Dyad.add (G.fwd (Dyad.sub x (Dyad.ofNat δ))) (Dyad.ofNat δ))) ∧
    (∀ x, Dyad.Le x (Dyad.ofNat (lo + δ)) ∨ Dyad.Lt (Dyad.ofNat (hi + δ)) x →
      Dyad.Eqv ((slotConj δ G).fwd x) x) ∧
    SupportedInInterval (lo + δ) (hi + δ) (slotConj δ G) := by
  have hIn : ∀ x, Dyad.Lt (Dyad.ofNat (lo + δ)) x → Dyad.Le x (Dyad.ofNat (hi + δ)) →
      Dyad.Eqv ((slotConj δ G).fwd x) (Dyad.add (G.fwd (Dyad.sub x (Dyad.ofNat δ))) (Dyad.ofNat δ)) := by
    intro x hxlo hxhi
    have hX := DyadHomeo.iterPow_genX_gt_succ δ x (Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff (δ + 1) (lo + δ)).mpr (by omega)) hxlo)
    have hu_lo := (Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat lo) (b := x) (c := Dyad.ofNat δ)).mp
      ((Dyad.lt_congr (Dyad.eqv_symm (Dyad.add_ofNat_ofNat lo δ)) (Dyad.eqv_refl x)).mp hxlo)
    have hu_hi := (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat hi) (c := Dyad.ofNat δ)).mp
      ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm (Dyad.add_ofNat_ofNat hi δ))).mp hxhi)
    have hGu := hG.2 _ hu_lo hu_hi; have hGeq := G.congr hX
    have hGu_gt1 := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hGeq)).mp
      (Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff 1 lo).mpr hlo1) hGu.1)
    exact Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one δ _ hGu_gt1) (Dyad.add_congr hGeq (Dyad.eqv_refl _))
  have hOut : ∀ x, Dyad.Le x (Dyad.ofNat (lo + δ)) ∨ Dyad.Lt (Dyad.ofNat (hi + δ)) x → Dyad.Eqv ((slotConj δ G).fwd x) x := by
    intro x hcase; cases hcase with
    | inl hle =>
      have hX_le_lo : Dyad.Le ((DyadHomeo.iterPow DyadHomeo.genX δ).fwd x) (Dyad.ofNat lo) := by
        cases Dyad.le_or_lt x (Dyad.ofNat (δ + 1)) with
        | inl hxd =>
          have hX_d1 := Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX δ).congr (Dyad.eqv_symm (DyadHomeo.iterPow_genx_one δ)))
            (DyadHomeo.iterPow_genx_genX_cancel δ Dyad.one)
          have hXle1 : Dyad.Le ((DyadHomeo.iterPow DyadHomeo.genX δ).fwd x) Dyad.one := by
            cases Dyad.le_or_lt (Dyad.ofNat (δ + 1)) x with
            | inl hge => exact Dyad.le_of_eqv (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX δ).congr (Dyad.eqv_of_le_of_le hxd hge)) hX_d1)
            | inr hlt => exact Dyad.le_trans (Dyad.le_of_lt (DyadHomeo.iterPow_genX_monoLt δ hlt)) (Dyad.le_of_eqv hX_d1)
          exact Dyad.le_trans hXle1 ((Dyad.ofNat_le_iff 1 lo).mpr hlo1)
        | inr hxd =>
          have hsub := (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat lo) (c := Dyad.ofNat δ)).mp
            ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm (Dyad.add_ofNat_ofNat lo δ))).mp hle)
          exact (Dyad.le_congr (Dyad.eqv_symm (DyadHomeo.iterPow_genX_gt_succ δ x hxd)) (Dyad.eqv_refl _)).mp hsub
      exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx δ).congr (hG.1 _ (Or.inl hX_le_lo))) (DyadHomeo.iterPow_genX_genx_cancel δ x)
    | inr hgt =>
      have hX := DyadHomeo.iterPow_genX_gt_succ δ x (Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff (δ + 1) (hi + δ)).mpr (by omega)) hgt)
      have hsub_gt := (Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat hi) (b := x) (c := Dyad.ofNat δ)).mp
        ((Dyad.lt_congr (Dyad.eqv_symm (Dyad.add_ofNat_ofNat hi δ)) (Dyad.eqv_refl x)).mp hgt)
      have hGid := hG.1 _ (Or.inr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hX)).mp hsub_gt))
      exact Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx δ).congr hGid) (DyadHomeo.iterPow_genX_genx_cancel δ x)
  refine ⟨hIn, hOut, hOut, fun u hulo huhi => ?_⟩
  have heq := hIn u hulo huhi
  have hGv := hG.2 (Dyad.sub u (Dyad.ofNat δ))
    ((Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat lo) (b := u) (c := Dyad.ofNat δ)).mp
      ((Dyad.lt_congr (Dyad.eqv_symm (Dyad.add_ofNat_ofNat lo δ)) (Dyad.eqv_refl u)).mp hulo))
    ((Dyad.le_add_iff_sub_le (a := u) (b := Dyad.ofNat hi) (c := Dyad.ofNat δ)).mp
      ((Dyad.le_congr (Dyad.eqv_refl u) (Dyad.eqv_symm (Dyad.add_ofNat_ofNat hi δ))).mp huhi))
  have hlo' := (Dyad.lt_congr (Dyad.add_ofNat_ofNat lo δ) (Dyad.eqv_refl _)).mp
    ((Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat lo) (b := Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat δ))) (Dyad.ofNat δ)) (c := Dyad.ofNat δ)).mpr
      ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hGv.1))
  have hhi' := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.add_ofNat_ofNat hi δ)).mp
    ((Dyad.le_add_iff_sub_le (a := Dyad.add (G.fwd (Dyad.sub u (Dyad.ofNat δ))) (Dyad.ofNat δ)) (b := Dyad.ofNat hi) (c := Dyad.ofNat δ)).mpr
      ((Dyad.le_congr (Dyad.eqv_symm (Dyad.sub_add_cancel _ _)) (Dyad.eqv_refl _)).mp hGv.2))
  exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hlo',
         (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hhi'⟩

/-- **FUNDAMENTAL DISJOINT-SUPPORT ROUTING LAW (`disjShiftComp_routing_exact`)**:
    `C = comp A (slotConj δ B)` routes EVERY point `x` to AT MOST ONE child! -/
theorem disjShiftComp_routing_exact
    (loA hiA loB hiB δ : Nat) (_hloA1 : 1 ≤ loA) (hAord : loA ≤ hiA)
    (hloB1 : 1 ≤ loB) (hBord : loB ≤ hiB) (hDisj : hiA ≤ loB + δ)
    (A B : DyadHomeo) (hA : SupportedInInterval loA hiA A) (hB : SupportedInInterval loB hiB B) :
    let C := DyadHomeo.comp A (slotConj δ B)
    (∀ x, Dyad.Le x (Dyad.ofNat loA) ∨ Dyad.Lt (Dyad.ofNat (hiB + δ)) x → Dyad.Eqv (C.fwd x) x) ∧
    (∀ x, Dyad.Lt (Dyad.ofNat loA) x → Dyad.Le x (Dyad.ofNat hiA) → Dyad.Eqv (C.fwd x) (A.fwd x)) ∧
    (∀ x, Dyad.Lt (Dyad.ofNat hiA) x → Dyad.Le x (Dyad.ofNat (loB + δ)) → Dyad.Eqv (C.fwd x) x) ∧
    (∀ x, Dyad.Lt (Dyad.ofNat (loB + δ)) x → Dyad.Le x (Dyad.ofNat (hiB + δ)) →
      Dyad.Eqv (C.fwd x) (Dyad.add (B.fwd (Dyad.sub x (Dyad.ofNat δ))) (Dyad.ofNat δ))) ∧
    SupportedInInterval loA (hiB + δ) C := by
  dsimp only; have hSB := slotConj_interval_exact loB hiB δ hloB1 hBord B hB
  have hOut : ∀ x, Dyad.Le x (Dyad.ofNat loA) ∨ Dyad.Lt (Dyad.ofNat (hiB + δ)) x →
      Dyad.Eqv ((DyadHomeo.comp A (slotConj δ B)).fwd x) x := fun x hx => by
    cases hx with
    | inl hle =>
      have hAx := hA.1 x (Or.inl hle)
      exact Dyad.eqv_trans (hSB.2.1 _ (Or.inl (Dyad.le_trans (Dyad.le_of_eqv hAx) (Dyad.le_trans hle ((Dyad.ofNat_le_iff loA (loB + δ)).mpr (by omega)))))) hAx
    | inr hgt =>
      have hAx := hA.1 x (Or.inr (Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff hiA (hiB + δ)).mpr (by omega)) hgt))
      exact Dyad.eqv_trans (hSB.2.1 _ (Or.inr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hAx)).mp hgt))) hAx
  have hLeft : ∀ x, Dyad.Lt (Dyad.ofNat loA) x → Dyad.Le x (Dyad.ofNat hiA) →
      Dyad.Eqv ((DyadHomeo.comp A (slotConj δ B)).fwd x) (A.fwd x) := fun x hlo hhi =>
    hSB.2.1 _ (Or.inl (Dyad.le_trans (hA.2 x hlo hhi).2 ((Dyad.ofNat_le_iff hiA (loB + δ)).mpr hDisj)))
  have hGap : ∀ x, Dyad.Lt (Dyad.ofNat hiA) x → Dyad.Le x (Dyad.ofNat (loB + δ)) →
      Dyad.Eqv ((DyadHomeo.comp A (slotConj δ B)).fwd x) x := fun x hlo hhi =>
    have hAx := hA.1 x (Or.inr hlo); Dyad.eqv_trans (hSB.2.1 _ (Or.inl (Dyad.le_trans (Dyad.le_of_eqv hAx) hhi))) hAx
  have hRight : ∀ x, Dyad.Lt (Dyad.ofNat (loB + δ)) x → Dyad.Le x (Dyad.ofNat (hiB + δ)) →
      Dyad.Eqv ((DyadHomeo.comp A (slotConj δ B)).fwd x) (Dyad.add (B.fwd (Dyad.sub x (Dyad.ofNat δ))) (Dyad.ofNat δ)) := fun x hlo hhi =>
    Dyad.eqv_trans ((slotConj δ B).congr (hA.1 x (Or.inr (Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff hiA (loB + δ)).mpr hDisj) hlo)))) (hSB.1 x hlo hhi)
  refine ⟨hOut, hLeft, hGap, hRight, hOut, fun u hulo huhi => ?_⟩
  cases Dyad.le_or_lt u (Dyad.ofNat hiA) with
  | inl hleA =>
    have heq := hLeft u hulo hleA; have hAu := hA.2 u hulo hleA
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hAu.1,
           (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (Dyad.le_trans hAu.2 ((Dyad.ofNat_le_iff hiA (hiB + δ)).mpr (by omega)))⟩
  | inr hgtA => cases Dyad.le_or_lt u (Dyad.ofNat (loB + δ)) with
    | inl hleB =>
      have heq := hGap u hgtA hleB
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hulo, (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp huhi⟩
    | inr hgtB =>
      have hSBin := hSB.2.2.2 u hgtB huhi; have hCeq := (slotConj δ B).congr (hA.1 u (Or.inr hgtA))
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hCeq)).mp
               (Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff loA (loB + δ)).mpr (by omega)) hSBin.1),
             (Dyad.le_congr (Dyad.eqv_symm hCeq) (Dyad.eqv_refl _)).mp hSBin.2⟩

-- =============================================================================
-- Exact Affine Germ Step `germStep` & Three Concrete Base Germs `{B_1, B_2, B_1⁻¹}`
-- =============================================================================

/-- Exact affine local germ action `u ↦ c - 2^s (c - u)`. -/
def germStep (c : Dyad) (s : Int) (u : Dyad) : Dyad := Dyad.sub c (Dyad.scale2 (Dyad.sub c u) s)
theorem germStep_congr (c : Dyad) (s : Int) {u v : Dyad} (h : Dyad.Eqv u v) : Dyad.Eqv (germStep c s u) (germStep c s v) :=
  Dyad.sub_congr (Dyad.eqv_refl c) (Dyad.scale2_congr s (Dyad.sub_congr (Dyad.eqv_refl c) h))

/-- Compressed dyadic point in slot `r` at germ depth `d`: `2 * r + 3 - 2^{-d}`. -/
def germSlotDyad (r d : Nat) : Dyad := ⟨(2 * (r : Int) + 3) * (2 ^ d : Int) - 1, d⟩
theorem germSlotDyad_eqv_add (r d : Nat) : Dyad.Eqv (germSlotDyad r d) (Dyad.add (germSlotDyad 0 d) (Dyad.ofNat (2 * r))) := by
  unfold Dyad.Eqv germSlotDyad Dyad.add Dyad.ofNat; dsimp only
  simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_add, Nat.add_zero, Int.pow_zero, Int.mul_one]
  rw [show ((2 * r : Nat) : Int) = 2 * (r : Int) by omega, Int.add_mul]; congr 1; omega
theorem germSlotDyad_sub_eqv (r d : Nat) : Dyad.Eqv (Dyad.sub (germSlotDyad r d) (Dyad.ofNat (2 * r))) (germSlotDyad 0 d) :=
  Dyad.eqv_trans (Dyad.sub_congr (germSlotDyad_eqv_add r d) (Dyad.eqv_refl _)) (Dyad.sub_add_cancel _ _)
theorem germSlotDyad_bounds (r d : Nat) (hd : 1 ≤ d) :
    Dyad.Lt (Dyad.ofNat (2 * r + 2)) (germSlotDyad r d) ∧ Dyad.Le (germSlotDyad r d) (Dyad.ofNat (2 * r + 3)) := by
  unfold Dyad.Lt Dyad.Le Dyad.ofNat germSlotDyad; dsimp only
  have hp : (2 : Int) ≤ (2 ^ d : Int) := by cases d with | zero => omega | succ m => rw [Int.pow_succ]; have := Dyad.pow2_pos_int m; omega
  constructor
  · simp only [Int.pow_zero, Int.mul_one]; rw [show ((2 * r + 2 : Nat) : Int) = (2 * (r : Int) + 3) - 1 by omega, Int.sub_mul, Int.one_mul]; omega
  · simp only [Int.pow_zero, Int.mul_one]; rw [show ((2 * r + 3 : Nat) : Int) = 2 * (r : Int) + 3 by omega]; omega
theorem germSlotDyad_gt_5half (r d : Nat) (hd : 2 ≤ d) : Dyad.Lt ⟨4 * (r : Int) + 5, 1⟩ (germSlotDyad r d) := by
  unfold Dyad.Lt germSlotDyad; dsimp only
  have hp : (4 : Int) ≤ (2 ^ d : Int) := by
    cases d with | zero => omega | succ m => cases m with | zero => omega | succ m' => rw [Int.pow_succ, Int.pow_succ]; have := Dyad.pow2_pos_int m'; omega
  rw [Dyad.int_pow2_one, Int.sub_mul, Int.one_mul]
  have h1 := (Int.add_mul (4 * (r : Int) + 5) 1 (2 ^ d : Int)).symm; rw [Int.one_mul] at h1
  have t1 : (4 * (r : Int) + 5) * (2 ^ d : Int) + (2 ^ d : Int) = (2 * (r : Int) + 3) * (2 ^ d : Int) * 2 := by
    rw [h1, show (2 * (r : Int) + 3) * (2 ^ d : Int) * 2 = ((2 * (r : Int) + 3) * 2) * (2 ^ d : Int) by ac_rfl]; congr 1; omega
  omega
theorem germSlotDyad_lt_right (r d : Nat) : Dyad.Lt (germSlotDyad r d) (Dyad.ofNat (2 * r + 3)) := by
  unfold Dyad.Lt germSlotDyad Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]
  rw [show ((2 * r + 3 : Nat) : Int) = 2 * (r : Int) + 3 by omega]; omega

/-- Pure proof-free forward functions & Thompson-`F` homeomorphisms for `{B_1, B_2, B_1⁻¹}`. -/
def bumpPosFwd (x : Dyad) : Dyad := liftFwd (fun y => liftFwd genXFwd (genxFwd y)) x
def bumpPos2Fwd (x : Dyad) : Dyad := bumpPosFwd (bumpPosFwd x)
def bumpInvFwd (x : Dyad) : Dyad := liftFwd (fun y => genXFwd (liftFwd genxFwd y)) x
def bumpPos : DyadHomeo := DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX))
def bumpPos2 : DyadHomeo := DyadHomeo.comp bumpPos bumpPos
def bumpInv : DyadHomeo := DyadHomeo.lift (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX)
theorem bumpPos_on_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (bumpPos.fwd x) x := DyadHomeo.lift_of_le_one _ h
theorem bumpPos_on_1_to_3half {x : Dyad} (hlo : Dyad.Lt Dyad.one x) (hhi : Dyad.Le x ⟨3, 1⟩) :
    Dyad.Eqv (bumpPos.fwd x) (Dyad.sub (Dyad.dbl x) Dyad.one) := by
  unfold bumpPos; have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) hlo
  have hsh : Dyad.Le (Dyad.subOne x) ⟨1, 1⟩ := by
    unfold Dyad.Le at hhi; unfold Dyad.Le Dyad.subOne; dsimp only at hhi ⊢; rw [Int.sub_mul, Dyad.int_pow2_one]; rw [Dyad.int_pow2_one] at hhi; omega
  have hgx := DyadHomeo.genx_of_le_one (Dyad.le_trans hsh (by unfold Dyad.Le Dyad.one; decide))
  have hlgX := DyadHomeo.lift_of_le_one DyadHomeo.genX (Dyad.le_trans (Dyad.le_of_eqv hgx) (by
    unfold Dyad.Le at hsh; unfold Dyad.Le Dyad.dbl Dyad.one; dsimp only at hsh ⊢; rw [Dyad.int_pow2_one] at hsh; omega))
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hlgX hgx))) (by
    unfold Dyad.Eqv Dyad.addOne Dyad.dbl Dyad.subOne Dyad.sub Dyad.one; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul]; congr 1; omega)
theorem bumpPos_on_3half_to_2 {x : Dyad} (hlo : Dyad.Lt ⟨3, 1⟩ x) (hhi : Dyad.Le x Dyad.two) :
    Dyad.Eqv (bumpPos.fwd x) (Dyad.add x ⟨1, 1⟩) := by
  unfold bumpPos; have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one; decide) hlo)
  have hsub_le1 : Dyad.Le (Dyad.subOne x) Dyad.one := by unfold Dyad.Le Dyad.two at hhi; unfold Dyad.Le Dyad.subOne Dyad.one; dsimp only at hhi ⊢; omega
  have hgx := DyadHomeo.genx_of_le_one hsub_le1
  have hlgX := DyadHomeo.lift_of_gt_one DyadHomeo.genX ((Dyad.lt_congr (Dyad.eqv_refl Dyad.one) (Dyad.eqv_symm hgx)).mp (by
    unfold Dyad.Lt at hlo; unfold Dyad.Lt Dyad.one Dyad.dbl Dyad.subOne; dsimp only at hlo ⊢; rw [Dyad.int_pow2_one] at hlo; omega))
  have hle2 : Dyad.Le (DyadHomeo.genx.fwd (Dyad.subOne x)) Dyad.two :=
    (Dyad.le_congr (Dyad.eqv_symm hgx) (Dyad.eqv_refl Dyad.two)).mp (by unfold Dyad.Le Dyad.one at hsub_le1; unfold Dyad.Le Dyad.two Dyad.dbl; dsimp only at hsub_le1 ⊢; omega)
  have hle1 : Dyad.Le (Dyad.subOne (DyadHomeo.genx.fwd (Dyad.subOne x))) Dyad.one := by
    generalize DyadHomeo.genx.fwd (Dyad.subOne x) = y at hle2 ⊢
    unfold Dyad.Le Dyad.two at hle2; unfold Dyad.Le Dyad.subOne Dyad.one; dsimp only at hle2 ⊢; omega
  have hgX := DyadHomeo.genX_of_le_two (Dyad.le_trans hle1 (by unfold Dyad.Le Dyad.one Dyad.two; decide))
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hlgX (Dyad.addOne_congr (Dyad.eqv_trans hgX (Dyad.half_congr (Dyad.subOne_congr hgx))))))) (by
    unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.subOne Dyad.dbl Dyad.add; dsimp only; rw [Nat.add_comm x.exp 1, Int.pow_add, Dyad.int_pow2_one]; congr 1; omega)
theorem bumpPos_on_2_to_3 {x : Dyad} (hlo : Dyad.Lt Dyad.two x) (hhi : Dyad.Le x Dyad.three) :
    Dyad.Eqv (bumpPos.fwd x) (germStep Dyad.three (-1) x) := by
  unfold bumpPos; have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.two; decide) hlo)
  have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by unfold Dyad.Lt Dyad.two at hlo; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hlo ⊢; omega
  have hsub_le2 : Dyad.Le (Dyad.subOne x) Dyad.two := by unfold Dyad.Le Dyad.three at hhi; unfold Dyad.Le Dyad.subOne Dyad.two; dsimp only at hhi ⊢; omega
  have hgx := DyadHomeo.genx_of_gt_one hsub_gt1
  have hlgX := DyadHomeo.lift_of_gt_one DyadHomeo.genX ((Dyad.lt_congr (Dyad.eqv_refl Dyad.one) (Dyad.eqv_symm hgx)).mp (by
    unfold Dyad.Lt Dyad.one at hsub_gt1; unfold Dyad.Lt Dyad.one Dyad.addOne; dsimp only at hsub_gt1 ⊢; have := Dyad.pow2_pos_int (Dyad.subOne x).exp; omega))
  have hcan : Dyad.Eqv (Dyad.subOne (DyadHomeo.genx.fwd (Dyad.subOne x))) (Dyad.subOne x) :=
    Dyad.eqv_trans (Dyad.subOne_congr hgx) (by unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; rw [Int.add_sub_cancel])
  have hgX := DyadHomeo.genX_of_le_two ((Dyad.le_congr (Dyad.eqv_symm hcan) (Dyad.eqv_refl Dyad.two)).mp hsub_le2)
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hlgX (Dyad.addOne_congr (Dyad.eqv_trans hgX (Dyad.half_congr hcan)))))) (by
    have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]
    unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.subOne germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; congr 1; omega)
theorem bumpPos_on_gt_3 {x : Dyad} (hlo : Dyad.Lt Dyad.three x) : Dyad.Eqv (bumpPos.fwd x) x := by
  unfold bumpPos; have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.three; decide) hlo)
  have hsub_gt2 : Dyad.Lt Dyad.two (Dyad.subOne x) := by unfold Dyad.Lt Dyad.three at hlo; unfold Dyad.Lt Dyad.subOne Dyad.two; dsimp only at hlo ⊢; omega
  have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.two; decide) hsub_gt2
  have hgx := DyadHomeo.genx_of_gt_one hsub_gt1
  have hlgX := DyadHomeo.lift_of_gt_one DyadHomeo.genX ((Dyad.lt_congr (Dyad.eqv_refl Dyad.one) (Dyad.eqv_symm hgx)).mp (by
    unfold Dyad.Lt Dyad.one at hsub_gt1; unfold Dyad.Lt Dyad.one Dyad.addOne; dsimp only at hsub_gt1 ⊢; have := Dyad.pow2_pos_int (Dyad.subOne x).exp; omega))
  have hcan : Dyad.Eqv (Dyad.subOne (DyadHomeo.genx.fwd (Dyad.subOne x))) (Dyad.subOne x) :=
    Dyad.eqv_trans (Dyad.subOne_congr hgx) (by unfold Dyad.Eqv Dyad.subOne Dyad.addOne; dsimp only; rw [Int.add_sub_cancel])
  have hgX := DyadHomeo.genX_of_gt_two ((Dyad.lt_congr (Dyad.eqv_refl Dyad.two) (Dyad.eqv_symm hcan)).mp hsub_gt2)
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hlgX (Dyad.addOne_congr (Dyad.eqv_trans hgX (Dyad.subOne_congr hcan)))))) (by
    unfold Dyad.Eqv Dyad.addOne Dyad.subOne; dsimp only; congr 1; omega)
theorem bumpPos_supported : SupportedInInterval 1 3 bumpPos := by
  refine ⟨fun y hy => by cases hy with | inl h => exact bumpPos_on_le_one h | inr h => exact bumpPos_on_gt_3 h, fun u hlo hhi => ?_⟩
  have hpos := Dyad.pow2_pos_int u.exp
  cases Dyad.le_or_lt u ⟨3, 1⟩ with
  | inl h32 =>
    have heq := bumpPos_on_1_to_3half hlo h32
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (by unfold Dyad.Lt Dyad.ofNat at hlo; unfold Dyad.Lt Dyad.ofNat Dyad.sub Dyad.dbl Dyad.one; dsimp only at hlo ⊢; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul]; omega),
           (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (by unfold Dyad.Le at h32; unfold Dyad.Le Dyad.ofNat Dyad.sub Dyad.dbl Dyad.one; dsimp only at h32 ⊢; rw [Dyad.int_pow2_one] at h32; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul]; omega)⟩
  | inr h32 => cases Dyad.le_or_lt u Dyad.two with
    | inl h2 =>
      have heq := bumpPos_on_3half_to_2 h32 h2
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (by unfold Dyad.Lt Dyad.ofNat at hlo; unfold Dyad.Lt Dyad.ofNat Dyad.add; dsimp only at hlo ⊢; rw [Int.pow_add, Dyad.int_pow2_one]; omega),
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (by unfold Dyad.Le Dyad.two at h2; unfold Dyad.Le Dyad.ofNat Dyad.add; dsimp only at h2 ⊢; rw [Int.pow_add, Dyad.int_pow2_one]; omega)⟩
    | inr h2 =>
      have heq := bumpPos_on_2_to_3 h2 hhi; have hn1 : (-1 : Int) = Int.negSucc 0 := rfl
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (by rw [hn1]; unfold Dyad.Lt Dyad.two at h2; unfold Dyad.Lt Dyad.ofNat germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only at h2 ⊢; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; omega),
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (by rw [hn1]; unfold Dyad.Le Dyad.ofNat at hhi; unfold Dyad.Le Dyad.ofNat germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only at hhi ⊢; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; omega)⟩
theorem bumpPos2_supported : SupportedInInterval 1 3 bumpPos2 :=
  ⟨fun y hy => let h1 := bumpPos_supported.1 y hy; Dyad.eqv_trans (bumpPos.congr h1) h1,
   fun u hlo hhi => let h1 := bumpPos_supported.2 u hlo hhi; bumpPos_supported.2 _ h1.1 h1.2⟩
theorem bumpPos2_on_1_to_5quarter {x : Dyad} (hlo : Dyad.Lt Dyad.one x) (hhi : Dyad.Le x ⟨5, 2⟩) :
    Dyad.Eqv (bumpPos2.fwd x) (Dyad.sub (Dyad.scale2 x 2) Dyad.three) := by
  have h1 := bumpPos_on_1_to_3half hlo (Dyad.le_trans hhi (by unfold Dyad.Le; decide))
  have h1lo : Dyad.Lt Dyad.one (bumpPos.fwd x) := (Dyad.lt_congr (Dyad.eqv_refl Dyad.one) (Dyad.eqv_symm h1)).mp (by unfold Dyad.Lt Dyad.one at hlo; unfold Dyad.Lt Dyad.one Dyad.sub Dyad.dbl; dsimp only at hlo ⊢; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul]; omega)
  have h1hi : Dyad.Le (bumpPos.fwd x) ⟨3, 1⟩ := (Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl ⟨3, 1⟩)).mp (by unfold Dyad.Le at hhi; unfold Dyad.Le Dyad.sub Dyad.dbl Dyad.one; dsimp only at hhi ⊢; have hp2 : (2 ^ 2 : Int) = 4 := rfl; rw [hp2] at hhi; rw [Dyad.int_pow2_one]; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul]; omega)
  exact Dyad.eqv_trans (Dyad.eqv_trans (bumpPos_on_1_to_3half h1lo h1hi) (Dyad.sub_congr (Dyad.dbl_congr h1) (Dyad.eqv_refl _))) (by
    unfold Dyad.Eqv Dyad.sub Dyad.dbl Dyad.scale2 Dyad.one Dyad.three; dsimp only; have hp2 : (2 ^ 2 : Int) = 4 := rfl; rw [hp2]; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul]; congr 1; omega)
theorem bumpPos2_on_2_to_3 {x : Dyad} (hlo : Dyad.Lt Dyad.two x) (hhi : Dyad.Le x Dyad.three) :
    Dyad.Eqv (bumpPos2.fwd x) (germStep Dyad.three (-2) x) := by
  have h1 := bumpPos_on_2_to_3 hlo hhi; have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; have hn2 : (-2 : Int) = Int.negSucc 1 := rfl
  have h1lo : Dyad.Lt Dyad.two (bumpPos.fwd x) := (Dyad.lt_congr (Dyad.eqv_refl Dyad.two) (Dyad.eqv_symm h1)).mp (by rw [hn1]; unfold Dyad.Lt Dyad.two at hlo; unfold Dyad.Lt Dyad.two germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only at hlo ⊢; have := Dyad.pow2_pos_int x.exp; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; omega)
  have h1hi : Dyad.Le (bumpPos.fwd x) Dyad.three := (Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl Dyad.three)).mp (by rw [hn1]; unfold Dyad.Le Dyad.three at hhi; unfold Dyad.Le germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only at hhi ⊢; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; omega)
  exact Dyad.eqv_trans (Dyad.eqv_trans (bumpPos_on_2_to_3 h1lo h1hi) (germStep_congr Dyad.three (-1) h1)) (by
    rw [hn1, hn2]; unfold Dyad.Eqv germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one]
    rw [show (2 ^ (x.exp + 1 + 1) : Int) = (2 ^ x.exp : Int) * 4 by rw [Int.pow_succ, Int.pow_succ]; omega, Int.pow_succ 2 x.exp]; congr 1; omega)
theorem bumpInv_on_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (bumpInv.fwd x) x := DyadHomeo.lift_of_le_one _ h
theorem bumpInv_on_1_to_2 {x : Dyad} (hlo : Dyad.Lt Dyad.one x) (hhi : Dyad.Le x Dyad.two) :
    Dyad.Eqv (bumpInv.fwd x) (Dyad.half (Dyad.addOne x)) := by
  unfold bumpInv; have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX) hlo
  have hsub_le1 : Dyad.Le (Dyad.subOne x) Dyad.one := by unfold Dyad.Le Dyad.two at hhi; unfold Dyad.Le Dyad.subOne Dyad.one; dsimp only at hhi ⊢; omega
  have hlgx := DyadHomeo.lift_of_le_one DyadHomeo.genx hsub_le1
  have hgX := DyadHomeo.genX_of_le_two (Dyad.le_trans (Dyad.le_of_eqv hlgx) (Dyad.le_trans hsub_le1 (by unfold Dyad.Le Dyad.one Dyad.two; decide)))
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hgX (Dyad.half_congr hlgx)))) (by
    unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.subOne; dsimp only; rw [Int.pow_succ]; congr 1; omega)
theorem bumpInv_on_2_to_5half {x : Dyad} (hlo : Dyad.Lt Dyad.two x) (hhi : Dyad.Le x ⟨5, 1⟩) :
    Dyad.Eqv (bumpInv.fwd x) (Dyad.sub x ⟨1, 1⟩) := by
  unfold bumpInv; have hpos := Dyad.pow2_pos_int x.exp
  have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX) (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.two; decide) hlo)
  have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by unfold Dyad.Lt Dyad.two at hlo; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hlo ⊢; omega
  have hsub2_le1 : Dyad.Le (Dyad.subOne (Dyad.subOne x)) Dyad.one := by unfold Dyad.Le at hhi; unfold Dyad.Le Dyad.subOne Dyad.one; dsimp only at hhi ⊢; rw [Dyad.int_pow2_one] at hhi; omega
  have hinner := Dyad.eqv_trans (DyadHomeo.lift_of_gt_one DyadHomeo.genx hsub_gt1) (Dyad.addOne_congr (DyadHomeo.genx_of_le_one hsub2_le1))
  have hgX := DyadHomeo.genX_of_le_two ((Dyad.le_congr (Dyad.eqv_symm hinner) (Dyad.eqv_refl Dyad.two)).mp (by
    unfold Dyad.Le at hhi; unfold Dyad.Le Dyad.addOne Dyad.dbl Dyad.subOne Dyad.two; dsimp only at hhi ⊢; rw [Dyad.int_pow2_one] at hhi; omega))
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hgX (Dyad.half_congr hinner)))) (by
    unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.dbl Dyad.subOne Dyad.sub; dsimp only; rw [Nat.add_comm x.exp 1, Int.pow_add, Dyad.int_pow2_one]; congr 1; omega)
theorem bumpInv_on_5half_to_3 {x : Dyad} (hlo : Dyad.Lt ⟨5, 1⟩ x) (hhi : Dyad.Le x Dyad.three) :
    Dyad.Eqv (bumpInv.fwd x) (germStep Dyad.three 1 x) := by
  unfold bumpInv; have hpos := Dyad.pow2_pos_int x.exp
  have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX) (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one; decide) hlo)
  have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by unfold Dyad.Lt at hlo; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hlo ⊢; rw [Dyad.int_pow2_one] at hlo; omega
  have hsub2_le1 : Dyad.Le (Dyad.subOne (Dyad.subOne x)) Dyad.one := by unfold Dyad.Le Dyad.three at hhi; unfold Dyad.Le Dyad.subOne Dyad.one; dsimp only at hhi ⊢; omega
  have hinner := Dyad.eqv_trans (DyadHomeo.lift_of_gt_one DyadHomeo.genx hsub_gt1) (Dyad.addOne_congr (DyadHomeo.genx_of_le_one hsub2_le1))
  have hgX := DyadHomeo.genX_of_gt_two ((Dyad.lt_congr (Dyad.eqv_refl Dyad.two) (Dyad.eqv_symm hinner)).mp (by
    unfold Dyad.Lt at hlo; unfold Dyad.Lt Dyad.two Dyad.addOne Dyad.dbl Dyad.subOne; dsimp only at hlo ⊢; rw [Dyad.int_pow2_one] at hlo; omega))
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hgX (Dyad.subOne_congr hinner)))) (by
    unfold Dyad.Eqv Dyad.addOne Dyad.subOne Dyad.dbl germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]; congr 1; omega)
theorem bumpInv_on_gt_3 {x : Dyad} (hlo : Dyad.Lt Dyad.three x) : Dyad.Eqv (bumpInv.fwd x) x := by
  unfold bumpInv; have hpos := Dyad.pow2_pos_int x.exp
  have h1 := DyadHomeo.lift_of_gt_one (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX) (Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.three; decide) hlo)
  have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by unfold Dyad.Lt Dyad.three at hlo; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hlo ⊢; omega
  have hsub2_gt1 : Dyad.Lt Dyad.one (Dyad.subOne (Dyad.subOne x)) := by unfold Dyad.Lt Dyad.three at hlo; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hlo ⊢; omega
  have hinner := Dyad.eqv_trans (DyadHomeo.lift_of_gt_one DyadHomeo.genx hsub_gt1) (Dyad.addOne_congr (DyadHomeo.genx_of_gt_one hsub2_gt1))
  have hgX := DyadHomeo.genX_of_gt_two ((Dyad.lt_congr (Dyad.eqv_refl Dyad.two) (Dyad.eqv_symm hinner)).mp (by
    unfold Dyad.Lt Dyad.three at hlo; unfold Dyad.Lt Dyad.two Dyad.addOne Dyad.subOne; dsimp only at hlo ⊢; omega))
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_congr (Dyad.eqv_trans hgX (Dyad.subOne_congr hinner)))) (by
    unfold Dyad.Eqv Dyad.addOne Dyad.subOne; dsimp only; congr 1; omega)
theorem bumpInv_supported : SupportedInInterval 1 3 bumpInv := by
  refine ⟨fun y hy => by cases hy with | inl h => exact bumpInv_on_le_one h | inr h => exact bumpInv_on_gt_3 h, fun u hlo hhi => ?_⟩
  have hpos := Dyad.pow2_pos_int u.exp
  cases Dyad.le_or_lt u Dyad.two with
  | inl h2 =>
    have heq := bumpInv_on_1_to_2 hlo h2
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (by unfold Dyad.Lt Dyad.ofNat at hlo; unfold Dyad.Lt Dyad.ofNat Dyad.half Dyad.addOne; dsimp only at hlo ⊢; rw [Int.pow_succ]; omega),
           (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (by unfold Dyad.Le Dyad.two at h2; unfold Dyad.Le Dyad.ofNat Dyad.half Dyad.addOne; dsimp only at h2 ⊢; rw [Int.pow_succ]; omega)⟩
  | inr h2 => cases Dyad.le_or_lt u ⟨5, 1⟩ with
    | inl h52 =>
      have heq := bumpInv_on_2_to_5half h2 h52
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (by unfold Dyad.Lt Dyad.two at h2; unfold Dyad.Lt Dyad.ofNat Dyad.sub; dsimp only at h2 ⊢; rw [Int.pow_add, Dyad.int_pow2_one]; omega),
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (by unfold Dyad.Le at h52; unfold Dyad.Le Dyad.ofNat Dyad.sub; dsimp only at h52 ⊢; rw [Dyad.int_pow2_one] at h52; rw [Int.pow_add, Dyad.int_pow2_one]; omega)⟩
    | inr h52 =>
      have heq := bumpInv_on_5half_to_3 h52 hhi
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (by unfold Dyad.Lt at h52; unfold Dyad.Lt Dyad.ofNat germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only at h52 ⊢; rw [Dyad.int_pow2_one] at h52; simp only [Nat.zero_add, Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]; omega),
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (by unfold Dyad.Le Dyad.ofNat at hhi; unfold Dyad.Le Dyad.ofNat germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only at hhi ⊢; simp only [Nat.zero_add, Int.pow_zero, Dyad.int_pow2_one, Int.mul_one]; omega)⟩

/-- Exact global Thompson-`F` inverse identity: `bumpInv ∘ bumpPos ≈ id` everywhere! -/
theorem bumpPos_bumpInv_cancel (x : Dyad) : Dyad.Eqv (bumpInv.fwd (bumpPos.fwd x)) x := by
  have hpos := Dyad.pow2_pos_int x.exp
  cases Dyad.le_or_lt x Dyad.one with
  | inl h1 => exact Dyad.eqv_trans (bumpInv.congr (bumpPos_on_le_one h1)) (bumpInv_on_le_one h1)
  | inr h1 => cases Dyad.le_or_lt x ⟨3, 1⟩ with
    | inl h32 =>
      have hp := bumpPos_on_1_to_3half h1 h32
      have hlo := (bumpPos_supported.2 x h1 (Dyad.le_trans h32 (by unfold Dyad.Le Dyad.ofNat; decide))).1
      have hhi : Dyad.Le (bumpPos.fwd x) Dyad.two := (Dyad.le_congr (Dyad.eqv_symm hp) (Dyad.eqv_refl Dyad.two)).mp (by unfold Dyad.Le at h32; unfold Dyad.Le Dyad.two Dyad.sub Dyad.dbl Dyad.one; dsimp only at h32 ⊢; rw [Dyad.int_pow2_one] at h32; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul]; omega)
      exact Dyad.eqv_trans (Dyad.eqv_trans (bumpInv_on_1_to_2 hlo hhi) (Dyad.half_congr (Dyad.addOne_congr hp))) (by
        unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.sub Dyad.dbl Dyad.one; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.one_mul, Int.pow_succ]
        rw [show (2 * x.num - 2 ^ x.exp + 2 ^ x.exp) = x.num * 2 by omega]; ac_rfl)
    | inr h32 => cases Dyad.le_or_lt x Dyad.two with
      | inl h2 =>
        have hp := bumpPos_on_3half_to_2 h32 h2
        have hlo : Dyad.Lt Dyad.two (bumpPos.fwd x) := (Dyad.lt_congr (Dyad.eqv_refl Dyad.two) (Dyad.eqv_symm hp)).mp (by unfold Dyad.Lt at h32; unfold Dyad.Lt Dyad.two Dyad.add; dsimp only at h32 ⊢; rw [Dyad.int_pow2_one] at h32; rw [Int.pow_add, Dyad.int_pow2_one]; omega)
        have hhi : Dyad.Le (bumpPos.fwd x) ⟨5, 1⟩ := (Dyad.le_congr (Dyad.eqv_symm hp) (Dyad.eqv_refl ⟨5, 1⟩)).mp (by unfold Dyad.Le Dyad.two at h2; unfold Dyad.Le Dyad.add; dsimp only at h2 ⊢; rw [Int.pow_add, Dyad.int_pow2_one]; omega)
        exact Dyad.eqv_trans (Dyad.eqv_trans (bumpInv_on_2_to_5half hlo hhi) (Dyad.sub_congr hp (Dyad.eqv_refl _))) (Dyad.sub_add_cancel x ⟨1, 1⟩)
      | inr h2 => cases Dyad.le_or_lt x Dyad.three with
        | inl h3 =>
          have hp := bumpPos_on_2_to_3 h2 h3; have hn1 : (-1 : Int) = Int.negSucc 0 := rfl
          have hlo : Dyad.Lt ⟨5, 1⟩ (bumpPos.fwd x) := (Dyad.lt_congr (Dyad.eqv_refl ⟨5, 1⟩) (Dyad.eqv_symm hp)).mp (by rw [hn1]; unfold Dyad.Lt Dyad.two at h2; unfold Dyad.Lt germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only at h2 ⊢; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; omega)
          exact Dyad.eqv_trans (Dyad.eqv_trans (bumpInv_on_5half_to_3 hlo (bumpPos_supported.2 x h1 h3).2) (germStep_congr Dyad.three 1 hp)) (by
            rw [hn1]; unfold Dyad.Eqv germStep Dyad.three Dyad.sub Dyad.scale2; dsimp only; simp only [Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]
            rw [show (3 * (2 ^ x.exp * 2) - (3 * (2 ^ x.exp * 2) - (3 * (2 ^ x.exp * 2) - (3 * 2 ^ x.exp - x.num))) * (1 * 2)) = x.num * 2 by omega]; ac_rfl)
        | inr h3 => exact Dyad.eqv_trans (bumpInv.congr (bumpPos_on_gt_3 h3)) (bumpInv_on_gt_3 h3)
theorem bumpPos_germSlot0 (d : Nat) (hd : 1 ≤ d) : Dyad.Eqv (bumpPos.fwd (germSlotDyad 0 d)) (germSlotDyad 0 (d + 1)) := by
  have hb := germSlotDyad_bounds 0 d hd
  refine Dyad.eqv_trans (bumpPos_on_2_to_3 hb.1 hb.2) ?_
  have hn1 : (-1 : Int) = Int.negSucc 0 := rfl; rw [hn1]
  unfold Dyad.Eqv germStep Dyad.three Dyad.sub Dyad.scale2 germSlotDyad; dsimp only
  simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_add, Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]; congr 1; omega
theorem bumpPos2_germSlot0 (d : Nat) (hd : 1 ≤ d) : Dyad.Eqv (bumpPos2.fwd (germSlotDyad 0 d)) (germSlotDyad 0 (d + 2)) :=
  Dyad.eqv_trans (bumpPos.congr (bumpPos_germSlot0 d hd)) (bumpPos_germSlot0 (d + 1) (by omega))
theorem bumpInv_germSlot0 (d : Nat) (hd : 2 ≤ d) : Dyad.Eqv (bumpInv.fwd (germSlotDyad 0 d)) (germSlotDyad 0 (d - 1)) := by
  refine Dyad.eqv_trans (bumpInv_on_5half_to_3 (germSlotDyad_gt_5half 0 d hd) (germSlotDyad_bounds 0 d (by omega)).2) ?_
  cases d with
  | zero => exact False.elim (by omega)
  | succ m =>
    rw [show m + 1 - 1 = m by omega]; unfold Dyad.Eqv germStep Dyad.three Dyad.sub Dyad.scale2 germSlotDyad; dsimp only
    simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_add, Nat.zero_add, Int.pow_zero, Int.mul_one, Int.pow_succ]
    rw [show (3 * ((2 ^ m : Int) * 2) - (3 * ((2 ^ m : Int) * 2) - (3 * ((2 ^ m : Int) * 2) - 1)) * (1 * 2)) = (3 * (2 ^ m : Int) - 1) * 2 by omega]; ac_rfl

-- =============================================================================
-- SECTION 2: HIGHWAY #5 (`PieceSLP`) MULTI-NONTERMINAL GRAMMAR, EXACT
--            THOMPSON-`F` SEMANTICS, DISJOINT SINGLE-PATH ROUTING (`evalPieceSLP`),
--            & HEADLINE THEOREM 1 (`theorem_pieceSLP_disjoint_routing_exact_and_O_depth`)
-- =============================================================================
theorem array_getD_push {α : Type} (a : Array α) (x d : α) (i : Nat) :
    (a.push x).getD i d = if i < a.size then a.getD i d else if i = a.size then x else d := by
  unfold Array.getD
  by_cases hlt : i < a.size
  · have hlt2 : i < (a.push x).size := by rw [Array.size_push]; omega
    simp only [hlt, hlt2, ↓reduceDIte, ↓reduceIte]; exact Array.getElem_push_lt hlt
  · by_cases heq : i = a.size
    · subst heq; have hlt2 : a.size < (a.push x).size := by rw [Array.size_push]; omega
      simp only [hlt, hlt2, ↓reduceDIte, ↓reduceIte]; exact Array.getElem_push_eq
    · have hnot : ¬ i < (a.push x).size := by rw [Array.size_push]; omega
      simp only [hlt, heq, hnot, ↓reduceDIte, ↓reduceIte]

/-- Base localized Thompson-`F` germs `{B_1, B_2 = B_1^2, B_1⁻¹}` supported in `(1, 3]`. -/
inductive BaseGermKind where
  | bPos | bPos2 | bInv
  deriving DecidableEq, Repr
def evalBaseGermFwd : BaseGermKind → Dyad → Dyad | .bPos => bumpPosFwd | .bPos2 => bumpPos2Fwd | .bInv => bumpInvFwd
def evalBaseGerm : BaseGermKind → DyadHomeo | .bPos => bumpPos | .bPos2 => bumpPos2 | .bInv => bumpInv
theorem evalBaseGerm_fwd_eq (k : BaseGermKind) (x : Dyad) : evalBaseGermFwd k x = (evalBaseGerm k).fwd x := by cases k <;> rfl
def baseGermDelta : BaseGermKind → Int | .bPos => 1 | .bPos2 => 2 | .bInv => -1
def baseGermMinPref : BaseGermKind → Int | .bPos => 0 | .bPos2 => 0 | .bInv => -1
theorem evalBaseGerm_supported (k : BaseGermKind) : SupportedInInterval 1 3 (evalBaseGerm k) := by
  cases k with | bPos => exact bumpPos_supported | bPos2 => exact bumpPos2_supported | bInv => exact bumpInv_supported
theorem evalBaseGerm_germSlot0 (k : BaseGermKind) (d : Nat) (hd : 2 ≤ d) :
    Dyad.Eqv ((evalBaseGerm k).fwd (germSlotDyad 0 d)) (germSlotDyad 0 (Int.toNat ((d : Int) + baseGermDelta k))) := by
  cases k with
  | bPos => rw [baseGermDelta, show Int.toNat ((d : Int) + 1) = d + 1 by omega]; exact bumpPos_germSlot0 d (by omega)
  | bPos2 => rw [baseGermDelta, show Int.toNat ((d : Int) + 2) = d + 2 by omega]; exact bumpPos2_germSlot0 d (by omega)
  | bInv => rw [baseGermDelta, show Int.toNat ((d : Int) + -1) = d - 1 by omega]; exact bumpInv_germSlot0 d hd

/-- `O(1)` bottom-up metadata attached to every `PieceSLP` nonterminal gate. -/
structure PieceSLPMeta where
  count    : Nat
  width    : Nat
  minSupp  : Nat
  maxSupp  : Nat
  height   : Nat
  nPos     : Nat
  nPos2    : Nat
  nInv     : Nat
  netDelta : Int
  minPref  : Int
  packed   : Bool
  deriving DecidableEq, Repr
def baseMeta (k : BaseGermKind) : PieceSLPMeta :=
  ⟨1, 2, 1, 3, 0, match k with | .bPos => 1 | _ => 0, match k with | .bPos2 => 1 | _ => 0,
   match k with | .bInv => 1 | _ => 0, baseGermDelta k, baseGermMinPref k, true⟩
def intMin (a b : Int) : Int := if a ≤ b then a else b
theorem intMin_le_left (a b : Int) : intMin a b ≤ a := by unfold intMin; by_cases h : a ≤ b <;> simp [h] <;> omega
theorem intMin_le_right (a b : Int) : intMin a b ≤ b := by unfold intMin; by_cases h : a ≤ b <;> simp [h]
theorem le_intMin_iff {c a b : Int} : c ≤ intMin a b ↔ c ≤ a ∧ c ≤ b := by unfold intMin; by_cases h : a ≤ b <;> simp [h] <;> omega
theorem intMin_assoc (a b c : Int) : intMin (intMin a b) c = intMin a (intMin b c) := by
  unfold intMin; by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;> simp [h1, h2, h3] <;> omega
theorem intMin_add_left (c a b : Int) : c + intMin a b = intMin (c + a) (c + b) := by
  unfold intMin; by_cases h : a ≤ b
  · have h' : c + a ≤ c + b := by omega
    simp [h, h']
  · have h' : ¬ c + a ≤ c + b := by omega
    simp [h, h']
def natMax (a b : Nat) : Nat := if a ≤ b then b else a
theorem natBeq_refl (n : Nat) : (n == n) = true := decide_eq_true rfl
theorem natMax_le_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax; by_cases h : a ≤ b
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega
theorem natMax_le_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax; by_cases h : a ≤ b
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega
def combineMeta (mA mB : PieceSLPMeta) (δ : Nat) : PieceSLPMeta :=
  ⟨mA.count + mB.count, (mB.maxSupp + δ) - mA.minSupp, mA.minSupp, mB.maxSupp + δ, natMax mA.height mB.height + 1,
   mA.nPos + mB.nPos, mA.nPos2 + mB.nPos2, mA.nInv + mB.nInv, mA.netDelta + mB.netDelta,
   intMin mA.minPref (mA.netDelta + mB.minPref), mA.packed && mB.packed && (mA.maxSupp == mB.minSupp + δ)⟩

/-- Multi-nonterminal `PieceSLP` gate (`BaseGerm` or disjoint-support `DisjShiftComp(a, b, δ)`). -/
inductive PieceSLPGate where
  | base : BaseGermKind → PieceSLPGate
  | disjShiftComp : Nat → Nat → Nat → PieceSLPMeta → PieceSLPGate
  deriving DecidableEq, Repr
def gateMeta : PieceSLPGate → PieceSLPMeta | .base k => baseMeta k | .disjShiftComp _ _ _ m => m
def slpGateMeta (slp : Array PieceSLPGate) (g : Nat) : PieceSLPMeta := gateMeta (slp.getD g (.base .bPos))
def PieceSLPWF (slp : Array PieceSLPGate) : Prop :=
  ∀ i, i < slp.size →
    match slp.getD i (.base .bPos) with
    | .base _ => True
    | .disjShiftComp a b δ m =>
      a < i ∧ b < i ∧ m = combineMeta (slpGateMeta slp a) (slpGateMeta slp b) δ ∧
      (slpGateMeta slp a).maxSupp ≤ (slpGateMeta slp b).minSupp + δ
def evalSLPHoAux (slp : Array PieceSLPGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, g => match slp.getD g (.base .bPos) with
    | .base k => evalBaseGerm k
    | .disjShiftComp a b δ _ => DyadHomeo.comp (evalSLPHoAux slp fuel a) (slotConj δ (evalSLPHoAux slp fuel b))
def evalSLPHo (slp : Array PieceSLPGate) (g : Nat) : DyadHomeo := evalSLPHoAux slp (g + 1) g
theorem evalSLPHoAux_eq_of_ge (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) :
    ∀ fuel1 fuel2 g, g < slp.size → g < fuel1 → g < fuel2 → evalSLPHoAux slp fuel1 g = evalSLPHoAux slp fuel2 g := by
  intro fuel1; induction fuel1 with
  | zero => intro _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ f1 ih =>
    intro fuel2 g hg h1 h2; cases fuel2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ f2 =>
      unfold evalSLPHoAux; have hgi := hwf g hg
      cases hgd : slp.getD g (.base .bPos) with
      | base _ => rfl
      | disjShiftComp a b δ _ =>
        rw [hgd] at hgi; dsimp only at hgi ⊢
        rw [ih f2 a (Nat.lt_trans hgi.1 hg) (by omega) (by omega), ih f2 b (Nat.lt_trans hgi.2.1 hg) (by omega) (by omega)]
theorem evalSLPHo_unfold (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) (g : Nat) (hg : g < slp.size) :
    evalSLPHo slp g = match slp.getD g (.base .bPos) with
      | .base k => evalBaseGerm k
      | .disjShiftComp a b δ _ => DyadHomeo.comp (evalSLPHo slp a) (slotConj δ (evalSLPHo slp b)) := by
  have hgi := hwf g hg
  have hlhs : evalSLPHo slp g = match slp.getD g (.base .bPos) with
    | .base k => evalBaseGerm k
    | .disjShiftComp a b δ _ => DyadHomeo.comp (evalSLPHoAux slp g a) (slotConj δ (evalSLPHoAux slp g b)) := rfl
  rw [hlhs]; cases hgd : slp.getD g (.base .bPos) with
  | base _ => rfl
  | disjShiftComp a b δ _ =>
    rw [hgd] at hgi; dsimp only at hgi ⊢; unfold evalSLPHo
    rw [evalSLPHoAux_eq_of_ge slp hwf g (a + 1) a (Nat.lt_trans hgi.1 hg) hgi.1 (Nat.lt_succ_self a),
        evalSLPHoAux_eq_of_ge slp hwf g (b + 1) b (Nat.lt_trans hgi.2.1 hg) hgi.2.1 (Nat.lt_succ_self b)]

/-- Metadata geometric invariants + certified support interval for EVERY well-formed `PieceSLP` gate. -/
theorem pieceSLP_meta_and_support (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) :
    ∀ g, g < slp.size →
      let m := slpGateMeta slp g
      1 ≤ m.minSupp ∧ m.minSupp ≤ m.maxSupp ∧ m.width = m.maxSupp - m.minSupp ∧
      1 ≤ m.count ∧ m.minPref ≤ 0 ∧
      m.netDelta = (m.nPos : Int) + 2 * (m.nPos2 : Int) - (m.nInv : Int) ∧
      m.count = m.nPos + m.nPos2 + m.nInv ∧
      (m.packed = true → m.minSupp = 1 ∧ m.maxSupp = 1 + 2 * m.count) ∧
      SupportedInInterval m.minSupp m.maxSupp (evalSLPHo slp g) := by
  intro g; induction g using Nat.strongRecOn with
  | ind i ih =>
    intro hi; have hgi := hwf i hi; have hunf := evalSLPHo_unfold slp hwf i hi; unfold slpGateMeta
    cases hgd : slp.getD i (.base .bPos) with
    | base k =>
      rw [hgd] at hunf; dsimp only at hunf ⊢; rw [hunf]
      cases k <;> exact ⟨by decide, by decide, rfl, by decide, by decide, by decide, rfl, fun _ => ⟨rfl, rfl⟩, evalBaseGerm_supported _⟩
    | disjShiftComp a b δ m =>
      rw [hgd] at hgi hunf; dsimp only at hgi hunf ⊢; rcases hgi with ⟨ha, hb, hmEq, hDisj⟩
      have ihA := ih a ha (Nat.lt_trans ha hi); have ihB := ih b hb (Nat.lt_trans hb hi)
      dsimp only at ihA ihB; rw [hmEq, hunf]; dsimp only [gateMeta, combineMeta]
      have hSup := disjShiftComp_routing_exact _ _ _ _ δ ihA.1 ihA.2.1 ihB.1 ihB.2.1 hDisj _ _ ihA.2.2.2.2.2.2.2.2 ihB.2.2.2.2.2.2.2.2
      refine ⟨ihA.1, by omega, rfl, by omega, Int.le_trans (intMin_le_left _ _) ihA.2.2.2.2.1,
              by have := ihA.2.2.2.2.2.1; have := ihB.2.2.2.2.2.1; omega,
              by have := ihA.2.2.2.2.2.2.1; have := ihB.2.2.2.2.2.2.1; omega, fun hpk => ?_, hSup.2.2.2.2⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hpk
      have hAp := ihA.2.2.2.2.2.2.2.1 hpk.1.1; have hBp := ihB.2.2.2.2.2.2.2.1 hpk.1.2
      exact ⟨hAp.1, by omega⟩

structure SLPEvalRes where
  out      : Dyad
  ops      : Nat
  children : Nat
  deriving DecidableEq, Repr

/-- **EXECUTABLE SINGLE-POINT `PieceSLP` ROUTING EVALUATOR (`evalPieceSLP`)**:
    Routes to AT MOST ONE child at every `disjShiftComp(a, b, δ)` node (`O(height)` time, `W = O(1)`). -/
def evalPieceSLP (slp : Array PieceSLPGate) : Nat → Nat → Dyad → SLPEvalRes
  | 0, _, x => ⟨x, 1, 0⟩
  | fuel + 1, g, x => match slp.getD g (.base .bPos) with
    | .base k => ⟨evalBaseGermFwd k x, 1, 0⟩
    | .disjShiftComp a b δ _ =>
      let mA := slpGateMeta slp a; let mB := slpGateMeta slp b
      if Dyad.leb x (Dyad.ofNat mA.minSupp) || Dyad.ltb (Dyad.ofNat (mB.maxSupp + δ)) x then ⟨x, 1, 0⟩
      else if Dyad.leb x (Dyad.ofNat mA.maxSupp) then let r := evalPieceSLP slp fuel a x; ⟨r.out, r.ops + 1, r.children + 1⟩
      else if Dyad.leb x (Dyad.ofNat (mB.minSupp + δ)) then ⟨x, 1, 0⟩
      else let r := evalPieceSLP slp fuel b (Dyad.subAlign x (Dyad.ofNat δ)); ⟨Dyad.addAlign r.out (Dyad.ofNat δ), r.ops + 1, r.children + 1⟩
theorem evalPieceSLP_eq_of_ge (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) :
    ∀ fuel1 fuel2 g x, g < slp.size → g < fuel1 → g < fuel2 → evalPieceSLP slp fuel1 g x = evalPieceSLP slp fuel2 g x := by
  intro fuel1; induction fuel1 with
  | zero => intro _ _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ f1 ih =>
    intro fuel2 g x hg h1 h2; cases fuel2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ f2 =>
      unfold evalPieceSLP; have hgi := hwf g hg
      cases hgd : slp.getD g (.base .bPos) with
      | base _ => rfl
      | disjShiftComp a b δ _ =>
        rw [hgd] at hgi; dsimp only at hgi ⊢
        cases (Dyad.leb x (Dyad.ofNat (slpGateMeta slp a).minSupp) || Dyad.ltb (Dyad.ofNat ((slpGateMeta slp b).maxSupp + δ)) x)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases Dyad.leb x (Dyad.ofNat (slpGateMeta slp a).maxSupp)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases Dyad.leb x (Dyad.ofNat ((slpGateMeta slp b).minSupp + δ))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [ih f2 b (Dyad.subAlign x (Dyad.ofNat δ)) (Nat.lt_trans hgi.2.1 hg) (by omega) (by omega)]
            · rfl
          · simp only [↓reduceIte]; rw [ih f2 a x (Nat.lt_trans hgi.1 hg) (by omega) (by omega)]
        · rfl

/-- **HEADLINE THEOREM 1 (`theorem_pieceSLP_disjoint_routing_exact_and_O_depth`)**:
    For EVERY well-formed multi-nonterminal `PieceSLP` grammar `slp`, gate `g < slp.size`, and `x : Dyad`:
    100% exact equality to full Thompson-`F` semantics (`evalSLPHo`), `children ≤ height`, `ops ≤ height + 1`! -/
theorem theorem_pieceSLP_disjoint_routing_exact_and_O_depth
    (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) :
    ∀ g, g < slp.size → ∀ x : Dyad,
      let res := evalPieceSLP slp (g + 1) g x
      let m := slpGateMeta slp g
      Dyad.Eqv res.out ((evalSLPHo slp g).fwd x) ∧ res.children ≤ m.height ∧ res.ops ≤ m.height + 1 ∧
      SupportedInInterval m.minSupp m.maxSupp (evalSLPHo slp g) := by
  intro g; induction g using Nat.strongRecOn with
  | ind i ih =>
    intro hi x; dsimp only
    have hgi := hwf i hi; have hmeta := pieceSLP_meta_and_support slp hwf i hi; have hunf := evalSLPHo_unfold slp hwf i hi
    cases hgd : slp.getD i (.base .bPos) with
    | base k =>
      rw [hgd] at hunf; dsimp only at hunf
      have hres : evalPieceSLP slp (i + 1) i x = ⟨(evalBaseGerm k).fwd x, 1, 0⟩ := by
        unfold evalPieceSLP; rw [hgd]; dsimp only; rw [evalBaseGerm_fwd_eq]
      rw [hres]; exact ⟨by rw [hunf]; exact Dyad.eqv_refl _, Nat.zero_le _, by dsimp only; omega, hmeta.2.2.2.2.2.2.2.2⟩
    | disjShiftComp a b δ m =>
      rw [hgd] at hgi hunf; dsimp only at hgi hunf; rcases hgi with ⟨ha, hb, hmEq, hDisj⟩
      have hmetaA := pieceSLP_meta_and_support slp hwf a (Nat.lt_trans ha hi)
      have hmetaB := pieceSLP_meta_and_support slp hwf b (Nat.lt_trans hb hi)
      have hRout := disjShiftComp_routing_exact _ _ _ _ δ hmetaA.1 hmetaA.2.1 hmetaB.1 hmetaB.2.1 hDisj _ _ hmetaA.2.2.2.2.2.2.2.2 hmetaB.2.2.2.2.2.2.2.2
      have hH : (slpGateMeta slp i).height = natMax (slpGateMeta slp a).height (slpGateMeta slp b).height + 1 := by
        unfold slpGateMeta; rw [hgd, hmEq]; rfl
      have hEvStep : evalPieceSLP slp (i + 1) i x =
          let mA := slpGateMeta slp a; let mB := slpGateMeta slp b
          if Dyad.leb x (Dyad.ofNat mA.minSupp) || Dyad.ltb (Dyad.ofNat (mB.maxSupp + δ)) x then ⟨x, 1, 0⟩
          else if Dyad.leb x (Dyad.ofNat mA.maxSupp) then let r := evalPieceSLP slp (a + 1) a x; ⟨r.out, r.ops + 1, r.children + 1⟩
          else if Dyad.leb x (Dyad.ofNat (mB.minSupp + δ)) then ⟨x, 1, 0⟩
          else let r := evalPieceSLP slp (b + 1) b (Dyad.subAlign x (Dyad.ofNat δ)); ⟨Dyad.addAlign r.out (Dyad.ofNat δ), r.ops + 1, r.children + 1⟩ := by
        conv => lhs; unfold evalPieceSLP; rw [hgd]
        dsimp only
        rw [evalPieceSLP_eq_of_ge slp hwf i (a + 1) a x (Nat.lt_trans ha hi) ha (Nat.lt_succ_self a),
            evalPieceSLP_eq_of_ge slp hwf i (b + 1) b (Dyad.subAlign x (Dyad.ofNat δ)) (Nat.lt_trans hb hi) hb (Nat.lt_succ_self b)]
      have hBnd : (evalPieceSLP slp (i + 1) i x).children ≤ (slpGateMeta slp i).height ∧
                  (evalPieceSLP slp (i + 1) i x).ops ≤ (slpGateMeta slp i).height + 1 := by
        rw [hEvStep]; dsimp only
        cases (Dyad.leb x (Dyad.ofNat (slpGateMeta slp a).minSupp) || Dyad.ltb (Dyad.ofNat ((slpGateMeta slp b).maxSupp + δ)) x)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases Dyad.leb x (Dyad.ofNat (slpGateMeta slp a).maxSupp)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases Dyad.leb x (Dyad.ofNat ((slpGateMeta slp b).minSupp + δ))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have ihB := ih b hb (Nat.lt_trans hb hi) (Dyad.subAlign x (Dyad.ofNat δ))
              have hmax := natMax_le_right (slpGateMeta slp a).height (slpGateMeta slp b).height
              exact ⟨by rw [hH]; omega, by rw [hH]; omega⟩
            · simp only [↓reduceIte]; exact ⟨Nat.zero_le _, by omega⟩
          · simp only [↓reduceIte]
            have ihA := ih a ha (Nat.lt_trans ha hi) x
            have hmax := natMax_le_left (slpGateMeta slp a).height (slpGateMeta slp b).height
            exact ⟨by rw [hH]; omega, by rw [hH]; omega⟩
        · simp only [↓reduceIte]; exact ⟨Nat.zero_le _, by omega⟩
      refine ⟨?_, hBnd.1, hBnd.2, hmeta.2.2.2.2.2.2.2.2⟩
      rw [hEvStep, hunf]; dsimp only
      cases hc1 : Dyad.leb x (Dyad.ofNat (slpGateMeta slp a).minSupp) with
      | true => simp only [Bool.true_or, ↓reduceIte]; exact Dyad.eqv_symm (hRout.1 x (Or.inl (Dyad.leb_true_iff.mp hc1)))
      | false =>
        have hgtLoA := Dyad.leb_false_iff.mp hc1
        cases hc2 : Dyad.ltb (Dyad.ofNat ((slpGateMeta slp b).maxSupp + δ)) x with
        | true => simp only [Bool.false_or, ↓reduceIte]; exact Dyad.eqv_symm (hRout.1 x (Or.inr (Dyad.ltb_true_iff.mp hc2)))
        | false =>
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]; have hleHiB := Dyad.ltb_false_iff.mp hc2
          cases hc3 : Dyad.leb x (Dyad.ofNat (slpGateMeta slp a).maxSupp) with
          | true =>
            simp only [↓reduceIte]; have ihA := ih a ha (Nat.lt_trans ha hi) x
            exact Dyad.eqv_trans ihA.1 (Dyad.eqv_symm (hRout.2.1 x hgtLoA (Dyad.leb_true_iff.mp hc3)))
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; have hgtHiA := Dyad.leb_false_iff.mp hc3
            cases hc4 : Dyad.leb x (Dyad.ofNat ((slpGateMeta slp b).minSupp + δ)) with
            | true => simp only [↓reduceIte]; exact Dyad.eqv_symm (hRout.2.2.1 x hgtHiA (Dyad.leb_true_iff.mp hc4))
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]; have hgtLoB := Dyad.leb_false_iff.mp hc4
              have ihB := ih b hb (Nat.lt_trans hb hi) (Dyad.subAlign x (Dyad.ofNat δ))
              have hEqB := Dyad.eqv_trans (Dyad.addAlign_eqv_add _ (Dyad.ofNat δ))
                (Dyad.add_congr (Dyad.eqv_trans ihB.1 ((evalSLPHo slp b).congr (Dyad.subAlign_eqv_sub x (Dyad.ofNat δ)))) (Dyad.eqv_refl (Dyad.ofNat δ)))
              exact Dyad.eqv_trans hEqB (Dyad.eqv_symm (hRout.2.2.2.1 x hgtLoB hleHiB))

-- =============================================================================
-- SECTION 3: GRAMMAR-PREFIX DECOMPOSITION (`slpPrefixSummary`), 2×2 AFFINE GERM
--            MATRIX PRODUCT (`GermMat2`), `ThueMorse`/`Fib`/`SignedBflw` `PieceSLP`s,
--            & HEADLINE THEOREM 2 (`theorem_pieceSLP_signed_and_tm_orbit_jump_exact`)
-- =============================================================================

/-- Extract the exact `BaseGermKind` sitting at slot `r < count(g)` of a packed `PieceSLP`. -/
def slotKindAux (slp : Array PieceSLPGate) : Nat → Nat → Nat → BaseGermKind
  | 0, _, _ => .bPos
  | fuel + 1, g, r => match slp.getD g (.base .bPos) with
    | .base k => k
    | .disjShiftComp a b _ _ => let cA := (slpGateMeta slp a).count; if r < cA then slotKindAux slp fuel a r else slotKindAux slp fuel b (r - cA)
def slotKind (slp : Array PieceSLPGate) (g r : Nat) : BaseGermKind := slotKindAux slp (g + 1) g r
theorem slotKindAux_eq_of_ge (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) :
    ∀ fuel1 fuel2 g r, g < slp.size → g < fuel1 → g < fuel2 → slotKindAux slp fuel1 g r = slotKindAux slp fuel2 g r := by
  intro fuel1; induction fuel1 with
  | zero => intro _ _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ f1 ih =>
    intro fuel2 g r hg h1 h2; cases fuel2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ f2 =>
      unfold slotKindAux; have hgi := hwf g hg
      cases hgd : slp.getD g (.base .bPos) with
      | base _ => rfl
      | disjShiftComp a b _ _ =>
        rw [hgd] at hgi; dsimp only at hgi ⊢
        by_cases hlt : r < (slpGateMeta slp a).count
        · simp only [hlt, ↓reduceIte]; exact ih f2 a r (Nat.lt_trans hgi.1 hg) (by omega) (by omega)
        · simp only [hlt, ↓reduceIte]; exact ih f2 b (r - (slpGateMeta slp a).count) (Nat.lt_trans hgi.2.1 hg) (by omega) (by omega)
theorem slotKind_unfold (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) (g r : Nat) (hg : g < slp.size) :
    slotKind slp g r = match slp.getD g (.base .bPos) with
      | .base k => k
      | .disjShiftComp a b _ _ => let cA := (slpGateMeta slp a).count; if r < cA then slotKind slp a r else slotKind slp b (r - cA) := by
  have hgi := hwf g hg
  have hlhs : slotKind slp g r = match slp.getD g (.base .bPos) with
    | .base k => k
    | .disjShiftComp a b _ _ => let cA := (slpGateMeta slp a).count; if r < cA then slotKindAux slp g a r else slotKindAux slp g b (r - cA) := rfl
  rw [hlhs]; cases hgd : slp.getD g (.base .bPos) with
  | base _ => rfl
  | disjShiftComp a b _ _ =>
    rw [hgd] at hgi; dsimp only at hgi ⊢; unfold slotKind
    rw [slotKindAux_eq_of_ge slp hwf g (a + 1) a r (Nat.lt_trans hgi.1 hg) hgi.1 (Nat.lt_succ_self a),
        slotKindAux_eq_of_ge slp hwf g (b + 1) b (r - (slpGateMeta slp a).count) (Nat.lt_trans hgi.2.1 hg) hgi.2.1 (Nat.lt_succ_self b)]

/-- **EXACT SLOT-INDEX EVALUATION THEOREM (`evalSLPHo_at_slot`)**:
    For ANY packed `PieceSLP` gate `g`, slot `r < count(g)`, and `x ∈ (2*r + 1, 2*r + 3]`:
    `(evalSLPHo slp g)(x) ≈ (evalBaseGerm (slotKind slp g r))(x - 2*r) + 2*r`. -/
theorem evalSLPHo_at_slot (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) :
    ∀ g, g < slp.size → (slpGateMeta slp g).packed = true →
      ∀ r, r < (slpGateMeta slp g).count →
      ∀ x : Dyad, Dyad.Lt (Dyad.ofNat (2 * r + 1)) x → Dyad.Le x (Dyad.ofNat (2 * r + 3)) →
        Dyad.Eqv ((evalSLPHo slp g).fwd x)
                 (Dyad.add ((evalBaseGerm (slotKind slp g r)).fwd (Dyad.sub x (Dyad.ofNat (2 * r)))) (Dyad.ofNat (2 * r))) := by
  intro g; induction g using Nat.strongRecOn with
  | ind i ih =>
    intro hi hpk r hr x hlo hhi
    have hgi := hwf i hi; have hunf := evalSLPHo_unfold slp hwf i hi; have hsk := slotKind_unfold slp hwf i r hi
    cases hgd : slp.getD i (.base .bPos) with
    | base k =>
      rw [hgd] at hunf hsk; dsimp only at hunf hsk
      have hc1 : (slpGateMeta slp i).count = 1 := by unfold slpGateMeta; rw [hgd]; rfl
      have hr0 : r = 0 := by omega
      subst hr0; rw [hunf, hsk]; exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_zero _) ((evalBaseGerm k).congr (Dyad.sub_zero x)))
    | disjShiftComp a b δ m =>
      rw [hgd] at hgi hunf hsk; dsimp only at hgi hunf hsk; rcases hgi with ⟨ha, hb, hmEq, hDisj⟩
      have hgtM : slpGateMeta slp i = combineMeta (slpGateMeta slp a) (slpGateMeta slp b) δ := by unfold slpGateMeta; rw [hgd]; exact hmEq
      rw [hgtM] at hpk hr; dsimp only [combineMeta] at hpk hr; simp only [Bool.and_eq_true, beq_iff_eq] at hpk
      have hmetaA := pieceSLP_meta_and_support slp hwf a (Nat.lt_trans ha hi)
      have hmetaB := pieceSLP_meta_and_support slp hwf b (Nat.lt_trans hb hi)
      have hAp := hmetaA.2.2.2.2.2.2.2.1 hpk.1.1; have hBp := hmetaB.2.2.2.2.2.2.2.1 hpk.1.2
      have hδ : δ = 2 * (slpGateMeta slp a).count := by omega
      have hRout := disjShiftComp_routing_exact _ _ _ _ δ hmetaA.1 hmetaA.2.1 hmetaB.1 hmetaB.2.1 hDisj _ _ hmetaA.2.2.2.2.2.2.2.2 hmetaB.2.2.2.2.2.2.2.2
      rw [hunf, hsk]; by_cases hrA : r < (slpGateMeta slp a).count
      · simp only [hrA, ↓reduceIte]
        have hxloA : Dyad.Lt (Dyad.ofNat (slpGateMeta slp a).minSupp) x := by rw [hAp.1]; exact Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff 1 (2 * r + 1)).mpr (by omega)) hlo
        have hxhiA : Dyad.Le x (Dyad.ofNat (slpGateMeta slp a).maxSupp) := by rw [hAp.2]; exact Dyad.le_trans hhi ((Dyad.ofNat_le_iff (2 * r + 3) (1 + 2 * (slpGateMeta slp a).count)).mpr (by omega))
        exact Dyad.eqv_trans (hRout.2.1 x hxloA hxhiA) (ih a ha (Nat.lt_trans ha hi) hpk.1.1 r hrA x hlo hhi)
      · simp only [hrA, ↓reduceIte]; let r' := r - (slpGateMeta slp a).count
        have hxloB : Dyad.Lt (Dyad.ofNat ((slpGateMeta slp b).minSupp + δ)) x := by rw [hBp.1, hδ]; exact Dyad.lt_of_le_of_lt ((Dyad.ofNat_le_iff (1 + 2 * (slpGateMeta slp a).count) (2 * r + 1)).mpr (by omega)) hlo
        have hxhiB : Dyad.Le x (Dyad.ofNat ((slpGateMeta slp b).maxSupp + δ)) := by rw [hBp.2, hδ]; exact Dyad.le_trans hhi ((Dyad.ofNat_le_iff (2 * r + 3) (1 + 2 * (slpGateMeta slp b).count + 2 * (slpGateMeta slp a).count)).mpr (by omega))
        have hsub_lo := (Dyad.lt_add_iff_sub_lt (a := Dyad.ofNat (2 * r' + 1)) (b := x) (c := Dyad.ofNat δ)).mp
          ((Dyad.lt_congr (Dyad.eqv_symm (by rw [← show 2 * r' + 1 + δ = 2 * r + 1 by omega]; exact Dyad.add_ofNat_ofNat (2 * r' + 1) δ)) (Dyad.eqv_refl x)).mp hlo)
        have hsub_hi := (Dyad.le_add_iff_sub_le (a := x) (b := Dyad.ofNat (2 * r' + 3)) (c := Dyad.ofNat δ)).mp
          ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm (by rw [← show 2 * r' + 3 + δ = 2 * r + 3 by omega]; exact Dyad.add_ofNat_ofNat (2 * r' + 3) δ))).mp hhi)
        have ihB := ih b hb (Nat.lt_trans hb hi) hpk.1.2 r' (by omega) (Dyad.sub x (Dyad.ofNat δ)) hsub_lo hsub_hi
        have hsum_eq : Dyad.Eqv (Dyad.add (Dyad.ofNat (2 * r')) (Dyad.ofNat δ)) (Dyad.ofNat (2 * r)) := by
          rw [← show 2 * r' + δ = 2 * r by omega]; exact Dyad.add_ofNat_ofNat (2 * r') δ
        have hsub_eq := Dyad.eqv_trans (Dyad.sub_sub_eq_sub_add x (Dyad.ofNat δ) (Dyad.ofNat (2 * r')))
          (Dyad.sub_congr (Dyad.eqv_refl x) (Dyad.eqv_trans (Dyad.add_comm _ _) hsum_eq))
        have hstep2 := Dyad.add_congr (Dyad.eqv_trans ihB (Dyad.add_congr ((evalBaseGerm (slotKind slp b r')).congr hsub_eq) (Dyad.eqv_refl (Dyad.ofNat (2 * r'))))) (Dyad.eqv_refl (Dyad.ofNat δ))
        have hstep3 := Dyad.eqv_trans (Dyad.add_assoc ((evalBaseGerm (slotKind slp b r')).fwd (Dyad.sub x (Dyad.ofNat (2 * r)))) (Dyad.ofNat (2 * r')) (Dyad.ofNat δ)) (Dyad.add_congr (Dyad.eqv_refl _) hsum_eq)
        exact Dyad.eqv_trans (hRout.2.2.2.1 x hxloB hxhiB) (Dyad.eqv_trans hstep2 hstep3)

/-- Single step of `(evalSLPHo slp g ; x_0^2)` on `germSlotDyad r d` (`2 ≤ d`). -/
theorem evalSLPHo_step_germSlot (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp)
    (g : Nat) (hg : g < slp.size) (hpk : (slpGateMeta slp g).packed = true)
    (r : Nat) (hr : r < (slpGateMeta slp g).count) (d : Nat) (hd : 2 ≤ d) :
    let Fstep := DyadHomeo.comp (evalSLPHo slp g) (DyadHomeo.iterPow DyadHomeo.genx 2)
    Dyad.Eqv (Fstep.fwd (germSlotDyad r d)) (germSlotDyad (r + 1) (Int.toNat ((d : Int) + baseGermDelta (slotKind slp g r)))) := by
  dsimp only; have hbd := germSlotDyad_bounds r d (by omega)
  have hslot := evalSLPHo_at_slot slp hwf g hg hpk r hr (germSlotDyad r d)
    (Dyad.lt_trans ((Dyad.ofNat_lt_iff (2 * r + 1) (2 * r + 2)).mpr (by omega)) hbd.1) hbd.2
  let d' := Int.toNat ((d : Int) + baseGermDelta (slotKind slp g r))
  have hd'_ge1 : 1 ≤ d' := by dsimp only [d']; cases slotKind slp g r <;> dsimp only [baseGermDelta] <;> omega
  have hGeq : Dyad.Eqv ((evalSLPHo slp g).fwd (germSlotDyad r d)) (germSlotDyad r d') :=
    Dyad.eqv_trans hslot (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans ((evalBaseGerm _).congr (germSlotDyad_sub_eqv r d)) (evalBaseGerm_germSlot0 _ d hd)) (Dyad.eqv_refl _))
      (Dyad.eqv_symm (germSlotDyad_eqv_add r d')))
  have hgt1 := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hGeq)).mp
    (Dyad.lt_trans ((Dyad.ofNat_lt_iff 1 (2 * r + 2)).mpr (by omega)) (germSlotDyad_bounds r d' hd'_ge1).1)
  have hx2 := Dyad.eqv_trans (DyadHomeo.iterPow_genx_gt_one 2 _ hgt1) (Dyad.add_congr hGeq (Dyad.eqv_refl _))
  have h3 : Dyad.Eqv (Dyad.add (Dyad.ofNat (2 * r)) (Dyad.ofNat 2)) (Dyad.ofNat (2 * (r + 1))) := by
    rw [← show 2 * r + 2 = 2 * (r + 1) by omega]; exact Dyad.add_ofNat_ofNat (2 * r) 2
  exact Dyad.eqv_trans hx2 (Dyad.eqv_trans (Dyad.add_congr (germSlotDyad_eqv_add r d') (Dyad.eqv_refl _))
    (Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) h3) (Dyad.eqv_symm (germSlotDyad_eqv_add (r + 1) d')))))

/-- `O(height)` grammar-prefix summary over slots `[0, t)` of a packed `PieceSLP` nonterminal. -/
structure PrefixSummary where
  nPos     : Nat
  nPos2    : Nat
  nInv     : Nat
  netDelta : Int
  minPref  : Int
  ops      : Nat
  deriving DecidableEq, Repr
def emptySummary : PrefixSummary := ⟨0, 0, 0, 0, 0, 1⟩
def metaToSummary (m : PieceSLPMeta) : PrefixSummary := ⟨m.nPos, m.nPos2, m.nInv, m.netDelta, m.minPref, 1⟩
def combineSummary (s1 s2 : PrefixSummary) (extraOps : Nat) : PrefixSummary :=
  ⟨s1.nPos + s2.nPos, s1.nPos2 + s2.nPos2, s1.nInv + s2.nInv, s1.netDelta + s2.netDelta,
   intMin s1.minPref (s1.netDelta + s2.minPref), s2.ops + extraOps⟩

/-- **EXECUTABLE `O(height)` GRAMMAR-PREFIX SUMMARY (`slpPrefixSummary`)**:
    Summarizes ANY prefix `[0, t)` (`t ≤ count(g)`) in `≤ height(g) + 1` ops (`1` op on full blocks). -/
def slpPrefixSummaryAux (slp : Array PieceSLPGate) : Nat → Nat → Nat → PrefixSummary
  | 0, _, _ => emptySummary
  | fuel + 1, g, t =>
    if t = 0 then emptySummary
    else let m := slpGateMeta slp g
      if m.count ≤ t then metaToSummary m
      else match slp.getD g (.base .bPos) with
        | .base _ => metaToSummary m
        | .disjShiftComp a b _ _ =>
          let mA := slpGateMeta slp a
          if t ≤ mA.count then let sA := slpPrefixSummaryAux slp fuel a t; ⟨sA.nPos, sA.nPos2, sA.nInv, sA.netDelta, sA.minPref, sA.ops + 1⟩
          else combineSummary (metaToSummary mA) (slpPrefixSummaryAux slp fuel b (t - mA.count)) 1
def slpPrefixSummary (slp : Array PieceSLPGate) (g t : Nat) : PrefixSummary := slpPrefixSummaryAux slp (g + 1) g t
theorem slpPrefixSummaryAux_eq_of_ge (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) :
    ∀ fuel1 fuel2 g t, g < slp.size → g < fuel1 → g < fuel2 → slpPrefixSummaryAux slp fuel1 g t = slpPrefixSummaryAux slp fuel2 g t := by
  intro fuel1; induction fuel1 with
  | zero => intro _ _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ f1 ih =>
    intro fuel2 g t hg h1 h2; cases fuel2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ f2 =>
      unfold slpPrefixSummaryAux
      by_cases ht0 : t = 0
      · simp [ht0]
      · simp only [ht0, ↓reduceIte]
        by_cases hct : (slpGateMeta slp g).count ≤ t
        · simp [hct]
        · simp only [hct, ↓reduceIte]; have hgi := hwf g hg
          cases hgd : slp.getD g (.base .bPos) with
          | base _ => rfl
          | disjShiftComp a b _ _ =>
            rw [hgd] at hgi; dsimp only at hgi ⊢
            by_cases hle : t ≤ (slpGateMeta slp a).count
            · simp only [hle, ↓reduceIte]; rw [ih f2 a t (Nat.lt_trans hgi.1 hg) (by omega) (by omega)]
            · simp only [hle, ↓reduceIte]; rw [ih f2 b (t - (slpGateMeta slp a).count) (Nat.lt_trans hgi.2.1 hg) (by omega) (by omega)]
def naiveSummary (f : Nat → BaseGermKind) : Nat → PrefixSummary
  | 0 => emptySummary
  | t + 1 =>
    let p := naiveSummary f t; let k := f t; let d := baseGermDelta k
    ⟨p.nPos + (match k with | .bPos => 1 | _ => 0), p.nPos2 + (match k with | .bPos2 => 1 | _ => 0),
     p.nInv + (match k with | .bInv => 1 | _ => 0), p.netDelta + d, intMin p.minPref (p.netDelta + d), t + 1⟩
def SummaryEq (s1 s2 : PrefixSummary) : Prop :=
  s1.nPos = s2.nPos ∧ s1.nPos2 = s2.nPos2 ∧ s1.nInv = s2.nInv ∧ s1.netDelta = s2.netDelta ∧ s1.minPref = s2.minPref
theorem summaryEq_refl (s : PrefixSummary) : SummaryEq s s := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem summaryEq_symm {s1 s2 : PrefixSummary} (h : SummaryEq s1 s2) : SummaryEq s2 s1 := ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩
theorem summaryEq_trans {s1 s2 s3 : PrefixSummary} (h1 : SummaryEq s1 s2) (h2 : SummaryEq s2 s3) : SummaryEq s1 s3 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩
theorem naiveSummary_congr {f1 f2 : Nat → BaseGermKind} {t : Nat} (h : ∀ i, i < t → f1 i = f2 i) :
    SummaryEq (naiveSummary f1 t) (naiveSummary f2 t) := by
  induction t with
  | zero => exact summaryEq_refl _
  | succ m ih =>
    have hm := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self m))); have hfm := h m (Nat.lt_succ_self m)
    unfold SummaryEq at hm ⊢; unfold naiveSummary; dsimp only
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hfm]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem naiveSummary_minPref_le_netDelta_self (f : Nat → BaseGermKind) (n : Nat) :
    (naiveSummary f n).minPref ≤ (naiveSummary f n).netDelta := by
  cases n with | zero => exact Int.le_refl 0 | succ m => dsimp only [naiveSummary]; exact intMin_le_right _ _
theorem naiveSummary_minPref_anti (f : Nat → BaseGermKind) {n1 n2 : Nat} (h12 : n1 ≤ n2) :
    (naiveSummary f n2).minPref ≤ (naiveSummary f n1).minPref := by
  induction n2 with
  | zero =>
    have h0 : n1 = 0 := by omega
    subst h0; exact Int.le_refl _
  | succ m ih =>
    by_cases hle : n1 ≤ m
    · exact Int.le_trans (intMin_le_left _ _) (ih hle)
    · have h1 : n1 = m + 1 := by omega
      subst h1; exact Int.le_refl _
theorem naiveSummary_add (f : Nat → BaseGermKind) (a b : Nat) :
    SummaryEq (naiveSummary f (a + b)) (combineSummary (naiveSummary f a) (naiveSummary (fun j => f (a + j)) b) 0) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]; unfold combineSummary SummaryEq; dsimp only [naiveSummary, emptySummary]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    have hle := naiveSummary_minPref_le_netDelta_self f a
    rw [show (naiveSummary f a).netDelta + 0 = (naiveSummary f a).netDelta by omega]; unfold intMin; rw [if_pos hle]
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by omega]; unfold combineSummary SummaryEq at ih ⊢; dsimp only at ih
    dsimp only [naiveSummary]
    refine ⟨by rw [ih.1]; omega, by rw [ih.2.1]; omega, by rw [ih.2.2.1]; omega, by rw [ih.2.2.2.1]; omega, ?_⟩
    rw [ih.2.2.2.2, ih.2.2.2.1, intMin_add_left, ← intMin_assoc, Int.add_assoc]
theorem naiveSummary_minPref_le_netDelta (f : Nat → BaseGermKind) (t : Nat) :
    ∀ j, j ≤ t → (naiveSummary f t).minPref ≤ (naiveSummary f j).netDelta :=
  fun j hj => Int.le_trans (naiveSummary_minPref_anti f hj) (naiveSummary_minPref_le_netDelta_self f j)

/-- **EXACT EQUIVALENCE OF `O(height)` `slpPrefixSummary` TO LINEAR-SCAN `naiveSummary`!** -/
theorem slpPrefixSummary_spec (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) :
    ∀ g, g < slp.size →
      SummaryEq (metaToSummary (slpGateMeta slp g)) (naiveSummary (slotKind slp g) (slpGateMeta slp g).count) ∧
      (∀ t, t ≤ (slpGateMeta slp g).count →
        SummaryEq (slpPrefixSummary slp g t) (naiveSummary (slotKind slp g) t) ∧
        (slpPrefixSummary slp g t).ops ≤ (slpGateMeta slp g).height + 1) := by
  intro g; induction g using Nat.strongRecOn with
  | ind i ih =>
    intro hi; have hgi := hwf i hi; have hsk := fun r => slotKind_unfold slp hwf i r hi
    cases hgd : slp.getD i (.base .bPos) with
    | base k =>
      have hm : slpGateMeta slp i = baseMeta k := by unfold slpGateMeta; rw [hgd]; rfl
      have hfull : SummaryEq (metaToSummary (slpGateMeta slp i)) (naiveSummary (slotKind slp i) (slpGateMeta slp i).count) := by
        rw [hm]; have hsk0 : slotKind slp i 0 = k := by have := hsk 0; rw [hgd] at this; exact this
        change SummaryEq (metaToSummary (baseMeta k)) (naiveSummary (slotKind slp i) 1)
        unfold metaToSummary SummaryEq; dsimp only [naiveSummary, emptySummary]; rw [hsk0]; cases k <;> decide
      refine ⟨hfull, fun t ht => ?_⟩
      have hcnt : (slpGateMeta slp i).count = 1 := by rw [hm]; rfl
      have hht : (slpGateMeta slp i).height = 0 := by rw [hm]; rfl
      by_cases ht0 : t = 0
      · subst ht0; exact ⟨summaryEq_refl _, by unfold slpPrefixSummary slpPrefixSummaryAux emptySummary; dsimp only; rw [if_pos rfl, hht]; exact Nat.le_refl 1⟩
      · have ht1 : t = 1 := by omega
        subst ht1
        have hev : slpPrefixSummary slp i 1 = metaToSummary (slpGateMeta slp i) := by unfold slpPrefixSummary slpPrefixSummaryAux; simp [hcnt]
        rw [hev, ← hcnt]; exact ⟨hfull, by unfold metaToSummary; dsimp only; rw [hht]; omega⟩
    | disjShiftComp a b δ m =>
      rw [hgd] at hgi; dsimp only at hgi; rcases hgi with ⟨ha, hb, hmEq, _⟩
      have hm : slpGateMeta slp i = combineMeta (slpGateMeta slp a) (slpGateMeta slp b) δ := by unfold slpGateMeta; rw [hgd]; exact hmEq
      have ihA := ih a ha (Nat.lt_trans ha hi); have ihB := ih b hb (Nat.lt_trans hb hi)
      have hskL : ∀ r, r < (slpGateMeta slp a).count → slotKind slp i r = slotKind slp a r := fun r hr => by
        have := hsk r; rw [hgd] at this; dsimp only at this; rw [if_pos hr] at this; exact this
      have hskR : ∀ j, slotKind slp i ((slpGateMeta slp a).count + j) = slotKind slp b j := fun j => by
        have := hsk ((slpGateMeta slp a).count + j); rw [hgd] at this; dsimp only at this
        rw [if_neg (by omega), show (slpGateMeta slp a).count + j - (slpGateMeta slp a).count = j by omega] at this; exact this
      have hfull : SummaryEq (metaToSummary (slpGateMeta slp i)) (naiveSummary (slotKind slp i) (slpGateMeta slp i).count) := by
        rw [hm]; dsimp only [combineMeta]
        have hadd := naiveSummary_add (slotKind slp i) (slpGateMeta slp a).count (slpGateMeta slp b).count
        have hA := summaryEq_trans ihA.1 (summaryEq_symm (naiveSummary_congr (f1 := slotKind slp i) (f2 := slotKind slp a) hskL))
        have hB := summaryEq_trans ihB.1 (summaryEq_symm (naiveSummary_congr (f1 := fun j => slotKind slp i ((slpGateMeta slp a).count + j)) (f2 := slotKind slp b) (fun j _ => hskR j)))
        refine summaryEq_trans ?_ (summaryEq_symm hadd)
        unfold SummaryEq metaToSummary at hA hB ⊢; unfold combineSummary; dsimp only at hA hB ⊢
        rw [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨hfull, fun t ht => ?_⟩
      by_cases ht0 : t = 0
      · subst ht0; exact ⟨summaryEq_refl _, by unfold slpPrefixSummary slpPrefixSummaryAux; rw [if_pos rfl]; dsimp only [emptySummary]; omega⟩
      · by_cases hct : (slpGateMeta slp i).count ≤ t
        · have htEq : t = (slpGateMeta slp i).count := by omega
          subst htEq
          have hev : slpPrefixSummary slp i (slpGateMeta slp i).count = metaToSummary (slpGateMeta slp i) := by
            unfold slpPrefixSummary slpPrefixSummaryAux; rw [if_neg ht0, if_pos (Nat.le_refl _)]
          rw [hev]; exact ⟨hfull, by unfold metaToSummary; dsimp only; omega⟩
        · have hev : slpPrefixSummary slp i t =
              if t ≤ (slpGateMeta slp a).count then let sA := slpPrefixSummary slp a t; ⟨sA.nPos, sA.nPos2, sA.nInv, sA.netDelta, sA.minPref, sA.ops + 1⟩
              else combineSummary (metaToSummary (slpGateMeta slp a)) (slpPrefixSummary slp b (t - (slpGateMeta slp a).count)) 1 := by
            conv => lhs; unfold slpPrefixSummary slpPrefixSummaryAux; rw [if_neg ht0, if_neg hct, hgd]
            dsimp only; unfold slpPrefixSummary
            rw [slpPrefixSummaryAux_eq_of_ge slp hwf i (a + 1) a t (Nat.lt_trans ha hi) ha (Nat.lt_succ_self a),
                slpPrefixSummaryAux_eq_of_ge slp hwf i (b + 1) b (t - (slpGateMeta slp a).count) (Nat.lt_trans hb hi) hb (Nat.lt_succ_self b)]
          rw [hev]; have hH : (slpGateMeta slp i).height = natMax (slpGateMeta slp a).height (slpGateMeta slp b).height + 1 := by rw [hm]; rfl
          by_cases hleA : t ≤ (slpGateMeta slp a).count
          · rw [if_pos hleA]; have hA := ihA.2 t hleA
            have hcL := naiveSummary_congr (f1 := slotKind slp i) (f2 := slotKind slp a) (t := t) (fun r hr => hskL r (by omega))
            have hmax := natMax_le_left (slpGateMeta slp a).height (slpGateMeta slp b).height
            exact ⟨summaryEq_trans hA.1 (summaryEq_symm hcL), by dsimp only; rw [hH]; omega⟩
          · rw [if_neg hleA]
            have hcnt_i : (slpGateMeta slp i).count = (slpGateMeta slp a).count + (slpGateMeta slp b).count := by rw [hm]; rfl
            have hB := ihB.2 (t - (slpGateMeta slp a).count) (by omega)
            have hadd := naiveSummary_add (slotKind slp i) (slpGateMeta slp a).count (t - (slpGateMeta slp a).count)
            rw [← show t = (slpGateMeta slp a).count + (t - (slpGateMeta slp a).count) by omega] at hadd
            have hAeq := summaryEq_trans ihA.1 (summaryEq_symm (naiveSummary_congr (f1 := slotKind slp i) (f2 := slotKind slp a) hskL))
            have hBeq := summaryEq_trans hB.1 (summaryEq_symm (naiveSummary_congr (f1 := fun j => slotKind slp i ((slpGateMeta slp a).count + j)) (f2 := slotKind slp b) (fun j _ => hskR j)))
            have hmax := natMax_le_right (slpGateMeta slp a).height (slpGateMeta slp b).height
            refine ⟨summaryEq_trans ?_ (summaryEq_symm hadd), by unfold combineSummary; dsimp only; rw [hH]; omega⟩
            unfold combineSummary SummaryEq at hAeq hBeq ⊢; dsimp only at hAeq hBeq ⊢
            rw [hAeq.1, hAeq.2.1, hAeq.2.2.1, hAeq.2.2.2.1, hAeq.2.2.2.2, hBeq.1, hBeq.2.1, hBeq.2.2.1, hBeq.2.2.2.1, hBeq.2.2.2.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem slpPrefixSummary_minPref_ge_full (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp)
    (g : Nat) (hg : g < slp.size) (t : Nat) (ht : t ≤ (slpGateMeta slp g).count) :
    (slpGateMeta slp g).minPref ≤ (slpPrefixSummary slp g t).minPref := by
  have hsp := slpPrefixSummary_spec slp hwf g hg
  change (metaToSummary (slpGateMeta slp g)).minPref ≤ _
  rw [(hsp.2 t ht).1.2.2.2.2, hsp.1.2.2.2.2]; exact naiveSummary_minPref_anti (slotKind slp g) ht

/-- **EXACT `O(height)` COMPRESSED `PieceSLP` ORBIT JUMP SOUNDNESS (`pieceSLPOrbitJump_sound`)**. -/
theorem pieceSLPOrbitJump_sound (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp)
    (g : Nat) (hg : g < slp.size) (hpk : (slpGateMeta slp g).packed = true)
    (t d0 : Nat) (ht : t ≤ (slpGateMeta slp g).count)
    (hSafe : (2 : Int) ≤ (d0 : Int) + (slpPrefixSummary slp g t).minPref) :
    let Fstep := DyadHomeo.comp (evalSLPHo slp g) (DyadHomeo.iterPow DyadHomeo.genx 2)
    let ps := slpPrefixSummary slp g t
    Dyad.Eqv ((DyadHomeo.iterPow Fstep t).fwd (germSlotDyad 0 d0)) (germSlotDyad t (Int.toNat ((d0 : Int) + ps.netDelta))) ∧
    ps.ops ≤ (slpGateMeta slp g).height + 1 := by
  dsimp only; have hspec := (slpPrefixSummary_spec slp hwf g hg).2 t ht
  have hSafeNaive : (2 : Int) ≤ (d0 : Int) + (naiveSummary (slotKind slp g) t).minPref := by rw [← hspec.1.2.2.2.2]; exact hSafe
  have hIter : ∀ j, j ≤ t →
      Dyad.Eqv ((DyadHomeo.iterPow (DyadHomeo.comp (evalSLPHo slp g) (DyadHomeo.iterPow DyadHomeo.genx 2)) j).fwd (germSlotDyad 0 d0))
               (germSlotDyad j (Int.toNat ((d0 : Int) + (naiveSummary (slotKind slp g) j).netDelta))) := by
    intro j; induction j with
    | zero => intro _; unfold DyadHomeo.iterPow DyadHomeo.id naiveSummary emptySummary; dsimp only; rw [show Int.toNat ((d0 : Int) + 0) = d0 by omega]; exact Dyad.eqv_refl _
    | succ m ih =>
      intro hm; have hprev := ih (by omega)
      have hmin := naiveSummary_minPref_le_netDelta (slotKind slp g) t m (by omega)
      have hcoe : (Int.toNat ((d0 : Int) + (naiveSummary (slotKind slp g) m).netDelta) : Int) = (d0 : Int) + (naiveSummary (slotKind slp g) m).netDelta := Int.toNat_of_nonneg (by omega)
      have hstep := evalSLPHo_step_germSlot slp hwf g hg hpk m (by omega) (Int.toNat ((d0 : Int) + (naiveSummary (slotKind slp g) m).netDelta)) (by omega)
      have hnextEq : Int.toNat ((Int.toNat ((d0 : Int) + (naiveSummary (slotKind slp g) m).netDelta) : Int) + baseGermDelta (slotKind slp g m)) =
                     Int.toNat ((d0 : Int) + (naiveSummary (slotKind slp g) (m + 1)).netDelta) := by
        rw [hcoe]; dsimp only [naiveSummary]; rw [Int.add_assoc]
      rw [hnextEq] at hstep; exact Dyad.eqv_trans ((DyadHomeo.comp (evalSLPHo slp g) (DyadHomeo.iterPow DyadHomeo.genx 2)).congr hprev) hstep
  have hMain := hIter t (Nat.le_refl t); rw [← hspec.1.2.2.2.1] at hMain; exact ⟨hMain, hspec.2⟩

-- =============================================================================
-- Exact 2×2 Affine Germ Matrix Homomorphism (`GermMat2`)
-- =============================================================================

/-- Exact 2×2 upper-triangular dyadic affine matrix `[[a, b], [0, 1]]` acting as `u ↦ a * u + b`. -/
structure GermMat2 where
  a : Dyad
  b : Dyad
  deriving DecidableEq, Repr

namespace GermMat2
def id : GermMat2 := ⟨Dyad.one, Dyad.zero⟩
def mul (m2 m1 : GermMat2) : GermMat2 := ⟨Dyad.mul m2.a m1.a, Dyad.add (Dyad.mul m2.a m1.b) m2.b⟩
def apply (m : GermMat2) (u : Dyad) : Dyad := Dyad.add (Dyad.mul m.a u) m.b
def Eqv (m1 m2 : GermMat2) : Prop := Dyad.Eqv m1.a m2.a ∧ Dyad.Eqv m1.b m2.b
def ofDelta (Δ : Int) : GermMat2 := ⟨Dyad.scale2 Dyad.one (-Δ), Dyad.sub Dyad.three (Dyad.scale2 Dyad.three (-Δ))⟩
theorem ofDelta_zero : Eqv (ofDelta 0) id :=
  ⟨Dyad.scale2_zero Dyad.one, by unfold ofDelta id Dyad.Eqv Dyad.sub Dyad.scale2 Dyad.three Dyad.zero; decide⟩
theorem ofDelta_apply_eqv (Δ : Int) (u : Dyad) : Dyad.Eqv ((ofDelta Δ).apply u) (germStep Dyad.three (-Δ) u) := by
  unfold apply ofDelta germStep; dsimp only
  have hAlg : ∀ x y z : Dyad, Dyad.Eqv (Dyad.add x (Dyad.sub z y)) (Dyad.sub z (Dyad.sub y x)) := fun x y z => by
    unfold Dyad.Eqv Dyad.add Dyad.sub; dsimp only; rw [show x.exp + (z.exp + y.exp) = z.exp + (y.exp + x.exp) by omega]; congr 1
    rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul,
        show x.num * ((2 ^ z.exp : Int) * (2 ^ y.exp : Int)) = x.num * (2 ^ y.exp : Int) * (2 ^ z.exp : Int) by ac_rfl,
        show z.num * (2 ^ y.exp : Int) * (2 ^ x.exp : Int) = z.num * ((2 ^ y.exp : Int) * (2 ^ x.exp : Int)) by ac_rfl,
        show y.num * (2 ^ z.exp : Int) * (2 ^ x.exp : Int) = y.num * (2 ^ x.exp : Int) * (2 ^ z.exp : Int) by ac_rfl]; omega
  exact Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_one_mul u (-Δ)) (Dyad.eqv_refl _))
    (Dyad.eqv_trans (hAlg _ _ _) (Dyad.sub_congr (Dyad.eqv_refl Dyad.three) (Dyad.eqv_symm (Dyad.scale2_sub Dyad.three u (-Δ)))))

/-- **EXACT 2×2 AFFINE PRODUCT HOMOMORPHISM (`ofDelta_mul_eqv`)**:
    `ofDelta Δ2 * ofDelta Δ1 ≈ ofDelta (Δ1 + Δ2)` — balanced signed blocks (`Δ = 0`) cancel to `id` in `O(1)`! -/
theorem ofDelta_mul_eqv (Δ1 Δ2 : Int) : Eqv (mul (ofDelta Δ2) (ofDelta Δ1)) (ofDelta (Δ1 + Δ2)) := by
  unfold Eqv mul ofDelta; dsimp only; have hneg : -(Δ1 + Δ2) = -Δ1 + -Δ2 := by omega
  constructor
  · rw [hneg]; exact Dyad.eqv_trans (Dyad.scale2_one_mul _ (-Δ2)) (Dyad.scale2_scale2 Dyad.one (-Δ1) (-Δ2))
  · have hL := Dyad.add_congr (Dyad.eqv_trans (Dyad.scale2_one_mul _ (-Δ2))
      (Dyad.eqv_trans (Dyad.scale2_sub Dyad.three _ (-Δ2)) (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2_scale2 Dyad.three (-Δ1) (-Δ2)))))
      (Dyad.eqv_refl (Dyad.sub Dyad.three (Dyad.scale2 Dyad.three (-Δ2))))
    have hAlg : ∀ x y z : Dyad, Dyad.Eqv (Dyad.add (Dyad.sub x y) (Dyad.sub z x)) (Dyad.sub z y) := fun x y z => by
      unfold Dyad.Eqv Dyad.add Dyad.sub; dsimp only
      rw [show (2 ^ (x.exp + y.exp + (z.exp + x.exp)) : Int) = (2 ^ (z.exp + y.exp) : Int) * (2 ^ x.exp : Int) * (2 ^ x.exp : Int) by rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega,
          Int.pow_add 2 z.exp x.exp, Int.pow_add 2 x.exp y.exp, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul,
          show x.num * (2 ^ y.exp : Int) * ((2 ^ z.exp : Int) * (2 ^ x.exp : Int)) * (2 ^ (z.exp + y.exp) : Int) = x.num * (2 ^ z.exp : Int) * ((2 ^ x.exp : Int) * (2 ^ y.exp : Int)) * (2 ^ (z.exp + y.exp) : Int) by ac_rfl,
          show y.num * (2 ^ x.exp : Int) * ((2 ^ z.exp : Int) * (2 ^ x.exp : Int)) * (2 ^ (z.exp + y.exp) : Int) = y.num * (2 ^ z.exp : Int) * ((2 ^ (z.exp + y.exp) : Int) * (2 ^ x.exp : Int) * (2 ^ x.exp : Int)) by ac_rfl,
          show z.num * (2 ^ x.exp : Int) * ((2 ^ x.exp : Int) * (2 ^ y.exp : Int)) * (2 ^ (z.exp + y.exp) : Int) = z.num * (2 ^ y.exp : Int) * ((2 ^ (z.exp + y.exp) : Int) * (2 ^ x.exp : Int) * (2 ^ x.exp : Int)) by ac_rfl]; omega
    rw [hneg]; exact Dyad.eqv_trans hL (hAlg _ _ _)

end GermMat2

-- =============================================================================
-- Concrete Multi-Nonterminal `PieceSLP` Families: `ThueMorse`, `Fib`, `SignedBflw`
-- =============================================================================

/-- Standard Fibonacci sequence: `0, 1, 1, 2, 3, 5, ..., fibNum 45 = 1,134,903,170`. -/
def fibNum : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => fibNum (n + 1) + fibNum n
theorem fibNum_pos : ∀ k, 1 ≤ k → 1 ≤ fibNum k := by
  intro k; induction k using Nat.strongRecOn with
  | ind n ih => intro hn; match n with | 0 => omega | 1 | 2 => decide | m + 3 => have := ih (m + 2) (by omega) (by omega); have := ih (m + 1) (by omega) (by omega); unfold fibNum; omega

/-- Parameterized mutually-recursive 2-nonterminal binary comb `PieceSLP` (`2*k + 2` gates):
    covers `thueMorseSLP`, `signedBflwSLP`, and `homogSLP` uniformly! -/
def mutualBinarySLPAux (kA kB : BaseGermKind) : Nat → Array PieceSLPGate
  | 0 => #[.base kA, .base kB]
  | j + 1 =>
    let prev := mutualBinarySLPAux kA kB j; let mA := slpGateMeta prev (2 * j); let mB := slpGateMeta prev (2 * j + 1); let δ := 2 * mA.count
    (prev.push (.disjShiftComp (2 * j) (2 * j + 1) δ (combineMeta mA mB δ))).push (.disjShiftComp (2 * j + 1) (2 * j) δ (combineMeta mB mA δ))
def thueMorseSLP (k : Nat) : Array PieceSLPGate := mutualBinarySLPAux .bPos .bPos2 k
def signedBflwSLP (k : Nat) : Array PieceSLPGate := mutualBinarySLPAux .bPos .bInv k
def homogSLP (k : Nat) : Array PieceSLPGate := mutualBinarySLPAux .bPos .bPos k
theorem mutualBinarySLPAux_size (kA kB : BaseGermKind) (k : Nat) : (mutualBinarySLPAux kA kB k).size = 2 * k + 2 := by
  induction k with | zero => rfl | succ j ih => unfold mutualBinarySLPAux; dsimp only; rw [Array.size_push, Array.size_push, ih]; omega
theorem mutualBinarySLPAux_prefix (kA kB : BaseGermKind) (j i : Nat) (hi : i < 2 * j + 2) :
    (mutualBinarySLPAux kA kB (j + 1)).getD i (.base .bPos) = (mutualBinarySLPAux kA kB j).getD i (.base .bPos) := by
  conv => lhs; unfold mutualBinarySLPAux
  dsimp only; have hsz := mutualBinarySLPAux_size kA kB j
  rw [array_getD_push, if_pos (by rw [Array.size_push, hsz]; omega), array_getD_push, if_pos (by rw [hsz]; omega)]
theorem mutualBinarySLPAux_topA (kA kB : BaseGermKind) (j : Nat) :
    let prev := mutualBinarySLPAux kA kB j; let mA := slpGateMeta prev (2 * j); let mB := slpGateMeta prev (2 * j + 1); let δ := 2 * mA.count
    (mutualBinarySLPAux kA kB (j + 1)).getD (2 * (j + 1)) (.base .bPos) = .disjShiftComp (2 * j) (2 * j + 1) δ (combineMeta mA mB δ) := by
  dsimp only; conv => lhs; unfold mutualBinarySLPAux
  dsimp only; have hsz := mutualBinarySLPAux_size kA kB j
  rw [array_getD_push, if_pos (by rw [Array.size_push, hsz]; omega), array_getD_push, if_neg (by rw [hsz]; omega), if_pos (by rw [hsz]; omega)]
theorem mutualBinarySLPAux_topB (kA kB : BaseGermKind) (j : Nat) :
    let prev := mutualBinarySLPAux kA kB j; let mA := slpGateMeta prev (2 * j); let mB := slpGateMeta prev (2 * j + 1); let δ := 2 * mA.count
    (mutualBinarySLPAux kA kB (j + 1)).getD (2 * (j + 1) + 1) (.base .bPos) = .disjShiftComp (2 * j + 1) (2 * j) δ (combineMeta mB mA δ) := by
  dsimp only; conv => lhs; unfold mutualBinarySLPAux
  dsimp only; have hsz := mutualBinarySLPAux_size kA kB j
  rw [array_getD_push, if_neg (by rw [Array.size_push, hsz]; omega), if_pos (by rw [Array.size_push, hsz]; omega)]
theorem mutualBinarySLPAux_wf_and_meta (kA kB : BaseGermKind) (k : Nat) :
    let slp := mutualBinarySLPAux kA kB k
    PieceSLPWF slp ∧ (slpGateMeta slp (2 * k)).count = 2 ^ k ∧ (slpGateMeta slp (2 * k + 1)).count = 2 ^ k ∧
    (slpGateMeta slp (2 * k)).height = k ∧ (slpGateMeta slp (2 * k + 1)).height = k ∧
    (slpGateMeta slp (2 * k)).packed = true ∧ (slpGateMeta slp (2 * k + 1)).packed = true ∧
    (slpGateMeta slp (2 * k)).minSupp = 1 ∧ (slpGateMeta slp (2 * k + 1)).minSupp = 1 ∧
    (slpGateMeta slp (2 * k)).maxSupp = 1 + 2 * 2 ^ k ∧ (slpGateMeta slp (2 * k + 1)).maxSupp = 1 + 2 * 2 ^ k := by
  induction k with
  | zero =>
    dsimp only [mutualBinarySLPAux]
    refine ⟨fun i hi => by cases i with | zero => trivial | succ m => cases m with | zero => trivial | succ _ => exact False.elim (by have : (#[PieceSLPGate.base kA, PieceSLPGate.base kB]).size = 2 := rfl; omega),
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    dsimp only at ih ⊢; rcases ih with ⟨hwfJ, hcA, hcB, hhA, hhB, hpA, hpB, hminA, hminB, hmaxA, hmaxB⟩
    have hszJ := mutualBinarySLPAux_size kA kB j; have hszS := mutualBinarySLPAux_size kA kB (j + 1)
    have hTopA := mutualBinarySLPAux_topA kA kB j; have hTopB := mutualBinarySLPAux_topB kA kB j
    have hMP : ∀ idx, idx < 2 * j + 2 → slpGateMeta (mutualBinarySLPAux kA kB (j + 1)) idx = slpGateMeta (mutualBinarySLPAux kA kB j) idx :=
      fun idx hidx => by unfold slpGateMeta; rw [mutualBinarySLPAux_prefix kA kB j idx hidx]
    have hwfS : PieceSLPWF (mutualBinarySLPAux kA kB (j + 1)) := by
      intro i hi; rw [hszS] at hi
      by_cases hiPrev : i < 2 * j + 2
      · rw [mutualBinarySLPAux_prefix kA kB j i hiPrev]; have hgi := hwfJ i (by rw [hszJ]; omega)
        cases hgd : (mutualBinarySLPAux kA kB j).getD i (.base .bPos) with
        | base _ => trivial
        | disjShiftComp a b δ _ => rw [hgd] at hgi; dsimp only at hgi ⊢; rw [hMP a (by omega), hMP b (by omega)]; exact hgi
      · by_cases hiA : i = 2 * (j + 1)
        · subst hiA; rw [hTopA]; dsimp only; rw [hMP (2 * j) (by omega), hMP (2 * j + 1) (by omega)]; exact ⟨by omega, by omega, rfl, by omega⟩
        · have hiB : i = 2 * (j + 1) + 1 := by omega
          subst hiB; rw [hTopB]; dsimp only; rw [hMP (2 * j) (by omega), hMP (2 * j + 1) (by omega)]; exact ⟨by omega, by omega, rfl, by omega⟩
    have hMA : slpGateMeta (mutualBinarySLPAux kA kB (j + 1)) (2 * (j + 1)) = combineMeta (slpGateMeta (mutualBinarySLPAux kA kB j) (2 * j)) (slpGateMeta (mutualBinarySLPAux kA kB j) (2 * j + 1)) (2 * (slpGateMeta (mutualBinarySLPAux kA kB j) (2 * j)).count) := by unfold slpGateMeta; rw [hTopA]; rfl
    have hMB : slpGateMeta (mutualBinarySLPAux kA kB (j + 1)) (2 * (j + 1) + 1) = combineMeta (slpGateMeta (mutualBinarySLPAux kA kB j) (2 * j + 1)) (slpGateMeta (mutualBinarySLPAux kA kB j) (2 * j)) (2 * (slpGateMeta (mutualBinarySLPAux kA kB j) (2 * j)).count) := by unfold slpGateMeta; rw [hTopB]; rfl
    refine ⟨hwfS,
      by rw [hMA]; dsimp only [combineMeta]; rw [hcA, hcB, Nat.pow_succ]; omega,
      by rw [hMB]; dsimp only [combineMeta]; rw [hcA, hcB, Nat.pow_succ]; omega,
      by rw [hMA]; dsimp only [combineMeta, natMax]; rw [hhA, hhB, if_pos (Nat.le_refl j)],
      by rw [hMB]; dsimp only [combineMeta, natMax]; rw [hhA, hhB, if_pos (Nat.le_refl j)],
      by rw [hMA]; dsimp only [combineMeta]; rw [hpA, hpB, hmaxA, hminB, hcA]; simp only [Bool.true_and]; exact natBeq_refl _,
      by rw [hMB]; dsimp only [combineMeta]; rw [hpA, hpB, hmaxB, hminA, hcA]; simp only [Bool.true_and]; exact natBeq_refl _,
      by rw [hMA]; exact hminA, by rw [hMB]; exact hminB,
      by rw [hMA]; dsimp only [combineMeta]; rw [hmaxB, hcA, Nat.pow_succ]; omega,
      by rw [hMB]; dsimp only [combineMeta]; rw [hmaxA, hcA, Nat.pow_succ]; omega⟩

/-- **EXACT PARITY & NET-DELTA CLOSED FORMS FOR `thueMorseSLP k` (`∀ k ≥ 1`)**. -/
theorem thueMorseSLP_counts (k : Nat) (hk : 1 ≤ k) :
    let mA := slpGateMeta (thueMorseSLP k) (2 * k); let mB := slpGateMeta (thueMorseSLP k) (2 * k + 1)
    mA.nPos = 2 ^ (k - 1) ∧ mA.nPos2 = 2 ^ (k - 1) ∧ mA.nInv = 0 ∧ mA.netDelta = 3 * (2 ^ (k - 1) : Int) ∧ mA.minPref = 0 ∧
    mB.nPos = 2 ^ (k - 1) ∧ mB.nPos2 = 2 ^ (k - 1) ∧ mB.nInv = 0 ∧ mB.netDelta = 3 * (2 ^ (k - 1) : Int) ∧ mB.minPref = 0 := by
  induction k with
  | zero => omega
  | succ j ih => cases j with
    | zero => decide
    | succ m =>
      have hih := ih (by omega); dsimp only [thueMorseSLP] at hih ⊢
      have hMA : slpGateMeta (mutualBinarySLPAux .bPos .bPos2 (m + 2)) (2 * (m + 2)) = combineMeta (slpGateMeta (mutualBinarySLPAux .bPos .bPos2 (m + 1)) (2 * (m + 1))) (slpGateMeta (mutualBinarySLPAux .bPos .bPos2 (m + 1)) (2 * (m + 1) + 1)) (2 * (slpGateMeta (mutualBinarySLPAux .bPos .bPos2 (m + 1)) (2 * (m + 1))).count) := by unfold slpGateMeta; rw [mutualBinarySLPAux_topA]; rfl
      have hMB : slpGateMeta (mutualBinarySLPAux .bPos .bPos2 (m + 2)) (2 * (m + 2) + 1) = combineMeta (slpGateMeta (mutualBinarySLPAux .bPos .bPos2 (m + 1)) (2 * (m + 1) + 1)) (slpGateMeta (mutualBinarySLPAux .bPos .bPos2 (m + 1)) (2 * (m + 1))) (2 * (slpGateMeta (mutualBinarySLPAux .bPos .bPos2 (m + 1)) (2 * (m + 1))).count) := by unfold slpGateMeta; rw [mutualBinarySLPAux_topB]; rfl
      rw [hMA, hMB]; dsimp only [combineMeta]; rw [show m + 2 - 1 = m + 1 by omega]; rw [show m + 1 - 1 = m by omega] at hih
      have hpNat : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have hpInt : (2 ^ (m + 1) : Int) = (2 ^ m : Int) + (2 ^ m : Int) := by rw [Int.pow_succ]; omega
      have hposInt := Dyad.pow2_pos_int m
      refine ⟨by rw [hih.1, hih.2.2.2.2.2.1, hpNat], by rw [hih.2.1, hih.2.2.2.2.2.2.1, hpNat], by rw [hih.2.2.1, hih.2.2.2.2.2.2.2.1],
              by rw [hih.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hpInt]; omega, by rw [hih.2.2.2.2.1, hih.2.2.2.1, hih.2.2.2.2.2.2.2.2.2]; unfold intMin; rw [if_pos (by omega)],
              by rw [hih.1, hih.2.2.2.2.2.1, hpNat], by rw [hih.2.1, hih.2.2.2.2.2.2.1, hpNat], by rw [hih.2.2.1, hih.2.2.2.2.2.2.2.1],
              by rw [hih.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hpInt]; omega, by rw [hih.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2.2.2]; unfold intMin; rw [if_pos (by omega)]⟩

/-- **EXACT BALANCED CANCELLATION FOR `signedBflwSLP k` (`∀ k ≥ 1`)**. -/
theorem signedBflwSLP_balanced (k : Nat) (hk : 1 ≤ k) :
    let mS := slpGateMeta (signedBflwSLP k) (2 * k); let mSb := slpGateMeta (signedBflwSLP k) (2 * k + 1)
    mS.nPos = 2 ^ (k - 1) ∧ mS.nPos2 = 0 ∧ mS.nInv = 2 ^ (k - 1) ∧ mS.netDelta = 0 ∧ (-1 : Int) ≤ mS.minPref ∧
    mSb.nPos = 2 ^ (k - 1) ∧ mSb.nPos2 = 0 ∧ mSb.nInv = 2 ^ (k - 1) ∧ mSb.netDelta = 0 ∧ (-1 : Int) ≤ mSb.minPref := by
  induction k with
  | zero => omega
  | succ j ih => cases j with
    | zero => decide
    | succ m =>
      have hih := ih (by omega); dsimp only [signedBflwSLP] at hih ⊢
      have hMS : slpGateMeta (mutualBinarySLPAux .bPos .bInv (m + 2)) (2 * (m + 2)) = combineMeta (slpGateMeta (mutualBinarySLPAux .bPos .bInv (m + 1)) (2 * (m + 1))) (slpGateMeta (mutualBinarySLPAux .bPos .bInv (m + 1)) (2 * (m + 1) + 1)) (2 * (slpGateMeta (mutualBinarySLPAux .bPos .bInv (m + 1)) (2 * (m + 1))).count) := by unfold slpGateMeta; rw [mutualBinarySLPAux_topA]; rfl
      have hMSb : slpGateMeta (mutualBinarySLPAux .bPos .bInv (m + 2)) (2 * (m + 2) + 1) = combineMeta (slpGateMeta (mutualBinarySLPAux .bPos .bInv (m + 1)) (2 * (m + 1) + 1)) (slpGateMeta (mutualBinarySLPAux .bPos .bInv (m + 1)) (2 * (m + 1))) (2 * (slpGateMeta (mutualBinarySLPAux .bPos .bInv (m + 1)) (2 * (m + 1))).count) := by unfold slpGateMeta; rw [mutualBinarySLPAux_topB]; rfl
      rw [hMS, hMSb]; dsimp only [combineMeta]; rw [show m + 2 - 1 = m + 1 by omega]; rw [show m + 1 - 1 = m by omega] at hih
      have hpNat : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      refine ⟨by rw [hih.1, hih.2.2.2.2.2.1, hpNat], by rw [hih.2.1, hih.2.2.2.2.2.2.1], by rw [hih.2.2.1, hih.2.2.2.2.2.2.2.1, hpNat],
              by rw [hih.2.2.2.1, hih.2.2.2.2.2.2.2.2.1]; decide, by rw [hih.2.2.2.1, le_intMin_iff]; exact ⟨hih.2.2.2.2.1, by have := hih.2.2.2.2.2.2.2.2.2; omega⟩,
              by rw [hih.1, hih.2.2.2.2.2.1, hpNat], by rw [hih.2.1, hih.2.2.2.2.2.2.1], by rw [hih.2.2.1, hih.2.2.2.2.2.2.2.1, hpNat],
              by rw [hih.2.2.2.1, hih.2.2.2.2.2.2.2.2.1]; decide, by rw [hih.2.2.2.2.2.2.2.2.1, le_intMin_iff]; exact ⟨hih.2.2.2.2.2.2.2.2.2, by have := hih.2.2.2.2.1; omega⟩⟩

/-- **Aperiodic Fibonacci `PieceSLP` (`fibSLPAux m`, `m + 2` gates)**. -/
def fibSLPAux : Nat → Array PieceSLPGate
  | 0 => #[.base .bPos, .base .bPos2]
  | j + 1 => let prev := fibSLPAux j; let m1 := slpGateMeta prev (j + 1); let m0 := slpGateMeta prev j; let δ := 2 * m1.count
             prev.push (.disjShiftComp (j + 1) j δ (combineMeta m1 m0 δ))
def fibSLP (k : Nat) : Array PieceSLPGate := fibSLPAux (k - 2)
theorem fibSLPAux_size (m : Nat) : (fibSLPAux m).size = m + 2 := by
  induction m with | zero => rfl | succ j ih => unfold fibSLPAux; dsimp only; rw [Array.size_push, ih]
theorem fibSLPAux_prefix (j i : Nat) (hi : i < j + 2) :
    (fibSLPAux (j + 1)).getD i (.base .bPos) = (fibSLPAux j).getD i (.base .bPos) := by
  conv => lhs; unfold fibSLPAux
  dsimp only; rw [array_getD_push, if_pos (by rw [fibSLPAux_size]; omega)]
theorem fibSLPAux_top (j : Nat) :
    let prev := fibSLPAux j; let m1 := slpGateMeta prev (j + 1); let m0 := slpGateMeta prev j; let δ := 2 * m1.count
    (fibSLPAux (j + 1)).getD (j + 2) (.base .bPos) = .disjShiftComp (j + 1) j δ (combineMeta m1 m0 δ) := by
  dsimp only; conv => lhs; unfold fibSLPAux
  dsimp only; rw [array_getD_push, fibSLPAux_size, if_neg (by omega), if_pos rfl]
theorem fibSLPAux_wf_and_meta (m : Nat) :
    let slp := fibSLPAux m
    PieceSLPWF slp ∧
    (∀ idx, idx < m + 2 →
      let mt := slpGateMeta slp idx
      mt.count = fibNum (idx + 1) ∧ mt.height = (if idx ≤ 1 then 0 else idx - 1) ∧ mt.packed = true ∧
      mt.minSupp = 1 ∧ mt.maxSupp = 1 + 2 * fibNum (idx + 1) ∧ mt.nInv = 0 ∧ mt.minPref = 0 ∧
      (2 ≤ idx → mt.nPos = fibNum (idx - 1) ∧ mt.nPos2 = fibNum idx ∧ mt.netDelta = (fibNum (idx + 2) : Int))) := by
  induction m with
  | zero =>
    dsimp only [fibSLPAux]
    refine ⟨fun i hi => by cases i with | zero => trivial | succ n => cases n with | zero => trivial | succ _ => exact False.elim (by have : (#[PieceSLPGate.base .bPos, PieceSLPGate.base .bPos2]).size = 2 := rfl; omega),
            fun idx hidx => by cases idx with | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => False.elim (by omega)⟩ | succ n => cases n with | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => False.elim (by omega)⟩ | succ _ => exact False.elim (by omega)⟩
  | succ j ih =>
    dsimp only at ih ⊢; rcases ih with ⟨hwfJ, hallJ⟩
    have hszJ := fibSLPAux_size j; have hszS := fibSLPAux_size (j + 1); have hTop := fibSLPAux_top j
    have hMP : ∀ idx, idx < j + 2 → slpGateMeta (fibSLPAux (j + 1)) idx = slpGateMeta (fibSLPAux j) idx :=
      fun idx hidx => by unfold slpGateMeta; rw [fibSLPAux_prefix j idx hidx]
    have h1 := hallJ (j + 1) (by omega); have h0 := hallJ j (by omega)
    have hwfS : PieceSLPWF (fibSLPAux (j + 1)) := by
      intro i hi; rw [hszS] at hi
      by_cases hiPrev : i < j + 2
      · rw [fibSLPAux_prefix j i hiPrev]; have hgi := hwfJ i (by rw [hszJ]; exact hiPrev)
        cases hgd : (fibSLPAux j).getD i (.base .bPos) with
        | base _ => trivial
        | disjShiftComp a b δ _ => rw [hgd] at hgi; dsimp only at hgi ⊢; rw [hMP a (Nat.lt_trans hgi.1 hiPrev), hMP b (Nat.lt_trans hgi.2.1 hiPrev)]; exact hgi
      · have hiTop : i = j + 2 := by clear h1 h0 hwfJ hallJ hMP hTop hszJ hszS; omega
        subst hiTop; rw [hTop]; dsimp only
        rw [hMP (j + 1) (Nat.lt_succ_self _), hMP j (Nat.lt_succ_of_lt (Nat.lt_succ_self _))]
        exact ⟨Nat.lt_succ_self _, Nat.lt_succ_of_lt (Nat.lt_succ_self _), rfl, by rw [h1.2.2.2.2.1, h0.2.2.2.1, h1.1]; exact Nat.le_refl _⟩
    refine ⟨hwfS, fun idx hidx => ?_⟩
    by_cases hPrev : idx < j + 2
    · rw [hMP idx hPrev]; exact hallJ idx hPrev
    · have hEq : idx = j + 2 := by clear h1 h0 hwfJ hallJ hMP hTop hszJ hszS hwfS; omega
      subst hEq
      have hMT : slpGateMeta (fibSLPAux (j + 1)) (j + 2) = combineMeta (slpGateMeta (fibSLPAux j) (j + 1)) (slpGateMeta (fibSLPAux j) j) (2 * (slpGateMeta (fibSLPAux j) (j + 1)).count) := by unfold slpGateMeta; rw [hTop]; rfl
      rw [hMT]; dsimp only [combineMeta]; have hfib : fibNum (j + 3) = fibNum (j + 2) + fibNum (j + 1) := rfl
      have hnet1 : (0 : Int) ≤ (slpGateMeta (fibSLPAux j) (j + 1)).netDelta := by
        have hnd := (pieceSLP_meta_and_support (fibSLPAux j) hwfJ (j + 1) (by rw [hszJ]; exact Nat.lt_succ_self _)).2.2.2.2.2.1
        have hni := h1.2.2.2.2.2.1; clear h1 h0 hwfJ hallJ hMP hTop hMT hfib hwfS hszJ hszS; omega
      refine ⟨by rw [h1.1, h0.1, hfib], ?_,
              by rw [h1.2.2.1, h0.2.2.1, h1.2.2.2.2.1, h0.2.2.2.1, h1.1]; simp only [Bool.true_and]; exact natBeq_refl _,
              h1.2.2.2.1, by rw [h0.2.2.2.2.1, h1.1, show j + 1 + 1 = j + 2 from rfl, hfib]; clear h1 h0 hwfJ hallJ hMP hTop hMT hfib hwfS hnet1 hszJ hszS; omega,
              by rw [h1.2.2.2.2.2.1, h0.2.2.2.2.2.1], by rw [h1.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.1]; unfold intMin; rw [if_pos (by clear h1 h0 hwfJ hallJ hMP hTop hMT hfib hwfS hszJ hszS; omega)], ?_⟩
      · rw [h1.2.1, h0.2.1]; clear h1 h0 hwfJ hallJ hMP hTop hMT hfib hwfS hnet1 hszJ hszS; cases j with
        | zero => decide
        | succ m' => cases m' with | zero => decide | succ m'' => rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; dsimp only [natMax]; rw [if_neg (by omega)]; omega
      · intro _; cases j with
        | zero => have hv1 : slpGateMeta (fibSLPAux 0) 1 = baseMeta .bPos2 := rfl; have hv0 : slpGateMeta (fibSLPAux 0) 0 = baseMeta .bPos := rfl; rw [hv1, hv0]; decide
        | succ m' => cases m' with
          | zero =>
            have h2 := h1.2.2.2.2.2.2.2 (by decide)
            have hv1 : slpGateMeta (fibSLPAux 1) 1 = baseMeta .bPos2 := by unfold slpGateMeta; rw [fibSLPAux_prefix 0 1 (by decide)]; rfl
            rw [h2.1, h2.2.1, h2.2.2, hv1]; decide
          | succ m'' =>
            have ha := h1.2.2.2.2.2.2.2 (Nat.le_add_left 2 _)
            have hb := h0.2.2.2.2.2.2.2 (Nat.le_add_left 2 _)
            exact ⟨by rw [ha.1, hb.1]; rfl, by rw [ha.2.1, hb.2.1]; rfl, by rw [ha.2.2, hb.2.2]; exact (Int.natCast_add (fibNum (m'' + 5)) (fibNum (m'' + 4))).symm⟩

/-- **HEADLINE THEOREM 2 (`theorem_pieceSLP_signed_and_tm_orbit_jump_exact`)**:
    100% choice-free machine-verified exact `O(k)` compressed orbit jumping + `2×2` affine product
    cancellation across General `PieceSLP`, `SignedBflw`, `ThueMorse`, & `Fib`! -/
theorem theorem_pieceSLP_signed_and_tm_orbit_jump_exact :
    (∀ (slp : Array PieceSLPGate), PieceSLPWF slp →
      ∀ g, g < slp.size → (slpGateMeta slp g).packed = true →
      ∀ t d0 : Nat, t ≤ (slpGateMeta slp g).count → (2 : Int) ≤ (d0 : Int) + (slpPrefixSummary slp g t).minPref →
        let Fstep := DyadHomeo.comp (evalSLPHo slp g) (DyadHomeo.iterPow DyadHomeo.genx 2)
        let ps := slpPrefixSummary slp g t
        Dyad.Eqv ((DyadHomeo.iterPow Fstep t).fwd (germSlotDyad 0 d0)) (germSlotDyad t (Int.toNat ((d0 : Int) + ps.netDelta))) ∧
        ps.ops ≤ (slpGateMeta slp g).height + 1) ∧
    ((∀ Δ1 Δ2 : Int, GermMat2.Eqv (GermMat2.mul (GermMat2.ofDelta Δ2) (GermMat2.ofDelta Δ1)) (GermMat2.ofDelta (Δ1 + Δ2))) ∧
     GermMat2.Eqv (GermMat2.ofDelta 0) GermMat2.id) ∧
    (∀ k : Nat, 1 ≤ k →
      let slp := signedBflwSLP k; let gS := 2 * k; let mS := slpGateMeta slp gS
      let Fstep := DyadHomeo.comp (evalSLPHo slp gS) (DyadHomeo.iterPow DyadHomeo.genx 2)
      PieceSLPWF slp ∧ mS.count = 2 ^ k ∧ mS.nPos = 2 ^ (k - 1) ∧ mS.nInv = 2 ^ (k - 1) ∧
      mS.netDelta = 0 ∧ GermMat2.Eqv (GermMat2.ofDelta mS.netDelta) GermMat2.id ∧
      (∀ d0 : Nat, 3 ≤ d0 → Dyad.Eqv ((DyadHomeo.iterPow Fstep (2 ^ k)).fwd (germSlotDyad 0 d0)) (germSlotDyad (2 ^ k) d0)) ∧
      (∀ t d0 : Nat, t ≤ 2 ^ k → 3 ≤ d0 →
        let ps := slpPrefixSummary slp gS t
        Dyad.Eqv ((DyadHomeo.iterPow Fstep t).fwd (germSlotDyad 0 d0)) (germSlotDyad t (Int.toNat ((d0 : Int) + ps.netDelta))) ∧ ps.ops ≤ k + 1)) ∧
    (∀ k : Nat, 1 ≤ k →
      let slp := thueMorseSLP k; let gA := 2 * k; let mA := slpGateMeta slp gA
      let Fstep := DyadHomeo.comp (evalSLPHo slp gA) (DyadHomeo.iterPow DyadHomeo.genx 2)
      PieceSLPWF slp ∧ mA.count = 2 ^ k ∧ mA.nPos = 2 ^ (k - 1) ∧ mA.nPos2 = 2 ^ (k - 1) ∧ mA.netDelta = 3 * (2 ^ (k - 1) : Int) ∧
      (∀ t d0 : Nat, t ≤ 2 ^ k → 2 ≤ d0 →
        let ps := slpPrefixSummary slp gA t
        Dyad.Eqv ((DyadHomeo.iterPow Fstep t).fwd (germSlotDyad 0 d0)) (germSlotDyad t (Int.toNat ((d0 : Int) + ps.netDelta))) ∧ ps.ops ≤ k + 1)) ∧
    (∀ k : Nat, 3 ≤ k →
      let slp := fibSLP k; let gF := k - 1; let mF := slpGateMeta slp gF
      let Fstep := DyadHomeo.comp (evalSLPHo slp gF) (DyadHomeo.iterPow DyadHomeo.genx 2)
      PieceSLPWF slp ∧ mF.count = fibNum k ∧ mF.nPos = fibNum (k - 2) ∧ mF.nPos2 = fibNum (k - 1) ∧ mF.netDelta = (fibNum (k + 1) : Int) ∧
      (∀ t d0 : Nat, t ≤ fibNum k → 2 ≤ d0 →
        let ps := slpPrefixSummary slp gF t
        Dyad.Eqv ((DyadHomeo.iterPow Fstep t).fwd (germSlotDyad 0 d0)) (germSlotDyad t (Int.toNat ((d0 : Int) + ps.netDelta))) ∧ ps.ops ≤ k)) := by
  refine ⟨pieceSLPOrbitJump_sound, ⟨GermMat2.ofDelta_mul_eqv, GermMat2.ofDelta_zero⟩, ?_, ?_, ?_⟩
  · intro k hk; dsimp only [signedBflwSLP]
    have hmb := mutualBinarySLPAux_wf_and_meta .bPos .bInv k; have hbal := signedBflwSLP_balanced k hk; dsimp only [signedBflwSLP] at hbal
    have hgS : 2 * k < (mutualBinarySLPAux .bPos .bInv k).size := by rw [mutualBinarySLPAux_size]; omega
    have hminAll : ∀ t, t ≤ 2 ^ k → (-1 : Int) ≤ (slpPrefixSummary (mutualBinarySLPAux .bPos .bInv k) (2 * k) t).minPref :=
      fun t ht => Int.le_trans hbal.2.2.2.2.1 (slpPrefixSummary_minPref_ge_full _ hmb.1 (2 * k) hgS t (by rw [hmb.2.1]; exact ht))
    refine ⟨hmb.1, hmb.2.1, hbal.1, hbal.2.2.1, hbal.2.2.2.1, by rw [hbal.2.2.2.1]; exact GermMat2.ofDelta_zero, ?_, ?_⟩
    · intro d0 hd0
      have hfull := pieceSLPOrbitJump_sound _ hmb.1 (2 * k) hgS hmb.2.2.2.2.2.1 (2 ^ k) d0 (by rw [hmb.2.1]; exact Nat.le_refl _) (by have := hminAll (2 ^ k) (Nat.le_refl _); omega)
      have hps : slpPrefixSummary (mutualBinarySLPAux .bPos .bInv k) (2 * k) (2 ^ k) = metaToSummary (slpGateMeta (mutualBinarySLPAux .bPos .bInv k) (2 * k)) := by
        unfold slpPrefixSummary slpPrefixSummaryAux; rw [if_neg (by have := Nat.two_pow_pos k; omega), if_pos (by rw [hmb.2.1]; exact Nat.le_refl _)]
      rw [hps] at hfull; dsimp only [metaToSummary] at hfull; rw [hbal.2.2.2.1, show Int.toNat ((d0 : Int) + 0) = d0 by omega] at hfull; exact hfull.1
    · intro t d0 ht hd0
      have hres := pieceSLPOrbitJump_sound _ hmb.1 (2 * k) hgS hmb.2.2.2.2.2.1 t d0 (by rw [hmb.2.1]; exact ht) (by have := hminAll t ht; omega)
      rw [hmb.2.2.2.1] at hres; exact hres
  · intro k hk; dsimp only [thueMorseSLP]
    have hmb := mutualBinarySLPAux_wf_and_meta .bPos .bPos2 k; have htm := thueMorseSLP_counts k hk; dsimp only [thueMorseSLP] at htm
    have hgA : 2 * k < (mutualBinarySLPAux .bPos .bPos2 k).size := by rw [mutualBinarySLPAux_size]; omega
    have hminAll : ∀ t, t ≤ 2 ^ k → (0 : Int) ≤ (slpPrefixSummary (mutualBinarySLPAux .bPos .bPos2 k) (2 * k) t).minPref :=
      fun t ht => by have := slpPrefixSummary_minPref_ge_full _ hmb.1 (2 * k) hgA t (by rw [hmb.2.1]; exact ht); rw [htm.2.2.2.2.1] at this; exact this
    refine ⟨hmb.1, hmb.2.1, htm.1, htm.2.1, htm.2.2.2.1, fun t d0 ht hd0 => ?_⟩
    have hres := pieceSLPOrbitJump_sound _ hmb.1 (2 * k) hgA hmb.2.2.2.2.2.1 t d0 (by rw [hmb.2.1]; exact ht) (by have := hminAll t ht; omega)
    rw [hmb.2.2.2.1] at hres; exact hres
  · intro k hk; dsimp only [fibSLP]
    have hsub1 : k - 1 + 1 = k := by omega
    have hsub2 : k - 1 - 1 = k - 2 := by omega
    have hsub3 : k - 1 + 2 = k + 1 := by omega
    have hfm := fibSLPAux_wf_and_meta (k - 2); have hgF : k - 1 < (fibSLPAux (k - 2)).size := by rw [fibSLPAux_size]; omega
    have hinfo := hfm.2 (k - 1) (by clear hfm hgF; omega); rw [hsub1] at hinfo
    have hcnt : (slpGateMeta (fibSLPAux (k - 2)) (k - 1)).count = fibNum k := hinfo.1
    have hht : (slpGateMeta (fibSLPAux (k - 2)) (k - 1)).height = k - 2 := by
      have hh := hinfo.2.1; have hnot1 : ¬ k - 1 ≤ 1 := by clear hinfo hfm hh; omega
      rw [if_neg hnot1, hsub2] at hh; exact hh
    have hpk := hinfo.2.2.1; have hmin0 := hinfo.2.2.2.2.2.2.1
    have hcnts := hinfo.2.2.2.2.2.2.2 (by clear hinfo hfm; omega); rw [hsub2, hsub3] at hcnts; clear hinfo
    have hminAll : ∀ t, t ≤ fibNum k → (0 : Int) ≤ (slpPrefixSummary (fibSLPAux (k - 2)) (k - 1) t).minPref :=
      fun t ht => by have := slpPrefixSummary_minPref_ge_full _ hfm.1 (k - 1) hgF t (by rw [hcnt]; exact ht); rw [hmin0] at this; exact this
    refine ⟨hfm.1, hcnt, hcnts.1, hcnts.2.1, hcnts.2.2, fun t d0 ht hd0 => ?_⟩
    have hres := pieceSLPOrbitJump_sound _ hfm.1 (k - 1) hgF hpk t d0 (by rw [hcnt]; exact ht) (by have := hminAll t ht; omega)
    exact ⟨hres.1, by rw [hht] at hres; omega⟩

-- =============================================================================
-- SECTION 4: CONCRETE THOMPSON-`F` WIRE DAGS (`thueMorseCombDAG`, `fibCombDAG`,
--            `signedBflwCombDAG`, `homogCombDAG`), FLAT `RangeTable` (`Ω(2^k)` / `Ω(Fib(k))`),
--            HIGHWAY #4 FAILURE (`isSingleComb = false`), HIGHWAY #5 (`PieceSLP`) SOLVER,
--            & HEADLINE THEOREM 3 (`theorem_highway5_exponentially_beats_highway4_on_thueMorse_and_fib`)
-- =============================================================================

/-- Exact affine dyadic piece `(lo, hi]` with `x ↦ 2^slope * x + offset`. -/
structure MergedBitPiece where
  lo     : Dyad
  hi     : Option Dyad
  slope  : Int
  offset : Dyad
  deriving DecidableEq, Repr
theorem dyad_sub_add_cancel_right (a b c : Dyad) :
    Dyad.Eqv (Dyad.sub (Dyad.add a c) (Dyad.add b c)) (Dyad.sub a b) :=
  Dyad.eqv_trans
    (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.add_comm b c))
      (Dyad.eqv_symm (Dyad.sub_sub_eq_sub_add (Dyad.add a c) c b)))
    (Dyad.sub_congr (Dyad.sub_add_cancel a c) (Dyad.eqv_refl b))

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
  unfold InDom; have h1 := Dyad.lt_congr (Dyad.eqv_refl pc.lo) h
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
    (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_congr pc.slope h) (Dyad.eqv_refl _)) (Dyad.eqv_symm (pc.apply_eqv_std y)))
def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop :=
  ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)
def pullbackPt (pc : MergedBitPiece) (y : Dyad) : Dyad :=
  Dyad.scale2Align (Dyad.subAlign y pc.offset) (-pc.slope)
theorem pullbackPt_eqv (pc : MergedBitPiece) (y : Dyad) :
    Dyad.Eqv (pc.pullbackPt y) (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) :=
  Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_congr _ (Dyad.subAlign_eqv_sub _ _))
theorem lt_apply_iff_pullback_lt (pc : MergedBitPiece) (y x : Dyad) :
    Dyad.Lt y (pc.apply x) ↔ Dyad.Lt (pc.pullbackPt y) x := by
  rw [Dyad.lt_congr (Dyad.eqv_refl y) (pc.apply_eqv_std x), Dyad.add_lt_iff_lt_sub,
      ← Dyad.scale2_lt_iff (-pc.slope) (a := Dyad.sub y pc.offset) (b := Dyad.scale2 x pc.slope)]
  exact Dyad.lt_congr (Dyad.eqv_symm (pc.pullbackPt_eqv y)) (Dyad.scale2_scale2_neg x pc.slope)
theorem apply_le_iff_le_pullback (pc : MergedBitPiece) (x y : Dyad) :
    Dyad.Le (pc.apply x) y ↔ Dyad.Le x (pc.pullbackPt y) := by
  rw [Dyad.le_congr (pc.apply_eqv_std x) (Dyad.eqv_refl y), Dyad.add_le_iff_le_sub,
      ← Dyad.scale2_le_iff (-pc.slope) (a := Dyad.scale2 x pc.slope) (b := Dyad.sub y pc.offset)]
  exact Dyad.le_congr (Dyad.scale2_scale2_neg x pc.slope) (Dyad.eqv_symm (pc.pullbackPt_eqv y))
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
  unfold comp InDom; dsimp only; rw [Dyad.lt_maxD_iff, ← lt_apply_iff_pullback_lt]
  cases p1.hi <;> cases p2.hi
  · exact ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨⟨a, trivial⟩, b, trivial⟩, fun ⟨⟨a, _⟩, b, _⟩ => ⟨⟨a, b⟩, trivial⟩⟩
  · simp only [apply_le_iff_le_pullback, and_true]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  · simp only [and_true]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  · simp only [Dyad.le_minD_iff, apply_le_iff_le_pullback]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
theorem comp_apply_eqv (p1 p2 : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv ((comp p1 p2).apply x) (p2.apply (p1.apply x)) := by
  have hL : Dyad.Eqv ((comp p1 p2).apply x)
      (Dyad.add (Dyad.scale2 x (p1.slope + p2.slope)) (Dyad.add (Dyad.scale2 p1.offset p2.slope) p2.offset)) :=
    Dyad.eqv_trans ((comp p1 p2).apply_eqv_std x) (Dyad.add_congr (Dyad.eqv_refl _)
      (Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.eqv_refl _))))
  have hR : Dyad.Eqv (p2.apply (p1.apply x))
      (Dyad.add (Dyad.add (Dyad.scale2 (Dyad.scale2 x p1.slope) p2.slope) (Dyad.scale2 p1.offset p2.slope)) p2.offset) :=
    Dyad.eqv_trans (p2.apply_eqv_std _) (Dyad.add_congr
      (Dyad.eqv_trans (Dyad.scale2_congr p2.slope (p1.apply_eqv_std x)) (Dyad.scale2_add _ _ p2.slope)) (Dyad.eqv_refl _))
  exact Dyad.eqv_trans hL (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _))
    (Dyad.eqv_trans (Dyad.add_congr (Dyad.add_congr (Dyad.eqv_symm (Dyad.scale2_scale2 x p1.slope p2.slope))
      (Dyad.eqv_refl _)) (Dyad.eqv_refl _)) (Dyad.eqv_symm hR)))
theorem comp_sound {p1 p2 : MergedBitPiece} {h1 h2 : DyadHomeo}
    (hs1 : p1.Sound h1) (hs2 : p2.Sound h2) : (comp p1 p2).Sound (DyadHomeo.comp h1 h2) := by
  intro x hx; have ⟨hx1, hx2⟩ := (comp_inDom_iff p1 p2 x).mp hx; have he1 := hs1 x hx1
  exact Dyad.eqv_trans (hs2 (h1.fwd x) ((p2.inDom_congr (Dyad.eqv_symm he1)).mp hx2))
    (Dyad.eqv_trans (p2.apply_congr he1) (Dyad.eqv_symm (comp_apply_eqv p1 p2 x)))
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
  Dyad.eqv_trans (DyadHomeo.genx_of_le_one hle) (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxLow.apply_eqv_std x)
    (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.eqv_symm (Dyad.dbl_eqv_scale2_pos1 x)))))
theorem pieceGenxHigh_sound : pieceGenxHigh.Sound DyadHomeo.genx := fun x ⟨hgt, _⟩ =>
  Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hgt) (Dyad.eqv_trans (Dyad.addOne_eqv_add_one x)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxHigh.apply_eqv_std x) (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl Dyad.one)))))
theorem pieceGenXLow_sound : pieceGenXLow.Sound DyadHomeo.genX := fun x ⟨_, hle⟩ =>
  Dyad.eqv_trans (DyadHomeo.genX_of_le_two hle) (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXLow.apply_eqv_std x)
    (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.eqv_symm (Dyad.half_eqv_scale2_neg1 x)))))
theorem pieceGenXHigh_sound : pieceGenXHigh.Sound DyadHomeo.genX := by
  intro x ⟨hgt, _⟩
  have h2 : Dyad.Eqv (Dyad.subOne x) (Dyad.add x ⟨-1, 0⟩) := by
    unfold Dyad.Eqv Dyad.subOne Dyad.add; dsimp only
    simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.neg_mul, Int.one_mul]
    rw [show x.num + -(2 ^ x.exp : Int) = x.num - (2 ^ x.exp : Int) by omega]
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
    dsimp only [Option.map]; have hsu : Dyad.Le (Dyad.subOne x) u := by have := hsub.2; rw [hhi] at this; exact this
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
      (Dyad.add (Dyad.scale2 x pc.slope) (Dyad.add (Dyad.sub Dyad.one (Dyad.scale2 Dyad.one pc.slope)) pc.offset)) :=
    Dyad.eqv_trans ((liftPiece pc).apply_eqv_std x) (Dyad.add_congr (Dyad.eqv_refl _)
      (Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr
        (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _) (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2Align_eqv_scale2 _ _))) (Dyad.eqv_refl _))))
  have hAlg : ∀ a b c d : Dyad,
      Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub a b) c) d) (Dyad.add a (Dyad.add (Dyad.sub d b) c)) := by
    intro a b c d
    have h1 : Dyad.Eqv (Dyad.add (Dyad.sub a b) d) (Dyad.add a (Dyad.sub d b)) := by
      unfold Dyad.Eqv Dyad.add Dyad.sub; dsimp only
      rw [show a.exp + b.exp + d.exp = a.exp + (d.exp + b.exp) by omega]; congr 1
      rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul]
      have t1 : a.num * (2 ^ b.exp : Int) * (2 ^ d.exp : Int) = a.num * ((2 ^ d.exp : Int) * (2 ^ b.exp : Int)) := by ac_rfl
      have t2 : b.num * (2 ^ a.exp : Int) * (2 ^ d.exp : Int) = b.num * (2 ^ d.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
      have t3 : d.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = d.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
      rw [t1, t2, t3]; omega
    exact Dyad.eqv_trans (Dyad.eqv_trans (Dyad.add_assoc (Dyad.sub a b) c d)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm c d))
        (Dyad.eqv_symm (Dyad.add_assoc (Dyad.sub a b) d c))))
      (Dyad.eqv_trans (Dyad.add_congr h1 (Dyad.eqv_refl c)) (Dyad.add_assoc a _ c))
  exact Dyad.eqv_trans hL (Dyad.eqv_trans hL2 (Dyad.eqv_trans (hAlg _ _ _ _) (Dyad.eqv_symm hR)))
theorem apply_sub_eqv (pc : MergedBitPiece) (a b : Dyad) :
    Dyad.Eqv (Dyad.sub (pc.apply b) (pc.apply a)) (Dyad.scale2 (Dyad.sub b a) pc.slope) :=
  Dyad.eqv_trans (Dyad.sub_congr (pc.apply_eqv_std b) (pc.apply_eqv_std a))
    (Dyad.eqv_trans (dyad_sub_add_cancel_right _ _ _) (Dyad.eqv_symm (Dyad.scale2_sub b a pc.slope)))

end MergedBitPiece

-- =============================================================================
-- Raw Thompson-`F` Wire DAG (`DAGGate`), Flat `RangeTable` (`evalFlatDAG`),
-- Constructive Pigeonhole, & Unified Non-Collinearity for ALL Packed `PieceSLP`s
-- =============================================================================

inductive DAGGate where
  | id | genx | genX | lift (u : Nat) | cat (u v : Nat)
  deriving DecidableEq, Repr
def DAGWF (dag : List DAGGate) : Prop :=
  ∀ i, i < dag.length →
    match dag.getD i .id with
    | .id | .genx | .genX => True
    | .lift u => u < i
    | .cat u v => u < i ∧ v < i
def evalDAGAux (dag : List DAGGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, v =>
    match dag.getD v .id with
    | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX
    | .lift u => DyadHomeo.lift (evalDAGAux dag fuel u)
    | .cat u w => DyadHomeo.comp (evalDAGAux dag fuel u) (evalDAGAux dag fuel w)
def evalDAG (dag : List DAGGate) (v : Nat) : DyadHomeo := evalDAGAux dag (v + 1) v
theorem evalDAGAux_eq_of_ge (dag : List DAGGate) (hwf : DAGWF dag) :
    ∀ fuel1 fuel2 v, v < dag.length → v < fuel1 → v < fuel2 →
      evalDAGAux dag fuel1 v = evalDAGAux dag fuel2 v := by
  intro fuel1; induction fuel1 with
  | zero => intro _ v _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ f1 ih =>
    intro fuel2 v hv h1 h2; cases fuel2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ f2 =>
      unfold evalDAGAux; have hg := hwf v hv
      cases hgd : dag.getD v .id with
      | id | genx | genX => rfl
      | lift u => rw [hgd] at hg; dsimp only at hg ⊢; rw [ih f2 u (Nat.lt_trans hg hv) (by omega) (by omega)]
      | cat u w =>
        rw [hgd] at hg; dsimp only at hg ⊢
        rw [ih f2 u (Nat.lt_trans hg.1 hv) (by omega) (by omega), ih f2 w (Nat.lt_trans hg.2 hv) (by omega) (by omega)]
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
  | id | genx | genX => rfl
  | lift u =>
    rw [hgd] at hg; dsimp only at hg ⊢; unfold evalDAG
    rw [evalDAGAux_eq_of_ge dag hwf v (u + 1) u (Nat.lt_trans hg hv) hg (Nat.lt_succ_self u)]
  | cat u w =>
    rw [hgd] at hg; dsimp only at hg ⊢; unfold evalDAG
    rw [evalDAGAux_eq_of_ge dag hwf v (u + 1) u (Nat.lt_trans hg.1 hv) hg.1 (Nat.lt_succ_self u),
        evalDAGAux_eq_of_ge dag hwf v (w + 1) w (Nat.lt_trans hg.2 hv) hg.2 (Nat.lt_succ_self w)]
theorem evalDAG_pos (dag : List DAGGate) (hwf : DAGWF dag) :
    ∀ g, g < dag.length → ∀ z, Dyad.Lt Dyad.zero z → Dyad.Lt Dyad.zero ((evalDAG dag g).fwd z) := by
  intro g; induction g using Nat.strongRecOn with
  | ind idx ih =>
    intro hidx z hz; have hgi := hwf idx hidx; have hu := evalDAG_unfold dag hwf idx hidx
    cases hgd : dag.getD idx .id with
    | id => rw [hgd] at hu; rw [hu]; exact hz
    | genx =>
      rw [hgd] at hu; rw [hu]
      cases Dyad.le_or_lt z Dyad.one with
      | inl hle => exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.genx_of_le_one hle))).mp (by
          unfold Dyad.Lt Dyad.zero at hz; unfold Dyad.Lt Dyad.zero Dyad.dbl; dsimp only at hz ⊢; omega)
      | inr hgt => exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.genx_of_gt_one hgt))).mp (by
          unfold Dyad.Lt Dyad.one at hgt; unfold Dyad.Lt Dyad.zero Dyad.addOne; dsimp only at hgt ⊢; have := Dyad.pow2_pos_int z.exp; omega)
    | genX =>
      rw [hgd] at hu; rw [hu]
      cases Dyad.le_or_lt z Dyad.two with
      | inl hle => exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.genX_of_le_two hle))).mp (by
          unfold Dyad.Lt Dyad.zero at hz; unfold Dyad.Lt Dyad.zero Dyad.half; dsimp only at hz ⊢; omega)
      | inr hgt => exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.genX_of_gt_two hgt))).mp (by
          unfold Dyad.Lt Dyad.two at hgt; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hgt ⊢; have := Dyad.pow2_pos_int z.exp; omega)
    | lift u =>
      rw [hgd] at hgi hu; dsimp only at hgi hu; rw [hu]
      cases Dyad.le_or_lt z Dyad.one with
      | inl hle => exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ hle))).mp hz
      | inr hgt =>
        have hsp : Dyad.Lt Dyad.zero (Dyad.subOne z) := by
          unfold Dyad.Lt Dyad.one at hgt; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hgt ⊢; omega
        have hp := ih u hgi (Nat.lt_trans hgi hidx) (Dyad.subOne z) hsp
        exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hgt))).mp (by
          unfold Dyad.Lt Dyad.zero at hp; unfold Dyad.Lt Dyad.zero Dyad.addOne; dsimp only at hp ⊢
          have := Dyad.pow2_pos_int ((evalDAG dag u).fwd (Dyad.subOne z)).exp; omega)
    | cat u w =>
      rw [hgd] at hgi hu; dsimp only at hgi hu; rw [hu]
      exact ih w hgi.2 (Nat.lt_trans hgi.2 hidx) _ (ih u hgi.1 (Nat.lt_trans hgi.1 hidx) z hz)
def buildListAux {α : Type} (f : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | start, count + 1 => f start :: buildListAux f (start + 1) count
def buildList {α : Type} (f : Nat → α) (n : Nat) : List α := buildListAux f 0 n
theorem buildListAux_length {α : Type} (f : Nat → α) (start count : Nat) :
    (buildListAux f start count).length = count := by
  induction count generalizing start with | zero => rfl | succ _ ih => simp [buildListAux, ih]
theorem buildList_length {α : Type} (f : Nat → α) (n : Nat) : (buildList f n).length = n := buildListAux_length f 0 n
theorem buildListAux_getD {α : Type} (f : Nat → α) (d : α) (start count i : Nat) (hi : i < count) :
    (buildListAux f start count).getD i d = f (start + i) := by
  induction count generalizing start i with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ _ ih =>
    cases i with
    | zero => simp [buildListAux]
    | succ j => simp only [buildListAux, List.getD_cons_succ]; rw [ih (start + 1) j (by omega)]; congr 1; omega
theorem buildList_getD {α : Type} (f : Nat → α) (d : α) (n i : Nat) (hi : i < n) :
    (buildList f n).getD i d = f i := by unfold buildList; rw [buildListAux_getD f d 0 n i hi, Nat.zero_add]
abbrev DAGCache := Nat → List MergedBitPiece
def emptyCache : DAGCache := fun _ => []
def insertAt (c : DAGCache) (v : Nat) (pc : MergedBitPiece) : DAGCache := fun w => if w = v then pc :: c w else c w
theorem insertAt_len_le (c : DAGCache) (v : Nat) (pc : MergedBitPiece) (w : Nat) :
    (insertAt c v pc w).length ≤ (c w).length + 1 := by
  unfold insertAt; by_cases h : w = v <;> simp [h]
def findCoveringPiece : List MergedBitPiece → Dyad → Option MergedBitPiece
  | [], _ => none
  | pc :: rest, x => if pc.inDomBool x then some pc else findCoveringPiece rest x
theorem findCoveringPiece_some {pcs : List MergedBitPiece} {x : Dyad} {pc : MergedBitPiece}
    (h : findCoveringPiece pcs x = some pc) : pc ∈ pcs ∧ pc.InDom x := by
  induction pcs with
  | nil => cases h
  | cons hd tl ih =>
    unfold findCoveringPiece at h
    cases hb : hd.inDomBool x with
    | true => rw [hb] at h; simp only [ite_true, Option.some.injEq] at h; subst h; exact ⟨List.Mem.head tl, (MergedBitPiece.inDomBool_true_iff hd x).mp hb⟩
    | false => rw [hb] at h; simp only [Bool.false_eq_true, ite_false] at h; have ⟨hm, hd'⟩ := ih h; exact ⟨List.Mem.tail hd hm, hd'⟩
def maxWidth (c : DAGCache) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.max (maxWidth c n) (c n).length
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
def CacheSound (dag : List DAGGate) (c : DAGCache) : Prop := ∀ v, v < dag.length → ∀ pc ∈ c v, pc.Sound (evalDAG dag v)
def CacheExtends (c1 c2 : DAGCache) : Prop := ∀ v pc, pc ∈ c1 v → pc ∈ c2 v
theorem cacheSound_empty (dag : List DAGGate) : CacheSound dag emptyCache := fun _ _ _ h => by cases h
theorem cacheExtends_refl (c : DAGCache) : CacheExtends c c := fun _ _ h => h
theorem cacheExtends_trans {c1 c2 c3 : DAGCache} (h12 : CacheExtends c1 c2) (h23 : CacheExtends c2 c3) :
    CacheExtends c1 c3 := fun v pc h => h23 v pc (h12 v pc h)
theorem cacheExtends_insertAt (c : DAGCache) (v : Nat) (pc : MergedBitPiece) : CacheExtends c (insertAt c v pc) := by
  intro w p hp; unfold insertAt
  by_cases hwv : w = v
  · subst hwv; simp [hp]
  · simp [hwv, hp]
theorem cacheSound_insertAt {dag : List DAGGate} {c : DAGCache} {v : Nat} {pc : MergedBitPiece}
    (hc : CacheSound dag c) (hp : pc.Sound (evalDAG dag v)) : CacheSound dag (insertAt c v pc) := by
  intro w hw p hm; unfold insertAt at hm
  by_cases hwv : w = v
  · subst hwv; simp only [ite_true, List.mem_cons] at hm; cases hm with | inl h => subst h; exact hp | inr ht => exact hc w hw p ht
  · simp only [hwv, ite_false] at hm; exact hc w hw p hm

structure FlatEvalRes where
  piece  : MergedBitPiece
  out    : Dyad
  cache  : DAGCache
  ops    : Nat
  misses : Nat

/-- Executable flat per-gate piece-table evaluator (`FusedDetLCRangeTable` baseline). -/
def evalFlatDAG (dag : List DAGGate) : Nat → DAGCache → Nat → Dyad → FlatEvalRes
  | 0, c, _, x => ⟨MergedBitPiece.pieceId, x, c, 1, 0⟩
  | fuel + 1, c, v, x =>
    match findCoveringPiece (c v) x with
    | some pc => ⟨pc, pc.apply x, c, 1, 0⟩
    | none =>
      match dag.getD v .id with
      | .id   => let pc := MergedBitPiece.pieceId; ⟨pc, pc.apply x, insertAt c v pc, 1, 1⟩
      | .genx => let pc := MergedBitPiece.pieceGenx x; ⟨pc, pc.apply x, insertAt c v pc, 1, 1⟩
      | .genX => let pc := MergedBitPiece.pieceGenX x; ⟨pc, pc.apply x, insertAt c v pc, 1, 1⟩
      | .lift u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceLiftLow; ⟨pc, pc.apply x, insertAt c v pc, 1, 1⟩
        else
          let r := evalFlatDAG dag fuel c u (Dyad.subOne x); let pc := MergedBitPiece.liftPiece r.piece
          ⟨pc, pc.apply x, insertAt r.cache v pc, r.ops + 1, r.misses + 1⟩
      | .cat u w =>
        let r1 := evalFlatDAG dag fuel c u x; let r2 := evalFlatDAG dag fuel r1.cache w r1.out
        let pc := MergedBitPiece.comp r1.piece r2.piece
        ⟨pc, pc.apply x, insertAt r2.cache v pc, r1.ops + r2.ops + 1, r1.misses + r2.misses + 1⟩

/-- Full soundness, monotonicity, and membership specification of `evalFlatDAG`. -/
theorem evalFlatDAG_spec (dag : List DAGGate) (hwf : DAGWF dag) :
    ∀ fuel c v x, v < dag.length → v < fuel → CacheSound dag c → Dyad.Lt Dyad.zero x →
      let r := evalFlatDAG dag fuel c v x
      r.piece.Sound (evalDAG dag v) ∧ r.piece.InDom x ∧ Dyad.Eqv r.out ((evalDAG dag v).fwd x) ∧
      CacheSound dag r.cache ∧ CacheExtends c r.cache ∧ r.piece ∈ r.cache v ∧
      (∀ w, (r.cache w).length ≤ (c w).length + r.misses) ∧ r.misses ≤ r.ops ∧ 1 ≤ r.ops := by
  intro fuel; induction fuel with
  | zero => intro _ v _ _ hlt; exact False.elim (Nat.not_lt_zero _ hlt)
  | succ f ih =>
    intro c v x hv hf hc hxpos; dsimp only; unfold evalFlatDAG
    cases hfind : findCoveringPiece (c v) x with
    | some pc =>
      simp only; have ⟨hmem, hdom⟩ := findCoveringPiece_some hfind; have hs := hc v hv pc hmem
      exact ⟨hs, hdom, Dyad.eqv_symm (hs x hdom), hc, cacheExtends_refl c, hmem, fun _ => by omega, by omega, by omega⟩
    | none =>
      have hg := hwf v hv; have hunf := evalDAG_unfold dag hwf v hv
      have hLeaf : ∀ pc : MergedBitPiece, pc.Sound (evalDAG dag v) → pc.InDom x →
          pc.Sound (evalDAG dag v) ∧ pc.InDom x ∧ Dyad.Eqv (pc.apply x) ((evalDAG dag v).fwd x) ∧
          CacheSound dag (insertAt c v pc) ∧ CacheExtends c (insertAt c v pc) ∧ pc ∈ insertAt c v pc v ∧
          (∀ w, (insertAt c v pc w).length ≤ (c w).length + 1) ∧ 1 ≤ 1 ∧ 1 ≤ 1 := fun pc hs hd =>
        ⟨hs, hd, Dyad.eqv_symm (hs x hd), cacheSound_insertAt hc hs, cacheExtends_insertAt c v pc,
         by unfold insertAt; simp, insertAt_len_le c v pc, Nat.le_refl 1, Nat.le_refl 1⟩
      cases hgd : dag.getD v .id with
      | id => rw [hgd] at hunf; exact hLeaf _ (by rw [hunf]; exact MergedBitPiece.pieceId_sound) ⟨hxpos, trivial⟩
      | genx =>
        rw [hgd] at hunf; apply hLeaf; rw [hunf]; unfold MergedBitPiece.pieceGenx
        · cases Dyad.leb x Dyad.one <;> simp [MergedBitPiece.pieceGenxLow_sound, MergedBitPiece.pieceGenxHigh_sound]
        · unfold MergedBitPiece.pieceGenx; cases hb : Dyad.leb x Dyad.one
          · simp only [Bool.false_eq_true, ite_false]; exact ⟨Dyad.leb_false_iff.mp hb, trivial⟩
          · simp only [ite_true]; exact ⟨hxpos, Dyad.leb_true_iff.mp hb⟩
      | genX =>
        rw [hgd] at hunf; apply hLeaf; rw [hunf]; unfold MergedBitPiece.pieceGenX
        · cases Dyad.leb x Dyad.two <;> simp [MergedBitPiece.pieceGenXLow_sound, MergedBitPiece.pieceGenXHigh_sound]
        · unfold MergedBitPiece.pieceGenX; cases hb : Dyad.leb x Dyad.two
          · simp only [Bool.false_eq_true, ite_false]; exact ⟨Dyad.leb_false_iff.mp hb, trivial⟩
          · simp only [ite_true]; exact ⟨hxpos, Dyad.leb_true_iff.mp hb⟩
      | lift u =>
        rw [hgd] at hg hunf; dsimp only at hg hunf ⊢
        cases hle1 : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          exact hLeaf _ (by rw [hunf]; exact MergedBitPiece.pieceLiftLow_sound _) ⟨hxpos, Dyad.leb_true_iff.mp hle1⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hgt1 := Dyad.leb_false_iff.mp hle1
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            unfold Dyad.Lt Dyad.one at hgt1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hgt1 ⊢; omega
          have ihu := ih c u (Dyad.subOne x) (Nat.lt_trans hg hv) (by omega) hc hsub_pos; dsimp only at ihu
          have hs : (MergedBitPiece.liftPiece (evalFlatDAG dag f c u (Dyad.subOne x)).piece).Sound (evalDAG dag v) := by
            rw [hunf]; exact MergedBitPiece.liftPiece_sound ihu.1
          have hdom := MergedBitPiece.liftPiece_inDom hgt1 ihu.2.1
          refine ⟨hs, hdom, Dyad.eqv_symm (hs x hdom), cacheSound_insertAt ihu.2.2.2.1 hs,
                  cacheExtends_trans ihu.2.2.2.2.1 (cacheExtends_insertAt _ v _), by unfold insertAt; simp,
                  fun w => by have := insertAt_len_le (evalFlatDAG dag f c u (Dyad.subOne x)).cache v (MergedBitPiece.liftPiece (evalFlatDAG dag f c u (Dyad.subOne x)).piece) w
                              have := ihu.2.2.2.2.2.2.1 w; omega, by omega, by omega⟩
      | cat u w =>
        rw [hgd] at hg hunf; dsimp only at hg hunf ⊢
        have ihu := ih c u x (Nat.lt_trans hg.1 hv) (by omega) hc hxpos; dsimp only at ihu
        have hpos1 : Dyad.Lt Dyad.zero (evalFlatDAG dag f c u x).out :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ihu.2.2.1)).mp (evalDAG_pos dag hwf u (Nat.lt_trans hg.1 hv) x hxpos)
        have ihw := ih (evalFlatDAG dag f c u x).cache w (evalFlatDAG dag f c u x).out
          (Nat.lt_trans hg.2 hv) (by omega) ihu.2.2.2.1 hpos1; dsimp only at ihw
        have hs : (MergedBitPiece.comp (evalFlatDAG dag f c u x).piece
                   (evalFlatDAG dag f (evalFlatDAG dag f c u x).cache w (evalFlatDAG dag f c u x).out).piece).Sound (evalDAG dag v) := by
          rw [hunf]; exact MergedBitPiece.comp_sound ihu.1 ihw.1
        have hdom : (MergedBitPiece.comp (evalFlatDAG dag f c u x).piece
                     (evalFlatDAG dag f (evalFlatDAG dag f c u x).cache w (evalFlatDAG dag f c u x).out).piece).InDom x := by
          rw [MergedBitPiece.comp_inDom_iff]
          exact ⟨ihu.2.1, (MergedBitPiece.inDom_congr _ (Dyad.eqv_trans ihu.2.2.1 (ihu.1 x ihu.2.1))).mp ihw.2.1⟩
        refine ⟨hs, hdom, Dyad.eqv_symm (hs x hdom), cacheSound_insertAt ihw.2.2.2.1 hs,
                cacheExtends_trans ihu.2.2.2.2.1 (cacheExtends_trans ihw.2.2.2.2.1 (cacheExtends_insertAt _ v _)),
                by unfold insertAt; simp,
                fun z => by have := insertAt_len_le (evalFlatDAG dag f (evalFlatDAG dag f c u x).cache w (evalFlatDAG dag f c u x).out).cache v
                              (MergedBitPiece.comp (evalFlatDAG dag f c u x).piece (evalFlatDAG dag f (evalFlatDAG dag f c u x).cache w (evalFlatDAG dag f c u x).out).piece) z
                            have := ihu.2.2.2.2.2.2.1 z; have := ihw.2.2.2.2.2.2.1 z; omega,
                by omega, by omega⟩

/-- Constructive `Bool` pigeonhole lower bound (ZERO choice!). -/
def findCoveredIdx (cov : MergedBitPiece → Nat → Bool) (p : MergedBitPiece) : Nat → Option Nat
  | 0 => none | m + 1 => if cov p m then some m else findCoveredIdx cov p m
theorem findCoveredIdx_some {cov : MergedBitPiece → Nat → Bool} {p : MergedBitPiece} :
    ∀ {n i0}, findCoveredIdx cov p n = some i0 → i0 < n ∧ cov p i0 = true := by
  intro n; induction n with
  | zero => intro _ h; cases h
  | succ m ih =>
    intro i0 h; unfold findCoveredIdx at h
    cases hc : cov p m with
    | true => rw [hc] at h; simp only [ite_true, Option.some.injEq] at h; subst h; exact ⟨Nat.lt_succ_self m, hc⟩
    | false => rw [hc] at h; simp only [Bool.false_eq_true, ite_false] at h; have ⟨hlt, hcv⟩ := ih h; exact ⟨Nat.lt_trans hlt (Nat.lt_succ_self m), hcv⟩
theorem findCoveredIdx_none {cov : MergedBitPiece → Nat → Bool} {p : MergedBitPiece} :
    ∀ {n}, findCoveredIdx cov p n = none → ∀ i, i < n → cov p i = false := by
  intro n; induction n with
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
      (∀ i, i < n → ∃ p ∈ pcs, cov p i = true) → n ≤ pcs.length := by
  induction pcs with
  | nil => intro cov n _ hall; cases n with | zero => exact Nat.le_refl 0 | succ m => rcases hall 0 (Nat.zero_lt_succ m) with ⟨_, hm, _⟩; cases hm
  | cons hd tl ih =>
    intro cov n hDisj hall
    cases hf : findCoveredIdx cov hd n with
    | none =>
      have hnone := findCoveredIdx_none hf
      exact Nat.le_trans (ih cov n (fun p hp i j hij hjn => hDisj p (List.Mem.tail hd hp) i j hij hjn)
        (fun i hi => by rcases hall i hi with ⟨p, hm, hc⟩; cases hm with | head => rw [hnone i hi] at hc; cases hc | tail _ hp => exact ⟨p, hp, hc⟩))
        (Nat.le_succ _)
    | some i0 =>
      have ⟨hi0_lt, hi0_cov⟩ := findCoveredIdx_some hf
      let shift (i : Nat) : Nat := if i < i0 then i else i + 1
      have hsh_mono : ∀ i j, i < j → shift i < shift j := fun i j hij => by dsimp only [shift]; by_cases hi : i < i0 <;> by_cases hj : j < i0 <;> simp [hi, hj] <;> omega
      have hsh_lt : ∀ i, i < n - 1 → shift i < n := fun i hi => by dsimp only [shift]; by_cases h : i < i0 <;> simp [h] <;> omega
      have hsh_ne : ∀ i, shift i ≠ i0 := fun i => by dsimp only [shift]; by_cases h : i < i0 <;> simp [h] <;> omega
      have htl := ih (fun p i => cov p (shift i)) (n - 1)
        (fun p hp i j hij hjn => hDisj p (List.Mem.tail hd hp) (shift i) (shift j) (hsh_mono i j hij) (hsh_lt j hjn))
        (fun i hi => by
          rcases hall (shift i) (hsh_lt i hi) with ⟨p, hm, hc⟩
          cases hm with
          | head =>
            have hne := hsh_ne i
            by_cases hlt : shift i < i0
            · exact False.elim (hDisj hd (List.Mem.head tl) (shift i) i0 hlt hi0_lt hc hi0_cov)
            · exact False.elim (hDisj hd (List.Mem.head tl) i0 (shift i) (by omega) (hsh_lt i hi) hi0_cov hc)
          | tail _ hp => exact ⟨p, hp, hc⟩)
      simp only [List.length_cons]; omega

/-- **UNIFIED UNIVERSAL NON-COLLINEARITY THEOREM (`packedSLP_no_piece_covers_two_orbitPts`)**:
    For EVERY packed `PieceSLP` comb (simultaneously covering `ThueMorse`, `Fib`, `SignedBflw`,
    AND `Homog`!), NO single sound affine piece `pc` can simultaneously cover two distinct
    germ orbit points `germSlotDyad r1 d1` and `germSlotDyad r2 d2` (`r1 < r2 < count`, `2 ≤ d2`)! -/
theorem packedSLP_no_piece_covers_two_orbitPts
    (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp)
    (g : Nat) (hg : g < slp.size) (hpk : (slpGateMeta slp g).packed = true)
    (H : DyadHomeo) (hEq : ∀ x, Dyad.Eqv (H.fwd x) ((evalSLPHo slp g).fwd x))
    (r1 r2 d1 d2 : Nat) (h12 : r1 < r2) (hr2 : r2 < (slpGateMeta slp g).count) (hd2 : 2 ≤ d2)
    (pc : MergedBitPiece) (hS : pc.Sound H)
    (hd1 : pc.InDom (germSlotDyad r1 d1)) (hd2' : pc.InDom (germSlotDyad r2 d2)) : False := by
  let q1 : Dyad := ⟨16 * (r2 : Int) + 9, 3⟩
  let q2 : Dyad := ⟨8 * (r2 : Int) + 5, 2⟩
  let q3 : Dyad := ⟨4 * (r2 : Int) + 5, 1⟩
  let q4 : Dyad := germSlotDyad r2 d2
  have hp1 : (2 ^ 1 : Int) = 2 := rfl; have hp2 : (2 ^ 2 : Int) = 4 := rfl; have hp3 : (2 ^ 3 : Int) = 8 := rfl
  have h1q1 : Dyad.Lt (germSlotDyad r1 d1) q1 :=
    Dyad.lt_trans (germSlotDyad_lt_right r1 d1) (by unfold Dyad.Lt Dyad.ofNat q1; dsimp only; rw [hp3]; simp only [Int.pow_zero, Int.mul_one]; omega)
  have hq12 : Dyad.Lt q1 q2 := by unfold Dyad.Lt q1 q2; dsimp only; rw [hp2, hp3]; omega
  have hq23 : Dyad.Lt q2 q3 := by unfold Dyad.Lt q2 q3; dsimp only; rw [hp1, hp2]; omega
  have hq34 : Dyad.Lt q3 q4 := germSlotDyad_gt_5half r2 d2 hd2
  have hInDom : ∀ z, Dyad.Lt (germSlotDyad r1 d1) z → Dyad.Lt z q4 → pc.InDom z := fun z h1 h2 =>
    ⟨Dyad.lt_trans hd1.1 h1, match hhi : pc.hi with
      | none => trivial
      | some u => Dyad.le_trans (Dyad.le_of_lt h2) (by have := hd2'.2; rw [hhi] at this; exact this)⟩
  have hSlotVal : ∀ z w, Dyad.Lt (Dyad.ofNat (2 * r2 + 1)) z → Dyad.Le z (Dyad.ofNat (2 * r2 + 3)) →
      pc.InDom z → Dyad.Eqv (Dyad.sub z (Dyad.ofNat (2 * r2))) w →
      Dyad.Eqv (pc.apply z) (Dyad.add ((evalBaseGerm (slotKind slp g r2)).fwd w) (Dyad.ofNat (2 * r2))) := fun z w zlo zhi zdom hsub =>
    Dyad.eqv_trans (Dyad.eqv_symm (hS z zdom)) (Dyad.eqv_trans (hEq z) (Dyad.eqv_trans
      (evalSLPHo_at_slot slp hwf g hg hpk r2 hr2 z zlo zhi) (Dyad.add_congr ((evalBaseGerm _).congr hsub) (Dyad.eqv_refl _))))
  have hv1 := hSlotVal q1 ⟨9, 3⟩ (by unfold Dyad.Lt q1 Dyad.ofNat; dsimp only; rw [hp3]; simp only [Int.pow_zero, Int.mul_one]; omega)
    (by unfold Dyad.Le q1 Dyad.ofNat; dsimp only; rw [hp3]; simp only [Int.pow_zero, Int.mul_one]; omega)
    (hInDom q1 h1q1 (Dyad.lt_trans hq12 (Dyad.lt_trans hq23 hq34)))
    (by unfold Dyad.Eqv Dyad.sub q1 Dyad.ofNat; dsimp only; rw [Nat.add_zero, Int.pow_zero, hp3, Int.mul_one]; omega)
  have hv2 := hSlotVal q2 ⟨5, 2⟩ (by unfold Dyad.Lt q2 Dyad.ofNat; dsimp only; rw [hp2]; simp only [Int.pow_zero, Int.mul_one]; omega)
    (by unfold Dyad.Le q2 Dyad.ofNat; dsimp only; rw [hp2]; simp only [Int.pow_zero, Int.mul_one]; omega)
    (hInDom q2 (Dyad.lt_trans h1q1 hq12) (Dyad.lt_trans hq23 hq34))
    (by unfold Dyad.Eqv Dyad.sub q2 Dyad.ofNat; dsimp only; rw [Nat.add_zero, Int.pow_zero, hp2, Int.mul_one]; omega)
  have hv3 := hSlotVal q3 ⟨5, 1⟩ (by unfold Dyad.Lt q3 Dyad.ofNat; dsimp only; rw [hp1]; simp only [Int.pow_zero, Int.mul_one]; omega)
    (by unfold Dyad.Le q3 Dyad.ofNat; dsimp only; rw [hp1]; simp only [Int.pow_zero, Int.mul_one]; omega)
    (hInDom q3 (Dyad.lt_trans h1q1 (Dyad.lt_trans hq12 hq23)) hq34)
    (by unfold Dyad.Eqv Dyad.sub q3 Dyad.ofNat; dsimp only; rw [Nat.add_zero, Int.pow_zero, hp1, Int.mul_one]; omega)
  have hv4 := hSlotVal q4 (germSlotDyad 0 d2)
    (Dyad.lt_trans ((Dyad.ofNat_lt_iff _ _).mpr (by omega)) (germSlotDyad_bounds r2 d2 (by omega)).1)
    (germSlotDyad_bounds r2 d2 (by omega)).2 hd2' (germSlotDyad_sub_eqv r2 d2)
  have hDiff12 := Dyad.eqv_trans (Dyad.eqv_symm (MergedBitPiece.apply_sub_eqv pc q1 q2))
    (Dyad.eqv_trans (Dyad.sub_congr hv2 hv1) (dyad_sub_add_cancel_right _ _ _))
  have hDiff34 := Dyad.eqv_trans (Dyad.eqv_symm (MergedBitPiece.apply_sub_eqv pc q3 q4))
    (Dyad.eqv_trans (Dyad.sub_congr hv4 hv3) (dyad_sub_add_cancel_right _ _ _))
  have hSubQ12 : Dyad.Eqv (Dyad.sub q2 q1) ⟨1, 3⟩ := by
    unfold Dyad.Eqv Dyad.sub q2 q1; dsimp only; have hp5 : (2 ^ 5 : Int) = 32 := rfl; rw [hp2, hp3, hp5]; omega
  have hSubQ34 : Dyad.Eqv (Dyad.sub q4 q3) (Dyad.sub (germSlotDyad 0 d2) ⟨5, 1⟩) :=
    Dyad.eqv_trans (Dyad.sub_congr (germSlotDyad_eqv_add r2 d2)
      (by unfold Dyad.Eqv q3 Dyad.add Dyad.ofNat; dsimp only; rw [Nat.add_zero, Int.pow_zero, hp1, Int.mul_one]; omega))
      (dyad_sub_add_cancel_right _ _ _)
  have hPos12 : Dyad.Lt Dyad.zero (Dyad.sub q2 q1) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hSubQ12)).mp (by unfold Dyad.Lt Dyad.zero; decide)
  have hPos34 : Dyad.Lt Dyad.zero (Dyad.sub q4 q3) :=
    (Dyad.lt_add_iff_sub_lt (a := Dyad.zero) (b := q4) (c := q3)).mp
      ((Dyad.lt_congr (Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_comm Dyad.zero q3) (Dyad.add_zero q3))) (Dyad.eqv_refl q4)).mp hq34)
  have hGermSub : ∀ (s : Int), Dyad.Eqv (Dyad.sub (germStep Dyad.three s (germSlotDyad 0 d2)) (germStep Dyad.three s ⟨5, 1⟩))
                                        (Dyad.scale2 (Dyad.sub (germSlotDyad 0 d2) ⟨5, 1⟩) s) := by
    intro s; unfold germStep
    have hAlg : ∀ c x y : Dyad, Dyad.Eqv (Dyad.sub (Dyad.sub c x) (Dyad.sub c y)) (Dyad.sub y x) := by
      intro c x y; unfold Dyad.Eqv Dyad.sub; dsimp only
      have h1 : (2 ^ (c.exp + x.exp + (c.exp + y.exp)) : Int) = (2 ^ (y.exp + x.exp) : Int) * (2 ^ c.exp : Int) * (2 ^ c.exp : Int) := by
        rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
      rw [h1, Int.pow_add 2 c.exp y.exp, Int.pow_add 2 c.exp x.exp, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
      have t1 : c.num * (2 ^ x.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ y.exp : Int)) * (2 ^ (y.exp + x.exp) : Int) =
                c.num * (2 ^ y.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ x.exp : Int)) * (2 ^ (y.exp + x.exp) : Int) := by ac_rfl
      have t2 : x.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ y.exp : Int)) * (2 ^ (y.exp + x.exp) : Int) =
                x.num * (2 ^ y.exp : Int) * ((2 ^ (y.exp + x.exp) : Int) * (2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
      have t3 : y.num * (2 ^ c.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ x.exp : Int)) * (2 ^ (y.exp + x.exp) : Int) =
                y.num * (2 ^ x.exp : Int) * ((2 ^ (y.exp + x.exp) : Int) * (2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
      rw [t1, t2, t3]; omega
    exact Dyad.eqv_trans (hAlg _ _ _) (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_sub _ _ s)) (Dyad.scale2_congr s (hAlg _ _ _)))
  cases hsk : slotKind slp g r2 with
  | bPos =>
    rw [hsk] at hDiff12 hDiff34
    have hs1 := Dyad.scale2_inj hPos12 (Dyad.eqv_trans hDiff12 (Dyad.eqv_trans
      (Dyad.sub_congr (bumpPos_on_1_to_3half (by unfold Dyad.Lt Dyad.one; decide) (by unfold Dyad.Le; decide) (x := ⟨5, 2⟩))
                      (bumpPos_on_1_to_3half (by unfold Dyad.Lt Dyad.one; decide) (by unfold Dyad.Le; decide) (x := ⟨9, 3⟩)))
      (Dyad.eqv_trans (by unfold Dyad.Eqv Dyad.sub Dyad.dbl Dyad.one Dyad.scale2; decide) (Dyad.scale2_congr 1 (Dyad.eqv_symm hSubQ12)))))
    have hs2 := Dyad.scale2_inj hPos34 (Dyad.eqv_trans hDiff34 (Dyad.eqv_trans
      (Dyad.sub_congr (bumpPos_on_2_to_3 (germSlotDyad_bounds 0 d2 (by omega)).1 (germSlotDyad_bounds 0 d2 (by omega)).2)
                      (bumpPos_on_2_to_3 (by unfold Dyad.Lt Dyad.two; decide) (by unfold Dyad.Le Dyad.three; decide) (x := ⟨5, 1⟩)))
      (Dyad.eqv_trans (hGermSub (-1)) (Dyad.scale2_congr (-1) (Dyad.eqv_symm hSubQ34)))))
    omega
  | bPos2 =>
    rw [hsk] at hDiff12 hDiff34
    have hs1 := Dyad.scale2_inj hPos12 (Dyad.eqv_trans hDiff12 (Dyad.eqv_trans
      (Dyad.sub_congr (bumpPos2_on_1_to_5quarter (by unfold Dyad.Lt Dyad.one; decide) (Dyad.le_refl _) (x := ⟨5, 2⟩))
                      (bumpPos2_on_1_to_5quarter (by unfold Dyad.Lt Dyad.one; decide) (by unfold Dyad.Le; decide) (x := ⟨9, 3⟩)))
      (Dyad.eqv_trans (by unfold Dyad.Eqv Dyad.sub Dyad.scale2 Dyad.three; decide) (Dyad.scale2_congr 2 (Dyad.eqv_symm hSubQ12)))))
    have hs2 := Dyad.scale2_inj hPos34 (Dyad.eqv_trans hDiff34 (Dyad.eqv_trans
      (Dyad.sub_congr (bumpPos2_on_2_to_3 (germSlotDyad_bounds 0 d2 (by omega)).1 (germSlotDyad_bounds 0 d2 (by omega)).2)
                      (bumpPos2_on_2_to_3 (by unfold Dyad.Lt Dyad.two; decide) (by unfold Dyad.Le Dyad.three; decide) (x := ⟨5, 1⟩)))
      (Dyad.eqv_trans (hGermSub (-2)) (Dyad.scale2_congr (-2) (Dyad.eqv_symm hSubQ34)))))
    omega
  | bInv =>
    rw [hsk] at hDiff12 hDiff34
    have hs1 := Dyad.scale2_inj hPos12 (Dyad.eqv_trans hDiff12 (Dyad.eqv_trans
      (Dyad.sub_congr (bumpInv_on_1_to_2 (by unfold Dyad.Lt Dyad.one; decide) (by unfold Dyad.Le Dyad.two; decide) (x := ⟨5, 2⟩))
                      (bumpInv_on_1_to_2 (by unfold Dyad.Lt Dyad.one; decide) (by unfold Dyad.Le Dyad.two; decide) (x := ⟨9, 3⟩)))
      (Dyad.eqv_trans (by unfold Dyad.Eqv Dyad.sub Dyad.half Dyad.addOne Dyad.scale2; decide) (Dyad.scale2_congr (-1) (Dyad.eqv_symm hSubQ12)))))
    have hb : Dyad.Eqv (bumpInv.fwd ⟨5, 1⟩) (germStep Dyad.three 1 ⟨5, 1⟩) :=
      Dyad.eqv_trans (bumpInv_on_2_to_5half (by unfold Dyad.Lt Dyad.two; decide) (Dyad.le_refl _) (x := ⟨5, 1⟩))
        (by unfold Dyad.Eqv Dyad.sub germStep Dyad.three Dyad.scale2; decide)
    have hs2 := Dyad.scale2_inj hPos34 (Dyad.eqv_trans hDiff34 (Dyad.eqv_trans
      (Dyad.sub_congr (bumpInv_on_5half_to_3 (germSlotDyad_gt_5half 0 d2 hd2) (germSlotDyad_bounds 0 d2 (by omega)).2) hb)
      (Dyad.eqv_trans (hGermSub 1) (Dyad.scale2_congr 1 (Dyad.eqv_symm hSubQ34)))))
    omega

/-- Companion non-collinearity theorem for `stepGate = comp comb (iterPow genx 2)`! -/
theorem packedSLPStep_no_piece_covers_two_orbitPts
    (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp)
    (g : Nat) (hg : g < slp.size) (hpk : (slpGateMeta slp g).packed = true)
    (Hstep : DyadHomeo)
    (hEq : ∀ x, Dyad.Eqv (Hstep.fwd x) ((DyadHomeo.comp (evalSLPHo slp g) (DyadHomeo.iterPow DyadHomeo.genx 2)).fwd x))
    (r1 r2 d1 d2 : Nat) (h12 : r1 < r2) (hr2 : r2 < (slpGateMeta slp g).count) (hd1p : 1 ≤ d1) (hd2 : 2 ≤ d2)
    (pc : MergedBitPiece) (hS : pc.Sound Hstep)
    (hd1 : pc.InDom (germSlotDyad r1 d1)) (hd2' : pc.InDom (germSlotDyad r2 d2)) : False := by
  let pc'' : MergedBitPiece := ⟨Dyad.maxD Dyad.one pc.lo, pc.hi, pc.slope, Dyad.sub pc.offset Dyad.two⟩
  have hMeta := pieceSLP_meta_and_support slp hwf g hg
  have hP := hMeta.2.2.2.2.2.2.2.1 hpk; have hSup := hMeta.2.2.2.2.2.2.2.2
  have hS'' : pc''.Sound (evalSLPHo slp g) := by
    intro x hx; have hlo := Dyad.lt_maxD_iff.mp hx.1
    have hgt1_c : Dyad.Lt Dyad.one ((evalSLPHo slp g).fwd x) :=
      match Dyad.le_or_lt x (Dyad.ofNat (slpGateMeta slp g).maxSupp) with
      | Or.inl hle => by have h1 := (hSup.2 x (by rw [hP.1]; exact hlo.1) hle).1; rw [hP.1] at h1; exact h1
      | Or.inr hgt => (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (hSup.1 x (Or.inr hgt)))).mp hlo.1
    have hL := Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ Dyad.two))
      (Dyad.sub_congr (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.eqv_trans (hEq x) (DyadHomeo.iterPow_genx_gt_one 2 _ hgt1_c))) (hS x ⟨hlo.2, hx.2⟩)) (Dyad.eqv_refl Dyad.two))
    have hR : Dyad.Eqv (Dyad.sub (pc.apply x) Dyad.two) (pc''.apply x) := by
      have h3 : ∀ a b c : Dyad, Dyad.Eqv (Dyad.sub (Dyad.add a b) c) (Dyad.add a (Dyad.sub b c)) := by
        intro a b c; unfold Dyad.Eqv Dyad.add Dyad.sub; dsimp only; rw [Nat.add_assoc]; congr 1
        rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
        have t1 : a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) = a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
        have t2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
        have t3 : c.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by ac_rfl
        rw [t1, t2, t3]; omega
      exact Dyad.eqv_trans (Dyad.sub_congr (pc.apply_eqv_std x) (Dyad.eqv_refl Dyad.two))
        (Dyad.eqv_trans (h3 _ _ _) (Dyad.eqv_symm (pc''.apply_eqv_std x)))
    exact Dyad.eqv_trans hL hR
  exact packedSLP_no_piece_covers_two_orbitPts slp hwf g hg hpk (evalSLPHo slp g) (fun _ => Dyad.eqv_refl _)
    r1 r2 d1 d2 h12 hr2 hd2 pc'' hS''
    ⟨Dyad.lt_maxD_iff.mpr ⟨Dyad.lt_trans ((Dyad.ofNat_lt_iff 1 (2 * r1 + 2)).mpr (by omega)) (germSlotDyad_bounds r1 d1 hd1p).1, hd1.1⟩, hd1.2⟩
    ⟨Dyad.lt_maxD_iff.mpr ⟨Dyad.lt_trans ((Dyad.ofNat_lt_iff 1 (2 * r2 + 2)).mpr (by omega)) (germSlotDyad_bounds r2 d2 (by omega)).1, hd2'.1⟩, hd2'.2⟩

-- =============================================================================
-- Concrete `O(k)`-Gate Thompson-`F` Wire DAGs:
-- `thueMorseCombDAG`, `signedBflwCombDAG`, `homogCombDAG`, & `fibCombDAG`
-- =============================================================================

/-- Shared 11-gate Thompson-`F` prologue carrying all three base germs (`4=B_1`, `5=B_2`, `8=B_1⁻¹`)
    and unit slot shifts (`9=x_0^2`, `10=X_0^2`). -/
def prologueGate : Nat → DAGGate
  | 0 => .genx | 1 => .genX | 2 => .lift 1 | 3 => .cat 0 2 | 4 => .lift 3
  | 5 => .cat 4 4 | 6 => .lift 0 | 7 => .cat 6 1 | 8 => .lift 7 | 9 => .cat 0 0 | _ => .cat 1 1
def baseGermGate : BaseGermKind → Nat | .bPos => 4 | .bPos2 => 5 | .bInv => 8
theorem evalDAG_prologue (dag : List DAGGate) (hwf : DAGWF dag) (hlen : 11 ≤ dag.length)
    (hpro : ∀ i, i < 11 → dag.getD i .id = prologueGate i) :
    evalDAG dag 0 = DyadHomeo.genx ∧ evalDAG dag 1 = DyadHomeo.genX ∧
    evalDAG dag 4 = bumpPos ∧ evalDAG dag 5 = bumpPos2 ∧ evalDAG dag 8 = bumpInv ∧
    (∀ x, Dyad.Eqv ((evalDAG dag 9).fwd x) ((DyadHomeo.iterPow DyadHomeo.genx 2).fwd x)) ∧
    (∀ x, Dyad.Eqv ((evalDAG dag 10).fwd x) ((DyadHomeo.iterPow DyadHomeo.genX 2).fwd x)) := by
  have h0 : evalDAG dag 0 = DyadHomeo.genx := by rw [evalDAG_unfold dag hwf 0 (by omega), hpro 0 (by omega)]; rfl
  have h1 : evalDAG dag 1 = DyadHomeo.genX := by rw [evalDAG_unfold dag hwf 1 (by omega), hpro 1 (by omega)]; rfl
  have h2 : evalDAG dag 2 = DyadHomeo.lift DyadHomeo.genX := by rw [evalDAG_unfold dag hwf 2 (by omega), hpro 2 (by omega)]; dsimp only [prologueGate]; rw [h1]
  have h3 : evalDAG dag 3 = DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX) := by rw [evalDAG_unfold dag hwf 3 (by omega), hpro 3 (by omega)]; dsimp only [prologueGate]; rw [h0, h2]
  have h4 : evalDAG dag 4 = bumpPos := by rw [evalDAG_unfold dag hwf 4 (by omega), hpro 4 (by omega)]; dsimp only [prologueGate]; rw [h3]; rfl
  have h5 : evalDAG dag 5 = bumpPos2 := by rw [evalDAG_unfold dag hwf 5 (by omega), hpro 5 (by omega)]; dsimp only [prologueGate]; rw [h4]; rfl
  have h6 : evalDAG dag 6 = DyadHomeo.lift DyadHomeo.genx := by rw [evalDAG_unfold dag hwf 6 (by omega), hpro 6 (by omega)]; dsimp only [prologueGate]; rw [h0]
  have h7 : evalDAG dag 7 = DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX := by rw [evalDAG_unfold dag hwf 7 (by omega), hpro 7 (by omega)]; dsimp only [prologueGate]; rw [h6, h1]
  have h8 : evalDAG dag 8 = bumpInv := by rw [evalDAG_unfold dag hwf 8 (by omega), hpro 8 (by omega)]; dsimp only [prologueGate]; rw [h7]; rfl
  have h9 : evalDAG dag 9 = DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx := by rw [evalDAG_unfold dag hwf 9 (by omega), hpro 9 (by omega)]; dsimp only [prologueGate]; rw [h0]
  have h10 : evalDAG dag 10 = DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX := by rw [evalDAG_unfold dag hwf 10 (by omega), hpro 10 (by omega)]; dsimp only [prologueGate]; rw [h1]
  exact ⟨h0, h1, h4, h5, h8, fun x => by rw [h9]; exact Dyad.eqv_refl _, fun x => by rw [h10]; exact Dyad.eqv_refl _⟩

/-- Parameterized `(9 * k + 12)`-gate mutually-recursive 2-nonterminal binary comb wire DAG:
    `thueMorseCombDAG k` (`bPos, bPos2`), `signedBflwCombDAG k` (`bPos, bInv`), `homogCombDAG k` (`bPos, bPos`). -/
def mbXGate : Nat → Nat | 0 => 9 | j + 1 => 11 + 2 * j
def mbInvXGate : Nat → Nat | 0 => 10 | j + 1 => 12 + 2 * j
def mbAGate (kA : BaseGermKind) (k : Nat) : Nat → Nat | 0 => baseGermGate kA | j + 1 => 11 + 2 * k + 6 * j + 2
def mbBGate (kB : BaseGermKind) (k : Nat) : Nat → Nat | 0 => baseGermGate kB | j + 1 => 11 + 2 * k + 6 * j + 5
def mbStepGate (k : Nat) : Nat := 11 + 8 * k
def mbIterGate (k : Nat) : Nat → Nat | 0 => mbStepGate k | j + 1 => mbStepGate k + j + 1
def mutualBinaryGate (kA kB : BaseGermKind) (k i : Nat) : DAGGate :=
  if i < 11 then prologueGate i
  else if i < 11 + 2 * k then
    let d := i - 11; let j := d / 2
    if d % 2 = 0 then .cat (mbXGate j) (mbXGate j) else .cat (mbInvXGate j) (mbInvXGate j)
  else if i < 11 + 8 * k then
    let d := i - (11 + 2 * k); let j := d / 6; let r := d % 6
    let b := 11 + 2 * k + 6 * j
    let gB := if kA = kB then mbAGate kA k j else mbBGate kB k j
    if r = 0 then .cat (mbInvXGate j) gB
    else if r = 1 then .cat b (mbXGate j)
    else if r = 2 then .cat (mbAGate kA k j) (b + 1)
    else if r = 3 then .cat (mbInvXGate j) (mbAGate kA k j)
    else if r = 4 then .cat (b + 3) (mbXGate j)
    else .cat gB (b + 4)
  else if i = 11 + 8 * k then .cat (mbAGate kA k k) 9
  else let j := i - (11 + 8 * k + 1); .cat (mbIterGate k j) (mbIterGate k j)
def mutualBinaryCombDAG (kA kB : BaseGermKind) (k : Nat) : List DAGGate := buildList (mutualBinaryGate kA kB k) (9 * k + 12)
def thueMorseCombDAG (k : Nat) : List DAGGate := mutualBinaryCombDAG .bPos .bPos2 k
def signedBflwCombDAG (k : Nat) : List DAGGate := mutualBinaryCombDAG .bPos .bInv k
def homogCombDAG (k : Nat) : List DAGGate := mutualBinaryCombDAG .bPos .bPos k
theorem mutualBinaryCombDAG_length (kA kB : BaseGermKind) (k : Nat) : (mutualBinaryCombDAG kA kB k).length = 9 * k + 12 := buildList_length _ _
theorem mutualBinaryCombDAG_getD (kA kB : BaseGermKind) (k i : Nat) (hi : i < 9 * k + 12) :
    (mutualBinaryCombDAG kA kB k).getD i .id = mutualBinaryGate kA kB k i := buildList_getD (mutualBinaryGate kA kB k) DAGGate.id (9 * k + 12) i hi
theorem mbDAG_getD_pro (kA kB : BaseGermKind) (k i : Nat) (hi : i < 11) :
    (mutualBinaryCombDAG kA kB k).getD i .id = prologueGate i := by
  rw [mutualBinaryCombDAG_getD kA kB k i (by omega)]; unfold mutualBinaryGate; rw [if_pos hi]
theorem mbDAG_getD_shX (kA kB : BaseGermKind) (k m : Nat) (hm : m < k) :
    (mutualBinaryCombDAG kA kB k).getD (11 + 2 * m) .id = .cat (mbXGate m) (mbXGate m) := by
  rw [mutualBinaryCombDAG_getD kA kB k (11 + 2 * m) (by omega)]; unfold mutualBinaryGate
  rw [if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_pos (by omega), show (11 + 2 * m - 11) / 2 = m by omega]
theorem mbDAG_getD_shIX (kA kB : BaseGermKind) (k m : Nat) (hm : m < k) :
    (mutualBinaryCombDAG kA kB k).getD (12 + 2 * m) .id = .cat (mbInvXGate m) (mbInvXGate m) := by
  rw [mutualBinaryCombDAG_getD kA kB k (12 + 2 * m) (by omega)]; unfold mutualBinaryGate
  rw [if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_neg (by omega), show (12 + 2 * m - 11) / 2 = m by omega]
theorem mbDAG_getD_c0 (kA kB : BaseGermKind) (k m : Nat) (hm : m < k) :
    (mutualBinaryCombDAG kA kB k).getD (11 + 2 * k + 6 * m) .id =
      .cat (mbInvXGate m) (if kA = kB then mbAGate kA k m else mbBGate kB k m) := by
  rw [mutualBinaryCombDAG_getD kA kB k _ (by omega)]; unfold mutualBinaryGate
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_pos (by omega), show (11 + 2 * k + 6 * m - (11 + 2 * k)) / 6 = m by omega]
theorem mbDAG_getD_c1 (kA kB : BaseGermKind) (k m : Nat) (hm : m < k) :
    (mutualBinaryCombDAG kA kB k).getD (11 + 2 * k + 6 * m + 1) .id = .cat (11 + 2 * k + 6 * m) (mbXGate m) := by
  rw [mutualBinaryCombDAG_getD kA kB k _ (by omega)]; unfold mutualBinaryGate
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_neg (by omega), if_pos (by omega), show (11 + 2 * k + 6 * m + 1 - (11 + 2 * k)) / 6 = m by omega]
theorem mbDAG_getD_c2 (kA kB : BaseGermKind) (k m : Nat) (hm : m < k) :
    (mutualBinaryCombDAG kA kB k).getD (11 + 2 * k + 6 * m + 2) .id = .cat (mbAGate kA k m) (11 + 2 * k + 6 * m + 1) := by
  rw [mutualBinaryCombDAG_getD kA kB k _ (by omega)]; unfold mutualBinaryGate
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (11 + 2 * k + 6 * m + 2 - (11 + 2 * k)) / 6 = m by omega]
theorem mbDAG_getD_c3 (kA kB : BaseGermKind) (k m : Nat) (hm : m < k) :
    (mutualBinaryCombDAG kA kB k).getD (11 + 2 * k + 6 * m + 3) .id = .cat (mbInvXGate m) (mbAGate kA k m) := by
  rw [mutualBinaryCombDAG_getD kA kB k _ (by omega)]; unfold mutualBinaryGate
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show (11 + 2 * k + 6 * m + 3 - (11 + 2 * k)) / 6 = m by omega]
theorem mbDAG_getD_c4 (kA kB : BaseGermKind) (k m : Nat) (hm : m < k) :
    (mutualBinaryCombDAG kA kB k).getD (11 + 2 * k + 6 * m + 4) .id = .cat (11 + 2 * k + 6 * m + 3) (mbXGate m) := by
  rw [mutualBinaryCombDAG_getD kA kB k _ (by omega)]; unfold mutualBinaryGate
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show (11 + 2 * k + 6 * m + 4 - (11 + 2 * k)) / 6 = m by omega]
theorem mbDAG_getD_c5 (kA kB : BaseGermKind) (k m : Nat) (hm : m < k) :
    (mutualBinaryCombDAG kA kB k).getD (11 + 2 * k + 6 * m + 5) .id =
      .cat (if kA = kB then mbAGate kA k m else mbBGate kB k m) (11 + 2 * k + 6 * m + 4) := by
  rw [mutualBinaryCombDAG_getD kA kB k _ (by omega)]; unfold mutualBinaryGate
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show (11 + 2 * k + 6 * m + 5 - (11 + 2 * k)) / 6 = m by omega]
theorem mbDAG_getD_step (kA kB : BaseGermKind) (k : Nat) :
    (mutualBinaryCombDAG kA kB k).getD (mbStepGate k) .id = .cat (mbAGate kA k k) 9 := by
  rw [mutualBinaryCombDAG_getD kA kB k _ (by unfold mbStepGate; omega)]
  unfold mutualBinaryGate mbStepGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem mbDAG_getD_iter (kA kB : BaseGermKind) (k m : Nat) (hm : m < k) :
    (mutualBinaryCombDAG kA kB k).getD (mbIterGate k (m + 1)) .id = .cat (mbIterGate k m) (mbIterGate k m) := by
  rw [mutualBinaryCombDAG_getD kA kB k _ (by dsimp only [mbIterGate, mbStepGate]; omega)]
  dsimp only [mbIterGate, mbStepGate]; unfold mutualBinaryGate
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; dsimp only
  rw [show 11 + 8 * k + m + 1 - (11 + 8 * k + 1) = m by omega]; rfl
theorem mbXGate_lt (j : Nat) : mbXGate j < 11 + 2 * j := by cases j <;> dsimp [mbXGate] <;> omega
theorem mbInvXGate_lt (j : Nat) : mbInvXGate j < 11 + 2 * j := by cases j <;> dsimp [mbInvXGate] <;> omega
theorem mbAGate_lt (kA : BaseGermKind) (k j : Nat) : mbAGate kA k j < 11 + 2 * k + 6 * j := by
  cases j with | zero => cases kA <;> dsimp [mbAGate, baseGermGate] <;> omega | succ _ => dsimp [mbAGate]; omega
theorem mbBGate_lt (kB : BaseGermKind) (k j : Nat) : mbBGate kB k j < 11 + 2 * k + 6 * j := by
  cases j with | zero => cases kB <;> dsimp [mbBGate, baseGermGate] <;> omega | succ _ => dsimp [mbBGate]; omega
theorem mutualBinaryCombDAG_wf (kA kB : BaseGermKind) (k : Nat) : DAGWF (mutualBinaryCombDAG kA kB k) := by
  intro i hi; rw [mutualBinaryCombDAG_length] at hi; rw [mutualBinaryCombDAG_getD kA kB k i hi]; unfold mutualBinaryGate
  by_cases h11 : i < 11
  · rw [if_pos h11]; match i with
    | 0 | 1 => trivial | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => dsimp only [prologueGate]; decide | _ + 11 => exact False.elim (by omega)
  · rw [if_neg h11]
    by_cases hsh : i < 11 + 2 * k
    · rw [if_pos hsh]; dsimp only
      have hdiv : 11 + 2 * ((i - 11) / 2) + (i - 11) % 2 = i := by clear hi hsh; omega
      have hX := mbXGate_lt ((i - 11) / 2); have hIX := mbInvXGate_lt ((i - 11) / 2)
      have hrlt : (i - 11) % 2 < 2 := Nat.mod_lt _ (by decide)
      generalize (i - 11) % 2 = r at hdiv hrlt ⊢; generalize (i - 11) / 2 = j at hdiv hX hIX ⊢
      clear hi h11 hsh
      match r, hrlt with
      | 0, _ => rw [if_pos rfl]; exact ⟨by omega, by omega⟩
      | 1, _ => rw [if_neg (by decide)]; exact ⟨by omega, by omega⟩
    · rw [if_neg hsh]
      by_cases hcb : i < 11 + 8 * k
      · rw [if_pos hcb]; dsimp only
        have hdiv : 11 + 2 * k + 6 * ((i - (11 + 2 * k)) / 6) + (i - (11 + 2 * k)) % 6 = i := by clear hi hcb; omega
        have hX := mbXGate_lt ((i - (11 + 2 * k)) / 6); have hIX := mbInvXGate_lt ((i - (11 + 2 * k)) / 6)
        have hA := mbAGate_lt kA k ((i - (11 + 2 * k)) / 6); have hB := mbBGate_lt kB k ((i - (11 + 2 * k)) / 6)
        have hG : (if kA = kB then mbAGate kA k ((i - (11 + 2 * k)) / 6) else mbBGate kB k ((i - (11 + 2 * k)) / 6)) < 11 + 2 * k + 6 * ((i - (11 + 2 * k)) / 6) := by
          by_cases he : kA = kB
          · rw [if_pos he]; exact hA
          · rw [if_neg he]; exact hB
        have hrlt : (i - (11 + 2 * k)) % 6 < 6 := Nat.mod_lt _ (by decide)
        generalize (i - (11 + 2 * k)) % 6 = r at hdiv hrlt ⊢; generalize (i - (11 + 2 * k)) / 6 = j at hdiv hX hIX hA hB hG ⊢
        clear hi h11 hsh hcb
        match r, hrlt with
        | 0, _ => rw [if_pos rfl]; exact ⟨by omega, by omega⟩
        | 1, _ => rw [if_neg (by decide), if_pos rfl]; exact ⟨by omega, by omega⟩
        | 2, _ => rw [if_neg (by decide), if_neg (by decide), if_pos rfl]; exact ⟨by omega, by omega⟩
        | 3, _ => rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]; exact ⟨by omega, by omega⟩
        | 4, _ => rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]; exact ⟨by omega, by omega⟩
        | 5, _ => rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact ⟨by omega, by omega⟩
      · rw [if_neg hcb]
        by_cases hst : i = 11 + 8 * k
        · rw [if_pos hst]; have := mbAGate_lt kA k k; exact ⟨by omega, by omega⟩
        · rw [if_neg hst]; dsimp only
          have hit : mbIterGate k (i - (11 + 8 * k + 1)) < i := by cases h : i - (11 + 8 * k + 1) <;> dsimp [mbIterGate, mbStepGate] <;> omega
          exact ⟨hit, hit⟩

/-- Exact Thompson-`F` semantic identity `evalDAG (mutualBinaryCombDAG kA kB k) == evalSLPHo (mutualBinarySLPAux kA kB k)`! -/
theorem evalDAG_mutualBinary_shifts (kA kB : BaseGermKind) (k : Nat) :
    ∀ j, j ≤ k →
      (∀ x, Dyad.Eqv ((evalDAG (mutualBinaryCombDAG kA kB k) (mbXGate j)).fwd x) ((DyadHomeo.iterPow DyadHomeo.genx (2 * 2 ^ j)).fwd x)) ∧
      (∀ x, Dyad.Eqv ((evalDAG (mutualBinaryCombDAG kA kB k) (mbInvXGate j)).fwd x) ((DyadHomeo.iterPow DyadHomeo.genX (2 * 2 ^ j)).fwd x)) := by
  have hwf := mutualBinaryCombDAG_wf kA kB k; have hlen := mutualBinaryCombDAG_length kA kB k
  have hpro := evalDAG_prologue _ hwf (by omega) (mbDAG_getD_pro kA kB k)
  intro j; induction j with
  | zero => intro _; exact ⟨hpro.2.2.2.2.2.1, hpro.2.2.2.2.2.2⟩
  | succ m ih =>
    intro hm; have hih := ih (by omega); have h2 : 2 * 2 ^ (m + 1) = 2 * 2 ^ m + 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    constructor
    · intro x; dsimp only [mbXGate]; rw [evalDAG_unfold _ hwf (11 + 2 * m) (by omega), mbDAG_getD_shX kA kB k m hm]; dsimp only [DyadHomeo.comp]; rw [h2]
      exact Dyad.eqv_trans (hih.1 _) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx _).congr (hih.1 x)) (Dyad.eqv_symm (DyadHomeo.iterPow_add DyadHomeo.genx _ _ x)))
    · intro x; dsimp only [mbInvXGate]; rw [evalDAG_unfold _ hwf (12 + 2 * m) (by omega), mbDAG_getD_shIX kA kB k m hm]; dsimp only [DyadHomeo.comp]; rw [h2]
      exact Dyad.eqv_trans (hih.2 _) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX _).congr (hih.2 x)) (Dyad.eqv_symm (DyadHomeo.iterPow_add DyadHomeo.genX _ _ x)))
theorem evalSLPHo_mutualBinary_prefix (kA kB : BaseGermKind) (j i : Nat) (hi : i < 2 * j + 2) :
    evalSLPHo (mutualBinarySLPAux kA kB (j + 1)) i = evalSLPHo (mutualBinarySLPAux kA kB j) i := by
  have hwfS := (mutualBinarySLPAux_wf_and_meta kA kB (j + 1)).1; have hwfJ := (mutualBinarySLPAux_wf_and_meta kA kB j).1
  have hszS := mutualBinarySLPAux_size kA kB (j + 1); have hszJ := mutualBinarySLPAux_size kA kB j
  induction i using Nat.strongRecOn with
  | ind idx ih =>
    rw [evalSLPHo_unfold _ hwfS idx (by rw [hszS]; omega), evalSLPHo_unfold _ hwfJ idx (by rw [hszJ]; omega), mutualBinarySLPAux_prefix kA kB j idx hi]
    have hgi := hwfJ idx (by rw [hszJ]; omega)
    cases hgd : (mutualBinarySLPAux kA kB j).getD idx (.base .bPos) with
    | base _ => rfl
    | disjShiftComp a b δ _ => rw [hgd] at hgi; dsimp only at hgi ⊢; rw [ih a hgi.1 (by omega), ih b hgi.2.1 (by omega)]
theorem evalDAG_mutualBinary_eq_slp (kA kB : BaseGermKind) (k : Nat) :
    ∀ j, j ≤ k →
      (∀ x, Dyad.Eqv ((evalDAG (mutualBinaryCombDAG kA kB k) (mbAGate kA k j)).fwd x) ((evalSLPHo (mutualBinarySLPAux kA kB j) (2 * j)).fwd x)) ∧
      (∀ x, Dyad.Eqv ((evalDAG (mutualBinaryCombDAG kA kB k) (if kA = kB then mbAGate kA k j else mbBGate kB k j)).fwd x)
                     ((evalSLPHo (mutualBinarySLPAux kA kB j) (2 * j + 1)).fwd x)) := by
  have hwf := mutualBinaryCombDAG_wf kA kB k; have hlen := mutualBinaryCombDAG_length kA kB k
  have hpro := evalDAG_prologue _ hwf (by omega) (mbDAG_getD_pro kA kB k)
  have hsh := evalDAG_mutualBinary_shifts kA kB k
  have hBaseEq : ∀ kb : BaseGermKind, evalDAG (mutualBinaryCombDAG kA kB k) (baseGermGate kb) = evalBaseGerm kb := fun kb => by
    cases kb; exact hpro.2.2.1; exact hpro.2.2.2.1; exact hpro.2.2.2.2.1
  intro j; induction j with
  | zero =>
    intro _; dsimp only [mbAGate, mbBGate]
    refine ⟨fun x => by rw [hBaseEq kA]; exact Dyad.eqv_refl _, fun x => ?_⟩
    by_cases he : kA = kB
    · subst he; simp [hBaseEq kA]; exact Dyad.eqv_refl _
    · simp [he, hBaseEq kB]; exact Dyad.eqv_refl _
  | succ m ih =>
    intro hm; have hih := ih (by omega); have hshM := hsh m (by omega)
    have hmbM := mutualBinarySLPAux_wf_and_meta kA kB m
    have hwfS := (mutualBinarySLPAux_wf_and_meta kA kB (m + 1)).1; have hszS := mutualBinarySLPAux_size kA kB (m + 1)
    let b := 11 + 2 * k + 6 * m
    have hStepA : ∀ x, Dyad.Eqv ((evalDAG (mutualBinaryCombDAG kA kB k) (b + 2)).fwd x)
        ((evalSLPHo (mutualBinarySLPAux kA kB (m + 1)) (2 * (m + 1))).fwd x) := by
      intro x
      rw [evalDAG_unfold _ hwf (b + 2) (by omega), mbDAG_getD_c2 kA kB k m hm]; dsimp only [DyadHomeo.comp]
      rw [evalDAG_unfold _ hwf (b + 1) (by omega), mbDAG_getD_c1 kA kB k m hm]; dsimp only [DyadHomeo.comp]
      rw [evalDAG_unfold _ hwf b (by omega), mbDAG_getD_c0 kA kB k m hm]; dsimp only [DyadHomeo.comp]
      rw [evalSLPHo_unfold _ hwfS (2 * (m + 1)) (by rw [hszS]; omega), mutualBinarySLPAux_topA kA kB m]
      dsimp only [DyadHomeo.comp, slotConj, DyadHomeo.conj]
      rw [evalSLPHo_mutualBinary_prefix kA kB m (2 * m) (by omega), evalSLPHo_mutualBinary_prefix kA kB m (2 * m + 1) (by omega), hmbM.2.1]
      exact Dyad.eqv_trans (hshM.1 _) ((DyadHomeo.iterPow DyadHomeo.genx _).congr
        (Dyad.eqv_trans (hih.2 _) ((evalSLPHo _ (2 * m + 1)).congr (Dyad.eqv_trans (hshM.2 _) ((DyadHomeo.iterPow DyadHomeo.genX _).congr (hih.1 x))))))
    refine ⟨hStepA, ?_⟩
    by_cases he : kA = kB
    · subst he; simp only [↓reduceIte]; intro x
      have hABeq : ∀ n z, Dyad.Eqv ((evalSLPHo (mutualBinarySLPAux kA kA n) (2 * n)).fwd z)
                                   ((evalSLPHo (mutualBinarySLPAux kA kA n) (2 * n + 1)).fwd z) := by
        intro n; induction n with
        | zero => intro _; exact Dyad.eqv_refl _
        | succ r ihr =>
          intro z; have hwfR := (mutualBinarySLPAux_wf_and_meta kA kA (r + 1)).1; have hszR := mutualBinarySLPAux_size kA kA (r + 1)
          rw [evalSLPHo_unfold _ hwfR (2 * (r + 1)) (by rw [hszR]; omega), mutualBinarySLPAux_topA kA kA r,
              evalSLPHo_unfold _ hwfR (2 * (r + 1) + 1) (by rw [hszR]; omega), mutualBinarySLPAux_topB kA kA r]
          dsimp only [DyadHomeo.comp, slotConj, DyadHomeo.conj]
          rw [evalSLPHo_mutualBinary_prefix kA kA r (2 * r) (by omega), evalSLPHo_mutualBinary_prefix kA kA r (2 * r + 1) (by omega)]
          exact (DyadHomeo.iterPow DyadHomeo.genx _).congr (Dyad.eqv_trans (Dyad.eqv_symm (ihr _))
            ((evalSLPHo _ (2 * r)).congr ((DyadHomeo.iterPow DyadHomeo.genX _).congr (ihr z))))
      exact Dyad.eqv_trans (hStepA x) (hABeq (m + 1) x)
    · simp only [he, ↓reduceIte]; intro x; dsimp only [mbBGate]
      rw [evalDAG_unfold _ hwf (b + 5) (by omega), mbDAG_getD_c5 kA kB k m hm, if_neg he]; dsimp only [DyadHomeo.comp]
      rw [evalDAG_unfold _ hwf (b + 4) (by omega), mbDAG_getD_c4 kA kB k m hm]; dsimp only [DyadHomeo.comp]
      rw [evalDAG_unfold _ hwf (b + 3) (by omega), mbDAG_getD_c3 kA kB k m hm]; dsimp only [DyadHomeo.comp]
      rw [evalSLPHo_unfold _ hwfS (2 * (m + 1) + 1) (by rw [hszS]; omega), mutualBinarySLPAux_topB kA kB m]
      dsimp only [DyadHomeo.comp, slotConj, DyadHomeo.conj]
      rw [evalSLPHo_mutualBinary_prefix kA kB m (2 * m) (by omega), evalSLPHo_mutualBinary_prefix kA kB m (2 * m + 1) (by omega), hmbM.2.1]
      have hihB := hih.2 x; simp only [he, ↓reduceIte] at hihB
      exact Dyad.eqv_trans (hshM.1 _) ((DyadHomeo.iterPow DyadHomeo.genx _).congr
        (Dyad.eqv_trans (hih.1 _) ((evalSLPHo _ (2 * m)).congr (Dyad.eqv_trans (hshM.2 _) ((DyadHomeo.iterPow DyadHomeo.genX _).congr hihB)))))
theorem evalDAG_mutualBinary_step_iter (kA kB : BaseGermKind) (k : Nat) :
    let dag := mutualBinaryCombDAG kA kB k
    let slp := mutualBinarySLPAux kA kB k
    let Fstep := DyadHomeo.comp (evalSLPHo slp (2 * k)) (DyadHomeo.iterPow DyadHomeo.genx 2)
    (∀ x, Dyad.Eqv ((evalDAG dag (mbStepGate k)).fwd x) (Fstep.fwd x)) ∧
    (∀ j, j ≤ k → ∀ x, Dyad.Eqv ((evalDAG dag (mbIterGate k j)).fwd x) ((DyadHomeo.iterPow Fstep (2 ^ j)).fwd x)) := by
  dsimp only; have hwf := mutualBinaryCombDAG_wf kA kB k; have hlen := mutualBinaryCombDAG_length kA kB k
  have hpro := evalDAG_prologue _ hwf (by omega) (mbDAG_getD_pro kA kB k)
  have hStep : ∀ x, Dyad.Eqv ((evalDAG (mutualBinaryCombDAG kA kB k) (mbStepGate k)).fwd x)
      ((DyadHomeo.comp (evalSLPHo (mutualBinarySLPAux kA kB k) (2 * k)) (DyadHomeo.iterPow DyadHomeo.genx 2)).fwd x) := fun x => by
    rw [evalDAG_unfold _ hwf (mbStepGate k) (by unfold mbStepGate; omega), mbDAG_getD_step kA kB k]; dsimp only [DyadHomeo.comp]
    exact Dyad.eqv_trans (hpro.2.2.2.2.2.1 _) ((DyadHomeo.iterPow DyadHomeo.genx 2).congr ((evalDAG_mutualBinary_eq_slp kA kB k k (Nat.le_refl k)).1 x))
  refine ⟨hStep, ?_⟩
  intro j; induction j with
  | zero => intro _ x; exact hStep x
  | succ m ih =>
    intro hm x; have hih := ih (by omega)
    rw [evalDAG_unfold _ hwf (mbIterGate k (m + 1)) (by rw [hlen]; dsimp only [mbIterGate, mbStepGate]; omega), mbDAG_getD_iter kA kB k m hm]
    dsimp only [DyadHomeo.comp]; rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [Nat.pow_succ]; omega]
    exact Dyad.eqv_trans (hih _) (Dyad.eqv_trans ((DyadHomeo.iterPow _ (2 ^ m)).congr (hih x)) (Dyad.eqv_symm (DyadHomeo.iterPow_add _ (2 ^ m) (2 ^ m) x)))
theorem findCoveringPiece_none_of_all_not {pcs : List MergedBitPiece} {x : Dyad}
    (h : ∀ pc ∈ pcs, ¬ pc.InDom x) : findCoveringPiece pcs x = none := by
  induction pcs with
  | nil => rfl
  | cons hd tl ih =>
    unfold findCoveringPiece
    cases hb : hd.inDomBool x with
    | true => exact False.elim (h hd (List.Mem.head tl) ((MergedBitPiece.inDomBool_true_iff hd x).mp hb))
    | false => simp only [Bool.false_eq_true, ite_false]; exact ih (fun pc hm => h pc (List.Mem.tail hd hm))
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
      | id | genx | genX => unfold insertAt; simp [hne]
      | lift u =>
        rw [hgd] at hg; dsimp only at hg ⊢; cases Dyad.leb x Dyad.one <;> unfold insertAt <;> simp [hne]
        exact ih c u (Dyad.subOne x) w (Nat.lt_trans hg hv) (by omega)
      | cat u u' =>
        rw [hgd] at hg; dsimp only at hg ⊢; unfold insertAt; simp [hne]
        rw [ih _ u' _ w (Nat.lt_trans hg.2 hv) (by omega), ih c u x w (Nat.lt_trans hg.1 hv) (by omega)]
theorem evalFlatDAG_cat_miss (dag : List DAGGate) (f : Nat) (c : DAGCache) (v u w : Nat) (x : Dyad)
    (hmiss : findCoveringPiece (c v) x = none) (hgd : dag.getD v .id = .cat u w) :
    evalFlatDAG dag (f + 1) c v x =
      let r1 := evalFlatDAG dag f c u x; let r2 := evalFlatDAG dag f r1.cache w r1.out
      let pc := MergedBitPiece.comp r1.piece r2.piece
      ⟨pc, pc.apply x, insertAt r2.cache v pc, r1.ops + r2.ops + 1, r1.misses + r2.misses + 1⟩ := by
  conv => lhs; unfold evalFlatDAG
  rw [hmiss, hgd]

/-- **UNIVERSAL `Ω(iterCnt)` FLAT `RangeTable` LOWER BOUND OVER ANY ITERATION TOWER**
    (Simultaneously proves `Ω(2^k)` on `homog`, `thueMorse`, `signedBflw`, AND `Ω(Fib(k))` on `fib`!). -/
theorem evalFlatDAG_iterTower_exp_lower
    (dag : List DAGGate) (hwf : DAGWF dag)
    (slp : Array PieceSLPGate) (hwfS : PieceSLPWF slp)
    (gS : Nat) (hgS : gS < slp.size) (hpk : (slpGateMeta slp gS).packed = true)
    (stepG : Nat) (hStepLt : stepG < dag.length)
    (hStepSem : ∀ x, Dyad.Eqv ((evalDAG dag stepG).fwd x)
                              ((DyadHomeo.comp (evalSLPHo slp gS) (DyadHomeo.iterPow DyadHomeo.genx 2)).fwd x))
    (iterG iterCnt : Nat → Nat) (topIdx : Nat)
    (hTower : ∀ idx, idx ≤ topIdx →
      stepG ≤ iterG idx ∧ iterG idx < dag.length ∧ 1 ≤ iterCnt idx ∧
      ((iterG idx = stepG ∧ iterCnt idx = 1) ∨
       (∃ a b, a < idx ∧ b < idx ∧ iterG a < iterG idx ∧ iterG b < iterG idx ∧
               dag.getD (iterG idx) .id = .cat (iterG a) (iterG b) ∧ iterCnt idx = iterCnt a + iterCnt b)))
    (hCntLe : iterCnt topIdx ≤ (slpGateMeta slp gS).count) (d0 : Nat)
    (hSafe : (2 : Int) ≤ (d0 : Int) + (slpGateMeta slp gS).minPref) :
    let rFlat := evalFlatDAG dag dag.length emptyCache (iterG topIdx) (germSlotDyad 0 d0)
    let ps := slpPrefixSummary slp gS (iterCnt topIdx)
    Dyad.Eqv rFlat.out (germSlotDyad (iterCnt topIdx) (Int.toNat ((d0 : Int) + ps.netDelta))) ∧
    iterCnt topIdx ≤ (rFlat.cache stepG).length ∧ iterCnt topIdx ≤ maxWidth rFlat.cache dag.length ∧
    iterCnt topIdx ≤ rFlat.ops ∧ iterCnt topIdx ≤ rFlat.misses := by
  dsimp only
  let total := (slpGateMeta slp gS).count
  have hspFull := (slpPrefixSummary_spec slp hwfS gS hgS).1
  have hSafeN : (2 : Int) ≤ (d0 : Int) + (naiveSummary (slotKind slp gS) total).minPref := by
    have h1 := hspFull.2.2.2.2; unfold metaToSummary at h1; dsimp only at h1; dsimp only [total]; rw [← h1]; exact hSafe
  let pt (r : Nat) : Dyad := germSlotDyad r (Int.toNat ((d0 : Int) + (naiveSummary (slotKind slp gS) r).netDelta))
  have hDepthGe2 : ∀ r, r ≤ total → 2 ≤ Int.toNat ((d0 : Int) + (naiveSummary (slotKind slp gS) r).netDelta) := fun r hr => by
    have hm := naiveSummary_minPref_le_netDelta (slotKind slp gS) total r hr
    have hcoe : (Int.toNat ((d0 : Int) + (naiveSummary (slotKind slp gS) r).netDelta) : Int) =
                (d0 : Int) + (naiveSummary (slotKind slp gS) r).netDelta := Int.toNat_of_nonneg (by omega)
    omega
  have hPtPos : ∀ r, r ≤ total → Dyad.Lt Dyad.zero (pt r) := fun r hr =>
    Dyad.lt_trans ((Dyad.ofNat_lt_iff 0 (2 * r + 2)).mpr (by omega)) (germSlotDyad_bounds r _ (by have := hDepthGe2 r hr; omega)).1
  have hStepPt : ∀ r, r < total → Dyad.Eqv ((evalDAG dag stepG).fwd (pt r)) (pt (r + 1)) := fun r hr => by
    have h2 := evalSLPHo_step_germSlot slp hwfS gS hgS hpk r hr _ (hDepthGe2 r (by omega))
    have hm := naiveSummary_minPref_le_netDelta (slotKind slp gS) total r (by omega)
    have hcoe : (Int.toNat ((d0 : Int) + (naiveSummary (slotKind slp gS) r).netDelta) : Int) =
                (d0 : Int) + (naiveSummary (slotKind slp gS) r).netDelta := Int.toNat_of_nonneg (by omega)
    have hne : Int.toNat ((Int.toNat ((d0 : Int) + (naiveSummary (slotKind slp gS) r).netDelta) : Int) + baseGermDelta (slotKind slp gS r)) =
               Int.toNat ((d0 : Int) + (naiveSummary (slotKind slp gS) (r + 1)).netDelta) := by
      rw [hcoe]; exact congrArg Int.toNat (Int.add_assoc _ _ _)
    rw [hne] at h2; exact Dyad.eqv_trans (hStepSem (pt r)) h2
  let Uncached (c : DAGCache) (r0 : Nat) : Prop :=
    ∀ idx, idx ≤ topIdx → ∀ pc ∈ c (iterG idx), ∀ i, r0 ≤ i → i < total → ¬ pc.InDom (pt i)
  have hInd : ∀ idx, idx ≤ topIdx → ∀ fuel r c x,
      iterG idx < fuel → r + iterCnt idx ≤ total → Dyad.Eqv x (pt r) → CacheSound dag c → Uncached c r →
      let res := evalFlatDAG dag fuel c (iterG idx) x
      Dyad.Eqv res.out (pt (r + iterCnt idx)) ∧ (∀ i, r < i → i < total → ¬ res.piece.InDom (pt i)) ∧
      (∀ i, i < iterCnt idx → ∃ pc ∈ res.cache stepG, pc.InDom (pt (r + i))) ∧
      iterCnt idx ≤ res.ops ∧ iterCnt idx ≤ res.misses ∧
      CacheSound dag res.cache ∧ CacheExtends c res.cache ∧ Uncached res.cache (r + iterCnt idx) := by
    intro idx; induction idx using Nat.strongRecOn with
    | ind j ih =>
      intro hj fuel r c x hfl hr hxeq hc hunc
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ hfl)
      | succ f =>
        rcases hTower j hj with ⟨hgeS, hltD, _, hcase⟩
        have hxpos : Dyad.Lt Dyad.zero x := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hxeq)).mp (hPtPos r (by omega))
        have hmiss : findCoveringPiece (c (iterG j)) x = none :=
          findCoveringPiece_none_of_all_not (fun pc hm hd => hunc j hj pc hm r (Nat.le_refl r) (by omega) ((pc.inDom_congr hxeq).mp hd))
        cases hcase with
        | inl hBase =>
          rcases hBase with ⟨hEqS, hCnt1⟩
          have hsp := evalFlatDAG_spec dag hwf (f + 1) c (iterG j) x hltD hfl hc hxpos; dsimp only at hsp ⊢
          let res := evalFlatDAG dag (f + 1) c (iterG j) x
          have hout : Dyad.Eqv res.out (pt (r + iterCnt j)) := by
            rw [hCnt1]; exact Dyad.eqv_trans (by rw [← hEqS]; exact hsp.2.2.1) (Dyad.eqv_trans ((evalDAG dag stepG).congr hxeq) (hStepPt r (by omega)))
          have hno2 : ∀ i, r < i → i < total → ¬ res.piece.InDom (pt i) := fun i hri hit hd =>
            packedSLPStep_no_piece_covers_two_orbitPts slp hwfS gS hgS hpk (evalDAG dag stepG) hStepSem
              r i _ _ hri hit (by have := hDepthGe2 r (by omega); omega) (hDepthGe2 i (by omega))
              res.piece (by rw [← hEqS]; exact hsp.1) ((res.piece.inDom_congr hxeq).mp hsp.2.1) hd
          have hcov : ∀ i, i < iterCnt j → ∃ pc ∈ res.cache stepG, pc.InDom (pt (r + i)) := fun i hi => by
            have hi0 : i = 0 := by omega
            subst hi0; rw [Nat.add_zero]
            exact ⟨res.piece, by rw [← hEqS]; exact hsp.2.2.2.2.2.1, (res.piece.inDom_congr hxeq).mp hsp.2.1⟩
          have hmis1 : 1 ≤ res.misses := by
            dsimp only [res]; unfold evalFlatDAG; rw [hmiss]; dsimp only
            cases dag.getD (iterG j) .id with | lift _ => cases Dyad.leb x Dyad.one <;> simp | _ => dsimp only; omega
          have hunc' : Uncached res.cache (r + iterCnt j) := by
            intro j' hj' pc hmem i hi hit hdom
            by_cases hgt : stepG < iterG j'
            · rw [evalFlatDAG_preserves_gt dag hwf (f + 1) c (iterG j) x (iterG j') hltD (by rw [hEqS]; exact hgt)] at hmem
              exact hunc j' hj' pc hmem i (by omega) hit hdom
            · have heq' : iterG j' = stepG := by have := (hTower j' hj').1; omega
              rw [heq'] at hmem
              have hStepMiss : res.cache stepG = res.piece :: c stepG := by
                dsimp only [res]; unfold evalFlatDAG; rw [hmiss]; have hgf := hwf (iterG j) hltD
                cases hgd : dag.getD (iterG j) .id with
                | id | genx | genX => unfold insertAt; rw [hEqS]; simp
                | lift u =>
                  rw [hgd] at hgf; dsimp only at hgf ⊢; cases Dyad.leb x Dyad.one
                  · simp only [Bool.false_eq_true, ite_false]; unfold insertAt; rw [hEqS]; simp only [ite_true]
                    rw [evalFlatDAG_preserves_gt dag hwf f c u (Dyad.subOne x) stepG (Nat.lt_trans hgf hltD) (by omega)]
                  · unfold insertAt; rw [hEqS]; simp
                | cat u w =>
                  rw [hgd] at hgf; dsimp only at hgf ⊢; unfold insertAt; rw [hEqS]; simp only [ite_true]
                  rw [evalFlatDAG_preserves_gt dag hwf f _ w _ stepG (Nat.lt_trans hgf.2 hltD) (by omega),
                      evalFlatDAG_preserves_gt dag hwf f c u x stepG (Nat.lt_trans hgf.1 hltD) (by omega)]
              rw [hStepMiss, List.mem_cons] at hmem
              cases hmem with
              | inl heqpc => subst heqpc; exact hno2 i (by omega) hit hdom
              | inr htail => exact hunc j hj pc (by rw [hEqS]; exact htail) i (by omega) hit hdom
          exact ⟨hout, hno2, hcov, by rw [hCnt1]; exact hsp.2.2.2.2.2.2.2.2, by rw [hCnt1]; exact hmis1, hsp.2.2.2.1, hsp.2.2.2.2.1, hunc'⟩
        | inr hCat =>
          rcases hCat with ⟨a, b, ha, hb, hGa, hGb, hgd, hSum⟩
          have hunf := evalFlatDAG_cat_miss dag f c (iterG j) (iterG a) (iterG b) x hmiss hgd
          rcases ih a ha (by omega) f r c x (by omega) (by omega) hxeq hc hunc with ⟨hout1, hno1, hcov1, hops1, hmis1, hc1, _, hunc1⟩
          let r1 := evalFlatDAG dag f c (iterG a) x
          rcases ih b hb (by omega) f (r + iterCnt a) r1.cache r1.out (by omega) (by omega) hout1 hc1 hunc1 with ⟨hout2, _, hcov2, hops2, hmis2, _, hext2, hunc2⟩
          let r2 := evalFlatDAG dag f r1.cache (iterG b) r1.out
          have hsp := evalFlatDAG_spec dag hwf (f + 1) c (iterG j) x hltD hfl hc hxpos
          have hsp1 := evalFlatDAG_spec dag hwf f c (iterG a) x (Nat.lt_trans hGa hltD) (by omega) hc hxpos
          have hsp2 := evalFlatDAG_spec dag hwf f r1.cache (iterG b) r1.out (Nat.lt_trans hGb hltD) (by omega) hc1
            ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout1)).mp (hPtPos (r + iterCnt a) (by omega)))
          let res := evalFlatDAG dag (f + 1) c (iterG j) x
          have hout : Dyad.Eqv res.out (pt (r + iterCnt j)) := by
            rw [hSum, ← Nat.add_assoc]; have h1 := hsp.2.2.1; rw [evalDAG_unfold dag hwf (iterG j) hltD, hgd] at h1
            exact Dyad.eqv_trans h1 (Dyad.eqv_trans ((evalDAG dag (iterG b)).congr (Dyad.eqv_symm hsp1.2.2.1))
              (Dyad.eqv_trans (Dyad.eqv_symm hsp2.2.2.1) hout2))
          have hno2 : ∀ i, r < i → i < total → ¬ res.piece.InDom (pt i) := fun i hri hit hd => by
            dsimp only [res] at hd; rw [hunf] at hd; dsimp only at hd
            exact hno1 i hri hit ((MergedBitPiece.comp_inDom_iff r1.piece r2.piece (pt i)).mp hd).1
          have hcov : ∀ i, i < iterCnt j → ∃ pc ∈ res.cache stepG, pc.InDom (pt (r + i)) := fun i hi => by
            dsimp only [res]; rw [hunf]; dsimp only
            by_cases hia : i < iterCnt a
            · rcases hcov1 i hia with ⟨pc, hm1, hd1⟩; exact ⟨pc, cacheExtends_insertAt r2.cache (iterG j) _ stepG pc (hext2 stepG pc hm1), hd1⟩
            · rcases hcov2 (i - iterCnt a) (by omega) with ⟨pc, hm2, hd2⟩
              rw [show r + iterCnt a + (i - iterCnt a) = r + i by omega] at hd2
              exact ⟨pc, cacheExtends_insertAt r2.cache (iterG j) _ stepG pc hm2, hd2⟩
          have hunc' : Uncached res.cache (r + iterCnt j) := by
            intro j' hj' pc hmem i hi hit hd; dsimp only [res] at hmem; rw [hunf] at hmem; dsimp only at hmem; unfold insertAt at hmem
            have hrew : r + iterCnt a + iterCnt b = r + iterCnt j := by omega
            by_cases heq : iterG j' = iterG j
            · rw [heq] at hmem; simp only [ite_true, List.mem_cons] at hmem
              cases hmem with
              | inl heqpc => rw [← (by dsimp only [res]; rw [hunf] : res.piece = MergedBitPiece.comp r1.piece r2.piece)] at heqpc; subst heqpc; exact hno2 i (by omega) hit hd
              | inr htail => rw [← heq] at htail; rw [← hrew] at hi; exact hunc2 j' hj' pc htail i hi hit hd
            · simp only [heq, ite_false] at hmem; rw [← hrew] at hi; exact hunc2 j' hj' pc hmem i hi hit hd
          exact ⟨hout, hno2, hcov, by rw [hunf]; dsimp only; dsimp only [r1] at hops2; omega,
                 by rw [hunf]; dsimp only; dsimp only [r1] at hmis2; omega, hsp.2.2.2.1, hsp.2.2.2.2.1, hunc'⟩
  have hPt0 : Dyad.Eqv (germSlotDyad 0 d0) (pt 0) := by
    dsimp only [pt]; unfold naiveSummary emptySummary; dsimp only; rw [show Int.toNat ((d0 : Int) + 0) = d0 by omega]; exact Dyad.eqv_refl _
  rcases hInd topIdx (Nat.le_refl topIdx) dag.length 0 emptyCache (germSlotDyad 0 d0)
    (hTower topIdx (Nat.le_refl topIdx)).2.1 (by omega) hPt0 (cacheSound_empty dag) (fun _ _ _ hm => by cases hm) with
    ⟨hout, _, hcov, hops, hmis, hcEnd, _, _⟩
  rw [Nat.zero_add] at hout; dsimp only [pt] at hout; rw [← ((slpPrefixSummary_spec slp hwfS gS hgS).2 (iterCnt topIdx) hCntLe).1.2.2.2.1] at hout
  have hLenStep : iterCnt topIdx ≤ ((evalFlatDAG dag dag.length emptyCache (iterG topIdx) (germSlotDyad 0 d0)).cache stepG).length := by
    apply list_length_ge_of_disjoint_covers _ (fun pc i => pc.inDomBool (pt i)) (iterCnt topIdx)
    · intro pc hmem i j hij hjlt hci hcj
      exact packedSLPStep_no_piece_covers_two_orbitPts slp hwfS gS hgS hpk (evalDAG dag stepG) hStepSem
        i j _ _ hij (by omega) (by have := hDepthGe2 i (by omega); omega) (hDepthGe2 j (by omega))
        pc (hcEnd stepG hStepLt pc hmem) ((MergedBitPiece.inDomBool_true_iff pc (pt i)).mp hci) ((MergedBitPiece.inDomBool_true_iff pc (pt j)).mp hcj)
    · intro i hi; rcases hcov i hi with ⟨pc, hmem, hdom⟩; rw [Nat.zero_add] at hdom
      exact ⟨pc, hmem, (MergedBitPiece.inDomBool_true_iff pc (pt i)).mpr hdom⟩
  exact ⟨hout, hLenStep, Nat.le_trans hLenStep (width_le_maxWidth _ dag.length stepG hStepLt), hops, hmis⟩

/-- **UNCONDITIONAL `Ω(2^k)` FLAT `RangeTable` LOWER BOUND ON `mutualBinaryCombDAG kA kB k`**. -/
theorem flatDAG_mutualBinary_exp_lower (kA kB : BaseGermKind) (k d0 : Nat)
    (hSafe : (2 : Int) ≤ (d0 : Int) + (slpGateMeta (mutualBinarySLPAux kA kB k) (2 * k)).minPref) :
    let dag := mutualBinaryCombDAG kA kB k
    let slp := mutualBinarySLPAux kA kB k
    let rFlat := evalFlatDAG dag dag.length emptyCache (mbIterGate k k) (germSlotDyad 0 d0)
    Dyad.Eqv rFlat.out (germSlotDyad (2 ^ k) (Int.toNat ((d0 : Int) + (slpGateMeta slp (2 * k)).netDelta))) ∧
    2 ^ k ≤ (rFlat.cache (mbStepGate k)).length ∧ 2 ^ k ≤ maxWidth rFlat.cache dag.length ∧
    2 ^ k ≤ rFlat.ops ∧ 2 ^ k ≤ rFlat.misses := by
  dsimp only; have hlen := mutualBinaryCombDAG_length kA kB k; have hmb := mutualBinarySLPAux_wf_and_meta kA kB k
  have hTow := evalFlatDAG_iterTower_exp_lower (mutualBinaryCombDAG kA kB k) (mutualBinaryCombDAG_wf kA kB k)
    (mutualBinarySLPAux kA kB k) hmb.1 (2 * k) (by rw [mutualBinarySLPAux_size]; omega) hmb.2.2.2.2.2.1
    (mbStepGate k) (by rw [hlen]; unfold mbStepGate; omega) (evalDAG_mutualBinary_step_iter kA kB k).1
    (mbIterGate k) (fun j => 2 ^ j) k
    (fun idx hidx => ⟨by cases idx <;> dsimp [mbIterGate, mbStepGate] <;> omega,
      by rw [hlen]; cases idx <;> dsimp [mbIterGate, mbStepGate] <;> omega, Nat.two_pow_pos idx,
      match idx with
      | 0 => Or.inl ⟨rfl, rfl⟩
      | m + 1 => Or.inr ⟨m, m, Nat.lt_succ_self m, Nat.lt_succ_self m,
          by cases m <;> dsimp [mbIterGate, mbStepGate] <;> omega, by cases m <;> dsimp [mbIterGate, mbStepGate] <;> omega,
          mbDAG_getD_iter kA kB k m hidx, by dsimp only; rw [Nat.pow_succ]; omega⟩⟩)
    (by rw [hmb.2.1]; exact Nat.le_refl _) d0 hSafe
  have hps : (slpPrefixSummary (mutualBinarySLPAux kA kB k) (2 * k) (2 ^ k)).netDelta =
             (slpGateMeta (mutualBinarySLPAux kA kB k) (2 * k)).netDelta := by
    unfold slpPrefixSummary slpPrefixSummaryAux
    rw [if_neg (by have := Nat.two_pow_pos k; omega), if_pos (by rw [hmb.2.1]; exact Nat.le_refl _)]; rfl
  dsimp only at hTow; rw [hps] at hTow; exact hTow

/-- **APERIODIC FIBONACCI `(6 * (k - 2) + 12)`-GATE WIRE DAG (`fibCombDAG k`)**. -/
def fXGate : Nat → Nat | 0 => 9 | 1 => 9 | j + 2 => 11 + 2 * j
def fInvXGate : Nat → Nat | 0 => 10 | 1 => 10 | j + 2 => 12 + 2 * j
def fCombGate (m : Nat) : Nat → Nat | 0 => 4 | 1 => 5 | j + 2 => 11 + 2 * m + 3 * j + 2
def fStepGate (m : Nat) : Nat := 11 + 5 * m
def fIterGate (m : Nat) : Nat → Nat | 0 => fStepGate m | 1 => fStepGate m | j + 2 => fStepGate m + j + 1
def fibGate (m i : Nat) : DAGGate :=
  if i < 11 then prologueGate i
  else if i < 11 + 2 * m then
    let d := i - 11; let j := d / 2
    if d % 2 = 0 then .cat (fXGate (j + 1)) (fXGate j) else .cat (fInvXGate (j + 1)) (fInvXGate j)
  else if i < 11 + 5 * m then
    let d := i - (11 + 2 * m); let j := d / 3; let r := d % 3
    let b := 11 + 2 * m + 3 * j
    if r = 0 then .cat (fInvXGate (j + 1)) (fCombGate m j)
    else if r = 1 then .cat b (fXGate (j + 1))
    else .cat (fCombGate m (j + 1)) (b + 1)
  else if i = 11 + 5 * m then .cat (fCombGate m (m + 1)) 9
  else let j := i - (11 + 5 * m + 1); .cat (fIterGate m (j + 1)) (fIterGate m j)
def fibCombDAGAux (m : Nat) : List DAGGate := buildList (fibGate m) (6 * m + 12)
def fibCombDAG (k : Nat) : List DAGGate := fibCombDAGAux (k - 2)
def fibCombRoot (k : Nat) : Nat := fIterGate (k - 2) (k - 1)
theorem fibCombDAGAux_length (m : Nat) : (fibCombDAGAux m).length = 6 * m + 12 := buildList_length _ _
theorem fibCombDAGAux_getD (m i : Nat) (hi : i < 6 * m + 12) :
    (fibCombDAGAux m).getD i .id = fibGate m i := buildList_getD (fibGate m) DAGGate.id (6 * m + 12) i hi
theorem fibDAG_getD_pro (m i : Nat) (hi : i < 11) : (fibCombDAGAux m).getD i .id = prologueGate i := by
  rw [fibCombDAGAux_getD m i (by omega)]; unfold fibGate; rw [if_pos hi]
theorem fibDAG_getD_shX (m j : Nat) (hj : j < m) :
    (fibCombDAGAux m).getD (11 + 2 * j) .id = .cat (fXGate (j + 1)) (fXGate j) := by
  rw [fibCombDAGAux_getD m _ (by omega)]; unfold fibGate
  rw [if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_pos (by omega), show (11 + 2 * j - 11) / 2 = j by omega]
theorem fibDAG_getD_shIX (m j : Nat) (hj : j < m) :
    (fibCombDAGAux m).getD (12 + 2 * j) .id = .cat (fInvXGate (j + 1)) (fInvXGate j) := by
  rw [fibCombDAGAux_getD m _ (by omega)]; unfold fibGate
  rw [if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_neg (by omega), show (12 + 2 * j - 11) / 2 = j by omega]
theorem fibDAG_getD_c0 (m j : Nat) (hj : j < m) :
    (fibCombDAGAux m).getD (11 + 2 * m + 3 * j) .id = .cat (fInvXGate (j + 1)) (fCombGate m j) := by
  rw [fibCombDAGAux_getD m _ (by omega)]; unfold fibGate
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_pos (by omega), show (11 + 2 * m + 3 * j - (11 + 2 * m)) / 3 = j by omega]
theorem fibDAG_getD_c1 (m j : Nat) (hj : j < m) :
    (fibCombDAGAux m).getD (11 + 2 * m + 3 * j + 1) .id = .cat (11 + 2 * m + 3 * j) (fXGate (j + 1)) := by
  rw [fibCombDAGAux_getD m _ (by omega)]; unfold fibGate
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_neg (by omega), if_pos (by omega), show (11 + 2 * m + 3 * j + 1 - (11 + 2 * m)) / 3 = j by omega]
theorem fibDAG_getD_c2 (m j : Nat) (hj : j < m) :
    (fibCombDAGAux m).getD (11 + 2 * m + 3 * j + 2) .id = .cat (fCombGate m (j + 1)) (11 + 2 * m + 3 * j + 1) := by
  rw [fibCombDAGAux_getD m _ (by omega)]; unfold fibGate
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only
  rw [if_neg (by omega), if_neg (by omega), show (11 + 2 * m + 3 * j + 2 - (11 + 2 * m)) / 3 = j by omega]
theorem fibDAG_getD_step (m : Nat) : (fibCombDAGAux m).getD (fStepGate m) .id = .cat (fCombGate m (m + 1)) 9 := by
  rw [fibCombDAGAux_getD m _ (by unfold fStepGate; omega)]
  unfold fibGate fStepGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
theorem fibDAG_getD_iter (m j : Nat) (hj : j < m) :
    (fibCombDAGAux m).getD (fIterGate m (j + 2)) .id = .cat (fIterGate m (j + 1)) (fIterGate m j) := by
  rw [fibCombDAGAux_getD m _ (by dsimp only [fIterGate, fStepGate]; omega)]
  dsimp only [fIterGate, fStepGate]; unfold fibGate
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; dsimp only
  rw [show 11 + 5 * m + j + 1 - (11 + 5 * m + 1) = j by omega]; rfl
theorem fXGate_lt (j : Nat) : fXGate j < 11 + 2 * (j - 1) := by
  cases j with | zero => decide | succ n => cases n with | zero => decide | succ _ => dsimp [fXGate]; omega
theorem fInvXGate_lt (j : Nat) : fInvXGate j < 11 + 2 * (j - 1) := by
  cases j with | zero => decide | succ n => cases n with | zero => decide | succ _ => dsimp [fInvXGate]; omega
theorem fCombGate_lt (m j : Nat) : fCombGate m j < 11 + 2 * m + 3 * (j - 1) := by
  cases j with | zero => dsimp [fCombGate]; omega | succ n => cases n with | zero => dsimp [fCombGate]; omega | succ _ => dsimp [fCombGate]; omega
theorem fibCombDAGAux_wf (m : Nat) : DAGWF (fibCombDAGAux m) := by
  intro i hi; rw [fibCombDAGAux_length] at hi; rw [fibCombDAGAux_getD m i hi]; unfold fibGate
  by_cases h11 : i < 11
  · rw [if_pos h11]; match i with
    | 0 | 1 => trivial | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => dsimp only [prologueGate]; decide | _ + 11 => exact False.elim (by omega)
  · rw [if_neg h11]
    by_cases hsh : i < 11 + 2 * m
    · rw [if_pos hsh]; dsimp only
      have hdiv : 11 + 2 * ((i - 11) / 2) + (i - 11) % 2 = i := by clear hi hsh; omega
      have hX1 := fXGate_lt ((i - 11) / 2 + 1); have hX0 := fXGate_lt ((i - 11) / 2)
      have hI1 := fInvXGate_lt ((i - 11) / 2 + 1); have hI0 := fInvXGate_lt ((i - 11) / 2)
      have hrlt : (i - 11) % 2 < 2 := Nat.mod_lt _ (by decide)
      generalize (i - 11) % 2 = r at hdiv hrlt ⊢; generalize (i - 11) / 2 = j at hdiv hX1 hX0 hI1 hI0 ⊢
      clear hi h11 hsh
      match r, hrlt with
      | 0, _ => rw [if_pos rfl]; exact ⟨by omega, by omega⟩
      | 1, _ => rw [if_neg (by decide)]; exact ⟨by omega, by omega⟩
    · rw [if_neg hsh]
      by_cases hcb : i < 11 + 5 * m
      · rw [if_pos hcb]; dsimp only
        have hdiv : 11 + 2 * m + 3 * ((i - (11 + 2 * m)) / 3) + (i - (11 + 2 * m)) % 3 = i := by clear hi hcb; omega
        have hI1 := fInvXGate_lt ((i - (11 + 2 * m)) / 3 + 1); have hX1 := fXGate_lt ((i - (11 + 2 * m)) / 3 + 1)
        have hC0 := fCombGate_lt m ((i - (11 + 2 * m)) / 3); have hC1 := fCombGate_lt m ((i - (11 + 2 * m)) / 3 + 1)
        have hrlt : (i - (11 + 2 * m)) % 3 < 3 := Nat.mod_lt _ (by decide)
        generalize (i - (11 + 2 * m)) % 3 = r at hdiv hrlt ⊢; generalize (i - (11 + 2 * m)) / 3 = j at hdiv hI1 hX1 hC0 hC1 ⊢
        clear hi h11 hsh hcb
        match r, hrlt with
        | 0, _ => rw [if_pos rfl]; exact ⟨by omega, by omega⟩
        | 1, _ => rw [if_neg (by decide), if_pos rfl]; exact ⟨by omega, by omega⟩
        | 2, _ => rw [if_neg (by decide), if_neg (by decide)]; exact ⟨by omega, by omega⟩
      · rw [if_neg hcb]
        by_cases hst : i = 11 + 5 * m
        · rw [if_pos hst]; have := fCombGate_lt m (m + 1); exact ⟨by omega, by omega⟩
        · rw [if_neg hst]; dsimp only
          exact ⟨by cases h : i - (11 + 5 * m + 1) <;> dsimp [fIterGate, fStepGate] <;> omega,
                 by cases h : i - (11 + 5 * m + 1) with | zero => dsimp [fIterGate, fStepGate]; omega | succ n => cases n <;> dsimp [fIterGate, fStepGate] <;> omega⟩
theorem evalSLPHo_fib_prefix (j i : Nat) (hi : i < j + 2) :
    evalSLPHo (fibSLPAux (j + 1)) i = evalSLPHo (fibSLPAux j) i := by
  have hwfS := (fibSLPAux_wf_and_meta (j + 1)).1; have hwfJ := (fibSLPAux_wf_and_meta j).1
  have hszS := fibSLPAux_size (j + 1); have hszJ := fibSLPAux_size j
  induction i using Nat.strongRecOn with
  | ind idx ih =>
    rw [evalSLPHo_unfold _ hwfS idx (by rw [hszS]; omega), evalSLPHo_unfold _ hwfJ idx (by rw [hszJ]; omega), fibSLPAux_prefix j idx hi]
    have hgi := hwfJ idx (by rw [hszJ]; omega)
    cases hgd : (fibSLPAux j).getD idx (.base .bPos) with
    | base _ => rfl
    | disjShiftComp a b δ _ => rw [hgd] at hgi; dsimp only at hgi ⊢; rw [ih a hgi.1 (by omega), ih b hgi.2.1 (by omega)]
theorem evalSLPHo_fib_mono (m1 m2 i : Nat) (h12 : m1 ≤ m2) (hi : i < m1 + 2) :
    evalSLPHo (fibSLPAux m2) i = evalSLPHo (fibSLPAux m1) i := by
  induction h12 with
  | refl => rfl
  | @step n hmn ih => have : m1 ≤ n := hmn; exact (evalSLPHo_fib_prefix n i (by omega)).trans ih
theorem evalDAG_fib_shifts (m : Nat) :
    ∀ idx, idx ≤ m + 1 →
      (∀ x, Dyad.Eqv ((evalDAG (fibCombDAGAux m) (fXGate idx)).fwd x) ((DyadHomeo.iterPow DyadHomeo.genx (2 * fibNum (idx + 1))).fwd x)) ∧
      (∀ x, Dyad.Eqv ((evalDAG (fibCombDAGAux m) (fInvXGate idx)).fwd x) ((DyadHomeo.iterPow DyadHomeo.genX (2 * fibNum (idx + 1))).fwd x)) := by
  have hwf := fibCombDAGAux_wf m; have hlen := fibCombDAGAux_length m
  have hpro := evalDAG_prologue _ hwf (by omega) (fibDAG_getD_pro m)
  intro idx; induction idx using Nat.strongRecOn with
  | ind n ih =>
    intro hn; match n with
    | 0 | 1 => exact ⟨hpro.2.2.2.2.2.1, hpro.2.2.2.2.2.2⟩
    | j + 2 =>
      have ih1 := ih (j + 1) (by omega) (by omega); have ih0 := ih j (by omega) (by omega)
      have hfib : 2 * fibNum (j + 3) = 2 * fibNum (j + 2) + 2 * fibNum (j + 1) := by change 2 * (fibNum (j + 2) + fibNum (j + 1)) = _; omega
      constructor
      · intro x; dsimp only [fXGate]; rw [evalDAG_unfold _ hwf (11 + 2 * j) (by omega), fibDAG_getD_shX m j (by omega)]; dsimp only [DyadHomeo.comp]; rw [hfib]
        exact Dyad.eqv_trans (ih0.1 _) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx _).congr (ih1.1 x)) (Dyad.eqv_symm (DyadHomeo.iterPow_add DyadHomeo.genx _ _ x)))
      · intro x; dsimp only [fInvXGate]; rw [evalDAG_unfold _ hwf (12 + 2 * j) (by omega), fibDAG_getD_shIX m j (by omega)]; dsimp only [DyadHomeo.comp]; rw [hfib]
        exact Dyad.eqv_trans (ih0.2 _) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX _).congr (ih1.2 x)) (Dyad.eqv_symm (DyadHomeo.iterPow_add DyadHomeo.genX _ _ x)))
theorem evalDAG_fib_eq_slp (m : Nat) :
    ∀ idx, idx ≤ m + 1 →
      ∀ x, Dyad.Eqv ((evalDAG (fibCombDAGAux m) (fCombGate m idx)).fwd x) ((evalSLPHo (fibSLPAux m) idx).fwd x) := by
  have hwf := fibCombDAGAux_wf m; have hlen := fibCombDAGAux_length m
  have hpro := evalDAG_prologue _ hwf (by omega) (fibDAG_getD_pro m)
  have hsh := evalDAG_fib_shifts m
  intro idx; induction idx using Nat.strongRecOn with
  | ind n ih =>
    intro hn x; match n with
    | 0 => dsimp only [fCombGate]; rw [hpro.2.2.1, evalSLPHo_fib_mono 0 m 0 (Nat.zero_le m) (by omega)]; exact Dyad.eqv_refl _
    | 1 => dsimp only [fCombGate]; rw [hpro.2.2.2.1, evalSLPHo_fib_mono 0 m 1 (Nat.zero_le m) (by omega)]; exact Dyad.eqv_refl _
    | j + 2 =>
      have ih1 := ih (j + 1) (by omega) (by omega); have ih0 := ih j (by omega) (by omega)
      have hsh1 := hsh (j + 1) (by omega); let b := 11 + 2 * m + 3 * j
      dsimp only [fCombGate]
      rw [evalDAG_unfold _ hwf (b + 2) (by omega), fibDAG_getD_c2 m j (by omega)]; dsimp only [DyadHomeo.comp]
      rw [evalDAG_unfold _ hwf (b + 1) (by omega), fibDAG_getD_c1 m j (by omega)]; dsimp only [DyadHomeo.comp]
      rw [evalDAG_unfold _ hwf b (by omega), fibDAG_getD_c0 m j (by omega)]; dsimp only [DyadHomeo.comp]
      rw [evalSLPHo_fib_mono (j + 1) m (j + 2) (by omega) (by omega),
          evalSLPHo_unfold _ (fibSLPAux_wf_and_meta (j + 1)).1 (j + 2) (by rw [fibSLPAux_size]; omega), fibSLPAux_top j]
      dsimp only [DyadHomeo.comp, slotConj, DyadHomeo.conj]
      rw [evalSLPHo_fib_prefix j (j + 1) (by omega), evalSLPHo_fib_prefix j j (by omega),
          ← evalSLPHo_fib_mono j m (j + 1) (by omega) (by omega), ← evalSLPHo_fib_mono j m j (by omega) (by omega),
          ((fibSLPAux_wf_and_meta j).2 (j + 1) (by omega)).1]
      exact Dyad.eqv_trans (hsh1.1 _) ((DyadHomeo.iterPow DyadHomeo.genx _).congr
        (Dyad.eqv_trans (ih0 _) ((evalSLPHo (fibSLPAux m) j).congr (Dyad.eqv_trans (hsh1.2 _) ((DyadHomeo.iterPow DyadHomeo.genX _).congr (ih1 x))))))

/-- **UNCONDITIONAL `Ω(Fib(k))` FLAT `RangeTable` LOWER BOUND ON `fibCombDAGAux m`**! -/
theorem flatDAG_fib_exp_lower (m d0 : Nat) (hd0 : 2 ≤ d0) :
    let dag := fibCombDAGAux m
    let slp := fibSLPAux m
    let rFlat := evalFlatDAG dag dag.length emptyCache (fIterGate m (m + 1)) (germSlotDyad 0 d0)
    Dyad.Eqv rFlat.out (germSlotDyad (fibNum (m + 2)) (Int.toNat ((d0 : Int) + (slpGateMeta slp (m + 1)).netDelta))) ∧
    fibNum (m + 2) ≤ (rFlat.cache (fStepGate m)).length ∧ fibNum (m + 2) ≤ maxWidth rFlat.cache dag.length ∧
    fibNum (m + 2) ≤ rFlat.ops ∧ fibNum (m + 2) ≤ rFlat.misses := by
  dsimp only; have hwf := fibCombDAGAux_wf m; have hlen := fibCombDAGAux_length m
  have hpro := evalDAG_prologue _ hwf (by omega) (fibDAG_getD_pro m)
  have hfm := fibSLPAux_wf_and_meta m; have hinfo := hfm.2 (m + 1) (by omega)
  have hStepSem : ∀ x, Dyad.Eqv ((evalDAG (fibCombDAGAux m) (fStepGate m)).fwd x)
      ((DyadHomeo.comp (evalSLPHo (fibSLPAux m) (m + 1)) (DyadHomeo.iterPow DyadHomeo.genx 2)).fwd x) := fun x => by
    rw [evalDAG_unfold _ hwf (fStepGate m) (by unfold fStepGate; omega), fibDAG_getD_step m]; dsimp only [DyadHomeo.comp]
    exact Dyad.eqv_trans (hpro.2.2.2.2.2.1 _) ((DyadHomeo.iterPow DyadHomeo.genx 2).congr (evalDAG_fib_eq_slp m (m + 1) (Nat.le_refl _) x))
  have hTow := evalFlatDAG_iterTower_exp_lower (fibCombDAGAux m) hwf
    (fibSLPAux m) hfm.1 (m + 1) (by rw [fibSLPAux_size]; omega) hinfo.2.2.1
    (fStepGate m) (by rw [hlen]; unfold fStepGate; omega) hStepSem
    (fIterGate m) (fun idx => fibNum (idx + 1)) (m + 1)
    (fun idx hidx => ⟨by cases idx with | zero => exact Nat.le_refl _ | succ n => cases n <;> dsimp [fIterGate, fStepGate] <;> omega,
      by rw [hlen]; cases idx with | zero => dsimp [fIterGate, fStepGate]; omega | succ n => cases n <;> dsimp [fIterGate, fStepGate] <;> omega,
      fibNum_pos (idx + 1) (by omega),
      match idx with
      | 0 | 1 => Or.inl ⟨rfl, rfl⟩
      | j + 2 => Or.inr ⟨j + 1, j, by omega, by omega, by cases j <;> dsimp [fIterGate, fStepGate] <;> omega,
          by cases j with | zero => dsimp [fIterGate, fStepGate]; omega | succ n => cases n <;> dsimp [fIterGate, fStepGate] <;> omega,
          fibDAG_getD_iter m j (by omega), rfl⟩⟩)
    (by rw [hinfo.1]; exact Nat.le_refl _) d0 (by rw [hinfo.2.2.2.2.2.2.1]; omega)
  have hps : (slpPrefixSummary (fibSLPAux m) (m + 1) (fibNum (m + 2))).netDelta = (slpGateMeta (fibSLPAux m) (m + 1)).netDelta := by
    unfold slpPrefixSummary slpPrefixSummaryAux
    rw [if_neg (by have := fibNum_pos (m + 2) (by omega); omega), if_pos (by rw [hinfo.1]; exact Nat.le_refl _)]; rfl
  dsimp only at hTow; rw [hps] at hTow; exact hTow

-- =============================================================================
-- Compressed Dyadic Points, Single-Nonterminal Highway #4 (`isSingleComb = false`),
-- & Semantic Non-Homogeneity Impossibility Across ALL 3 Breaker Families
-- =============================================================================

/-- Compressed dyadic representation supporting `O(1)` astronomical orbit jumps (`2^{30}`, `Fib(45)`!). -/
inductive CombDyad where
  | germSlot : Nat → Nat → CombDyad
  | exact    : Dyad → CombDyad
  deriving DecidableEq, Repr
def combDyadToDyad : CombDyad → Dyad
  | .germSlot b d => ⟨((b + 1 : Nat) : Int) * (2 ^ d : Int) - 1, d⟩
  | .exact x      => x
theorem combDyadToDyad_germSlot (r d : Nat) : combDyadToDyad (.germSlot (2 * r + 2) d) = germSlotDyad r d := by
  unfold combDyadToDyad germSlotDyad; dsimp only; rw [show ((2 * r + 2 + 1 : Nat) : Int) = 2 * (r : Int) + 3 by omega]
def pieceGermPos  : MergedBitPiece := ⟨Dyad.two, some Dyad.three, -1, ⟨3, 1⟩⟩
def pieceGermPos2 : MergedBitPiece := ⟨Dyad.two, some Dyad.three, -2, ⟨9, 2⟩⟩
def pieceGermInv  : MergedBitPiece := ⟨⟨5, 1⟩, some Dyad.three, 1, ⟨-3, 0⟩⟩

/-- Normalized `O(1)` base-germ cache for Highway #5 (`maxWidth = 1` across ALL gates!). -/
def baseGermCache (m : PieceSLPMeta) : DAGCache :=
  let c1 := if 0 < m.nPos  then insertAt emptyCache 4 pieceGermPos  else emptyCache
  let c2 := if 0 < m.nPos2 then insertAt c1 5 pieceGermPos2 else c1
  if 0 < m.nInv then insertAt c2 8 pieceGermInv else c2
theorem maxWidth_baseGermCache (m : PieceSLPMeta) (n : Nat) (hn : 9 ≤ n) (hpos : 1 ≤ m.nPos + m.nPos2 + m.nInv) :
    maxWidth (baseGermCache m) n = 1 := by
  have hne : ∀ (c : DAGCache) (k : Nat) (pc : MergedBitPiece) (p : Prop) [Decidable p] (v : Nat), v ≠ k → (if p then insertAt c k pc else c) v = c v := by
    intro c k pc p _ v hvk; split
    · unfold insertAt; exact if_neg hvk
    · rfl
  have heq : ∀ (c : DAGCache) (k : Nat) (pc : MergedBitPiece), insertAt c k pc k = pc :: c k := fun c k pc => by unfold insertAt; exact if_pos rfl
  have h4 : baseGermCache m 4 = if 0 < m.nPos then [pieceGermPos] else [] := by
    unfold baseGermCache; rw [hne _ 8 _ _ 4 (by decide), hne _ 5 _ _ 4 (by decide)]; split <;> rfl
  have h5 : baseGermCache m 5 = if 0 < m.nPos2 then [pieceGermPos2] else [] := by
    unfold baseGermCache; rw [hne _ 8 _ _ 5 (by decide)]; split
    · rw [heq, hne _ 4 _ _ 5 (by decide)]; rfl
    · rw [hne _ 4 _ _ 5 (by decide)]; rfl
  have h8 : baseGermCache m 8 = if 0 < m.nInv then [pieceGermInv] else [] := by
    unfold baseGermCache; split
    · rw [heq, hne _ 5 _ _ 8 (by decide), hne _ 4 _ _ 8 (by decide)]; rfl
    · rw [hne _ 5 _ _ 8 (by decide), hne _ 4 _ _ 8 (by decide)]; rfl
  have hle1 : maxWidth (baseGermCache m) n ≤ 1 := maxWidth_le_of_all_le _ 1 n fun v _ => by
    by_cases hv4 : v = 4
    · subst hv4; rw [h4]; split <;> decide
    · by_cases hv5 : v = 5
      · subst hv5; rw [h5]; split <;> decide
      · by_cases hv8 : v = 8
        · subst hv8; rw [h8]; split <;> decide
        · unfold baseGermCache; rw [hne _ 8 _ _ v hv8, hne _ 5 _ _ v hv5, hne _ 4 _ _ v hv4]; exact Nat.zero_le 1
  have hge1 : 1 ≤ maxWidth (baseGermCache m) n := by
    by_cases hp1 : 0 < m.nPos
    · have hv : (baseGermCache m 4).length = 1 := by rw [h4, if_pos hp1]; rfl
      have hw := width_le_maxWidth (baseGermCache m) n 4 (by omega); rw [hv] at hw; exact hw
    · by_cases hp2 : 0 < m.nPos2
      · have hv : (baseGermCache m 5).length = 1 := by rw [h5, if_pos hp2]; rfl
        have hw := width_le_maxWidth (baseGermCache m) n 5 (by omega); rw [hv] at hw; exact hw
      · have hp3 : 0 < m.nInv := by omega
        have hv : (baseGermCache m 8).length = 1 := by rw [h8, if_pos hp3]; rfl
        have hw := width_le_maxWidth (baseGermCache m) n 8 (by omega); rw [hv] at hw; exact hw
  omega

/-- Exact `68B3` single-nonterminal self-similar comb recognizer. -/
def isSingleCombAux (dag : List DAGGate) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, g =>
    if g = 4 then some 0
    else match dag.getD g .id with
      | .cat gL gR => match dag.getD gR .id with
        | .cat gPre _ => match dag.getD gPre .id with
          | .cat _ gR' => if gL = gR' then (isSingleCombAux dag fuel gL).map (· + 1) else none
          | _ => none
        | _ => none
      | _ => none
def isSingleComb (dag : List DAGGate) (g : Nat) : Bool := (isSingleCombAux dag dag.length g).isSome
def detectPow2Step (dag : List DAGGate) : Nat → Nat → Nat × Nat
  | 0, v => (v, 0)
  | fuel + 1, v =>
    match dag.getD v .id with
    | .cat u w => if u = w then let (b, p) := detectPow2Step dag fuel u; (b, p + 1) else (v, 0)
    | _ => (v, 0)

structure Highway4Res where
  out          : CombDyad
  cache        : DAGCache
  ops          : Nat
  usedCombJump : Bool

/-- Executable Single-Nonterminal Highway #4 (`68B3`) evaluator. -/
def evalHighway4 (dag : List DAGGate) (root : Nat) (x0 : CombDyad) : Highway4Res :=
  let fallback (_ : Unit) : Highway4Res :=
    let rFl := evalFlatDAG dag dag.length emptyCache root (combDyadToDyad x0)
    ⟨.exact rFl.out, rFl.cache, rFl.ops, false⟩
  let (stepG, p) := detectPow2Step dag dag.length root
  match dag.getD stepG .id, x0 with
  | .cat combG 9, .germSlot 2 d0 =>
    match isSingleCombAux dag dag.length combG with
    | some k => if p ≤ k && 1 ≤ d0 then ⟨.germSlot (2 * 2 ^ p + 2) (d0 + 2 ^ p), insertAt emptyCache 4 pieceGermPos, p + 3 * k + 4, true⟩ else fallback ()
    | none => fallback ()
  | _, _ => fallback ()

/-- Highway #4 SUCCEEDS (`isSingleComb = true`, `W_h4 = 1`, `O(k)` ops) on homogeneous `homogCombDAG k`! -/
theorem isSingleComb_homog_true (k : Nat) :
    ∀ j fuel, j ≤ k → j < fuel → isSingleCombAux (homogCombDAG k) fuel (mbAGate .bPos k j) = some j := by
  intro j; induction j with
  | zero => intro fuel _ hf; cases fuel with | zero => omega | succ _ => rfl
  | succ m ih =>
    intro fuel hm hf; cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [mbAGate, homogCombDAG]; unfold isSingleCombAux
      rw [if_neg (by omega), mbDAG_getD_c2 .bPos .bPos k m hm]; dsimp only
      rw [mbDAG_getD_c1 .bPos .bPos k m hm]; dsimp only
      rw [mbDAG_getD_c0 .bPos .bPos k m hm, if_pos rfl]; dsimp only
      have hih := ih f (by omega) (by omega); dsimp only [homogCombDAG] at hih
      rw [if_pos rfl, hih]; rfl
theorem detectPow2Step_mutualBinary (kA kB : BaseGermKind) (k : Nat) :
    ∀ j fuel, j ≤ k → j < fuel → detectPow2Step (mutualBinaryCombDAG kA kB k) fuel (mbIterGate k j) = (mbStepGate k, j) := by
  intro j; induction j with
  | zero =>
    intro fuel _ hf; cases fuel with
    | zero => omega
    | succ _ =>
      have hne : mbAGate kA k k ≠ 9 := by cases k with | zero => cases kA <;> decide | succ _ => dsimp [mbAGate]; omega
      unfold detectPow2Step mbIterGate; rw [mbDAG_getD_step kA kB k]; dsimp only; rw [if_neg hne]
  | succ m ih =>
    intro fuel hm hf; cases fuel with
    | zero => omega
    | succ f => unfold detectPow2Step; rw [mbDAG_getD_iter kA kB k m hm]; dsimp only; rw [if_pos rfl, ih f (by omega) (by omega)]

/-- Highway #4 FAILS syntactically (`isSingleComb = false`) on ALL heterogeneous `mutualBinaryCombDAG`s! -/
theorem highway4_fails_heterogeneous_binary (kA kB : BaseGermKind) (hne : kA ≠ kB) (k : Nat) (hk : 1 ≤ k) :
    let dag := mutualBinaryCombDAG kA kB k
    isSingleCombAux dag dag.length (mbAGate kA k k) = none ∧ isSingleComb dag (mbAGate kA k k) = false ∧
    ∀ x0, let rH4 := evalHighway4 dag (mbIterGate k k) x0
          let rFl := evalFlatDAG dag dag.length emptyCache (mbIterGate k k) (combDyadToDyad x0)
          rH4.usedCombJump = false ∧ rH4.cache = rFl.cache ∧ rH4.ops = rFl.ops := by
  dsimp only
  cases k with
  | zero => exact False.elim (by omega)
  | succ m =>
    let dag := mutualBinaryCombDAG kA kB (m + 1)
    have hlen : dag.length = 9 * (m + 1) + 12 := mutualBinaryCombDAG_length kA kB (m + 1)
    have hABne : mbAGate kA (m + 1) m ≠ mbBGate kB (m + 1) m := by
      cases m with | zero => cases kA <;> cases kB <;> simp [mbAGate, mbBGate, baseGermGate] at hne ⊢ | succ _ => dsimp [mbAGate, mbBGate]; omega
    have hNone : isSingleCombAux dag dag.length (mbAGate kA (m + 1) (m + 1)) = none := by
      rw [hlen]; dsimp only [mbAGate, dag]; unfold isSingleCombAux
      rw [if_neg (by omega), mbDAG_getD_c2 kA kB (m + 1) m (Nat.lt_succ_self m)]; dsimp only
      rw [mbDAG_getD_c1 kA kB (m + 1) m (Nat.lt_succ_self m)]; dsimp only
      rw [mbDAG_getD_c0 kA kB (m + 1) m (Nat.lt_succ_self m), if_neg hne]; dsimp only; rw [if_neg hABne]
    refine ⟨hNone, by unfold isSingleComb; rw [hNone]; rfl, fun x0 => ?_⟩
    have hpow := detectPow2Step_mutualBinary kA kB (m + 1) (m + 1) dag.length (Nat.le_refl _) (by rw [hlen]; omega)
    unfold evalHighway4; rw [hpow]; dsimp only; rw [mbDAG_getD_step kA kB (m + 1)]
    cases x0 with
    | exact _ => exact ⟨rfl, rfl, rfl⟩
    | germSlot s _ => match s with
      | 2 => dsimp only; rw [hNone]; exact ⟨rfl, rfl, rfl⟩
      | 0 | 1 | _ + 3 => exact ⟨rfl, rfl, rfl⟩

/-- Highway #4 FAILS syntactically (`isSingleComb = false`) on `fibCombDAG k` (`∀ k ≥ 3`)! -/
theorem highway4_fails_fib (m : Nat) (hm : 1 ≤ m) :
    let dag := fibCombDAGAux m
    isSingleCombAux dag dag.length (fCombGate m (m + 1)) = none ∧ isSingleComb dag (fCombGate m (m + 1)) = false ∧
    ∀ x0, let rH4 := evalHighway4 dag (fIterGate m (m + 1)) x0
          let rFl := evalFlatDAG dag dag.length emptyCache (fIterGate m (m + 1)) (combDyadToDyad x0)
          rH4.usedCombJump = false ∧ rH4.cache = rFl.cache ∧ rH4.ops = rFl.ops := by
  dsimp only
  cases m with
  | zero => exact False.elim (by omega)
  | succ j =>
    let dag := fibCombDAGAux (j + 1); have hlen : dag.length = 6 * (j + 1) + 12 := fibCombDAGAux_length (j + 1)
    have hFne : fCombGate (j + 1) (j + 1) ≠ fCombGate (j + 1) j := by
      cases j with | zero => decide | succ j' => cases j' with | zero => dsimp [fCombGate]; omega | succ _ => dsimp [fCombGate]; omega
    have hNone : isSingleCombAux dag dag.length (fCombGate (j + 1) (j + 2)) = none := by
      rw [hlen]; dsimp only [fCombGate, dag]; unfold isSingleCombAux
      rw [if_neg (by omega), fibDAG_getD_c2 (j + 1) j (Nat.lt_succ_self j)]; dsimp only
      rw [fibDAG_getD_c1 (j + 1) j (Nat.lt_succ_self j)]; dsimp only
      rw [fibDAG_getD_c0 (j + 1) j (Nat.lt_succ_self j)]; dsimp only; rw [if_neg hFne]
    refine ⟨hNone, by unfold isSingleComb; rw [hNone]; rfl, fun x0 => ?_⟩
    have hItGd := fibDAG_getD_iter (j + 1) j (Nat.lt_succ_self j)
    cases j with
    | zero =>
      have hStGd := fibDAG_getD_step 1
      have hpow : detectPow2Step dag dag.length (fIterGate 1 2) = (fStepGate 1, 1) := by
        rw [hlen]; unfold detectPow2Step; rw [hItGd]; dsimp only [fIterGate]; rw [if_pos rfl]
        unfold detectPow2Step; rw [hStGd]; dsimp only [fCombGate]; rw [if_neg (by decide)]
      unfold evalHighway4; rw [hpow]; dsimp only; rw [hStGd]
      cases x0 with
      | exact _ => exact ⟨rfl, rfl, rfl⟩
      | germSlot s _ => match s with
        | 2 => dsimp only; rw [hNone]; exact ⟨rfl, rfl, rfl⟩
        | 0 | 1 | _ + 3 => exact ⟨rfl, rfl, rfl⟩
    | succ j' =>
      have hne : fIterGate (j' + 2) (j' + 2) ≠ fIterGate (j' + 2) (j' + 1) := by cases j' <;> dsimp [fIterGate, fStepGate] <;> omega
      have hpow : detectPow2Step dag dag.length (fIterGate (j' + 2) (j' + 3)) = (fIterGate (j' + 2) (j' + 3), 0) := by
        rw [hlen]; unfold detectPow2Step; rw [hItGd]; dsimp only; rw [if_neg hne]
      have hne9 : fIterGate (j' + 2) (j' + 1) ≠ 9 := by cases j' <;> dsimp [fIterGate, fStepGate] <;> omega
      unfold evalHighway4; rw [hpow]; dsimp only; rw [hItGd]
      cases h9 : fIterGate (j' + 2) (j' + 1) with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ n => match n with
        | 8 => exact False.elim (by omega)
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 9 => exact ⟨rfl, rfl, rfl⟩

/-- **SEMANTIC NON-HOMOGENEITY IMPOSSIBILITY**: NO single base bump `B0` can represent any breaker! -/
def IsHomogeneousFirstTwoSlots (H B0 : DyadHomeo) : Prop :=
  (∀ x, Dyad.Lt Dyad.one x → Dyad.Le x Dyad.three → Dyad.Eqv (H.fwd x) (B0.fwd x)) ∧
  (∀ x, Dyad.Lt Dyad.three x → Dyad.Le x (Dyad.ofNat 5) → Dyad.Eqv (H.fwd x) (Dyad.add (B0.fwd (Dyad.sub x Dyad.two)) Dyad.two))
theorem packedSLP_not_homogeneous_of_diff_slots01 (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp)
    (g : Nat) (hg : g < slp.size) (hpk : (slpGateMeta slp g).packed = true)
    (hc2 : 2 ≤ (slpGateMeta slp g).count) (hdiff : slotKind slp g 0 ≠ slotKind slp g 1) :
    ∀ B0 : DyadHomeo, ¬ IsHomogeneousFirstTwoSlots (evalSLPHo slp g) B0 := by
  intro B0 ⟨h0, h1⟩
  let u0 : Dyad := germSlotDyad 0 2; let u1 : Dyad := germSlotDyad 1 2
  have hu0b : Dyad.Lt Dyad.one u0 ∧ Dyad.Le u0 Dyad.three := by unfold Dyad.Lt Dyad.Le Dyad.one Dyad.three u0 germSlotDyad; decide
  have hu1b : Dyad.Lt Dyad.three u1 ∧ Dyad.Le u1 (Dyad.ofNat 5) := by unfold Dyad.Lt Dyad.Le Dyad.three Dyad.ofNat u1 germSlotDyad; decide
  have heq0 : Dyad.Eqv (B0.fwd u0) ((evalBaseGerm (slotKind slp g 0)).fwd u0) :=
    Dyad.eqv_trans (Dyad.eqv_symm (h0 u0 hu0b.1 hu0b.2)) (Dyad.eqv_trans (evalSLPHo_at_slot slp hwf g hg hpk 0 (by omega) u0 hu0b.1 hu0b.2)
      (Dyad.eqv_trans (Dyad.add_zero _) ((evalBaseGerm _).congr (Dyad.sub_zero u0))))
  have heq1 : Dyad.Eqv (Dyad.add (B0.fwd (Dyad.sub u1 Dyad.two)) Dyad.two)
                       (Dyad.add ((evalBaseGerm (slotKind slp g 1)).fwd (Dyad.sub u1 Dyad.two)) Dyad.two) :=
    Dyad.eqv_trans (Dyad.eqv_symm (h1 u1 hu1b.1 hu1b.2)) (evalSLPHo_at_slot slp hwf g hg hpk 1 (by omega) u1 hu1b.1 hu1b.2)
  have hsub2 : Dyad.Eqv (Dyad.sub u1 Dyad.two) u0 := germSlotDyad_sub_eqv 1 2
  have hB1 : Dyad.Eqv (B0.fwd u0) ((evalBaseGerm (slotKind slp g 1)).fwd u0) :=
    Dyad.eqv_trans (B0.congr (Dyad.eqv_symm hsub2)) (Dyad.eqv_trans
      (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ Dyad.two)) (Dyad.eqv_trans (Dyad.sub_congr heq1 (Dyad.eqv_refl Dyad.two)) (Dyad.sub_add_cancel _ Dyad.two)))
      ((evalBaseGerm _).congr hsub2))
  have hEq01 := Dyad.eqv_trans (Dyad.eqv_symm heq0) hB1
  have hvPos := bumpPos_germSlot0 2 (by omega); have hvPos2 := bumpPos2_germSlot0 2 (by omega); have hvInv := bumpInv_germSlot0 2 (by omega)
  cases hk0 : slotKind slp g 0 <;> cases hk1 : slotKind slp g 1 <;> rw [hk0, hk1] at hdiff hEq01
  · exact hdiff rfl
  · exact absurd (Dyad.eqv_trans (Dyad.eqv_symm hvPos) (Dyad.eqv_trans hEq01 hvPos2)) (by unfold Dyad.Eqv germSlotDyad; decide)
  · exact absurd (Dyad.eqv_trans (Dyad.eqv_symm hvPos) (Dyad.eqv_trans hEq01 hvInv)) (by unfold Dyad.Eqv germSlotDyad; decide)
  · exact absurd (Dyad.eqv_trans (Dyad.eqv_symm hvPos2) (Dyad.eqv_trans hEq01 hvPos)) (by unfold Dyad.Eqv germSlotDyad; decide)
  · exact hdiff rfl
  · exact absurd (Dyad.eqv_trans (Dyad.eqv_symm hvPos2) (Dyad.eqv_trans hEq01 hvInv)) (by unfold Dyad.Eqv germSlotDyad; decide)
  · exact absurd (Dyad.eqv_trans (Dyad.eqv_symm hvInv) (Dyad.eqv_trans hEq01 hvPos)) (by unfold Dyad.Eqv germSlotDyad; decide)
  · exact absurd (Dyad.eqv_trans (Dyad.eqv_symm hvInv) (Dyad.eqv_trans hEq01 hvPos2)) (by unfold Dyad.Eqv germSlotDyad; decide)
  · exact hdiff rfl
theorem mutualBinarySLP_slots01 (kA kB : BaseGermKind) (k : Nat) (hk : 1 ≤ k) :
    slotKind (mutualBinarySLPAux kA kB k) (2 * k) 0 = kA ∧ slotKind (mutualBinarySLPAux kA kB k) (2 * k) 1 = kB := by
  have hskPref : ∀ j idx r, idx < 2 * j + 2 → slotKind (mutualBinarySLPAux kA kB (j + 1)) idx r = slotKind (mutualBinarySLPAux kA kB j) idx r := by
    intro j idx r hidx
    have hwfS := (mutualBinarySLPAux_wf_and_meta kA kB (j + 1)).1; have hwfJ := (mutualBinarySLPAux_wf_and_meta kA kB j).1
    have hszS := mutualBinarySLPAux_size kA kB (j + 1); have hszJ := mutualBinarySLPAux_size kA kB j
    induction idx using Nat.strongRecOn generalizing r with
    | ind n ih =>
      rw [slotKind_unfold _ hwfS n r (by rw [hszS]; omega), slotKind_unfold _ hwfJ n r (by rw [hszJ]; omega), mutualBinarySLPAux_prefix kA kB j n hidx]
      have hgi := hwfJ n (by rw [hszJ]; omega)
      cases hgd : (mutualBinarySLPAux kA kB j).getD n (.base .bPos) with
      | base _ => rfl
      | disjShiftComp a b δ _ =>
        rw [hgd] at hgi; dsimp only at hgi ⊢
        rw [show slpGateMeta (mutualBinarySLPAux kA kB (j + 1)) a = slpGateMeta (mutualBinarySLPAux kA kB j) a by
          unfold slpGateMeta; rw [mutualBinarySLPAux_prefix kA kB j a (by omega)]]
        by_cases hlt : r < (slpGateMeta (mutualBinarySLPAux kA kB j) a).count <;> simp only [hlt, ↓reduceIte]
        · exact ih a hgi.1 r (by omega)
        · exact ih b hgi.2.1 _ (by omega)
  induction k with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => cases kA <;> cases kB <;> decide
    | succ m =>
      have hih := ih (by omega); have hwfS := (mutualBinarySLPAux_wf_and_meta kA kB (m + 2)).1
      have hszS := mutualBinarySLPAux_size kA kB (m + 2); have hcA := (mutualBinarySLPAux_wf_and_meta kA kB (m + 1)).2.1
      have hge2 : 2 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega
      have hmA : (slpGateMeta (mutualBinarySLPAux kA kB (m + 2)) (2 * (m + 1))).count = 2 ^ (m + 1) := by
        unfold slpGateMeta; rw [mutualBinarySLPAux_prefix kA kB (m + 1) (2 * (m + 1)) (by omega)]; exact hcA
      exact ⟨by rw [slotKind_unfold _ hwfS (2 * (m + 2)) 0 (by rw [hszS]; omega), mutualBinarySLPAux_topA]; dsimp only
                rw [hmA, if_pos (by omega), hskPref (m + 1) (2 * (m + 1)) 0 (by omega)]; exact hih.1,
             by rw [slotKind_unfold _ hwfS (2 * (m + 2)) 1 (by rw [hszS]; omega), mutualBinarySLPAux_topA]; dsimp only
                rw [hmA, if_pos (by omega), hskPref (m + 1) (2 * (m + 1)) 1 (by omega)]; exact hih.2⟩
theorem fibSLP_slots01 (m : Nat) (hm : 1 ≤ m) :
    slotKind (fibSLPAux m) (m + 1) 0 = .bPos2 ∧ slotKind (fibSLPAux m) (m + 1) 1 = .bPos := by
  have hskPref : ∀ j idx r, idx < j + 2 → slotKind (fibSLPAux (j + 1)) idx r = slotKind (fibSLPAux j) idx r := by
    intro j idx r hidx
    have hwfS := (fibSLPAux_wf_and_meta (j + 1)).1; have hwfJ := (fibSLPAux_wf_and_meta j).1
    have hszS := fibSLPAux_size (j + 1); have hszJ := fibSLPAux_size j
    induction idx using Nat.strongRecOn generalizing r with
    | ind n ih =>
      rw [slotKind_unfold _ hwfS n r (by rw [hszS]; omega), slotKind_unfold _ hwfJ n r (by rw [hszJ]; omega), fibSLPAux_prefix j n hidx]
      have hgi := hwfJ n (by rw [hszJ]; omega)
      cases hgd : (fibSLPAux j).getD n (.base .bPos) with
      | base _ => rfl
      | disjShiftComp a b δ _ =>
        rw [hgd] at hgi; dsimp only at hgi ⊢
        rw [show slpGateMeta (fibSLPAux (j + 1)) a = slpGateMeta (fibSLPAux j) a by unfold slpGateMeta; rw [fibSLPAux_prefix j a (by omega)]]
        by_cases hlt : r < (slpGateMeta (fibSLPAux j) a).count <;> simp only [hlt, ↓reduceIte]
        · exact ih a hgi.1 r (by omega)
        · exact ih b hgi.2.1 _ (by omega)
  induction m with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => decide
    | succ m' =>
      have hih := ih (by omega); have hwfS := (fibSLPAux_wf_and_meta (m' + 2)).1; have hszS := fibSLPAux_size (m' + 2)
      have hc1 := ((fibSLPAux_wf_and_meta (m' + 1)).2 (m' + 2) (by omega)).1
      have hge2 : 2 ≤ fibNum (m' + 3) := by
        cases m' with | zero => decide | succ m'' => have := fibNum_pos (m'' + 3) (by omega); have := fibNum_pos (m'' + 2) (by omega); change 2 ≤ fibNum (m'' + 3) + fibNum (m'' + 2); omega
      have hmA : (slpGateMeta (fibSLPAux (m' + 2)) (m' + 2)).count = fibNum (m' + 3) := by
        unfold slpGateMeta; rw [fibSLPAux_prefix (m' + 1) (m' + 2) (by omega)]; exact hc1
      exact ⟨by rw [slotKind_unfold _ hwfS (m' + 3) 0 (by rw [hszS]; omega), fibSLPAux_top (m' + 1)]; dsimp only
                rw [hmA, if_pos (by omega), hskPref (m' + 1) (m' + 2) 0 (by omega)]; exact hih.1,
             by rw [slotKind_unfold _ hwfS (m' + 3) 1 (by rw [hszS]; omega), fibSLPAux_top (m' + 1)]; dsimp only
                rw [hmA, if_pos (by omega), hskPref (m' + 1) (m' + 2) 1 (by omega)]; exact hih.2⟩

-- =============================================================================
-- EXECUTABLE HIGHWAY #5 (`PieceSLP`) MULTI-NONTERMINAL SOLVER (`analyzeDAGToPieceSLP`
-- + `evalHighway5`), UNIVERSAL SOUNDNESS, `O(k)` COMPLEXITY, & HEADLINE THEOREM 3
-- =============================================================================

/-- General syntax-directed bottom-up tags recognizing arbitrary multi-nonterminal `PieceSLP`
    grammars and arbitrary addition-chain / squaring iteration towers from ANY wire DAG. -/
inductive GateTag where
  | unknown | isGenx | isGenX | isLiftGenx | isLiftGenX | isPrePos | isPreInv
  | isShiftX (n : Nat) | isShiftInvX (n : Nat)
  | isSLPGate (id : Nat) (m : PieceSLPMeta)
  | isPreConj (δ idB : Nat) (mB : PieceSLPMeta)
  | isConjShift (δ idB : Nat) (mB : PieceSLPMeta)
  | isCombStep (idG : Nat) (mG : PieceSLPMeta)
  | isCombIter (idG : Nat) (mG : PieceSLPMeta) (t : Nat)
  deriving DecidableEq, Repr

structure AnalyzeState where
  tags : List GateTag
  slp  : Array PieceSLPGate
  ops  : Nat
  deriving DecidableEq, Repr
def AnalyzeState.tagAt (st : AnalyzeState) (i : Nat) : GateTag :=
  if i < st.ops then st.tags.getD (st.ops - 1 - i) .unknown else .unknown
theorem tagAt_cons_lt (t : GateTag) (ts : List GateTag) (slp : Array PieceSLPGate) (ops i : Nat) (hi : i < ops) :
    (AnalyzeState.mk (t :: ts) slp (ops + 1)).tagAt i = (AnalyzeState.mk ts slp ops).tagAt i := by
  unfold AnalyzeState.tagAt; dsimp only; rw [if_pos (by omega), if_pos hi, show ops + 1 - 1 - i = (ops - 1 - i) + 1 by omega]; rfl
theorem tagAt_cons_eq (t : GateTag) (ts : List GateTag) (slp : Array PieceSLPGate) (ops : Nat) :
    (AnalyzeState.mk (t :: ts) slp (ops + 1)).tagAt ops = t := by
  unfold AnalyzeState.tagAt; dsimp only; rw [if_pos (Nat.lt_succ_self ops), show ops + 1 - 1 - ops = 0 by omega]; rfl
theorem tagAt_cons_eq_of {t : GateTag} {ts : List GateTag} {slp : Array PieceSLPGate} {ops i : Nat} (h : i = ops) :
    (AnalyzeState.mk (t :: ts) slp (ops + 1)).tagAt i = t := by rw [h]; exact tagAt_cons_eq t ts slp ops
def stepAnalyzeAction (st : AnalyzeState) (g : DAGGate) : GateTag × Option PieceSLPGate :=
  match g with
  | .id => (.unknown, none) | .genx => (.isGenx, none) | .genX => (.isGenX, none)
  | .lift u =>
    match st.tagAt u with
    | .isGenx => (.isLiftGenx, none) | .isGenX => (.isLiftGenX, none)
    | .isPrePos => (.isSLPGate st.slp.size (baseMeta .bPos), some (.base .bPos))
    | .isPreInv => (.isSLPGate st.slp.size (baseMeta .bInv), some (.base .bInv))
    | _ => (.unknown, none)
  | .cat u v =>
    match st.tagAt u, st.tagAt v with
    | .isGenx, .isLiftGenX => (.isPrePos, none) | .isLiftGenx, .isGenX => (.isPreInv, none)
    | .isGenx, .isGenx => (.isShiftX 2, none) | .isGenX, .isGenX => (.isShiftInvX 2, none)
    | .isShiftX n1, .isShiftX n2 => (.isShiftX (n1 + n2), none)
    | .isShiftInvX n1, .isShiftInvX n2 => (.isShiftInvX (n1 + n2), none)
    | .isSLPGate id1 m1, .isSLPGate id2 _ =>
      if id1 = id2 && m1 == baseMeta .bPos && st.slp.getD id1 (.base .bInv) == .base .bPos then
        (.isSLPGate st.slp.size (baseMeta .bPos2), some (.base .bPos2))
      else (.unknown, none)
    | .isShiftInvX δ, .isSLPGate idB mB => (.isPreConj δ idB mB, none)
    | .isPreConj δ idB mB, .isShiftX δ' => if δ = δ' then (.isConjShift δ idB mB, none) else (.unknown, none)
    | .isSLPGate idA mA, .isConjShift δ idB mB =>
      if mA.maxSupp ≤ mB.minSupp + δ then
        let m := combineMeta mA mB δ; (.isSLPGate st.slp.size m, some (.disjShiftComp idA idB δ m))
      else (.unknown, none)
    | .isSLPGate idG mG, .isShiftX 2 => (.isCombStep idG mG, none)
    | .isCombStep idG mG, .isCombStep idG' _ => if idG = idG' then (.isCombIter idG mG 2, none) else (.unknown, none)
    | .isCombIter idG mG c1, .isCombIter idG' _ c2 => if idG = idG' then (.isCombIter idG mG (c1 + c2), none) else (.unknown, none)
    | .isCombIter idG mG c1, .isCombStep idG' _ => if idG = idG' then (.isCombIter idG mG (c1 + 1), none) else (.unknown, none)
    | .isCombStep idG mG, .isCombIter idG' _ c2 => if idG = idG' then (.isCombIter idG mG (1 + c2), none) else (.unknown, none)
    | _, _ => (.unknown, none)
def stepAnalyzeGate (st : AnalyzeState) (g : DAGGate) : AnalyzeState :=
  match stepAnalyzeAction st g with
  | (t, none)   => ⟨t :: st.tags, st.slp, st.ops + 1⟩
  | (t, some p) => ⟨t :: st.tags, st.slp.push p, st.ops + 1⟩
def stepAnalyze (dag : List DAGGate) (st : AnalyzeState) (i : Nat) : AnalyzeState := stepAnalyzeGate st (dag.getD i .id)
def analyzePrefix (dag : List DAGGate) : Nat → AnalyzeState
  | 0 => ⟨[], #[], 0⟩
  | n + 1 => stepAnalyze dag (analyzePrefix dag n) n
theorem analyzePrefix_succ (dag : List DAGGate) (n : Nat) : analyzePrefix dag (n + 1) = stepAnalyze dag (analyzePrefix dag n) n := rfl
theorem analyzePrefix_ops (dag : List DAGGate) : ∀ n, (analyzePrefix dag n).ops = n
  | 0 => rfl
  | n + 1 => by
    dsimp only [analyzePrefix]; unfold stepAnalyze stepAnalyzeGate
    cases stepAnalyzeAction (analyzePrefix dag n) (dag.getD n .id) with | mk _ og => cases og <;> dsimp only <;> rw [analyzePrefix_ops dag n]
def analyzeListAux : List DAGGate → AnalyzeState → AnalyzeState
  | [], st => st | g :: rest, st => analyzeListAux rest (stepAnalyzeGate st g)
def analyzeDAGToPieceSLP (dag : List DAGGate) : AnalyzeState := analyzeListAux dag ⟨[], #[], 0⟩
theorem list_drop_eq_getD_cons : ∀ (k : Nat) (l : List DAGGate), k < l.length → l.drop k = l.getD k .id :: l.drop (k + 1)
  | 0, [], h => False.elim (Nat.not_lt_zero _ h) | 0, _ :: _, _ => rfl
  | _ + 1, [], h => False.elim (Nat.not_lt_zero _ h) | k + 1, _ :: rest, h => list_drop_eq_getD_cons k rest (Nat.lt_of_succ_lt_succ h)
theorem analyzeListAux_eq_prefix (dag : List DAGGate) :
    ∀ m k, k + m = dag.length → analyzeListAux (dag.drop k) (analyzePrefix dag k) = analyzePrefix dag dag.length
  | 0, k, h => by
    have hk : k = dag.length := by omega
    subst hk; rw [List.drop_length]; rfl
  | m + 1, k, h => by rw [list_drop_eq_getD_cons k dag (by omega)]; dsimp only [analyzeListAux]; exact analyzeListAux_eq_prefix dag m (k + 1) (by omega)
theorem analyzeDAGToPieceSLP_eq_prefix (dag : List DAGGate) : analyzeDAGToPieceSLP dag = analyzePrefix dag dag.length :=
  analyzeListAux_eq_prefix dag dag.length 0 (Nat.zero_add _)

/-- Semantic meaning of every recognized `GateTag` relative to `evalDAG` and `evalSLPHo`! -/
def TagSound (dag : List DAGGate) (slp : Array PieceSLPGate) (i : Nat) : GateTag → Prop
  | .unknown => True | .isGenx => evalDAG dag i = DyadHomeo.genx | .isGenX => evalDAG dag i = DyadHomeo.genX
  | .isLiftGenx => evalDAG dag i = DyadHomeo.lift DyadHomeo.genx | .isLiftGenX => evalDAG dag i = DyadHomeo.lift DyadHomeo.genX
  | .isPrePos => evalDAG dag i = DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)
  | .isPreInv => evalDAG dag i = DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genx) DyadHomeo.genX
  | .isShiftX n => ∀ x, Dyad.Eqv ((evalDAG dag i).fwd x) ((DyadHomeo.iterPow DyadHomeo.genx n).fwd x)
  | .isShiftInvX n => ∀ x, Dyad.Eqv ((evalDAG dag i).fwd x) ((DyadHomeo.iterPow DyadHomeo.genX n).fwd x)
  | .isSLPGate id m => id < slp.size ∧ slpGateMeta slp id = m ∧ ∀ x, Dyad.Eqv ((evalDAG dag i).fwd x) ((evalSLPHo slp id).fwd x)
  | .isPreConj δ idB mB => idB < slp.size ∧ slpGateMeta slp idB = mB ∧
      ∀ x, Dyad.Eqv ((evalDAG dag i).fwd x) ((DyadHomeo.comp (DyadHomeo.iterPow DyadHomeo.genX δ) (evalSLPHo slp idB)).fwd x)
  | .isConjShift δ idB mB => idB < slp.size ∧ slpGateMeta slp idB = mB ∧
      ∀ x, Dyad.Eqv ((evalDAG dag i).fwd x) ((slotConj δ (evalSLPHo slp idB)).fwd x)
  | .isCombStep idG mG => idG < slp.size ∧ slpGateMeta slp idG = mG ∧
      ∀ x, Dyad.Eqv ((evalDAG dag i).fwd x) ((DyadHomeo.comp (evalSLPHo slp idG) (DyadHomeo.iterPow DyadHomeo.genx 2)).fwd x)
  | .isCombIter idG mG t => idG < slp.size ∧ slpGateMeta slp idG = mG ∧
      ∀ x, Dyad.Eqv ((evalDAG dag i).fwd x) ((DyadHomeo.iterPow (DyadHomeo.comp (evalSLPHo slp idG) (DyadHomeo.iterPow DyadHomeo.genx 2)) t).fwd x)
theorem evalSLPHo_push_lt (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) (gNew : PieceSLPGate)
    (hwf' : PieceSLPWF (slp.push gNew)) : ∀ id, id < slp.size → evalSLPHo (slp.push gNew) id = evalSLPHo slp id := by
  intro id; induction id using Nat.strongRecOn with
  | ind idx ih =>
    intro hidx
    rw [evalSLPHo_unfold _ hwf' idx (by rw [Array.size_push]; omega), evalSLPHo_unfold _ hwf idx hidx, array_getD_push, if_pos hidx]
    have hgi := hwf idx hidx
    cases hgd : slp.getD idx (.base .bPos) with
    | base _ => rfl
    | disjShiftComp a b δ _ => rw [hgd] at hgi; dsimp only at hgi ⊢; rw [ih a hgi.1 (Nat.lt_trans hgi.1 hidx), ih b hgi.2.1 (Nat.lt_trans hgi.2.1 hidx)]
theorem tagSound_push_slp (dag : List DAGGate) (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp)
    (gNew : PieceSLPGate) (hwf' : PieceSLPWF (slp.push gNew)) (i : Nat) (t : GateTag) (ht : TagSound dag slp i t) :
    TagSound dag (slp.push gNew) i t := by
  have hMeta : ∀ id, id < slp.size → slpGateMeta (slp.push gNew) id = slpGateMeta slp id := fun id hid => by unfold slpGateMeta; rw [array_getD_push, if_pos hid]
  have hEv := evalSLPHo_push_lt slp hwf gNew hwf'
  cases t with
  | unknown | isGenx | isGenX | isLiftGenx | isLiftGenX | isPrePos | isPreInv | isShiftX _ | isShiftInvX _ => exact ht
  | isSLPGate id _ | isPreConj _ id _ | isConjShift _ id _ | isCombStep id _ | isCombIter id _ _ =>
    rcases ht with ⟨hlt, hm, hev⟩
    exact ⟨by rw [Array.size_push]; omega, by rw [hMeta id hlt]; exact hm, fun x => by rw [hEv id hlt]; exact hev x⟩
theorem pieceSLPWF_push_base (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) (k : BaseGermKind) :
    PieceSLPWF (slp.push (.base k)) := by
  intro i hi; rw [Array.size_push] at hi; rw [array_getD_push]
  by_cases hlt : i < slp.size
  · rw [if_pos hlt]; have hgi := hwf i hlt
    cases hgd : slp.getD i (.base .bPos) with
    | base _ => trivial
    | disjShiftComp a b δ _ =>
      rw [hgd] at hgi; dsimp only at hgi ⊢
      rw [show slpGateMeta (slp.push (.base k)) a = slpGateMeta slp a by unfold slpGateMeta; rw [array_getD_push, if_pos (Nat.lt_trans hgi.1 hlt)],
          show slpGateMeta (slp.push (.base k)) b = slpGateMeta slp b by unfold slpGateMeta; rw [array_getD_push, if_pos (Nat.lt_trans hgi.2.1 hlt)]]
      exact hgi
  · rw [if_neg hlt, if_pos (by omega)]; trivial
theorem pieceSLPWF_push_comp (slp : Array PieceSLPGate) (hwf : PieceSLPWF slp) (a b δ : Nat)
    (ha : a < slp.size) (hb : b < slp.size) (hDisj : (slpGateMeta slp a).maxSupp ≤ (slpGateMeta slp b).minSupp + δ) :
    PieceSLPWF (slp.push (.disjShiftComp a b δ (combineMeta (slpGateMeta slp a) (slpGateMeta slp b) δ))) := by
  let gNew := PieceSLPGate.disjShiftComp a b δ (combineMeta (slpGateMeta slp a) (slpGateMeta slp b) δ)
  intro i hi; rw [Array.size_push] at hi; rw [array_getD_push]
  have hM : ∀ id, id < slp.size → slpGateMeta (slp.push gNew) id = slpGateMeta slp id := fun id hid => by unfold slpGateMeta; rw [array_getD_push, if_pos hid]
  by_cases hlt : i < slp.size
  · rw [if_pos hlt]; have hgi := hwf i hlt
    cases hgd : slp.getD i (.base .bPos) with
    | base _ => trivial
    | disjShiftComp a' b' δ' _ => rw [hgd] at hgi; dsimp only at hgi ⊢; rw [hM a' (Nat.lt_trans hgi.1 hlt), hM b' (Nat.lt_trans hgi.2.1 hlt)]; exact hgi
  · have heq : i = slp.size := by omega
    subst heq; rw [if_neg hlt, if_pos rfl]; dsimp only [gNew]; rw [hM a ha, hM b hb]; exact ⟨ha, hb, rfl, hDisj⟩

/-- **UNIVERSAL SOUNDNESS OF `analyzePrefix` / `analyzeDAGToPieceSLP` FOR EVERY `DAGWF dag`**! -/
theorem analyzePrefix_sound (dag : List DAGGate) (hwf : DAGWF dag) :
    ∀ n, n ≤ dag.length →
      let st := analyzePrefix dag n
      PieceSLPWF st.slp ∧ st.ops = n ∧ ∀ i, i < n → TagSound dag st.slp i (st.tagAt i) := by
  intro n; induction n with
  | zero => intro _; exact ⟨fun i hi => False.elim (Nat.not_lt_zero i hi), rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ m ih =>
    intro hm; rcases ih (by omega) with ⟨hwfS, hops, hAll⟩
    let st := analyzePrefix dag m; have hgm := hwf m (by omega); have hunf := evalDAG_unfold dag hwf m (by omega)
    have hAct : ∀ a : GateTag × Option PieceSLPGate,
        (match a with
         | (t, none) => TagSound dag st.slp m t
         | (t, some g) => ∃ hwf' : PieceSLPWF (st.slp.push g), TagSound dag (st.slp.push g) m t) →
        let st' : AnalyzeState := match a with | (t, none) => ⟨t :: st.tags, st.slp, st.ops + 1⟩ | (t, some g) => ⟨t :: st.tags, st.slp.push g, st.ops + 1⟩
        PieceSLPWF st'.slp ∧ st'.ops = m + 1 ∧ ∀ i, i < m + 1 → TagSound dag st'.slp i (st'.tagAt i) := by
      intro ⟨t, og⟩ h; cases og with
      | none =>
        refine ⟨hwfS, by dsimp only [st]; omega, fun i hi => ?_⟩
        by_cases hlt : i < m
        · rw [tagAt_cons_lt t st.tags st.slp st.ops i (by dsimp only [st]; omega)]; exact hAll i hlt
        · have him : i = m := by omega
          subst him; rw [tagAt_cons_eq_of (by dsimp only [st]; omega)]; exact h
      | some g =>
        rcases h with ⟨hwf', ht⟩
        refine ⟨hwf', by dsimp only [st]; omega, fun i hi => ?_⟩
        by_cases hlt : i < m
        · rw [tagAt_cons_lt t st.tags (st.slp.push g) st.ops i (by dsimp only [st]; omega)]; exact tagSound_push_slp dag st.slp hwfS g hwf' i _ (hAll i hlt)
        · have him : i = m := by omega
          subst him; rw [tagAt_cons_eq_of (by dsimp only [st]; omega)]; exact ht
    have hPushBase : ∀ k : BaseGermKind, (∀ x, Dyad.Eqv ((evalDAG dag m).fwd x) ((evalBaseGerm k).fwd x)) →
        ∃ hwf' : PieceSLPWF (st.slp.push (.base k)), TagSound dag (st.slp.push (.base k)) m (.isSLPGate st.slp.size (baseMeta k)) := fun k hEv =>
      let hwf' := pieceSLPWF_push_base st.slp hwfS k
      ⟨hwf', by dsimp only [st]; rw [Array.size_push]; omega,
        by unfold slpGateMeta; rw [array_getD_push, if_neg (Nat.lt_irrefl _), if_pos rfl]; rfl,
        fun x => by rw [evalSLPHo_unfold _ hwf' st.slp.size (by rw [Array.size_push]; omega), array_getD_push, if_neg (Nat.lt_irrefl _), if_pos rfl]; exact hEv x⟩
    dsimp only [analyzePrefix]; unfold stepAnalyze stepAnalyzeGate; apply hAct; unfold stepAnalyzeAction
    cases hgd : dag.getD m .id with
    | id => trivial
    | genx => rw [hgd] at hunf; exact hunf
    | genX => rw [hgd] at hunf; exact hunf
    | lift u =>
      rw [hgd] at hgm hunf; dsimp only at hgm hunf ⊢; have huS := hAll u hgm
      cases htu : st.tagAt u with
      | isGenx | isGenX => rw [htu] at huS; dsimp only [TagSound]; rw [hunf, huS]
      | isPrePos => rw [htu] at huS; exact hPushBase .bPos (fun _ => by rw [hunf, huS]; exact Dyad.eqv_refl _)
      | isPreInv => rw [htu] at huS; exact hPushBase .bInv (fun _ => by rw [hunf, huS]; exact Dyad.eqv_refl _)
      | _ => trivial
    | cat u v =>
      rw [hgd] at hgm hunf; dsimp only at hgm hunf ⊢; have huS := hAll u hgm.1; have hvS := hAll v hgm.2
      cases htu : st.tagAt u with
      | isGenx =>
        rw [htu] at huS; cases htv : st.tagAt v with
        | isLiftGenX => rw [htv] at hvS; dsimp only [TagSound]; rw [hunf, huS, hvS]
        | isGenx => rw [htv] at hvS; intro x; rw [hunf, huS, hvS]; exact Dyad.eqv_refl _
        | _ => trivial
      | isGenX =>
        rw [htu] at huS; cases htv : st.tagAt v with
        | isGenX => rw [htv] at hvS; intro x; rw [hunf, huS, hvS]; exact Dyad.eqv_refl _
        | _ => trivial
      | isLiftGenx =>
        rw [htu] at huS; cases htv : st.tagAt v with
        | isGenX => rw [htv] at hvS; dsimp only [TagSound]; rw [hunf, huS, hvS]
        | _ => trivial
      | isShiftX n1 =>
        rw [htu] at huS; cases htv : st.tagAt v with
        | isShiftX n2 =>
          rw [htv] at hvS; intro x; rw [hunf]; dsimp only [DyadHomeo.comp]
          exact Dyad.eqv_trans (hvS _) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genx n2).congr (huS x)) (Dyad.eqv_symm (DyadHomeo.iterPow_add DyadHomeo.genx n1 n2 x)))
        | _ => trivial
      | isShiftInvX δ =>
        rw [htu] at huS; cases htv : st.tagAt v with
        | isShiftInvX n2 =>
          rw [htv] at hvS; intro x; rw [hunf]; dsimp only [DyadHomeo.comp]
          exact Dyad.eqv_trans (hvS _) (Dyad.eqv_trans ((DyadHomeo.iterPow DyadHomeo.genX n2).congr (huS x)) (Dyad.eqv_symm (DyadHomeo.iterPow_add DyadHomeo.genX δ n2 x)))
        | isSLPGate idB mB =>
          rw [htv] at hvS; rcases hvS with ⟨hidB, hmB, hevB⟩
          exact ⟨hidB, hmB, fun x => by rw [hunf]; dsimp only [DyadHomeo.comp]; exact Dyad.eqv_trans (hevB _) ((evalSLPHo st.slp idB).congr (huS x))⟩
        | _ => trivial
      | isSLPGate id1 m1 =>
        rw [htu] at huS; cases htv : st.tagAt v with
        | isSLPGate id2 _ =>
          rw [htv] at hvS
          by_cases hc : (decide (id1 = id2) && (m1 == baseMeta .bPos) && (st.slp.getD id1 (.base .bInv) == .base .bPos)) = true
          · dsimp only; rw [if_pos hc]; dsimp only; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
            rcases hc with ⟨⟨hidEq, _⟩, hgPos⟩; subst hidEq; rcases huS with ⟨hid1, _, hev1⟩; rcases hvS with ⟨_, _, hev2⟩
            have hBase1 : evalSLPHo st.slp id1 = bumpPos := by
              rw [evalSLPHo_unfold _ hwfS id1 hid1, show st.slp.getD id1 (.base .bPos) = .base .bPos by unfold Array.getD at hgPos ⊢; rw [dif_pos hid1] at hgPos ⊢; exact hgPos]; rfl
            exact hPushBase .bPos2 (fun x => by rw [hunf]; dsimp only [evalBaseGerm, bumpPos2, DyadHomeo.comp]; rw [hBase1] at hev1 hev2; exact Dyad.eqv_trans (hev2 _) (bumpPos.congr (hev1 x)))
          · dsimp only; rw [if_neg hc]; trivial
        | isConjShift δ idB mB =>
          rw [htv] at hvS
          by_cases hDisj : m1.maxSupp ≤ mB.minSupp + δ
          · dsimp only; rw [if_pos hDisj]; dsimp only; rcases huS with ⟨hidA, hmA, hevA⟩; rcases hvS with ⟨hidB, hmB, hevB⟩
            have hwf' : PieceSLPWF (st.slp.push (.disjShiftComp id1 idB δ (combineMeta m1 mB δ))) := by
              rw [← hmA, ← hmB]; exact pieceSLPWF_push_comp st.slp hwfS id1 idB δ hidA hidB (by rw [hmA, hmB]; exact hDisj)
            refine ⟨hwf', by dsimp only [st]; rw [Array.size_push]; omega,
              by unfold slpGateMeta; rw [array_getD_push, if_neg (Nat.lt_irrefl _), if_pos rfl]; rfl, fun x => ?_⟩
            rw [evalSLPHo_unfold _ hwf' st.slp.size (by rw [Array.size_push]; omega), array_getD_push, if_neg (Nat.lt_irrefl _), if_pos rfl, hunf]
            dsimp only [DyadHomeo.comp]; rw [evalSLPHo_push_lt st.slp hwfS _ hwf' id1 hidA, evalSLPHo_push_lt st.slp hwfS _ hwf' idB hidB]
            exact Dyad.eqv_trans (hevB _) ((slotConj δ (evalSLPHo st.slp idB)).congr (hevA x))
          · dsimp only; rw [if_neg hDisj]; trivial
        | isShiftX n2 =>
          rw [htv] at hvS; match n2 with
          | 2 => rcases huS with ⟨hidG, hmG, hevG⟩; exact ⟨hidG, hmG, fun x => by rw [hunf]; dsimp only [DyadHomeo.comp]; exact Dyad.eqv_trans (hvS _) ((DyadHomeo.iterPow DyadHomeo.genx 2).congr (hevG x))⟩
          | 0 | 1 | _ + 3 => trivial
        | _ => trivial
      | isPreConj δ idB mB =>
        rw [htu] at huS; cases htv : st.tagAt v with
        | isShiftX δ' =>
          rw [htv] at hvS; by_cases hdeq : δ = δ'
          · subst hdeq; dsimp only; rw [if_pos rfl]; rcases huS with ⟨hidB, hmB, hevB⟩
            exact ⟨hidB, hmB, fun x => by rw [hunf]; dsimp only [DyadHomeo.comp, slotConj, DyadHomeo.conj]; exact Dyad.eqv_trans (hvS _) ((DyadHomeo.iterPow DyadHomeo.genx δ).congr (hevB x))⟩
          · dsimp only; rw [if_neg hdeq]; trivial
        | _ => trivial
      | isCombStep idG mG =>
        rw [htu] at huS; cases htv : st.tagAt v with
        | isCombStep idG' _ =>
          rw [htv] at hvS; by_cases hid : idG = idG'
          · subst hid; dsimp only; rw [if_pos rfl]; rcases huS with ⟨hidG, hmG, hev1⟩; rcases hvS with ⟨_, _, hev2⟩
            exact ⟨hidG, hmG, fun x => by rw [hunf]; dsimp only [DyadHomeo.comp, DyadHomeo.iterPow, DyadHomeo.id]; exact Dyad.eqv_trans (hev2 _) ((DyadHomeo.comp (evalSLPHo st.slp idG) (DyadHomeo.iterPow DyadHomeo.genx 2)).congr (hev1 x))⟩
          · dsimp only; rw [if_neg hid]; trivial
        | isCombIter idG' _ c2 =>
          rw [htv] at hvS; by_cases hid : idG = idG'
          · subst hid; dsimp only; rw [if_pos rfl]; rcases huS with ⟨hidG, hmG, hev1⟩; rcases hvS with ⟨_, _, hev2⟩
            exact ⟨hidG, hmG, fun x => by
              rw [hunf]; dsimp only [DyadHomeo.comp]; let F := DyadHomeo.comp (evalSLPHo st.slp idG) (DyadHomeo.iterPow DyadHomeo.genx 2)
              exact Dyad.eqv_trans (hev2 _) (Dyad.eqv_trans ((DyadHomeo.iterPow F c2).congr (hev1 x)) (Dyad.eqv_symm (DyadHomeo.iterPow_add F 1 c2 x)))⟩
          · dsimp only; rw [if_neg hid]; trivial
        | _ => trivial
      | isCombIter idG mG c1 =>
        rw [htu] at huS; cases htv : st.tagAt v with
        | isCombIter idG' _ c2 =>
          rw [htv] at hvS; by_cases hid : idG = idG'
          · subst hid; dsimp only; rw [if_pos rfl]; rcases huS with ⟨hidG, hmG, hev1⟩; rcases hvS with ⟨_, _, hev2⟩
            exact ⟨hidG, hmG, fun x => by
              rw [hunf]; dsimp only [DyadHomeo.comp]; let F := DyadHomeo.comp (evalSLPHo st.slp idG) (DyadHomeo.iterPow DyadHomeo.genx 2)
              exact Dyad.eqv_trans (hev2 _) (Dyad.eqv_trans ((DyadHomeo.iterPow F c2).congr (hev1 x)) (Dyad.eqv_symm (DyadHomeo.iterPow_add F c1 c2 x)))⟩
          · dsimp only; rw [if_neg hid]; trivial
        | isCombStep idG' _ =>
          rw [htv] at hvS; by_cases hid : idG = idG'
          · subst hid; dsimp only; rw [if_pos rfl]; rcases huS with ⟨hidG, hmG, hev1⟩; rcases hvS with ⟨_, _, hev2⟩
            exact ⟨hidG, hmG, fun x => by rw [hunf]; dsimp only [DyadHomeo.comp]; exact Dyad.eqv_trans (hev2 _) ((DyadHomeo.comp (evalSLPHo st.slp idG) (DyadHomeo.iterPow DyadHomeo.genx 2)).congr (hev1 x))⟩
          · dsimp only; rw [if_neg hid]; trivial
        | _ => trivial
      | _ => trivial

/-- Result of Highway #5 (`PieceSLP`) Multi-Nonterminal Solver evaluation. -/
structure Highway5Res where
  out          : CombDyad
  cache        : DAGCache
  ops          : Nat
  orbitJumps   : Nat
  stepsSkipped : Nat
  summary      : PrefixSummary

/-- **EXECUTABLE HIGHWAY #5 (`PieceSLP`) MULTI-NONTERMINAL SOLVER (`evalHighway5`)**:
    General `O(|dag|)` bottom-up `PieceSLP` recognizer + `O(height)` grammar-prefix orbit jump (`W_h5 = 1`)
    + `O(height)` single-path disjoint routing + universal flat fallback. -/
def evalHighway5 (dag : List DAGGate) (root : Nat) (x0 : CombDyad) : Highway5Res :=
  let st := analyzeDAGToPieceSLP dag
  let fallback (_ : Unit) : Highway5Res :=
    let rFl := evalFlatDAG dag dag.length emptyCache root (combDyadToDyad x0)
    ⟨.exact rFl.out, rFl.cache, st.ops + rFl.ops, 0, 0, emptySummary⟩
  match st.tagAt root, x0 with
  | .isCombIter idG mG t, .germSlot 2 d0 =>
    if mG.packed && decide (t ≤ mG.count) then
      let ps := slpPrefixSummary st.slp idG t
      if decide ((2 : Int) ≤ (d0 : Int) + ps.minPref) then
        ⟨.germSlot (2 * t + 2) (Int.toNat ((d0 : Int) + ps.netDelta)), baseGermCache mG, st.ops + ps.ops + 1, 1, t, ps⟩
      else fallback ()
    else fallback ()
  | .isCombStep idG mG, .germSlot 2 d0 =>
    if mG.packed && decide (1 ≤ mG.count) then
      let ps := slpPrefixSummary st.slp idG 1
      if decide ((2 : Int) ≤ (d0 : Int) + ps.minPref) then
        ⟨.germSlot 4 (Int.toNat ((d0 : Int) + ps.netDelta)), baseGermCache mG, st.ops + ps.ops + 1, 1, 1, ps⟩
      else fallback ()
    else fallback ()
  | .isSLPGate idG mG, _ =>
    let r := evalPieceSLP st.slp (idG + 1) idG (combDyadToDyad x0)
    ⟨.exact r.out, baseGermCache mG, st.ops + r.ops, 0, 0, emptySummary⟩
  | _, _ => fallback ()

/-- **UNIVERSAL SEMANTIC SOUNDNESS OF HIGHWAY #5 (`evalHighway5_sound`)**. -/
theorem evalHighway5_sound (dag : List DAGGate) (hwf : DAGWF dag) (root : Nat) (hroot : root < dag.length)
    (x0 : CombDyad) (hxpos : Dyad.Lt Dyad.zero (combDyadToDyad x0)) :
    Dyad.Eqv (combDyadToDyad (evalHighway5 dag root x0).out) ((evalDAG dag root).fwd (combDyadToDyad x0)) := by
  rcases analyzePrefix_sound dag hwf dag.length (Nat.le_refl _) with ⟨hwfS, _, hAll⟩
  have hTag := hAll root hroot
  have hFlatEq := (evalFlatDAG_spec dag hwf dag.length emptyCache root (combDyadToDyad x0) hroot hroot (cacheSound_empty dag) hxpos).2.2.1
  have hJump : ∀ idG mG t (d0 : Nat), idG < (analyzePrefix dag dag.length).slp.size → slpGateMeta (analyzePrefix dag dag.length).slp idG = mG →
      (∀ x, Dyad.Eqv ((evalDAG dag root).fwd x) ((DyadHomeo.iterPow (DyadHomeo.comp (evalSLPHo (analyzePrefix dag dag.length).slp idG) (DyadHomeo.iterPow DyadHomeo.genx 2)) t).fwd x)) →
      (mG.packed && decide (t ≤ mG.count)) = true →
      decide ((2 : Int) ≤ (d0 : Int) + (slpPrefixSummary (analyzePrefix dag dag.length).slp idG t).minPref) = true →
      Dyad.Eqv (combDyadToDyad (.germSlot (2 * t + 2) (Int.toNat ((d0 : Int) + (slpPrefixSummary (analyzePrefix dag dag.length).slp idG t).netDelta))))
               ((evalDAG dag root).fwd (combDyadToDyad (.germSlot 2 d0))) := fun idG mG t d0 hidG hmG hev hc1 hc2 => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1 hc2
    have hj := (pieceSLPOrbitJump_sound _ hwfS idG hidG (by rw [hmG]; exact hc1.1) t d0 (by rw [hmG]; exact hc1.2) hc2).1
    rw [combDyadToDyad_germSlot t _, combDyadToDyad_germSlot 0 d0]
    exact Dyad.eqv_trans (Dyad.eqv_symm hj) (Dyad.eqv_symm (hev _))
  unfold evalHighway5; rw [analyzeDAGToPieceSLP_eq_prefix]; dsimp only
  cases ht : (analyzePrefix dag dag.length).tagAt root
  all_goals try exact hFlatEq
  · rename_i idG mG; rw [ht] at hTag; rcases hTag with ⟨hidG, _, hev⟩
    exact Dyad.eqv_trans (theorem_pieceSLP_disjoint_routing_exact_and_O_depth _ hwfS idG hidG (combDyadToDyad x0)).1 (Dyad.eqv_symm (hev _))
  · rename_i idG mG
    cases x0 with
    | exact _ => exact hFlatEq
    | germSlot s d0 => match s with
      | 0 | 1 | _ + 3 => exact hFlatEq
      | 2 =>
        rw [ht] at hTag; rcases hTag with ⟨hidG, hmG, hev⟩; dsimp only
        by_cases hc1 : (mG.packed && decide (1 ≤ mG.count)) = true
        · rw [if_pos hc1]
          by_cases hc2 : decide ((2 : Int) ≤ (d0 : Int) + (slpPrefixSummary (analyzePrefix dag dag.length).slp idG 1).minPref) = true
          · rw [if_pos hc2]; exact hJump idG mG 1 d0 hidG hmG hev hc1 hc2
          · rw [if_neg hc2]; exact hFlatEq
        · rw [if_neg hc1]; exact hFlatEq
  · rename_i idG mG t
    cases x0 with
    | exact _ => exact hFlatEq
    | germSlot s d0 => match s with
      | 0 | 1 | _ + 3 => exact hFlatEq
      | 2 =>
        rw [ht] at hTag; rcases hTag with ⟨hidG, hmG, hev⟩; dsimp only
        by_cases hc1 : (mG.packed && decide (t ≤ mG.count)) = true
        · rw [if_pos hc1]
          by_cases hc2 : decide ((2 : Int) ≤ (d0 : Int) + (slpPrefixSummary (analyzePrefix dag dag.length).slp idG t).minPref) = true
          · rw [if_pos hc2]; exact hJump idG mG t d0 hidG hmG hev hc1 hc2
          · rw [if_neg hc2]; exact hFlatEq
        · rw [if_neg hc1]; exact hFlatEq

-- =============================================================================
-- Exact `O(k)` Highway #5 Recognition & Complexity Proofs on ALL FOUR Families
-- =============================================================================
theorem stepAnalyze_preserves (dag : List DAGGate) (st : AnalyzeState) (n : Nat) (hops : st.ops = n) :
    (∀ i, i < n → (stepAnalyze dag st n).tagAt i = st.tagAt i) ∧
    (∀ id, id < st.slp.size → (stepAnalyze dag st n).slp.getD id (.base .bPos) = st.slp.getD id (.base .bPos)) ∧
    st.slp.size ≤ (stepAnalyze dag st n).slp.size := by
  unfold stepAnalyze stepAnalyzeGate
  cases stepAnalyzeAction st (dag.getD n .id) with
  | mk t og => cases og with
    | none => exact ⟨fun i hi => tagAt_cons_lt t st.tags st.slp st.ops i (by omega), fun _ _ => rfl, Nat.le_refl _⟩
    | some g => exact ⟨fun i hi => tagAt_cons_lt t st.tags (st.slp.push g) st.ops i (by omega),
                       fun id hid => by rw [array_getD_push, if_pos hid], by rw [Array.size_push]; omega⟩
theorem analyzePrefix_stable (dag : List DAGGate) (m n : Nat) (hmn : m ≤ n) :
    (∀ i, i < m → (analyzePrefix dag n).tagAt i = (analyzePrefix dag m).tagAt i) ∧
    (∀ id, id < (analyzePrefix dag m).slp.size → (analyzePrefix dag n).slp.getD id (.base .bPos) = (analyzePrefix dag m).slp.getD id (.base .bPos)) ∧
    (analyzePrefix dag m).slp.size ≤ (analyzePrefix dag n).slp.size := by
  induction hmn with
  | refl => exact ⟨fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl _⟩
  | @step r hmr ih =>
    have : m ≤ r := hmr; have hst := stepAnalyze_preserves dag (analyzePrefix dag r) r (analyzePrefix_ops dag r)
    exact ⟨fun i hi => by dsimp only [analyzePrefix]; rw [hst.1 i (by omega), ih.1 i hi],
           fun id hid => by dsimp only [analyzePrefix]; rw [hst.2.1 id (Nat.lt_of_lt_of_le hid ih.2.2), ih.2.1 id hid],
           Nat.le_trans ih.2.2 hst.2.2⟩
theorem stepAnalyze_cat_shiftX {dag : List DAGGate} {st : AnalyzeState} {i u v n1 n2 : Nat}
    (hgd : dag.getD i .id = .cat u v) (hu : st.tagAt u = .isShiftX n1) (hv : st.tagAt v = .isShiftX n2) :
    stepAnalyze dag st i = ⟨.isShiftX (n1 + n2) :: st.tags, st.slp, st.ops + 1⟩ := by
  unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hgd]; dsimp only; rw [hu, hv]
theorem stepAnalyze_cat_shiftInvX {dag : List DAGGate} {st : AnalyzeState} {i u v n1 n2 : Nat}
    (hgd : dag.getD i .id = .cat u v) (hu : st.tagAt u = .isShiftInvX n1) (hv : st.tagAt v = .isShiftInvX n2) :
    stepAnalyze dag st i = ⟨.isShiftInvX (n1 + n2) :: st.tags, st.slp, st.ops + 1⟩ := by
  unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hgd]; dsimp only; rw [hu, hv]
theorem stepAnalyze_cat_preConj {dag : List DAGGate} {st : AnalyzeState} {i u v δ idB : Nat} {mB : PieceSLPMeta}
    (hgd : dag.getD i .id = .cat u v) (hu : st.tagAt u = .isShiftInvX δ) (hv : st.tagAt v = .isSLPGate idB mB) :
    stepAnalyze dag st i = ⟨.isPreConj δ idB mB :: st.tags, st.slp, st.ops + 1⟩ := by
  unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hgd]; dsimp only; rw [hu, hv]
theorem stepAnalyze_cat_conjShift {dag : List DAGGate} {st : AnalyzeState} {i u v δ idB : Nat} {mB : PieceSLPMeta}
    (hgd : dag.getD i .id = .cat u v) (hu : st.tagAt u = .isPreConj δ idB mB) (hv : st.tagAt v = .isShiftX δ) :
    stepAnalyze dag st i = ⟨.isConjShift δ idB mB :: st.tags, st.slp, st.ops + 1⟩ := by
  unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hgd]; dsimp only; rw [hu, hv]; dsimp only; rw [if_pos rfl]
theorem stepAnalyze_cat_disjShiftComp {dag : List DAGGate} {st : AnalyzeState} {i u v idA idB δ : Nat}
    {mA mB : PieceSLPMeta} (hgd : dag.getD i .id = .cat u v) (hu : st.tagAt u = .isSLPGate idA mA)
    (hv : st.tagAt v = .isConjShift δ idB mB) (hDisj : mA.maxSupp ≤ mB.minSupp + δ) :
    stepAnalyze dag st i = ⟨.isSLPGate st.slp.size (combineMeta mA mB δ) :: st.tags,
      st.slp.push (.disjShiftComp idA idB δ (combineMeta mA mB δ)), st.ops + 1⟩ := by
  unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hgd]; dsimp only; rw [hu, hv]; dsimp only; rw [if_pos hDisj]
theorem stepAnalyze_cat_combStep {dag : List DAGGate} {st : AnalyzeState} {i u v idG : Nat} {mG : PieceSLPMeta}
    (hgd : dag.getD i .id = .cat u v) (hu : st.tagAt u = .isSLPGate idG mG) (hv : st.tagAt v = .isShiftX 2) :
    stepAnalyze dag st i = ⟨.isCombStep idG mG :: st.tags, st.slp, st.ops + 1⟩ := by
  unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hgd]; dsimp only; rw [hu, hv]
theorem stepAnalyze_cat_combIter_ss {dag : List DAGGate} {st : AnalyzeState} {i u v idG : Nat} {mG : PieceSLPMeta}
    (hgd : dag.getD i .id = .cat u v) (hu : st.tagAt u = .isCombStep idG mG) (hv : st.tagAt v = .isCombStep idG mG) :
    stepAnalyze dag st i = ⟨.isCombIter idG mG 2 :: st.tags, st.slp, st.ops + 1⟩ := by
  unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hgd]; dsimp only; rw [hu, hv]; dsimp only; rw [if_pos rfl]
theorem stepAnalyze_cat_combIter_is {dag : List DAGGate} {st : AnalyzeState} {i u v idG c1 : Nat} {mG : PieceSLPMeta}
    (hgd : dag.getD i .id = .cat u v) (hu : st.tagAt u = .isCombIter idG mG c1) (hv : st.tagAt v = .isCombStep idG mG) :
    stepAnalyze dag st i = ⟨.isCombIter idG mG (c1 + 1) :: st.tags, st.slp, st.ops + 1⟩ := by
  unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hgd]; dsimp only; rw [hu, hv]; dsimp only; rw [if_pos rfl]
theorem stepAnalyze_cat_combIter_ii {dag : List DAGGate} {st : AnalyzeState} {i u v idG c1 c2 : Nat} {mG : PieceSLPMeta}
    (hgd : dag.getD i .id = .cat u v) (hu : st.tagAt u = .isCombIter idG mG c1) (hv : st.tagAt v = .isCombIter idG mG c2) :
    stepAnalyze dag st i = ⟨.isCombIter idG mG (c1 + c2) :: st.tags, st.slp, st.ops + 1⟩ := by
  unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hgd]; dsimp only; rw [hu, hv]; dsimp only; rw [if_pos rfl]
theorem analyzePrefix_prologue (dag : List DAGGate) (hpro : ∀ i, i < 11 → dag.getD i .id = prologueGate i) :
    let st := analyzePrefix dag 11
    st.slp = #[.base .bPos, .base .bPos2, .base .bInv] ∧
    st.tagAt 4 = .isSLPGate 0 (baseMeta .bPos) ∧ st.tagAt 5 = .isSLPGate 1 (baseMeta .bPos2) ∧
    st.tagAt 8 = .isSLPGate 2 (baseMeta .bInv) ∧ st.tagAt 9 = .isShiftX 2 ∧ st.tagAt 10 = .isShiftInvX 2 := by
  have h1 : analyzePrefix dag 1 = ⟨[.isGenx], #[], 1⟩ := by dsimp only [analyzePrefix]; unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hpro 0 (by omega)]; rfl
  have h2 : analyzePrefix dag 2 = ⟨[.isGenX, .isGenx], #[], 2⟩ := by change stepAnalyze dag (analyzePrefix dag 1) 1 = _; rw [h1]; unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hpro 1 (by omega)]; rfl
  have h3 : analyzePrefix dag 3 = ⟨[.isLiftGenX, .isGenX, .isGenx], #[], 3⟩ := by change stepAnalyze dag (analyzePrefix dag 2) 2 = _; rw [h2]; unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hpro 2 (by omega)]; rfl
  have h4 : analyzePrefix dag 4 = ⟨[.isPrePos, .isLiftGenX, .isGenX, .isGenx], #[], 4⟩ := by change stepAnalyze dag (analyzePrefix dag 3) 3 = _; rw [h3]; unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hpro 3 (by omega)]; rfl
  have h5 : analyzePrefix dag 5 = ⟨[.isSLPGate 0 (baseMeta .bPos), .isPrePos, .isLiftGenX, .isGenX, .isGenx], #[.base .bPos], 5⟩ := by change stepAnalyze dag (analyzePrefix dag 4) 4 = _; rw [h4]; unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hpro 4 (by omega)]; rfl
  have h6 : analyzePrefix dag 6 = ⟨[.isSLPGate 1 (baseMeta .bPos2), .isSLPGate 0 (baseMeta .bPos), .isPrePos, .isLiftGenX, .isGenX, .isGenx], #[.base .bPos, .base .bPos2], 6⟩ := by change stepAnalyze dag (analyzePrefix dag 5) 5 = _; rw [h5]; unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hpro 5 (by omega)]; rfl
  have h7 : analyzePrefix dag 7 = ⟨[.isLiftGenx, .isSLPGate 1 (baseMeta .bPos2), .isSLPGate 0 (baseMeta .bPos), .isPrePos, .isLiftGenX, .isGenX, .isGenx], #[.base .bPos, .base .bPos2], 7⟩ := by change stepAnalyze dag (analyzePrefix dag 6) 6 = _; rw [h6]; unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hpro 6 (by omega)]; rfl
  have h8 : analyzePrefix dag 8 = ⟨[.isPreInv, .isLiftGenx, .isSLPGate 1 (baseMeta .bPos2), .isSLPGate 0 (baseMeta .bPos), .isPrePos, .isLiftGenX, .isGenX, .isGenx], #[.base .bPos, .base .bPos2], 8⟩ := by change stepAnalyze dag (analyzePrefix dag 7) 7 = _; rw [h7]; unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hpro 7 (by omega)]; rfl
  have h9 : analyzePrefix dag 9 = ⟨[.isSLPGate 2 (baseMeta .bInv), .isPreInv, .isLiftGenx, .isSLPGate 1 (baseMeta .bPos2), .isSLPGate 0 (baseMeta .bPos), .isPrePos, .isLiftGenX, .isGenX, .isGenx], #[.base .bPos, .base .bPos2, .base .bInv], 9⟩ := by change stepAnalyze dag (analyzePrefix dag 8) 8 = _; rw [h8]; unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hpro 8 (by omega)]; rfl
  have h10 : analyzePrefix dag 10 = ⟨[.isShiftX 2, .isSLPGate 2 (baseMeta .bInv), .isPreInv, .isLiftGenx, .isSLPGate 1 (baseMeta .bPos2), .isSLPGate 0 (baseMeta .bPos), .isPrePos, .isLiftGenX, .isGenX, .isGenx], #[.base .bPos, .base .bPos2, .base .bInv], 10⟩ := by change stepAnalyze dag (analyzePrefix dag 9) 9 = _; rw [h9]; unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hpro 9 (by omega)]; rfl
  have h11 : analyzePrefix dag 11 = ⟨[.isShiftInvX 2, .isShiftX 2, .isSLPGate 2 (baseMeta .bInv), .isPreInv, .isLiftGenx, .isSLPGate 1 (baseMeta .bPos2), .isSLPGate 0 (baseMeta .bPos), .isPrePos, .isLiftGenX, .isGenX, .isGenx], #[.base .bPos, .base .bPos2, .base .bInv], 11⟩ := by change stepAnalyze dag (analyzePrefix dag 10) 10 = _; rw [h10]; unfold stepAnalyze stepAnalyzeGate stepAnalyzeAction; rw [hpro 10 (by omega)]; rfl
  dsimp only; rw [h11]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem mutualBinarySLPAux_meta_symm (kA : BaseGermKind) (m : Nat) :
    slpGateMeta (mutualBinarySLPAux kA kA m) (2 * m) = slpGateMeta (mutualBinarySLPAux kA kA m) (2 * m + 1) := by
  induction m with | zero => rfl | succ r ihr => unfold slpGateMeta; rw [mutualBinarySLPAux_topA, mutualBinarySLPAux_topB]; dsimp only [gateMeta]; rw [ihr]

/-- **EXACT `O(k)` HIGHWAY #5 SPECIFICATION ON `mutualBinaryCombDAG kA kB k`**. -/
theorem evalHighway5_mutualBinary_spec (kA kB : BaseGermKind) (k d0 : Nat)
    (hSafe : (2 : Int) ≤ (d0 : Int) + (slpGateMeta (mutualBinarySLPAux kA kB k) (2 * k)).minPref) :
    let dag := mutualBinaryCombDAG kA kB k
    let slp := mutualBinarySLPAux kA kB k
    let res := evalHighway5 dag (mbIterGate k k) (.germSlot 2 d0)
    res.out = .germSlot (2 * 2 ^ k + 2) (Int.toNat ((d0 : Int) + (slpGateMeta slp (2 * k)).netDelta)) ∧
    Dyad.Eqv (combDyadToDyad res.out) ((evalDAG dag (mbIterGate k k)).fwd (germSlotDyad 0 d0)) ∧
    maxWidth res.cache dag.length = 1 ∧ res.ops = 9 * k + 14 ∧ res.orbitJumps = 1 ∧ res.stepsSkipped = 2 ^ k := by
  dsimp only
  let dag := mutualBinaryCombDAG kA kB k
  have hwf := mutualBinaryCombDAG_wf kA kB k; have hlen : dag.length = 9 * k + 12 := mutualBinaryCombDAG_length kA kB k
  have hpro := analyzePrefix_prologue dag (mbDAG_getD_pro kA kB k)
  have hAnS := analyzePrefix_sound dag hwf dag.length (Nat.le_refl _)
  have hStab := fun m n hmn => analyzePrefix_stable dag m n hmn
  have hShTags : ∀ j, j ≤ k →
      (analyzePrefix dag (11 + 2 * j)).tagAt (mbXGate j) = .isShiftX (2 * 2 ^ j) ∧
      (analyzePrefix dag (11 + 2 * j)).tagAt (mbInvXGate j) = .isShiftInvX (2 * 2 ^ j) ∧
      (analyzePrefix dag (11 + 2 * j)).slp.size = 3 := by
    intro j; induction j with
    | zero => intro _; exact ⟨hpro.2.2.2.2.1, hpro.2.2.2.2.2, by rw [hpro.1]; rfl⟩
    | succ m ih =>
      intro hm; rcases ih (by omega) with ⟨hXm, hIXm, hszm⟩
      have h2 : 2 * 2 ^ m + 2 * 2 ^ m = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have hs1 : analyzePrefix dag (11 + 2 * m + 1) =
          ⟨.isShiftX (2 * 2 ^ (m + 1)) :: (analyzePrefix dag (11 + 2 * m)).tags, (analyzePrefix dag (11 + 2 * m)).slp, (analyzePrefix dag (11 + 2 * m)).ops + 1⟩ := by
        rw [analyzePrefix_succ, stepAnalyze_cat_shiftX (mbDAG_getD_shX kA kB k m hm) hXm hXm, h2]
      have hIX1 : (analyzePrefix dag (11 + 2 * m + 1)).tagAt (mbInvXGate m) = .isShiftInvX (2 * 2 ^ m) := by
        rw [(hStab (11 + 2 * m) (11 + 2 * m + 1) (by omega)).1 (mbInvXGate m) (mbInvXGate_lt m)]; exact hIXm
      have hs2 : analyzePrefix dag (11 + 2 * (m + 1)) =
          ⟨.isShiftInvX (2 * 2 ^ (m + 1)) :: (analyzePrefix dag (11 + 2 * m + 1)).tags, (analyzePrefix dag (11 + 2 * m + 1)).slp, (analyzePrefix dag (11 + 2 * m + 1)).ops + 1⟩ := by
        rw [show 11 + 2 * (m + 1) = (11 + 2 * m + 1) + 1 by omega, analyzePrefix_succ,
            stepAnalyze_cat_shiftInvX (by rw [show 11 + 2 * m + 1 = 12 + 2 * m by omega]; exact mbDAG_getD_shIX kA kB k m hm) hIX1 hIX1, h2]
      exact ⟨by dsimp only [mbXGate]; rw [hs2, tagAt_cons_lt _ _ _ _ _ (by rw [analyzePrefix_ops]; omega)]
                change (analyzePrefix dag (11 + 2 * m + 1)).tagAt (11 + 2 * m) = _
                rw [hs1]; exact tagAt_cons_eq_of (analyzePrefix_ops dag (11 + 2 * m)).symm,
             by dsimp only [mbInvXGate]; rw [hs2]; exact tagAt_cons_eq_of (by rw [analyzePrefix_ops]; omega),
             by rw [hs2, hs1]; exact hszm⟩
  let baseSlpId : BaseGermKind → Nat | .bPos => 0 | .bPos2 => 1 | .bInv => 2
  let slpIdA (j : Nat) : Nat := if j = 0 then baseSlpId kA else 3 + 2 * (j - 1)
  let slpIdB (j : Nat) : Nat := if j = 0 then baseSlpId kB else 3 + 2 * (j - 1) + 1
  have hBaseTag : ∀ kb, (analyzePrefix dag (11 + 2 * k)).tagAt (baseGermGate kb) = .isSLPGate (baseSlpId kb) (baseMeta kb) := fun kb => by
    have hst11 := (hStab 11 (11 + 2 * k) (by omega)).1
    cases kb <;> dsimp only [baseGermGate, baseSlpId]
    · rw [hst11 4 (by omega), hpro.2.1]
    · rw [hst11 5 (by omega), hpro.2.2.1]
    · rw [hst11 8 (by omega), hpro.2.2.2.1]
  have hCombTags : ∀ j, j ≤ k →
      let st := analyzePrefix dag (11 + 2 * k + 6 * j)
      let mA := slpGateMeta (mutualBinarySLPAux kA kB j) (2 * j)
      let mB := slpGateMeta (mutualBinarySLPAux kA kB j) (2 * j + 1)
      st.slp.size = 3 + 2 * j ∧ st.tagAt (mbAGate kA k j) = .isSLPGate (slpIdA j) mA ∧
      st.tagAt (if kA = kB then mbAGate kA k j else mbBGate kB k j) = .isSLPGate (if kA = kB then slpIdA j else slpIdB j) mB := by
    intro j; induction j with
    | zero =>
      intro _; refine ⟨(hShTags k (Nat.le_refl k)).2.2, ?_, ?_⟩
      · dsimp only [mbAGate, slpIdA]; rw [Nat.mul_zero, Nat.add_zero, if_pos rfl]; exact hBaseTag kA
      · dsimp only [mbAGate, mbBGate, slpIdA, slpIdB]; rw [Nat.mul_zero, Nat.add_zero, if_pos rfl, if_pos rfl]
        by_cases he : kA = kB
        · subst he; rw [if_pos rfl, if_pos rfl]; exact hBaseTag kA
        · rw [if_neg he, if_neg he]; exact hBaseTag kB
    | succ m ih =>
      intro hm; rcases ih (by omega) with ⟨hszS, htA, htB⟩
      let b := 11 + 2 * k + 6 * m; let gB := if kA = kB then mbAGate kA k m else mbBGate kB k m
      let idB := if kA = kB then slpIdA m else slpIdB m
      let mA := slpGateMeta (mutualBinarySLPAux kA kB m) (2 * m); let mB := slpGateMeta (mutualBinarySLPAux kA kB m) (2 * m + 1)
      have hmbM := mutualBinarySLPAux_wf_and_meta kA kB m
      have hXtag : (analyzePrefix dag b).tagAt (mbXGate m) = .isShiftX (2 * 2 ^ m) := by
        rw [(hStab (11 + 2 * m) b (by omega)).1 (mbXGate m) (mbXGate_lt m)]; exact (hShTags m (by omega)).1
      have hIXtag : (analyzePrefix dag b).tagAt (mbInvXGate m) = .isShiftInvX (2 * 2 ^ m) := by
        rw [(hStab (11 + 2 * m) b (by omega)).1 (mbInvXGate m) (mbInvXGate_lt m)]; exact (hShTags m (by omega)).2.1
      have hA'eq : slpGateMeta (mutualBinarySLPAux kA kB (m + 1)) (2 * (m + 1)) = combineMeta mA mB (2 * 2 ^ m) := by
        unfold slpGateMeta; rw [mutualBinarySLPAux_topA kA kB m]; dsimp only [gateMeta, mA, mB]; rw [hmbM.2.1]
      have hB'eq : slpGateMeta (mutualBinarySLPAux kA kB (m + 1)) (2 * (m + 1) + 1) = combineMeta mB mA (2 * 2 ^ m) := by
        unfold slpGateMeta; rw [mutualBinarySLPAux_topB kA kB m]; dsimp only [gateMeta, mA, mB]; rw [hmbM.2.1]
      have hs0 : analyzePrefix dag (b + 1) = ⟨.isPreConj (2 * 2 ^ m) idB mB :: (analyzePrefix dag b).tags, (analyzePrefix dag b).slp, (analyzePrefix dag b).ops + 1⟩ :=
        stepAnalyze_cat_preConj (mbDAG_getD_c0 kA kB k m hm) hIXtag htB
      have hs1 : analyzePrefix dag (b + 2) = ⟨.isConjShift (2 * 2 ^ m) idB mB :: (analyzePrefix dag (b + 1)).tags, (analyzePrefix dag b).slp, (analyzePrefix dag b).ops + 2⟩ := by
        rw [analyzePrefix_succ, stepAnalyze_cat_conjShift (mbDAG_getD_c1 kA kB k m hm)
          (by rw [hs0]; exact tagAt_cons_eq_of (analyzePrefix_ops dag b).symm)
          (by rw [(hStab b (b + 1) (by omega)).1 (mbXGate m) (by have := mbXGate_lt m; omega)]; exact hXtag), hs0]
      have hs2 : analyzePrefix dag (b + 3) =
          ⟨.isSLPGate (3 + 2 * m) (combineMeta mA mB (2 * 2 ^ m)) :: (analyzePrefix dag (b + 2)).tags,
           (analyzePrefix dag b).slp.push (.disjShiftComp (slpIdA m) idB (2 * 2 ^ m) (combineMeta mA mB (2 * 2 ^ m))), (analyzePrefix dag b).ops + 3⟩ := by
        rw [analyzePrefix_succ, stepAnalyze_cat_disjShiftComp (mbDAG_getD_c2 kA kB k m hm)
          (by rw [(hStab b (b + 2) (by omega)).1 (mbAGate kA k m) (mbAGate_lt kA k m)]; exact htA)
          (by rw [hs1]; exact tagAt_cons_eq_of (by rw [analyzePrefix_ops]))
          (by have := hmbM.2.2.2.2.2.2.2.2.1; have := hmbM.2.2.2.2.2.2.2.1; dsimp only [mA, mB]; omega), hs1]
        dsimp only; rw [hszS]
      have hs3 : analyzePrefix dag (b + 4) = ⟨.isPreConj (2 * 2 ^ m) (slpIdA m) mA :: (analyzePrefix dag (b + 3)).tags, (analyzePrefix dag (b + 3)).slp, (analyzePrefix dag (b + 3)).ops + 1⟩ :=
        stepAnalyze_cat_preConj (mbDAG_getD_c3 kA kB k m hm)
          (by rw [(hStab b (b + 3) (by omega)).1 (mbInvXGate m) (by have := mbInvXGate_lt m; omega)]; exact hIXtag)
          (by rw [(hStab b (b + 3) (by omega)).1 (mbAGate kA k m) (mbAGate_lt kA k m)]; exact htA)
      have hs4 : analyzePrefix dag (b + 5) = ⟨.isConjShift (2 * 2 ^ m) (slpIdA m) mA :: (analyzePrefix dag (b + 4)).tags, (analyzePrefix dag (b + 3)).slp, (analyzePrefix dag (b + 3)).ops + 2⟩ := by
        rw [analyzePrefix_succ, stepAnalyze_cat_conjShift (mbDAG_getD_c4 kA kB k m hm)
          (by rw [hs3]; exact tagAt_cons_eq_of (analyzePrefix_ops dag (b + 3)).symm)
          (by rw [(hStab b (b + 4) (by omega)).1 (mbXGate m) (by have := mbXGate_lt m; omega)]; exact hXtag), hs3]
      have hszSlp3 : (analyzePrefix dag (b + 3)).slp.size = 3 + 2 * m + 1 := by rw [hs2]; dsimp only; rw [Array.size_push, hszS]
      have hglt : gB < b := by
        dsimp only [gB]; by_cases he : kA = kB
        · rw [if_pos he]; exact mbAGate_lt kA k m
        · rw [if_neg he]; exact mbBGate_lt kB k m
      have hs5 : analyzePrefix dag (11 + 2 * k + 6 * (m + 1)) =
          ⟨.isSLPGate (3 + 2 * m + 1) (combineMeta mB mA (2 * 2 ^ m)) :: (analyzePrefix dag (b + 5)).tags,
           (analyzePrefix dag (b + 3)).slp.push (.disjShiftComp idB (slpIdA m) (2 * 2 ^ m) (combineMeta mB mA (2 * 2 ^ m))), (analyzePrefix dag (b + 3)).ops + 3⟩ := by
        rw [show 11 + 2 * k + 6 * (m + 1) = (b + 5) + 1 by omega, analyzePrefix_succ,
            stepAnalyze_cat_disjShiftComp (mbDAG_getD_c5 kA kB k m hm)
              (by rw [(hStab b (b + 5) (by omega)).1 gB hglt]; exact htB)
              (by rw [hs4]; exact tagAt_cons_eq_of (by rw [analyzePrefix_ops]))
              (by have := hmbM.2.2.2.2.2.2.2.2.2; have := hmbM.2.2.2.2.2.2.1; dsimp only [mA, mB]; omega), hs4]
        dsimp only; rw [hszSlp3]
      have hTagA : (analyzePrefix dag (11 + 2 * k + 6 * (m + 1))).tagAt (mbAGate kA k (m + 1)) =
          .isSLPGate (slpIdA (m + 1)) (combineMeta mA mB (2 * 2 ^ m)) := by
        dsimp only [mbAGate, slpIdA]; rw [if_neg (Nat.succ_ne_zero m), show m + 1 - 1 = m by omega,
          (hStab (b + 3) (11 + 2 * k + 6 * (m + 1)) (by omega)).1 (b + 2) (by omega), hs2]
        exact tagAt_cons_eq_of (by rw [analyzePrefix_ops])
      have hTagB : (analyzePrefix dag (11 + 2 * k + 6 * (m + 1))).tagAt (mbBGate kB k (m + 1)) =
          .isSLPGate (slpIdB (m + 1)) (combineMeta mB mA (2 * 2 ^ m)) := by
        dsimp only [mbBGate, slpIdB]; rw [if_neg (Nat.succ_ne_zero m), show m + 1 - 1 = m by omega, hs5]
        exact tagAt_cons_eq_of (by rw [analyzePrefix_ops])
      refine ⟨by rw [hs5]; dsimp only; rw [Array.size_push, hszSlp3]; omega, by rw [hA'eq]; exact hTagA, ?_⟩
      by_cases he : kA = kB
      · subst he; simp only [↓reduceIte]; have hmEq : mA = mB := mutualBinarySLPAux_meta_symm kA m; rw [hTagA, hB'eq, hmEq]
      · simp only [he, ↓reduceIte]; rw [hB'eq]; exact hTagB
  let mTop := slpGateMeta (mutualBinarySLPAux kA kB k) (2 * k); let idTop := slpIdA k
  have hStepTag : (analyzePrefix dag (mbStepGate k + 1)).tagAt (mbStepGate k) = .isCombStep idTop mTop := by
    rw [analyzePrefix_succ, stepAnalyze_cat_combStep (mbDAG_getD_step kA kB k)
      (by rw [show mbStepGate k = 11 + 2 * k + 6 * k by unfold mbStepGate; omega]; exact (hCombTags k (Nat.le_refl k)).2.1)
      (by rw [(hStab 11 (mbStepGate k) (by unfold mbStepGate; omega)).1 9 (by omega)]; exact hpro.2.2.2.2.1)]
    exact tagAt_cons_eq_of (analyzePrefix_ops dag (mbStepGate k)).symm
  have hIterTag : ∀ j, j ≤ k → 1 ≤ j →
      (analyzePrefix dag (mbIterGate k j + 1)).tagAt (mbIterGate k j) = .isCombIter idTop mTop (2 ^ j) := by
    intro j; induction j with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _
      cases m with
      | zero =>
        have hSt1 : (analyzePrefix dag (mbIterGate k 1)).tagAt (mbIterGate k 0) = .isCombStep idTop mTop := hStepTag
        rw [analyzePrefix_succ, stepAnalyze_cat_combIter_ss (mbDAG_getD_iter kA kB k 0 hm) hSt1 hSt1]
        exact tagAt_cons_eq_of (analyzePrefix_ops dag (mbIterGate k 1)).symm
      | succ m' =>
        have hih' : (analyzePrefix dag (mbIterGate k (m' + 2))).tagAt (mbIterGate k (m' + 1)) = .isCombIter idTop mTop (2 ^ (m' + 1)) := ih (by omega) (by omega)
        rw [analyzePrefix_succ, stepAnalyze_cat_combIter_ii (mbDAG_getD_iter kA kB k (m' + 1) hm) hih' hih',
            show 2 ^ (m' + 1) + 2 ^ (m' + 1) = 2 ^ (m' + 2) by rw [Nat.pow_succ 2 (m' + 1)]; omega]
        exact tagAt_cons_eq_of (analyzePrefix_ops dag (mbIterGate k (m' + 2))).symm
  have hmbK := mutualBinarySLPAux_wf_and_meta kA kB k
  have hRootEq : dag.length = mbIterGate k k + 1 := by rw [hlen]; cases k <;> dsimp [mbIterGate, mbStepGate] <;> omega
  have hSlpMetaEq : slpGateMeta (analyzeDAGToPieceSLP dag).slp idTop = mTop := by
    have hTagRoot := hAnS.2.2 (mbIterGate k k) (by omega); rw [analyzeDAGToPieceSLP_eq_prefix]
    cases hk0 : k with
    | zero => subst hk0; rw [hRootEq] at hTagRoot ⊢; dsimp only [mbIterGate] at hTagRoot ⊢; rw [hStepTag] at hTagRoot; exact hTagRoot.2.1
    | succ m => subst hk0; rw [hRootEq] at hTagRoot ⊢; rw [hIterTag (m + 1) (Nat.le_refl _) (by omega)] at hTagRoot; exact hTagRoot.2.1
  have hpsFull : slpPrefixSummary (analyzeDAGToPieceSLP dag).slp idTop (2 ^ k) = metaToSummary mTop := by
    unfold slpPrefixSummary slpPrefixSummaryAux
    rw [if_neg (by have := Nat.two_pow_pos k; omega), hSlpMetaEq, if_pos (by dsimp only [mTop]; rw [hmbK.2.1]; exact Nat.le_refl _)]
  have hW1 : maxWidth (baseGermCache mTop) dag.length = 1 := maxWidth_baseGermCache mTop dag.length (by rw [hlen]; omega) (by
    have hmSup := pieceSLP_meta_and_support (mutualBinarySLPAux kA kB k) hmbK.1 (2 * k) (by rw [mutualBinarySLPAux_size]; omega)
    have := hmSup.2.2.2.1; have := hmSup.2.2.2.2.2.2.1; dsimp only [mTop]; omega)
  have hEv5 : evalHighway5 dag (mbIterGate k k) (.germSlot 2 d0) =
      ⟨.germSlot (2 * 2 ^ k + 2) (Int.toNat ((d0 : Int) + mTop.netDelta)), baseGermCache mTop, dag.length + 2, 1, 2 ^ k, metaToSummary mTop⟩ := by
    have hopsEq : (analyzeDAGToPieceSLP dag).ops = dag.length := by rw [analyzeDAGToPieceSLP_eq_prefix]; exact hAnS.2.1
    unfold evalHighway5; dsimp only
    cases hk0 : k with
    | zero =>
      subst hk0; rw [show (analyzeDAGToPieceSLP dag).tagAt (mbIterGate 0 0) = .isCombStep idTop mTop by rw [analyzeDAGToPieceSLP_eq_prefix, hRootEq]; exact hStepTag]
      dsimp only; rw [if_pos (by simp [mTop, hmbK.2.1, hmbK.2.2.2.2.2.1]), hpsFull,
        if_pos (by unfold metaToSummary; dsimp only; exact decide_eq_true hSafe), hopsEq]; rfl
    | succ m =>
      subst hk0; rw [show (analyzeDAGToPieceSLP dag).tagAt (mbIterGate (m + 1) (m + 1)) = .isCombIter idTop mTop (2 ^ (m + 1)) by
        rw [analyzeDAGToPieceSLP_eq_prefix, hRootEq]; exact hIterTag (m + 1) (Nat.le_refl _) (by omega)]
      dsimp only; rw [if_pos (by simp [mTop, hmbK.2.1, hmbK.2.2.2.2.2.1]), hpsFull,
        if_pos (by unfold metaToSummary; dsimp only; exact decide_eq_true hSafe), hopsEq]; rfl
  have hSound := evalHighway5_sound dag hwf (mbIterGate k k) (by omega) (.germSlot 2 d0) (by
    rw [combDyadToDyad_germSlot 0 d0]
    have hmSup := pieceSLP_meta_and_support (mutualBinarySLPAux kA kB k) hmbK.1 (2 * k) (by rw [mutualBinarySLPAux_size]; omega)
    exact Dyad.lt_trans (by unfold Dyad.Lt Dyad.zero Dyad.ofNat; decide) (germSlotDyad_bounds 0 d0 (by have := hmSup.2.2.2.2.1; omega)).1)
  rw [combDyadToDyad_germSlot 0 d0] at hSound
  exact ⟨by rw [hEv5], hSound, by rw [hEv5]; exact hW1, by rw [hEv5]; change dag.length + 2 = 9 * k + 14; omega, by rw [hEv5], by rw [hEv5]⟩
theorem fibSLPAux_meta_mono (n1 n2 idx : Nat) (h12 : n1 ≤ n2) (hi : idx < n1 + 2) :
    slpGateMeta (fibSLPAux n2) idx = slpGateMeta (fibSLPAux n1) idx := by
  induction h12 with
  | refl => rfl
  | @step q hq ihq => have : n1 ≤ q := hq; exact (by unfold slpGateMeta; rw [fibSLPAux_prefix q idx (by omega)] : slpGateMeta (fibSLPAux (q + 1)) idx = _).trans ihq

/-- **EXACT `O(k)` HIGHWAY #5 SPECIFICATION ON APERIODIC `fibCombDAGAux m`**. -/
theorem evalHighway5_fib_spec (m d0 : Nat) (hd0 : 2 ≤ d0) :
    let dag := fibCombDAGAux m
    let slp := fibSLPAux m
    let res := evalHighway5 dag (fIterGate m (m + 1)) (.germSlot 2 d0)
    res.out = .germSlot (2 * fibNum (m + 2) + 2) (Int.toNat ((d0 : Int) + (slpGateMeta slp (m + 1)).netDelta)) ∧
    Dyad.Eqv (combDyadToDyad res.out) ((evalDAG dag (fIterGate m (m + 1))).fwd (germSlotDyad 0 d0)) ∧
    maxWidth res.cache dag.length = 1 ∧ res.ops = 6 * m + 14 ∧ res.orbitJumps = 1 ∧ res.stepsSkipped = fibNum (m + 2) := by
  dsimp only; let dag := fibCombDAGAux m
  have hwf := fibCombDAGAux_wf m; have hlen : dag.length = 6 * m + 12 := fibCombDAGAux_length m
  have hpro := analyzePrefix_prologue dag (fibDAG_getD_pro m)
  have hAnS := analyzePrefix_sound dag hwf dag.length (Nat.le_refl _)
  have hStab := fun a b hab => analyzePrefix_stable dag a b hab
  have hShTags : ∀ j, j ≤ m →
      (∀ idx, idx ≤ j + 1 →
        (analyzePrefix dag (11 + 2 * j)).tagAt (fXGate idx) = .isShiftX (2 * fibNum (idx + 1)) ∧
        (analyzePrefix dag (11 + 2 * j)).tagAt (fInvXGate idx) = .isShiftInvX (2 * fibNum (idx + 1))) ∧
      (analyzePrefix dag (11 + 2 * j)).slp.size = 3 := by
    intro j; induction j with
    | zero =>
      intro _; refine ⟨fun idx hidx => ?_, by rw [hpro.1]; rfl⟩
      cases idx with | zero => exact ⟨hpro.2.2.2.2.1, hpro.2.2.2.2.2⟩ | succ n => cases n with | zero => exact ⟨hpro.2.2.2.2.1, hpro.2.2.2.2.2⟩ | succ _ => omega
    | succ r ih =>
      intro hr; rcases ih (by omega) with ⟨hAllR, hszR⟩
      have hfib : 2 * fibNum (r + 2) + 2 * fibNum (r + 1) = 2 * fibNum (r + 3) := by change _ = 2 * (fibNum (r + 2) + fibNum (r + 1)); omega
      have hs0 : analyzePrefix dag (11 + 2 * r + 1) =
          ⟨.isShiftX (2 * fibNum (r + 3)) :: (analyzePrefix dag (11 + 2 * r)).tags, (analyzePrefix dag (11 + 2 * r)).slp, (analyzePrefix dag (11 + 2 * r)).ops + 1⟩ := by
        rw [analyzePrefix_succ, stepAnalyze_cat_shiftX (fibDAG_getD_shX m r hr) (hAllR (r + 1) (by omega)).1 (hAllR r (by omega)).1, hfib]
      have hs1 : analyzePrefix dag (11 + 2 * (r + 1)) =
          ⟨.isShiftInvX (2 * fibNum (r + 3)) :: (analyzePrefix dag (11 + 2 * r + 1)).tags, (analyzePrefix dag (11 + 2 * r)).slp, (analyzePrefix dag (11 + 2 * r)).ops + 2⟩ := by
        rw [show 11 + 2 * (r + 1) = (11 + 2 * r + 1) + 1 by omega, analyzePrefix_succ,
            stepAnalyze_cat_shiftInvX (by rw [show 11 + 2 * r + 1 = 12 + 2 * r by omega]; exact fibDAG_getD_shIX m r hr)
              (by rw [(hStab (11 + 2 * r) (11 + 2 * r + 1) (by omega)).1 (fInvXGate (r + 1)) (by have := fInvXGate_lt (r + 1); omega)]; exact (hAllR (r + 1) (by omega)).2)
              (by rw [(hStab (11 + 2 * r) (11 + 2 * r + 1) (by omega)).1 (fInvXGate r) (by have := fInvXGate_lt r; omega)]; exact (hAllR r (by omega)).2), hfib, hs0]
      refine ⟨fun idx hidx => ?_, by rw [hs1]; exact hszR⟩
      by_cases hlt : idx ≤ r + 1
      · exact ⟨by rw [(hStab (11 + 2 * r) (11 + 2 * (r + 1)) (by omega)).1 (fXGate idx) (by have := fXGate_lt idx; omega)]; exact (hAllR idx hlt).1,
               by rw [(hStab (11 + 2 * r) (11 + 2 * (r + 1)) (by omega)).1 (fInvXGate idx) (by have := fInvXGate_lt idx; omega)]; exact (hAllR idx hlt).2⟩
      · have heq : idx = r + 2 := by omega
        subst heq
        exact ⟨by dsimp only [fXGate]; rw [(hStab (11 + 2 * r + 1) (11 + 2 * (r + 1)) (by omega)).1 (11 + 2 * r) (by omega), hs0]; exact tagAt_cons_eq_of (analyzePrefix_ops dag (11 + 2 * r)).symm,
               by dsimp only [fInvXGate]; rw [hs1]; exact tagAt_cons_eq_of (by rw [analyzePrefix_ops]; omega)⟩
  let fSlpId : Nat → Nat | 0 => 0 | 1 => 1 | j + 2 => 3 + j
  have hCombTags : ∀ j, j ≤ m →
      (analyzePrefix dag (11 + 2 * m + 3 * j)).slp.size = 3 + j ∧
      ∀ idx, idx ≤ j + 1 → (analyzePrefix dag (11 + 2 * m + 3 * j)).tagAt (fCombGate m idx) = .isSLPGate (fSlpId idx) (slpGateMeta (fibSLPAux m) idx) := by
    intro j; induction j with
    | zero =>
      intro _; refine ⟨(hShTags m (Nat.le_refl m)).2, fun idx hidx => ?_⟩
      have hst11 := (hStab 11 (11 + 2 * m) (by omega)).1; rw [Nat.mul_zero, Nat.add_zero]
      cases idx with
      | zero => rw [fibSLPAux_meta_mono 0 m 0 (Nat.zero_le m) (by omega)]; dsimp only [fCombGate, fSlpId]; rw [hst11 4 (by omega), hpro.2.1]; rfl
      | succ n => cases n with
        | zero => rw [fibSLPAux_meta_mono 0 m 1 (Nat.zero_le m) (by omega)]; dsimp only [fCombGate, fSlpId]; rw [hst11 5 (by omega), hpro.2.2.1]; rfl
        | succ _ => omega
    | succ r ih =>
      intro hr; rcases ih (by omega) with ⟨hszR, hAllR⟩
      let b := 11 + 2 * m + 3 * r; let m1 := slpGateMeta (fibSLPAux m) (r + 1); let m0 := slpGateMeta (fibSLPAux m) r
      have hfm := fibSLPAux_wf_and_meta m; have hi1 := hfm.2 (r + 1) (by omega); have hi0 := hfm.2 r (by omega)
      have hX1 : (analyzePrefix dag b).tagAt (fXGate (r + 1)) = .isShiftX (2 * fibNum (r + 2)) := by
        rw [(hStab (11 + 2 * m) b (by omega)).1 (fXGate (r + 1)) (by have := fXGate_lt (r + 1); omega)]; exact ((hShTags m (Nat.le_refl m)).1 (r + 1) (by omega)).1
      have hI1 : (analyzePrefix dag b).tagAt (fInvXGate (r + 1)) = .isShiftInvX (2 * fibNum (r + 2)) := by
        rw [(hStab (11 + 2 * m) b (by omega)).1 (fInvXGate (r + 1)) (by have := fInvXGate_lt (r + 1); omega)]; exact ((hShTags m (Nat.le_refl m)).1 (r + 1) (by omega)).2
      have hs0 : analyzePrefix dag (b + 1) = ⟨.isPreConj (2 * fibNum (r + 2)) (fSlpId r) m0 :: (analyzePrefix dag b).tags, (analyzePrefix dag b).slp, (analyzePrefix dag b).ops + 1⟩ :=
        stepAnalyze_cat_preConj (fibDAG_getD_c0 m r hr) hI1 (hAllR r (by omega))
      have hs1 : analyzePrefix dag (b + 2) = ⟨.isConjShift (2 * fibNum (r + 2)) (fSlpId r) m0 :: (analyzePrefix dag (b + 1)).tags, (analyzePrefix dag b).slp, (analyzePrefix dag b).ops + 2⟩ := by
        rw [analyzePrefix_succ, stepAnalyze_cat_conjShift (fibDAG_getD_c1 m r hr)
          (by rw [hs0]; exact tagAt_cons_eq_of (analyzePrefix_ops dag b).symm)
          (by rw [(hStab b (b + 1) (by omega)).1 (fXGate (r + 1)) (by have := fXGate_lt (r + 1); omega)]; exact hX1), hs0]
      have hMetaNew : slpGateMeta (fibSLPAux m) (r + 2) = combineMeta m1 m0 (2 * fibNum (r + 2)) := by
        rw [fibSLPAux_meta_mono (r + 1) m (r + 2) (by omega) (by omega)]; unfold slpGateMeta; rw [fibSLPAux_top r]; dsimp only [gateMeta]
        rw [(fibSLPAux_meta_mono r m (r + 1) (by omega) (by omega)).symm, (fibSLPAux_meta_mono r m r (by omega) (by omega)).symm, hi1.1]
      have hs2 : analyzePrefix dag (11 + 2 * m + 3 * (r + 1)) =
          ⟨.isSLPGate (3 + r) (combineMeta m1 m0 (2 * fibNum (r + 2))) :: (analyzePrefix dag (b + 2)).tags,
           (analyzePrefix dag b).slp.push (.disjShiftComp (fSlpId (r + 1)) (fSlpId r) (2 * fibNum (r + 2)) (combineMeta m1 m0 (2 * fibNum (r + 2)))), (analyzePrefix dag b).ops + 3⟩ := by
        rw [show 11 + 2 * m + 3 * (r + 1) = (b + 2) + 1 by omega, analyzePrefix_succ,
            stepAnalyze_cat_disjShiftComp (fibDAG_getD_c2 m r hr)
              (by rw [(hStab b (b + 2) (by omega)).1 (fCombGate m (r + 1)) (by have := fCombGate_lt m (r + 1); omega)]; exact hAllR (r + 1) (by omega))
              (by rw [hs1]; exact tagAt_cons_eq_of (by rw [analyzePrefix_ops]))
              (by have h1x := hi1.2.2.2.2.1; have h0x := hi0.2.2.2.1; dsimp only [m1, m0] at h1x h0x ⊢; rw [h1x, h0x, show r + 1 + 1 = r + 2 by omega]; omega), hs1]
        dsimp only; rw [hszR]
      refine ⟨by rw [hs2]; dsimp only; rw [Array.size_push, hszR]; omega, fun idx hidx => ?_⟩
      by_cases hlt : idx ≤ r + 1
      · rw [(hStab b (11 + 2 * m + 3 * (r + 1)) (by omega)).1 (fCombGate m idx) (by have := fCombGate_lt m idx; omega)]; exact hAllR idx hlt
      · have heq : idx = r + 2 := by omega
        subst heq; dsimp only [fCombGate, fSlpId]; rw [hs2, hMetaNew]; exact tagAt_cons_eq_of (by rw [analyzePrefix_ops])
  let mTop := slpGateMeta (fibSLPAux m) (m + 1); let idTop := fSlpId (m + 1)
  have hStepTag : (analyzePrefix dag (fStepGate m + 1)).tagAt (fStepGate m) = .isCombStep idTop mTop := by
    rw [analyzePrefix_succ, stepAnalyze_cat_combStep (fibDAG_getD_step m)
      (by rw [show fStepGate m = 11 + 2 * m + 3 * m by unfold fStepGate; omega]; exact (hCombTags m (Nat.le_refl m)).2 (m + 1) (Nat.le_refl _))
      (by rw [(hStab 11 (fStepGate m) (by unfold fStepGate; omega)).1 9 (by omega)]; exact hpro.2.2.2.2.1)]
    exact tagAt_cons_eq_of (analyzePrefix_ops dag (fStepGate m)).symm
  have hIterTag : ∀ j, j ≤ m + 1 → 2 ≤ j →
      (analyzePrefix dag (fIterGate m j + 1)).tagAt (fIterGate m j) = .isCombIter idTop mTop (fibNum (j + 1)) := by
    intro j; induction j using Nat.strongRecOn with
    | ind n ih =>
      intro hn hn2; match n with
      | 0 | 1 => omega
      | r + 2 =>
        have hgdIt := fibDAG_getD_iter m r (by omega)
        match r with
        | 0 =>
          have hSt1 : (analyzePrefix dag (fIterGate m 2)).tagAt (fIterGate m 1) = .isCombStep idTop mTop := hStepTag
          have hSt0 : (analyzePrefix dag (fIterGate m 2)).tagAt (fIterGate m 0) = .isCombStep idTop mTop := hStepTag
          rw [analyzePrefix_succ, stepAnalyze_cat_combIter_ss hgdIt hSt1 hSt0]; exact tagAt_cons_eq_of (analyzePrefix_ops dag (fIterGate m 2)).symm
        | 1 =>
          have ih2' : (analyzePrefix dag (fIterGate m 3)).tagAt (fIterGate m 2) = .isCombIter idTop mTop (fibNum 3) := ih 2 (by omega) (by omega) (by omega)
          have hst : (analyzePrefix dag (fIterGate m 3)).tagAt (fIterGate m 1) = .isCombStep idTop mTop := by
            dsimp only [fIterGate]; rw [(hStab (fStepGate m + 1) (fStepGate m + 1 + 1) (by omega)).1 (fStepGate m) (Nat.lt_succ_self _)]; exact hStepTag
          rw [analyzePrefix_succ, stepAnalyze_cat_combIter_is hgdIt ih2' hst]; exact tagAt_cons_eq_of (analyzePrefix_ops dag (fIterGate m 3)).symm
        | r' + 2 =>
          have ih1' : (analyzePrefix dag (fIterGate m (r' + 4))).tagAt (fIterGate m (r' + 3)) = .isCombIter idTop mTop (fibNum (r' + 4)) := ih (r' + 3) (by omega) (by omega) (by omega)
          have ih0 := ih (r' + 2) (by omega) (by omega) (by omega)
          have hPrev0 : (analyzePrefix dag (fIterGate m (r' + 4))).tagAt (fIterGate m (r' + 2)) = .isCombIter idTop mTop (fibNum (r' + 3)) := by
            rw [(hStab (fIterGate m (r' + 2) + 1) (fIterGate m (r' + 4)) (by dsimp only [fIterGate, fStepGate]; omega)).1 _ (Nat.lt_succ_self _)]; exact ih0
          rw [analyzePrefix_succ, stepAnalyze_cat_combIter_ii hgdIt ih1' hPrev0]; exact tagAt_cons_eq_of (analyzePrefix_ops dag (fIterGate m (r' + 4))).symm
  have hfm := fibSLPAux_wf_and_meta m; have hinfo := hfm.2 (m + 1) (by omega)
  have hRootEq : dag.length = fIterGate m (m + 1) + 1 := by rw [hlen]; cases m <;> dsimp [fIterGate, fStepGate] <;> omega
  have hSlpMetaEq : slpGateMeta (analyzeDAGToPieceSLP dag).slp idTop = mTop := by
    have hTagRoot := hAnS.2.2 (fIterGate m (m + 1)) (by omega); rw [analyzeDAGToPieceSLP_eq_prefix]
    cases hm0 : m with
    | zero => subst hm0; rw [hRootEq] at hTagRoot ⊢; dsimp only [fIterGate] at hTagRoot ⊢; rw [hStepTag] at hTagRoot; exact hTagRoot.2.1
    | succ r => subst hm0; rw [hRootEq] at hTagRoot ⊢; rw [hIterTag (r + 2) (Nat.le_refl _) (by omega)] at hTagRoot; exact hTagRoot.2.1
  have hpsFull : slpPrefixSummary (analyzeDAGToPieceSLP dag).slp idTop (fibNum (m + 2)) = metaToSummary mTop := by
    unfold slpPrefixSummary slpPrefixSummaryAux
    rw [if_neg (by have := fibNum_pos (m + 2) (by omega); omega), hSlpMetaEq, if_pos (by dsimp only [mTop]; rw [hinfo.1]; exact Nat.le_refl _)]
  have hW1 : maxWidth (baseGermCache mTop) dag.length = 1 := maxWidth_baseGermCache mTop dag.length (by rw [hlen]; omega) (by
    have hmSup := pieceSLP_meta_and_support (fibSLPAux m) hfm.1 (m + 1) (by rw [fibSLPAux_size]; omega)
    have := hmSup.2.2.2.1; have := hmSup.2.2.2.2.2.2.1; dsimp only [mTop]; omega)
  have hSafe : (2 : Int) ≤ (d0 : Int) + mTop.minPref := by dsimp only [mTop]; rw [hinfo.2.2.2.2.2.2.1]; omega
  have hEv5 : evalHighway5 dag (fIterGate m (m + 1)) (.germSlot 2 d0) =
      ⟨.germSlot (2 * fibNum (m + 2) + 2) (Int.toNat ((d0 : Int) + mTop.netDelta)), baseGermCache mTop, dag.length + 2, 1, fibNum (m + 2), metaToSummary mTop⟩ := by
    have hopsEq : (analyzeDAGToPieceSLP dag).ops = dag.length := by rw [analyzeDAGToPieceSLP_eq_prefix]; exact hAnS.2.1
    unfold evalHighway5; dsimp only
    cases hm0 : m with
    | zero =>
      subst hm0; rw [show (analyzeDAGToPieceSLP dag).tagAt (fIterGate 0 1) = .isCombStep idTop mTop by rw [analyzeDAGToPieceSLP_eq_prefix, hRootEq]; exact hStepTag]
      have hps1 : slpPrefixSummary (analyzeDAGToPieceSLP dag).slp idTop 1 = metaToSummary mTop := hpsFull
      dsimp only; rw [if_pos (by simp [mTop, hinfo.1, hinfo.2.2.1]; decide), hps1,
        if_pos (by unfold metaToSummary; dsimp only; exact decide_eq_true hSafe), hopsEq]; rfl
    | succ r =>
      subst hm0; rw [show (analyzeDAGToPieceSLP dag).tagAt (fIterGate (r + 1) (r + 2)) = .isCombIter idTop mTop (fibNum (r + 3)) by
        rw [analyzeDAGToPieceSLP_eq_prefix, hRootEq]; exact hIterTag (r + 2) (Nat.le_refl _) (by omega)]
      dsimp only; rw [if_pos (by simp [mTop, hinfo.1, hinfo.2.2.1]), hpsFull,
        if_pos (by unfold metaToSummary; dsimp only; exact decide_eq_true hSafe), hopsEq]; rfl
  have hSound := evalHighway5_sound dag hwf (fIterGate m (m + 1)) (by omega) (.germSlot 2 d0) (by
    rw [combDyadToDyad_germSlot 0 d0]; exact Dyad.lt_trans (by unfold Dyad.Lt Dyad.zero Dyad.ofNat; decide) (germSlotDyad_bounds 0 d0 (by omega)).1)
  rw [combDyadToDyad_germSlot 0 d0] at hSound
  exact ⟨by rw [hEv5], hSound, by rw [hEv5]; exact hW1, by rw [hEv5]; change dag.length + 2 = 6 * m + 14; omega, by rw [hEv5], by rw [hEv5]⟩

-- =============================================================================
-- HEADLINE THEOREM 3: `Highway #5 (PieceSLP) ⊊⁻¹ Highway #4 ⊊⁻¹ Highway #1∩#3`
-- =============================================================================
theorem linear_lt_pow2_of_ge7 : ∀ k, 7 ≤ k → 9 * k + 14 < 2 ^ k := by
  intro k; induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro hm; by_cases h7 : m = 6
    · subst h7; decide
    · have := ih (by omega); rw [Nat.pow_succ]; omega
theorem linear_lt_fib_of_ge11 : ∀ k, 11 ≤ k → 6 * (k - 2) + 14 < fibNum k := by
  intro k; induction k using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h11 : n = 11
    · subst h11; decide
    · by_cases h12 : n = 12
      · subst h12; decide
      · have := ih (n - 1) (by omega) (by omega); have := ih (n - 2) (by omega) (by omega)
        have hf : fibNum n = fibNum (n - 1) + fibNum (n - 2) := by cases n with | zero => omega | succ a => cases a with | zero => omega | succ _ => rfl
        omega

/-- **HEADLINE THEOREM 3 (`theorem_highway5_exponentially_beats_highway4_on_thueMorse_and_fib`)**:
    100% choice-free machine-verified proof of the strict three-tier separation hierarchy
    **`Highway #5 (PieceSLP) ⊊⁻¹ Highway #4 ⊊⁻¹ Highway #1∩#3`** across ALL FOUR concrete
    `O(k)`-gate well-formed Thompson-`F` wire DAG families (`homogCombDAG`, `thueMorseCombDAG`,
    `fibCombDAG`, `signedBflwCombDAG`). -/
theorem theorem_highway5_exponentially_beats_highway4_on_thueMorse_and_fib :
    (∀ k : Nat,
      let dag := homogCombDAG k
      let rH5 := evalHighway5 dag (mbIterGate k k) (.germSlot 2 2)
      let rH4 := evalHighway4 dag (mbIterGate k k) (.germSlot 2 2)
      let rFl := evalFlatDAG dag dag.length emptyCache (mbIterGate k k) (germSlotDyad 0 2)
      DAGWF dag ∧ dag.length = 9 * k + 12 ∧ isSingleComb dag (mbAGate .bPos k k) = true ∧
      Dyad.Eqv (combDyadToDyad rH5.out) ((evalDAG dag (mbIterGate k k)).fwd (germSlotDyad 0 2)) ∧
      maxWidth rH5.cache dag.length = 1 ∧ rH5.ops = 9 * k + 14 ∧
      maxWidth rH4.cache dag.length = 1 ∧ rH4.ops = 4 * k + 4 ∧
      2 ^ k ≤ maxWidth rFl.cache dag.length ∧ 2 ^ k ≤ rFl.ops) ∧
    (∀ k : Nat, 1 ≤ k →
      let dag := thueMorseCombDAG k
      let rH5 := evalHighway5 dag (mbIterGate k k) (.germSlot 2 2)
      let rH4 := evalHighway4 dag (mbIterGate k k) (.germSlot 2 2)
      let rFl := evalFlatDAG dag dag.length emptyCache (mbIterGate k k) (germSlotDyad 0 2)
      DAGWF dag ∧ dag.length = 9 * k + 12 ∧ isSingleComb dag (mbAGate .bPos k k) = false ∧
      (∀ B0, ¬ IsHomogeneousFirstTwoSlots (evalSLPHo (thueMorseSLP k) (2 * k)) B0) ∧
      Dyad.Eqv (combDyadToDyad rH5.out) ((evalDAG dag (mbIterGate k k)).fwd (germSlotDyad 0 2)) ∧
      Dyad.Eqv (combDyadToDyad rH5.out) rFl.out ∧
      maxWidth rH5.cache dag.length = 1 ∧ rH5.ops = 9 * k + 14 ∧
      2 ^ k ≤ maxWidth rH4.cache dag.length ∧ 2 ^ k ≤ rH4.ops ∧
      2 ^ k ≤ maxWidth rFl.cache dag.length ∧ 2 ^ k ≤ rFl.ops ∧
      (7 ≤ k → rH5.ops < rH4.ops ∧ rH5.ops < rFl.ops)) ∧
    (∀ k : Nat, 3 ≤ k →
      let dag := fibCombDAG k
      let rH5 := evalHighway5 dag (fibCombRoot k) (.germSlot 2 2)
      let rH4 := evalHighway4 dag (fibCombRoot k) (.germSlot 2 2)
      let rFl := evalFlatDAG dag dag.length emptyCache (fibCombRoot k) (germSlotDyad 0 2)
      DAGWF dag ∧ dag.length = 6 * (k - 2) + 12 ∧ isSingleComb dag (fCombGate (k - 2) (k - 1)) = false ∧
      (∀ B0, ¬ IsHomogeneousFirstTwoSlots (evalSLPHo (fibSLP k) (k - 1)) B0) ∧
      Dyad.Eqv (combDyadToDyad rH5.out) ((evalDAG dag (fibCombRoot k)).fwd (germSlotDyad 0 2)) ∧
      Dyad.Eqv (combDyadToDyad rH5.out) rFl.out ∧
      maxWidth rH5.cache dag.length = 1 ∧ rH5.ops = 6 * (k - 2) + 14 ∧
      fibNum k ≤ maxWidth rH4.cache dag.length ∧ fibNum k ≤ rH4.ops ∧
      fibNum k ≤ maxWidth rFl.cache dag.length ∧ fibNum k ≤ rFl.ops ∧
      (11 ≤ k → rH5.ops < rH4.ops ∧ rH5.ops < rFl.ops)) ∧
    (∀ k : Nat, 1 ≤ k →
      let dag := signedBflwCombDAG k
      let rH5 := evalHighway5 dag (mbIterGate k k) (.germSlot 2 3)
      let rH4 := evalHighway4 dag (mbIterGate k k) (.germSlot 2 3)
      let rFl := evalFlatDAG dag dag.length emptyCache (mbIterGate k k) (germSlotDyad 0 3)
      DAGWF dag ∧ dag.length = 9 * k + 12 ∧ isSingleComb dag (mbAGate .bPos k k) = false ∧
      (∀ B0, ¬ IsHomogeneousFirstTwoSlots (evalSLPHo (signedBflwSLP k) (2 * k)) B0) ∧
      rH5.out = .germSlot (2 * 2 ^ k + 2) 3 ∧
      Dyad.Eqv (combDyadToDyad rH5.out) ((evalDAG dag (mbIterGate k k)).fwd (germSlotDyad 0 3)) ∧
      Dyad.Eqv (combDyadToDyad rH5.out) rFl.out ∧
      maxWidth rH5.cache dag.length = 1 ∧ rH5.ops = 9 * k + 14 ∧
      2 ^ k ≤ maxWidth rH4.cache dag.length ∧ 2 ^ k ≤ rH4.ops ∧
      2 ^ k ≤ maxWidth rFl.cache dag.length ∧ 2 ^ k ≤ rFl.ops ∧
      (7 ≤ k → rH5.ops < rH4.ops ∧ rH5.ops < rFl.ops)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; dsimp only [homogCombDAG]
    have hwf := mutualBinaryCombDAG_wf .bPos .bPos k; have hlen := mutualBinaryCombDAG_length .bPos .bPos k
    have hmin0 : (slpGateMeta (mutualBinarySLPAux .bPos .bPos k) (2 * k)).minPref = 0 := by
      have hBoth : (slpGateMeta (mutualBinarySLPAux .bPos .bPos k) (2 * k)).minPref = 0 ∧
                   (slpGateMeta (mutualBinarySLPAux .bPos .bPos k) (2 * k + 1)).minPref = 0 ∧
                   (0 : Int) ≤ (slpGateMeta (mutualBinarySLPAux .bPos .bPos k) (2 * k)).netDelta ∧
                   (0 : Int) ≤ (slpGateMeta (mutualBinarySLPAux .bPos .bPos k) (2 * k + 1)).netDelta := by
        clear hwf hlen; induction k with
        | zero => decide
        | succ m ih =>
          have hA : slpGateMeta (mutualBinarySLPAux .bPos .bPos (m + 1)) (2 * (m + 1)) =
              combineMeta (slpGateMeta (mutualBinarySLPAux .bPos .bPos m) (2 * m)) (slpGateMeta (mutualBinarySLPAux .bPos .bPos m) (2 * m + 1))
                (2 * (slpGateMeta (mutualBinarySLPAux .bPos .bPos m) (2 * m)).count) := by unfold slpGateMeta; rw [mutualBinarySLPAux_topA]; rfl
          have hB : slpGateMeta (mutualBinarySLPAux .bPos .bPos (m + 1)) (2 * (m + 1) + 1) =
              combineMeta (slpGateMeta (mutualBinarySLPAux .bPos .bPos m) (2 * m + 1)) (slpGateMeta (mutualBinarySLPAux .bPos .bPos m) (2 * m))
                (2 * (slpGateMeta (mutualBinarySLPAux .bPos .bPos m) (2 * m)).count) := by unfold slpGateMeta; rw [mutualBinarySLPAux_topB]; rfl
          rw [hA, hB]; dsimp only [combineMeta]
          exact ⟨by rw [ih.1, ih.2.1]; unfold intMin; rw [if_pos (by omega)], by rw [ih.1, ih.2.1]; unfold intMin; rw [if_pos (by omega)], by omega, by omega⟩
      exact hBoth.1
    have h5 := evalHighway5_mutualBinary_spec .bPos .bPos k 2 (by rw [hmin0]; omega)
    have hFl := flatDAG_mutualBinary_exp_lower .bPos .bPos k 2 (by rw [hmin0]; omega)
    have hsc := isSingleComb_homog_true k k (mutualBinaryCombDAG .bPos .bPos k).length (Nat.le_refl k) (by rw [hlen]; omega)
    have hpow := detectPow2Step_mutualBinary .bPos .bPos k k (mutualBinaryCombDAG .bPos .bPos k).length (Nat.le_refl k) (by rw [hlen]; omega)
    have hH4 : evalHighway4 (mutualBinaryCombDAG .bPos .bPos k) (mbIterGate k k) (.germSlot 2 2) =
        ⟨.germSlot (2 * 2 ^ k + 2) (2 + 2 ^ k), insertAt emptyCache 4 pieceGermPos, 4 * k + 4, true⟩ := by
      unfold evalHighway4; rw [hpow]; dsimp only; rw [mbDAG_getD_step .bPos .bPos k]; dsimp only
      dsimp only [homogCombDAG] at hsc; rw [hsc]; dsimp only; rw [if_pos (by simp), show k + 3 * k + 4 = 4 * k + 4 by omega]
    have hWH4 : maxWidth (insertAt emptyCache 4 pieceGermPos) (mutualBinaryCombDAG .bPos .bPos k).length = 1 := by
      have h1 := maxWidth_le_of_all_le (insertAt emptyCache 4 pieceGermPos) 1 (mutualBinaryCombDAG .bPos .bPos k).length
        (fun v _ => by unfold insertAt emptyCache; by_cases hv : v = 4 <;> simp [hv])
      have h2 := width_le_maxWidth (insertAt emptyCache 4 pieceGermPos) (mutualBinaryCombDAG .bPos .bPos k).length 4 (by rw [hlen]; omega)
      change 1 ≤ _ at h2; omega
    dsimp only [homogCombDAG] at hsc
    exact ⟨hwf, hlen, by unfold isSingleComb; rw [hsc]; rfl, h5.2.1, h5.2.2.1, h5.2.2.2.1, by rw [hH4]; exact hWH4, by rw [hH4], hFl.2.2.1, hFl.2.2.2.1⟩
  · intro k hk; dsimp only [thueMorseCombDAG]
    have hmb := mutualBinarySLPAux_wf_and_meta .bPos .bPos2 k; have htm := thueMorseSLP_counts k hk; dsimp only [thueMorseSLP] at htm
    have hSafe : (2 : Int) ≤ (2 : Int) + (slpGateMeta (mutualBinarySLPAux .bPos .bPos2 k) (2 * k)).minPref := by rw [htm.2.2.2.2.1]; omega
    have h5 := evalHighway5_mutualBinary_spec .bPos .bPos2 k 2 hSafe; have hFl := flatDAG_mutualBinary_exp_lower .bPos .bPos2 k 2 hSafe
    have h4 := highway4_fails_heterogeneous_binary .bPos .bPos2 (by decide) k hk
    have h4x := h4.2.2 (.germSlot 2 2); rw [combDyadToDyad_germSlot 0 2] at h4x
    have hNoHom : ∀ B0, ¬ IsHomogeneousFirstTwoSlots (evalSLPHo (thueMorseSLP k) (2 * k)) B0 :=
      packedSLP_not_homogeneous_of_diff_slots01 (thueMorseSLP k) hmb.1 (2 * k)
        (by unfold thueMorseSLP; rw [mutualBinarySLPAux_size]; omega) hmb.2.2.2.2.2.1
        (by dsimp only [thueMorseSLP]; rw [hmb.2.1]; cases k with | zero => omega | succ m => rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega)
        (by have hsl := mutualBinarySLP_slots01 .bPos .bPos2 k hk; dsimp only [thueMorseSLP]; rw [hsl.1, hsl.2]; decide)
    exact ⟨mutualBinaryCombDAG_wf .bPos .bPos2 k, mutualBinaryCombDAG_length .bPos .bPos2 k, h4.2.1, hNoHom, h5.2.1,
      by rw [h5.1, combDyadToDyad_germSlot (2 ^ k) _]; exact Dyad.eqv_symm hFl.1, h5.2.2.1, h5.2.2.2.1,
      by rw [h4x.2.1]; exact hFl.2.2.1, by rw [h4x.2.2]; exact hFl.2.2.2.1, hFl.2.2.1, hFl.2.2.2.1,
      fun hk7 => have hlt := linear_lt_pow2_of_ge7 k hk7; ⟨by rw [h5.2.2.2.1, h4x.2.2]; exact Nat.lt_of_lt_of_le hlt hFl.2.2.2.1, by rw [h5.2.2.2.1]; exact Nat.lt_of_lt_of_le hlt hFl.2.2.2.1⟩⟩
  · intro k hk; dsimp only [fibCombDAG, fibCombRoot]; let m := k - 2
    have hm1 : 1 ≤ m := by omega
    have hk1 : k - 1 = m + 1 := by omega
    have hm2 : m + 2 = k := by omega
    rw [hk1]
    have hfm := fibSLPAux_wf_and_meta m; have hinfo := hfm.2 (m + 1) (Nat.lt_succ_self _)
    have h5 := evalHighway5_fib_spec m 2 (by decide); have hFl := flatDAG_fib_exp_lower m 2 (by decide)
    have h4 := highway4_fails_fib m hm1; have h4x := h4.2.2 (.germSlot 2 2); rw [combDyadToDyad_germSlot 0 2] at h4x
    have hNoHom : ∀ B0, ¬ IsHomogeneousFirstTwoSlots (evalSLPHo (fibSLP k) (m + 1)) B0 :=
      packedSLP_not_homogeneous_of_diff_slots01 (fibSLP k) hfm.1 (m + 1)
        (by unfold fibSLP; rw [fibSLPAux_size]; exact Nat.lt_succ_self _) hinfo.2.2.1
        (by dsimp only [fibSLP]; rw [hinfo.1]; cases hm : m with
          | zero => exact absurd hm (Nat.ne_of_gt hm1)
          | succ r => cases r with | zero => decide | succ r' => have hpa := fibNum_pos (r' + 3) (Nat.succ_le_succ (Nat.zero_le _)); have hpb := fibNum_pos (r' + 2) (Nat.succ_le_succ (Nat.zero_le _)); exact Nat.add_le_add hpa hpb)
        (by have hsl := fibSLP_slots01 m hm1; dsimp only [fibSLP]; rw [hsl.1, hsl.2]; decide)
    have hPar : Dyad.Eqv (combDyadToDyad (evalHighway5 (fibCombDAGAux m) (fIterGate m (m + 1)) (.germSlot 2 2)).out)
                         (evalFlatDAG (fibCombDAGAux m) (fibCombDAGAux m).length emptyCache (fIterGate m (m + 1)) (germSlotDyad 0 2)).out := by
      rw [h5.1, combDyadToDyad_germSlot (fibNum (m + 2)) _]; exact Dyad.eqv_symm hFl.1
    rw [hm2] at hFl
    exact ⟨fibCombDAGAux_wf m, fibCombDAGAux_length m, h4.2.1, hNoHom, h5.2.1, hPar, h5.2.2.1, h5.2.2.2.1,
      by rw [h4x.2.1]; exact hFl.2.2.1, by rw [h4x.2.2]; exact hFl.2.2.2.1, hFl.2.2.1, hFl.2.2.2.1,
      fun hk11 => have hlt := linear_lt_fib_of_ge11 k hk11; ⟨by rw [h5.2.2.2.1, h4x.2.2]; exact Nat.lt_of_lt_of_le hlt hFl.2.2.2.1, by rw [h5.2.2.2.1]; exact Nat.lt_of_lt_of_le hlt hFl.2.2.2.1⟩⟩
  · intro k hk; dsimp only [signedBflwCombDAG]
    have hmb := mutualBinarySLPAux_wf_and_meta .bPos .bInv k; have hbal := signedBflwSLP_balanced k hk; dsimp only [signedBflwSLP] at hbal
    have hSafe : (2 : Int) ≤ (3 : Int) + (slpGateMeta (mutualBinarySLPAux .bPos .bInv k) (2 * k)).minPref := by have := hbal.2.2.2.2.1; omega
    have h5 := evalHighway5_mutualBinary_spec .bPos .bInv k 3 hSafe; have hFl := flatDAG_mutualBinary_exp_lower .bPos .bInv k 3 hSafe
    have h4 := highway4_fails_heterogeneous_binary .bPos .bInv (by decide) k hk
    have h4x := h4.2.2 (.germSlot 2 3); rw [combDyadToDyad_germSlot 0 3] at h4x
    have hNoHom : ∀ B0, ¬ IsHomogeneousFirstTwoSlots (evalSLPHo (signedBflwSLP k) (2 * k)) B0 :=
      packedSLP_not_homogeneous_of_diff_slots01 (signedBflwSLP k) hmb.1 (2 * k)
        (by unfold signedBflwSLP; rw [mutualBinarySLPAux_size]; omega) hmb.2.2.2.2.2.1
        (by dsimp only [signedBflwSLP]; rw [hmb.2.1]; cases k with | zero => omega | succ m => rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega)
        (by have hsl := mutualBinarySLP_slots01 .bPos .bInv k hk; dsimp only [signedBflwSLP]; rw [hsl.1, hsl.2]; decide)
    exact ⟨mutualBinaryCombDAG_wf .bPos .bInv k, mutualBinaryCombDAG_length .bPos .bInv k, h4.2.1, hNoHom,
      by rw [h5.1, hbal.2.2.2.1]; rfl, h5.2.1, by rw [h5.1, combDyadToDyad_germSlot (2 ^ k) _]; exact Dyad.eqv_symm hFl.1,
      h5.2.2.1, h5.2.2.2.1, by rw [h4x.2.1]; exact hFl.2.2.1, by rw [h4x.2.2]; exact hFl.2.2.2.1, hFl.2.2.1, hFl.2.2.2.1,
      fun hk7 => have hlt := linear_lt_pow2_of_ge7 k hk7; ⟨by rw [h5.2.2.2.1, h4x.2.2]; exact Nat.lt_of_lt_of_le hlt hFl.2.2.2.1, by rw [h5.2.2.2.1]; exact Nat.lt_of_lt_of_le hlt hFl.2.2.2.1⟩⟩

-- =============================================================================
-- SECTION 5: 8 PURE-KERNEL `∅`-POSTULATE `by decide +kernel` WITNESSES &
--            GRAND MASTER CAPSTONE (`track69b5_highway5_pieceslp_multi_nt_master`)
-- =============================================================================

/-- Pure-kernel (`∅` postulates) checker 1: Exact parity `Highway #5 == Highway #4 == Flat` on `thueMorseCombDAG k` (`k = 0..2`). -/
def checkParityThueMorse : Bool :=
  let chk (k : Nat) : Bool :=
    let dag := thueMorseCombDAG k
    let r5 := evalHighway5 dag (mbIterGate k k) (.germSlot 2 2)
    let r4 := evalHighway4 dag (mbIterGate k k) (.germSlot 2 2)
    let rF := evalFlatDAG dag dag.length emptyCache (mbIterGate k k) (germSlotDyad 0 2)
    let rP := evalPieceSLP (thueMorseSLP k) (2 * k + 1) (2 * k) (germSlotDyad 0 2)
    Dyad.eqvb (combDyadToDyad r5.out) rF.out && Dyad.eqvb (combDyadToDyad r4.out) rF.out &&
    (maxWidth r5.cache dag.length == 1) && (r5.ops == 9 * k + 14) && (2 ^ k ≤ maxWidth rF.cache dag.length) &&
    (k == 0 || (isSingleComb dag (mbAGate .bPos k k) == false && r4.usedCombJump == false)) &&
    (rP.ops ≤ k + 1) && (rP.children ≤ k)
  chk 0 && chk 1 && chk 2

/-- Pure-kernel (`∅` postulates) checker 2: Exact parity `Highway #5 == Highway #4 == Flat` on `fibCombDAG k` (`k = 3..5`). -/
def checkParityFib : Bool :=
  let chk (k : Nat) : Bool :=
    let dag := fibCombDAG k
    let r5 := evalHighway5 dag (fibCombRoot k) (.germSlot 2 2)
    let r4 := evalHighway4 dag (fibCombRoot k) (.germSlot 2 2)
    let rF := evalFlatDAG dag dag.length emptyCache (fibCombRoot k) (germSlotDyad 0 2)
    let rP := evalPieceSLP (fibSLP k) k (k - 1) (germSlotDyad 1 2)
    Dyad.eqvb (combDyadToDyad r5.out) rF.out && Dyad.eqvb (combDyadToDyad r4.out) rF.out &&
    (maxWidth r5.cache dag.length == 1) && (r5.ops == 6 * (k - 2) + 14) && (fibNum k ≤ maxWidth rF.cache dag.length) &&
    (isSingleComb dag (fCombGate (k - 2) (k - 1)) == false) && (r4.usedCombJump == false) && (rP.ops ≤ k)
  chk 3 && chk 4 && chk 5

/-- Pure-kernel (`∅` postulates) checker 3: Exact parity & balanced cancellation on `signedBflwCombDAG k` (`k = 0..2`, `d0 = 3`). -/
def checkParitySignedBflw : Bool :=
  let chk (k : Nat) : Bool :=
    let dag := signedBflwCombDAG k
    let r5 := evalHighway5 dag (mbIterGate k k) (.germSlot 2 3)
    let r4 := evalHighway4 dag (mbIterGate k k) (.germSlot 2 3)
    let rF := evalFlatDAG dag dag.length emptyCache (mbIterGate k k) (germSlotDyad 0 3)
    Dyad.eqvb (combDyadToDyad r5.out) rF.out && Dyad.eqvb (combDyadToDyad r4.out) rF.out &&
    (maxWidth r5.cache dag.length == 1) && (r5.ops == 9 * k + 14) && (2 ^ k ≤ maxWidth rF.cache dag.length) &&
    (k == 0 || (r5.out == .germSlot (2 * 2 ^ k + 2) 3 && isSingleComb dag (mbAGate .bPos k k) == false))
  chk 0 && chk 1 && chk 2

/-- Pure-kernel (`∅` postulates) checker 4: Exact parity on `homogCombDAG k` (`k = 0..2`, `H4 vs H5 vs Flat`). -/
def checkParityHomogH4VsH5VsFlat : Bool :=
  let chk (k : Nat) : Bool :=
    let dag := homogCombDAG k
    let r5 := evalHighway5 dag (mbIterGate k k) (.germSlot 2 2)
    let r4 := evalHighway4 dag (mbIterGate k k) (.germSlot 2 2)
    let rF := evalFlatDAG dag dag.length emptyCache (mbIterGate k k) (germSlotDyad 0 2)
    Dyad.eqvb (combDyadToDyad r5.out) rF.out && Dyad.eqvb (combDyadToDyad r4.out) rF.out &&
    (isSingleComb dag (mbAGate .bPos k k) == true) && (r4.usedCombJump == true) &&
    (maxWidth r4.cache dag.length == 1) && (maxWidth r5.cache dag.length == 1) && (2 ^ k ≤ maxWidth rF.cache dag.length)
  chk 0 && chk 1 && chk 2

/-- Pure-kernel (`∅` postulates) checker 5: **`ThueMorseCombDAG(30)` (`1,073,741,824` bumps — 1.07B BUMPS, `284` ops, `W_h5 = 1`)**. -/
def checkThueMorseK30Billion : Bool :=
  let dag := thueMorseCombDAG 30
  let r5 := evalHighway5 dag (mbIterGate 30 30) (.germSlot 2 2)
  (dag.length == 282) && (isSingleComb dag (mbAGate .bPos 30 30) == false) &&
  (r5.out == .germSlot 2147483650 1610612738) && (maxWidth r5.cache dag.length == 1) &&
  (r5.ops == 284) && (r5.orbitJumps == 1) && (r5.stepsSkipped == 1073741824) &&
  (r5.summary.nPos == 536870912) && (r5.summary.nPos2 == 536870912) && (r5.summary.netDelta == 1610612736)

/-- Pure-kernel (`∅` postulates) checker 6: **`FibCombDAG(45)` (`1,134,903,170` aperiodic bumps — 1.13B BUMPS, `272` ops, `W_h5 = 1`)**. -/
def checkFibK45Billion : Bool :=
  let dag := fibCombDAG 45
  let r5 := evalHighway5 dag (fibCombRoot 45) (.germSlot 2 2)
  (dag.length == 270) && (isSingleComb dag (fCombGate 43 44) == false) &&
  (r5.out == .germSlot 2269806342 1836311905) && (maxWidth r5.cache dag.length == 1) &&
  (r5.ops == 272) && (r5.orbitJumps == 1) && (r5.stepsSkipped == 1134903170) &&
  (r5.summary.nPos == 433494437) && (r5.summary.nPos2 == 701408733) && (r5.summary.netDelta == 1836311903)

/-- Pure-kernel (`∅` postulates) checker 7: **`SignedBflwCombDAG(30)` (`1,073,741,824` signed bumps canceling to `netDelta = 0`, `284` ops, `W_h5 = 1`)**. -/
def checkSignedBflwK30Billion : Bool :=
  let dag := signedBflwCombDAG 30
  let r5 := evalHighway5 dag (mbIterGate 30 30) (.germSlot 2 3)
  (dag.length == 282) && (isSingleComb dag (mbAGate .bPos 30 30) == false) &&
  (r5.out == .germSlot 2147483650 3) && (maxWidth r5.cache dag.length == 1) &&
  (r5.ops == 284) && (r5.orbitJumps == 1) && (r5.stepsSkipped == 1073741824) &&
  (r5.summary.nPos == 536870912) && (r5.summary.nInv == 536870912) &&
  (r5.summary.netDelta == 0) && (r5.summary.minPref == -1)

/-- Pure-kernel (`∅` postulates) checker 8: `10^9`-scale arbitrary midpoint prefix summaries & single-point disjoint routing. -/
def checkBillionMidpointPrefixAndRouting : Bool :=
  let tmSlp := thueMorseSLP 30; let pTM := slpPrefixSummary tmSlp 60 700000000; let rTM := evalPieceSLP tmSlp 61 60 ⟨2 * 700000000 * 4 + 11, 2⟩
  let fSlp := fibSLP 45; let pFib := slpPrefixSummary fSlp 44 777777777; let rFib := evalPieceSLP fSlp 45 44 ⟨2 * 777777777 * 4 + 11, 2⟩
  let sSlp := signedBflwSLP 30; let pSig := slpPrefixSummary sSlp 60 700000001; let rSig := evalPieceSLP sSlp 61 60 ⟨2 * 700000001 * 8 + 23, 3⟩
  (pTM.nPos + pTM.nPos2 == 700000000) && (pTM.ops ≤ 31) && (rTM.children ≤ 30) && (rTM.ops ≤ 31) &&
  (pFib.nPos + pFib.nPos2 == 777777777) && (pFib.ops ≤ 44) && (rFib.children ≤ 43) && (rFib.ops ≤ 44) &&
  (pSig.nPos + pSig.nInv == 700000001) && (pSig.ops ≤ 31) && (-1 ≤ pSig.minPref) && (rSig.children ≤ 30) && (rSig.ops ≤ 31)

/-- Pure-kernel (`∅` postulates) witness 1: Thue–Morse exact parity (`k = 0, 1, 2`)! -/
theorem witness_1_parity_thueMorse_k0_to_k2 : checkParityThueMorse = true := by decide +kernel
/-- Pure-kernel (`∅` postulates) witness 2: Fibonacci exact parity (`k = 3, 4, 5`)! -/
theorem witness_2_parity_fib_k3_to_k5 : checkParityFib = true := by decide +kernel
/-- Pure-kernel (`∅` postulates) witness 3: Signed BFLW exact parity & cancellation (`k = 0, 1, 2`)! -/
theorem witness_3_parity_signedBflw_k0_to_k2 : checkParitySignedBflw = true := by decide +kernel
/-- Pure-kernel (`∅` postulates) witness 4: Homogeneous comb `H4 vs H5 vs Flat` parity (`k = 0, 1, 2`)! -/
theorem witness_4_parity_homog_h4_vs_h5_vs_flat : checkParityHomogH4VsH5VsFlat = true := by decide +kernel
/-- Pure-kernel (`∅` postulates) witness 5: `ThueMorseCombDAG(30)` (`1.07B` bumps, `284` ops, `W_h5 = 1`)! -/
theorem witness_5_thueMorseCombDAG_k30_1billion_bumps : checkThueMorseK30Billion = true := by decide +kernel
/-- Pure-kernel (`∅` postulates) witness 6: `FibCombDAG(45)` (`1.13B` bumps, `272` ops, `W_h5 = 1`)! -/
theorem witness_6_fibCombDAG_k45_1point13billion_bumps : checkFibK45Billion = true := by decide +kernel
/-- Pure-kernel (`∅` postulates) witness 7: `SignedBflwCombDAG(30)` (`1.07B` signed bumps canceling to `netDelta = 0`)! -/
theorem witness_7_signedBflwCombDAG_k30_1billion_cancellation : checkSignedBflwK30Billion = true := by decide +kernel
/-- Pure-kernel (`∅` postulates) witness 8: `10^9`-scale midpoint prefix orbit & disjoint routing! -/
theorem witness_8_billion_midpoint_prefix_and_routing : checkBillionMidpointPrefixAndRouting = true := by decide +kernel

/-- **TRACK 69B5 GRAND MASTER CAPSTONE (`track69b5_highway5_pieceslp_multi_nt_master` — 100% Choice-Free)**:
    Unites ALL THREE Headline Theorems AND ALL 8 `∅`-Postulate Pure-Kernel Witnesses into one
    machine-verified theorem establishing **`Highway #5 (PieceSLP) ⊊⁻¹ Highway #4 ⊊⁻¹ Highway #1∩#3`**! -/
theorem track69b5_highway5_pieceslp_multi_nt_master :
    -- (1) Headline Theorem 1: Single-path `O(height)` disjoint routing exactness for ALL well-formed `PieceSLP`s
    (∀ (slp : Array PieceSLPGate), PieceSLPWF slp → ∀ g, g < slp.size → ∀ x : Dyad,
      let res := evalPieceSLP slp (g + 1) g x
      let m := slpGateMeta slp g
      Dyad.Eqv res.out ((evalSLPHo slp g).fwd x) ∧ res.children ≤ m.height ∧ res.ops ≤ m.height + 1) ∧
    -- (2) Headline Theorem 2: Exact `O(k)` compressed orbit jumping + 2×2 affine cancellation on `SignedBflw`, `ThueMorse`, & `Fib`
    ((∀ k : Nat, 1 ≤ k →
        let slp := signedBflwSLP k; let mS := slpGateMeta slp (2 * k)
        let Fstep := DyadHomeo.comp (evalSLPHo slp (2 * k)) (DyadHomeo.iterPow DyadHomeo.genx 2)
        mS.nPos = 2 ^ (k - 1) ∧ mS.nInv = 2 ^ (k - 1) ∧ mS.netDelta = 0 ∧
        GermMat2.Eqv (GermMat2.ofDelta mS.netDelta) GermMat2.id ∧
        ∀ d0 : Nat, 3 ≤ d0 → Dyad.Eqv ((DyadHomeo.iterPow Fstep (2 ^ k)).fwd (germSlotDyad 0 d0)) (germSlotDyad (2 ^ k) d0)) ∧
     (∀ k : Nat, 1 ≤ k →
        let mA := slpGateMeta (thueMorseSLP k) (2 * k)
        mA.nPos = 2 ^ (k - 1) ∧ mA.nPos2 = 2 ^ (k - 1) ∧ mA.netDelta = 3 * (2 ^ (k - 1) : Int)) ∧
     (∀ k : Nat, 3 ≤ k →
        let mF := slpGateMeta (fibSLP k) (k - 1)
        mF.count = fibNum k ∧ mF.nPos = fibNum (k - 2) ∧ mF.nPos2 = fibNum (k - 1) ∧
        mF.netDelta = (fibNum (k + 1) : Int))) ∧
    -- (3) Headline Theorem 3: Strict Three-Tier Exponential Separation `Highway #5 ⊊⁻¹ Highway #4 ⊊⁻¹ Highway #1∩#3`
    ((∀ k : Nat,
        let dag := homogCombDAG k
        let r5 := evalHighway5 dag (mbIterGate k k) (.germSlot 2 2)
        let r4 := evalHighway4 dag (mbIterGate k k) (.germSlot 2 2)
        let rF := evalFlatDAG dag dag.length emptyCache (mbIterGate k k) (germSlotDyad 0 2)
        isSingleComb dag (mbAGate .bPos k k) = true ∧ maxWidth r5.cache dag.length = 1 ∧
        maxWidth r4.cache dag.length = 1 ∧ 2 ^ k ≤ maxWidth rF.cache dag.length) ∧
     (∀ k : Nat, 1 ≤ k →
        let dag := thueMorseCombDAG k
        let r5 := evalHighway5 dag (mbIterGate k k) (.germSlot 2 2)
        let r4 := evalHighway4 dag (mbIterGate k k) (.germSlot 2 2)
        isSingleComb dag (mbAGate .bPos k k) = false ∧ maxWidth r5.cache dag.length = 1 ∧
        r5.ops = 9 * k + 14 ∧ 2 ^ k ≤ maxWidth r4.cache dag.length ∧ (7 ≤ k → r5.ops < r4.ops)) ∧
     (∀ k : Nat, 3 ≤ k →
        let dag := fibCombDAG k
        let r5 := evalHighway5 dag (fibCombRoot k) (.germSlot 2 2)
        let r4 := evalHighway4 dag (fibCombRoot k) (.germSlot 2 2)
        isSingleComb dag (fCombGate (k - 2) (k - 1)) = false ∧ maxWidth r5.cache dag.length = 1 ∧
        r5.ops = 6 * (k - 2) + 14 ∧ fibNum k ≤ maxWidth r4.cache dag.length ∧ (11 ≤ k → r5.ops < r4.ops)) ∧
     (∀ k : Nat, 1 ≤ k →
        let dag := signedBflwCombDAG k
        let r5 := evalHighway5 dag (mbIterGate k k) (.germSlot 2 3)
        let r4 := evalHighway4 dag (mbIterGate k k) (.germSlot 2 3)
        isSingleComb dag (mbAGate .bPos k k) = false ∧ r5.out = .germSlot (2 * 2 ^ k + 2) 3 ∧
        maxWidth r5.cache dag.length = 1 ∧ r5.ops = 9 * k + 14 ∧
        2 ^ k ≤ maxWidth r4.cache dag.length ∧ (7 ≤ k → r5.ops < r4.ops))) ∧
    -- (4) All 8 Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses
    (checkParityThueMorse = true ∧ checkParityFib = true ∧ checkParitySignedBflw = true ∧
     checkParityHomogH4VsH5VsFlat = true ∧ checkThueMorseK30Billion = true ∧
     checkFibK45Billion = true ∧ checkSignedBflwK30Billion = true ∧
     checkBillionMidpointPrefixAndRouting = true) := by
  have hT2 := theorem_pieceSLP_signed_and_tm_orbit_jump_exact
  have hT3 := theorem_highway5_exponentially_beats_highway4_on_thueMorse_and_fib
  refine ⟨fun slp hwf g hg x => let h := theorem_pieceSLP_disjoint_routing_exact_and_O_depth slp hwf g hg x; ⟨h.1, h.2.1, h.2.2.1⟩,
          ⟨fun k hk => let h := hT2.2.2.1 k hk; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩,
           fun k hk => let h := hT2.2.2.2.1 k hk; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
           fun k hk => let h := hT2.2.2.2.2 k hk; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩,
          ⟨fun k => let h := hT3.1 k; ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩,
           fun k hk => let h := hT3.2.1 k hk; ⟨h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, fun hk7 => (h.2.2.2.2.2.2.2.2.2.2.2.2 hk7).1⟩,
           fun k hk => let h := hT3.2.2.1 k hk; ⟨h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, fun hk11 => (h.2.2.2.2.2.2.2.2.2.2.2.2 hk11).1⟩,
           fun k hk => let h := hT3.2.2.2 k hk; ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, fun hk7 => (h.2.2.2.2.2.2.2.2.2.2.2.2.2 hk7).1⟩⟩,
          ⟨witness_1_parity_thueMorse_k0_to_k2, witness_2_parity_fib_k3_to_k5,
           witness_3_parity_signedBflw_k0_to_k2, witness_4_parity_homog_h4_vs_h5_vs_flat,
           witness_5_thueMorseCombDAG_k30_1billion_bumps, witness_6_fibCombDAG_k45_1point13billion_bumps,
           witness_7_signedBflwCombDAG_k30_1billion_cancellation, witness_8_billion_midpoint_prefix_and_routing⟩⟩

end S8S10.PieceSLPMultiNonterminalSolver
