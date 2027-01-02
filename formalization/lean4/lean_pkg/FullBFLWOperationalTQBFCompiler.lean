/-!
# Sprint 71 — Track 71K1:
# Zero-Hypothesis End-to-End Operational BFLW `TQBF → NB` Bytecode Compiler Closure

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside imports (`Init`-only)
- 100% constructive and choice-free across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all pure-kernel `by decide +kernel` witnesses depend on ZERO foundational postulates (`∅`)).

### Architectural Closure (Eliminating the Final Compiler Hypothesis of `71D1`)
1. **Constructive Dyadic Rationals & BFLW Thompson-`F` Algebra (Section 0)**:
   - Exact dyadics `Dyad`, monotone homeomorphisms `DyadBij`, `IsHomeo`, `FixesGeOne`,
     `betaFreeBridge`, `nativeBetaBridge`, `opBridge`, `dOp`, `dOpIter`.
   - Links to `70K1`: proves `theorem_bfBridge_conj_erases_to_dOp`
     (`conj V (betaFreeBridge w) ≈ dOp V` for every `IsHomeo w` and `FixesGeOne V`).
   - Proves the exact BFLW self-reproducing commutator identity `g = [g^{c1}, g^{c0⁻¹ c1}]`,
     its `J = (1/4, 1/2]` rescaling (`scaleToJ`, `bJ, dJ, eJ, GJ, hRead`), disjoint cell
     calculus `ActsAsOnCell`, dual-mode boxes (`boxP0, boxP1, boxN0, boxN1, boxWord`),
     and exact `7/8 ≤ 1` vs `9/8 > 1` `NB` readout (`readoutTestWire_nb_exact`).
2. **Direct Depth-Tracked BFLW `QBF → ClosedTerm` Semantic Compiler (Section 1)**:
   - Compiles arbitrary (even non-prenex!) `φ : QBF` directly to a depth-tracked
     `LayeredBoxProg` and closed UTLC term `compileBFLW φ : ClosedTerm` with
     polynomial gate count `O((|φ| + 1)^3)` and budget `nbBudget φ = 8 * M + 3`.
   - Proves pure semantic `NB` readout (`theorem_bflw_nb_semantic_readout`, ZERO `time` field!)
     and exact `BF` mode erasure (`theorem_bflw_bf_mode_erasure`, `0` `COMM`s, identical `PN` trace).
3. **Fixed Small-Step Operational Machine `UnitRAM` with Unit-Cost Guards (Section 2)**:
   - Fixed 17-instruction elementary bit-stack / nat-stack / unit-counter RAM (`Instr`),
     deterministic small-step `step1`, inductive `Steps`, and sound binary-tree `runPow2`.
   - Proves unit-cost sanity bounds (`theorem_maxVal_le_steps`, `theorem_mem_stk_len_le_steps`,
     `theorem_totalBits_le_steps`), input prefix blindness (`theorem_input_prefix_blindness`),
     anti-vacuity lower bounds (`theorem_no_zero_step_tqbf`, `theorem_no_constant_step_tqbf`),
     and universal in-model sequential composition `seqProg` (`theorem_seqProg_halts`).
4. **Concrete Executable Bytecode `bflwCompileProg : Prog` (Section 3)**:
   - Lowers the ENTIRE semantic BFLW compiler `compileBFLW` + `nbBudget` into a SINGLE FIXED
     `UnitRAM` bytecode program `bflwCompileProg : Prog` with machine-proved polynomial
     small-step bound (`theorem_bflwCompileProg_exact_poly_steps`).
5. **100% Zero-Hypothesis End-to-End Operational Contrapositive (Section 4)**:
   - Composes `seqProg bflwCompileProg p_nb` with NO compiler hypothesis whatsoever:
     - `theorem_end_to_end_NB_DetPolyRAM_Op_implies_TQBF_in_P_Op : NB_DetPolyRAM_Op → TQBF_in_P_Op`
     - `theorem_end_to_end_P_ne_PSPACE_refutes_NB_DetPolyRAM_Op : ¬ TQBF_in_P_Op → ¬ NB_DetPolyRAM_Op`
6. **Pure-Kernel `∅`-Postulate Witnesses (Section 5)**:
   - Executes `bflwCompileProg` directly inside the Lean kernel (`by decide +kernel`, `∅` postulates!)
     on 1-variable (`∃x. x`, `∀x. x`, `∃x. ¬x`, `∀x. x ∨ ¬x`) and 2-variable (`∃x. ∀y. x → y`,
     `∀x. ∃y. x ↔ y`) QBFs plus `seqProg`, prefix blindness, and `BF` erasure witnesses.
-/

namespace S8S10.FullBFLWOperationalTQBFCompiler

-- =============================================================================
-- SECTION 0: Constructive Dyadic Rationals `Dyad` & Thompson-`F` BFLW Algebra
-- =============================================================================

/-- Exact dyadic rational representing `num / 2^exp`. -/
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad

def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩
def halfOne : Dyad := ⟨1, 1⟩
def quarter : Dyad := ⟨1, 2⟩
def eighth : Dyad := ⟨1, 3⟩
def threeEighths : Dyad := ⟨3, 3⟩
def threeSixteenths : Dyad := ⟨3, 4⟩
def sevenSixteenths : Dyad := ⟨7, 4⟩
def nineSixteenths : Dyad := ⟨9, 4⟩
def sevenEighths : Dyad := ⟨7, 3⟩
def nineEighths : Dyad := ⟨9, 3⟩
def nine32 : Dyad := ⟨9, 5⟩
def nineteen64 : Dyad := ⟨19, 6⟩
def thirtyfive128 : Dyad := ⟨35, 7⟩

def pow2Neg (e : Nat) : Dyad := ⟨1, e⟩

def Eqv (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)

def Le (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)

def Lt (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)

instance instDecidableEqv (a b : Dyad) : Decidable (Eqv a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)))

instance instDecidableLe (a b : Dyad) : Decidable (Le a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)))

instance instDecidableLt (a b : Dyad) : Decidable (Lt a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)))

def eqb (a b : Dyad) : Bool := decide (Eqv a b)
def leb (a b : Dyad) : Bool := decide (Le a b)
def ltb (a b : Dyad) : Bool := decide (Lt a b)

def cmp (a b : Dyad) : Ordering :=
  if ltb a b then .lt else if eqb a b then .eq else .gt

theorem eqb_true_iff {a b : Dyad} : eqb a b = true ↔ Eqv a b := by
  unfold eqb; exact decide_eq_true_iff

theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by
  unfold leb; exact decide_eq_true_iff

theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by
  unfold ltb; exact decide_eq_true_iff

theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by
  unfold leb Lt Le; rw [decide_eq_false_iff_not, Int.not_le]

theorem ltb_false_iff {a b : Dyad} : ltb a b = false ↔ Le b a := by
  unfold ltb Le Lt; rw [decide_eq_false_iff_not, Int.not_lt]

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
theorem le_antisymm_eqv {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by
  unfold Le at h1 h2; unfold Eqv; omega
theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by unfold Lt; omega
theorem le_total (a b : Dyad) : Le a b ∨ Le b a := by unfold Le; omega
theorem lt_or_ge (a b : Dyad) : Lt a b ∨ Le b a := by unfold Lt Le; omega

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

theorem cmp_eq_iff {a b : Dyad} : cmp a b = .eq ↔ Eqv a b := by
  unfold cmp
  cases hlt : ltb a b
  · cases heq : eqb a b
    · simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro h; cases h
      · intro h; rw [eqb_true_iff.mpr h] at heq; cases heq
    · simp only [Bool.false_eq_true, ite_false, ite_true, true_iff]
      exact eqb_true_iff.mp heq
  · simp only [ite_true]
    constructor
    · intro h; cases h
    · intro h; exact False.elim (lt_irrefl (lt_of_lt_of_le (ltb_true_iff.mp hlt) (le_of_eqv (eqv_symm h))))

theorem eqv_shift_exp {n1 n2 : Int} {e k1 k2 : Nat}
    (h : n1 * (2 ^ k2 : Int) = n2 * (2 ^ k1 : Int)) :
    Eqv ⟨n1, e + k1⟩ ⟨n2, e + k2⟩ := by
  unfold Eqv; dsimp only
  rw [Int.pow_add, Int.pow_add, ← Int.mul_assoc, ← Int.mul_assoc,
      int_mul_swap n1 (2 ^ e : Int) (2 ^ k2 : Int),
      int_mul_swap n2 (2 ^ e : Int) (2 ^ k1 : Int), h]

def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def dbl (a : Dyad) : Dyad :=
  match a.exp with
  | 0 => ⟨2 * a.num, 0⟩
  | e + 1 => ⟨a.num, e⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + (2 ^ a.exp : Int), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - (2 ^ a.exp : Int), a.exp⟩

theorem dbl_eqv_mul2 (a : Dyad) : Eqv (dbl a) ⟨2 * a.num, a.exp⟩ := by
  unfold dbl Eqv
  cases he : a.exp with
  | zero => simp
  | succ e =>
    dsimp only
    rw [Int.pow_succ, Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm (2 ^ e : Int) 2]

theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  simp only [Eqv, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  refine eqv_trans (dbl_eqv_mul2 a) (eqv_trans ?_ (eqv_symm (dbl_eqv_mul2 b)))
  simp only [Eqv] at h ⊢; rw [Int.mul_assoc, h, ← Int.mul_assoc]

theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by
  simp only [Eqv, addOne] at h ⊢
  rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  simp only [Eqv, subOne] at h ⊢
  rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem dbl_half (a : Dyad) : Eqv (dbl (half a)) a := eqv_refl a

theorem half_dbl (a : Dyad) : Eqv (half (dbl a)) a := by
  refine eqv_trans (half_congr (dbl_eqv_mul2 a)) ?_
  unfold Eqv half; dsimp only
  rw [Int.pow_succ, Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm 2]

theorem addOne_subOne (a : Dyad) : Eqv (addOne (subOne a)) a := by
  unfold Eqv addOne subOne; dsimp only; congr 1; omega

theorem subOne_addOne (a : Dyad) : Eqv (subOne (addOne a)) a := by
  unfold Eqv addOne subOne; dsimp only; congr 1; omega

theorem half_pos {a : Dyad} (ha : Lt zero a) : Lt zero (half a) := by
  unfold Lt zero at ha; unfold Lt zero half; dsimp only at ha ⊢; simp at ha ⊢; exact ha

theorem dbl_pos {a : Dyad} (ha : Lt zero a) : Lt zero (dbl a) := by
  refine (lt_congr (eqv_refl _) (eqv_symm (dbl_eqv_mul2 a))).mp ?_
  unfold Lt zero at ha ⊢; dsimp only at ha ⊢; simp at ha ⊢; omega

theorem addOne_gt_one {a : Dyad} (ha : Lt zero a) : Lt one (addOne a) := by
  unfold Lt zero at ha; dsimp only at ha; simp at ha
  unfold Lt one addOne; dsimp only; simp; omega

theorem subOne_pos {a : Dyad} (ha : Lt one a) : Lt zero (subOne a) := by
  unfold Lt one at ha; dsimp only at ha; simp at ha
  unfold Lt zero subOne; dsimp only; simp; omega

theorem half_le_half {a b : Dyad} : Le (half a) (half b) ↔ Le a b := by
  unfold Le half; dsimp only
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact ⟨int_mul_le_cancel_right_pos (by decide), fun h => Int.mul_le_mul_of_nonneg_right h (by decide)⟩

theorem dbl_le_dbl {a b : Dyad} : Le (dbl a) (dbl b) ↔ Le a b := by
  rw [le_congr (dbl_eqv_mul2 a) (dbl_eqv_mul2 b)]
  unfold Le; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm 2, Int.mul_comm 2]
  exact ⟨int_mul_le_cancel_right_pos (by decide), fun h => Int.mul_le_mul_of_nonneg_right h (by decide)⟩

theorem half_lt_half {a b : Dyad} : Lt (half a) (half b) ↔ Lt a b := by
  unfold Lt half; dsimp only
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact ⟨int_mul_lt_cancel_right_pos (by decide), fun h => Int.mul_lt_mul_of_pos_right h (by decide)⟩

theorem dbl_lt_dbl {a b : Dyad} : Lt (dbl a) (dbl b) ↔ Lt a b := by
  rw [lt_congr (dbl_eqv_mul2 a) (dbl_eqv_mul2 b)]
  unfold Lt; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm 2, Int.mul_comm 2]
  exact ⟨int_mul_lt_cancel_right_pos (by decide), fun h => Int.mul_lt_mul_of_pos_right h (by decide)⟩

theorem addOne_le_addOne {a b : Dyad} : Le (addOne a) (addOne b) ↔ Le a b := by
  unfold Le addOne; dsimp only
  rw [Int.add_mul, Int.add_mul, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem subOne_le_subOne {a b : Dyad} : Le (subOne a) (subOne b) ↔ Le a b := by
  unfold Le subOne; dsimp only
  rw [Int.sub_mul, Int.sub_mul, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem subOne_lt_subOne {a b : Dyad} : Lt (subOne a) (subOne b) ↔ Lt a b := by
  unfold Lt subOne; dsimp only
  rw [Int.sub_mul, Int.sub_mul, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem half_le_one_iff {a : Dyad} : Le (half a) one ↔ Le a two := by
  unfold Le half one two; dsimp only; rw [Int.pow_succ]; simp only [Int.pow_zero, Int.mul_one]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem dbl_le_two_iff {a : Dyad} : Le (dbl a) two ↔ Le a one := by
  rw [le_congr (dbl_eqv_mul2 a) (eqv_refl two)]
  unfold Le one two; dsimp only; simp

theorem one_lt_subOne_iff {a : Dyad} : Lt one (subOne a) ↔ Lt two a := by
  unfold Lt one two subOne; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem two_lt_addOne_iff {a : Dyad} : Lt two (addOne a) ↔ Lt one a := by
  unfold Lt one two addOne; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem dbl_le_one_iff {a : Dyad} : Le (dbl a) one ↔ Le a halfOne := by
  rw [le_congr (dbl_eqv_mul2 a) (eqv_refl one)]
  unfold Le one halfOne; dsimp only
  have h21 : (2 ^ 1 : Int) = 2 := rfl
  rw [h21]; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem pow2Neg_pos (e : Nat) : Lt zero (pow2Neg e) := by
  unfold Lt zero pow2Neg; dsimp only; simp

theorem pow2Neg_le_pow2Neg {a b : Nat} (h : b ≤ a) : Le (pow2Neg a) (pow2Neg b) := by
  unfold Le pow2Neg; dsimp only; simp
  induction h with
  | refl => exact Int.le_refl _
  | @step m _ ih => rw [Int.pow_succ]; have := pow2_pos_int m; omega

def divPow2 (a : Dyad) (k : Nat) : Dyad := ⟨a.num, a.exp + k⟩

theorem divPow2_succ (a : Dyad) (k : Nat) : divPow2 a (k + 1) = half (divPow2 a k) := rfl

theorem divPow2_congr (k : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (divPow2 a k) (divPow2 b k) := by
  induction k with
  | zero => exact h
  | succ m ih => exact half_congr ih

theorem divPow2_pos (k : Nat) {a : Dyad} (h : Lt zero a) : Lt zero (divPow2 a k) := by
  induction k with
  | zero => exact h
  | succ m ih => exact half_pos ih

theorem divPow2_pow2Neg (e k : Nat) : divPow2 (pow2Neg e) k = pow2Neg (e + k) := rfl
theorem divPow2_one (k : Nat) : divPow2 one k = pow2Neg k := by unfold divPow2 one pow2Neg; simp
theorem divPow2_halfOne (k : Nat) : divPow2 halfOne k = pow2Neg (k + 1) := by
  unfold divPow2 halfOne pow2Neg; dsimp only; congr 1; omega

theorem divPow2_le_iff (k : Nat) {a b : Dyad} : Le (divPow2 a k) (divPow2 b k) ↔ Le a b := by
  induction k with
  | zero => rfl
  | succ m ih => exact half_le_half.trans ih

def mulPow2 (a : Dyad) : Nat → Dyad
  | 0 => a
  | k + 1 => dbl (mulPow2 a k)

theorem mulPow2_congr (k : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (mulPow2 a k) (mulPow2 b k) := by
  induction k with
  | zero => exact h
  | succ m ih => exact dbl_congr ih

theorem mulPow2_half_comm (a : Dyad) (k : Nat) : Eqv (mulPow2 (half a) k) (half (mulPow2 a k)) := by
  induction k with
  | zero => exact eqv_refl _
  | succ m ih =>
    unfold mulPow2
    exact eqv_trans (dbl_congr ih) (eqv_trans (dbl_half _) (eqv_symm (half_dbl _)))

theorem divPow2_dbl_comm (a : Dyad) (k : Nat) : Eqv (divPow2 (dbl a) k) (dbl (divPow2 a k)) := by
  induction k with
  | zero => exact eqv_refl _
  | succ m ih =>
    rw [divPow2_succ, divPow2_succ]
    exact eqv_trans (half_congr ih) (eqv_trans (half_dbl _) (eqv_symm (dbl_half _)))

theorem mulPow2_divPow2 (a : Dyad) (k : Nat) : Eqv (mulPow2 (divPow2 a k) k) a := by
  induction k with
  | zero => exact eqv_refl a
  | succ m ih =>
    unfold mulPow2; rw [divPow2_succ]
    exact eqv_trans (dbl_congr (mulPow2_half_comm (divPow2 a m) m)) (eqv_trans (dbl_half _) ih)

theorem divPow2_mulPow2 (a : Dyad) (k : Nat) : Eqv (divPow2 (mulPow2 a k) k) a := by
  induction k with
  | zero => exact eqv_refl a
  | succ m ih =>
    rw [divPow2_succ]; unfold mulPow2
    exact eqv_trans (half_congr (divPow2_dbl_comm (mulPow2 a m) m)) (eqv_trans (half_dbl _) ih)

theorem mulPow2_add (a : Dyad) (j k : Nat) : mulPow2 (mulPow2 a j) k = mulPow2 a (j + k) := by
  induction k with
  | zero => rfl
  | succ m ih => change dbl (mulPow2 (mulPow2 a j) m) = dbl (mulPow2 a (j + m)); rw [ih]

theorem mulPow2_le_iff (k : Nat) {a b : Dyad} : Le (mulPow2 a k) (mulPow2 b k) ↔ Le a b := by
  induction k with
  | zero => rfl
  | succ m ih => exact dbl_le_dbl.trans ih

theorem mulPow2_pow2Neg_eq (e k : Nat) (h : k ≤ e) : Eqv (mulPow2 (pow2Neg e) k) (pow2Neg (e - k)) := by
  have he : pow2Neg e = divPow2 (pow2Neg (e - k)) k := by
    unfold pow2Neg divPow2; dsimp only; congr 1; omega
  rw [he]; exact mulPow2_divPow2 _ k

end Dyad

/-- Pure-data bidirectional dyadic map (ZERO proof fields for fast kernel evaluation). -/
structure DyadBij where
  fwd : Dyad → Dyad
  bwd : Dyad → Dyad

/-- Order-preserving positive dyadic homeomorphism invariant on `DyadBij`. -/
structure IsHomeo (f : DyadBij) : Prop where
  congr_fwd : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (f.fwd x) (f.fwd y)
  congr_bwd : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (f.bwd x) (f.bwd y)
  bwd_fwd   : ∀ {x : Dyad}, Dyad.Lt Dyad.zero x → Dyad.Eqv (f.bwd (f.fwd x)) x
  fwd_bwd   : ∀ {x : Dyad}, Dyad.Lt Dyad.zero x → Dyad.Eqv (f.fwd (f.bwd x)) x
  pos_fwd   : ∀ {x : Dyad}, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (f.fwd x)
  pos_bwd   : ∀ {x : Dyad}, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (f.bwd x)
  mono_fwd  : ∀ {x y : Dyad}, Dyad.Lt Dyad.zero x → Dyad.Le x y → Dyad.Le (f.fwd x) (f.fwd y)

def BijEqv (u v : DyadBij) : Prop :=
  ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Eqv (u.fwd x) (v.fwd x)

def FixesGeOne (f : DyadBij) : Prop :=
  ∀ x : Dyad, Dyad.Le Dyad.one x → Dyad.Eqv (f.fwd x) x

def FixesAboveHalf (f : DyadBij) : Prop :=
  ∀ x : Dyad, Dyad.Le Dyad.halfOne x → Dyad.Eqv (f.fwd x) x

def FixesOutside (a b : Dyad) (f : DyadBij) : Prop :=
  ∀ x : Dyad, Dyad.Lt Dyad.zero x → (Dyad.Le x a ∨ Dyad.Le b x) → Dyad.Eqv (f.fwd x) x

namespace DyadBij

def id : DyadBij := ⟨fun x => x, fun x => x⟩
def inv (f : DyadBij) : DyadBij := ⟨f.bwd, f.fwd⟩
def comp (u v : DyadBij) : DyadBij := ⟨fun x => v.fwd (u.fwd x), fun x => u.bwd (v.bwd x)⟩
def conj (u v : DyadBij) : DyadBij := comp (comp v.inv u) v
def comm (u v : DyadBij) : DyadBij := comp (comp u.inv v.inv) (comp u v)

def iter (u : DyadBij) : Nat → DyadBij
  | 0 => id
  | n + 1 => comp (iter u n) u

def composeList : List DyadBij → DyadBij
  | [] => id
  | u :: rest => comp u (composeList rest)

def genx : DyadBij :=
  ⟨fun t => if Dyad.leb t Dyad.one then Dyad.dbl t else Dyad.addOne t,
   fun t => if Dyad.leb t Dyad.two then Dyad.half t else Dyad.subOne t⟩

def genX : DyadBij := genx.inv

def lift (h : DyadBij) : DyadBij :=
  ⟨fun t => if Dyad.leb t Dyad.one then t else Dyad.addOne (h.fwd (Dyad.subOne t)),
   fun t => if Dyad.leb t Dyad.one then t else Dyad.addOne (h.bwd (Dyad.subOne t))⟩

def dOp (f : DyadBij) : DyadBij := comp (comp genx f) genX

def dOpIter : Nat → DyadBij → DyadBij
  | 0, f => f
  | k + 1, f => dOp (dOpIter k f)

inductive BridgeMode where
  | bf
  | nb
  deriving DecidableEq, Repr

def betaFreeBridge (w : DyadBij) : DyadBij := comp (lift w) genX

def nativeBetaBridge (w : DyadBij) : DyadBij :=
  if Dyad.leb (w.fwd Dyad.one) Dyad.one then comp genX w else betaFreeBridge w

def opBridge : BridgeMode → DyadBij → DyadBij
  | .bf, w => betaFreeBridge w
  | .nb, w => nativeBetaBridge w

theorem isHomeo_fwd_inj {f : DyadBij} (hf : IsHomeo f) {x y : Dyad}
    (hx : Dyad.Lt Dyad.zero x) (hy : Dyad.Lt Dyad.zero y)
    (h : Dyad.Eqv (f.fwd x) (f.fwd y)) : Dyad.Eqv x y :=
  Dyad.eqv_trans (Dyad.eqv_symm (hf.bwd_fwd hx))
    (Dyad.eqv_trans (hf.congr_bwd h) (hf.bwd_fwd hy))

theorem isHomeo_bwd_inj {f : DyadBij} (hf : IsHomeo f) {x y : Dyad}
    (hx : Dyad.Lt Dyad.zero x) (hy : Dyad.Lt Dyad.zero y)
    (h : Dyad.Eqv (f.bwd x) (f.bwd y)) : Dyad.Eqv x y :=
  Dyad.eqv_trans (Dyad.eqv_symm (hf.fwd_bwd hx))
    (Dyad.eqv_trans (hf.congr_fwd h) (hf.fwd_bwd hy))

theorem isHomeo_mono_bwd {f : DyadBij} (hf : IsHomeo f) {x y : Dyad}
    (hx : Dyad.Lt Dyad.zero x) (hxy : Dyad.Le x y) : Dyad.Le (f.bwd x) (f.bwd y) := by
  have hy : Dyad.Lt Dyad.zero y := Dyad.lt_of_lt_of_le hx hxy
  rcases Dyad.le_total (f.bwd x) (f.bwd y) with hle | hge
  · exact hle
  · have hfy : Dyad.Le y x :=
      (Dyad.le_congr (hf.fwd_bwd hy) (hf.fwd_bwd hx)).mp (hf.mono_fwd (hf.pos_bwd hy) hge)
    exact Dyad.le_of_eqv (hf.congr_bwd (Dyad.le_antisymm_eqv hxy hfy))

theorem isHomeo_strictMono_fwd {f : DyadBij} (hf : IsHomeo f) {x y : Dyad}
    (hx : Dyad.Lt Dyad.zero x) (hxy : Dyad.Lt x y) : Dyad.Lt (f.fwd x) (f.fwd y) := by
  have hy : Dyad.Lt Dyad.zero y := Dyad.lt_trans hx hxy
  rcases Dyad.lt_or_ge (f.fwd x) (f.fwd y) with hlt | hge
  · exact hlt
  · have heq : Dyad.Eqv (f.fwd x) (f.fwd y) :=
      Dyad.le_antisymm_eqv (hf.mono_fwd hx (Dyad.le_of_lt hxy)) hge
    exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hxy (Dyad.le_of_eqv (Dyad.eqv_symm (isHomeo_fwd_inj hf hx hy heq)))))

theorem isHomeo_strictMono_bwd {f : DyadBij} (hf : IsHomeo f) {x y : Dyad}
    (hx : Dyad.Lt Dyad.zero x) (hxy : Dyad.Lt x y) : Dyad.Lt (f.bwd x) (f.bwd y) := by
  have hy : Dyad.Lt Dyad.zero y := Dyad.lt_trans hx hxy
  rcases Dyad.lt_or_ge (f.bwd x) (f.bwd y) with hlt | hge
  · exact hlt
  · have heq : Dyad.Eqv (f.bwd x) (f.bwd y) :=
      Dyad.le_antisymm_eqv (isHomeo_mono_bwd hf hx (Dyad.le_of_lt hxy)) hge
    exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hxy (Dyad.le_of_eqv (Dyad.eqv_symm (isHomeo_bwd_inj hf hx hy heq)))))

theorem isHomeo_bwd_eqv_of_fwd_eqv {f : DyadBij} (hf : IsHomeo f) {x y : Dyad}
    (hx : Dyad.Lt Dyad.zero x) (h : Dyad.Eqv (f.fwd x) y) : Dyad.Eqv (f.bwd y) x :=
  Dyad.eqv_trans (hf.congr_bwd (Dyad.eqv_symm h)) (hf.bwd_fwd hx)

theorem isHomeo_id : IsHomeo id where
  congr_fwd h := h; congr_bwd h := h
  bwd_fwd _ := Dyad.eqv_refl _; fwd_bwd _ := Dyad.eqv_refl _
  pos_fwd h := h; pos_bwd h := h; mono_fwd _ h := h

theorem isHomeo_inv {f : DyadBij} (hf : IsHomeo f) : IsHomeo f.inv where
  congr_fwd := hf.congr_bwd; congr_bwd := hf.congr_fwd
  bwd_fwd := hf.fwd_bwd; fwd_bwd := hf.bwd_fwd
  pos_fwd := hf.pos_bwd; pos_bwd := hf.pos_fwd
  mono_fwd hx hxy := isHomeo_mono_bwd hf hx hxy

theorem isHomeo_comp {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v) : IsHomeo (comp u v) where
  congr_fwd h := hv.congr_fwd (hu.congr_fwd h)
  congr_bwd h := hu.congr_bwd (hv.congr_bwd h)
  bwd_fwd hx := Dyad.eqv_trans (hu.congr_bwd (hv.bwd_fwd (hu.pos_fwd hx))) (hu.bwd_fwd hx)
  fwd_bwd hx := Dyad.eqv_trans (hv.congr_fwd (hu.fwd_bwd (hv.pos_bwd hx))) (hv.fwd_bwd hx)
  pos_fwd hx := hv.pos_fwd (hu.pos_fwd hx)
  pos_bwd hx := hu.pos_bwd (hv.pos_bwd hx)
  mono_fwd hx hxy := hv.mono_fwd (hu.pos_fwd hx) (hu.mono_fwd hx hxy)

theorem isHomeo_conj {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v) : IsHomeo (conj u v) :=
  isHomeo_comp (isHomeo_comp (isHomeo_inv hv) hu) hv

theorem isHomeo_comm {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v) : IsHomeo (comm u v) :=
  isHomeo_comp (isHomeo_comp (isHomeo_inv hu) (isHomeo_inv hv)) (isHomeo_comp hu hv)

theorem isHomeo_iter {u : DyadBij} (hu : IsHomeo u) (n : Nat) : IsHomeo (iter u n) := by
  induction n with
  | zero => exact isHomeo_id
  | succ m ih => exact isHomeo_comp ih hu

theorem isHomeo_composeList {vs : List DyadBij} (h : ∀ v ∈ vs, IsHomeo v) : IsHomeo (composeList vs) := by
  induction vs with
  | nil => exact isHomeo_id
  | cons u tl ih =>
    exact isHomeo_comp (h u (by simp)) (ih (fun v hv => h v (by simp [hv])))

theorem isHomeo_genx : IsHomeo genx where
  congr_fwd := by
    intro x y hxy
    have hiff : Dyad.leb x Dyad.one = Dyad.leb y Dyad.one := by
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · rfl
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx)
          ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy)
          ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · rfl
    unfold genx; dsimp only; rw [hiff]; cases Dyad.leb y Dyad.one with
    | true => exact Dyad.dbl_congr hxy
    | false => exact Dyad.addOne_congr hxy
  congr_bwd := by
    intro x y hxy
    have hiff : Dyad.leb x Dyad.two = Dyad.leb y Dyad.two := by
      cases hx : Dyad.leb x Dyad.two <;> cases hy : Dyad.leb y Dyad.two
      · rfl
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx)
          ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy)
          ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · rfl
    unfold genx; dsimp only; rw [hiff]; cases Dyad.leb y Dyad.two with
    | true => exact Dyad.half_congr hxy
    | false => exact Dyad.subOne_congr hxy
  bwd_fwd := by
    intro x _; unfold genx; dsimp only
    cases h : Dyad.leb x Dyad.one with
    | true =>
      have h2 : Dyad.leb (Dyad.dbl x) Dyad.two = true := Dyad.leb_true_iff.mpr (Dyad.dbl_le_two_iff.mpr (Dyad.leb_true_iff.mp h))
      simp only [ite_true, h2]; exact Dyad.half_dbl x
    | false =>
      have h2 : Dyad.leb (Dyad.addOne x) Dyad.two = false := Dyad.leb_false_iff.mpr (Dyad.two_lt_addOne_iff.mpr (Dyad.leb_false_iff.mp h))
      simp only [Bool.false_eq_true, ite_false, h2]; exact Dyad.subOne_addOne x
  fwd_bwd := by
    intro x _; unfold genx; dsimp only
    cases h : Dyad.leb x Dyad.two with
    | true =>
      have h1 : Dyad.leb (Dyad.half x) Dyad.one = true := Dyad.leb_true_iff.mpr (Dyad.half_le_one_iff.mpr (Dyad.leb_true_iff.mp h))
      simp only [ite_true, h1]; exact Dyad.dbl_half x
    | false =>
      have h1 : Dyad.leb (Dyad.subOne x) Dyad.one = false := Dyad.leb_false_iff.mpr (Dyad.one_lt_subOne_iff.mpr (Dyad.leb_false_iff.mp h))
      simp only [Bool.false_eq_true, ite_false, h1]; exact Dyad.addOne_subOne x
  pos_fwd := by
    intro x hx; unfold genx; dsimp only
    cases h : Dyad.leb x Dyad.one with
    | true => simp only [ite_true]; exact Dyad.dbl_pos hx
    | false => simp only [Bool.false_eq_true, ite_false]; exact Dyad.lt_trans (by decide) (Dyad.addOne_gt_one hx)
  pos_bwd := by
    intro x hx; unfold genx; dsimp only
    cases h : Dyad.leb x Dyad.two with
    | true => simp only [ite_true]; exact Dyad.half_pos hx
    | false => simp only [Bool.false_eq_true, ite_false]; exact Dyad.subOne_pos (Dyad.lt_trans (by decide) (Dyad.leb_false_iff.mp h))
  mono_fwd := by
    intro x y _ hxy; unfold genx; dsimp only
    cases hx : Dyad.leb x Dyad.one with
    | true =>
      cases hy : Dyad.leb y Dyad.one with
      | true => simp only [ite_true]; exact Dyad.dbl_le_dbl.mpr hxy
      | false =>
        simp only [ite_true, Bool.false_eq_true, ite_false]
        exact Dyad.le_trans (Dyad.dbl_le_two_iff.mpr (Dyad.leb_true_iff.mp hx))
          (Dyad.le_of_lt (Dyad.two_lt_addOne_iff.mpr (Dyad.leb_false_iff.mp hy)))
    | false =>
      have hy : Dyad.leb y Dyad.one = false := Dyad.leb_false_iff.mpr (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx) hxy)
      simp only [hy, Bool.false_eq_true, ite_false]; exact Dyad.addOne_le_addOne.mpr hxy

theorem isHomeo_genX : IsHomeo genX := isHomeo_inv isHomeo_genx

theorem isHomeo_lift {h : DyadBij} (hh : IsHomeo h) : IsHomeo (lift h) where
  congr_fwd := by
    intro x y hxy; unfold lift; dsimp only
    have hiff : Dyad.leb x Dyad.one = Dyad.leb y Dyad.one := by
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · rfl
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx)
          ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy)
          ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · rfl
    rw [hiff]; cases Dyad.leb y Dyad.one with
    | true => exact hxy
    | false => exact Dyad.addOne_congr (hh.congr_fwd (Dyad.subOne_congr hxy))
  congr_bwd := by
    intro x y hxy; unfold lift; dsimp only
    have hiff : Dyad.leb x Dyad.one = Dyad.leb y Dyad.one := by
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · rfl
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx)
          ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy)
          ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · rfl
    rw [hiff]; cases Dyad.leb y Dyad.one with
    | true => exact hxy
    | false => exact Dyad.addOne_congr (hh.congr_bwd (Dyad.subOne_congr hxy))
  bwd_fwd := by
    intro x _; unfold lift; dsimp only
    cases hx : Dyad.leb x Dyad.one with
    | true => simp only [hx, ite_true]; exact Dyad.eqv_refl _
    | false =>
      have hsub := Dyad.subOne_pos (Dyad.leb_false_iff.mp hx)
      have hgt : Dyad.leb (Dyad.addOne (h.fwd (Dyad.subOne x))) Dyad.one = false :=
        Dyad.leb_false_iff.mpr (Dyad.addOne_gt_one (hh.pos_fwd hsub))
      simp only [Bool.false_eq_true, ite_false, hgt]
      exact Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans (hh.congr_bwd (Dyad.subOne_addOne _)) (hh.bwd_fwd hsub)))
        (Dyad.addOne_subOne x)
  fwd_bwd := by
    intro x _; unfold lift; dsimp only
    cases hx : Dyad.leb x Dyad.one with
    | true => simp only [hx, ite_true]; exact Dyad.eqv_refl _
    | false =>
      have hsub := Dyad.subOne_pos (Dyad.leb_false_iff.mp hx)
      have hgt : Dyad.leb (Dyad.addOne (h.bwd (Dyad.subOne x))) Dyad.one = false :=
        Dyad.leb_false_iff.mpr (Dyad.addOne_gt_one (hh.pos_bwd hsub))
      simp only [Bool.false_eq_true, ite_false, hgt]
      exact Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans (hh.congr_fwd (Dyad.subOne_addOne _)) (hh.fwd_bwd hsub)))
        (Dyad.addOne_subOne x)
  pos_fwd := by
    intro x hx; unfold lift; dsimp only
    cases h1 : Dyad.leb x Dyad.one with
    | true => simp only [ite_true]; exact hx
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Dyad.lt_trans (by decide) (Dyad.addOne_gt_one (hh.pos_fwd (Dyad.subOne_pos (Dyad.leb_false_iff.mp h1))))
  pos_bwd := by
    intro x hx; unfold lift; dsimp only
    cases h1 : Dyad.leb x Dyad.one with
    | true => simp only [ite_true]; exact hx
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Dyad.lt_trans (by decide) (Dyad.addOne_gt_one (hh.pos_bwd (Dyad.subOne_pos (Dyad.leb_false_iff.mp h1))))
  mono_fwd := by
    intro x y _ hxy; unfold lift; dsimp only
    cases hx : Dyad.leb x Dyad.one with
    | true =>
      cases hy : Dyad.leb y Dyad.one with
      | true => simp only [ite_true]; exact hxy
      | false =>
        simp only [ite_true, Bool.false_eq_true, ite_false]
        exact Dyad.le_trans (Dyad.leb_true_iff.mp hx)
          (Dyad.le_of_lt (Dyad.addOne_gt_one (hh.pos_fwd (Dyad.subOne_pos (Dyad.leb_false_iff.mp hy)))))
    | false =>
      have h1x := Dyad.leb_false_iff.mp hx
      have hy : Dyad.leb y Dyad.one = false := Dyad.leb_false_iff.mpr (Dyad.lt_of_lt_of_le h1x hxy)
      simp only [hy, Bool.false_eq_true, ite_false]
      exact Dyad.addOne_le_addOne.mpr (hh.mono_fwd (Dyad.subOne_pos h1x) (Dyad.subOne_le_subOne.mpr hxy))

theorem isHomeo_dOp {f : DyadBij} (hf : IsHomeo f) : IsHomeo (dOp f) :=
  isHomeo_comp (isHomeo_comp isHomeo_genx hf) isHomeo_genX

theorem isHomeo_dOpIter (k : Nat) {f : DyadBij} (hf : IsHomeo f) : IsHomeo (dOpIter k f) := by
  induction k with
  | zero => exact hf
  | succ m ih => exact isHomeo_dOp ih

theorem isHomeo_betaFreeBridge {w : DyadBij} (hw : IsHomeo w) : IsHomeo (betaFreeBridge w) :=
  isHomeo_comp (isHomeo_lift hw) isHomeo_genX

theorem isHomeo_nativeBetaBridge {w : DyadBij} (hw : IsHomeo w) : IsHomeo (nativeBetaBridge w) := by
  unfold nativeBetaBridge
  cases Dyad.leb (w.fwd Dyad.one) Dyad.one with
  | true => simp only [ite_true]; exact isHomeo_comp isHomeo_genX hw
  | false => simp only [Bool.false_eq_true, ite_false]; exact isHomeo_betaFreeBridge hw

theorem isHomeo_opBridge (mode : BridgeMode) {w : DyadBij} (hw : IsHomeo w) : IsHomeo (opBridge mode w) := by
  cases mode with
  | bf => exact isHomeo_betaFreeBridge hw
  | nb => exact isHomeo_nativeBetaBridge hw

theorem eqv_refl (u : DyadBij) : BijEqv u u := fun _ _ => Dyad.eqv_refl _
theorem eqv_symm {u v : DyadBij} (h : BijEqv u v) : BijEqv v u := fun x hx => Dyad.eqv_symm (h x hx)
theorem eqv_trans {u v w : DyadBij} (h1 : BijEqv u v) (h2 : BijEqv v w) : BijEqv u w :=
  fun x hx => Dyad.eqv_trans (h1 x hx) (h2 x hx)

theorem eqv_bwd {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v) (h : BijEqv u v)
    {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Eqv (u.bwd x) (v.bwd x) := by
  apply isHomeo_fwd_inj hu (hu.pos_bwd hx) (hv.pos_bwd hx)
  exact Dyad.eqv_trans (hu.fwd_bwd hx)
    (Dyad.eqv_trans (Dyad.eqv_symm (hv.fwd_bwd hx)) (Dyad.eqv_symm (h (v.bwd x) (hv.pos_bwd hx))))

theorem eqv_inv {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v) (h : BijEqv u v) : BijEqv u.inv v.inv :=
  fun _ hx => eqv_bwd hu hv h hx

theorem eqv_comp {u1 u2 v1 v2 : DyadBij} (hu2 : IsHomeo u2) (hv1 : IsHomeo v1)
    (hu : BijEqv u1 u2) (hv : BijEqv v1 v2) : BijEqv (comp u1 v1) (comp u2 v2) :=
  fun x hx => Dyad.eqv_trans (hv1.congr_fwd (hu x hx)) (hv (u2.fwd x) (hu2.pos_fwd hx))

theorem eqv_conj {u1 u2 v1 v2 : DyadBij} (hu1 : IsHomeo u1) (hu2 : IsHomeo u2)
    (hv1 : IsHomeo v1) (hv2 : IsHomeo v2) (hu : BijEqv u1 u2) (hv : BijEqv v1 v2) :
    BijEqv (conj u1 v1) (conj u2 v2) :=
  eqv_comp (isHomeo_comp (isHomeo_inv hv2) hu2) hv1
    (eqv_comp (isHomeo_inv hv2) hu1 (eqv_inv hv1 hv2 hv) hu) hv

theorem eqv_comm {u1 u2 v1 v2 : DyadBij} (hu1 : IsHomeo u1) (hu2 : IsHomeo u2)
    (hv1 : IsHomeo v1) (hv2 : IsHomeo v2) (hu : BijEqv u1 u2) (hv : BijEqv v1 v2) :
    BijEqv (comm u1 v1) (comm u2 v2) :=
  eqv_comp (isHomeo_comp (isHomeo_inv hu2) (isHomeo_inv hv2)) (isHomeo_comp hu1 hv1)
    (eqv_comp (isHomeo_inv hu2) (isHomeo_inv hv1) (eqv_inv hu1 hu2 hu) (eqv_inv hv1 hv2 hv))
    (eqv_comp hu2 hv1 hu hv)

theorem eqv_dOp {u v : DyadBij} (h : BijEqv u v) : BijEqv (dOp u) (dOp v) :=
  fun x hx => isHomeo_genX.congr_fwd (h (genx.fwd x) (isHomeo_genx.pos_fwd hx))

theorem comp_id_left (u : DyadBij) : BijEqv (comp id u) u := fun _ _ => Dyad.eqv_refl _
theorem comp_id_right (u : DyadBij) : BijEqv (comp u id) u := fun _ _ => Dyad.eqv_refl _
theorem comp_assoc (u v w : DyadBij) : BijEqv (comp (comp u v) w) (comp u (comp v w)) :=
  fun _ _ => Dyad.eqv_refl _
theorem comp_inv_left {u : DyadBij} (hu : IsHomeo u) : BijEqv (comp u.inv u) id := fun _ hx => hu.fwd_bwd hx
theorem comp_inv_right {u : DyadBij} (hu : IsHomeo u) : BijEqv (comp u u.inv) id := fun _ hx => hu.bwd_fwd hx
theorem inv_inv (u : DyadBij) : BijEqv u.inv.inv u := fun _ _ => Dyad.eqv_refl _
theorem inv_comp (u v : DyadBij) : BijEqv (comp u v).inv (comp v.inv u.inv) := fun _ _ => Dyad.eqv_refl _

theorem conj_id_left {v : DyadBij} (hv : IsHomeo v) : BijEqv (conj id v) id := fun _ hx => hv.fwd_bwd hx

theorem conj_comp {u1 u2 v : DyadBij} (hu1 : IsHomeo u1) (hu2 : IsHomeo u2) (hv : IsHomeo v) :
    BijEqv (conj (comp u1 u2) v) (comp (conj u1 v) (conj u2 v)) := by
  intro x hx
  have hmid : Dyad.Eqv (v.bwd (v.fwd (u1.fwd (v.bwd x)))) (u1.fwd (v.bwd x)) :=
    hv.bwd_fwd (hu1.pos_fwd (hv.pos_bwd hx))
  exact Dyad.eqv_symm (hv.congr_fwd (hu2.congr_fwd hmid))

theorem conj_inv (u v : DyadBij) : BijEqv (conj u.inv v) (conj u v).inv := fun _ _ => Dyad.eqv_refl _
theorem conj_conj (u v1 v2 : DyadBij) : BijEqv (conj (conj u v1) v2) (conj u (comp v1 v2)) :=
  fun _ _ => Dyad.eqv_refl _

theorem comm_id_left {v : DyadBij} (hv : IsHomeo v) : BijEqv (comm id v) id := fun _ hx => hv.fwd_bwd hx
theorem comm_id_right {u : DyadBij} (hu : IsHomeo u) : BijEqv (comm u id) id := fun _ hx => hu.fwd_bwd hx

theorem iter_add {u : DyadBij} (hu : IsHomeo u) (a b : Nat) :
    BijEqv (iter u (a + b)) (comp (iter u a) (iter u b)) := by
  induction b with
  | zero => intro x _; exact Dyad.eqv_refl _
  | succ m ih => intro x hx; exact hu.congr_fwd (ih x hx)

theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by
  unfold genx; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem genx_of_ge_one {x : Dyad} (h : Dyad.Le Dyad.one x) : Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by
  cases hx : Dyad.leb x Dyad.one with
  | true =>
    have heq : Dyad.Eqv x Dyad.one := Dyad.le_antisymm_eqv (Dyad.leb_true_iff.mp hx) h
    exact Dyad.eqv_trans (isHomeo_genx.congr_fwd heq) (Dyad.eqv_trans (by decide) (Dyad.addOne_congr (Dyad.eqv_symm heq)))
  | false =>
    unfold genx; dsimp only; rw [hx]; exact Dyad.eqv_refl _

theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) : Dyad.Eqv (genX.fwd x) (Dyad.half x) := by
  unfold genX inv genx; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem genX_of_ge_two {x : Dyad} (h : Dyad.Le Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  cases hx : Dyad.leb x Dyad.two with
  | true =>
    have heq : Dyad.Eqv x Dyad.two := Dyad.le_antisymm_eqv (Dyad.leb_true_iff.mp hx) h
    exact Dyad.eqv_trans (isHomeo_genX.congr_fwd heq) (Dyad.eqv_trans (by decide) (Dyad.subOne_congr (Dyad.eqv_symm heq)))
  | false =>
    unfold genX inv genx; dsimp only; rw [hx]; exact Dyad.eqv_refl _

theorem lift_of_le_one (h : DyadBij) {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((lift h).fwd x) x := by
  unfold lift; dsimp only; rw [Dyad.leb_true_iff.mpr hx]; exact Dyad.eqv_refl _

theorem lift_of_gt_one (h : DyadBij) {x : Dyad} (hx : Dyad.Lt Dyad.one x) :
    Dyad.Eqv ((lift h).fwd x) (Dyad.addOne (h.fwd (Dyad.subOne x))) := by
  unfold lift; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; exact Dyad.eqv_refl _

theorem lift_addOne {h : DyadBij} (hh : IsHomeo h) {u : Dyad} (hu : Dyad.Lt Dyad.zero u) :
    Dyad.Eqv ((lift h).fwd (Dyad.addOne u)) (Dyad.addOne (h.fwd u)) := by
  refine Dyad.eqv_trans (lift_of_gt_one h (Dyad.addOne_gt_one hu)) ?_
  exact Dyad.addOne_congr (hh.congr_fwd (Dyad.subOne_addOne u))

theorem lift_bwd_addOne {h : DyadBij} (hh : IsHomeo h) {u : Dyad} (hu : Dyad.Lt Dyad.zero u) :
    Dyad.Eqv ((lift h).bwd (Dyad.addOne u)) (Dyad.addOne (h.bwd u)) := by
  unfold lift; dsimp only
  rw [Dyad.leb_false_iff.mpr (Dyad.addOne_gt_one hu)]
  exact Dyad.addOne_congr (hh.congr_bwd (Dyad.subOne_addOne u))

theorem opBridge_highRay_bwd (mode : BridgeMode) {w : DyadBij} (hw : IsHomeo w)
    {t : Dyad} (ht : Dyad.Le Dyad.one t) :
    Dyad.Eqv ((opBridge mode w).bwd t) (Dyad.addOne (w.bwd t)) := by
  have ht0 : Dyad.Lt Dyad.zero t := Dyad.lt_of_lt_of_le (by decide) ht
  cases mode with
  | bf =>
    change Dyad.Eqv ((lift w).bwd (genx.fwd t)) (Dyad.addOne (w.bwd t))
    exact Dyad.eqv_trans ((isHomeo_lift hw).congr_bwd (genx_of_ge_one ht)) (lift_bwd_addOne hw ht0)
  | nb =>
    unfold opBridge nativeBetaBridge; dsimp only
    cases hle : Dyad.leb (w.fwd Dyad.one) Dyad.one with
    | true =>
      simp only [ite_true]
      change Dyad.Eqv (genx.fwd (w.bwd t)) (Dyad.addOne (w.bwd t))
      have hw1 : Dyad.Le (w.fwd Dyad.one) Dyad.one := Dyad.leb_true_iff.mp hle
      have h1wb : Dyad.Le Dyad.one (w.bwd t) := by
        have hm := isHomeo_mono_bwd hw (hw.pos_fwd (by decide)) (Dyad.le_trans hw1 ht)
        exact (Dyad.le_congr (hw.bwd_fwd (by decide)) (Dyad.eqv_refl _)).mp hm
      exact genx_of_ge_one h1wb
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      change Dyad.Eqv ((lift w).bwd (genx.fwd t)) (Dyad.addOne (w.bwd t))
      exact Dyad.eqv_trans ((isHomeo_lift hw).congr_bwd (genx_of_ge_one ht)) (lift_bwd_addOne hw ht0)

theorem betaFreeBridge_of_le_one (w : DyadBij) {t : Dyad} (ht : Dyad.Le t Dyad.one) :
    Dyad.Eqv ((betaFreeBridge w).fwd t) (Dyad.half t) := by
  unfold betaFreeBridge comp; dsimp only
  exact Dyad.eqv_trans (isHomeo_genX.congr_fwd (lift_of_le_one w ht))
    (genX_of_le_two (Dyad.le_trans ht (by decide)))

theorem betaFreeBridge_bwd_of_le_half {w : DyadBij} (hw : IsHomeo w) {t : Dyad}
    (ht0 : Dyad.Lt Dyad.zero t) (ht : Dyad.Le t Dyad.halfOne) :
    Dyad.Eqv ((betaFreeBridge w).bwd t) (Dyad.dbl t) := by
  apply isHomeo_bwd_eqv_of_fwd_eqv (isHomeo_betaFreeBridge hw) (Dyad.dbl_pos ht0)
  exact Dyad.eqv_trans (betaFreeBridge_of_le_one w (Dyad.dbl_le_one_iff.mpr ht)) (Dyad.half_dbl t)

theorem iter_genx_of_le_pow2Neg (k : Nat) {t : Dyad} (ht0 : Dyad.Lt Dyad.zero t)
    (ht : Dyad.Le t (Dyad.pow2Neg k)) :
    Dyad.Eqv ((iter genx k).fwd t) (Dyad.mulPow2 t k) := by
  induction k generalizing t with
  | zero => exact Dyad.eqv_refl t
  | succ m ih =>
    have h1 : Dyad.Le t (Dyad.pow2Neg m) := Dyad.le_trans ht (Dyad.pow2Neg_le_pow2Neg (by omega))
    have hstep := ih ht0 h1
    have hm_le1 : Dyad.Le (Dyad.mulPow2 t m) Dyad.one := by
      have h2 := (Dyad.mulPow2_le_iff m).mpr ht
      have h3 := Dyad.mulPow2_pow2Neg_eq (m + 1) m (by omega)
      have h5 : Dyad.Le (Dyad.mulPow2 t m) (Dyad.pow2Neg (m + 1 - m)) :=
        (Dyad.le_congr (Dyad.eqv_refl _) h3).mp h2
      have h6 : m + 1 - m = 1 := by omega
      rw [h6] at h5; exact Dyad.le_trans h5 (by decide)
    have hfwd_le1 : Dyad.Le ((iter genx m).fwd t) Dyad.one :=
      (Dyad.le_congr (Dyad.eqv_symm hstep) (Dyad.eqv_refl _)).mp hm_le1
    exact Dyad.eqv_trans (genx_of_le_one hfwd_le1) (Dyad.dbl_congr hstep)

theorem iter_genX_of_le_one (k : Nat) {t : Dyad} (ht : Dyad.Le t Dyad.one) :
    Dyad.Eqv ((iter genX k).fwd t) (Dyad.divPow2 t k) := by
  induction k with
  | zero => exact Dyad.eqv_refl t
  | succ m ih =>
    have hle1 : Dyad.Le (Dyad.divPow2 t m) Dyad.one := by
      have h1 := (Dyad.divPow2_le_iff m).mpr ht
      rw [Dyad.divPow2_one] at h1
      exact Dyad.le_trans h1 (Dyad.pow2Neg_le_pow2Neg (Nat.zero_le m))
    have hle2 : Dyad.Le ((iter genX m).fwd t) Dyad.two :=
      Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm ih) (Dyad.eqv_refl _)).mp hle1) (by decide)
    exact Dyad.eqv_trans (genX_of_le_two hle2) (Dyad.half_congr ih)

theorem iter_genX_at_one (k : Nat) : Dyad.Eqv ((iter genX k).fwd Dyad.one) (Dyad.pow2Neg k) := by
  have h := iter_genX_of_le_one k (Dyad.le_refl _)
  rwa [Dyad.divPow2_one] at h

theorem fixesGeOne_id : FixesGeOne id := fun _ _ => Dyad.eqv_refl _

theorem fixesGeOne_bwd {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f)
    {x : Dyad} (hx : Dyad.Le Dyad.one x) : Dyad.Eqv (f.bwd x) x :=
  isHomeo_bwd_eqv_of_fwd_eqv hf (Dyad.lt_of_lt_of_le (by decide) hx) (hfix x hx)

theorem fixesGeOne_inv {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f) : FixesGeOne f.inv :=
  fun _ hx => fixesGeOne_bwd hf hfix hx

theorem fixesGeOne_comp {u v : DyadBij} (hv : IsHomeo v) (hu : FixesGeOne u) (hvfix : FixesGeOne v) :
    FixesGeOne (comp u v) := fun x hx =>
  Dyad.eqv_trans (hv.congr_fwd (hu x hx)) (hvfix x hx)

theorem fixesGeOne_iter {u : DyadBij} (hu : IsHomeo u) (hufix : FixesGeOne u) (n : Nat) :
    FixesGeOne (iter u n) := by
  induction n with
  | zero => exact fixesGeOne_id
  | succ m ih => exact fixesGeOne_comp hu ih hufix

theorem fixesGeOne_conj {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v)
    (hufix : FixesGeOne u) (hvfix : FixesGeOne v) : FixesGeOne (conj u v) :=
  fixesGeOne_comp hv (fixesGeOne_comp hu (fixesGeOne_inv hv hvfix) hufix) hvfix

theorem fixesGeOne_composeList {vs : List DyadBij} (hH : ∀ v ∈ vs, IsHomeo v)
    (hF : ∀ v ∈ vs, FixesGeOne v) : FixesGeOne (composeList vs) := by
  induction vs with
  | nil => exact fixesGeOne_id
  | cons u tl ih =>
    exact fixesGeOne_comp (isHomeo_composeList (fun v hv => hH v (by simp [hv])))
      (hF u (by simp)) (ih (fun v hv => hH v (by simp [hv])) (fun v hv => hF v (by simp [hv])))

theorem fixesGeOne_of_eqv {u v : DyadBij} (heq : BijEqv u v) (hu : FixesGeOne u) : FixesGeOne v :=
  fun x hx => Dyad.eqv_trans (Dyad.eqv_symm (heq x (Dyad.lt_of_lt_of_le (by decide) hx))) (hu x hx)

theorem fixesGeOne_of_fixesAboveHalf {f : DyadBij} (hf : FixesAboveHalf f) : FixesGeOne f :=
  fun x hx => hf x (Dyad.le_trans (by decide) hx)

theorem fixesGeOne_fwd_le_one {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f) {x : Dyad}
    (hx0 : Dyad.Lt Dyad.zero x) (hx1 : Dyad.Le x Dyad.one) : Dyad.Le (f.fwd x) Dyad.one :=
  (Dyad.le_congr (Dyad.eqv_refl _) (hfix Dyad.one (Dyad.le_refl _))).mp (hf.mono_fwd hx0 hx1)

theorem dOp_of_le_half {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f) {x : Dyad}
    (hx0 : Dyad.Lt Dyad.zero x) (hx : Dyad.Le x Dyad.halfOne) :
    Dyad.Eqv ((dOp f).fwd x) (Dyad.half (f.fwd (Dyad.dbl x))) := by
  unfold dOp comp; dsimp only
  have h1 := genx_of_le_one (Dyad.le_trans hx (by decide))
  have hf1 : Dyad.Le (f.fwd (Dyad.dbl x)) Dyad.one :=
    fixesGeOne_fwd_le_one hf hfix (Dyad.dbl_pos hx0) (Dyad.dbl_le_one_iff.mpr hx)
  have h2 : Dyad.Le (f.fwd (genx.fwd x)) Dyad.two :=
    Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm (hf.congr_fwd h1)) (Dyad.eqv_refl _)).mp hf1) (by decide)
  exact Dyad.eqv_trans (genX_of_le_two h2) (Dyad.half_congr (hf.congr_fwd h1))

theorem dOp_of_ge_half {f : DyadBij} (hfix : FixesGeOne f) {x : Dyad} (hx : Dyad.Le Dyad.halfOne x) :
    Dyad.Eqv ((dOp f).fwd x) x := by
  unfold dOp comp; dsimp only
  cases hx1 : Dyad.leb x Dyad.one with
  | true =>
    have h1 := genx_of_le_one (Dyad.leb_true_iff.mp hx1)
    have hge : Dyad.Le Dyad.one (Dyad.dbl x) :=
      (Dyad.le_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.dbl_le_dbl.mpr hx)
    have hge' : Dyad.Le Dyad.one (genx.fwd x) := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp hge
    exact Dyad.eqv_trans (isHomeo_genX.congr_fwd (hfix (genx.fwd x) hge'))
      (isHomeo_genx.bwd_fwd (Dyad.lt_of_lt_of_le (by decide) hx))
  | false =>
    have hgt1 := Dyad.leb_false_iff.mp hx1
    have h1 := genx_of_ge_one (Dyad.le_of_lt hgt1)
    have hge : Dyad.Le Dyad.one (genx.fwd x) :=
      (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp
        (Dyad.le_of_lt (Dyad.addOne_gt_one (Dyad.lt_trans (by decide) hgt1)))
    exact Dyad.eqv_trans (isHomeo_genX.congr_fwd (hfix _ hge))
      (isHomeo_genx.bwd_fwd (Dyad.lt_trans (by decide) hgt1))

theorem fixesAboveHalf_dOp {f : DyadBij} (hfix : FixesGeOne f) : FixesAboveHalf (dOp f) :=
  fun _ hx => dOp_of_ge_half hfix hx

theorem fixesGeOne_dOp {f : DyadBij} (hfix : FixesGeOne f) : FixesGeOne (dOp f) :=
  fixesGeOne_of_fixesAboveHalf (fixesAboveHalf_dOp hfix)

theorem fixesGeOne_dOpIter (k : Nat) {f : DyadBij} (hfix : FixesGeOne f) : FixesGeOne (dOpIter k f) := by
  induction k with
  | zero => exact hfix
  | succ m ih => exact fixesGeOne_dOp ih

theorem dOp_id : BijEqv (dOp id) id := fun _ hx => isHomeo_genx.bwd_fwd hx

theorem dOp_comp {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v) :
    BijEqv (dOp (comp u v)) (comp (dOp u) (dOp v)) := fun _ hx =>
  Dyad.eqv_symm (isHomeo_genX.congr_fwd (hv.congr_fwd (isHomeo_genx.fwd_bwd (hu.pos_fwd (isHomeo_genx.pos_fwd hx)))))

theorem dOp_inv (u : DyadBij) : BijEqv (dOp u.inv) (dOp u).inv := fun _ _ => Dyad.eqv_refl _

theorem dOpIter_add (a b : Nat) (f : DyadBij) : dOpIter (a + b) f = dOpIter a (dOpIter b f) := by
  induction a with
  | zero => simp [dOpIter]
  | succ m ih => simp [Nat.succ_add, dOpIter, ih]

theorem dOpIter_congr (k : Nat) {u v : DyadBij} (h : BijEqv u v) : BijEqv (dOpIter k u) (dOpIter k v) := by
  induction k with
  | zero => exact h
  | succ m ih => exact eqv_dOp ih

theorem dOpIter_comp (k : Nat) {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v) :
    BijEqv (dOpIter k (comp u v)) (comp (dOpIter k u) (dOpIter k v)) := by
  induction k with
  | zero => exact eqv_refl _
  | succ m ih => exact eqv_trans (eqv_dOp ih) (dOp_comp (isHomeo_dOpIter m hu) (isHomeo_dOpIter m hv))

theorem dOpIter_inv (k : Nat) (u : DyadBij) : BijEqv (dOpIter k u.inv) (dOpIter k u).inv := by
  induction k with
  | zero => exact eqv_refl _
  | succ m ih => exact eqv_trans (eqv_dOp ih) (dOp_inv _)

theorem dOpIter_id (k : Nat) : BijEqv (dOpIter k id) id := by
  induction k with
  | zero => exact eqv_refl _
  | succ m ih => exact eqv_trans (eqv_dOp ih) dOp_id

theorem dOpIter_of_le_pow2Neg (k : Nat) {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f) {x : Dyad}
    (hx0 : Dyad.Lt Dyad.zero x) (hx : Dyad.Le x (Dyad.pow2Neg k)) :
    Dyad.Eqv ((dOpIter k f).fwd x) (Dyad.divPow2 (f.fwd (Dyad.mulPow2 x k)) k) := by
  induction k generalizing x with
  | zero => exact Dyad.eqv_refl _
  | succ m ih =>
    have hxhalf : Dyad.Le x Dyad.halfOne := Dyad.le_trans hx (Dyad.pow2Neg_le_pow2Neg (by omega))
    have hstep := dOp_of_le_half (isHomeo_dOpIter m hf) (fixesGeOne_dOpIter m hfix) hx0 hxhalf
    have hdx_le : Dyad.Le (Dyad.dbl x) (Dyad.pow2Neg m) :=
      (Dyad.le_congr (Dyad.eqv_refl _) (by rfl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg (m + 1))) (Dyad.pow2Neg m))).mp
        (Dyad.dbl_le_dbl.mpr hx)
    have hih := ih (Dyad.dbl_pos hx0) hdx_le
    refine Dyad.eqv_trans hstep (Dyad.eqv_trans (Dyad.half_congr hih) ?_)
    have hmul : Dyad.Eqv (Dyad.mulPow2 (Dyad.dbl x) m) (Dyad.mulPow2 x (m + 1)) := by
      have hm1 : 1 + m = m + 1 := Nat.add_comm 1 m
      have h := Dyad.mulPow2_add x 1 m; rw [hm1] at h; rw [← h]; exact Dyad.eqv_refl _
    exact Dyad.half_congr (Dyad.divPow2_congr m (hf.congr_fwd hmul))

theorem dOpIter_of_ge_pow2Neg (k : Nat) {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f) {x : Dyad}
    (hx : Dyad.Le (Dyad.pow2Neg k) x) :
    Dyad.Eqv ((dOpIter k f).fwd x) x := by
  induction k generalizing x with
  | zero => exact hfix x hx
  | succ m ih =>
    cases hle : Dyad.leb x Dyad.halfOne with
    | false => exact dOp_of_ge_half (fixesGeOne_dOpIter m hfix) (Dyad.le_of_lt (Dyad.leb_false_iff.mp hle))
    | true =>
      have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (Dyad.pow2Neg_pos _) hx
      have h1 := dOp_of_le_half (isHomeo_dOpIter m hf) (fixesGeOne_dOpIter m hfix) hx0 (Dyad.leb_true_iff.mp hle)
      have hdx : Dyad.Le (Dyad.pow2Neg m) (Dyad.dbl x) :=
        (Dyad.le_congr (by rfl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg (m + 1))) (Dyad.pow2Neg m)) (Dyad.eqv_refl _)).mp
          (Dyad.dbl_le_dbl.mpr hx)
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr (ih hdx)) (Dyad.half_dbl x))

theorem dOpIter_fwd_le_pow2Neg (k : Nat) {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f)
    {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx : Dyad.Le x (Dyad.pow2Neg k)) :
    Dyad.Le ((dOpIter k f).fwd x) (Dyad.pow2Neg k) :=
  (Dyad.le_congr (Dyad.eqv_refl _) (dOpIter_of_ge_pow2Neg k hf hfix (Dyad.le_refl _))).mp
    ((isHomeo_dOpIter k hf).mono_fwd hx0 hx)

/-- **`70K1` `BF`-Bridge Universal Erasure Law (`theorem_bfBridge_conj_erases_to_dOp`)**:
    For EVERY homeomorphism `w` and EVERY sub-unit register `V` (`FixesGeOne V`),
    `bfBridge(w)⁻¹ ; V ; bfBridge(w) ≈ dOp(V)` identically on `(0, ∞)`! -/
theorem theorem_bfBridge_conj_erases_to_dOp {w V : DyadBij} (hw : IsHomeo w) (hV : IsHomeo V)
    (hVfix : FixesGeOne V) :
    BijEqv (conj V (betaFreeBridge w)) (dOp V) := by
  intro x hx
  let B := betaFreeBridge w
  have hB : IsHomeo B := isHomeo_betaFreeBridge hw
  cases hle : Dyad.leb x Dyad.halfOne with
  | true =>
    have hxh := Dyad.leb_true_iff.mp hle
    have hb1 : Dyad.Eqv (B.bwd x) (Dyad.dbl x) := betaFreeBridge_bwd_of_le_half hw hx hxh
    have hV1 : Dyad.Le (V.fwd (B.bwd x)) Dyad.one :=
      (Dyad.le_congr (Dyad.eqv_symm (hV.congr_fwd hb1)) (Dyad.eqv_refl _)).mp
        (fixesGeOne_fwd_le_one hV hVfix (Dyad.dbl_pos hx) (Dyad.dbl_le_one_iff.mpr hxh))
    exact Dyad.eqv_trans (betaFreeBridge_of_le_one w hV1)
      (Dyad.eqv_trans (Dyad.half_congr (hV.congr_fwd hb1))
        (Dyad.eqv_symm (dOp_of_le_half hV hVfix hx hxh)))
  | false =>
    have hgt := Dyad.leb_false_iff.mp hle
    have hbgt : Dyad.Lt Dyad.one (B.bwd x) := by
      have h1 : Dyad.Eqv (B.fwd Dyad.one) Dyad.halfOne := betaFreeBridge_of_le_one w (Dyad.le_refl _)
      have h3 : Dyad.Eqv (B.bwd Dyad.halfOne) Dyad.one := isHomeo_bwd_eqv_of_fwd_eqv hB (by decide) h1
      exact (Dyad.lt_congr h3 (Dyad.eqv_refl _)).mp (isHomeo_strictMono_bwd hB (by decide) hgt)
    exact Dyad.eqv_trans (hB.congr_fwd (hVfix (B.bwd x) (Dyad.le_of_lt hbgt)))
      (Dyad.eqv_trans (hB.fwd_bwd hx) (Dyad.eqv_symm (dOp_of_ge_half hVfix (Dyad.le_of_lt hgt))))

-- -----------------------------------------------------------------------------
-- Exact `c0, c1, c2, c3`, `bumpBF1`, `gBFLW`, `scaleToJ`, `bJ, dJ, eJ, GJ, hRead`
-- -----------------------------------------------------------------------------

def c0 : DyadBij := comp (comp genx (lift genx)) (comp genX genX)
def cAt (k : Nat) : DyadBij := dOpIter k c0
def c1 : DyadBij := cAt 1
def c2 : DyadBij := cAt 2
def c3 : DyadBij := cAt 3
def c4 : DyadBij := cAt 4
def bumpBF1 : DyadBij := comp c2 c1.inv
def gBFLW : DyadBij := comp c3 c2.inv

theorem isHomeo_c0 : IsHomeo c0 :=
  isHomeo_comp (isHomeo_comp isHomeo_genx (isHomeo_lift isHomeo_genx)) (isHomeo_comp isHomeo_genX isHomeo_genX)
theorem isHomeo_cAt (k : Nat) : IsHomeo (cAt k) := isHomeo_dOpIter k isHomeo_c0
theorem isHomeo_c1 : IsHomeo c1 := isHomeo_cAt 1
theorem isHomeo_c2 : IsHomeo c2 := isHomeo_cAt 2
theorem isHomeo_c3 : IsHomeo c3 := isHomeo_cAt 3
theorem isHomeo_c4 : IsHomeo c4 := isHomeo_cAt 4
theorem isHomeo_bumpBF1 : IsHomeo bumpBF1 := isHomeo_comp isHomeo_c2 (isHomeo_inv isHomeo_c1)
theorem isHomeo_gBFLW : IsHomeo gBFLW := isHomeo_comp isHomeo_c3 (isHomeo_inv isHomeo_c2)

theorem c0_of_le_half {t : Dyad} (ht : Dyad.Le t Dyad.halfOne) :
    Dyad.Eqv (c0.fwd t) (Dyad.half t) := by
  unfold c0 comp; dsimp only
  have ht1 : Dyad.Le t Dyad.one := Dyad.le_trans ht (by decide)
  have h1 := genx_of_le_one ht1
  have hd1 : Dyad.Le (Dyad.dbl t) Dyad.one := Dyad.dbl_le_one_iff.mpr ht
  have h2 := Dyad.eqv_trans ((isHomeo_lift isHomeo_genx).congr_fwd h1) (lift_of_le_one genx hd1)
  have h3 := Dyad.eqv_trans (isHomeo_genX.congr_fwd h2)
    (Dyad.eqv_trans (genX_of_le_two (Dyad.le_trans hd1 (by decide))) (Dyad.half_dbl t))
  exact Dyad.eqv_trans (isHomeo_genX.congr_fwd h3) (genX_of_le_two (Dyad.le_trans ht1 (by decide)))

theorem c0_of_half_to_3q {t : Dyad} (hlo : Dyad.Lt Dyad.halfOne t) (hhi : Dyad.Le t ⟨3, 2⟩) :
    Dyad.Eqv (c0.fwd t) ⟨4 * t.num - (2 ^ t.exp : Int), t.exp + 2⟩ := by
  unfold c0 comp; dsimp only
  have ht1 : Dyad.Le t Dyad.one := Dyad.le_trans hhi (by decide)
  have h1 := genx_of_le_one ht1
  have hdt_gt1 : Dyad.Lt Dyad.one (Dyad.dbl t) :=
    (Dyad.lt_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.dbl_lt_dbl.mpr hlo)
  have hsub_le1 : Dyad.Le (Dyad.subOne (Dyad.dbl t)) Dyad.halfOne :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.subOne_le_subOne.mpr (Dyad.dbl_le_dbl.mpr hhi))
  have h2 : Dyad.Eqv ((lift genx).fwd (genx.fwd t)) (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl t)))) :=
    Dyad.eqv_trans ((isHomeo_lift isHomeo_genx).congr_fwd h1)
      (Dyad.eqv_trans (lift_of_gt_one genx hdt_gt1) (Dyad.addOne_congr (genx_of_le_one (Dyad.le_trans hsub_le1 (by decide)))))
  have h2_le2 : Dyad.Le (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl t)))) Dyad.two :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.addOne_le_addOne.mpr (Dyad.dbl_le_one_iff.mpr hsub_le1))
  have h3 := Dyad.eqv_trans (isHomeo_genX.congr_fwd h2) (genX_of_le_two h2_le2)
  have h4 := Dyad.eqv_trans (isHomeo_genX.congr_fwd h3) (genX_of_le_two (Dyad.le_trans (Dyad.half_le_one_iff.mpr h2_le2) (by decide)))
  have hd1 := Dyad.dbl_eqv_mul2 t
  have hd2 := Dyad.eqv_trans (Dyad.dbl_congr (Dyad.subOne_congr hd1)) (Dyad.dbl_eqv_mul2 _)
  refine Dyad.eqv_trans h4 (Dyad.eqv_trans (Dyad.half_congr (Dyad.half_congr (Dyad.addOne_congr hd2))) ?_)
  change Dyad.Eqv ⟨2 * (2 * t.num - (2 ^ t.exp : Int)) + (2 ^ t.exp : Int), t.exp + 2⟩ _
  apply Dyad.eqv_shift_exp (k1 := 2) (k2 := 2); omega

theorem c0_of_3q_to_one {t : Dyad} (hlo : Dyad.Lt ⟨3, 2⟩ t) (hhi : Dyad.Le t Dyad.one) :
    Dyad.Eqv (c0.fwd t) ⟨2 * t.num - (2 ^ t.exp : Int), t.exp⟩ := by
  unfold c0 comp; dsimp only
  have h1 := genx_of_le_one hhi
  have hdt_gt1 : Dyad.Lt Dyad.one (Dyad.dbl t) :=
    Dyad.lt_trans (by decide : Dyad.Lt Dyad.one ⟨3, 1⟩)
      ((Dyad.lt_congr (by decide : Dyad.Eqv (Dyad.dbl ⟨3, 2⟩) ⟨3, 1⟩) (Dyad.eqv_refl _)).mp (Dyad.dbl_lt_dbl.mpr hlo))
  have hsub_gt_half : Dyad.Lt Dyad.halfOne (Dyad.subOne (Dyad.dbl t)) :=
    (Dyad.lt_congr (by decide : Dyad.Eqv (Dyad.subOne (Dyad.dbl ⟨3, 2⟩)) Dyad.halfOne) (Dyad.eqv_refl _)).mp
      (Dyad.subOne_lt_subOne.mpr (Dyad.dbl_lt_dbl.mpr hlo))
  have hsub_le1 : Dyad.Le (Dyad.subOne (Dyad.dbl t)) Dyad.one :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide : Dyad.Eqv (Dyad.subOne Dyad.two) Dyad.one)).mp
      (Dyad.subOne_le_subOne.mpr (Dyad.dbl_le_two_iff.mpr hhi))
  have h2 : Dyad.Eqv ((lift genx).fwd (genx.fwd t)) (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl t)))) :=
    Dyad.eqv_trans ((isHomeo_lift isHomeo_genx).congr_fwd h1)
      (Dyad.eqv_trans (lift_of_gt_one genx hdt_gt1) (Dyad.addOne_congr (genx_of_le_one hsub_le1)))
  have h2_ge2 : Dyad.Le Dyad.two (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl t)))) := by
    have hd_gt1 : Dyad.Lt Dyad.one (Dyad.dbl (Dyad.subOne (Dyad.dbl t))) :=
      (Dyad.lt_congr (by decide : Dyad.Eqv (Dyad.dbl Dyad.halfOne) Dyad.one) (Dyad.eqv_refl _)).mp
        (Dyad.dbl_lt_dbl.mpr hsub_gt_half)
    exact Dyad.le_of_lt (Dyad.two_lt_addOne_iff.mpr hd_gt1)
  have h3 := Dyad.eqv_trans (isHomeo_genX.congr_fwd h2)
    (Dyad.eqv_trans (genX_of_ge_two h2_ge2) (Dyad.subOne_addOne _))
  have h4 := Dyad.eqv_trans (isHomeo_genX.congr_fwd h3)
    (Dyad.eqv_trans (genX_of_le_two (Dyad.dbl_le_two_iff.mpr hsub_le1)) (Dyad.half_dbl _))
  exact Dyad.eqv_trans h4 (Dyad.subOne_congr (Dyad.dbl_eqv_mul2 t))

theorem fixesGeOne_c0 : FixesGeOne c0 := by
  intro t ht; unfold c0 comp; dsimp only
  have ht0 : Dyad.Lt Dyad.zero t := Dyad.lt_of_lt_of_le (by decide) ht
  have h1 := genx_of_ge_one ht
  have h2 := Dyad.eqv_trans ((isHomeo_lift isHomeo_genx).congr_fwd h1)
    (Dyad.eqv_trans (lift_addOne isHomeo_genx ht0) (Dyad.addOne_congr (genx_of_ge_one ht)))
  have hge2a : Dyad.Le Dyad.two (Dyad.addOne (Dyad.addOne t)) :=
    Dyad.le_of_lt (Dyad.two_lt_addOne_iff.mpr (Dyad.addOne_gt_one ht0))
  have h3 := Dyad.eqv_trans (isHomeo_genX.congr_fwd h2) (Dyad.eqv_trans (genX_of_ge_two hge2a) (Dyad.subOne_addOne _))
  have hge2b : Dyad.Le Dyad.two (Dyad.addOne t) :=
    (Dyad.le_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.addOne_le_addOne.mpr ht)
  exact Dyad.eqv_trans (isHomeo_genX.congr_fwd h3) (Dyad.eqv_trans (genX_of_ge_two hge2b) (Dyad.subOne_addOne t))

attribute [irreducible] genx genX lift c0

theorem fixesGeOne_cAt (k : Nat) : FixesGeOne (cAt k) := fixesGeOne_dOpIter k fixesGeOne_c0
theorem fixesGeOne_bumpBF1 : FixesGeOne bumpBF1 :=
  fixesGeOne_comp (isHomeo_inv isHomeo_c1) (fixesGeOne_cAt 2) (fixesGeOne_inv isHomeo_c1 (fixesGeOne_cAt 1))
theorem fixesGeOne_gBFLW : FixesGeOne gBFLW :=
  fixesGeOne_comp (isHomeo_inv isHomeo_c2) (fixesGeOne_cAt 3) (fixesGeOne_inv isHomeo_c2 (fixesGeOne_cAt 2))

theorem cAt_of_le_pow2Neg_succ (i : Nat) {t : Dyad} (ht0 : Dyad.Lt Dyad.zero t)
    (ht : Dyad.Le t (Dyad.pow2Neg (i + 1))) :
    Dyad.Eqv ((cAt i).fwd t) (Dyad.half t) := by
  have h1 := dOpIter_of_le_pow2Neg i isHomeo_c0 fixesGeOne_c0 ht0 (Dyad.le_trans ht (Dyad.pow2Neg_le_pow2Neg (by omega)))
  have hmul_le : Dyad.Le (Dyad.mulPow2 t i) Dyad.halfOne := by
    have hm := (Dyad.mulPow2_le_iff i).mpr ht
    have hp := Dyad.mulPow2_pow2Neg_eq (i + 1) i (by omega)
    have hsub : i + 1 - i = 1 := by omega
    rw [hsub] at hp
    exact (Dyad.le_congr (Dyad.eqv_refl _) hp).mp hm
  have h2 := Dyad.eqv_trans h1 (Dyad.divPow2_congr i (c0_of_le_half hmul_le))
  have hcomm : Dyad.Eqv (Dyad.divPow2 (Dyad.half (Dyad.mulPow2 t i)) i) (Dyad.half (Dyad.divPow2 (Dyad.mulPow2 t i) i)) := by
    unfold Dyad.divPow2 Dyad.half Dyad.Eqv; dsimp only; rw [Nat.add_right_comm]
  exact Dyad.eqv_trans h2 (Dyad.eqv_trans hcomm (Dyad.half_congr (Dyad.divPow2_mulPow2 t i)))

theorem cAt_of_ge_pow2Neg (i : Nat) {t : Dyad} (ht : Dyad.Le (Dyad.pow2Neg i) t) :
    Dyad.Eqv ((cAt i).fwd t) t :=
  dOpIter_of_ge_pow2Neg i isHomeo_c0 fixesGeOne_c0 ht

theorem conj_cAt_of_lt {i k : Nat} (hik : i < k) :
    BijEqv (conj (cAt k) (cAt i)) (cAt (k + 1)) := by
  intro x hx
  have hci := isHomeo_cAt i; have hck := isHomeo_cAt k
  cases hle : Dyad.leb x (Dyad.pow2Neg (i + 2)) with
  | true =>
    have hx_le := Dyad.leb_true_iff.mp hle
    have hdx_le : Dyad.Le (Dyad.dbl x) (Dyad.pow2Neg (i + 1)) :=
      (Dyad.le_congr (Dyad.eqv_refl _) (by rfl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg (i + 2))) (Dyad.pow2Neg (i + 1)))).mp
        (Dyad.dbl_le_dbl.mpr hx_le)
    have hbwd : Dyad.Eqv ((cAt i).bwd x) (Dyad.dbl x) :=
      isHomeo_bwd_eqv_of_fwd_eqv hci (Dyad.dbl_pos hx)
        (Dyad.eqv_trans (cAt_of_le_pow2Neg_succ i (Dyad.dbl_pos hx) hdx_le) (Dyad.half_dbl x))
    have hck_le : Dyad.Le ((cAt k).fwd (Dyad.dbl x)) (Dyad.pow2Neg (i + 1)) :=
      (Dyad.le_congr (Dyad.eqv_refl _) (cAt_of_ge_pow2Neg k (Dyad.pow2Neg_le_pow2Neg hik))).mp
        (hck.mono_fwd (Dyad.dbl_pos hx) hdx_le)
    have hck_le' : Dyad.Le ((cAt k).fwd ((cAt i).bwd x)) (Dyad.pow2Neg (i + 1)) :=
      (Dyad.le_congr (Dyad.eqv_symm (hck.congr_fwd hbwd)) (Dyad.eqv_refl _)).mp hck_le
    have hfwd := cAt_of_le_pow2Neg_succ i (hck.pos_fwd (hci.pos_bwd hx)) hck_le'
    have hL := Dyad.eqv_trans hfwd (Dyad.half_congr (hck.congr_fwd hbwd))
    exact Dyad.eqv_trans hL (Dyad.eqv_symm (dOp_of_le_half hck (fixesGeOne_cAt k) hx
      (Dyad.le_trans hx_le (Dyad.pow2Neg_le_pow2Neg (by omega)))))
  | false =>
    have hx_gt := Dyad.leb_false_iff.mp hle
    have hci_at := cAt_of_le_pow2Neg_succ i (Dyad.pow2Neg_pos _) (Dyad.le_refl _)
    have hbwd_gt : Dyad.Lt (Dyad.pow2Neg (i + 1)) ((cAt i).bwd x) :=
      (Dyad.lt_congr (isHomeo_bwd_eqv_of_fwd_eqv hci (Dyad.pow2Neg_pos _) hci_at) (Dyad.eqv_refl _)).mp
        (isHomeo_strictMono_bwd hci (Dyad.pow2Neg_pos _) hx_gt)
    have hfixk := cAt_of_ge_pow2Neg k (Dyad.le_trans (Dyad.pow2Neg_le_pow2Neg hik) (Dyad.le_of_lt hbwd_gt))
    have hL := Dyad.eqv_trans (hci.congr_fwd hfixk) (hci.fwd_bwd hx)
    exact Dyad.eqv_trans hL (Dyad.eqv_symm (cAt_of_ge_pow2Neg (k + 1)
      (Dyad.le_trans (Dyad.pow2Neg_le_pow2Neg (by omega)) (Dyad.le_of_lt hx_gt))))

theorem gBFLW_eqv_dOp_bumpBF1 : BijEqv gBFLW (dOp bumpBF1) :=
  eqv_symm (eqv_trans (dOp_comp isHomeo_c2 (isHomeo_inv isHomeo_c1))
    (eqv_comp isHomeo_c3 (isHomeo_dOp (isHomeo_inv isHomeo_c1)) (eqv_refl _) (dOp_inv c1)))

private theorem bflw_group_comm_lemma
    {a0 a1 a2 a3 a4 : DyadBij}
    (ha0 : IsHomeo a0) (ha1 : IsHomeo a1) (ha2 : IsHomeo a2) (ha3 : IsHomeo a3) (ha4 : IsHomeo a4)
    (h10 : BijEqv (conj a1 a0) a2) (h20 : BijEqv (conj a2 a0) a3)
    (h21 : BijEqv (conj a2 a1) a3) (h31 : BijEqv (conj a3 a1) a4)
    (h32 : BijEqv (conj a3 a2) a4) :
    BijEqv (comm (conj (comp a3 a2.inv) a1) (conj (comp a3 a2.inv) (comp a0.inv a1))) (comp a3 a2.inv) := by
  let g := comp a3 a2.inv
  have hg : IsHomeo g := isHomeo_comp ha3 (isHomeo_inv ha2)
  have hu : BijEqv (conj g a1) (comp a4 a3.inv) :=
    eqv_trans (conj_comp ha3 (isHomeo_inv ha2) ha1)
      (eqv_comp ha4 (isHomeo_conj (isHomeo_inv ha2) ha1) h31
        (eqv_trans (conj_inv a2 a1) (eqv_inv (isHomeo_conj ha2 ha1) ha3 h21)))
  have h30i : BijEqv (conj a3 a0.inv) a2 := fun x hx => by
    have h := eqv_symm h20 (a0.fwd x) (ha0.pos_fwd hx)
    exact Dyad.eqv_trans (ha0.congr_bwd (Dyad.eqv_trans h (ha0.congr_fwd (ha2.congr_fwd (ha0.bwd_fwd hx)))))
      (ha0.bwd_fwd (ha2.pos_fwd hx))
  have h20i : BijEqv (conj a2 a0.inv) a1 := fun x hx => by
    have h := eqv_symm h10 (a0.fwd x) (ha0.pos_fwd hx)
    exact Dyad.eqv_trans (ha0.congr_bwd (Dyad.eqv_trans h (ha0.congr_fwd (ha1.congr_fwd (ha0.bwd_fwd hx)))))
      (ha0.bwd_fwd (ha1.pos_fwd hx))
  have hga0i : BijEqv (conj g a0.inv) (comp a2 a1.inv) :=
    eqv_trans (conj_comp ha3 (isHomeo_inv ha2) (isHomeo_inv ha0))
      (eqv_comp ha2 (isHomeo_conj (isHomeo_inv ha2) (isHomeo_inv ha0)) h30i
        (eqv_trans (conj_inv a2 a0.inv) (eqv_inv (isHomeo_conj ha2 (isHomeo_inv ha0)) ha1 h20i)))
  have hv : BijEqv (conj g (comp a0.inv a1)) (comp a3 a1.inv) := by
    have hself : BijEqv (conj a1 a1) a1 := fun x hx => ha1.congr_fwd (ha1.fwd_bwd hx)
    refine eqv_trans (eqv_symm (conj_conj g a0.inv a1)) ?_
    refine eqv_trans (eqv_conj (isHomeo_conj hg (isHomeo_inv ha0)) (isHomeo_comp ha2 (isHomeo_inv ha1)) ha1 ha1 hga0i (eqv_refl a1)) ?_
    exact eqv_trans (conj_comp ha2 (isHomeo_inv ha1) ha1)
      (eqv_comp ha3 (isHomeo_conj (isHomeo_inv ha1) ha1) h21
        (eqv_trans (conj_inv a1 a1) (eqv_inv (isHomeo_conj ha1 ha1) ha1 hself)))
  refine eqv_trans (eqv_comm (isHomeo_conj hg ha1) (isHomeo_comp ha4 (isHomeo_inv ha3))
    (isHomeo_conj hg (isHomeo_comp (isHomeo_inv ha0) ha1)) (isHomeo_comp ha3 (isHomeo_inv ha1)) hu hv) ?_
  have hrelA : ∀ y, Dyad.Lt Dyad.zero y →
      Dyad.Eqv (a1.bwd (a4.fwd (a3.bwd (a1.fwd y)))) (a3.fwd (a2.bwd y)) := by
    have hconj : BijEqv (conj (comp a2.inv a3) a1) (comp a3.inv a4) :=
      eqv_trans (conj_comp (isHomeo_inv ha2) ha3 ha1)
        (eqv_comp (isHomeo_inv ha3) (isHomeo_conj ha3 ha1)
          (eqv_trans (conj_inv a2 a1) (eqv_inv (isHomeo_conj ha2 ha1) ha3 h21)) h31)
    intro y hy
    have hs := hconj (a1.fwd y) (ha1.pos_fwd hy)
    exact Dyad.eqv_trans (ha1.congr_bwd (Dyad.eqv_symm hs))
      (Dyad.eqv_trans (ha1.bwd_fwd (ha3.pos_fwd (ha2.pos_bwd (ha1.pos_bwd (ha1.pos_fwd hy)))))
        (ha3.congr_fwd (ha2.congr_bwd (ha1.bwd_fwd hy))))
  have hrelB : ∀ y, Dyad.Lt Dyad.zero y →
      Dyad.Eqv (a2.bwd (a4.bwd y)) (a3.bwd (a2.bwd y)) := by
    have hinv : BijEqv (conj a3.inv a2) a4.inv :=
      eqv_trans (conj_inv a3 a2) (eqv_inv (isHomeo_conj ha3 ha2) ha4 h32)
    intro y hy
    exact Dyad.eqv_trans (ha2.congr_bwd (Dyad.eqv_symm (hinv y hy))) (ha2.bwd_fwd (ha3.pos_bwd (ha2.pos_bwd hy)))
  intro x hx
  have hs1 : Dyad.Eqv ((comm (comp a4 a3.inv) (comp a3 a1.inv)).fwd x)
      (a1.bwd (a4.fwd (a3.bwd (a1.fwd (a4.bwd (a3.fwd x)))))) :=
    ha1.congr_bwd (ha3.fwd_bwd (ha4.pos_fwd (ha3.pos_bwd (ha1.pos_fwd (ha4.pos_bwd (ha3.pos_fwd hx))))))
  have hs2 := hrelA (a4.bwd (a3.fwd x)) (ha4.pos_bwd (ha3.pos_fwd hx))
  have hs3 := ha3.congr_fwd (hrelB (a3.fwd x) (ha3.pos_fwd hx))
  have hs4 := ha3.fwd_bwd (ha2.pos_bwd (ha3.pos_fwd hx))
  exact Dyad.eqv_trans hs1 (Dyad.eqv_trans hs2 (Dyad.eqv_trans hs3 hs4))

theorem theorem_bflw_commutator_identity :
    BijEqv (comm (conj gBFLW c1) (conj gBFLW (comp c0.inv c1))) gBFLW :=
  bflw_group_comm_lemma isHomeo_c0 isHomeo_c1 isHomeo_c2 isHomeo_c3 isHomeo_c4
    (conj_cAt_of_lt (i := 0) (k := 1) (by omega))
    (conj_cAt_of_lt (i := 0) (k := 2) (by omega))
    (conj_cAt_of_lt (i := 1) (k := 2) (by omega))
    (conj_cAt_of_lt (i := 1) (k := 3) (by omega))
    (conj_cAt_of_lt (i := 2) (k := 3) (by omega))

theorem c1_of_le_quarter {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx : Dyad.Le x Dyad.quarter) :
    Dyad.Eqv (c1.fwd x) (Dyad.half x) := cAt_of_le_pow2Neg_succ 1 hx0 hx

theorem c1_of_quarter_to_3e {x : Dyad} (hlo : Dyad.Lt Dyad.quarter x) (hhi : Dyad.Le x Dyad.threeEighths) :
    Dyad.Eqv (c1.fwd x) ⟨8 * x.num - (2 ^ x.exp : Int), x.exp + 3⟩ := by
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (by decide) hlo
  have h1 := dOp_of_le_half isHomeo_c0 fixesGeOne_c0 hx0 (Dyad.le_trans hhi (by decide))
  have hdlo : Dyad.Lt Dyad.halfOne (Dyad.dbl x) :=
    (Dyad.lt_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.dbl_lt_dbl.mpr hlo)
  have hdhi : Dyad.Le (Dyad.dbl x) ⟨3, 2⟩ :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.dbl_le_dbl.mpr hhi)
  have hc := Dyad.eqv_trans (isHomeo_c0.congr_fwd (Dyad.dbl_eqv_mul2 x))
    (c0_of_half_to_3q ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.dbl_eqv_mul2 x)).mp hdlo)
      ((Dyad.le_congr (Dyad.dbl_eqv_mul2 x) (Dyad.eqv_refl _)).mp hdhi))
  refine Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr hc) ?_)
  apply Dyad.eqv_shift_exp (k1 := 3) (k2 := 3); dsimp only; omega

theorem c1_of_3e_to_half {x : Dyad} (hlo : Dyad.Lt Dyad.threeEighths x) (hhi : Dyad.Le x Dyad.halfOne) :
    Dyad.Eqv (c1.fwd x) ⟨4 * x.num - (2 ^ x.exp : Int), x.exp + 1⟩ := by
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (by decide) hlo
  have h1 := dOp_of_le_half isHomeo_c0 fixesGeOne_c0 hx0 hhi
  have hdlo : Dyad.Lt ⟨3, 2⟩ (Dyad.dbl x) :=
    (Dyad.lt_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.dbl_lt_dbl.mpr hlo)
  have hdhi : Dyad.Le (Dyad.dbl x) Dyad.one := Dyad.dbl_le_one_iff.mpr hhi
  have hc := Dyad.eqv_trans (isHomeo_c0.congr_fwd (Dyad.dbl_eqv_mul2 x))
    (c0_of_3q_to_one ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.dbl_eqv_mul2 x)).mp hdlo)
      ((Dyad.le_congr (Dyad.dbl_eqv_mul2 x) (Dyad.eqv_refl _)).mp hdhi))
  refine Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr hc) ?_)
  apply Dyad.eqv_shift_exp (k1 := 1) (k2 := 1); dsimp only; omega

theorem c2_of_eighth_to_3_16 {x : Dyad} (hlo : Dyad.Lt Dyad.eighth x) (hhi : Dyad.Le x Dyad.threeSixteenths) :
    Dyad.Eqv (c2.fwd x) ⟨16 * x.num - (2 ^ x.exp : Int), x.exp + 4⟩ := by
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (by decide) hlo
  have h1 := dOp_of_le_half isHomeo_c1 (fixesGeOne_cAt 1) hx0 (Dyad.le_trans hhi (by decide))
  have hdlo : Dyad.Lt Dyad.quarter (Dyad.dbl x) :=
    (Dyad.lt_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.dbl_lt_dbl.mpr hlo)
  have hdhi : Dyad.Le (Dyad.dbl x) Dyad.threeEighths :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.dbl_le_dbl.mpr hhi)
  have hc := Dyad.eqv_trans (isHomeo_c1.congr_fwd (Dyad.dbl_eqv_mul2 x))
    (c1_of_quarter_to_3e ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.dbl_eqv_mul2 x)).mp hdlo)
      ((Dyad.le_congr (Dyad.dbl_eqv_mul2 x) (Dyad.eqv_refl _)).mp hdhi))
  refine Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr hc) ?_)
  apply Dyad.eqv_shift_exp (k1 := 4) (k2 := 4); dsimp only; omega

theorem c2_of_3_16_to_quarter {x : Dyad} (hlo : Dyad.Lt Dyad.threeSixteenths x) (hhi : Dyad.Le x Dyad.quarter) :
    Dyad.Eqv (c2.fwd x) ⟨8 * x.num - (2 ^ x.exp : Int), x.exp + 2⟩ := by
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (by decide) hlo
  have h1 := dOp_of_le_half isHomeo_c1 (fixesGeOne_cAt 1) hx0 (Dyad.le_trans hhi (by decide))
  have hdlo : Dyad.Lt Dyad.threeEighths (Dyad.dbl x) :=
    (Dyad.lt_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.dbl_lt_dbl.mpr hlo)
  have hdhi : Dyad.Le (Dyad.dbl x) Dyad.halfOne :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.dbl_le_dbl.mpr hhi)
  have hc := Dyad.eqv_trans (isHomeo_c1.congr_fwd (Dyad.dbl_eqv_mul2 x))
    (c1_of_3e_to_half ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.dbl_eqv_mul2 x)).mp hdlo)
      ((Dyad.le_congr (Dyad.dbl_eqv_mul2 x) (Dyad.eqv_refl _)).mp hdhi))
  refine Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr hc) ?_)
  apply Dyad.eqv_shift_exp (k1 := 2) (k2 := 2); dsimp only; omega

theorem c3_of_1_16_to_3_32 {x : Dyad} (hlo : Dyad.Lt ⟨1, 4⟩ x) (hhi : Dyad.Le x ⟨3, 5⟩) :
    Dyad.Eqv (c3.fwd x) ⟨32 * x.num - (2 ^ x.exp : Int), x.exp + 5⟩ := by
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (by decide) hlo
  have h1 := dOp_of_le_half isHomeo_c2 (fixesGeOne_cAt 2) hx0 (Dyad.le_trans hhi (by decide))
  have hdlo : Dyad.Lt Dyad.eighth (Dyad.dbl x) :=
    (Dyad.lt_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.dbl_lt_dbl.mpr hlo)
  have hdhi : Dyad.Le (Dyad.dbl x) Dyad.threeSixteenths :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.dbl_le_dbl.mpr hhi)
  have hc := Dyad.eqv_trans (isHomeo_c2.congr_fwd (Dyad.dbl_eqv_mul2 x))
    (c2_of_eighth_to_3_16 ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.dbl_eqv_mul2 x)).mp hdlo)
      ((Dyad.le_congr (Dyad.dbl_eqv_mul2 x) (Dyad.eqv_refl _)).mp hdhi))
  refine Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr hc) ?_)
  apply Dyad.eqv_shift_exp (k1 := 5) (k2 := 5); dsimp only; omega

theorem c3_of_3_32_to_eighth {x : Dyad} (hlo : Dyad.Lt ⟨3, 5⟩ x) (hhi : Dyad.Le x Dyad.eighth) :
    Dyad.Eqv (c3.fwd x) ⟨16 * x.num - (2 ^ x.exp : Int), x.exp + 3⟩ := by
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (by decide) hlo
  have h1 := dOp_of_le_half isHomeo_c2 (fixesGeOne_cAt 2) hx0 (Dyad.le_trans hhi (by decide))
  have hdlo : Dyad.Lt Dyad.threeSixteenths (Dyad.dbl x) :=
    (Dyad.lt_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.dbl_lt_dbl.mpr hlo)
  have hdhi : Dyad.Le (Dyad.dbl x) Dyad.quarter :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.dbl_le_dbl.mpr hhi)
  have hc := Dyad.eqv_trans (isHomeo_c2.congr_fwd (Dyad.dbl_eqv_mul2 x))
    (c2_of_3_16_to_quarter ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.dbl_eqv_mul2 x)).mp hdlo)
      ((Dyad.le_congr (Dyad.dbl_eqv_mul2 x) (Dyad.eqv_refl _)).mp hdhi))
  refine Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr hc) ?_)
  apply Dyad.eqv_shift_exp (k1 := 3) (k2 := 3); dsimp only; omega

theorem bumpBF1_of_eighth_to_quarter {x : Dyad} (hlo : Dyad.Lt Dyad.eighth x) (hhi : Dyad.Le x Dyad.quarter) :
    Dyad.Eqv (bumpBF1.fwd x) ⟨16 * x.num - (2 ^ x.exp : Int), x.exp + 3⟩ := by
  unfold bumpBF1 comp inv; dsimp only
  let y : Dyad := ⟨16 * x.num - (2 ^ x.exp : Int), x.exp + 3⟩
  cases hmid : Dyad.leb x Dyad.threeSixteenths with
  | true =>
    have hx3 := Dyad.leb_true_iff.mp hmid
    have hc2 := c2_of_eighth_to_3_16 hlo hx3
    have hy0 : Dyad.Lt Dyad.zero y := by
      have hpe := Dyad.pow2_pos_int x.exp
      unfold Dyad.Lt Dyad.eighth at hlo; unfold y Dyad.Lt Dyad.zero; dsimp only at *
      have h23 : (2 ^ 3 : Int) = 8 := rfl; rw [h23] at hlo; simp at hlo ⊢; omega
    have hyq : Dyad.Le y Dyad.quarter := by
      unfold Dyad.Le Dyad.threeSixteenths at hx3; unfold y Dyad.Le Dyad.quarter; dsimp only at *
      rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl; have h24 : (2 ^ 4 : Int) = 16 := rfl
      rw [h24] at hx3; rw [h22, h23]; omega
    exact Dyad.eqv_trans (isHomeo_c1.congr_bwd hc2)
      (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 hy0 (c1_of_le_quarter hy0 hyq))
  | false =>
    have hx3 := Dyad.leb_false_iff.mp hmid
    have hc2 := c2_of_3_16_to_quarter hx3 hhi
    have hyq : Dyad.Lt Dyad.quarter y := by
      unfold Dyad.Lt Dyad.threeSixteenths at hx3; unfold y Dyad.Lt Dyad.quarter; dsimp only at *
      rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl; have h24 : (2 ^ 4 : Int) = 16 := rfl
      rw [h24] at hx3; rw [h22, h23]; omega
    have hy3e : Dyad.Le y Dyad.threeEighths := by
      unfold Dyad.Le Dyad.quarter at hhi; unfold y Dyad.Le Dyad.threeEighths; dsimp only at *
      rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
      rw [h22] at hhi; rw [h23]; omega
    have hc1y : Dyad.Eqv (c1.fwd y) ⟨8 * x.num - (2 ^ x.exp : Int), x.exp + 2⟩ := by
      refine Dyad.eqv_trans (c1_of_quarter_to_3e hyq hy3e) ?_
      change Dyad.Eqv ⟨8 * (16 * x.num - (2 ^ x.exp : Int)) - (2 ^ (x.exp + 3) : Int), x.exp + 3 + 3⟩ _
      rw [Int.pow_add]; have h23 : (2 ^ 3 : Int) = 8 := rfl; rw [h23]
      have hexp : x.exp + 3 + 3 = x.exp + 6 := by omega
      rw [hexp]; apply Dyad.eqv_shift_exp (k1 := 6) (k2 := 2); dsimp only; omega
    exact Dyad.eqv_trans (isHomeo_c1.congr_bwd hc2)
      (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (Dyad.lt_trans (by decide) hyq) hc1y)

theorem gBFLW_at_eighth : Dyad.Eqv (gBFLW.fwd Dyad.eighth) Dyad.threeSixteenths := by
  have h1 := gBFLW_eqv_dOp_bumpBF1 Dyad.eighth (by decide)
  have h2 := dOp_of_le_half isHomeo_bumpBF1 fixesGeOne_bumpBF1 (by decide : Dyad.Lt Dyad.zero Dyad.eighth) (by decide)
  have h3 := bumpBF1_of_eighth_to_quarter (by decide : Dyad.Lt Dyad.eighth Dyad.quarter) (Dyad.le_refl _)
  refine Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans (Dyad.half_congr (Dyad.eqv_trans (isHomeo_bumpBF1.congr_fwd (by decide : Dyad.Eqv (Dyad.dbl Dyad.eighth) Dyad.quarter)) h3)) ?_))
  decide

theorem gBFLW_inv_at_eighth : Dyad.Eqv (gBFLW.bwd Dyad.eighth) ⟨3, 5⟩ := by
  apply isHomeo_bwd_eqv_of_fwd_eqv isHomeo_gBFLW (by decide)
  have h1 := gBFLW_eqv_dOp_bumpBF1 ⟨3, 5⟩ (by decide)
  have h2 := dOp_of_le_half isHomeo_bumpBF1 fixesGeOne_bumpBF1 (by decide : Dyad.Lt Dyad.zero ⟨3, 5⟩) (by decide)
  have h3 := bumpBF1_of_eighth_to_quarter (by decide : Dyad.Lt Dyad.eighth Dyad.threeSixteenths) (by decide)
  refine Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans (Dyad.half_congr (Dyad.eqv_trans (isHomeo_bumpBF1.congr_fwd (by decide : Dyad.Eqv (Dyad.dbl ⟨3, 5⟩) Dyad.threeSixteenths)) h3)) ?_))
  decide

def toJ (t : Dyad) : Dyad := ⟨(2 ^ t.exp : Int) + t.num, t.exp + 2⟩
def fromJ (x : Dyad) : Dyad := ⟨4 * x.num - (2 ^ x.exp : Int), x.exp⟩

theorem toJ_congr {a b : Dyad} (h : Dyad.Eqv a b) : Dyad.Eqv (toJ a) (toJ b) := by
  unfold toJ Dyad.Eqv at *; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have h22 : (2 ^ 2 : Int) = 4 := rfl; rw [h22]
  have e1 : (2 ^ a.exp : Int) * ((2 ^ b.exp : Int) * 4) = (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * 4) := by ac_rfl
  have e2 : a.num * ((2 ^ b.exp : Int) * 4) = b.num * ((2 ^ a.exp : Int) * 4) := by
    rw [← Int.mul_assoc, h, Int.mul_assoc]
  rw [e1, e2]

theorem fromJ_congr {a b : Dyad} (h : Dyad.Eqv a b) : Dyad.Eqv (fromJ a) (fromJ b) := by
  unfold fromJ Dyad.Eqv at *; dsimp only
  rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc, h, ← Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem fromJ_toJ (t : Dyad) : Dyad.Eqv (fromJ (toJ t)) t := by
  unfold fromJ toJ; dsimp only
  rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; rw [h22]
  apply Dyad.eqv_shift_exp (k1 := 2) (k2 := 0); dsimp only; omega

theorem toJ_fromJ (x : Dyad) : Dyad.Eqv (toJ (fromJ x)) x := by
  unfold toJ fromJ; dsimp only
  apply Dyad.eqv_shift_exp (k1 := 2) (k2 := 0); dsimp only; omega

theorem fromJ_pos_iff {x : Dyad} : Dyad.Lt Dyad.zero (fromJ x) ↔ Dyad.Lt Dyad.quarter x := by
  unfold fromJ Dyad.Lt Dyad.zero Dyad.quarter; dsimp only
  have h22 : (2 ^ 2 : Int) = 4 := rfl; rw [h22]; simp only [Int.pow_zero, Int.zero_mul, Int.mul_one, Int.one_mul]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem fromJ_le_one_iff {x : Dyad} : Dyad.Le (fromJ x) Dyad.one ↔ Dyad.Le x Dyad.halfOne := by
  unfold fromJ Dyad.Le Dyad.one Dyad.halfOne; dsimp only
  have h21 : (2 ^ 1 : Int) = 2 := rfl; rw [h21]; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem toJ_bounds {t : Dyad} (ht0 : Dyad.Lt Dyad.zero t) (ht1 : Dyad.Le t Dyad.one) :
    Dyad.Lt Dyad.quarter (toJ t) ∧ Dyad.Le (toJ t) Dyad.halfOne :=
  ⟨fromJ_pos_iff.mp ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (fromJ_toJ t))).mp ht0),
   fromJ_le_one_iff.mp ((Dyad.le_congr (Dyad.eqv_symm (fromJ_toJ t)) (Dyad.eqv_refl _)).mp ht1)⟩

theorem toJ_le_iff {a b : Dyad} : Dyad.Le (toJ a) (toJ b) ↔ Dyad.Le a b := by
  unfold toJ Dyad.Le; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have h22 : (2 ^ 2 : Int) = 4 := rfl; rw [h22]
  have e1 : (2 ^ a.exp : Int) * ((2 ^ b.exp : Int) * 4) = (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * 4) := by ac_rfl
  rw [e1, ← Int.mul_assoc a.num, ← Int.mul_assoc b.num]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem fromJ_le_iff {a b : Dyad} : Dyad.Le (fromJ a) (fromJ b) ↔ Dyad.Le a b := by
  rw [← toJ_le_iff]; exact Dyad.le_congr (toJ_fromJ a) (toJ_fromJ b)

def scaleToJ (f : DyadBij) : DyadBij :=
  ⟨fun x => if Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne then toJ (f.fwd (fromJ x)) else x,
   fun x => if Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne then toJ (f.bwd (fromJ x)) else x⟩

theorem isHomeo_scaleToJ {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f) : IsHomeo (scaleToJ f) where
  congr_fwd := by
    intro x y hxy; unfold scaleToJ; dsimp only
    have hiff : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) =
                (Dyad.ltb Dyad.quarter y && Dyad.leb y Dyad.halfOne) := by
      have h1 : Dyad.ltb Dyad.quarter x = Dyad.ltb Dyad.quarter y := by
        cases hx : Dyad.ltb Dyad.quarter x <;> cases hy : Dyad.ltb Dyad.quarter y
        · rfl
        · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hxy)).mp (Dyad.ltb_true_iff.mp hy)) (Dyad.ltb_false_iff.mp hx)))
        · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le ((Dyad.lt_congr (Dyad.eqv_refl _) hxy).mp (Dyad.ltb_true_iff.mp hx)) (Dyad.ltb_false_iff.mp hy)))
        · rfl
      have h2 : Dyad.leb x Dyad.halfOne = Dyad.leb y Dyad.halfOne := by
        cases hx : Dyad.leb x Dyad.halfOne <;> cases hy : Dyad.leb y Dyad.halfOne
        · rfl
        · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx) ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
        · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy) ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
        · rfl
      rw [h1, h2]
    rw [hiff]; cases (Dyad.ltb Dyad.quarter y && Dyad.leb y Dyad.halfOne) with
    | true => exact toJ_congr (hf.congr_fwd (fromJ_congr hxy))
    | false => exact hxy
  congr_bwd := by
    intro x y hxy; unfold scaleToJ; dsimp only
    have hiff : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) =
                (Dyad.ltb Dyad.quarter y && Dyad.leb y Dyad.halfOne) := by
      have h1 : Dyad.ltb Dyad.quarter x = Dyad.ltb Dyad.quarter y := by
        cases hx : Dyad.ltb Dyad.quarter x <;> cases hy : Dyad.ltb Dyad.quarter y
        · rfl
        · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hxy)).mp (Dyad.ltb_true_iff.mp hy)) (Dyad.ltb_false_iff.mp hx)))
        · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le ((Dyad.lt_congr (Dyad.eqv_refl _) hxy).mp (Dyad.ltb_true_iff.mp hx)) (Dyad.ltb_false_iff.mp hy)))
        · rfl
      have h2 : Dyad.leb x Dyad.halfOne = Dyad.leb y Dyad.halfOne := by
        cases hx : Dyad.leb x Dyad.halfOne <;> cases hy : Dyad.leb y Dyad.halfOne
        · rfl
        · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx) ((Dyad.le_congr (Dyad.eqv_symm hxy) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hy))))
        · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy) ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
        · rfl
      rw [h1, h2]
    rw [hiff]; cases (Dyad.ltb Dyad.quarter y && Dyad.leb y Dyad.halfOne) with
    | true => exact toJ_congr (hf.congr_bwd (fromJ_congr hxy))
    | false => exact hxy
  bwd_fwd := by
    intro x _; unfold scaleToJ; dsimp only
    cases h : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) with
    | false => simp only [h, Bool.false_eq_true, ite_false]; exact Dyad.eqv_refl _
    | true =>
      rcases Bool.and_eq_true _ _ |>.mp h with ⟨hlo, hhi⟩
      have hfp := fromJ_pos_iff.mpr (Dyad.ltb_true_iff.mp hlo)
      have hfl := fromJ_le_one_iff.mpr (Dyad.leb_true_iff.mp hhi)
      have htb := toJ_bounds (hf.pos_fwd hfp) (fixesGeOne_fwd_le_one hf hfix hfp hfl)
      have hin : (Dyad.ltb Dyad.quarter (toJ (f.fwd (fromJ x))) && Dyad.leb (toJ (f.fwd (fromJ x))) Dyad.halfOne) = true :=
        Bool.and_eq_true _ _ |>.mpr ⟨Dyad.ltb_true_iff.mpr htb.1, Dyad.leb_true_iff.mpr htb.2⟩
      simp only [ite_true, hin]
      exact Dyad.eqv_trans (toJ_congr (Dyad.eqv_trans (hf.congr_bwd (fromJ_toJ _)) (hf.bwd_fwd hfp))) (toJ_fromJ x)
  fwd_bwd := by
    intro x _; unfold scaleToJ; dsimp only
    cases h : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) with
    | false => simp only [h, Bool.false_eq_true, ite_false]; exact Dyad.eqv_refl _
    | true =>
      rcases Bool.and_eq_true _ _ |>.mp h with ⟨hlo, hhi⟩
      have hfp := fromJ_pos_iff.mpr (Dyad.ltb_true_iff.mp hlo)
      have hfl := fromJ_le_one_iff.mpr (Dyad.leb_true_iff.mp hhi)
      have htb := toJ_bounds (hf.pos_bwd hfp) (fixesGeOne_fwd_le_one (isHomeo_inv hf) (fixesGeOne_inv hf hfix) hfp hfl)
      have hin : (Dyad.ltb Dyad.quarter (toJ (f.bwd (fromJ x))) && Dyad.leb (toJ (f.bwd (fromJ x))) Dyad.halfOne) = true :=
        Bool.and_eq_true _ _ |>.mpr ⟨Dyad.ltb_true_iff.mpr htb.1, Dyad.leb_true_iff.mpr htb.2⟩
      simp only [ite_true, hin]
      exact Dyad.eqv_trans (toJ_congr (Dyad.eqv_trans (hf.congr_fwd (fromJ_toJ _)) (hf.fwd_bwd hfp))) (toJ_fromJ x)
  pos_fwd := by
    intro x hx; unfold scaleToJ; dsimp only
    cases h : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) with
    | false => simp only [Bool.false_eq_true, ite_false]; exact hx
    | true =>
      simp only [ite_true]
      rcases Bool.and_eq_true _ _ |>.mp h with ⟨hlo, hhi⟩
      have hfp := fromJ_pos_iff.mpr (Dyad.ltb_true_iff.mp hlo)
      have hfl := fromJ_le_one_iff.mpr (Dyad.leb_true_iff.mp hhi)
      exact Dyad.lt_trans (by decide) (toJ_bounds (hf.pos_fwd hfp) (fixesGeOne_fwd_le_one hf hfix hfp hfl)).1
  pos_bwd := by
    intro x hx; unfold scaleToJ; dsimp only
    cases h : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) with
    | false => simp only [Bool.false_eq_true, ite_false]; exact hx
    | true =>
      simp only [ite_true]
      rcases Bool.and_eq_true _ _ |>.mp h with ⟨hlo, hhi⟩
      have hfp := fromJ_pos_iff.mpr (Dyad.ltb_true_iff.mp hlo)
      have hfl := fromJ_le_one_iff.mpr (Dyad.leb_true_iff.mp hhi)
      exact Dyad.lt_trans (by decide) (toJ_bounds (hf.pos_bwd hfp) (fixesGeOne_fwd_le_one (isHomeo_inv hf) (fixesGeOne_inv hf hfix) hfp hfl)).1
  mono_fwd := by
    intro x y _ hxy; unfold scaleToJ; dsimp only
    cases hx : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) with
    | true =>
      rcases Bool.and_eq_true _ _ |>.mp hx with ⟨hxlo, hxhi⟩
      have hfxp := fromJ_pos_iff.mpr (Dyad.ltb_true_iff.mp hxlo)
      have hfxl := fromJ_le_one_iff.mpr (Dyad.leb_true_iff.mp hxhi)
      have hxtb := toJ_bounds (hf.pos_fwd hfxp) (fixesGeOne_fwd_le_one hf hfix hfxp hfxl)
      cases hy : (Dyad.ltb Dyad.quarter y && Dyad.leb y Dyad.halfOne) with
      | true => simp only [ite_true]; exact toJ_le_iff.mpr (hf.mono_fwd hfxp (fromJ_le_iff.mpr hxy))
      | false =>
        simp only [ite_true, Bool.false_eq_true, ite_false]
        have hylt : Dyad.ltb Dyad.quarter y = true := Dyad.ltb_true_iff.mpr (Dyad.lt_of_lt_of_le (Dyad.ltb_true_iff.mp hxlo) hxy)
        rw [hylt, Bool.true_and] at hy
        exact Dyad.le_trans hxtb.2 (Dyad.le_of_lt (Dyad.leb_false_iff.mp hy))
    | false =>
      cases hy : (Dyad.ltb Dyad.quarter y && Dyad.leb y Dyad.halfOne) with
      | false => simp only [Bool.false_eq_true, ite_false]; exact hxy
      | true =>
        simp only [Bool.false_eq_true, ite_false, ite_true]
        rcases Bool.and_eq_true _ _ |>.mp hy with ⟨hylo, hyhi⟩
        have hfyp := fromJ_pos_iff.mpr (Dyad.ltb_true_iff.mp hylo)
        have hfyl := fromJ_le_one_iff.mpr (Dyad.leb_true_iff.mp hyhi)
        have hytb := toJ_bounds (hf.pos_fwd hfyp) (fixesGeOne_fwd_le_one hf hfix hfyp hfyl)
        have hxle : Dyad.Le x Dyad.halfOne := Dyad.le_trans hxy (Dyad.leb_true_iff.mp hyhi)
        rw [Dyad.leb_true_iff.mpr hxle, Bool.and_true] at hx
        exact Dyad.le_trans (Dyad.ltb_false_iff.mp hx) (Dyad.le_of_lt hytb.1)

theorem scaleToJ_fixesOutside {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f) :
    FixesOutside Dyad.quarter Dyad.halfOne (scaleToJ f) := by
  intro x _ hor; unfold scaleToJ; dsimp only
  cases hor with
  | inl hle => rw [Dyad.ltb_false_iff.mpr hle, Bool.false_and]; exact Dyad.eqv_refl _
  | inr hge =>
    cases hgt : Dyad.leb x Dyad.halfOne with
    | false => rw [Bool.and_false]; exact Dyad.eqv_refl _
    | true =>
      have heq : Dyad.Eqv x Dyad.halfOne := Dyad.le_antisymm_eqv (Dyad.leb_true_iff.mp hgt) hge
      cases hq : Dyad.ltb Dyad.quarter x with
      | false => rw [Bool.false_and]; exact Dyad.eqv_refl _
      | true =>
        simp only [Bool.and_true, ite_true]
        have hfx : Dyad.Eqv (fromJ x) Dyad.one := Dyad.eqv_trans (fromJ_congr heq) (by decide)
        exact Dyad.eqv_trans (toJ_congr (Dyad.eqv_trans (hf.congr_fwd hfx) (hfix Dyad.one (Dyad.le_refl _))))
          (Dyad.eqv_trans (by decide) (Dyad.eqv_symm heq))

theorem scaleToJ_fixesAboveHalf {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f) :
    FixesAboveHalf (scaleToJ f) := fun x hx =>
  scaleToJ_fixesOutside hf hfix x (Dyad.lt_of_lt_of_le (by decide) hx) (Or.inr hx)

theorem scaleToJ_fixesGeOne {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f) :
    FixesGeOne (scaleToJ f) := fixesGeOne_of_fixesAboveHalf (scaleToJ_fixesAboveHalf hf hfix)

theorem scaleToJ_hom_inv (f : DyadBij) : BijEqv (scaleToJ f.inv) (scaleToJ f).inv :=
  fun _ _ => Dyad.eqv_refl _

theorem scaleToJ_hom_comp {u v : DyadBij} (hu : IsHomeo u) (hufix : FixesGeOne u) (hv : IsHomeo v) :
    BijEqv (scaleToJ (comp u v)) (comp (scaleToJ u) (scaleToJ v)) := by
  intro x _; unfold scaleToJ comp; dsimp only
  cases h : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) with
  | false => simp only [h, Bool.false_eq_true, ite_false]; exact Dyad.eqv_refl _
  | true =>
    rcases Bool.and_eq_true _ _ |>.mp h with ⟨hlo, hhi⟩
    have hfp := fromJ_pos_iff.mpr (Dyad.ltb_true_iff.mp hlo)
    have hfl := fromJ_le_one_iff.mpr (Dyad.leb_true_iff.mp hhi)
    have htb := toJ_bounds (hu.pos_fwd hfp) (fixesGeOne_fwd_le_one hu hufix hfp hfl)
    have hin : (Dyad.ltb Dyad.quarter (toJ (u.fwd (fromJ x))) && Dyad.leb (toJ (u.fwd (fromJ x))) Dyad.halfOne) = true :=
      Bool.and_eq_true _ _ |>.mpr ⟨Dyad.ltb_true_iff.mpr htb.1, Dyad.leb_true_iff.mpr htb.2⟩
    simp only [ite_true, hin]
    exact Dyad.eqv_symm (toJ_congr (hv.congr_fwd (fromJ_toJ _)))

theorem scaleToJ_congr {u v : DyadBij} (h : BijEqv u v) : BijEqv (scaleToJ u) (scaleToJ v) := by
  intro x _; unfold scaleToJ; dsimp only
  cases hx : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) with
  | false => exact Dyad.eqv_refl _
  | true =>
    rcases Bool.and_eq_true _ _ |>.mp hx with ⟨hlo, _⟩
    exact toJ_congr (h (fromJ x) (fromJ_pos_iff.mpr (Dyad.ltb_true_iff.mp hlo)))

theorem scaleToJ_hom_conj {u v : DyadBij} (hu : IsHomeo u) (hufix : FixesGeOne u)
    (hv : IsHomeo v) (hvfix : FixesGeOne v) :
    BijEqv (scaleToJ (conj u v)) (conj (scaleToJ u) (scaleToJ v)) := by
  have hvi := isHomeo_inv hv; have hvifix := fixesGeOne_inv hv hvfix
  refine eqv_trans (scaleToJ_hom_comp (isHomeo_comp hvi hu) (fixesGeOne_comp hu hvifix hufix) hv) ?_
  exact eqv_comp (isHomeo_comp (isHomeo_inv (isHomeo_scaleToJ hv hvfix)) (isHomeo_scaleToJ hu hufix))
    (isHomeo_scaleToJ hv hvfix)
    (eqv_trans (scaleToJ_hom_comp hvi hvifix hu)
      (eqv_comp (isHomeo_inv (isHomeo_scaleToJ hv hvfix)) (isHomeo_scaleToJ hu hufix) (scaleToJ_hom_inv v) (eqv_refl _)))
    (eqv_refl _)

theorem scaleToJ_hom_comm {u v : DyadBij} (hu : IsHomeo u) (hufix : FixesGeOne u)
    (hv : IsHomeo v) (hvfix : FixesGeOne v) :
    BijEqv (scaleToJ (comm u v)) (comm (scaleToJ u) (scaleToJ v)) := by
  have hui := isHomeo_inv hu; have hvi := isHomeo_inv hv
  have huifix := fixesGeOne_inv hu hufix; have hvifix := fixesGeOne_inv hv hvfix
  have hsu := isHomeo_scaleToJ hu hufix; have hsv := isHomeo_scaleToJ hv hvfix
  refine eqv_trans (scaleToJ_hom_comp (isHomeo_comp hui hvi) (fixesGeOne_comp hvi huifix hvifix) (isHomeo_comp hu hv)) ?_
  exact eqv_comp (isHomeo_comp (isHomeo_inv hsu) (isHomeo_inv hsv)) (isHomeo_scaleToJ (isHomeo_comp hu hv) (fixesGeOne_comp hv hufix hvfix))
    (eqv_trans (scaleToJ_hom_comp hui huifix hvi)
      (eqv_comp (isHomeo_inv hsu) (isHomeo_scaleToJ hvi hvifix) (scaleToJ_hom_inv u) (scaleToJ_hom_inv v)))
    (scaleToJ_hom_comp hu hufix hv)

def bJ : DyadBij := comp (comp c1 c1) (comp c2.inv c1.inv)
def dJ : DyadBij := comp c1 (comp (comp c2 c2) (comp c3.inv (comp c2.inv c1.inv)))
def eJ : DyadBij := conj dJ bJ
def GJ : DyadBij := comp (conj eJ bJ) eJ.inv
def hRead : DyadBij := comp (comp (comp c1 c2) c3) (comp (comp c1.inv c1.inv) c0.inv)

theorem isHomeo_bJ : IsHomeo bJ :=
  isHomeo_comp (isHomeo_comp isHomeo_c1 isHomeo_c1) (isHomeo_comp (isHomeo_inv isHomeo_c2) (isHomeo_inv isHomeo_c1))
theorem isHomeo_dJ : IsHomeo dJ :=
  isHomeo_comp isHomeo_c1 (isHomeo_comp (isHomeo_comp isHomeo_c2 isHomeo_c2)
    (isHomeo_comp (isHomeo_inv isHomeo_c3) (isHomeo_comp (isHomeo_inv isHomeo_c2) (isHomeo_inv isHomeo_c1))))
theorem isHomeo_eJ : IsHomeo eJ := isHomeo_conj isHomeo_dJ isHomeo_bJ
theorem isHomeo_GJ : IsHomeo GJ := isHomeo_comp (isHomeo_conj isHomeo_eJ isHomeo_bJ) (isHomeo_inv isHomeo_eJ)
theorem isHomeo_hRead : IsHomeo hRead :=
  isHomeo_comp (isHomeo_comp (isHomeo_comp isHomeo_c1 isHomeo_c2) isHomeo_c3)
    (isHomeo_comp (isHomeo_comp (isHomeo_inv isHomeo_c1) (isHomeo_inv isHomeo_c1)) (isHomeo_inv isHomeo_c0))

theorem bJ_eqv_scaleToJ_c0 : BijEqv bJ (scaleToJ c0) := by
  intro x hx
  cases hgt_half : Dyad.leb x Dyad.halfOne with
  | false =>
    have hge := Dyad.le_of_lt (Dyad.leb_false_iff.mp hgt_half)
    have h1 := cAt_of_ge_pow2Neg 1 hge
    have h2 := cAt_of_ge_pow2Neg 2 (Dyad.le_trans (by decide) hge)
    have hL : Dyad.Eqv (bJ.fwd x) x := by
      unfold bJ comp inv; dsimp only
      refine Dyad.eqv_trans (isHomeo_c1.congr_bwd (isHomeo_c2.congr_bwd (isHomeo_c1.congr_fwd h1))) ?_
      refine Dyad.eqv_trans (isHomeo_c1.congr_bwd (isHomeo_c2.congr_bwd h1)) ?_
      refine Dyad.eqv_trans (isHomeo_c1.congr_bwd (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c2 hx h2)) ?_
      exact isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 hx h1
    exact Dyad.eqv_trans hL (Dyad.eqv_symm (scaleToJ_fixesAboveHalf isHomeo_c0 fixesGeOne_c0 x hge))
  | true =>
    have hxh := Dyad.leb_true_iff.mp hgt_half
    cases hle_q : Dyad.leb x Dyad.quarter with
    | true =>
      have hxq := Dyad.leb_true_iff.mp hle_q
      have h1 := c1_of_le_quarter hx hxq
      have h2 := c1_of_le_quarter (Dyad.half_pos hx) (Dyad.le_trans (Dyad.half_le_half.mpr hxq) (by decide))
      have h3 := cAt_of_le_pow2Neg_succ 2 (Dyad.half_pos hx) (Dyad.le_trans (Dyad.half_le_half.mpr hxq) (by decide))
      have hL : Dyad.Eqv (bJ.fwd x) x := by
        unfold bJ comp inv; dsimp only
        refine Dyad.eqv_trans (isHomeo_c1.congr_bwd (isHomeo_c2.congr_bwd (Dyad.eqv_trans (isHomeo_c1.congr_fwd h1) h2))) ?_
        refine Dyad.eqv_trans (isHomeo_c1.congr_bwd (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c2 (Dyad.half_pos hx) h3)) ?_
        exact isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 hx h1
      exact Dyad.eqv_trans hL (Dyad.eqv_symm (scaleToJ_fixesOutside isHomeo_c0 fixesGeOne_c0 x hx (Or.inl hxq)))
    | false =>
      have hxq := Dyad.leb_false_iff.mp hle_q
      have hin : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) = true :=
        Bool.and_eq_true _ _ |>.mpr ⟨Dyad.ltb_true_iff.mpr hxq, hgt_half⟩
      cases hle_3e : Dyad.leb x Dyad.threeEighths with
      | true =>
        have hx3e := Dyad.leb_true_iff.mp hle_3e
        have s1 := c1_of_quarter_to_3e hxq hx3e
        let y1 : Dyad := ⟨8 * x.num - (2 ^ x.exp : Int), x.exp + 3⟩
        have hy1_pos : Dyad.Lt Dyad.zero y1 := by
          have hpe := Dyad.pow2_pos_int x.exp
          unfold Dyad.Lt Dyad.quarter at hxq; unfold y1 Dyad.Lt Dyad.zero; dsimp only at *
          have h22 : (2 ^ 2 : Int) = 4 := rfl; rw [h22] at hxq; simp at hxq ⊢; omega
        have hy1_leq : Dyad.Le y1 Dyad.quarter := by
          unfold Dyad.Le Dyad.threeEighths at hx3e; unfold y1 Dyad.Le Dyad.quarter; dsimp only at *
          rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
          rw [h23] at hx3e ⊢; rw [h22]; omega
        have s2 : Dyad.Eqv (c1.fwd (c1.fwd x)) ⟨8 * x.num - (2 ^ x.exp : Int), x.exp + 4⟩ :=
          Dyad.eqv_trans (isHomeo_c1.congr_fwd s1) (c1_of_le_quarter hy1_pos hy1_leq)
        have hhalf_gt : Dyad.Lt Dyad.eighth (Dyad.half x) :=
          (Dyad.lt_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.half_lt_half.mpr hxq)
        have hhalf_le : Dyad.Le (Dyad.half x) Dyad.threeSixteenths :=
          (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.half_le_half.mpr hx3e)
        have hc2_eq : Dyad.Eqv (c2.fwd (Dyad.half x)) ⟨8 * x.num - (2 ^ x.exp : Int), x.exp + 4⟩ := by
          refine Dyad.eqv_trans (c2_of_eighth_to_3_16 hhalf_gt hhalf_le) ?_
          change Dyad.Eqv ⟨16 * x.num - (2 ^ (x.exp + 1) : Int), x.exp + 1 + 4⟩ _
          rw [Int.pow_succ]; have hexp : x.exp + 1 + 4 = x.exp + 5 := by omega
          rw [hexp]; apply Dyad.eqv_shift_exp (k1 := 5) (k2 := 4); dsimp only; omega
        have s3 : Dyad.Eqv (c2.bwd (c1.fwd (c1.fwd x))) (Dyad.half x) :=
          Dyad.eqv_trans (isHomeo_c2.congr_bwd s2) (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c2 (Dyad.half_pos hx) hc2_eq)
        let res : Dyad := ⟨4 * x.num + (2 ^ x.exp : Int), x.exp + 3⟩
        have hres_gtq : Dyad.Lt Dyad.quarter res := by
          unfold Dyad.Lt Dyad.quarter at hxq; unfold res Dyad.Lt Dyad.quarter; dsimp only at *
          rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
          rw [h22] at hxq ⊢; rw [h23]; omega
        have hres_le3e : Dyad.Le res Dyad.threeEighths := by
          have hpe := Dyad.pow2_pos_int x.exp
          unfold Dyad.Le Dyad.threeEighths at hx3e; unfold res Dyad.Le Dyad.threeEighths; dsimp only at *
          rw [Int.pow_add]; have h23 : (2 ^ 3 : Int) = 8 := rfl; rw [h23] at *; omega
        have hc1_res : Dyad.Eqv (c1.fwd res) (Dyad.half x) := by
          refine Dyad.eqv_trans (c1_of_quarter_to_3e hres_gtq hres_le3e) ?_
          change Dyad.Eqv ⟨8 * (4 * x.num + (2 ^ x.exp : Int)) - (2 ^ (x.exp + 3) : Int), x.exp + 3 + 3⟩ ⟨x.num, x.exp + 1⟩
          rw [Int.pow_add]; have h23 : (2 ^ 3 : Int) = 8 := rfl; rw [h23]
          have hexp : x.exp + 3 + 3 = x.exp + 6 := by omega
          rw [hexp]; apply Dyad.eqv_shift_exp (k1 := 6) (k2 := 1); dsimp only; omega
        have s4 : Dyad.Eqv (bJ.fwd x) res := by
          unfold bJ comp inv; dsimp only
          exact Dyad.eqv_trans (isHomeo_c1.congr_bwd s3)
            (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (Dyad.lt_trans (by decide) hres_gtq) hc1_res)
        have hfr_leh : Dyad.Le (fromJ x) Dyad.halfOne := by
          have hpe := Dyad.pow2_pos_int x.exp
          unfold Dyad.Le Dyad.threeEighths at hx3e; unfold fromJ Dyad.Le Dyad.halfOne; dsimp only at *
          have h21 : (2 ^ 1 : Int) = 2 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
          rw [h23] at hx3e; rw [h21]; simp at hx3e ⊢; omega
        have hR : Dyad.Eqv ((scaleToJ c0).fwd x) res := by
          unfold scaleToJ; dsimp only; rw [hin]; simp only [ite_true]
          refine Dyad.eqv_trans (toJ_congr (c0_of_le_half hfr_leh)) ?_
          unfold toJ fromJ Dyad.half res; dsimp only
          rw [Int.pow_succ]; have hexp : x.exp + 1 + 2 = x.exp + 3 := by omega
          rw [hexp]; apply Dyad.eqv_shift_exp (k1 := 3) (k2 := 3); dsimp only; omega
        exact Dyad.eqv_trans s4 (Dyad.eqv_symm hR)
      | false =>
        have hx3e := Dyad.leb_false_iff.mp hle_3e
        cases hle_716 : Dyad.leb x ⟨7, 4⟩ with
        | true =>
          have hx7 := Dyad.leb_true_iff.mp hle_716
          have s1 := c1_of_3e_to_half hx3e hxh
          let y1 : Dyad := ⟨4 * x.num - (2 ^ x.exp : Int), x.exp + 1⟩
          have hy1_gtq : Dyad.Lt Dyad.quarter y1 := by
            unfold Dyad.Lt Dyad.threeEighths at hx3e; unfold y1 Dyad.Lt Dyad.quarter; dsimp only at *
            rw [Int.pow_succ]; have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
            rw [h23] at hx3e; rw [h22]; omega
          have hy1_le3e : Dyad.Le y1 Dyad.threeEighths := by
            unfold Dyad.Le at hx7; unfold y1 Dyad.Le Dyad.threeEighths; dsimp only at *
            rw [Int.pow_succ (2 : Int) x.exp]
            have h23 : (2 ^ 3 : Int) = 8 := rfl; have h24 : (2 ^ 4 : Int) = 16 := rfl
            rw [h24] at hx7; rw [h23]; omega
          have s2 := Dyad.eqv_trans (isHomeo_c1.congr_fwd s1) (c1_of_quarter_to_3e hy1_gtq hy1_le3e)
          let mid : Dyad := ⟨16 * x.num - 3 * (2 ^ x.exp : Int), x.exp + 4⟩
          have hmid_gt : Dyad.Lt Dyad.threeSixteenths mid := by
            unfold Dyad.Lt Dyad.threeEighths at hx3e; unfold mid Dyad.Lt Dyad.threeSixteenths; dsimp only at *
            rw [Int.pow_add]; have h23 : (2 ^ 3 : Int) = 8 := rfl; have h24 : (2 ^ 4 : Int) = 16 := rfl
            rw [h23] at hx3e; rw [h24]; omega
          have hmid_le : Dyad.Le mid Dyad.quarter := by
            unfold Dyad.Le at hx7; unfold mid Dyad.Le Dyad.quarter; dsimp only at *
            rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; have h24 : (2 ^ 4 : Int) = 16 := rfl
            rw [h24] at hx7 ⊢; rw [h22]; omega
          have hc2_mid : Dyad.Eqv (c2.fwd mid) ⟨8 * (4 * x.num - (2 ^ x.exp : Int)) - (2 ^ (x.exp + 1) : Int), x.exp + 1 + 3⟩ := by
            refine Dyad.eqv_trans (c2_of_3_16_to_quarter hmid_gt hmid_le) ?_
            change Dyad.Eqv ⟨8 * (16 * x.num - 3 * (2 ^ x.exp : Int)) - (2 ^ (x.exp + 4) : Int), x.exp + 4 + 2⟩ _
            rw [Int.pow_add (2 : Int) x.exp 4, Int.pow_succ (2 : Int) x.exp]
            have h24 : (2 ^ 4 : Int) = 16 := rfl; rw [h24]
            have hex1 : x.exp + 4 + 2 = x.exp + 6 := by omega
            have hex2 : x.exp + 1 + 3 = x.exp + 4 := by omega
            rw [hex1, hex2]; apply Dyad.eqv_shift_exp (k1 := 6) (k2 := 4); dsimp only; omega
          have s3 : Dyad.Eqv (c2.bwd (c1.fwd (c1.fwd x))) mid :=
            Dyad.eqv_trans (isHomeo_c2.congr_bwd s2)
              (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c2 (Dyad.lt_trans (by decide) hmid_gt) hc2_mid)
          let res : Dyad := ⟨16 * x.num - (2 ^ x.exp : Int), x.exp + 4⟩
          have hres_gtq : Dyad.Lt Dyad.quarter res := by
            have hpe := Dyad.pow2_pos_int x.exp
            unfold Dyad.Lt Dyad.threeEighths at hx3e; unfold res Dyad.Lt Dyad.quarter; dsimp only at *
            rw [Int.pow_add (2 : Int) x.exp 4]
            have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl; have h24 : (2 ^ 4 : Int) = 16 := rfl
            rw [h23] at hx3e; rw [h22, h24]; omega
          have hres_le3e : Dyad.Le res Dyad.threeEighths := by
            unfold Dyad.Le at hx7; unfold res Dyad.Le Dyad.threeEighths; dsimp only at *
            rw [Int.pow_add]; have h23 : (2 ^ 3 : Int) = 8 := rfl; have h24 : (2 ^ 4 : Int) = 16 := rfl
            rw [h24] at hx7 ⊢; rw [h23]; omega
          have hc1_res : Dyad.Eqv (c1.fwd res) mid := by
            refine Dyad.eqv_trans (c1_of_quarter_to_3e hres_gtq hres_le3e) ?_
            change Dyad.Eqv ⟨8 * (16 * x.num - (2 ^ x.exp : Int)) - (2 ^ (x.exp + 4) : Int), x.exp + 4 + 3⟩ mid
            unfold mid; rw [Int.pow_add]; have h24 : (2 ^ 4 : Int) = 16 := rfl; rw [h24]
            have hex1 : x.exp + 4 + 3 = x.exp + 7 := by omega
            rw [hex1]; apply Dyad.eqv_shift_exp (k1 := 7) (k2 := 4); dsimp only; omega
          have s4 : Dyad.Eqv (bJ.fwd x) res := by
            unfold bJ comp inv; dsimp only
            exact Dyad.eqv_trans (isHomeo_c1.congr_bwd s3)
              (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (Dyad.lt_trans (by decide) hres_gtq) hc1_res)
          have hfr_lo : Dyad.Lt Dyad.halfOne (fromJ x) := by
            unfold Dyad.Lt Dyad.threeEighths at hx3e; unfold fromJ Dyad.Lt Dyad.halfOne; dsimp only at *
            have h21 : (2 ^ 1 : Int) = 2 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
            rw [h23] at hx3e; rw [h21]; omega
          have hfr_hi : Dyad.Le (fromJ x) ⟨3, 2⟩ := by
            unfold Dyad.Le at hx7; unfold fromJ Dyad.Le; dsimp only at *
            have h22 : (2 ^ 2 : Int) = 4 := rfl; have h24 : (2 ^ 4 : Int) = 16 := rfl
            rw [h24] at hx7; rw [h22]; omega
          have hR : Dyad.Eqv ((scaleToJ c0).fwd x) res := by
            unfold scaleToJ; dsimp only; rw [hin]; simp only [ite_true]
            refine Dyad.eqv_trans (toJ_congr (c0_of_half_to_3q hfr_lo hfr_hi)) ?_
            unfold toJ fromJ res; dsimp only
            rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; rw [h22]
            have hex : x.exp + 2 + 2 = x.exp + 4 := by omega
            rw [hex]; apply Dyad.eqv_shift_exp (k1 := 4) (k2 := 4); dsimp only; omega
          exact Dyad.eqv_trans s4 (Dyad.eqv_symm hR)
        | false =>
          have hx7 := Dyad.leb_false_iff.mp hle_716
          have s1 := c1_of_3e_to_half (Dyad.lt_trans (by decide) hx7) hxh
          let res : Dyad := ⟨4 * x.num - (2 ^ x.exp : Int), x.exp + 1⟩
          have hres_gt3e : Dyad.Lt Dyad.threeEighths res := by
            unfold Dyad.Lt at hx7; unfold res Dyad.Lt Dyad.threeEighths; dsimp only at *
            rw [Int.pow_succ]; have h23 : (2 ^ 3 : Int) = 8 := rfl; have h24 : (2 ^ 4 : Int) = 16 := rfl
            rw [h24] at hx7; rw [h23]; omega
          have hres_leh : Dyad.Le res Dyad.halfOne := by
            unfold Dyad.Le Dyad.halfOne at hxh; unfold res Dyad.Le Dyad.halfOne; dsimp only at *
            rw [Int.pow_succ]; have h21 : (2 ^ 1 : Int) = 2 := rfl; rw [h21] at *; omega
          have s2 := Dyad.eqv_trans (isHomeo_c1.congr_fwd s1) (c1_of_3e_to_half hres_gt3e hres_leh)
          let y2 : Dyad := ⟨4 * (4 * x.num - (2 ^ x.exp : Int)) - (2 ^ (x.exp + 1) : Int), x.exp + 1 + 1⟩
          have hy2_gtq : Dyad.Lt Dyad.quarter y2 := by
            unfold Dyad.Lt at hx7; unfold y2 Dyad.Lt Dyad.quarter; dsimp only at *
            rw [Int.pow_succ (2 : Int) (x.exp + 1), Int.pow_succ (2 : Int) x.exp]
            have h22 : (2 ^ 2 : Int) = 4 := rfl; have h24 : (2 ^ 4 : Int) = 16 := rfl
            rw [h24] at hx7; rw [h22]; omega
          have hc2_fix : Dyad.Eqv (c2.fwd y2) y2 := cAt_of_ge_pow2Neg 2 (Dyad.le_of_lt hy2_gtq)
          have s3 : Dyad.Eqv (c2.bwd (c1.fwd (c1.fwd x))) y2 :=
            Dyad.eqv_trans (isHomeo_c2.congr_bwd s2)
              (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c2 (Dyad.lt_trans (by decide) hy2_gtq) hc2_fix)
          have s4 : Dyad.Eqv (bJ.fwd x) res := by
            unfold bJ comp inv; dsimp only
            exact Dyad.eqv_trans (isHomeo_c1.congr_bwd s3)
              (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (Dyad.lt_trans (by decide) hres_gt3e) (c1_of_3e_to_half hres_gt3e hres_leh))
          have hfr_lo : Dyad.Lt ⟨3, 2⟩ (fromJ x) := by
            unfold Dyad.Lt at hx7; unfold fromJ Dyad.Lt; dsimp only at *
            have h22 : (2 ^ 2 : Int) = 4 := rfl; have h24 : (2 ^ 4 : Int) = 16 := rfl
            rw [h24] at hx7; rw [h22]; omega
          have hfr_hi : Dyad.Le (fromJ x) Dyad.one := fromJ_le_one_iff.mpr hxh
          have hR : Dyad.Eqv ((scaleToJ c0).fwd x) res := by
            unfold scaleToJ; dsimp only; rw [hin]; simp only [ite_true]
            refine Dyad.eqv_trans (toJ_congr (c0_of_3q_to_one hfr_lo hfr_hi)) ?_
            unfold toJ fromJ res; dsimp only
            apply Dyad.eqv_shift_exp (k1 := 2) (k2 := 1); dsimp only; omega
          exact Dyad.eqv_trans s4 (Dyad.eqv_symm hR)

theorem dJ_eqv_scaleToJ_c1 : BijEqv dJ (scaleToJ c1) := by
  have hd_eq : BijEqv dJ (conj (dOp bJ) c1.inv) := by
    have hdb : BijEqv (dOp bJ) (comp (comp c2 c2) (comp c3.inv c2.inv)) := by
      unfold bJ
      refine eqv_trans (dOp_comp (isHomeo_comp isHomeo_c1 isHomeo_c1) (isHomeo_comp (isHomeo_inv isHomeo_c2) (isHomeo_inv isHomeo_c1))) ?_
      refine eqv_comp (isHomeo_comp isHomeo_c2 isHomeo_c2) (isHomeo_dOp (isHomeo_comp (isHomeo_inv isHomeo_c2) (isHomeo_inv isHomeo_c1)))
        (dOp_comp isHomeo_c1 isHomeo_c1) ?_
      refine eqv_trans (dOp_comp (isHomeo_inv isHomeo_c2) (isHomeo_inv isHomeo_c1)) ?_
      exact eqv_comp (isHomeo_inv isHomeo_c3) (isHomeo_dOp (isHomeo_inv isHomeo_c1)) (dOp_inv c2) (dOp_inv c1)
    intro x hx
    unfold dJ conj comp inv; dsimp only
    exact isHomeo_c1.congr_bwd (eqv_symm hdb (c1.fwd x) (isHomeo_c1.pos_fwd hx))
  refine eqv_trans hd_eq ?_
  have hsc0 := isHomeo_scaleToJ isHomeo_c0 fixesGeOne_c0
  refine eqv_trans (eqv_conj (isHomeo_dOp isHomeo_bJ) (isHomeo_dOp hsc0) (isHomeo_inv isHomeo_c1) (isHomeo_inv isHomeo_c1)
    (eqv_dOp bJ_eqv_scaleToJ_c0) (eqv_refl _)) ?_
  intro x hx
  let sb := dOp (scaleToJ c0)
  have hsb_fix : FixesOutside Dyad.eighth Dyad.quarter sb := by
    intro y hy hor
    cases hor with
    | inl hle =>
      have hyh : Dyad.Le y Dyad.halfOne := Dyad.le_trans hle (by decide)
      have hdq : Dyad.Le (Dyad.dbl y) Dyad.quarter :=
        (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.dbl_le_dbl.mpr hle)
      exact Dyad.eqv_trans (dOp_of_le_half hsc0 (scaleToJ_fixesGeOne isHomeo_c0 fixesGeOne_c0) hy hyh)
        (Dyad.eqv_trans (Dyad.half_congr (scaleToJ_fixesOutside isHomeo_c0 fixesGeOne_c0 _ (Dyad.dbl_pos hy) (Or.inl hdq)))
          (Dyad.half_dbl y))
    | inr hge =>
      cases hyh : Dyad.leb y Dyad.halfOne with
      | false => exact dOp_of_ge_half (scaleToJ_fixesGeOne isHomeo_c0 fixesGeOne_c0) (Dyad.le_of_lt (Dyad.leb_false_iff.mp hyh))
      | true =>
        have hdh : Dyad.Le Dyad.halfOne (Dyad.dbl y) :=
          (Dyad.le_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.dbl_le_dbl.mpr hge)
        exact Dyad.eqv_trans (dOp_of_le_half hsc0 (scaleToJ_fixesGeOne isHomeo_c0 fixesGeOne_c0) hy (Dyad.leb_true_iff.mp hyh))
          (Dyad.eqv_trans (Dyad.half_congr (scaleToJ_fixesAboveHalf isHomeo_c0 fixesGeOne_c0 _ hdh))
            (Dyad.half_dbl y))
  cases hlo : Dyad.ltb Dyad.quarter x with
  | false =>
    have hxq := Dyad.ltb_false_iff.mp hlo
    have hc1x : Dyad.Le (c1.fwd x) Dyad.eighth :=
      (Dyad.le_congr (Dyad.eqv_symm (c1_of_le_quarter hx hxq)) (by decide)).mp (Dyad.half_le_half.mpr hxq)
    have hL : Dyad.Eqv ((conj sb c1.inv).fwd x) x :=
      Dyad.eqv_trans (isHomeo_c1.congr_bwd (hsb_fix (c1.fwd x) (isHomeo_c1.pos_fwd hx) (Or.inl hc1x))) (isHomeo_c1.bwd_fwd hx)
    exact Dyad.eqv_trans hL (Dyad.eqv_symm (scaleToJ_fixesOutside isHomeo_c1 (fixesGeOne_cAt 1) x hx (Or.inl hxq)))
  | true =>
    have hxq := Dyad.ltb_true_iff.mp hlo
    cases hhi : Dyad.leb x Dyad.threeEighths with
    | false =>
      have hx3e := Dyad.leb_false_iff.mp hhi
      have hc1_3e : Dyad.Eqv (c1.fwd Dyad.threeEighths) Dyad.quarter :=
        Dyad.eqv_trans (c1_of_quarter_to_3e (by decide) (Dyad.le_refl _)) (by decide)
      have hc1x : Dyad.Le Dyad.quarter (c1.fwd x) :=
        (Dyad.le_congr hc1_3e (Dyad.eqv_refl _)).mp (isHomeo_c1.mono_fwd (by decide) (Dyad.le_of_lt hx3e))
      have hL : Dyad.Eqv ((conj sb c1.inv).fwd x) x :=
        Dyad.eqv_trans (isHomeo_c1.congr_bwd (hsb_fix (c1.fwd x) (isHomeo_c1.pos_fwd hx) (Or.inr hc1x))) (isHomeo_c1.bwd_fwd hx)
      cases hxh : Dyad.leb x Dyad.halfOne with
      | false =>
        exact Dyad.eqv_trans hL (Dyad.eqv_symm (scaleToJ_fixesAboveHalf isHomeo_c1 (fixesGeOne_cAt 1) x (Dyad.le_of_lt (Dyad.leb_false_iff.mp hxh))))
      | true =>
        have hin : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) = true :=
          Bool.and_eq_true _ _ |>.mpr ⟨hlo, hxh⟩
        have hfr_ge : Dyad.Le Dyad.halfOne (fromJ x) := by
          unfold Dyad.Lt Dyad.threeEighths at hx3e; unfold fromJ Dyad.Le Dyad.halfOne; dsimp only at *
          have h21 : (2 ^ 1 : Int) = 2 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
          rw [h23] at hx3e; rw [h21]; omega
        have hR : Dyad.Eqv ((scaleToJ c1).fwd x) x := by
          unfold scaleToJ; dsimp only; rw [hin]; simp only [ite_true]
          exact Dyad.eqv_trans (toJ_congr (cAt_of_ge_pow2Neg 1 hfr_ge)) (toJ_fromJ x)
        exact Dyad.eqv_trans hL (Dyad.eqv_symm hR)
    | true =>
      have hx3e := Dyad.leb_true_iff.mp hhi
      have hc1x := c1_of_quarter_to_3e hxq hx3e
      let y : Dyad := ⟨8 * x.num - (2 ^ x.exp : Int), x.exp + 3⟩
      have hy_lo : Dyad.Lt Dyad.eighth y := by
        unfold Dyad.Lt Dyad.quarter at hxq; unfold y Dyad.Lt Dyad.eighth; dsimp only at *
        rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
        rw [h22] at hxq; rw [h23]; omega
      have hy_hi : Dyad.Le y Dyad.quarter := by
        unfold Dyad.Le Dyad.threeEighths at hx3e; unfold y Dyad.Le Dyad.quarter; dsimp only at *
        rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
        rw [h23] at hx3e ⊢; rw [h22]; omega
      have hy0 : Dyad.Lt Dyad.zero y := Dyad.lt_trans (by decide) hy_lo
      have hdy_in : (Dyad.ltb Dyad.quarter (Dyad.dbl y) && Dyad.leb (Dyad.dbl y) Dyad.halfOne) = true := by
        rw [Bool.and_eq_true, Dyad.ltb_true_iff, Dyad.leb_true_iff]
        exact ⟨(Dyad.lt_congr (by decide) (Dyad.eqv_refl _)).mp (Dyad.dbl_lt_dbl.mpr hy_lo),
               (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.dbl_le_dbl.mpr hy_hi)⟩
      have hfr_eq : Dyad.Eqv (fromJ (Dyad.dbl y)) (Dyad.dbl (fromJ x)) := by
        refine Dyad.eqv_trans (fromJ_congr (Dyad.dbl_eqv_mul2 y))
          (Dyad.eqv_trans ?_ (Dyad.eqv_symm (Dyad.dbl_eqv_mul2 (fromJ x))))
        unfold fromJ y; dsimp only
        rw [Int.pow_add]; have h23 : (2 ^ 3 : Int) = 8 := rfl; rw [h23]
        apply Dyad.eqv_shift_exp (k1 := 3) (k2 := 0); dsimp only; omega
      have hsb_y : Dyad.Eqv (sb.fwd y) (Dyad.half (toJ (c0.fwd (Dyad.dbl (fromJ x))))) := by
        refine Dyad.eqv_trans (dOp_of_le_half hsc0 (scaleToJ_fixesGeOne isHomeo_c0 fixesGeOne_c0) hy0 (Dyad.le_trans hy_hi (by decide))) ?_
        unfold scaleToJ; dsimp only; rw [hdy_in]; simp only [ite_true]
        exact Dyad.half_congr (toJ_congr (isHomeo_c0.congr_fwd hfr_eq))
      have hin_x : (Dyad.ltb Dyad.quarter x && Dyad.leb x Dyad.halfOne) = true :=
        Bool.and_eq_true _ _ |>.mpr ⟨hlo, Dyad.leb_true_iff.mpr (Dyad.le_trans hx3e (by decide))⟩
      have hfr_pos := fromJ_pos_iff.mpr hxq
      have hfr_leh : Dyad.Le (fromJ x) Dyad.halfOne := by
        unfold Dyad.Le Dyad.threeEighths at hx3e; unfold fromJ Dyad.Le Dyad.halfOne; dsimp only at *
        have h21 : (2 ^ 1 : Int) = 2 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
        rw [h23] at hx3e; rw [h21]; omega
      let res := toJ (c1.fwd (fromJ x))
      have hc1_fr := dOp_of_le_half isHomeo_c0 fixesGeOne_c0 hfr_pos hfr_leh
      have hres_gtq : Dyad.Lt Dyad.quarter res :=
        (toJ_bounds (isHomeo_c1.pos_fwd hfr_pos) (fixesGeOne_fwd_le_one isHomeo_c1 (fixesGeOne_cAt 1) hfr_pos (Dyad.le_trans hfr_leh (by decide)))).1
      have hres_le3e : Dyad.Le res Dyad.threeEighths := by
        have hc1_leh : Dyad.Le (c1.fwd (fromJ x)) Dyad.halfOne :=
          (Dyad.le_congr (Dyad.eqv_refl _) (cAt_of_ge_pow2Neg 1 (Dyad.le_refl _))).mp (isHomeo_c1.mono_fwd hfr_pos hfr_leh)
        exact (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (toJ_le_iff.mpr hc1_leh)
      have hc1_res : Dyad.Eqv (c1.fwd res) (sb.fwd y) := by
        refine Dyad.eqv_trans (c1_of_quarter_to_3e hres_gtq hres_le3e) ?_
        let u := c0.fwd (Dyad.dbl (fromJ x))
        have hres_eq : Dyad.Eqv res (toJ (Dyad.half u)) := toJ_congr hc1_fr
        have hres_step : Dyad.Eqv ⟨8 * res.num - (2 ^ res.exp : Int), res.exp + 3⟩ (Dyad.half (toJ u)) := by
          have h1 : Dyad.Eqv ⟨8 * res.num - (2 ^ res.exp : Int), res.exp + 3⟩
                             ⟨8 * (toJ (Dyad.half u)).num - (2 ^ (toJ (Dyad.half u)).exp : Int), (toJ (Dyad.half u)).exp + 3⟩ := by
            unfold Dyad.Eqv at hres_eq ⊢; dsimp only
            rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul]
            have h23 : (2 ^ 3 : Int) = 8 := rfl; rw [h23]
            have e1 : 8 * res.num * ((2 ^ (toJ (Dyad.half u)).exp : Int) * 8) =
                      8 * (toJ (Dyad.half u)).num * ((2 ^ res.exp : Int) * 8) := by
              rw [Int.mul_assoc 8, ← Int.mul_assoc res.num, hres_eq, Int.mul_assoc (toJ (Dyad.half u)).num, ← Int.mul_assoc 8]
            have e2 : (2 ^ res.exp : Int) * ((2 ^ (toJ (Dyad.half u)).exp : Int) * 8) =
                      (2 ^ (toJ (Dyad.half u)).exp : Int) * ((2 ^ res.exp : Int) * 8) := by ac_rfl
            rw [e1, e2]
          refine Dyad.eqv_trans h1 ?_
          unfold toJ Dyad.half; dsimp only
          have hpow1 : (2 ^ (u.exp + 1) : Int) = (2 ^ u.exp : Int) * 2 := Int.pow_succ _ _
          have hpow3 : (2 ^ (u.exp + 1 + 2) : Int) = (2 ^ u.exp : Int) * 8 := by
            rw [Int.pow_add, Int.pow_succ]; have h22 : (2 ^ 2 : Int) = 4 := rfl; rw [h22]; omega
          rw [hpow1, hpow3]
          have hex1 : u.exp + 1 + 2 + 3 = u.exp + 6 := by omega
          have hex2 : u.exp + 2 + 1 = u.exp + 3 := by omega
          rw [hex1, hex2]; apply Dyad.eqv_shift_exp (k1 := 6) (k2 := 3); dsimp only; omega
        exact Dyad.eqv_trans hres_step (Dyad.eqv_symm hsb_y)
      have hL : Dyad.Eqv ((conj sb c1.inv).fwd x) res := by
        unfold conj comp inv; dsimp only
        refine Dyad.eqv_trans (isHomeo_c1.congr_bwd ((isHomeo_dOp hsc0).congr_fwd hc1x)) ?_
        exact isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (Dyad.lt_trans (by decide) hres_gtq) hc1_res
      have hR : Dyad.Eqv ((scaleToJ c1).fwd x) res := by
        unfold scaleToJ; dsimp only; rw [hin_x]; simp only [ite_true]; exact Dyad.eqv_refl _
      exact Dyad.eqv_trans hL (Dyad.eqv_symm hR)

theorem eJ_eqv_scaleToJ_c2 : BijEqv eJ (scaleToJ c2) := by
  unfold eJ
  refine eqv_trans (eqv_conj isHomeo_dJ (isHomeo_scaleToJ isHomeo_c1 (fixesGeOne_cAt 1))
    isHomeo_bJ (isHomeo_scaleToJ isHomeo_c0 fixesGeOne_c0) dJ_eqv_scaleToJ_c1 bJ_eqv_scaleToJ_c0) ?_
  refine eqv_trans (eqv_symm (scaleToJ_hom_conj isHomeo_c1 (fixesGeOne_cAt 1) isHomeo_c0 fixesGeOne_c0)) ?_
  exact scaleToJ_congr (conj_cAt_of_lt (i := 0) (k := 1) (by omega))

theorem GJ_eqv_scaleToJ_gBFLW : BijEqv GJ (scaleToJ gBFLW) := by
  unfold GJ
  have h1 : BijEqv (conj eJ bJ) (scaleToJ c3) := by
    refine eqv_trans (eqv_conj isHomeo_eJ (isHomeo_scaleToJ isHomeo_c2 (fixesGeOne_cAt 2))
      isHomeo_bJ (isHomeo_scaleToJ isHomeo_c0 fixesGeOne_c0) eJ_eqv_scaleToJ_c2 bJ_eqv_scaleToJ_c0) ?_
    refine eqv_trans (eqv_symm (scaleToJ_hom_conj isHomeo_c2 (fixesGeOne_cAt 2) isHomeo_c0 fixesGeOne_c0)) ?_
    exact scaleToJ_congr (conj_cAt_of_lt (i := 0) (k := 2) (by omega))
  have h2 : BijEqv eJ.inv (scaleToJ c2.inv) :=
    eqv_trans (eqv_inv isHomeo_eJ (isHomeo_scaleToJ isHomeo_c2 (fixesGeOne_cAt 2)) eJ_eqv_scaleToJ_c2)
      (eqv_symm (scaleToJ_hom_inv c2))
  exact eqv_trans (eqv_comp (isHomeo_scaleToJ isHomeo_c3 (fixesGeOne_cAt 3)) (isHomeo_inv isHomeo_eJ) h1 h2)
    (eqv_symm (scaleToJ_hom_comp isHomeo_c3 (fixesGeOne_cAt 3) (isHomeo_inv isHomeo_c2)))

theorem theorem_GJ_bflw_commutator :
    BijEqv (comm (conj GJ dJ) (conj GJ (comp bJ.inv dJ))) GJ := by
  have hsg := isHomeo_scaleToJ isHomeo_gBFLW fixesGeOne_gBFLW
  have hsc0 := isHomeo_scaleToJ isHomeo_c0 fixesGeOne_c0
  have hsc1 := isHomeo_scaleToJ isHomeo_c1 (fixesGeOne_cAt 1)
  have h1 : BijEqv (conj GJ dJ) (scaleToJ (conj gBFLW c1)) :=
    eqv_trans (eqv_conj isHomeo_GJ hsg isHomeo_dJ hsc1 GJ_eqv_scaleToJ_gBFLW dJ_eqv_scaleToJ_c1)
      (eqv_symm (scaleToJ_hom_conj isHomeo_gBFLW fixesGeOne_gBFLW isHomeo_c1 (fixesGeOne_cAt 1)))
  have h2 : BijEqv (comp bJ.inv dJ) (scaleToJ (comp c0.inv c1)) :=
    eqv_trans (eqv_comp (isHomeo_scaleToJ (isHomeo_inv isHomeo_c0) (fixesGeOne_inv isHomeo_c0 fixesGeOne_c0)) isHomeo_dJ
      (eqv_trans (eqv_inv isHomeo_bJ hsc0 bJ_eqv_scaleToJ_c0) (eqv_symm (scaleToJ_hom_inv c0))) dJ_eqv_scaleToJ_c1)
      (eqv_symm (scaleToJ_hom_comp (isHomeo_inv isHomeo_c0) (fixesGeOne_inv isHomeo_c0 fixesGeOne_c0) isHomeo_c1))
  have hc01 := isHomeo_comp (isHomeo_inv isHomeo_c0) isHomeo_c1
  have hc01f := fixesGeOne_comp isHomeo_c1 (fixesGeOne_inv isHomeo_c0 fixesGeOne_c0) (fixesGeOne_cAt 1)
  have h3 : BijEqv (conj GJ (comp bJ.inv dJ)) (scaleToJ (conj gBFLW (comp c0.inv c1))) :=
    eqv_trans (eqv_conj isHomeo_GJ hsg (isHomeo_comp (isHomeo_inv isHomeo_bJ) isHomeo_dJ) (isHomeo_scaleToJ hc01 hc01f)
      GJ_eqv_scaleToJ_gBFLW h2)
      (eqv_symm (scaleToJ_hom_conj isHomeo_gBFLW fixesGeOne_gBFLW hc01 hc01f))
  have hgc1 := isHomeo_conj isHomeo_gBFLW isHomeo_c1
  have hgc1f := fixesGeOne_conj isHomeo_gBFLW isHomeo_c1 fixesGeOne_gBFLW (fixesGeOne_cAt 1)
  have hgc01 := isHomeo_conj isHomeo_gBFLW hc01
  have hgc01f := fixesGeOne_conj isHomeo_gBFLW hc01 fixesGeOne_gBFLW hc01f
  refine eqv_trans (eqv_comm (isHomeo_conj isHomeo_GJ isHomeo_dJ) (isHomeo_scaleToJ hgc1 hgc1f)
    (isHomeo_conj isHomeo_GJ (isHomeo_comp (isHomeo_inv isHomeo_bJ) isHomeo_dJ)) (isHomeo_scaleToJ hgc01 hgc01f) h1 h3) ?_
  refine eqv_trans (eqv_symm (scaleToJ_hom_comm hgc1 hgc1f hgc01 hgc01f)) ?_
  exact eqv_trans (scaleToJ_congr theorem_bflw_commutator_identity) (eqv_symm GJ_eqv_scaleToJ_gBFLW)

theorem fixesOutside_bJ : FixesOutside Dyad.quarter Dyad.halfOne bJ := fun x hx hor =>
  Dyad.eqv_trans (bJ_eqv_scaleToJ_c0 x hx) (scaleToJ_fixesOutside isHomeo_c0 fixesGeOne_c0 x hx hor)
theorem fixesOutside_dJ : FixesOutside Dyad.quarter Dyad.halfOne dJ := fun x hx hor =>
  Dyad.eqv_trans (dJ_eqv_scaleToJ_c1 x hx) (scaleToJ_fixesOutside isHomeo_c1 (fixesGeOne_cAt 1) x hx hor)
theorem fixesOutside_GJ : FixesOutside Dyad.quarter Dyad.halfOne GJ := fun x hx hor =>
  Dyad.eqv_trans (GJ_eqv_scaleToJ_gBFLW x hx) (scaleToJ_fixesOutside isHomeo_gBFLW fixesGeOne_gBFLW x hx hor)

theorem fixesAboveHalf_bJ : FixesAboveHalf bJ := fun x hx =>
  fixesOutside_bJ x (Dyad.lt_of_lt_of_le (by decide) hx) (Or.inr hx)
theorem fixesAboveHalf_dJ : FixesAboveHalf dJ := fun x hx =>
  fixesOutside_dJ x (Dyad.lt_of_lt_of_le (by decide) hx) (Or.inr hx)
theorem fixesAboveHalf_GJ : FixesAboveHalf GJ := fun x hx =>
  fixesOutside_GJ x (Dyad.lt_of_lt_of_le (by decide) hx) (Or.inr hx)

theorem fixesGeOne_bJ : FixesGeOne bJ := fixesGeOne_of_fixesAboveHalf fixesAboveHalf_bJ
theorem fixesGeOne_dJ : FixesGeOne dJ := fixesGeOne_of_fixesAboveHalf fixesAboveHalf_dJ
theorem fixesGeOne_GJ : FixesGeOne GJ := fixesGeOne_of_fixesAboveHalf fixesAboveHalf_GJ
theorem fixesGeOne_hRead : FixesGeOne hRead := by
  unfold hRead
  exact fixesGeOne_comp (isHomeo_comp (isHomeo_comp (isHomeo_inv isHomeo_c1) (isHomeo_inv isHomeo_c1)) (isHomeo_inv isHomeo_c0))
    (fixesGeOne_comp isHomeo_c3 (fixesGeOne_comp isHomeo_c2 (fixesGeOne_cAt 1) (fixesGeOne_cAt 2)) (fixesGeOne_cAt 3))
    (fixesGeOne_comp (isHomeo_inv isHomeo_c0)
      (fixesGeOne_comp (isHomeo_inv isHomeo_c1) (fixesGeOne_inv isHomeo_c1 (fixesGeOne_cAt 1)) (fixesGeOne_inv isHomeo_c1 (fixesGeOne_cAt 1)))
      (fixesGeOne_inv isHomeo_c0 fixesGeOne_c0))

theorem GJ_at_nine32 : Dyad.Eqv (GJ.fwd Dyad.nine32) Dyad.nineteen64 := by
  refine Dyad.eqv_trans (GJ_eqv_scaleToJ_gBFLW Dyad.nine32 (by decide)) ?_
  unfold scaleToJ; dsimp only
  have hin : (Dyad.ltb Dyad.quarter Dyad.nine32 && Dyad.leb Dyad.nine32 Dyad.halfOne) = true := by decide
  rw [hin]; simp only [ite_true]
  refine Dyad.eqv_trans (toJ_congr (Dyad.eqv_trans (isHomeo_gBFLW.congr_fwd (by decide : Dyad.Eqv (fromJ Dyad.nine32) Dyad.eighth)) gBFLW_at_eighth)) ?_
  decide

theorem GJ_inv_at_nine32 : Dyad.Eqv (GJ.bwd Dyad.nine32) Dyad.thirtyfive128 := by
  have hb := eqv_bwd isHomeo_GJ (isHomeo_scaleToJ isHomeo_gBFLW fixesGeOne_gBFLW) GJ_eqv_scaleToJ_gBFLW (by decide : Dyad.Lt Dyad.zero Dyad.nine32)
  refine Dyad.eqv_trans hb ?_
  unfold scaleToJ; dsimp only
  have hin : (Dyad.ltb Dyad.quarter Dyad.nine32 && Dyad.leb Dyad.nine32 Dyad.halfOne) = true := by decide
  rw [hin]; simp only [ite_true]
  refine Dyad.eqv_trans (toJ_congr (Dyad.eqv_trans (isHomeo_gBFLW.congr_bwd (by decide : Dyad.Eqv (fromJ Dyad.nine32) Dyad.eighth)) gBFLW_inv_at_eighth)) ?_
  decide

theorem hRead_at_nine32 : Dyad.Eqv (hRead.fwd Dyad.nine32) Dyad.halfOne := by
  unfold hRead comp inv; dsimp only
  have s1 : Dyad.Eqv (c1.fwd Dyad.nine32) ⟨5, 5⟩ := Dyad.eqv_trans (c1_of_quarter_to_3e (by decide) (by decide)) (by decide)
  have s2 : Dyad.Eqv (c2.fwd ⟨5, 5⟩) ⟨3, 5⟩ := Dyad.eqv_trans (c2_of_eighth_to_3_16 (by decide) (by decide)) (by decide)
  have s3 : Dyad.Eqv (c3.fwd ⟨3, 5⟩) ⟨1, 4⟩ := Dyad.eqv_trans (c3_of_1_16_to_3_32 (by decide) (by decide)) (by decide)
  have s4 : Dyad.Eqv (c1.bwd ⟨1, 4⟩) Dyad.eighth :=
    isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (by decide) (Dyad.eqv_trans (c1_of_le_quarter (by decide) (by decide)) (by decide))
  have s5 : Dyad.Eqv (c1.bwd Dyad.eighth) Dyad.quarter :=
    isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (by decide) (Dyad.eqv_trans (c1_of_le_quarter (by decide) (by decide)) (by decide))
  have s6 : Dyad.Eqv (c0.bwd Dyad.quarter) Dyad.halfOne :=
    isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c0 (by decide) (Dyad.eqv_trans (c0_of_le_half (Dyad.le_refl _)) (by decide))
  exact Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c3.congr_fwd (isHomeo_c2.congr_fwd s1)))))
    (Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c3.congr_fwd s2))))
      (Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c1.congr_bwd s3)))
        (Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd s4))
          (Dyad.eqv_trans (isHomeo_c0.congr_bwd s5) s6))))

theorem hRead_bwd_half : Dyad.Eqv (hRead.bwd Dyad.halfOne) Dyad.nine32 :=
  isHomeo_bwd_eqv_of_fwd_eqv isHomeo_hRead (by decide) hRead_at_nine32

theorem hRead_at_nineteen64 : Dyad.Eqv (hRead.fwd Dyad.nineteen64) Dyad.nineSixteenths := by
  unfold hRead comp inv; dsimp only
  have s1 : Dyad.Eqv (c1.fwd Dyad.nineteen64) ⟨11, 6⟩ := Dyad.eqv_trans (c1_of_quarter_to_3e (by decide) (by decide)) (by decide)
  have s2 : Dyad.Eqv (c2.fwd ⟨11, 6⟩) ⟨7, 6⟩ := Dyad.eqv_trans (c2_of_eighth_to_3_16 (by decide) (by decide)) (by decide)
  have s3 : Dyad.Eqv (c3.fwd ⟨7, 6⟩) ⟨3, 5⟩ := Dyad.eqv_trans (c3_of_3_32_to_eighth (by decide) (by decide)) (by decide)
  have s4 : Dyad.Eqv (c1.bwd ⟨3, 5⟩) Dyad.threeSixteenths :=
    isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (by decide) (Dyad.eqv_trans (c1_of_le_quarter (by decide) (by decide)) (by decide))
  have s5 : Dyad.Eqv (c1.bwd Dyad.threeSixteenths) ⟨5, 4⟩ :=
    isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (by decide) (Dyad.eqv_trans (c1_of_quarter_to_3e (by decide) (by decide)) (by decide))
  have s6 : Dyad.Eqv (c0.bwd ⟨5, 4⟩) Dyad.nineSixteenths :=
    isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c0 (by decide) (Dyad.eqv_trans (c0_of_half_to_3q (by decide) (by decide)) (by decide))
  exact Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c3.congr_fwd (isHomeo_c2.congr_fwd s1)))))
    (Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c3.congr_fwd s2))))
      (Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c1.congr_bwd s3)))
        (Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd s4))
          (Dyad.eqv_trans (isHomeo_c0.congr_bwd s5) s6))))

theorem hRead_at_thirtyfive128 : Dyad.Eqv (hRead.fwd Dyad.thirtyfive128) Dyad.sevenSixteenths := by
  unfold hRead comp inv; dsimp only
  have s1 : Dyad.Eqv (c1.fwd Dyad.thirtyfive128) ⟨19, 7⟩ := Dyad.eqv_trans (c1_of_quarter_to_3e (by decide) (by decide)) (by decide)
  have s2 : Dyad.Eqv (c2.fwd ⟨19, 7⟩) ⟨11, 7⟩ := Dyad.eqv_trans (c2_of_eighth_to_3_16 (by decide) (by decide)) (by decide)
  have s3 : Dyad.Eqv (c3.fwd ⟨11, 7⟩) ⟨7, 7⟩ := Dyad.eqv_trans (c3_of_1_16_to_3_32 (by decide) (by decide)) (by decide)
  have s4 : Dyad.Eqv (c1.bwd ⟨7, 7⟩) ⟨7, 6⟩ :=
    isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (by decide) (Dyad.eqv_trans (c1_of_le_quarter (by decide) (by decide)) (by decide))
  have s5 : Dyad.Eqv (c1.bwd ⟨7, 6⟩) ⟨7, 5⟩ :=
    isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (by decide) (Dyad.eqv_trans (c1_of_le_quarter (by decide) (by decide)) (by decide))
  have s6 : Dyad.Eqv (c0.bwd ⟨7, 5⟩) Dyad.sevenSixteenths :=
    isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c0 (by decide) (Dyad.eqv_trans (c0_of_le_half (by decide)) (by decide))
  exact Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c3.congr_fwd (isHomeo_c2.congr_fwd s1)))))
    (Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c3.congr_fwd s2))))
      (Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd (isHomeo_c1.congr_bwd s3)))
        (Dyad.eqv_trans (isHomeo_c0.congr_bwd (isHomeo_c1.congr_bwd s4))
          (Dyad.eqv_trans (isHomeo_c0.congr_bwd s5) s6))))

attribute [irreducible] c1 c2 c3 c4 bumpBF1 gBFLW scaleToJ bJ dJ eJ GJ hRead

-- -----------------------------------------------------------------------------
-- Disjoint Cell Calculus: `J_j = (2^{-(j+2)}, 2^{-(j+1)})` & `ActsAsOnCell`
-- -----------------------------------------------------------------------------

theorem iter_c0_of_le_half (j : Nat) {t : Dyad} (ht : Dyad.Le t Dyad.halfOne) :
    Dyad.Eqv ((iter c0 j).fwd t) (Dyad.divPow2 t j) := by
  induction j with
  | zero => exact Dyad.eqv_refl t
  | succ m ih =>
    have hle : Dyad.Le (Dyad.divPow2 t m) Dyad.halfOne := by
      have h1 := (Dyad.divPow2_le_iff m).mpr ht
      rw [Dyad.divPow2_halfOne] at h1
      exact Dyad.le_trans h1 (Dyad.pow2Neg_le_pow2Neg (by omega))
    have hle' : Dyad.Le ((iter c0 m).fwd t) Dyad.halfOne :=
      (Dyad.le_congr (Dyad.eqv_symm ih) (Dyad.eqv_refl _)).mp hle
    exact Dyad.eqv_trans (c0_of_le_half hle') (Dyad.half_congr ih)

theorem iter_c0_at_pow2Neg (j k : Nat) (hk : 1 ≤ k) :
    Dyad.Eqv ((iter c0 j).fwd (Dyad.pow2Neg k)) (Dyad.pow2Neg (k + j)) := by
  have h := iter_c0_of_le_half j (Dyad.pow2Neg_le_pow2Neg hk)
  rwa [Dyad.divPow2_pow2Neg] at h

def ActsAsOnCell (u : DyadBij) (j : Nat) (m : DyadBij) : Prop :=
  ∀ x : Dyad, Dyad.Lt (Dyad.pow2Neg (j + 2)) x → Dyad.Lt x (Dyad.pow2Neg (j + 1)) →
    Dyad.Eqv (u.fwd x) ((conj m (iter c0 j)).fwd x)

theorem fixesOutside_J_preserves_open {m : DyadBij} (hmH : IsHomeo m)
    (hm : FixesOutside Dyad.quarter Dyad.halfOne m)
    {t : Dyad} (hlo : Dyad.Lt Dyad.quarter t) (hhi : Dyad.Lt t Dyad.halfOne) :
    Dyad.Lt Dyad.quarter (m.fwd t) ∧ Dyad.Lt (m.fwd t) Dyad.halfOne := by
  have hfq := hm Dyad.quarter (by decide) (Or.inl (Dyad.le_refl _))
  have hfh := hm Dyad.halfOne (by decide) (Or.inr (Dyad.le_refl _))
  exact ⟨(Dyad.lt_congr hfq (Dyad.eqv_refl _)).mp (isHomeo_strictMono_fwd hmH (by decide) hlo),
         (Dyad.lt_congr (Dyad.eqv_refl _) hfh).mp (isHomeo_strictMono_fwd hmH (Dyad.lt_trans (by decide) hlo) hhi)⟩

theorem conj_iter_c0_preserves_cell (j : Nat) {m : DyadBij} (hmH : IsHomeo m)
    (hm : FixesOutside Dyad.quarter Dyad.halfOne m)
    {x : Dyad} (hlo : Dyad.Lt (Dyad.pow2Neg (j + 2)) x) (hhi : Dyad.Lt x (Dyad.pow2Neg (j + 1))) :
    Dyad.Lt (Dyad.pow2Neg (j + 2)) ((conj m (iter c0 j)).fwd x) ∧
    Dyad.Lt ((conj m (iter c0 j)).fwd x) (Dyad.pow2Neg (j + 1)) := by
  have hcjH := isHomeo_iter isHomeo_c0 j
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo
  have hcj_q : Dyad.Eqv ((iter c0 j).fwd Dyad.quarter) (Dyad.pow2Neg (j + 2)) := by
    have h := iter_c0_at_pow2Neg j 2 (by omega); rwa [Nat.add_comm 2 j] at h
  have hcj_h : Dyad.Eqv ((iter c0 j).fwd Dyad.halfOne) (Dyad.pow2Neg (j + 1)) := by
    have h := iter_c0_at_pow2Neg j 1 (by omega); rwa [Nat.add_comm 1 j] at h
  have hb_lo : Dyad.Lt Dyad.quarter ((iter c0 j).bwd x) :=
    (Dyad.lt_congr (isHomeo_bwd_eqv_of_fwd_eqv hcjH (by decide) hcj_q) (Dyad.eqv_refl _)).mp
      (isHomeo_strictMono_bwd hcjH (Dyad.pow2Neg_pos _) hlo)
  have hb_hi : Dyad.Lt ((iter c0 j).bwd x) Dyad.halfOne :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (isHomeo_bwd_eqv_of_fwd_eqv hcjH (by decide) hcj_h)).mp
      (isHomeo_strictMono_bwd hcjH hx0 hhi)
  have hmb := fixesOutside_J_preserves_open hmH hm hb_lo hb_hi
  exact ⟨(Dyad.lt_congr hcj_q (Dyad.eqv_refl _)).mp (isHomeo_strictMono_fwd hcjH (by decide) hmb.1),
         (Dyad.lt_congr (Dyad.eqv_refl _) hcj_h).mp (isHomeo_strictMono_fwd hcjH (Dyad.lt_trans (by decide) hmb.1) hmb.2)⟩

theorem actsAsOnCell_congr {u1 u2 m1 m2 : DyadBij} {j : Nat}
    (hm1 : IsHomeo m1) (hm2 : IsHomeo m2)
    (hu : BijEqv u1 u2) (hm : BijEqv m1 m2) (h : ActsAsOnCell u1 j m1) :
    ActsAsOnCell u2 j m2 := fun x hlo hhi => by
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo
  exact Dyad.eqv_trans (Dyad.eqv_symm (hu x hx0))
    (Dyad.eqv_trans (h x hlo hhi)
      (eqv_conj hm1 hm2 (isHomeo_iter isHomeo_c0 j) (isHomeo_iter isHomeo_c0 j) hm (eqv_refl _) x hx0))

theorem actsAsOnCell_id_of_fixesOutside {u : DyadBij} {j : Nat}
    (h : ∀ x, Dyad.Lt (Dyad.pow2Neg (j + 2)) x → Dyad.Lt x (Dyad.pow2Neg (j + 1)) → Dyad.Eqv (u.fwd x) x) :
    ActsAsOnCell u j id := fun x hlo hhi =>
  Dyad.eqv_trans (h x hlo hhi)
    (Dyad.eqv_symm (conj_id_left (isHomeo_iter isHomeo_c0 j) x (Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo)))

theorem actsAsOnCell_comp {u v m1 m2 : DyadBij} {j : Nat}
    (hvH : IsHomeo v) (hm1H : IsHomeo m1) (hm2H : IsHomeo m2)
    (hm1 : FixesOutside Dyad.quarter Dyad.halfOne m1)
    (hu : ActsAsOnCell u j m1) (hv : ActsAsOnCell v j m2) :
    ActsAsOnCell (comp u v) j (comp m1 m2) := fun x hlo hhi => by
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo
  have h1 := hu x hlo hhi
  have hcell := conj_iter_c0_preserves_cell j hm1H hm1 hlo hhi
  have h2 := hv ((conj m1 (iter c0 j)).fwd x) hcell.1 hcell.2
  exact Dyad.eqv_trans (hvH.congr_fwd h1)
    (Dyad.eqv_trans h2 (Dyad.eqv_symm (conj_comp hm1H hm2H (isHomeo_iter isHomeo_c0 j) x hx0)))

theorem actsAsOnCell_inv {u m : DyadBij} {j : Nat}
    (huH : IsHomeo u) (hmH : IsHomeo m)
    (hm : FixesOutside Dyad.quarter Dyad.halfOne m)
    (hu : ActsAsOnCell u j m) :
    ActsAsOnCell u.inv j m.inv := fun x hlo hhi => by
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo
  have hcjH := isHomeo_iter isHomeo_c0 j
  have hm_inv : FixesOutside Dyad.quarter Dyad.halfOne m.inv := fun y hy hor =>
    isHomeo_bwd_eqv_of_fwd_eqv hmH hy (hm y hy hor)
  let y := (conj m.inv (iter c0 j)).fwd x
  have hy_cell := conj_iter_c0_preserves_cell j (isHomeo_inv hmH) hm_inv hlo hhi
  have hy0 : Dyad.Lt Dyad.zero y := Dyad.lt_trans (Dyad.pow2Neg_pos _) hy_cell.1
  have huy : Dyad.Eqv (u.fwd y) x := by
    refine Dyad.eqv_trans (hu y hy_cell.1 hy_cell.2) ?_
    have hc : BijEqv (comp (conj m.inv (iter c0 j)) (conj m (iter c0 j))) id :=
      eqv_trans (eqv_symm (conj_comp (isHomeo_inv hmH) hmH hcjH))
        (eqv_trans (eqv_conj (isHomeo_comp (isHomeo_inv hmH) hmH) isHomeo_id hcjH hcjH (comp_inv_left hmH) (eqv_refl _))
          (conj_id_left hcjH))
    exact hc x hx0
  exact isHomeo_bwd_eqv_of_fwd_eqv huH hy0 huy

theorem actsAsOnCell_conj {u v m1 m2 : DyadBij} {j : Nat}
    (huH : IsHomeo u) (hvH : IsHomeo v) (hm1H : IsHomeo m1) (hm2H : IsHomeo m2)
    (hm1 : FixesOutside Dyad.quarter Dyad.halfOne m1)
    (hm2 : FixesOutside Dyad.quarter Dyad.halfOne m2)
    (hu : ActsAsOnCell u j m1) (hv : ActsAsOnCell v j m2) :
    ActsAsOnCell (conj u v) j (conj m1 m2) := by
  have hm2_inv : FixesOutside Dyad.quarter Dyad.halfOne m2.inv := fun y hy hor =>
    isHomeo_bwd_eqv_of_fwd_eqv hm2H hy (hm2 y hy hor)
  have hm12 : FixesOutside Dyad.quarter Dyad.halfOne (comp m2.inv m1) := fun y hy hor =>
    Dyad.eqv_trans (hm1H.congr_fwd (hm2_inv y hy hor)) (hm1 y hy hor)
  exact actsAsOnCell_comp hvH (isHomeo_comp (isHomeo_inv hm2H) hm1H) hm2H hm12
    (actsAsOnCell_comp huH (isHomeo_inv hm2H) hm1H hm2_inv (actsAsOnCell_inv hvH hm2H hm2 hv) hu) hv

theorem actsAsOnCell_comm {u v m1 m2 : DyadBij} {j : Nat}
    (huH : IsHomeo u) (hvH : IsHomeo v) (hm1H : IsHomeo m1) (hm2H : IsHomeo m2)
    (hm1 : FixesOutside Dyad.quarter Dyad.halfOne m1)
    (hm2 : FixesOutside Dyad.quarter Dyad.halfOne m2)
    (hu : ActsAsOnCell u j m1) (hv : ActsAsOnCell v j m2) :
    ActsAsOnCell (comm u v) j (comm m1 m2) := by
  have hm1i : FixesOutside Dyad.quarter Dyad.halfOne m1.inv := fun y hy hor => isHomeo_bwd_eqv_of_fwd_eqv hm1H hy (hm1 y hy hor)
  have hm2i : FixesOutside Dyad.quarter Dyad.halfOne m2.inv := fun y hy hor => isHomeo_bwd_eqv_of_fwd_eqv hm2H hy (hm2 y hy hor)
  have h12i : FixesOutside Dyad.quarter Dyad.halfOne (comp m1.inv m2.inv) := fun y hy hor =>
    Dyad.eqv_trans (hm2H.congr_bwd (hm1i y hy hor)) (hm2i y hy hor)
  exact actsAsOnCell_comp (isHomeo_comp huH hvH) (isHomeo_comp (isHomeo_inv hm1H) (isHomeo_inv hm2H))
    (isHomeo_comp hm1H hm2H) h12i
    (actsAsOnCell_comp (isHomeo_inv hvH) (isHomeo_inv hm1H) (isHomeo_inv hm2H) hm1i
      (actsAsOnCell_inv huH hm1H hm1 hu) (actsAsOnCell_inv hvH hm2H hm2 hv))
    (actsAsOnCell_comp hvH hm1H hm2H hm1 hu hv)

theorem actsAsOnCell_shift_pos {u m : DyadBij} {j s : Nat} (hmH : IsHomeo m)
    (hu : ActsAsOnCell u j m) :
    ActsAsOnCell (conj u (iter c0 s)) (j + s) m := fun x hlo hhi => by
  have hcsH := isHomeo_iter isHomeo_c0 s
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo
  have hcs_lo : Dyad.Eqv ((iter c0 s).fwd (Dyad.pow2Neg (j + 2))) (Dyad.pow2Neg (j + s + 2)) := by
    have h := iter_c0_at_pow2Neg s (j + 2) (by omega)
    have heq : j + 2 + s = j + s + 2 := by omega
    rwa [heq] at h
  have hcs_hi : Dyad.Eqv ((iter c0 s).fwd (Dyad.pow2Neg (j + 1))) (Dyad.pow2Neg (j + s + 1)) := by
    have h := iter_c0_at_pow2Neg s (j + 1) (by omega)
    have heq : j + 1 + s = j + s + 1 := by omega
    rwa [heq] at h
  have hb_lo : Dyad.Lt (Dyad.pow2Neg (j + 2)) ((iter c0 s).bwd x) :=
    (Dyad.lt_congr (isHomeo_bwd_eqv_of_fwd_eqv hcsH (Dyad.pow2Neg_pos _) hcs_lo) (Dyad.eqv_refl _)).mp
      (isHomeo_strictMono_bwd hcsH (Dyad.pow2Neg_pos _) hlo)
  have hb_hi : Dyad.Lt ((iter c0 s).bwd x) (Dyad.pow2Neg (j + 1)) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (isHomeo_bwd_eqv_of_fwd_eqv hcsH (Dyad.pow2Neg_pos _) hcs_hi)).mp
      (isHomeo_strictMono_bwd hcsH hx0 hhi)
  refine Dyad.eqv_trans (hcsH.congr_fwd (hu ((iter c0 s).bwd x) hb_lo hb_hi)) ?_
  have hc : BijEqv (conj (conj m (iter c0 j)) (iter c0 s)) (conj m (iter c0 (j + s))) :=
    eqv_trans (conj_conj m (iter c0 j) (iter c0 s))
      (eqv_conj hmH hmH (isHomeo_comp (isHomeo_iter isHomeo_c0 j) hcsH) (isHomeo_iter isHomeo_c0 (j + s))
        (eqv_refl m) (eqv_symm (iter_add isHomeo_c0 j s)))
  exact hc x hx0

theorem actsAsOnCell_shift_pos_lt {u : DyadBij} (hu : FixesAboveHalf u) {j s : Nat} (hjs : j < s) :
    ActsAsOnCell (conj u (iter c0 s)) j id := by
  apply actsAsOnCell_id_of_fixesOutside
  intro x hlo _
  have hcsH := isHomeo_iter isHomeo_c0 s
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo
  have hcs_h : Dyad.Eqv ((iter c0 s).fwd Dyad.halfOne) (Dyad.pow2Neg (s + 1)) := by
    have h := iter_c0_at_pow2Neg s 1 (by omega); rwa [Nat.add_comm 1 s] at h
  have hgt : Dyad.Lt (Dyad.pow2Neg (s + 1)) x :=
    Dyad.lt_of_le_of_lt (Dyad.pow2Neg_le_pow2Neg (by omega)) hlo
  have hb_gt : Dyad.Lt Dyad.halfOne ((iter c0 s).bwd x) :=
    (Dyad.lt_congr (isHomeo_bwd_eqv_of_fwd_eqv hcsH (by decide) hcs_h) (Dyad.eqv_refl _)).mp
      (isHomeo_strictMono_bwd hcsH (Dyad.pow2Neg_pos _) hgt)
  exact Dyad.eqv_trans (hcsH.congr_fwd (hu _ (Dyad.le_of_lt hb_gt))) (hcsH.fwd_bwd hx0)

theorem fixesAboveHalf_shift_pos {u : DyadBij} (hu : FixesAboveHalf u) (s : Nat) :
    FixesAboveHalf (conj u (iter c0 s)) := by
  intro x hx
  have hcsH := isHomeo_iter isHomeo_c0 s
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (by decide) hx
  have hcs_h : Dyad.Eqv ((iter c0 s).fwd Dyad.halfOne) (Dyad.pow2Neg (s + 1)) := by
    have h := iter_c0_at_pow2Neg s 1 (by omega); rwa [Nat.add_comm 1 s] at h
  have hge : Dyad.Le (Dyad.pow2Neg (s + 1)) x :=
    Dyad.le_trans (Dyad.pow2Neg_le_pow2Neg (by omega)) hx
  have hb_ge : Dyad.Le Dyad.halfOne ((iter c0 s).bwd x) :=
    (Dyad.le_congr (isHomeo_bwd_eqv_of_fwd_eqv hcsH (by decide) hcs_h) (Dyad.eqv_refl _)).mp
      (isHomeo_mono_bwd hcsH (Dyad.pow2Neg_pos _) hge)
  exact Dyad.eqv_trans (hcsH.congr_fwd (hu _ hb_ge)) (hcsH.fwd_bwd hx0)

theorem actsAsOnCell_shift_neg {u m : DyadBij} {j s : Nat} (hmH : IsHomeo m)
    (hu : ActsAsOnCell u (j + s) m) :
    ActsAsOnCell (conj u (iter c0 s).inv) j m := fun x hlo hhi => by
  have hcsH := isHomeo_iter isHomeo_c0 s
  have hcjH := isHomeo_iter isHomeo_c0 j
  have hcjsH := isHomeo_iter isHomeo_c0 (j + s)
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo
  have hcs_lo : Dyad.Eqv ((iter c0 s).fwd (Dyad.pow2Neg (j + 2))) (Dyad.pow2Neg (j + s + 2)) := by
    have h := iter_c0_at_pow2Neg s (j + 2) (by omega)
    have heq : j + 2 + s = j + s + 2 := by omega
    rwa [heq] at h
  have hcs_hi : Dyad.Eqv ((iter c0 s).fwd (Dyad.pow2Neg (j + 1))) (Dyad.pow2Neg (j + s + 1)) := by
    have h := iter_c0_at_pow2Neg s (j + 1) (by omega)
    have heq : j + 1 + s = j + s + 1 := by omega
    rwa [heq] at h
  have hf_lo : Dyad.Lt (Dyad.pow2Neg (j + s + 2)) ((iter c0 s).fwd x) :=
    (Dyad.lt_congr hcs_lo (Dyad.eqv_refl _)).mp (isHomeo_strictMono_fwd hcsH (Dyad.pow2Neg_pos _) hlo)
  have hf_hi : Dyad.Lt ((iter c0 s).fwd x) (Dyad.pow2Neg (j + s + 1)) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) hcs_hi).mp (isHomeo_strictMono_fwd hcsH hx0 hhi)
  refine Dyad.eqv_trans (hcsH.congr_bwd (hu ((iter c0 s).fwd x) hf_lo hf_hi)) ?_
  have hc : BijEqv (conj (conj m (iter c0 (j + s))) (iter c0 s).inv) (conj m (iter c0 j)) := by
    refine eqv_trans (conj_conj m (iter c0 (j + s)) (iter c0 s).inv) ?_
    refine eqv_conj hmH hmH (isHomeo_comp hcjsH (isHomeo_inv hcsH)) hcjH (eqv_refl m) ?_
    exact eqv_trans (eqv_comp (isHomeo_comp hcjH hcsH) (isHomeo_inv hcsH) (iter_add isHomeo_c0 j s) (eqv_refl _))
      (eqv_trans (comp_assoc _ _ _)
        (eqv_trans (eqv_comp hcjH (isHomeo_comp hcsH (isHomeo_inv hcsH)) (eqv_refl _) (comp_inv_right hcsH))
          (comp_id_right _)))
  exact hc x hx0

theorem actsAsOnCell_base_J {m : DyadBij} (hm : FixesOutside Dyad.quarter Dyad.halfOne m) (j : Nat) :
    ActsAsOnCell m j (if j = 0 then m else id) := by
  cases j with
  | zero => simp only [ite_true]; intro x _ _; exact Dyad.eqv_refl _
  | succ r =>
    simp only [Nat.succ_ne_zero, ite_false]
    apply actsAsOnCell_id_of_fixesOutside
    intro x hlo hhi
    exact hm x (Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo)
      (Or.inl (Dyad.le_trans (Dyad.le_of_lt hhi) (Dyad.pow2Neg_le_pow2Neg (by omega))))

-- -----------------------------------------------------------------------------
-- Dual-Mode Box Semantics (`boxP0, boxP1, boxN0, boxN1, boxWord`) & `readoutTestWire`
-- -----------------------------------------------------------------------------

def AgreesOnPow2 (k : Nat) (u v : DyadBij) : Prop :=
  ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.pow2Neg k) → Dyad.Eqv (u.fwd x) (v.fwd x)

theorem agreesOnPow2_dOp {k : Nat} {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v)
    (hufix : FixesGeOne u) (hvfix : FixesGeOne v) (h : AgreesOnPow2 k u v) :
    AgreesOnPow2 (k + 1) (dOp u) (dOp v) := by
  intro x hx0 hx
  have hxh : Dyad.Le x Dyad.halfOne := Dyad.le_trans hx (Dyad.pow2Neg_le_pow2Neg (by omega))
  have hdx_le : Dyad.Le (Dyad.dbl x) (Dyad.pow2Neg k) :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by rfl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg (k + 1))) (Dyad.pow2Neg k))).mp
      (Dyad.dbl_le_dbl.mpr hx)
  exact Dyad.eqv_trans (dOp_of_le_half hu hufix hx0 hxh)
    (Dyad.eqv_trans (Dyad.half_congr (h (Dyad.dbl x) (Dyad.dbl_pos hx0) hdx_le))
      (Dyad.eqv_symm (dOp_of_le_half hv hvfix hx0 hxh)))

theorem agreesOnPow2_comp {k : Nat} {u1 u2 v1 v2 : DyadBij}
    (hu2 : IsHomeo u2) (hv1 : IsHomeo v1) (hv1fix : FixesGeOne v1)
    (h1 : AgreesOnPow2 k u1 (dOpIter k v1)) (h2 : AgreesOnPow2 k u2 v2) :
    AgreesOnPow2 k (comp u1 u2) (comp (dOpIter k v1) v2) := by
  intro x hx0 hx
  have heq1 := h1 x hx0 hx
  have hpos1 : Dyad.Lt Dyad.zero ((dOpIter k v1).fwd x) := (isHomeo_dOpIter k hv1).pos_fwd hx0
  have hle1 : Dyad.Le ((dOpIter k v1).fwd x) (Dyad.pow2Neg k) := dOpIter_fwd_le_pow2Neg k hv1 hv1fix hx0 hx
  exact Dyad.eqv_trans (hu2.congr_fwd heq1) (h2 _ hpos1 hle1)

theorem agreesOnPow2_composeList (k : Nat) :
    ∀ (us vs : List DyadBij),
      us.length = vs.length →
      (∀ u ∈ us, IsHomeo u) →
      (∀ v ∈ vs, IsHomeo v) →
      (∀ v ∈ vs, FixesGeOne v) →
      (∀ i, i < us.length →
        AgreesOnPow2 k (us.getD i id) (dOpIter k (vs.getD i id))) →
      AgreesOnPow2 k (composeList us) (dOpIter k (composeList vs))
  | [], [], _, _, _, _, _ => fun x hx0 _ => Dyad.eqv_symm (dOpIter_id k x hx0)
  | u :: utl, v :: vtl, hlen, huH, hvH, hvF, hagr => by
    have hlen' : utl.length = vtl.length := Nat.succ.inj hlen
    have hv0H : IsHomeo v := hvH v (List.mem_cons_self ..)
    have hv0F : FixesGeOne v := hvF v (List.mem_cons_self ..)
    have htlH : IsHomeo (composeList utl) := isHomeo_composeList (fun w hw => huH w (List.mem_cons_of_mem _ hw))
    have hvtlH : IsHomeo (composeList vtl) := isHomeo_composeList (fun w hw => hvH w (List.mem_cons_of_mem _ hw))
    have h0 : AgreesOnPow2 k u (dOpIter k v) := hagr 0 (Nat.zero_lt_succ _)
    have hrest : AgreesOnPow2 k (composeList utl) (dOpIter k (composeList vtl)) :=
      agreesOnPow2_composeList k utl vtl hlen'
        (fun w hw => huH w (List.mem_cons_of_mem _ hw)) (fun w hw => hvH w (List.mem_cons_of_mem _ hw))
        (fun w hw => hvF w (List.mem_cons_of_mem _ hw)) (fun i hi => hagr (i + 1) (Nat.succ_lt_succ hi))
    have hc := agreesOnPow2_comp htlH hv0H hv0F h0 hrest
    intro x hx0 hx
    exact Dyad.eqv_trans (hc x hx0 hx) (Dyad.eqv_symm (dOpIter_comp k hv0H hvtlH x hx0))
  | [], _ :: _, hlen, _, _, _, _ => False.elim (Nat.noConfusion hlen)
  | _ :: _, [], hlen, _, _, _, _ => False.elim (Nat.noConfusion hlen)

def boxFC (mode : BridgeMode) : DyadBij :=
  comp (comp genx (opBridge mode genx)) genX

theorem boxFC_eqv_c0 (mode : BridgeMode) : BijEqv (boxFC mode) c0 := by
  have hc0 : c0 = comp (comp genx (lift genx)) (comp genX genX) := by unfold c0; rfl
  cases mode with
  | bf => intro x _; unfold boxFC opBridge betaFreeBridge; rw [hc0]; exact Dyad.eqv_refl _
  | nb =>
    intro x _; unfold boxFC opBridge nativeBetaBridge
    have hgt : Dyad.leb (genx.fwd Dyad.one) Dyad.one = false := by
      rw [Dyad.leb_false_iff]
      exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (genx_of_le_one (Dyad.le_refl _)))).mp (by decide)
    simp only [hgt, Bool.false_eq_true, ite_false]; unfold betaFreeBridge; rw [hc0]; exact Dyad.eqv_refl _

theorem isHomeo_boxFC (mode : BridgeMode) : IsHomeo (boxFC mode) :=
  isHomeo_comp (isHomeo_comp isHomeo_genx (isHomeo_opBridge mode isHomeo_genx)) isHomeo_genX

theorem fixesGeOne_boxFC (mode : BridgeMode) : FixesGeOne (boxFC mode) :=
  fixesGeOne_of_eqv (eqv_symm (boxFC_eqv_c0 mode)) fixesGeOne_c0

def boxC (u v : DyadBij) : DyadBij := comp (dOp u) (dOp v)
def boxWord (vs : List DyadBij) : DyadBij := dOp (composeList vs)

def boxU (mode : BridgeMode) (v : DyadBij) : DyadBij :=
  let h := opBridge mode (dOp v)
  let bS := opBridge mode genX
  let bA := opBridge mode (comp h bS.inv)
  comp (comp (comp h.inv genx) bA) bS

theorem isHomeo_boxU (mode : BridgeMode) {v : DyadBij} (hv : IsHomeo v) : IsHomeo (boxU mode v) := by
  unfold boxU
  have hh := isHomeo_opBridge mode (isHomeo_dOp hv)
  have hbS := isHomeo_opBridge mode isHomeo_genX
  have hbA := isHomeo_opBridge mode (isHomeo_comp hh (isHomeo_inv hbS))
  exact isHomeo_comp (isHomeo_comp (isHomeo_comp (isHomeo_inv hh) isHomeo_genx) hbA) hbS

theorem fixesGeOne_boxU (mode : BridgeMode) {v : DyadBij} (hv : IsHomeo v) (hfix : FixesGeOne v) :
    FixesGeOne (boxU mode v) := by
  intro t ht
  unfold boxU comp inv; dsimp only
  let h := opBridge mode (dOp v)
  let bS := opBridge mode genX
  let bA := opBridge mode (comp h bS.inv)
  have hhH : IsHomeo h := isHomeo_opBridge mode (isHomeo_dOp hv)
  have hbSH : IsHomeo bS := isHomeo_opBridge mode isHomeo_genX
  have hbAH : IsHomeo bA := isHomeo_opBridge mode (isHomeo_comp hhH (isHomeo_inv hbSH))
  have ht0 : Dyad.Lt Dyad.zero t := Dyad.lt_of_lt_of_le (by decide) ht
  have h1 : Dyad.Eqv (h.bwd t) (Dyad.addOne t) :=
    Dyad.eqv_trans (opBridge_highRay_bwd mode (isHomeo_dOp hv) ht)
      (Dyad.addOne_congr (fixesGeOne_bwd (isHomeo_dOp hv) (fixesGeOne_dOp hfix) ht))
  have ht1_ge1 : Dyad.Le Dyad.one (Dyad.addOne t) := Dyad.le_of_lt (Dyad.addOne_gt_one ht0)
  have h2 : Dyad.Eqv (genx.fwd (h.bwd t)) (Dyad.addOne (Dyad.addOne t)) :=
    Dyad.eqv_trans (isHomeo_genx.congr_fwd h1) (genx_of_ge_one ht1_ge1)
  have hbS_bwd : Dyad.Eqv (bS.bwd t) (Dyad.addOne (Dyad.addOne t)) :=
    Dyad.eqv_trans (opBridge_highRay_bwd mode isHomeo_genX ht)
      (Dyad.addOne_congr (by unfold genX inv; exact genx_of_ge_one ht))
  have hh_t1 : Dyad.Eqv (h.fwd (Dyad.addOne t)) t :=
    Dyad.eqv_trans (hhH.congr_fwd (Dyad.eqv_symm h1)) (hhH.fwd_bwd ht0)
  have hhb_t1 : Dyad.Eqv ((comp h bS.inv).fwd (Dyad.addOne t)) (Dyad.addOne (Dyad.addOne t)) :=
    Dyad.eqv_trans (hbSH.congr_bwd hh_t1) hbS_bwd
  have hbA_eq : BijEqv bA (betaFreeBridge (comp h bS.inv)) := by
    cases mode with
    | bf => exact eqv_refl _
    | nb =>
      unfold bA opBridge nativeBetaBridge; dsimp only
      have hh1_eq : Dyad.Eqv (h.fwd Dyad.one) Dyad.halfOne := by
        unfold h opBridge nativeBetaBridge; dsimp only
        have hd1 : Dyad.leb ((dOp v).fwd Dyad.one) Dyad.one = true :=
          Dyad.leb_true_iff.mpr (Dyad.le_of_eqv (fixesGeOne_dOp hfix Dyad.one (Dyad.le_refl _)))
        simp only [hd1, ite_true]
        exact Dyad.eqv_trans ((isHomeo_dOp hv).congr_fwd (genX_of_le_two (by decide)))
          (dOp_of_ge_half hfix (Dyad.le_refl _))
      have hbS1_eq : Dyad.Eqv (bS.bwd Dyad.halfOne) Dyad.two := by
        unfold bS opBridge nativeBetaBridge; dsimp only
        have hX1 : Dyad.leb (genX.fwd Dyad.one) Dyad.one = true :=
          Dyad.leb_true_iff.mpr ((Dyad.le_congr (Dyad.eqv_symm (genX_of_le_two (by decide))) (Dyad.eqv_refl _)).mp (by decide))
        simp only [hX1, ite_true]
        unfold comp genX inv; dsimp only
        exact Dyad.eqv_trans (isHomeo_genx.congr_fwd (Dyad.eqv_trans (genx_of_le_one (by decide)) (by decide)))
          (Dyad.eqv_trans (genx_of_le_one (Dyad.le_refl _)) (by decide))
      have hval : Dyad.Eqv ((comp h bS.inv).fwd Dyad.one) Dyad.two :=
        Dyad.eqv_trans (hbSH.congr_bwd hh1_eq) hbS1_eq
      have hgt1 : Dyad.leb ((comp h bS.inv).fwd Dyad.one) Dyad.one = false :=
        Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hval)).mp (by decide))
      simp only [hgt1, Bool.false_eq_true, ite_false]; exact eqv_refl _
  have ht2_pos : Dyad.Lt Dyad.zero (Dyad.addOne (Dyad.addOne t)) :=
    Dyad.lt_trans (by decide) (Dyad.addOne_gt_one (Dyad.lt_trans (by decide) (Dyad.addOne_gt_one ht0)))
  have hlift : Dyad.Eqv ((lift (comp h bS.inv)).fwd (Dyad.addOne (Dyad.addOne t)))
      (Dyad.addOne (Dyad.addOne (Dyad.addOne t))) :=
    Dyad.eqv_trans (lift_addOne (isHomeo_comp hhH (isHomeo_inv hbSH)) (Dyad.lt_trans (by decide) (Dyad.addOne_gt_one ht0)))
      (Dyad.addOne_congr hhb_t1)
  have ht3_ge2 : Dyad.Le Dyad.two (Dyad.addOne (Dyad.addOne (Dyad.addOne t))) := by
    unfold Dyad.addOne Dyad.Le Dyad.two; unfold Dyad.Le Dyad.one at ht; dsimp only at ht ⊢
    have hp := Dyad.pow2_pos_int t.exp; simp at ht ⊢; omega
  have hbA_t2 : Dyad.Eqv (bA.fwd (Dyad.addOne (Dyad.addOne t))) (Dyad.addOne (Dyad.addOne t)) :=
    Dyad.eqv_trans (hbA_eq _ ht2_pos)
      (Dyad.eqv_trans (isHomeo_genX.congr_fwd hlift)
        (Dyad.eqv_trans (genX_of_ge_two ht3_ge2) (Dyad.subOne_addOne _)))
  exact Dyad.eqv_trans (hbSH.congr_fwd (Dyad.eqv_trans (hbAH.congr_fwd h2) hbA_t2))
    (Dyad.eqv_trans (hbSH.congr_fwd (Dyad.eqv_symm hbS_bwd)) (hbSH.fwd_bwd ht0))

theorem boxU_nb_local_inv {v : DyadBij} (hv : IsHomeo v) (hfix : FixesGeOne v)
    {q : Dyad} (hq0 : Dyad.Lt Dyad.zero q) (hq : Dyad.Le q Dyad.quarter) :
    Dyad.Eqv ((boxU .nb v).fwd ((dOp v).fwd q)) (Dyad.half q) := by
  unfold boxU comp inv; dsimp only
  let h := opBridge .nb (dOp v)
  let bS := opBridge .nb genX
  let bA := opBridge .nb (comp h bS.inv)
  have hhH := isHomeo_opBridge .nb (isHomeo_dOp hv)
  have hbSH := isHomeo_opBridge .nb isHomeo_genX
  have hbAH := isHomeo_opBridge .nb (isHomeo_comp hhH (isHomeo_inv hbSH))
  have hh_eq : BijEqv h (comp genX (dOp v)) := by
    unfold h opBridge nativeBetaBridge; dsimp only
    have hd1 : Dyad.leb ((dOp v).fwd Dyad.one) Dyad.one = true :=
      Dyad.leb_true_iff.mpr (Dyad.le_of_eqv (fixesGeOne_dOp hfix Dyad.one (Dyad.le_refl _)))
    simp only [hd1, ite_true]; exact eqv_refl _
  have hbS_eq : BijEqv bS (comp genX genX) := by
    unfold bS opBridge nativeBetaBridge; dsimp only
    have hX1 : Dyad.leb (genX.fwd Dyad.one) Dyad.one = true :=
      Dyad.leb_true_iff.mpr ((Dyad.le_congr (Dyad.eqv_symm (genX_of_le_two (by decide))) (Dyad.eqv_refl _)).mp (by decide))
    simp only [hX1, ite_true]; exact eqv_refl _
  have hbA_eq : BijEqv bA (betaFreeBridge (comp h bS.inv)) := by
    unfold bA opBridge nativeBetaBridge; dsimp only
    have hh1 : Dyad.Eqv (h.fwd Dyad.one) Dyad.halfOne :=
      Dyad.eqv_trans (hh_eq Dyad.one (by decide))
        (Dyad.eqv_trans ((isHomeo_dOp hv).congr_fwd (genX_of_le_two (by decide))) (dOp_of_ge_half hfix (Dyad.le_refl _)))
    have hbS1 : Dyad.Eqv (bS.bwd Dyad.halfOne) Dyad.two := by
      have h1 := eqv_bwd hbSH (isHomeo_comp isHomeo_genX isHomeo_genX) hbS_eq (by decide : Dyad.Lt Dyad.zero Dyad.halfOne)
      refine Dyad.eqv_trans h1 ?_
      unfold comp genX inv; dsimp only
      exact Dyad.eqv_trans (isHomeo_genx.congr_fwd (Dyad.eqv_trans (genx_of_le_one (by decide : Dyad.Le Dyad.halfOne Dyad.one)) (by decide)))
        (Dyad.eqv_trans (genx_of_le_one (Dyad.le_refl _)) (by decide))
    have hgt1 : Dyad.leb ((comp h bS.inv).fwd Dyad.one) Dyad.one = false :=
      Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.eqv_trans (hbSH.congr_bwd hh1) hbS1))).mp (by decide))
    simp only [hgt1, Bool.false_eq_true, ite_false]; exact eqv_refl _
  have h2q_le : Dyad.Le (Dyad.dbl q) Dyad.halfOne :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.dbl_le_dbl.mpr hq)
  have hh_2q : Dyad.Eqv (h.fwd (Dyad.dbl q)) ((dOp v).fwd q) :=
    Dyad.eqv_trans (hh_eq _ (Dyad.dbl_pos hq0))
      ((isHomeo_dOp hv).congr_fwd (Dyad.eqv_trans (genX_of_le_two (Dyad.le_trans h2q_le (by decide))) (Dyad.half_dbl q)))
  have h1 : Dyad.Eqv (h.bwd ((dOp v).fwd q)) (Dyad.dbl q) :=
    isHomeo_bwd_eqv_of_fwd_eqv hhH (Dyad.dbl_pos hq0) hh_2q
  have h4q_le1 : Dyad.Le (Dyad.dbl (Dyad.dbl q)) Dyad.one := Dyad.dbl_le_one_iff.mpr h2q_le
  have h2 : Dyad.Eqv (genx.fwd (h.bwd ((dOp v).fwd q))) (Dyad.dbl (Dyad.dbl q)) :=
    Dyad.eqv_trans (isHomeo_genx.congr_fwd h1) (genx_of_le_one (Dyad.le_trans h2q_le (by decide)))
  have h3 : Dyad.Eqv (bA.fwd (genx.fwd (h.bwd ((dOp v).fwd q)))) (Dyad.dbl q) :=
    Dyad.eqv_trans (hbAH.congr_fwd h2)
      (Dyad.eqv_trans (hbA_eq _ (Dyad.dbl_pos (Dyad.dbl_pos hq0)))
        (Dyad.eqv_trans (betaFreeBridge_of_le_one _ h4q_le1) (Dyad.half_dbl _)))
  refine Dyad.eqv_trans (hbSH.congr_fwd h3) (Dyad.eqv_trans (hbS_eq _ (Dyad.dbl_pos hq0)) ?_)
  have hX2q : Dyad.Eqv (genX.fwd (Dyad.dbl q)) q :=
    Dyad.eqv_trans (genX_of_le_two (Dyad.le_trans h2q_le (by decide))) (Dyad.half_dbl q)
  exact Dyad.eqv_trans (isHomeo_genX.congr_fwd hX2q) (genX_of_le_two (Dyad.le_trans hq (by decide)))

def boxE (mode : BridgeMode) : DyadBij := boxU mode (boxC (boxFC mode) (boxFC mode))
def boxP0 (mode : BridgeMode) : DyadBij := dOpIter 5 (boxFC mode)
def boxP1 (mode : BridgeMode) : DyadBij := dOpIter 6 (boxFC mode)
def boxN0 (mode : BridgeMode) : DyadBij := boxC (boxU mode (dOpIter 3 (boxFC mode))) (boxE mode)
def boxN1 (mode : BridgeMode) : DyadBij := boxC (boxU mode (dOpIter 4 (boxFC mode))) (boxE mode)

theorem isHomeo_boxE (mode : BridgeMode) : IsHomeo (boxE mode) :=
  isHomeo_boxU mode (isHomeo_comp (isHomeo_dOp (isHomeo_boxFC mode)) (isHomeo_dOp (isHomeo_boxFC mode)))
theorem fixesGeOne_boxE (mode : BridgeMode) : FixesGeOne (boxE mode) :=
  fixesGeOne_boxU mode (isHomeo_comp (isHomeo_dOp (isHomeo_boxFC mode)) (isHomeo_dOp (isHomeo_boxFC mode)))
    (fixesGeOne_comp (isHomeo_dOp (isHomeo_boxFC mode)) (fixesGeOne_dOp (fixesGeOne_boxFC mode)) (fixesGeOne_dOp (fixesGeOne_boxFC mode)))

theorem isHomeo_boxP0 (mode : BridgeMode) : IsHomeo (boxP0 mode) := isHomeo_dOpIter 5 (isHomeo_boxFC mode)
theorem isHomeo_boxP1 (mode : BridgeMode) : IsHomeo (boxP1 mode) := isHomeo_dOpIter 6 (isHomeo_boxFC mode)
theorem isHomeo_boxN0 (mode : BridgeMode) : IsHomeo (boxN0 mode) :=
  isHomeo_comp (isHomeo_dOp (isHomeo_boxU mode (isHomeo_dOpIter 3 (isHomeo_boxFC mode)))) (isHomeo_dOp (isHomeo_boxE mode))
theorem isHomeo_boxN1 (mode : BridgeMode) : IsHomeo (boxN1 mode) :=
  isHomeo_comp (isHomeo_dOp (isHomeo_boxU mode (isHomeo_dOpIter 4 (isHomeo_boxFC mode)))) (isHomeo_dOp (isHomeo_boxE mode))

theorem fixesGeOne_boxP0 (mode : BridgeMode) : FixesGeOne (boxP0 mode) := fixesGeOne_dOpIter 5 (fixesGeOne_boxFC mode)
theorem fixesGeOne_boxP1 (mode : BridgeMode) : FixesGeOne (boxP1 mode) := fixesGeOne_dOpIter 6 (fixesGeOne_boxFC mode)
theorem fixesGeOne_boxN0 (mode : BridgeMode) : FixesGeOne (boxN0 mode) :=
  fixesGeOne_comp (isHomeo_dOp (isHomeo_boxE mode))
    (fixesGeOne_dOp (fixesGeOne_boxU mode (isHomeo_dOpIter 3 (isHomeo_boxFC mode)) (fixesGeOne_dOpIter 3 (fixesGeOne_boxFC mode))))
    (fixesGeOne_dOp (fixesGeOne_boxE mode))
theorem fixesGeOne_boxN1 (mode : BridgeMode) : FixesGeOne (boxN1 mode) :=
  fixesGeOne_comp (isHomeo_dOp (isHomeo_boxE mode))
    (fixesGeOne_dOp (fixesGeOne_boxU mode (isHomeo_dOpIter 4 (isHomeo_boxFC mode)) (fixesGeOne_dOpIter 4 (fixesGeOne_boxFC mode))))
    (fixesGeOne_dOp (fixesGeOne_boxE mode))

theorem boxE_nb_of_le_inv32 {t : Dyad} (ht0 : Dyad.Lt Dyad.zero t) (ht : Dyad.Le t (Dyad.pow2Neg 5)) :
    Dyad.Eqv ((boxE .nb).fwd t) (Dyad.dbl t) := by
  let v := boxC (boxFC .nb) (boxFC .nb)
  have hvH : IsHomeo v := isHomeo_comp (isHomeo_dOp (isHomeo_boxFC .nb)) (isHomeo_dOp (isHomeo_boxFC .nb))
  have hvfix : FixesGeOne v := fixesGeOne_comp (isHomeo_dOp (isHomeo_boxFC .nb))
    (fixesGeOne_dOp (fixesGeOne_boxFC .nb)) (fixesGeOne_dOp (fixesGeOne_boxFC .nb))
  let q := Dyad.dbl (Dyad.dbl t)
  have hq0 : Dyad.Lt Dyad.zero q := Dyad.dbl_pos (Dyad.dbl_pos ht0)
  have hq_le8 : Dyad.Le q Dyad.eighth :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.dbl_le_dbl.mpr (Dyad.dbl_le_dbl.mpr ht))
  have hq_le4 : Dyad.Le q Dyad.quarter := Dyad.le_trans hq_le8 (by decide)
  have hdv_eqv : BijEqv (dOp v) (comp c2 c2) := by
    have h1 : BijEqv v (comp (cAt 1) (cAt 1)) := by
      unfold v boxC cAt; dsimp only [dOpIter]
      exact eqv_comp (isHomeo_dOp isHomeo_c0) (isHomeo_dOp (isHomeo_boxFC .nb))
        (eqv_dOp (boxFC_eqv_c0 .nb)) (eqv_dOp (boxFC_eqv_c0 .nb))
    have h2 : BijEqv (dOp (comp (cAt 1) (cAt 1))) (comp (cAt 2) (cAt 2)) :=
      dOp_comp (isHomeo_dOp isHomeo_c0) (isHomeo_dOp isHomeo_c0)
    have hc2 : c2 = cAt 2 := by rw [show c2 = cAt 2 from by unfold c2; rfl]
    rw [hc2]; exact eqv_trans (eqv_dOp h1) h2
  have hc2q : Dyad.Eqv (c2.fwd q) (Dyad.half q) := by
    have hc2 : c2 = cAt 2 := by unfold c2; rfl
    rw [hc2]; exact cAt_of_le_pow2Neg_succ 2 hq0 hq_le8
  have hc2hq : Dyad.Eqv (c2.fwd (Dyad.half q)) (Dyad.half (Dyad.half q)) := by
    have hc2 : c2 = cAt 2 := by unfold c2; rfl
    rw [hc2]; exact cAt_of_le_pow2Neg_succ 2 (Dyad.half_pos hq0) (Dyad.le_trans (Dyad.half_le_half.mpr hq_le8) (by decide))
  have hdv_q : Dyad.Eqv ((dOp v).fwd q) t := by
    refine Dyad.eqv_trans (hdv_eqv q hq0) ?_
    exact Dyad.eqv_trans (isHomeo_c2.congr_fwd hc2q)
      (Dyad.eqv_trans hc2hq (Dyad.eqv_trans (Dyad.half_congr (Dyad.half_dbl _)) (Dyad.half_dbl t)))
  have hinv := boxU_nb_local_inv hvH hvfix hq0 hq_le4
  exact Dyad.eqv_trans ((isHomeo_boxE .nb).congr_fwd (Dyad.eqv_symm hdv_q))
    (Dyad.eqv_trans hinv (Dyad.half_dbl (Dyad.dbl t)))

theorem boxP0_nb_agrees : AgreesOnPow2 5 (boxP0 .nb) (dOpIter 5 c0) := fun x hx0 _ =>
  dOpIter_congr 5 (boxFC_eqv_c0 .nb) x hx0

theorem boxP1_nb_agrees : AgreesOnPow2 5 (boxP1 .nb) (dOpIter 5 c1) := fun x hx0 _ => by
  have hc1 : c1 = cAt 1 := by unfold c1; rfl
  rw [hc1]
  have h : BijEqv (boxP1 .nb) (dOpIter 5 (cAt 1)) := by
    unfold boxP1 cAt; exact dOpIter_congr 6 (boxFC_eqv_c0 .nb)
  exact h x hx0

private theorem boxN_nb_agrees_aux (k : Nat) :
    AgreesOnPow2 5 (boxC (boxU .nb (dOpIter (3 + k) (boxFC .nb))) (boxE .nb)) (dOpIter 5 (cAt k).inv) := by
  intro x hx0 hx
  have hckH : IsHomeo (cAt k) := isHomeo_dOpIter k isHomeo_c0
  have hckfix : FixesGeOne (cAt k) := fixesGeOne_cAt k
  let f5 := dOpIter 5 (cAt k)
  have hf5H : IsHomeo f5 := isHomeo_dOpIter 5 hckH
  have hf5fix : FixesGeOne f5 := fixesGeOne_dOpIter 5 hckfix
  let u := f5.bwd x
  have hu0 : Dyad.Lt Dyad.zero u := hf5H.pos_bwd hx0
  have hu_le : Dyad.Le u (Dyad.pow2Neg 5) :=
    (Dyad.le_congr (Dyad.eqv_refl _)
      (isHomeo_bwd_eqv_of_fwd_eqv hf5H (Dyad.pow2Neg_pos 5) (dOpIter_of_ge_pow2Neg 5 hckH hckfix (Dyad.le_refl _)))).mp
      ((isHomeo_inv hf5H).mono_fwd hx0 hx)
  have hfx : Dyad.Eqv (f5.fwd u) x := hf5H.fwd_bwd hx0
  let v := dOpIter (3 + k) (boxFC .nb)
  have hvH : IsHomeo v := isHomeo_dOpIter (3 + k) (isHomeo_boxFC .nb)
  have hvfix : FixesGeOne v := fixesGeOne_dOpIter (3 + k) (fixesGeOne_boxFC .nb)
  have hbuH : IsHomeo (boxU .nb v) := isHomeo_boxU .nb hvH
  have hbufix : FixesGeOne (boxU .nb v) := fixesGeOne_boxU .nb hvH hvfix
  have hdv_eq : BijEqv (dOp v) (dOpIter 4 (cAt k)) := by
    have h1 : BijEqv (dOp v) (dOpIter (4 + k) c0) := by
      have h' : dOp v = dOpIter (4 + k) (boxFC .nb) := by
        show dOp (dOpIter (3 + k) (boxFC .nb)) = dOpIter (4 + k) (boxFC .nb)
        have heq : 4 + k = (3 + k) + 1 := by omega
        rw [heq]; rfl
      rw [h']; exact dOpIter_congr (4 + k) (boxFC_eqv_c0 .nb)
    have h2 : dOpIter (4 + k) c0 = dOpIter 4 (cAt k) := by rw [dOpIter_add]; rfl
    rw [h2] at h1; exact h1
  have h2u_le : Dyad.Le (Dyad.dbl u) Dyad.quarter := by
    have h1 : Dyad.Le (Dyad.dbl u) (Dyad.pow2Neg 4) :=
      (Dyad.le_congr (Dyad.eqv_refl _) (by rfl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg 5)) (Dyad.pow2Neg 4))).mp
        (Dyad.dbl_le_dbl.mpr hu_le)
    exact Dyad.le_trans h1 (by decide)
  have h2x_eq : Dyad.Eqv (Dyad.dbl x) ((dOp v).fwd (Dyad.dbl u)) := by
    have hxh : Dyad.Le u Dyad.halfOne := Dyad.le_trans hu_le (by decide)
    have hf5u : Dyad.Eqv (f5.fwd u) (Dyad.half ((dOpIter 4 (cAt k)).fwd (Dyad.dbl u))) :=
      dOp_of_le_half (isHomeo_dOpIter 4 hckH) (fixesGeOne_dOpIter 4 hckfix) hu0 hxh
    have h1 := Dyad.eqv_trans (Dyad.dbl_congr (Dyad.eqv_symm hfx)) (Dyad.eqv_trans (Dyad.dbl_congr hf5u) (Dyad.dbl_half _))
    exact Dyad.eqv_trans h1 (Dyad.eqv_symm (hdv_eq (Dyad.dbl u) (Dyad.dbl_pos hu0)))
  have hstep1 : Dyad.Eqv ((dOp (boxU .nb v)).fwd x) (Dyad.half u) := by
    have h1 := dOp_of_le_half hbuH hbufix hx0 (Dyad.le_trans hx (by decide))
    have h2 := hbuH.congr_fwd h2x_eq
    have h3 := boxU_nb_local_inv hvH hvfix (Dyad.dbl_pos hu0) h2u_le
    exact Dyad.eqv_trans h1 (Dyad.half_congr (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 (Dyad.half_dbl u))))
  have hstep2 : Dyad.Eqv ((dOp (boxE .nb)).fwd (Dyad.half u)) u := by
    have h1 := dOp_of_le_half (isHomeo_boxE .nb) (fixesGeOne_boxE .nb) (Dyad.half_pos hu0)
      (Dyad.le_trans (Dyad.half_le_half.mpr hu_le) (by decide))
    have h2 := (isHomeo_boxE .nb).congr_fwd (Dyad.dbl_half u)
    have h3 := boxE_nb_of_le_inv32 hu0 hu_le
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr (Dyad.eqv_trans h2 h3)) (Dyad.half_dbl u))
  exact Dyad.eqv_trans ((isHomeo_dOp (isHomeo_boxE .nb)).congr_fwd hstep1)
    (Dyad.eqv_trans hstep2 (Dyad.eqv_symm (dOpIter_inv 5 (cAt k) x hx0)))

theorem boxN0_nb_agrees : AgreesOnPow2 5 (boxN0 .nb) (dOpIter 5 c0.inv) := boxN_nb_agrees_aux 0

theorem boxN1_nb_agrees : AgreesOnPow2 5 (boxN1 .nb) (dOpIter 5 c1.inv) := by
  have hc1 : c1 = cAt 1 := by unfold c1; rfl
  rw [hc1]; exact boxN_nb_agrees_aux 1

/-- Exact `68B6` `NB`-mode readout test wire `X^{D+7} ; hO⁻¹ ; vOut ; hO ; x^{D+7}`. -/
def readoutTestWire (mode : BridgeMode) (depth : Nat) (vOut : DyadBij) : DyadBij :=
  let a := depth + 7
  let hO := opBridge mode genx
  comp (comp (comp (comp (iter genX a) hO.inv) vOut) hO) (iter genx a)

theorem readoutTestWire_nb_exact (D : Nat) {vOut f : DyadBij} (hvH : IsHomeo vOut)
    (hfH : IsHomeo f) (hffix : FixesGeOne f)
    (hagr : AgreesOnPow2 (5 + D) vOut (dOpIter (5 + D) f)) :
    Dyad.Eqv ((readoutTestWire .nb D vOut).fwd Dyad.one) (Dyad.dbl (f.fwd Dyad.halfOne)) := by
  unfold readoutTestWire comp; dsimp only
  let a := D + 7
  let hO := opBridge .nb genx
  have hhOH := isHomeo_opBridge .nb isHomeo_genx
  have hhO_eq : BijEqv hO (betaFreeBridge genx) := by
    unfold hO opBridge nativeBetaBridge; dsimp only
    have hgt : Dyad.leb (genx.fwd Dyad.one) Dyad.one = false :=
      Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (genx_of_le_one (Dyad.le_refl _)))).mp (by decide))
    simp only [hgt, Bool.false_eq_true, ite_false]; exact eqv_refl _
  have s1 : Dyad.Eqv ((iter genX a).fwd Dyad.one) (Dyad.pow2Neg a) := iter_genX_at_one a
  have s2 : Dyad.Eqv (hO.bwd (Dyad.pow2Neg a)) (Dyad.pow2Neg (D + 6)) := by
    refine Dyad.eqv_trans (eqv_bwd hhOH (isHomeo_betaFreeBridge isHomeo_genx) hhO_eq (Dyad.pow2Neg_pos a)) ?_
    exact Dyad.eqv_trans (betaFreeBridge_bwd_of_le_half isHomeo_genx (Dyad.pow2Neg_pos a)
      (Dyad.pow2Neg_le_pow2Neg (by omega))) (by rfl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg (D + 6 + 1))) (Dyad.pow2Neg (D + 6)))
  have hle_dom : Dyad.Le (Dyad.pow2Neg (D + 6)) (Dyad.pow2Neg (5 + D)) :=
    Dyad.pow2Neg_le_pow2Neg (by omega)
  have hmul_eq : Dyad.Eqv (Dyad.mulPow2 (Dyad.pow2Neg (D + 6)) (5 + D)) Dyad.halfOne := by
    have h := Dyad.mulPow2_pow2Neg_eq (D + 6) (5 + D) (by omega)
    have h1 : D + 6 - (5 + D) = 1 := by omega
    rw [h1] at h; exact h
  have s3 : Dyad.Eqv (vOut.fwd (Dyad.pow2Neg (D + 6))) (Dyad.divPow2 (f.fwd Dyad.halfOne) (5 + D)) :=
    Dyad.eqv_trans (hagr _ (Dyad.pow2Neg_pos _) hle_dom)
      (Dyad.eqv_trans (dOpIter_of_le_pow2Neg (5 + D) hfH hffix (Dyad.pow2Neg_pos _) hle_dom)
        (Dyad.divPow2_congr (5 + D) (hfH.congr_fwd hmul_eq)))
  have hf_pos : Dyad.Lt Dyad.zero (f.fwd Dyad.halfOne) := hfH.pos_fwd (by decide)
  have hf_le1 : Dyad.Le (f.fwd Dyad.halfOne) Dyad.one :=
    fixesGeOne_fwd_le_one hfH hffix (by decide) (by decide)
  have hdiv_le1 : Dyad.Le (Dyad.divPow2 (f.fwd Dyad.halfOne) (5 + D)) Dyad.one := by
    have h1 := (Dyad.divPow2_le_iff (5 + D)).mpr hf_le1
    rw [Dyad.divPow2_one] at h1
    exact Dyad.le_trans h1 (Dyad.pow2Neg_le_pow2Neg (Nat.zero_le _))
  have s4 : Dyad.Eqv (hO.fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (5 + D)))
      (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)) := by
    have h := Dyad.eqv_trans (hhO_eq _ (Dyad.divPow2_pos (5 + D) hf_pos))
      (betaFreeBridge_of_le_one genx hdiv_le1)
    have hexp : 5 + D + 1 = D + 6 := by omega
    rw [← hexp]; exact h
  have hdiv_le_pow : Dyad.Le (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)) (Dyad.pow2Neg (D + 6)) := by
    have h1 := (Dyad.divPow2_le_iff (D + 6)).mpr hf_le1; rwa [Dyad.divPow2_one] at h1
  have s5a : Dyad.Eqv ((iter genx (D + 6)).fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)))
      (f.fwd Dyad.halfOne) :=
    Dyad.eqv_trans (iter_genx_of_le_pow2Neg (D + 6) (Dyad.divPow2_pos _ hf_pos) hdiv_le_pow)
      (Dyad.mulPow2_divPow2 _ (D + 6))
  have s5 : Dyad.Eqv ((iter genx a).fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)))
      (Dyad.dbl (f.fwd Dyad.halfOne)) := by
    have hstep : (iter genx a).fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)) =
        genx.fwd ((iter genx (D + 6)).fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6))) := rfl
    rw [hstep]
    exact Dyad.eqv_trans (isHomeo_genx.congr_fwd s5a) (genx_of_le_one hf_le1)
  have c1 := Dyad.eqv_trans (hhOH.congr_bwd s1) s2
  have c2 := Dyad.eqv_trans (hvH.congr_fwd c1) s3
  have c3 := Dyad.eqv_trans (hhOH.congr_fwd c2) s4
  exact Dyad.eqv_trans ((isHomeo_iter isHomeo_genx a).congr_fwd c3) s5

end DyadBij

open DyadBij (BridgeMode)

-- =============================================================================
-- SECTION 1: `QBF`, `UTLC`, `ClosedTerm`, Self-Delimiting Binary Encodings,
--            Direct Depth-Tracked BFLW Compiler `compileBFLW`,
--            Pure Semantic `NB` Readout (`7/8` vs `9/8`), & `BF` Mode Erasure
-- =============================================================================

/-- Quantified Boolean Formulas (de Bruijn indexed, matching `68B6` and `71D1`). -/
inductive QBF where
  | var     (idx : Nat)
  | not     (a : QBF)
  | and     (a b : QBF)
  | or      (a b : QBF)
  | forallQ (body : QBF)
  | existsQ (body : QBF)
  deriving DecidableEq, Repr

def qbfSize : QBF → Nat
  | .var _     => 1
  | .not a     => 1 + qbfSize a
  | .and a b   => 1 + qbfSize a + qbfSize b
  | .or a b    => 1 + qbfSize a + qbfSize b
  | .forallQ b => 1 + qbfSize b
  | .existsQ b => 1 + qbfSize b

def countQuants : QBF → Nat
  | .var _     => 0
  | .not a     => countQuants a
  | .and a b   => countQuants a + countQuants b
  | .or a b    => countQuants a + countQuants b
  | .forallQ b => 1 + countQuants b
  | .existsQ b => 1 + countQuants b

theorem qbfSize_pos (φ : QBF) : 1 ≤ qbfSize φ := by
  cases φ <;> simp [qbfSize] <;> omega

theorem countQuants_le_qbfSize (φ : QBF) : countQuants φ ≤ qbfSize φ := by
  induction φ with
  | var _ => simp [countQuants, qbfSize]
  | not a ih => simp [countQuants, qbfSize]; omega
  | and a b iha ihb => simp [countQuants, qbfSize]; omega
  | or a b iha ihb => simp [countQuants, qbfSize]; omega
  | forallQ b ih => simp [countQuants, qbfSize]; omega
  | existsQ b ih => simp [countQuants, qbfSize]; omega

def evalQBFAt (env : List Bool) : QBF → Bool
  | .var k     => env.getD k false
  | .not a     => !(evalQBFAt env a)
  | .and a b   => evalQBFAt env a && evalQBFAt env b
  | .or a b    => evalQBFAt env a || evalQBFAt env b
  | .forallQ b => evalQBFAt (false :: env) b && evalQBFAt (true :: env) b
  | .existsQ b => evalQBFAt (false :: env) b || evalQBFAt (true :: env) b

def evalQBF (φ : QBF) : Bool := evalQBFAt [] φ

/-- Bit `i` of natural number `j` (LSB = bit 0). -/
def bitOf (j i : Nat) : Bool := (j / 2 ^ i) % 2 == 1

/-- Environment of length `d` assigning de Bruijn index `k < d` to `bitOf j (d - 1 - k)`. -/
def bitsRev : Nat → Nat → List Bool
  | 0, _     => []
  | d + 1, j => bitOf j d :: bitsRev d j

theorem bitsRev_length (d j : Nat) : (bitsRev d j).length = d := by
  induction d with
  | zero => rfl
  | succ m ih => simp [bitsRev, ih]

theorem bitsRev_getD_lt : ∀ (d j k : Nat), k < d → (bitsRev d j).getD k false = bitOf j (d - 1 - k)
  | 0, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | m + 1, j, 0, _ => by simp [bitsRev]
  | m + 1, j, k + 1, hk => by
    simp only [bitsRev, List.getD_cons_succ]
    have hsub : m + 1 - 1 - (k + 1) = m - 1 - k := by omega
    rw [hsub]; exact bitsRev_getD_lt m j k (by omega)

theorem bitsRev_getD_ge (d j k : Nat) (hk : d ≤ k) : (bitsRev d j).getD k false = false := by
  have hlen : (bitsRev d j).length = d := bitsRev_length d j
  simp [List.getD, List.getElem?_eq_none (by omega : (bitsRev d j).length ≤ k)]

theorem bitsRev_succ_lt {d j : Nat} (hj : j < 2 ^ d) :
    bitsRev (d + 1) j = false :: bitsRev d j := by
  show bitOf j d :: bitsRev d j = false :: bitsRev d j
  have hd : j / 2 ^ d = 0 := Nat.div_eq_of_lt hj
  simp [bitOf, hd]

private theorem bitOf_add_pow2_lt {d m j : Nat} (hm : m < d) :
    bitOf (j + 2 ^ d) m = bitOf j m := by
  unfold bitOf
  have hsplit : 2 ^ d = 2 ^ m * 2 ^ (d - m) := by rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hdiv : (j + 2 ^ d) / 2 ^ m = j / 2 ^ m + 2 ^ (d - m) := by
    rw [hsplit, Nat.add_mul_div_left _ _ hpos]
  have heven : 2 ^ (d - m) % 2 = 0 := by
    have hdm : d - m = (d - m - 1) + 1 := by omega
    rw [hdm, Nat.pow_succ]; simp
  rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]

private theorem bitsRev_add_pow2_le : ∀ (m d j : Nat), m ≤ d → bitsRev m (j + 2 ^ d) = bitsRev m j
  | 0, _, _, _ => rfl
  | r + 1, d, j, hle => by
    simp only [bitsRev, bitOf_add_pow2_lt (by omega : r < d), bitsRev_add_pow2_le r d j (by omega)]

theorem bitsRev_succ_add {d j : Nat} (hj : j < 2 ^ d) :
    bitsRev (d + 1) (j + 2 ^ d) = true :: bitsRev d j := by
  show bitOf (j + 2 ^ d) d :: bitsRev d (j + 2 ^ d) = true :: bitsRev d j
  have hbit : bitOf (j + 2 ^ d) d = true := by
    unfold bitOf
    have hd : (j + 2 ^ d) / 2 ^ d = 1 := by
      have h1 := Nat.add_div_right j (Nat.two_pow_pos d)
      rw [Nat.div_eq_of_lt hj] at h1; exact h1
    rw [hd]; rfl
  rw [hbit, bitsRev_add_pow2_le d d j (Nat.le_refl _)]

/-- Untyped Lambda Calculus (de Bruijn indexed). -/
inductive UTLC where
  | var (idx : Nat)
  | lam (body : UTLC)
  | app (fn arg : UTLC)
  deriving DecidableEq, Repr

def UTLC.astSize : UTLC → Nat
  | .var _   => 1
  | .lam b   => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize

def UTLC.isClosedAt (depth : Nat) : UTLC → Bool
  | .var i   => decide (i < depth)
  | .lam b   => b.isClosedAt (depth + 1)
  | .app f a => f.isClosedAt depth && a.isClosedAt depth

def UTLC.isClosed (t : UTLC) : Bool := t.isClosedAt 0

theorem UTLC.isClosedAt_mono : ∀ (t : UTLC) {d1 d2 : Nat}, d1 ≤ d2 → t.isClosedAt d1 = true → t.isClosedAt d2 = true
  | .var i, _, _, hle, h => by simp [isClosedAt] at h ⊢; omega
  | .lam b, _, _, hle, h => isClosedAt_mono b (by omega) h
  | .app f a, _, _, hle, h => by
    simp only [isClosedAt, Bool.and_eq_true] at h ⊢
    exact ⟨isClosedAt_mono f hle h.1, isClosedAt_mono a hle h.2⟩

structure ClosedTerm where
  term   : UTLC
  closed : term.isClosed = true
  deriving DecidableEq, Repr

-- -----------------------------------------------------------------------------
-- Concrete Self-Delimiting Binary Encodings (`encodeBinNat`, `encodeQBF`, `encodeUTLC`, `encodeNBInput`)
-- -----------------------------------------------------------------------------

def encodeBinNatAux : Nat → Nat → List Bool
  | 0, _ => [false]
  | _ + 1, 0 => [false]
  | fuel + 1, n + 1 =>
    let m := n + 1
    true :: (m % 2 == 1) :: encodeBinNatAux fuel (m / 2)

def encodeBinNat (n : Nat) : List Bool := encodeBinNatAux (n + 1) n

theorem encodeBinNatAux_eq :
    ∀ (f1 f2 n : Nat), n < f1 → n < f2 → encodeBinNatAux f1 n = encodeBinNatAux f2 n
  | 0, _, _, h1, _ => by omega
  | _, 0, _, _, h2 => by omega
  | _ + 1, _ + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, n + 1, h1, h2 => by
    simp only [encodeBinNatAux]; congr 2
    exact encodeBinNatAux_eq f1 f2 ((n + 1) / 2) (by omega) (by omega)

theorem encodeBinNat_zero : encodeBinNat 0 = [false] := rfl

theorem encodeBinNat_succ (m : Nat) :
    encodeBinNat (m + 1) = true :: ((m + 1) % 2 == 1) :: encodeBinNat ((m + 1) / 2) := by
  unfold encodeBinNat; simp only [encodeBinNatAux]; congr 2
  exact encodeBinNatAux_eq (m + 1) ((m + 1) / 2 + 1) ((m + 1) / 2) (by omega) (by omega)

def decodeBinNatAux : Nat → List Bool → Option (Nat × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some (0, rest)
  | fuel + 1, true :: b :: rest =>
    match decodeBinNatAux fuel rest with
    | some (k, tail) => some (2 * k + (if b then 1 else 0), tail)
    | none => none
  | _ + 1, _ => none

def decodeBinNat (bs : List Bool) : Option (Nat × List Bool) :=
  decodeBinNatAux (bs.length + 1) bs

theorem decodeBinNatAux_encode_aux :
    ∀ (k n : Nat), n < k → ∀ (rest : List Bool) (fuel : Nat), (encodeBinNat n).length ≤ fuel →
      decodeBinNatAux fuel (encodeBinNat n ++ rest) = some (n, rest)
  | 0, _, hlt, _, _, _ => False.elim (Nat.not_lt_zero _ hlt)
  | _ + 1, 0, _, rest, fuel, hfuel => by
    cases fuel with
    | zero => rw [encodeBinNat_zero] at hfuel; exact False.elim (Nat.not_succ_le_zero 0 hfuel)
    | succ f => rw [encodeBinNat_zero]; rfl
  | k + 1, m + 1, hlt, rest, fuel, hfuel => by
    have hdiv : (m + 1) / 2 < k :=
      Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.succ_pos m) (Nat.lt_succ_self 1)) (Nat.le_of_lt_succ hlt)
    cases fuel with
    | zero => rw [encodeBinNat_succ] at hfuel; exact False.elim (Nat.not_succ_le_zero _ hfuel)
    | succ f =>
      rw [encodeBinNat_succ] at hfuel ⊢
      simp only [List.cons_append, decodeBinNatAux]
      have hf' : (encodeBinNat ((m + 1) / 2)).length ≤ f :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hfuel)
      rw [decodeBinNatAux_encode_aux k ((m + 1) / 2) hdiv rest f hf']; dsimp only
      have hdm : 2 * ((m + 1) / 2) + (m + 1) % 2 = m + 1 := Nat.div_add_mod (m + 1) 2
      have hlt2 : (m + 1) % 2 < 2 := Nat.mod_lt (m + 1) (Nat.zero_lt_succ 1)
      have hrec : 2 * ((m + 1) / 2) + (if ((m + 1) % 2 == 1) = true then 1 else 0) = m + 1 := by
        cases hmod : (m + 1) % 2 with
        | zero => rw [hmod] at hdm; exact hdm
        | succ r =>
          cases r with
          | zero => rw [hmod] at hdm; exact hdm
          | succ r' => rw [hmod] at hlt2; omega
      rw [hrec]

theorem decodeBinNatAux_encode (n : Nat) :
    ∀ (rest : List Bool) (fuel : Nat), (encodeBinNat n).length ≤ fuel →
      decodeBinNatAux fuel (encodeBinNat n ++ rest) = some (n, rest) :=
  decodeBinNatAux_encode_aux (n + 1) n (Nat.lt_succ_self n)

theorem decodeBinNat_encode (n : Nat) : decodeBinNat (encodeBinNat n) = some (n, []) := by
  unfold decodeBinNat
  have h := decodeBinNatAux_encode n [] ((encodeBinNat n).length + 1) (Nat.le_succ _)
  simpa using h

def encodeQBF : QBF → List Bool
  | .var k     => [false, false, false] ++ encodeBinNat k
  | .not a     => [false, false, true]  ++ encodeQBF a
  | .and a b   => [false, true,  false] ++ encodeQBF a ++ encodeQBF b
  | .or a b    => [false, true,  true]  ++ encodeQBF a ++ encodeQBF b
  | .forallQ b => [true,  false, false] ++ encodeQBF b
  | .existsQ b => [true,  false, true]  ++ encodeQBF b

theorem qbfSize_le_encodeQBF_len (φ : QBF) : qbfSize φ ≤ (encodeQBF φ).length := by
  induction φ with
  | var k => simp [qbfSize, encodeQBF]
  | not a ih => simp [qbfSize, encodeQBF]; omega
  | and a b iha ihb => simp [qbfSize, encodeQBF]; omega
  | or a b iha ihb => simp [qbfSize, encodeQBF]; omega
  | forallQ b ih => simp [qbfSize, encodeQBF]; omega
  | existsQ b ih => simp [qbfSize, encodeQBF]; omega

def decodeQBFAux : Nat → List Bool → Option (QBF × List Bool)
  | 0, _ => none
  | fuel + 1, false :: false :: false :: rest =>
    match decodeBinNatAux (fuel + 1) rest with
    | some (k, tail) => some (.var k, tail) | none => none
  | fuel + 1, false :: false :: true :: rest =>
    match decodeQBFAux fuel rest with
    | some (a, tail) => some (.not a, tail) | none => none
  | fuel + 1, false :: true :: false :: rest =>
    match decodeQBFAux fuel rest with
    | some (a, rest1) =>
      match decodeQBFAux fuel rest1 with
      | some (b, tail) => some (.and a b, tail) | none => none
    | none => none
  | fuel + 1, false :: true :: true :: rest =>
    match decodeQBFAux fuel rest with
    | some (a, rest1) =>
      match decodeQBFAux fuel rest1 with
      | some (b, tail) => some (.or a b, tail) | none => none
    | none => none
  | fuel + 1, true :: false :: false :: rest =>
    match decodeQBFAux fuel rest with
    | some (b, tail) => some (.forallQ b, tail) | none => none
  | fuel + 1, true :: false :: true :: rest =>
    match decodeQBFAux fuel rest with
    | some (b, tail) => some (.existsQ b, tail) | none => none
  | _ + 1, _ => none

def decodeQBF (bs : List Bool) : Option (QBF × List Bool) :=
  decodeQBFAux (bs.length + 1) bs

theorem decodeQBFAux_encode (φ : QBF) :
    ∀ (rest : List Bool) (fuel : Nat), (encodeQBF φ).length ≤ fuel →
      decodeQBFAux fuel (encodeQBF φ ++ rest) = some (φ, rest) := by
  induction φ with
  | var k =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.cons_append, List.nil_append, decodeQBFAux]
      have hf' : (encodeBinNat k).length ≤ f + 1 := by
        simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      rw [decodeBinNatAux_encode k rest (f + 1) hf']
  | not a ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.cons_append, List.nil_append, decodeQBFAux]
      rw [ih rest f (by simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)]
  | and a b iha ihb =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.append_assoc, List.cons_append, List.nil_append, decodeQBFAux]
      rw [iha (encodeQBF b ++ rest) f (by simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)]; dsimp only
      rw [ihb rest f (by simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)]
  | or a b iha ihb =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.append_assoc, List.cons_append, List.nil_append, decodeQBFAux]
      rw [iha (encodeQBF b ++ rest) f (by simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)]; dsimp only
      rw [ihb rest f (by simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)]
  | forallQ b ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.cons_append, List.nil_append, decodeQBFAux]
      rw [ih rest f (by simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)]
  | existsQ b ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.cons_append, List.nil_append, decodeQBFAux]
      rw [ih rest f (by simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)]

theorem decodeQBF_encode (φ : QBF) : decodeQBF (encodeQBF φ) = some (φ, []) := by
  unfold decodeQBF
  have h := decodeQBFAux_encode φ [] ((encodeQBF φ).length + 1) (Nat.le_succ _)
  rwa [List.append_nil] at h

def encodeUTLC : UTLC → List Bool
  | .var k   => [false, false] ++ encodeBinNat k
  | .lam b   => [false, true]  ++ encodeUTLC b
  | .app f a => [true,  false] ++ encodeUTLC f ++ encodeUTLC a

/-- Linear-time accumulator UTLC encoder (`O(|t|)`, zero `List.append` reversals in kernel!). -/
def encodeBinNatAcc : Nat → Nat → List Bool → List Bool
  | 0, _, acc => false :: acc
  | _ + 1, 0, acc => false :: acc
  | fuel + 1, n + 1, acc =>
    let m := n + 1
    true :: (m % 2 == 1) :: encodeBinNatAcc fuel (m / 2) acc

theorem encodeBinNatAcc_eq : ∀ (fuel n : Nat) (acc : List Bool),
    encodeBinNatAcc fuel n acc = encodeBinNatAux fuel n ++ acc
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | fuel + 1, n + 1, acc => by
    simp only [encodeBinNatAcc, encodeBinNatAux, List.cons_append]
    rw [encodeBinNatAcc_eq fuel ((n + 1) / 2) acc]

def encodeUTLCAcc : UTLC → List Bool → List Bool
  | .var k,   acc => false :: false :: encodeBinNatAcc (k + 1) k acc
  | .lam b,   acc => false :: true  :: encodeUTLCAcc b acc
  | .app f a, acc => true  :: false :: encodeUTLCAcc f (encodeUTLCAcc a acc)

theorem encodeUTLCAcc_eq (t : UTLC) : ∀ (acc : List Bool),
    encodeUTLCAcc t acc = encodeUTLC t ++ acc := by
  induction t with
  | var k =>
    intro acc
    simp only [encodeUTLCAcc, encodeUTLC, encodeBinNat, encodeBinNatAcc_eq, List.cons_append, List.nil_append]
  | lam b ih =>
    intro acc
    simp only [encodeUTLCAcc, encodeUTLC, ih, List.cons_append, List.nil_append]
  | app f a ihf iha =>
    intro acc
    simp only [encodeUTLCAcc, encodeUTLC, ihf, iha, List.append_assoc, List.cons_append, List.nil_append]

def decodeUTLCAux : Nat → List Bool → Option (UTLC × List Bool)
  | 0, _ => none
  | fuel + 1, false :: false :: rest =>
    match decodeBinNatAux (fuel + 1) rest with
    | some (k, tail) => some (.var k, tail) | none => none
  | fuel + 1, false :: true :: rest =>
    match decodeUTLCAux fuel rest with
    | some (b, tail) => some (.lam b, tail) | none => none
  | fuel + 1, true :: false :: rest =>
    match decodeUTLCAux fuel rest with
    | some (f, rest1) =>
      match decodeUTLCAux fuel rest1 with
      | some (a, tail) => some (.app f a, tail) | none => none
    | none => none
  | _ + 1, _ => none

def encodeNBInputRaw (t : UTLC) (u : Nat) : List Bool := encodeUTLCAcc t (encodeBinNat u)
def encodeNBInput (T : ClosedTerm) (u : Nat) : List Bool := encodeNBInputRaw T.term u

theorem encodeNBInputRaw_eq (t : UTLC) (u : Nat) :
    encodeNBInputRaw t u = encodeUTLC t ++ encodeBinNat u :=
  encodeUTLCAcc_eq t (encodeBinNat u)

def decodeNBInput (bs : List Bool) : Option (UTLC × Nat × List Bool) :=
  match decodeUTLCAux (bs.length + 1) bs with
  | some (t, rest) =>
    match decodeBinNatAux (bs.length + 1) rest with
    | some (u, tail) => some (t, u, tail) | none => none
  | none => none

theorem decodeUTLCAux_encode (t : UTLC) :
    ∀ (rest : List Bool) (fuel : Nat), (encodeUTLC t).length ≤ fuel →
      decodeUTLCAux fuel (encodeUTLC t ++ rest) = some (t, rest) := by
  induction t with
  | var k =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeUTLC, List.cons_append, List.nil_append, decodeUTLCAux]
      rw [decodeBinNatAux_encode k rest (f + 1) (by simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)]
  | lam b ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeUTLC, List.cons_append, List.nil_append, decodeUTLCAux]
      rw [ih rest f (by simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)]
  | app fn arg ihf iha =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeUTLC, List.append_assoc, List.cons_append, List.nil_append, decodeUTLCAux]
      rw [ihf (encodeUTLC arg ++ rest) f (by simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)]; dsimp only
      rw [iha rest f (by simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega)]

theorem decodeNBInput_encode (T : ClosedTerm) (u : Nat) :
    decodeNBInput (encodeNBInput T u) = some (T.term, u, []) := by
  unfold decodeNBInput encodeNBInput
  rw [encodeNBInputRaw_eq]
  have h1 := decodeUTLCAux_encode T.term (encodeBinNat u) ((encodeUTLC T.term ++ encodeBinNat u).length + 1)
    (by simp only [List.length_append]; omega)
  rw [h1]; dsimp only
  have h2 := decodeBinNatAux_encode u [] ((encodeUTLC T.term ++ encodeBinNat u).length + 1)
    (by simp only [List.length_append]; omega)
  rw [List.append_nil] at h2; rw [h2]

-- -----------------------------------------------------------------------------
-- Closed UTLC Box Combinators & Depth-Tracked `LayerGate` (`lWord`) Semantics
-- -----------------------------------------------------------------------------

def utI : UTLC := .lam (.var 0)
def utK : UTLC := .lam (.lam (.var 1))
def utS : UTLC := .lam (.app (.var 0) utI)
def utW (t : UTLC) : UTLC := .app (.lam t) utI
def utFC : UTLC := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utA (f : UTLC) : UTLC := .lam (.app f (.var 0))
def utC (f g : UTLC) : UTLC := .lam (.app g (.app f (.var 0)))
def utU (f : UTLC) : UTLC := .lam (.app (utW utS) (.app (.app f utK) (.var 0)))
def utE : UTLC := utU (utC utFC utFC)
def utIterA : Nat → UTLC → UTLC
  | 0, f => f | k + 1, f => utA (utIterA k f)
def utP0 : UTLC := utIterA 5 utFC
def utP1 : UTLC := utIterA 6 utFC
def utN0 : UTLC := utC (utU (utIterA 3 utFC)) utE
def utN1 : UTLC := utC (utU (utIterA 4 utFC)) utE
def utIterW : Nat → UTLC → UTLC
  | 0, t => t | k + 1, t => utW (utIterW k t)

def utApplyWord (curDepth : Nat) : List Nat → UTLC → UTLC
  | [], acc => acc
  | a :: rest, acc => utApplyWord curDepth rest (.app (.var (curDepth - a)) acc)

theorem ut_base_closed :
    utI.isClosed = true ∧ utK.isClosed = true ∧ utS.isClosed = true ∧ utFC.isClosed = true ∧
    utP0.isClosed = true ∧ utP1.isClosed = true ∧ utN0.isClosed = true ∧ utN1.isClosed = true := by
  decide

theorem utIterW_closed (k : Nat) {t : UTLC} {d : Nat} (ht : t.isClosedAt d = true) :
    (utIterW k t).isClosedAt d = true := by
  induction k with
  | zero => exact ht
  | succ m ih =>
    simp only [utIterW, utW, UTLC.isClosedAt, Bool.and_eq_true]
    exact ⟨UTLC.isClosedAt_mono _ (Nat.le_succ d) ih, UTLC.isClosedAt_mono utI (Nat.zero_le d) ut_base_closed.1⟩

theorem utApplyWord_closed (curDepth : Nat) (ws : List Nat) (acc : UTLC)
    (hws : ∀ a ∈ ws, a < curDepth) (hacc : acc.isClosedAt (curDepth + 1) = true) :
    (utApplyWord curDepth ws acc).isClosedAt (curDepth + 1) = true := by
  induction ws generalizing acc with
  | nil => exact hacc
  | cons a tl ih =>
    apply ih
    · intro x hx; exact hws x (by simp [hx])
    · have ha : a < curDepth := hws a (by simp)
      simp only [UTLC.isClosedAt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hacc⟩

/-- Compact depth-tracked box-circuit gate (`lWord ws` compiles to `λy. v_{k} (... (v_1 y) ...)`). -/
inductive LayerGate where
  | lP0
  | lP1
  | lN0
  | lN1
  | lWord (ws : List Nat)
  deriving DecidableEq, Repr

structure LayeredBoxProg where
  gates : List LayerGate
  out   : Nat
  depth : Nat
  deriving DecidableEq, Repr

def evalLayerGateVal (mode : BridgeMode) (gs : List LayerGate) : Nat → Nat → DyadBij
  | 0, _ => DyadBij.id
  | fuel + 1, idx =>
    match gs.getD idx .lP0 with
    | .lP0      => DyadBij.boxP0 mode
    | .lP1      => DyadBij.boxP1 mode
    | .lN0      => DyadBij.boxN0 mode
    | .lN1      => DyadBij.boxN1 mode
    | .lWord ws => DyadBij.boxWord (ws.map (evalLayerGateVal mode gs fuel))

def evalLayerGate (mode : BridgeMode) (gs : List LayerGate) (idx : Nat) : DyadBij :=
  evalLayerGateVal mode gs (idx + 1) idx

theorem isHomeo_evalLayerGateVal (mode : BridgeMode) (gs : List LayerGate) :
    ∀ fuel idx, IsHomeo (evalLayerGateVal mode gs fuel idx)
  | 0, _ => DyadBij.isHomeo_id
  | fuel + 1, idx => by
    unfold evalLayerGateVal; split
    · exact DyadBij.isHomeo_boxP0 mode
    · exact DyadBij.isHomeo_boxP1 mode
    · exact DyadBij.isHomeo_boxN0 mode
    · exact DyadBij.isHomeo_boxN1 mode
    · rename_i ws
      exact DyadBij.isHomeo_dOp (DyadBij.isHomeo_composeList (fun v hv => by
        rcases List.mem_map.mp hv with ⟨a, _, rfl⟩
        exact isHomeo_evalLayerGateVal mode gs fuel a))

theorem fixesGeOne_evalLayerGateVal (mode : BridgeMode) (gs : List LayerGate) :
    ∀ fuel idx, FixesGeOne (evalLayerGateVal mode gs fuel idx)
  | 0, _ => DyadBij.fixesGeOne_id
  | fuel + 1, idx => by
    unfold evalLayerGateVal; split
    · exact DyadBij.fixesGeOne_boxP0 mode
    · exact DyadBij.fixesGeOne_boxP1 mode
    · exact DyadBij.fixesGeOne_boxN0 mode
    · exact DyadBij.fixesGeOne_boxN1 mode
    · rename_i ws
      exact DyadBij.fixesGeOne_dOp (DyadBij.fixesGeOne_composeList
        (fun v hv => by rcases List.mem_map.mp hv with ⟨a, _, rfl⟩; exact isHomeo_evalLayerGateVal mode gs fuel a)
        (fun v hv => by rcases List.mem_map.mp hv with ⟨a, _, rfl⟩; exact fixesGeOne_evalLayerGateVal mode gs fuel a))

theorem isHomeo_evalLayerGate (mode : BridgeMode) (gs : List LayerGate) (idx : Nat) :
    IsHomeo (evalLayerGate mode gs idx) := isHomeo_evalLayerGateVal mode gs (idx + 1) idx

theorem fixesGeOne_evalLayerGate (mode : BridgeMode) (gs : List LayerGate) (idx : Nat) :
    FixesGeOne (evalLayerGate mode gs idx) := fixesGeOne_evalLayerGateVal mode gs (idx + 1) idx

/-- Exact well-formedness & depth coherence for `LayerGate` circuits (`ws.length ≤ 6`). -/
def LayerGateWF (deps : List Nat) (idx d : Nat) : LayerGate → Prop
  | .lP0 | .lP1 | .lN0 | .lN1 => d = 0
  | .lWord ws => ws.length ≤ 6 ∧ 1 ≤ d ∧ ∀ a ∈ ws, a < idx ∧ deps.getD a 0 + 1 = d

def LayerStateWF (gs : List LayerGate) (deps : List Nat) : Prop :=
  deps.length = gs.length ∧ ∀ i, i < gs.length → LayerGateWF deps i (deps.getD i 0) (gs.getD i .lP0)

def LayerPref (gs1 gs2 : List LayerGate) (d1 d2 : List Nat) : Prop :=
  gs1.length ≤ gs2.length ∧ d1.length ≤ d2.length ∧
  (∀ i, i < gs1.length → gs2.getD i .lP0 = gs1.getD i .lP0) ∧
  (∀ i, i < d1.length → d2.getD i 0 = d1.getD i 0)

theorem layerPref_refl (gs : List LayerGate) (deps : List Nat) : LayerPref gs gs deps deps :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem layerPref_trans {g1 g2 g3 : List LayerGate} {d1 d2 d3 : List Nat}
    (h1 : LayerPref g1 g2 d1 d2) (h2 : LayerPref g2 g3 d2 d3) : LayerPref g1 g3 d1 d3 :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1,
   fun i hi => (h2.2.2.1 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2.2.1 i hi),
   fun i hi => (h2.2.2.2 i (Nat.lt_of_lt_of_le hi h1.2.1)).trans (h1.2.2.2 i hi)⟩

theorem list_getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

theorem list_getD_snoc_eq {α : Type} (xs : List α) (g d : α) :
    (xs ++ [g]).getD xs.length d = g := by
  simp [List.getD]

theorem evalLayerGateVal_indep (mode : BridgeMode) {gs1 gs2 : List LayerGate} {deps : List Nat}
    (hwf : LayerStateWF gs1 deps) (hp : ∀ i, i < gs1.length → gs2.getD i .lP0 = gs1.getD i .lP0) :
    ∀ f1 f2 idx, idx < gs1.length → idx < f1 → idx < f2 →
      evalLayerGateVal mode gs2 f2 idx = evalLayerGateVal mode gs1 f1 idx := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ m ih =>
    intro f2 idx hlt h1 h2
    cases f2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ m2 =>
      unfold evalLayerGateVal; rw [hp idx hlt]
      have hg := hwf.2 idx hlt
      cases he : gs1.getD idx .lP0 with
      | lP0 | lP1 | lN0 | lN1 => rfl
      | lWord ws =>
        rw [he] at hg; unfold LayerGateWF at hg; dsimp only
        congr 1; apply List.map_congr_left
        intro a ha
        have ha_lt : a < idx := (hg.2.2 a ha).1
        exact ih m2 a (Nat.lt_trans ha_lt hlt) (by omega) (by omega)

theorem evalLayerGate_of_pref (mode : BridgeMode) {gs1 gs2 : List LayerGate} {d1 d2 : List Nat}
    (hwf : LayerStateWF gs1 d1) (hp : LayerPref gs1 gs2 d1 d2) {i : Nat} (hi : i < gs1.length) :
    evalLayerGate mode gs2 i = evalLayerGate mode gs1 i :=
  evalLayerGateVal_indep mode hwf hp.2.2.1 (i + 1) (i + 1) i hi (by omega) (by omega)

theorem layerSnoc_spec (gs : List LayerGate) (deps : List Nat) (g : LayerGate) (d : Nat)
    (hwf : LayerStateWF gs deps) (hg : LayerGateWF deps gs.length d g) :
    LayerStateWF (gs ++ [g]) (deps ++ [d]) ∧
    LayerPref gs (gs ++ [g]) deps (deps ++ [d]) ∧
    (gs ++ [g]).length = gs.length + 1 ∧
    (deps ++ [d]).getD gs.length 0 = d ∧
    (∀ mode, match g with
      | .lP0 => evalLayerGate mode (gs ++ [g]) gs.length = DyadBij.boxP0 mode
      | .lP1 => evalLayerGate mode (gs ++ [g]) gs.length = DyadBij.boxP1 mode
      | .lN0 => evalLayerGate mode (gs ++ [g]) gs.length = DyadBij.boxN0 mode
      | .lN1 => evalLayerGate mode (gs ++ [g]) gs.length = DyadBij.boxN1 mode
      | .lWord ws => evalLayerGate mode (gs ++ [g]) gs.length = DyadBij.boxWord (ws.map (evalLayerGate mode gs))) := by
  have hlenG : (gs ++ [g]).length = gs.length + 1 := by simp
  have hlenD : (deps ++ [d]).length = (gs ++ [g]).length := by simp [hwf.1]
  have hp : LayerPref gs (gs ++ [g]) deps (deps ++ [d]) :=
    ⟨by omega, by simp, fun i hi => list_getD_append_left gs [g] i .lP0 hi,
     fun i hi => list_getD_append_left deps [d] i 0 hi⟩
  have hwf' : LayerStateWF (gs ++ [g]) (deps ++ [d]) := by
    refine ⟨hlenD, fun i hi => ?_⟩
    rw [hlenG] at hi
    by_cases hlt : i < gs.length
    · rw [list_getD_append_left gs [g] i .lP0 hlt, list_getD_append_left deps [d] i 0 (by rw [hwf.1]; exact hlt)]
      have hgi := hwf.2 i hlt
      cases he : gs.getD i .lP0 with
      | lP0 | lP1 | lN0 | lN1 => rw [he] at hgi; exact hgi
      | lWord ws =>
        rw [he] at hgi; unfold LayerGateWF at hgi ⊢
        refine ⟨hgi.1, hgi.2.1, fun a ha => ?_⟩
        have ha' := hgi.2.2 a ha
        rw [list_getD_append_left deps [d] a 0 (by rw [hwf.1]; exact Nat.lt_trans ha'.1 hlt)]
        exact ha'
    · have heq : i = gs.length := by omega
      subst heq
      rw [list_getD_snoc_eq, show (deps ++ [d]).getD gs.length 0 = d from by rw [← hwf.1]; exact list_getD_snoc_eq _ _ 0]
      cases g with
      | lP0 | lP1 | lN0 | lN1 => exact hg
      | lWord ws =>
        unfold LayerGateWF at hg ⊢
        refine ⟨hg.1, hg.2.1, fun a ha => ?_⟩
        have ha' := hg.2.2 a ha
        rw [list_getD_append_left deps [d] a 0 (by rw [hwf.1]; exact ha'.1)]
        exact ha'
  have hdep_snoc : (deps ++ [d]).getD gs.length 0 = d := by rw [← hwf.1]; exact list_getD_snoc_eq _ _ 0
  refine ⟨hwf', hp, hlenG, hdep_snoc, fun mode => ?_⟩
  cases g with
  | lP0 | lP1 | lN0 | lN1 => unfold evalLayerGate evalLayerGateVal; rw [list_getD_snoc_eq]
  | lWord ws =>
    dsimp only; unfold evalLayerGate evalLayerGateVal; rw [list_getD_snoc_eq]; dsimp only
    unfold LayerGateWF at hg
    congr 1; apply List.map_congr_left
    intro a ha
    have ha_lt := (hg.2.2 a ha).1
    exact evalLayerGateVal_indep mode hwf hp.2.2.1 (a + 1) gs.length a ha_lt (by omega) ha_lt

/-- Compiles `LayeredBoxProg` to `let`-bound closed UTLC + readout `W^{a-1}(S) (f_o W^a(I))`. -/
def compileLayerGatesToUTLC (depth out : Nat) : Nat → List LayerGate → UTLC
  | total, [] =>
    let a := depth + 7
    let foIdx := total - 1 - out
    .app (utIterW (a - 1) utS) (.app (.var foIdx) (utIterW a utI))
  | curDepth, g :: rest =>
    let rhs : UTLC := match g with
      | .lP0      => utP0
      | .lP1      => utP1
      | .lN0      => utN0
      | .lN1      => utN1
      | .lWord ws => .lam (utApplyWord curDepth ws (.var 0))
    .app (.lam (compileLayerGatesToUTLC depth out (curDepth + 1) rest)) rhs

def compileLayeredToUTLC (lp : LayeredBoxProg) : UTLC :=
  compileLayerGatesToUTLC lp.depth lp.out 0 lp.gates

theorem compileLayerGatesToUTLC_closed (depth out : Nat) :
    ∀ (rest pref : List LayerGate) (deps : List Nat),
      LayerStateWF (pref ++ rest) deps → out < (pref ++ rest).length →
      (compileLayerGatesToUTLC depth out pref.length rest).isClosedAt pref.length = true := by
  intro rest
  induction rest with
  | nil =>
    intro pref _ _ hout
    simp only [List.append_nil] at hout
    simp only [compileLayerGatesToUTLC, UTLC.isClosedAt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨utIterW_closed _ (UTLC.isClosedAt_mono utS (Nat.zero_le _) ut_base_closed.2.2.1),
            ⟨by omega, utIterW_closed _ (UTLC.isClosedAt_mono utI (Nat.zero_le _) ut_base_closed.1)⟩⟩
  | cons g tl ih =>
    intro pref deps hwf hout
    unfold compileLayerGatesToUTLC UTLC.isClosedAt
    rw [Bool.and_eq_true]
    have hassoc : pref ++ (g :: tl) = (pref ++ [g]) ++ tl := by simp
    have hlen1 : (pref ++ [g]).length = pref.length + 1 := by simp
    have hbody := ih (pref ++ [g]) deps (by rwa [← hassoc]) (by rwa [← hassoc])
    rw [hlen1] at hbody
    refine ⟨hbody, ?_⟩
    have hg_wf : LayerGateWF deps pref.length (deps.getD pref.length 0) g := by
      have h := hwf.2 pref.length (by simp)
      have hget : (pref ++ g :: tl).getD pref.length .lP0 = g := by simp [List.getD]
      rwa [hget] at h
    cases g with
    | lP0 => exact UTLC.isClosedAt_mono utP0 (Nat.zero_le _) ut_base_closed.2.2.2.2.1
    | lP1 => exact UTLC.isClosedAt_mono utP1 (Nat.zero_le _) ut_base_closed.2.2.2.2.2.1
    | lN0 => exact UTLC.isClosedAt_mono utN0 (Nat.zero_le _) ut_base_closed.2.2.2.2.2.2.1
    | lN1 => exact UTLC.isClosedAt_mono utN1 (Nat.zero_le _) ut_base_closed.2.2.2.2.2.2.2
    | lWord ws =>
      unfold LayerGateWF at hg_wf
      simp only [UTLC.isClosedAt]
      exact utApplyWord_closed pref.length ws (.var 0) (fun a ha => (hg_wf.2.2 a ha).1)
        (by simp [UTLC.isClosedAt])

-- -----------------------------------------------------------------------------
-- Direct Depth-Tracked BFLW Builder (1-to-1 with `bflwCompileProg` Bytecode!)
-- -----------------------------------------------------------------------------

structure Reg where
  pos : Nat
  neg : Nat
  dep : Nat
  deriving DecidableEq, Repr

def bInv (r : Reg) : Reg := ⟨r.neg, r.pos, r.dep⟩

def bEmit (gs : List LayerGate) (g : LayerGate) : List LayerGate × Nat :=
  (gs ++ [g], gs.length)

def bPadStep (gs : List LayerGate) (r : Reg) : List LayerGate × Reg :=
  let (gs1, p) := bEmit gs (.lWord [r.pos])
  let (gs2, n) := bEmit gs1 (.lWord [r.neg])
  (gs2, ⟨p, n, r.dep + 1⟩)

def bPadDiff (gs : List LayerGate) (r : Reg) : Nat → List LayerGate × Reg
  | 0     => (gs, r)
  | k + 1 => let (gs1, r1) := bPadStep gs r; bPadDiff gs1 r1 k

def bPadTo (gs : List LayerGate) (r : Reg) (target : Nat) : List LayerGate × Reg :=
  bPadDiff gs r (target - r.dep)

def bPairWord (gs : List LayerGate) (d : Nat) (wPos wNeg : List Nat) : List LayerGate × Reg :=
  let (gs1, p) := bEmit gs (.lWord wPos)
  let (gs2, n) := bEmit gs1 (.lWord wNeg)
  (gs2, ⟨p, n, d + 1⟩)

def bComp (gs : List LayerGate) (u v : Reg) : List LayerGate × Reg :=
  let d := max u.dep v.dep
  let (gs1, u1) := bPadTo gs u d
  let (gs2, v1) := bPadTo gs1 v d
  bPairWord gs2 d [u1.pos, v1.pos] [v1.neg, u1.neg]

def bConj (gs : List LayerGate) (u v : Reg) : List LayerGate × Reg :=
  let d := max u.dep v.dep
  let (gs1, u1) := bPadTo gs u d
  let (gs2, v1) := bPadTo gs1 v d
  bPairWord gs2 d [v1.neg, u1.pos, v1.pos] [v1.neg, u1.neg, v1.pos]

def bComm (gs : List LayerGate) (u v : Reg) : List LayerGate × Reg :=
  let d := max u.dep v.dep
  let (gs1, u1) := bPadTo gs u d
  let (gs2, v1) := bPadTo gs1 v d
  bPairWord gs2 d [u1.neg, v1.neg, u1.pos, v1.pos] [v1.neg, u1.neg, v1.pos, u1.pos]

def bRepeatStep (gs : List LayerGate) (u p : Reg) : List LayerGate × Reg :=
  let d := max u.dep p.dep
  let (gs1, u1) := bPadTo gs u d
  let (gs2, p1) := bPadTo gs1 p d
  bPairWord gs2 d [u1.pos, p1.neg, u1.pos, p1.pos] [p1.neg, u1.neg, p1.pos, u1.neg]

def bNeg (gs : List LayerGate) (rT u : Reg) : List LayerGate × Reg :=
  bComp gs rT (bInv u)

def bAnd (gs : List LayerGate) (rD rBD u v : Reg) : List LayerGate × Reg :=
  let (gs1, a) := bConj gs u rD
  let (gs2, b) := bConj gs1 v rBD
  bComm gs2 a b

def bOr (gs : List LayerGate) (rD rBD rT u v : Reg) : List LayerGate × Reg :=
  let (gs1, nu) := bNeg gs rT u
  let (gs2, nv) := bNeg gs1 rT v
  let (gs3, a)  := bAnd gs2 rD rBD nu nv
  bNeg gs3 rT a

/-- Fixed 25-gate BFLW base header constructing `c0, c1, rId, bJ, dJ, GJ, hRead` (max depth `4`). -/
structure BFLWBaseRegs where
  gates : List LayerGate
  rC0   : Reg
  rC1   : Reg
  rId   : Reg
  rB    : Reg
  rD    : Reg
  rGJ   : Reg
  rH    : Reg
  deriving DecidableEq, Repr

def bEmitBase : BFLWBaseRegs :=
  let gs0 : List LayerGate := [.lP0, .lP1, .lN0, .lN1]
  let rC0 : Reg := ⟨0, 2, 0⟩
  let rC1 : Reg := ⟨1, 3, 0⟩
  let (gs1, idIdx) := bEmit gs0 (.lWord [])
  let rId : Reg := ⟨idIdx, idIdx, 1⟩
  let (gs2, c0_1) := bPadStep gs1 rC0
  let (gs3, c1_1) := bPadStep gs2 rC1
  let (gs4, rC2)  := bPairWord gs3 0 [2, 1, 0] [2, 3, 0]
  let (gs5, rC3)  := bPairWord gs4 0 [2, 2, 1, 0, 0] [2, 2, 3, 0, 0]
  let (gs6, rB)   := bPairWord gs5 1 [c1_1.pos, c1_1.pos, rC2.neg, c1_1.neg]
                                     [c1_1.pos, rC2.pos, c1_1.neg, c1_1.neg]
  let (gs7, rD)   := bPairWord gs6 1 [c1_1.pos, rC2.pos, rC2.pos, rC3.neg, rC2.neg, c1_1.neg]
                                     [c1_1.pos, rC2.pos, rC3.pos, rC2.neg, rC2.neg, c1_1.neg]
  let (gs8, rH)   := bPairWord gs7 1 [c1_1.pos, rC2.pos, rC3.pos, c1_1.neg, c1_1.neg, c0_1.neg]
                                     [c0_1.pos, c1_1.pos, c1_1.pos, rC3.neg, rC2.neg, c1_1.neg]
  let (gs9, rE)   := bPairWord gs8 2 [rB.neg, rD.pos, rB.pos] [rB.neg, rD.neg, rB.pos]
  let (gs10, rB3) := bPadStep gs9 rB
  let (gs11, rGJ) := bPairWord gs10 3 [rB3.neg, rE.pos, rB3.pos, rE.neg]
                                      [rE.pos, rB3.neg, rE.neg, rB3.pos]
  ⟨gs11, rC0, rC1, rId, rB, rD, rGJ, rH⟩

def bEmitPowersLoop (gs : List LayerGate) (cur : Reg) : Nat → List LayerGate × List Reg
  | 0 => (gs, [])
  | n + 1 =>
    let (gs1, nxt) := bComp gs cur cur
    let (gs2, rest) := bEmitPowersLoop gs1 nxt n
    (gs2, cur :: rest)

def bEmitRepeatLoop (gs : List LayerGate) (u : Reg) : List Reg → List LayerGate × Reg
  | [] => (gs, u)
  | p :: ps =>
    let (gs1, u1) := bRepeatStep gs u p
    bEmitRepeatLoop gs1 u1 ps

def bEmitOneVarLoop (i : Nat) : Nat → List LayerGate → Reg → List Reg → List LayerGate × Reg
  | _, gs, u, [] => (gs, u)
  | k, gs, u, p :: ps =>
    let (gs1, u1) := if k == i then bConj gs u p else bRepeatStep gs u p
    bEmitOneVarLoop i (k + 1) gs1 u1 ps

def bEmitAllVarsAux (rGJ : Reg) (pows : List Reg) : Nat → Nat → List LayerGate → List LayerGate × List Reg
  | _, 0, gs => (gs, [])
  | i, rem + 1, gs =>
    let (gs1, v) := bEmitOneVarLoop i 0 gs rGJ pows
    let (gs2, rest) := bEmitAllVarsAux rGJ pows (i + 1) rem gs1
    (gs2, v :: rest)

def bEmitQBF (rId rD rBD rT : Reg) (pows vars : List Reg) (d : Nat) (gs : List LayerGate) :
    QBF → List LayerGate × Reg
  | .var k =>
    if k < d then (gs, vars.getD (d - 1 - k) rId) else (gs, rId)
  | .not a =>
    let (gs1, u) := bEmitQBF rId rD rBD rT pows vars d gs a
    bNeg gs1 rT u
  | .and a b =>
    let (gs1, u) := bEmitQBF rId rD rBD rT pows vars d gs a
    let (gs2, v) := bEmitQBF rId rD rBD rT pows vars d gs1 b
    bAnd gs2 rD rBD u v
  | .or a b =>
    let (gs1, u) := bEmitQBF rId rD rBD rT pows vars d gs a
    let (gs2, v) := bEmitQBF rId rD rBD rT pows vars d gs1 b
    bOr gs2 rD rBD rT u v
  | .forallQ body =>
    let (gs1, u) := bEmitQBF rId rD rBD rT pows vars (d + 1) gs body
    let p := pows.getD d rId
    let (gs2, uSh) := bConj gs1 u (bInv p)
    bAnd gs2 rD rBD u uSh
  | .existsQ body =>
    let (gs1, u) := bEmitQBF rId rD rBD rT pows vars (d + 1) gs body
    let p := pows.getD d rId
    let (gs2, uSh) := bConj gs1 u (bInv p)
    bOr gs2 rD rBD rT u uSh

def bEmitEpilogue (rT rGJ rH : Reg) (gs : List LayerGate) (uQ : Reg) : LayeredBoxProg :=
  let rNeg := bNeg gs rT uQ
  let d := rNeg.2.dep
  let rGJ1 := bPadTo rNeg.1 rGJ d
  let rH1  := bPadTo rGJ1.1 rH d
  let rOut := bEmit rH1.1 (.lWord [rH1.2.neg, rNeg.2.pos, rNeg.2.pos, rGJ1.2.neg, rH1.2.pos])
  ⟨rOut.1, rOut.2, d + 1⟩

/-- **Complete Direct Depth-Tracked BFLW `QBF → LayeredBoxProg` Compiler**! -/
def compileBFLWLayered (φ : QBF) : LayeredBoxProg :=
  let N := countQuants φ
  let base := bEmitBase
  let rPows := bEmitPowersLoop base.gates base.rC0 N
  let rB    := bEmitRepeatLoop rPows.1 base.rB rPows.2
  let rD    := bEmitRepeatLoop rB.1 base.rD rPows.2
  let rT    := bEmitRepeatLoop rD.1 base.rGJ rPows.2
  let rBD   := bComp rT.1 (bInv rB.2) rD.2
  let rVars := bEmitAllVarsAux base.rGJ rPows.2 0 N rBD.1
  let rQ    := bEmitQBF base.rId rD.2 rBD.2 rT.2 rPows.2 rVars.2 0 rVars.1 φ
  bEmitEpilogue rT.2 base.rGJ base.rH rQ.1 rQ.2

/-- Exact `NB` step budget for `compileBFLW φ` (`8 * M + 3`, matching `runLayeredOpNet` bound). -/
def nbBudget (φ : QBF) : Nat :=
  8 * (compileBFLWLayered φ).gates.length + 3

-- -----------------------------------------------------------------------------
-- Exact Semantic Verification of `compileBFLWLayered`
-- -----------------------------------------------------------------------------

/-- Semantic validity invariant for register `r` representing `f ∈ F` at depth `r.dep`. -/
structure RegValid (gs : List LayerGate) (deps : List Nat) (r : Reg) (f : DyadBij) : Prop where
  pos_lt  : r.pos < gs.length
  neg_lt  : r.neg < gs.length
  pos_dep : deps.getD r.pos 0 = r.dep
  neg_dep : deps.getD r.neg 0 = r.dep
  homeo   : IsHomeo f
  fixes   : FixesGeOne f
  agr_pos : DyadBij.AgreesOnPow2 (5 + r.dep) (evalLayerGate .nb gs r.pos) (DyadBij.dOpIter (5 + r.dep) f)
  agr_neg : DyadBij.AgreesOnPow2 (5 + r.dep) (evalLayerGate .nb gs r.neg) (DyadBij.dOpIter (5 + r.dep) f.inv)

theorem regValid_mono {gs1 gs2 : List LayerGate} {d1 d2 : List Nat} {r : Reg} {f : DyadBij}
    (hwf : LayerStateWF gs1 d1) (hp : LayerPref gs1 gs2 d1 d2) (hr : RegValid gs1 d1 r f) :
    RegValid gs2 d2 r f := by
  rcases hr with ⟨hp1, hn1, hd1, hd2, hfH, hfF, ha1, ha2⟩
  refine ⟨Nat.lt_of_lt_of_le hp1 hp.1, Nat.lt_of_lt_of_le hn1 hp.1,
    (hp.2.2.2 r.pos (by rw [hwf.1]; exact hp1)).trans hd1,
    (hp.2.2.2 r.neg (by rw [hwf.1]; exact hn1)).trans hd2, hfH, hfF, ?_, ?_⟩
  · rw [evalLayerGate_of_pref .nb hwf hp hp1]; exact ha1
  · rw [evalLayerGate_of_pref .nb hwf hp hn1]; exact ha2

theorem regValid_congr {gs : List LayerGate} {deps : List Nat} {r : Reg} {f g : DyadBij}
    (hr : RegValid gs deps r f) (hgH : IsHomeo g) (hgF : FixesGeOne g) (heq : BijEqv f g) :
    RegValid gs deps r g := by
  rcases hr with ⟨hp1, hn1, hd1, hd2, hfH, _, ha1, ha2⟩
  refine ⟨hp1, hn1, hd1, hd2, hgH, hgF, ?_, ?_⟩
  · intro x hx0 hx
    exact Dyad.eqv_trans (ha1 x hx0 hx) (DyadBij.dOpIter_congr (5 + r.dep) heq x hx0)
  · intro x hx0 hx
    exact Dyad.eqv_trans (ha2 x hx0 hx)
      (DyadBij.dOpIter_congr (5 + r.dep) (DyadBij.eqv_inv hfH hgH heq) x hx0)

theorem regValid_inv {gs : List LayerGate} {deps : List Nat} {r : Reg} {f : DyadBij}
    (hr : RegValid gs deps r f) : RegValid gs deps (bInv r) f.inv := by
  rcases hr with ⟨hp1, hn1, hd1, hd2, hfH, hfF, ha1, ha2⟩
  refine ⟨hn1, hp1, hd2, hd1, DyadBij.isHomeo_inv hfH, DyadBij.fixesGeOne_inv hfH hfF, ha2, ?_⟩
  intro x hx0 hx
  exact Dyad.eqv_trans (ha1 x hx0 hx) (DyadBij.dOpIter_congr (5 + r.dep) (DyadBij.eqv_symm (DyadBij.inv_inv f)) x hx0)

private theorem bEmit_word_spec (gs : List LayerGate) (deps : List Nat) (d : Nat)
    (ws : List Nat) (fs : List DyadBij)
    (hwf : LayerStateWF gs deps) (hlen : ws.length ≤ 6) (hflen : ws.length = fs.length)
    (hfsH : ∀ f ∈ fs, IsHomeo f) (hfsF : ∀ f ∈ fs, FixesGeOne f)
    (hws : ∀ i, i < ws.length →
      ws.getD i 0 < gs.length ∧ deps.getD (ws.getD i 0) 0 = d ∧
      DyadBij.AgreesOnPow2 (5 + d) (evalLayerGate .nb gs (ws.getD i 0))
        (DyadBij.dOpIter (5 + d) (fs.getD i DyadBij.id))) :
    let r := bEmit gs (.lWord ws)
    let deps' := deps ++ [d + 1]
    LayerStateWF r.1 deps' ∧ LayerPref gs r.1 deps deps' ∧
    r.1.length = gs.length + 1 ∧ r.2 < r.1.length ∧ deps'.getD r.2 0 = d + 1 ∧
    DyadBij.AgreesOnPow2 (5 + (d + 1)) (evalLayerGate .nb r.1 r.2)
      (DyadBij.dOpIter (5 + (d + 1)) (DyadBij.composeList fs)) := by
  have hgwf : LayerGateWF deps gs.length (d + 1) (.lWord ws) := by
    refine ⟨hlen, by omega, fun a ha => ?_⟩
    rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
    have hwi := hws i hi
    have hget : ws.getD i 0 = ws[i] := by simp [List.getD, hi]
    rw [hget] at hwi
    exact ⟨hwi.1, by omega⟩
  have hs := layerSnoc_spec gs deps (.lWord ws) (d + 1) hwf hgwf
  refine ⟨hs.1, hs.2.1, hs.2.2.1, by unfold bEmit; dsimp only; omega, hs.2.2.2.1, ?_⟩
  unfold bEmit; dsimp only
  rw [hs.2.2.2.2 .nb]
  unfold DyadBij.boxWord
  have hcomp_agr : DyadBij.AgreesOnPow2 (5 + d)
      (DyadBij.composeList (ws.map (evalLayerGate .nb gs)))
      (DyadBij.dOpIter (5 + d) (DyadBij.composeList fs)) := by
    apply DyadBij.agreesOnPow2_composeList (5 + d) (ws.map (evalLayerGate .nb gs)) fs
      (by simp [hflen])
      (fun u hu => by rcases List.mem_map.mp hu with ⟨a, _, rfl⟩; exact isHomeo_evalLayerGate .nb gs a)
      hfsH hfsF
    intro i hi
    rw [List.length_map] at hi
    have hget : (ws.map (evalLayerGate .nb gs)).getD i DyadBij.id = evalLayerGate .nb gs (ws.getD i 0) := by
      simp [List.getD, hi]
    rw [hget]
    exact (hws i hi).2.2
  have hcompH : IsHomeo (DyadBij.composeList (ws.map (evalLayerGate .nb gs))) :=
    DyadBij.isHomeo_composeList (fun u hu => by rcases List.mem_map.mp hu with ⟨a, _, rfl⟩; exact isHomeo_evalLayerGate .nb gs a)
  have hcompF : FixesGeOne (DyadBij.composeList (ws.map (evalLayerGate .nb gs))) :=
    DyadBij.fixesGeOne_composeList
      (fun u hu => by rcases List.mem_map.mp hu with ⟨a, _, rfl⟩; exact isHomeo_evalLayerGate .nb gs a)
      (fun u hu => by rcases List.mem_map.mp hu with ⟨a, _, rfl⟩; exact fixesGeOne_evalLayerGate .nb gs a)
  exact DyadBij.agreesOnPow2_dOp hcompH
    (DyadBij.isHomeo_dOpIter (5 + d) (DyadBij.isHomeo_composeList hfsH))
    hcompF
    (DyadBij.fixesGeOne_dOpIter (5 + d) (DyadBij.fixesGeOne_composeList hfsH hfsF))
    hcomp_agr

private theorem bPairWord_spec (gs : List LayerGate) (deps : List Nat) (d : Nat)
    (wP wN : List Nat) (fPs fNs : List DyadBij) (f : DyadBij)
    (hwf : LayerStateWF gs deps) (hLP : wP.length ≤ 6) (hLN : wN.length ≤ 6)
    (hflenP : wP.length = fPs.length) (hflenN : wN.length = fNs.length)
    (hfH : IsHomeo f) (hfF : FixesGeOne f)
    (hfsPH : ∀ g ∈ fPs, IsHomeo g) (hfsPF : ∀ g ∈ fPs, FixesGeOne g)
    (hfsNH : ∀ g ∈ fNs, IsHomeo g) (hfsNF : ∀ g ∈ fNs, FixesGeOne g)
    (heqP : BijEqv (DyadBij.composeList fPs) f) (heqN : BijEqv (DyadBij.composeList fNs) f.inv)
    (hwsP : ∀ i, i < wP.length →
      wP.getD i 0 < gs.length ∧ deps.getD (wP.getD i 0) 0 = d ∧
      DyadBij.AgreesOnPow2 (5 + d) (evalLayerGate .nb gs (wP.getD i 0))
        (DyadBij.dOpIter (5 + d) (fPs.getD i DyadBij.id)))
    (hwsN : ∀ i, i < wN.length →
      wN.getD i 0 < gs.length ∧ deps.getD (wN.getD i 0) 0 = d ∧
      DyadBij.AgreesOnPow2 (5 + d) (evalLayerGate .nb gs (wN.getD i 0))
        (DyadBij.dOpIter (5 + d) (fNs.getD i DyadBij.id))) :
    let r := bPairWord gs d wP wN
    ∃ deps', LayerStateWF r.1 deps' ∧ LayerPref gs r.1 deps deps' ∧
      r.1.length = gs.length + 2 ∧ r.2.dep = d + 1 ∧ RegValid r.1 deps' r.2 f := by
  unfold bPairWord; dsimp only
  let r1 := bEmit gs (.lWord wP)
  have h1 := bEmit_word_spec gs deps d wP fPs hwf hLP hflenP hfsPH hfsPF hwsP; dsimp only at h1
  let d1 := deps ++ [d + 1]
  have hwsN1 : ∀ i, i < wN.length →
      wN.getD i 0 < r1.1.length ∧ d1.getD (wN.getD i 0) 0 = d ∧
      DyadBij.AgreesOnPow2 (5 + d) (evalLayerGate .nb r1.1 (wN.getD i 0))
        (DyadBij.dOpIter (5 + d) (fNs.getD i DyadBij.id)) := by
    intro i hi; have h := hwsN i hi
    refine ⟨Nat.lt_of_lt_of_le h.1 h1.2.1.1, (h1.2.1.2.2.2 _ (by rw [hwf.1]; exact h.1)).trans h.2.1, ?_⟩
    rw [evalLayerGate_of_pref .nb hwf h1.2.1 h.1]; exact h.2.2
  have h2 := bEmit_word_spec r1.1 d1 d wN fNs h1.1 hLN hflenN hfsNH hfsNF hwsN1; dsimp only at h2
  refine ⟨d1 ++ [d + 1], h2.1, layerPref_trans h1.2.1 h2.2.1, ?_, rfl, ?_⟩
  · have l1 : (bEmit gs (.lWord wP)).1.length = gs.length + 1 := h1.2.2.1
    have l2 : (bEmit (bEmit gs (.lWord wP)).1 (.lWord wN)).1.length = (bEmit gs (.lWord wP)).1.length + 1 := h2.2.2.1
    omega
  · refine ⟨Nat.lt_of_lt_of_le h1.2.2.2.1 h2.2.1.1, h2.2.2.2.1,
      (h2.2.1.2.2.2 _ (by rw [h1.1.1]; exact h1.2.2.2.1)).trans h1.2.2.2.2.1,
      h2.2.2.2.2.1, hfH, hfF, ?_, ?_⟩
    · intro x hx0 hx
      rw [evalLayerGate_of_pref .nb h1.1 h2.2.1 h1.2.2.2.1]
      exact Dyad.eqv_trans (h1.2.2.2.2.2 x hx0 hx) (DyadBij.dOpIter_congr (5 + (d + 1)) heqP x hx0)
    · intro x hx0 hx
      exact Dyad.eqv_trans (h2.2.2.2.2.2 x hx0 hx) (DyadBij.dOpIter_congr (5 + (d + 1)) heqN x hx0)

theorem bPadStep_spec (gs : List LayerGate) (deps : List Nat) (r : Reg) (f : DyadBij)
    (hwf : LayerStateWF gs deps) (hr : RegValid gs deps r f) :
    let res := bPadStep gs r
    ∃ deps', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
      res.1.length = gs.length + 2 ∧ res.2.dep = r.dep + 1 ∧ RegValid res.1 deps' res.2 f := by
  unfold bPadStep
  have h := bPairWord_spec gs deps r.dep [r.pos] [r.neg] [f] [f.inv] f hwf (by simp) (by simp) rfl rfl
    hr.homeo hr.fixes
    (fun g hg => by simp at hg; subst hg; exact hr.homeo)
    (fun g hg => by simp at hg; subst hg; exact hr.fixes)
    (fun g hg => by simp at hg; subst hg; exact DyadBij.isHomeo_inv hr.homeo)
    (fun g hg => by simp at hg; subst hg; exact DyadBij.fixesGeOne_inv hr.homeo hr.fixes)
    (DyadBij.comp_id_right f) (DyadBij.comp_id_right f.inv)
    (fun i hi => by match i with | 0 => exact ⟨hr.pos_lt, hr.pos_dep, hr.agr_pos⟩ | _ + 1 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with | 0 => exact ⟨hr.neg_lt, hr.neg_dep, hr.agr_neg⟩ | _ + 1 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  exact h

theorem bPadDiff_spec (k : Nat) :
    ∀ (gs : List LayerGate) (deps : List Nat) (r : Reg) (f : DyadBij),
      LayerStateWF gs deps → RegValid gs deps r f →
      let res := bPadDiff gs r k
      ∃ deps', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
        res.1.length = gs.length + 2 * k ∧ res.2.dep = r.dep + k ∧ RegValid res.1 deps' res.2 f := by
  induction k with
  | zero =>
    intro gs deps r f hwf hr
    exact ⟨deps, hwf, layerPref_refl gs deps, by simp [bPadDiff], by simp [bPadDiff], hr⟩
  | succ m ih =>
    intro gs deps r f hwf hr
    unfold bPadDiff; dsimp only
    rcases bPadStep_spec gs deps r f hwf hr with ⟨d1, hwf1, hp1, hl1, hd1, hr1⟩
    rcases ih _ d1 _ f hwf1 hr1 with ⟨d2, hwf2, hp2, hl2, hd2, hr2⟩
    exact ⟨d2, hwf2, layerPref_trans hp1 hp2, by omega, by omega, hr2⟩

theorem bPadTo_spec (gs : List LayerGate) (deps : List Nat) (r : Reg) (target : Nat) (f : DyadBij)
    (hwf : LayerStateWF gs deps) (hr : RegValid gs deps r f) (hle : r.dep ≤ target) :
    let res := bPadTo gs r target
    ∃ deps', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
      res.1.length = gs.length + 2 * (target - r.dep) ∧ res.2.dep = target ∧ RegValid res.1 deps' res.2 f := by
  unfold bPadTo
  rcases bPadDiff_spec (target - r.dep) gs deps r f hwf hr with ⟨d', hwf', hp', hl', hd', hr'⟩
  exact ⟨d', hwf', hp', hl', by omega, hr'⟩

private theorem composeList_2 (a b : DyadBij) : BijEqv (DyadBij.composeList [a, b]) (DyadBij.comp a b) :=
  fun _ _ => Dyad.eqv_refl _

private theorem composeList_3 (a b c : DyadBij) :
    BijEqv (DyadBij.composeList [a, b, c]) (DyadBij.comp (DyadBij.comp a b) c) :=
  fun _ _ => Dyad.eqv_refl _

private theorem composeList_4 (a b c d : DyadBij) :
    BijEqv (DyadBij.composeList [a, b, c, d]) (DyadBij.comp (DyadBij.comp a b) (DyadBij.comp c d)) :=
  fun _ _ => Dyad.eqv_refl _

theorem bComp_self_len (gs : List LayerGate) (cur : Reg) :
    (bComp gs cur cur).1.length = gs.length + 2 := by
  unfold bComp bPadTo; simp [Nat.sub_self, bPadDiff, bPairWord, bEmit]

theorem bComp_spec (gs : List LayerGate) (deps : List Nat) (u v : Reg) (fu fv : DyadBij)
    (hwf : LayerStateWF gs deps) (hu : RegValid gs deps u fu) (hv : RegValid gs deps v fv) :
    let res := bComp gs u v
    let d := max u.dep v.dep
    ∃ deps', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
      res.1.length ≤ gs.length + 2 * d + 2 ∧ res.2.dep = d + 1 ∧
      RegValid res.1 deps' res.2 (DyadBij.comp fu fv) := by
  unfold bComp; dsimp only
  let d := max u.dep v.dep
  rcases bPadTo_spec gs deps u d fu hwf hu (Nat.le_max_left _ _) with ⟨d1, hwf1, hp1, hl1, hdu1, hu1⟩
  have hv1_pre := regValid_mono hwf hp1 hv
  rcases bPadTo_spec _ d1 v d fv hwf1 hv1_pre (Nat.le_max_right _ _) with ⟨d2, hwf2, hp2, hl2, hdv1, hv1⟩
  have hu2 := regValid_mono hwf1 hp2 hu1
  have hlen_sum : (bPadTo (bPadTo gs u d).1 v d).1.length ≤ gs.length + 2 * d := by
    have hcases : u.dep ≤ v.dep ∨ v.dep ≤ u.dep := Nat.le_total _ _
    rcases hcases with hle | hle
    · have hm : d = v.dep := Nat.max_eq_right hle; omega
    · have hm : d = u.dep := Nat.max_eq_left hle; omega
  have hp := bPairWord_spec _ d2 d
    [(bPadTo gs u d).2.pos, (bPadTo (bPadTo gs u d).1 v d).2.pos]
    [(bPadTo (bPadTo gs u d).1 v d).2.neg, (bPadTo gs u d).2.neg]
    [fu, fv] [fv.inv, fu.inv] (DyadBij.comp fu fv) hwf2 (by simp) (by simp) rfl rfl
    (DyadBij.isHomeo_comp hu.homeo hv.homeo)
    (DyadBij.fixesGeOne_comp hv.homeo hu.fixes hv.fixes)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact hu.homeo; exact hv.homeo)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact hu.fixes; exact hv.fixes)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact DyadBij.isHomeo_inv hv.homeo; exact DyadBij.isHomeo_inv hu.homeo)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl; exact DyadBij.fixesGeOne_inv hv.homeo hv.fixes; exact DyadBij.fixesGeOne_inv hu.homeo hu.fixes)
    (composeList_2 fu fv) (composeList_2 fv.inv fu.inv)
    (fun i hi => by match i with
      | 0 => exact ⟨hu2.pos_lt, hu2.pos_dep.trans hdu1, by have h := hu2.agr_pos; rw [hdu1] at h; exact h⟩
      | 1 => exact ⟨hv1.pos_lt, hv1.pos_dep.trans hdv1, by have h := hv1.agr_pos; rw [hdv1] at h; exact h⟩
      | _ + 2 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with
      | 0 => exact ⟨hv1.neg_lt, hv1.neg_dep.trans hdv1, by have h := hv1.agr_neg; rw [hdv1] at h; exact h⟩
      | 1 => exact ⟨hu2.neg_lt, hu2.neg_dep.trans hdu1, by have h := hu2.agr_neg; rw [hdu1] at h; exact h⟩
      | _ + 2 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  rcases hp with ⟨d3, hwf3, hp3, hl3, hd3, hr3⟩
  dsimp only [d] at hlen_sum hl3 ⊢
  exact ⟨d3, hwf3, layerPref_trans hp1 (layerPref_trans hp2 hp3), by omega, hd3, hr3⟩

theorem bConj_spec (gs : List LayerGate) (deps : List Nat) (u v : Reg) (fu fv : DyadBij)
    (hwf : LayerStateWF gs deps) (hu : RegValid gs deps u fu) (hv : RegValid gs deps v fv) :
    let res := bConj gs u v
    let d := max u.dep v.dep
    ∃ deps', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
      res.1.length ≤ gs.length + 2 * d + 2 ∧ res.2.dep = d + 1 ∧
      RegValid res.1 deps' res.2 (DyadBij.conj fu fv) := by
  unfold bConj; dsimp only
  let d := max u.dep v.dep
  rcases bPadTo_spec gs deps u d fu hwf hu (Nat.le_max_left _ _) with ⟨d1, hwf1, hp1, hl1, hdu1, hu1⟩
  have hv1_pre := regValid_mono hwf hp1 hv
  rcases bPadTo_spec _ d1 v d fv hwf1 hv1_pre (Nat.le_max_right _ _) with ⟨d2, hwf2, hp2, hl2, hdv1, hv1⟩
  have hu2 := regValid_mono hwf1 hp2 hu1
  have hlen_sum : (bPadTo (bPadTo gs u d).1 v d).1.length ≤ gs.length + 2 * d := by
    rcases Nat.le_total u.dep v.dep with hle | hle
    · have hm : d = v.dep := Nat.max_eq_right hle; omega
    · have hm : d = u.dep := Nat.max_eq_left hle; omega
  have hfuH := hu.homeo; have hfuF := hu.fixes
  have hfvH := hv.homeo; have hfvF := hv.fixes
  have hp := bPairWord_spec _ d2 d
    [(bPadTo (bPadTo gs u d).1 v d).2.neg, (bPadTo gs u d).2.pos, (bPadTo (bPadTo gs u d).1 v d).2.pos]
    [(bPadTo (bPadTo gs u d).1 v d).2.neg, (bPadTo gs u d).2.neg, (bPadTo (bPadTo gs u d).1 v d).2.pos]
    [fv.inv, fu, fv] [fv.inv, fu.inv, fv] (DyadBij.conj fu fv) hwf2 (by simp) (by simp) rfl rfl
    (DyadBij.isHomeo_conj hfuH hfvH) (DyadBij.fixesGeOne_conj hfuH hfvH hfuF hfvF)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.isHomeo_inv hfvH; exact hfuH; exact hfvH)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv hfvH hfvF; exact hfuF; exact hfvF)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.isHomeo_inv hfvH; exact DyadBij.isHomeo_inv hfuH; exact hfvH)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv hfvH hfvF; exact DyadBij.fixesGeOne_inv hfuH hfuF; exact hfvF)
    (composeList_3 fv.inv fu fv) (composeList_3 fv.inv fu.inv fv)
    (fun i hi => by match i with
      | 0 => exact ⟨hv1.neg_lt, hv1.neg_dep.trans hdv1, by have h := hv1.agr_neg; rw [hdv1] at h; exact h⟩
      | 1 => exact ⟨hu2.pos_lt, hu2.pos_dep.trans hdu1, by have h := hu2.agr_pos; rw [hdu1] at h; exact h⟩
      | 2 => exact ⟨hv1.pos_lt, hv1.pos_dep.trans hdv1, by have h := hv1.agr_pos; rw [hdv1] at h; exact h⟩
      | _ + 3 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with
      | 0 => exact ⟨hv1.neg_lt, hv1.neg_dep.trans hdv1, by have h := hv1.agr_neg; rw [hdv1] at h; exact h⟩
      | 1 => exact ⟨hu2.neg_lt, hu2.neg_dep.trans hdu1, by have h := hu2.agr_neg; rw [hdu1] at h; exact h⟩
      | 2 => exact ⟨hv1.pos_lt, hv1.pos_dep.trans hdv1, by have h := hv1.agr_pos; rw [hdv1] at h; exact h⟩
      | _ + 3 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  rcases hp with ⟨d3, hwf3, hp3, hl3, hd3, hr3⟩
  dsimp only [d] at hlen_sum hl3 ⊢
  exact ⟨d3, hwf3, layerPref_trans hp1 (layerPref_trans hp2 hp3), by omega, hd3, hr3⟩

theorem bComm_spec (gs : List LayerGate) (deps : List Nat) (u v : Reg) (fu fv : DyadBij)
    (hwf : LayerStateWF gs deps) (hu : RegValid gs deps u fu) (hv : RegValid gs deps v fv) :
    let res := bComm gs u v
    let d := max u.dep v.dep
    ∃ deps', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
      res.1.length ≤ gs.length + 2 * d + 2 ∧ res.2.dep = d + 1 ∧
      RegValid res.1 deps' res.2 (DyadBij.comm fu fv) := by
  unfold bComm; dsimp only
  let d := max u.dep v.dep
  rcases bPadTo_spec gs deps u d fu hwf hu (Nat.le_max_left _ _) with ⟨d1, hwf1, hp1, hl1, hdu1, hu1⟩
  have hv1_pre := regValid_mono hwf hp1 hv
  rcases bPadTo_spec _ d1 v d fv hwf1 hv1_pre (Nat.le_max_right _ _) with ⟨d2, hwf2, hp2, hl2, hdv1, hv1⟩
  have hu2 := regValid_mono hwf1 hp2 hu1
  have hlen_sum : (bPadTo (bPadTo gs u d).1 v d).1.length ≤ gs.length + 2 * d := by
    rcases Nat.le_total u.dep v.dep with hle | hle
    · have hm : d = v.dep := Nat.max_eq_right hle; omega
    · have hm : d = u.dep := Nat.max_eq_left hle; omega
  have hfuH := hu.homeo; have hfuF := hu.fixes
  have hfvH := hv.homeo; have hfvF := hv.fixes
  have hcommF : FixesGeOne (DyadBij.comm fu fv) :=
    DyadBij.fixesGeOne_comp (DyadBij.isHomeo_comp hfuH hfvH)
      (DyadBij.fixesGeOne_comp (DyadBij.isHomeo_inv hfvH) (DyadBij.fixesGeOne_inv hfuH hfuF) (DyadBij.fixesGeOne_inv hfvH hfvF))
      (DyadBij.fixesGeOne_comp hfvH hfuF hfvF)
  have hinvEq : BijEqv (DyadBij.composeList [fv.inv, fu.inv, fv, fu]) (DyadBij.comm fu fv).inv :=
    fun _ _ => Dyad.eqv_refl _
  have hp := bPairWord_spec _ d2 d
    [(bPadTo gs u d).2.neg, (bPadTo (bPadTo gs u d).1 v d).2.neg, (bPadTo gs u d).2.pos, (bPadTo (bPadTo gs u d).1 v d).2.pos]
    [(bPadTo (bPadTo gs u d).1 v d).2.neg, (bPadTo gs u d).2.neg, (bPadTo (bPadTo gs u d).1 v d).2.pos, (bPadTo gs u d).2.pos]
    [fu.inv, fv.inv, fu, fv] [fv.inv, fu.inv, fv, fu] (DyadBij.comm fu fv) hwf2 (by simp) (by simp) rfl rfl
    (DyadBij.isHomeo_comm hfuH hfvH) hcommF
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_inv hfuH; exact DyadBij.isHomeo_inv hfvH; exact hfuH; exact hfvH)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv hfuH hfuF; exact DyadBij.fixesGeOne_inv hfvH hfvF; exact hfuF; exact hfvF)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_inv hfvH; exact DyadBij.isHomeo_inv hfuH; exact hfvH; exact hfuH)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv hfvH hfvF; exact DyadBij.fixesGeOne_inv hfuH hfuF; exact hfvF; exact hfuF)
    (composeList_4 fu.inv fv.inv fu fv) hinvEq
    (fun i hi => by match i with
      | 0 => exact ⟨hu2.neg_lt, hu2.neg_dep.trans hdu1, by have h := hu2.agr_neg; rw [hdu1] at h; exact h⟩
      | 1 => exact ⟨hv1.neg_lt, hv1.neg_dep.trans hdv1, by have h := hv1.agr_neg; rw [hdv1] at h; exact h⟩
      | 2 => exact ⟨hu2.pos_lt, hu2.pos_dep.trans hdu1, by have h := hu2.agr_pos; rw [hdu1] at h; exact h⟩
      | 3 => exact ⟨hv1.pos_lt, hv1.pos_dep.trans hdv1, by have h := hv1.agr_pos; rw [hdv1] at h; exact h⟩
      | _ + 4 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with
      | 0 => exact ⟨hv1.neg_lt, hv1.neg_dep.trans hdv1, by have h := hv1.agr_neg; rw [hdv1] at h; exact h⟩
      | 1 => exact ⟨hu2.neg_lt, hu2.neg_dep.trans hdu1, by have h := hu2.agr_neg; rw [hdu1] at h; exact h⟩
      | 2 => exact ⟨hv1.pos_lt, hv1.pos_dep.trans hdv1, by have h := hv1.agr_pos; rw [hdv1] at h; exact h⟩
      | 3 => exact ⟨hu2.pos_lt, hu2.pos_dep.trans hdu1, by have h := hu2.agr_pos; rw [hdu1] at h; exact h⟩
      | _ + 4 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  rcases hp with ⟨d3, hwf3, hp3, hl3, hd3, hr3⟩
  dsimp only [d] at hlen_sum hl3 ⊢
  exact ⟨d3, hwf3, layerPref_trans hp1 (layerPref_trans hp2 hp3), by omega, hd3, hr3⟩

theorem bRepeatStep_spec (gs : List LayerGate) (deps : List Nat) (u p : Reg) (fu fp : DyadBij)
    (hwf : LayerStateWF gs deps) (hu : RegValid gs deps u fu) (hpv : RegValid gs deps p fp) :
    let res := bRepeatStep gs u p
    let d := max u.dep p.dep
    ∃ deps', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
      res.1.length ≤ gs.length + 2 * d + 2 ∧ res.2.dep = d + 1 ∧
      RegValid res.1 deps' res.2 (DyadBij.comp fu (DyadBij.conj fu fp)) := by
  unfold bRepeatStep; dsimp only
  let d := max u.dep p.dep
  rcases bPadTo_spec gs deps u d fu hwf hu (Nat.le_max_left _ _) with ⟨d1, hwf1, hp1, hl1, hdu1, hu1⟩
  have hp1_pre := regValid_mono hwf hp1 hpv
  rcases bPadTo_spec _ d1 p d fp hwf1 hp1_pre (Nat.le_max_right _ _) with ⟨d2, hwf2, hp2, hl2, hdp1, hp1'⟩
  have hu2 := regValid_mono hwf1 hp2 hu1
  have hlen_sum : (bPadTo (bPadTo gs u d).1 p d).1.length ≤ gs.length + 2 * d := by
    rcases Nat.le_total u.dep p.dep with hle | hle
    · have hm : d = p.dep := Nat.max_eq_right hle; omega
    · have hm : d = u.dep := Nat.max_eq_left hle; omega
  have hfuH := hu.homeo; have hfuF := hu.fixes
  have hfpH := hpv.homeo; have hfpF := hpv.fixes
  have htargetH := DyadBij.isHomeo_comp hfuH (DyadBij.isHomeo_conj hfuH hfpH)
  have htargetF := DyadBij.fixesGeOne_comp (DyadBij.isHomeo_conj hfuH hfpH) hfuF (DyadBij.fixesGeOne_conj hfuH hfpH hfuF hfpF)
  have hp := bPairWord_spec _ d2 d
    [(bPadTo gs u d).2.pos, (bPadTo (bPadTo gs u d).1 p d).2.neg, (bPadTo gs u d).2.pos, (bPadTo (bPadTo gs u d).1 p d).2.pos]
    [(bPadTo (bPadTo gs u d).1 p d).2.neg, (bPadTo gs u d).2.neg, (bPadTo (bPadTo gs u d).1 p d).2.pos, (bPadTo gs u d).2.neg]
    [fu, fp.inv, fu, fp] [fp.inv, fu.inv, fp, fu.inv] (DyadBij.comp fu (DyadBij.conj fu fp)) hwf2 (by simp) (by simp) rfl rfl
    htargetH htargetF
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact hfuH; exact DyadBij.isHomeo_inv hfpH; exact hfuH; exact hfpH)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact hfuF; exact DyadBij.fixesGeOne_inv hfpH hfpF; exact hfuF; exact hfpF)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_inv hfpH; exact DyadBij.isHomeo_inv hfuH; exact hfpH; exact DyadBij.isHomeo_inv hfuH)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv hfpH hfpF; exact DyadBij.fixesGeOne_inv hfuH hfuF; exact hfpF; exact DyadBij.fixesGeOne_inv hfuH hfuF)
    (fun _ _ => Dyad.eqv_refl _) (fun _ _ => Dyad.eqv_refl _)
    (fun i hi => by match i with
      | 0 => exact ⟨hu2.pos_lt, hu2.pos_dep.trans hdu1, by have h := hu2.agr_pos; rw [hdu1] at h; exact h⟩
      | 1 => exact ⟨hp1'.neg_lt, hp1'.neg_dep.trans hdp1, by have h := hp1'.agr_neg; rw [hdp1] at h; exact h⟩
      | 2 => exact ⟨hu2.pos_lt, hu2.pos_dep.trans hdu1, by have h := hu2.agr_pos; rw [hdu1] at h; exact h⟩
      | 3 => exact ⟨hp1'.pos_lt, hp1'.pos_dep.trans hdp1, by have h := hp1'.agr_pos; rw [hdp1] at h; exact h⟩
      | _ + 4 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with
      | 0 => exact ⟨hp1'.neg_lt, hp1'.neg_dep.trans hdp1, by have h := hp1'.agr_neg; rw [hdp1] at h; exact h⟩
      | 1 => exact ⟨hu2.neg_lt, hu2.neg_dep.trans hdu1, by have h := hu2.agr_neg; rw [hdu1] at h; exact h⟩
      | 2 => exact ⟨hp1'.pos_lt, hp1'.pos_dep.trans hdp1, by have h := hp1'.agr_pos; rw [hdp1] at h; exact h⟩
      | 3 => exact ⟨hu2.neg_lt, hu2.neg_dep.trans hdu1, by have h := hu2.agr_neg; rw [hdu1] at h; exact h⟩
      | _ + 4 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  rcases hp with ⟨d3, hwf3, hp3, hl3, hd3, hr3⟩
  dsimp only [d] at hlen_sum hl3 ⊢
  exact ⟨d3, hwf3, layerPref_trans hp1 (layerPref_trans hp2 hp3), by omega, hd3, hr3⟩

-- Keep low-level gate builders opaque during elaboration of higher-level specs
attribute [irreducible] bPadStep bPadDiff bPadTo bPairWord bComp bConj bComm bRepeatStep

private theorem c1_conj_c0 : BijEqv (DyadBij.conj DyadBij.c1 DyadBij.c0) DyadBij.c2 := by
  have h1 : DyadBij.c1 = DyadBij.cAt 1 := by unfold DyadBij.c1; rfl
  have h2 : DyadBij.c2 = DyadBij.cAt 2 := by unfold DyadBij.c2; rfl
  rw [h1, h2]; exact DyadBij.conj_cAt_of_lt (i := 0) (k := 1) (by omega)

private theorem c3_word_eqv :
    BijEqv (DyadBij.composeList [DyadBij.c0.inv, DyadBij.c0.inv, DyadBij.c1, DyadBij.c0, DyadBij.c0]) DyadBij.c3 := by
  have h23 : BijEqv (DyadBij.conj DyadBij.c2 DyadBij.c0) DyadBij.c3 := by
    have h2 : DyadBij.c2 = DyadBij.cAt 2 := by unfold DyadBij.c2; rfl
    have h3 : DyadBij.c3 = DyadBij.cAt 3 := by unfold DyadBij.c3; rfl
    rw [h2, h3]; exact DyadBij.conj_cAt_of_lt (i := 0) (k := 2) (by omega)
  have hconj2 : BijEqv (DyadBij.conj (DyadBij.conj DyadBij.c1 DyadBij.c0) DyadBij.c0) DyadBij.c3 :=
    DyadBij.eqv_trans
      (DyadBij.eqv_conj (DyadBij.isHomeo_conj DyadBij.isHomeo_c1 DyadBij.isHomeo_c0) DyadBij.isHomeo_c2
        DyadBij.isHomeo_c0 DyadBij.isHomeo_c0 c1_conj_c0 (DyadBij.eqv_refl _)) h23
  intro x hx; exact hconj2 x hx

private theorem c3_inv_word_eqv :
    BijEqv (DyadBij.composeList [DyadBij.c0.inv, DyadBij.c0.inv, DyadBij.c1.inv, DyadBij.c0, DyadBij.c0]) DyadBij.c3.inv := by
  have hi := DyadBij.eqv_inv
    (DyadBij.isHomeo_composeList (vs := [DyadBij.c0.inv, DyadBij.c0.inv, DyadBij.c1, DyadBij.c0, DyadBij.c0])
      (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c0; exact DyadBij.isHomeo_c1; exact DyadBij.isHomeo_c0))
    DyadBij.isHomeo_c3 c3_word_eqv
  intro x hx; exact hi x hx

theorem bEmitBase_spec :
    ∃ deps,
      LayerStateWF bEmitBase.gates deps ∧
      bEmitBase.gates.length = 25 ∧
      bEmitBase.rC0.dep = 0 ∧ bEmitBase.rC1.dep = 0 ∧ bEmitBase.rId.dep = 1 ∧
      bEmitBase.rB.dep = 2 ∧ bEmitBase.rD.dep = 2 ∧ bEmitBase.rGJ.dep = 4 ∧ bEmitBase.rH.dep = 2 ∧
      RegValid bEmitBase.gates deps bEmitBase.rC0 DyadBij.c0 ∧
      RegValid bEmitBase.gates deps bEmitBase.rC1 DyadBij.c1 ∧
      RegValid bEmitBase.gates deps bEmitBase.rId DyadBij.id ∧
      RegValid bEmitBase.gates deps bEmitBase.rB DyadBij.bJ ∧
      RegValid bEmitBase.gates deps bEmitBase.rD DyadBij.dJ ∧
      RegValid bEmitBase.gates deps bEmitBase.rGJ DyadBij.GJ ∧
      RegValid bEmitBase.gates deps bEmitBase.rH DyadBij.hRead := by
  unfold bEmitBase; dsimp only
  let gs0 : List LayerGate := [.lP0, .lP1, .lN0, .lN1]
  let d0 : List Nat := [0, 0, 0, 0]
  have hwf0 : LayerStateWF gs0 d0 := ⟨rfl, fun i hi => by
    match i with | 0 | 1 | 2 | 3 => rfl | _ + 4 => exact False.elim (by simp only [gs0, List.length_cons, List.length_nil] at hi; omega)⟩
  have hC0 : RegValid gs0 d0 ⟨0, 2, 0⟩ DyadBij.c0 :=
    ⟨by decide, by decide, rfl, rfl, DyadBij.isHomeo_c0, DyadBij.fixesGeOne_c0, DyadBij.boxP0_nb_agrees, DyadBij.boxN0_nb_agrees⟩
  have hC1 : RegValid gs0 d0 ⟨1, 3, 0⟩ DyadBij.c1 :=
    ⟨by decide, by decide, rfl, rfl, DyadBij.isHomeo_c1, by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1,
     DyadBij.boxP1_nb_agrees, DyadBij.boxN1_nb_agrees⟩
  -- Gate 4: `rId = .lWord []`
  have hIdEmit := bEmit_word_spec gs0 d0 0 [] [] hwf0 (by decide) rfl (by simp) (by simp) (fun _ hi => by simp at hi)
  dsimp only at hIdEmit
  let gs1 := (bEmit gs0 (.lWord [])).1
  let d1 := d0 ++ [1]
  have hId1 : RegValid gs1 d1 ⟨(bEmit gs0 (.lWord [])).2, (bEmit gs0 (.lWord [])).2, 1⟩ DyadBij.id :=
    ⟨hIdEmit.2.2.2.1, hIdEmit.2.2.2.1, hIdEmit.2.2.2.2.1, hIdEmit.2.2.2.2.1,
     DyadBij.isHomeo_id, DyadBij.fixesGeOne_id, hIdEmit.2.2.2.2.2, hIdEmit.2.2.2.2.2⟩
  have hC0_1 := regValid_mono hwf0 hIdEmit.2.1 hC0
  have hC1_1 := regValid_mono hwf0 hIdEmit.2.1 hC1
  -- Gates 5..8: `c0_1`, `c1_1`
  let r_c0_1 := bPadStep gs1 ⟨0, 2, 0⟩
  rcases bPadStep_spec gs1 d1 ⟨0, 2, 0⟩ DyadBij.c0 hIdEmit.1 hC0_1 with ⟨d2, hwf2, hp2, hl2, hd2, hc0_1⟩
  let r_c1_1 := bPadStep r_c0_1.1 ⟨1, 3, 0⟩
  rcases bPadStep_spec r_c0_1.1 d2 ⟨1, 3, 0⟩ DyadBij.c1 hwf2 (regValid_mono hIdEmit.1 hp2 hC1_1) with ⟨d3, hwf3, hp3, hl3, hd3, hc1_1⟩
  have hp03 := layerPref_trans hIdEmit.2.1 (layerPref_trans hp2 hp3)
  have hC0_3 := regValid_mono hwf0 hp03 hC0
  have hC1_3 := regValid_mono hwf0 hp03 hC1
  -- Gates 9..10: `rC2 = c0⁻¹ · c1 · c0`
  let r_c2 := bPairWord r_c1_1.1 0 [2, 1, 0] [2, 3, 0]
  have hC2_res := bPairWord_spec r_c1_1.1 d3 0 [2, 1, 0] [2, 3, 0]
    [DyadBij.c0.inv, DyadBij.c1, DyadBij.c0] [DyadBij.c0.inv, DyadBij.c1.inv, DyadBij.c0]
    DyadBij.c2 hwf3 (by simp) (by simp) rfl rfl
    DyadBij.isHomeo_c2 (by unfold DyadBij.c2; exact DyadBij.fixesGeOne_cAt 2)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c0; exact DyadBij.isHomeo_c1; exact DyadBij.isHomeo_c0)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c0 DyadBij.fixesGeOne_c0; unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1; exact DyadBij.fixesGeOne_c0)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c0; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c1; exact DyadBij.isHomeo_c0)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c0 DyadBij.fixesGeOne_c0; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1); exact DyadBij.fixesGeOne_c0)
    c1_conj_c0 (DyadBij.eqv_inv (DyadBij.isHomeo_conj DyadBij.isHomeo_c1 DyadBij.isHomeo_c0) DyadBij.isHomeo_c2 c1_conj_c0)
    (fun i hi => by match i with
      | 0 => exact ⟨hC0_3.neg_lt, hC0_3.neg_dep, hC0_3.agr_neg⟩
      | 1 => exact ⟨hC1_3.pos_lt, hC1_3.pos_dep, hC1_3.agr_pos⟩
      | 2 => exact ⟨hC0_3.pos_lt, hC0_3.pos_dep, hC0_3.agr_pos⟩
      | _ + 3 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with
      | 0 => exact ⟨hC0_3.neg_lt, hC0_3.neg_dep, hC0_3.agr_neg⟩
      | 1 => exact ⟨hC1_3.neg_lt, hC1_3.neg_dep, hC1_3.agr_neg⟩
      | 2 => exact ⟨hC0_3.pos_lt, hC0_3.pos_dep, hC0_3.agr_pos⟩
      | _ + 3 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  rcases hC2_res with ⟨d4, hwf4, hp4, hl4, hd4, hC2_4⟩
  have hp04 := layerPref_trans hp03 hp4
  have hC0_4 := regValid_mono hwf0 hp04 hC0
  have hC1_4 := regValid_mono hwf0 hp04 hC1
  -- Gates 11..12: `rC3 = c0⁻¹ c0⁻¹ c1 c0 c0`
  let r_c3 := bPairWord r_c2.1 0 [2, 2, 1, 0, 0] [2, 2, 3, 0, 0]
  have hC3_res := bPairWord_spec r_c2.1 d4 0 [2, 2, 1, 0, 0] [2, 2, 3, 0, 0]
    [DyadBij.c0.inv, DyadBij.c0.inv, DyadBij.c1, DyadBij.c0, DyadBij.c0]
    [DyadBij.c0.inv, DyadBij.c0.inv, DyadBij.c1.inv, DyadBij.c0, DyadBij.c0]
    DyadBij.c3 hwf4 (by simp) (by simp) rfl rfl
    DyadBij.isHomeo_c3 (by unfold DyadBij.c3; exact DyadBij.fixesGeOne_cAt 3)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c0; exact DyadBij.isHomeo_c1; exact DyadBij.isHomeo_c0)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c0 DyadBij.fixesGeOne_c0; unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1; exact DyadBij.fixesGeOne_c0)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c0; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c1; exact DyadBij.isHomeo_c0)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c0 DyadBij.fixesGeOne_c0; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1); exact DyadBij.fixesGeOne_c0)
    c3_word_eqv c3_inv_word_eqv
    (fun i hi => by match i with
      | 0 | 1 => exact ⟨hC0_4.neg_lt, hC0_4.neg_dep, hC0_4.agr_neg⟩
      | 2 => exact ⟨hC1_4.pos_lt, hC1_4.pos_dep, hC1_4.agr_pos⟩
      | 3 | 4 => exact ⟨hC0_4.pos_lt, hC0_4.pos_dep, hC0_4.agr_pos⟩
      | _ + 5 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with
      | 0 | 1 => exact ⟨hC0_4.neg_lt, hC0_4.neg_dep, hC0_4.agr_neg⟩
      | 2 => exact ⟨hC1_4.neg_lt, hC1_4.neg_dep, hC1_4.agr_neg⟩
      | 3 | 4 => exact ⟨hC0_4.pos_lt, hC0_4.pos_dep, hC0_4.agr_pos⟩
      | _ + 5 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  rcases hC3_res with ⟨d5, hwf5, hp5, hl5, hd5, hC3_5⟩
  have hp35 := layerPref_trans hp4 hp5
  have hc0_5 := regValid_mono hwf2 (layerPref_trans hp3 hp35) hc0_1
  have hc1_5 := regValid_mono hwf3 hp35 hc1_1
  have hC2_5 := regValid_mono hwf4 hp5 hC2_4
  -- Gates 13..14: `rB = bJ`
  have hbJ_eq : DyadBij.bJ = DyadBij.comp (DyadBij.comp DyadBij.c1 DyadBij.c1) (DyadBij.comp DyadBij.c2.inv DyadBij.c1.inv) := by
    unfold DyadBij.bJ; rfl
  let r_B := bPairWord r_c3.1 1 [r_c1_1.2.pos, r_c1_1.2.pos, r_c2.2.neg, r_c1_1.2.neg]
                                [r_c1_1.2.pos, r_c2.2.pos, r_c1_1.2.neg, r_c1_1.2.neg]
  have hB_res := bPairWord_spec r_c3.1 d5 1
    [r_c1_1.2.pos, r_c1_1.2.pos, r_c2.2.neg, r_c1_1.2.neg]
    [r_c1_1.2.pos, r_c2.2.pos, r_c1_1.2.neg, r_c1_1.2.neg]
    [DyadBij.c1, DyadBij.c1, DyadBij.c2.inv, DyadBij.c1.inv]
    [DyadBij.c1, DyadBij.c2, DyadBij.c1.inv, DyadBij.c1.inv]
    DyadBij.bJ hwf5 (by simp) (by simp) rfl rfl
    DyadBij.isHomeo_bJ DyadBij.fixesGeOne_bJ
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.isHomeo_c1; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c2; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c1)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c2 (by unfold DyadBij.c2; exact DyadBij.fixesGeOne_cAt 2); exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1))
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.isHomeo_c1; exact DyadBij.isHomeo_c2; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c1)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1; unfold DyadBij.c2; exact DyadBij.fixesGeOne_cAt 2; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1))
    (by rw [hbJ_eq]; exact fun _ _ => Dyad.eqv_refl _) (by rw [hbJ_eq]; exact fun _ _ => Dyad.eqv_refl _)
    (fun i hi => by match i with
      | 0 | 1 => exact ⟨hc1_5.pos_lt, hc1_5.pos_dep.trans hd3, by have h := hc1_5.agr_pos; rw [hd3] at h; exact h⟩
      | 2 => exact ⟨hC2_5.neg_lt, hC2_5.neg_dep.trans hd4, by have h := hC2_5.agr_neg; rw [hd4] at h; exact h⟩
      | 3 => exact ⟨hc1_5.neg_lt, hc1_5.neg_dep.trans hd3, by have h := hc1_5.agr_neg; rw [hd3] at h; exact h⟩
      | _ + 4 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with
      | 0 => exact ⟨hc1_5.pos_lt, hc1_5.pos_dep.trans hd3, by have h := hc1_5.agr_pos; rw [hd3] at h; exact h⟩
      | 1 => exact ⟨hC2_5.pos_lt, hC2_5.pos_dep.trans hd4, by have h := hC2_5.agr_pos; rw [hd4] at h; exact h⟩
      | 2 | 3 => exact ⟨hc1_5.neg_lt, hc1_5.neg_dep.trans hd3, by have h := hc1_5.agr_neg; rw [hd3] at h; exact h⟩
      | _ + 4 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  rcases hB_res with ⟨d6, hwf6, hp6, hl6, hd6, hB_6⟩
  have hc0_6 := regValid_mono hwf5 hp6 hc0_5
  have hc1_6 := regValid_mono hwf5 hp6 hc1_5
  have hC2_6 := regValid_mono hwf5 hp6 hC2_5
  have hC3_6 := regValid_mono hwf5 hp6 hC3_5
  -- Gates 15..16: `rD = dJ`
  have hdJ_eq : DyadBij.dJ = DyadBij.comp DyadBij.c1 (DyadBij.comp (DyadBij.comp DyadBij.c2 DyadBij.c2)
      (DyadBij.comp DyadBij.c3.inv (DyadBij.comp DyadBij.c2.inv DyadBij.c1.inv))) := by unfold DyadBij.dJ; rfl
  let r_D := bPairWord r_B.1 1 [r_c1_1.2.pos, r_c2.2.pos, r_c2.2.pos, r_c3.2.neg, r_c2.2.neg, r_c1_1.2.neg]
                               [r_c1_1.2.pos, r_c2.2.pos, r_c3.2.pos, r_c2.2.neg, r_c2.2.neg, r_c1_1.2.neg]
  have hD_res := bPairWord_spec r_B.1 d6 1
    [r_c1_1.2.pos, r_c2.2.pos, r_c2.2.pos, r_c3.2.neg, r_c2.2.neg, r_c1_1.2.neg]
    [r_c1_1.2.pos, r_c2.2.pos, r_c3.2.pos, r_c2.2.neg, r_c2.2.neg, r_c1_1.2.neg]
    [DyadBij.c1, DyadBij.c2, DyadBij.c2, DyadBij.c3.inv, DyadBij.c2.inv, DyadBij.c1.inv]
    [DyadBij.c1, DyadBij.c2, DyadBij.c3, DyadBij.c2.inv, DyadBij.c2.inv, DyadBij.c1.inv]
    DyadBij.dJ hwf6 (by simp) (by simp) rfl rfl
    DyadBij.isHomeo_dJ DyadBij.fixesGeOne_dJ
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_c1; exact DyadBij.isHomeo_c2; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c3; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c2; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c1)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl | rfl; unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1; unfold DyadBij.c2; exact DyadBij.fixesGeOne_cAt 2; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c3 (by unfold DyadBij.c3; exact DyadBij.fixesGeOne_cAt 3); exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c2 (by unfold DyadBij.c2; exact DyadBij.fixesGeOne_cAt 2); exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1))
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_c1; exact DyadBij.isHomeo_c2; exact DyadBij.isHomeo_c3; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c2; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c1)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl | rfl; unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1; unfold DyadBij.c2; exact DyadBij.fixesGeOne_cAt 2; unfold DyadBij.c3; exact DyadBij.fixesGeOne_cAt 3; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c2 (by unfold DyadBij.c2; exact DyadBij.fixesGeOne_cAt 2); exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1))
    (by rw [hdJ_eq]; exact fun _ _ => Dyad.eqv_refl _) (by rw [hdJ_eq]; exact fun _ _ => Dyad.eqv_refl _)
    (fun i hi => by match i with
      | 0 => exact ⟨hc1_6.pos_lt, hc1_6.pos_dep.trans hd3, by have h := hc1_6.agr_pos; rw [hd3] at h; exact h⟩
      | 1 | 2 => exact ⟨hC2_6.pos_lt, hC2_6.pos_dep.trans hd4, by have h := hC2_6.agr_pos; rw [hd4] at h; exact h⟩
      | 3 => exact ⟨hC3_6.neg_lt, hC3_6.neg_dep.trans hd5, by have h := hC3_6.agr_neg; rw [hd5] at h; exact h⟩
      | 4 => exact ⟨hC2_6.neg_lt, hC2_6.neg_dep.trans hd4, by have h := hC2_6.agr_neg; rw [hd4] at h; exact h⟩
      | 5 => exact ⟨hc1_6.neg_lt, hc1_6.neg_dep.trans hd3, by have h := hc1_6.agr_neg; rw [hd3] at h; exact h⟩
      | _ + 6 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with
      | 0 => exact ⟨hc1_6.pos_lt, hc1_6.pos_dep.trans hd3, by have h := hc1_6.agr_pos; rw [hd3] at h; exact h⟩
      | 1 => exact ⟨hC2_6.pos_lt, hC2_6.pos_dep.trans hd4, by have h := hC2_6.agr_pos; rw [hd4] at h; exact h⟩
      | 2 => exact ⟨hC3_6.pos_lt, hC3_6.pos_dep.trans hd5, by have h := hC3_6.agr_pos; rw [hd5] at h; exact h⟩
      | 3 | 4 => exact ⟨hC2_6.neg_lt, hC2_6.neg_dep.trans hd4, by have h := hC2_6.agr_neg; rw [hd4] at h; exact h⟩
      | 5 => exact ⟨hc1_6.neg_lt, hc1_6.neg_dep.trans hd3, by have h := hc1_6.agr_neg; rw [hd3] at h; exact h⟩
      | _ + 6 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  rcases hD_res with ⟨d7, hwf7, hp7, hl7, hd7, hD_7⟩
  have hc0_7 := regValid_mono hwf6 hp7 hc0_6
  have hc1_7 := regValid_mono hwf6 hp7 hc1_6
  have hC2_7 := regValid_mono hwf6 hp7 hC2_6
  have hC3_7 := regValid_mono hwf6 hp7 hC3_6
  -- Gates 17..18: `rH = hRead`
  have hhR_eq : DyadBij.hRead = DyadBij.comp (DyadBij.comp (DyadBij.comp DyadBij.c1 DyadBij.c2) DyadBij.c3)
      (DyadBij.comp (DyadBij.comp DyadBij.c1.inv DyadBij.c1.inv) DyadBij.c0.inv) := by unfold DyadBij.hRead; rfl
  let r_H := bPairWord r_D.1 1 [r_c1_1.2.pos, r_c2.2.pos, r_c3.2.pos, r_c1_1.2.neg, r_c1_1.2.neg, r_c0_1.2.neg]
                               [r_c0_1.2.pos, r_c1_1.2.pos, r_c1_1.2.pos, r_c3.2.neg, r_c2.2.neg, r_c1_1.2.neg]
  have hH_res := bPairWord_spec r_D.1 d7 1
    [r_c1_1.2.pos, r_c2.2.pos, r_c3.2.pos, r_c1_1.2.neg, r_c1_1.2.neg, r_c0_1.2.neg]
    [r_c0_1.2.pos, r_c1_1.2.pos, r_c1_1.2.pos, r_c3.2.neg, r_c2.2.neg, r_c1_1.2.neg]
    [DyadBij.c1, DyadBij.c2, DyadBij.c3, DyadBij.c1.inv, DyadBij.c1.inv, DyadBij.c0.inv]
    [DyadBij.c0, DyadBij.c1, DyadBij.c1, DyadBij.c3.inv, DyadBij.c2.inv, DyadBij.c1.inv]
    DyadBij.hRead hwf7 (by simp) (by simp) rfl rfl
    DyadBij.isHomeo_hRead DyadBij.fixesGeOne_hRead
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_c1; exact DyadBij.isHomeo_c2; exact DyadBij.isHomeo_c3; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c1; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c0)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl | rfl; unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1; unfold DyadBij.c2; exact DyadBij.fixesGeOne_cAt 2; unfold DyadBij.c3; exact DyadBij.fixesGeOne_cAt 3; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1); exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c0 DyadBij.fixesGeOne_c0)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_c0; exact DyadBij.isHomeo_c1; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c3; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c2; exact DyadBij.isHomeo_inv DyadBij.isHomeo_c1)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl | rfl; exact DyadBij.fixesGeOne_c0; unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c3 (by unfold DyadBij.c3; exact DyadBij.fixesGeOne_cAt 3); exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c2 (by unfold DyadBij.c2; exact DyadBij.fixesGeOne_cAt 2); exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1))
    (by rw [hhR_eq]; exact fun _ _ => Dyad.eqv_refl _) (by rw [hhR_eq]; exact fun _ _ => Dyad.eqv_refl _)
    (fun i hi => by match i with
      | 0 => exact ⟨hc1_7.pos_lt, hc1_7.pos_dep.trans hd3, by have h := hc1_7.agr_pos; rw [hd3] at h; exact h⟩
      | 1 => exact ⟨hC2_7.pos_lt, hC2_7.pos_dep.trans hd4, by have h := hC2_7.agr_pos; rw [hd4] at h; exact h⟩
      | 2 => exact ⟨hC3_7.pos_lt, hC3_7.pos_dep.trans hd5, by have h := hC3_7.agr_pos; rw [hd5] at h; exact h⟩
      | 3 | 4 => exact ⟨hc1_7.neg_lt, hc1_7.neg_dep.trans hd3, by have h := hc1_7.agr_neg; rw [hd3] at h; exact h⟩
      | 5 => exact ⟨hc0_7.neg_lt, hc0_7.neg_dep.trans hd2, by have h := hc0_7.agr_neg; rw [hd2] at h; exact h⟩
      | _ + 6 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with
      | 0 => exact ⟨hc0_7.pos_lt, hc0_7.pos_dep.trans hd2, by have h := hc0_7.agr_pos; rw [hd2] at h; exact h⟩
      | 1 | 2 => exact ⟨hc1_7.pos_lt, hc1_7.pos_dep.trans hd3, by have h := hc1_7.agr_pos; rw [hd3] at h; exact h⟩
      | 3 => exact ⟨hC3_7.neg_lt, hC3_7.neg_dep.trans hd5, by have h := hC3_7.agr_neg; rw [hd5] at h; exact h⟩
      | 4 => exact ⟨hC2_7.neg_lt, hC2_7.neg_dep.trans hd4, by have h := hC2_7.agr_neg; rw [hd4] at h; exact h⟩
      | 5 => exact ⟨hc1_7.neg_lt, hc1_7.neg_dep.trans hd3, by have h := hc1_7.agr_neg; rw [hd3] at h; exact h⟩
      | _ + 6 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  rcases hH_res with ⟨d8, hwf8, hp8, hl8, hd8, hH_8⟩
  have hB_8 := regValid_mono hwf6 (layerPref_trans hp7 hp8) hB_6
  have hD_8 := regValid_mono hwf7 hp8 hD_7
  -- Gates 19..20: `rE = eJ = conj dJ bJ`
  have heJ_eq : DyadBij.eJ = DyadBij.conj DyadBij.dJ DyadBij.bJ := by unfold DyadBij.eJ; rfl
  have heJ_F : FixesGeOne DyadBij.eJ := by
    rw [heJ_eq]; exact DyadBij.fixesGeOne_conj DyadBij.isHomeo_dJ DyadBij.isHomeo_bJ DyadBij.fixesGeOne_dJ DyadBij.fixesGeOne_bJ
  let r_E := bPairWord r_H.1 2 [r_B.2.neg, r_D.2.pos, r_B.2.pos] [r_B.2.neg, r_D.2.neg, r_B.2.pos]
  have hE_res := bPairWord_spec r_H.1 d8 2
    [r_B.2.neg, r_D.2.pos, r_B.2.pos] [r_B.2.neg, r_D.2.neg, r_B.2.pos]
    [DyadBij.bJ.inv, DyadBij.dJ, DyadBij.bJ] [DyadBij.bJ.inv, DyadBij.dJ.inv, DyadBij.bJ]
    DyadBij.eJ hwf8 (by simp) (by simp) rfl rfl
    DyadBij.isHomeo_eJ heJ_F
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.isHomeo_inv DyadBij.isHomeo_bJ; exact DyadBij.isHomeo_dJ; exact DyadBij.isHomeo_bJ)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_bJ DyadBij.fixesGeOne_bJ; exact DyadBij.fixesGeOne_dJ; exact DyadBij.fixesGeOne_bJ)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.isHomeo_inv DyadBij.isHomeo_bJ; exact DyadBij.isHomeo_inv DyadBij.isHomeo_dJ; exact DyadBij.isHomeo_bJ)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_bJ DyadBij.fixesGeOne_bJ; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_dJ DyadBij.fixesGeOne_dJ; exact DyadBij.fixesGeOne_bJ)
    (by rw [heJ_eq]; exact fun _ _ => Dyad.eqv_refl _) (by rw [heJ_eq]; exact fun _ _ => Dyad.eqv_refl _)
    (fun i hi => by match i with
      | 0 => exact ⟨hB_8.neg_lt, hB_8.neg_dep.trans hd6, by have h := hB_8.agr_neg; rw [hd6] at h; exact h⟩
      | 1 => exact ⟨hD_8.pos_lt, hD_8.pos_dep.trans hd7, by have h := hD_8.agr_pos; rw [hd7] at h; exact h⟩
      | 2 => exact ⟨hB_8.pos_lt, hB_8.pos_dep.trans hd6, by have h := hB_8.agr_pos; rw [hd6] at h; exact h⟩
      | _ + 3 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with
      | 0 => exact ⟨hB_8.neg_lt, hB_8.neg_dep.trans hd6, by have h := hB_8.agr_neg; rw [hd6] at h; exact h⟩
      | 1 => exact ⟨hD_8.neg_lt, hD_8.neg_dep.trans hd7, by have h := hD_8.agr_neg; rw [hd7] at h; exact h⟩
      | 2 => exact ⟨hB_8.pos_lt, hB_8.pos_dep.trans hd6, by have h := hB_8.agr_pos; rw [hd6] at h; exact h⟩
      | _ + 3 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  rcases hE_res with ⟨d9, hwf9, hp9, hl9, hd9, hE_9⟩
  -- Gates 21..22: `rB3`
  let r_B3 := bPadStep r_E.1 r_B.2
  rcases bPadStep_spec r_E.1 d9 r_B.2 DyadBij.bJ hwf9 (regValid_mono hwf8 hp9 hB_8) with ⟨d10, hwf10, hp10, hl10, hd10, hB3_10⟩
  have hE_10 := regValid_mono hwf9 hp10 hE_9
  have hd10_eq : r_B3.2.dep = 3 := by change (bPadStep r_E.1 r_B.2).2.dep = 3; rw [hd10]; change r_B.2.dep + 1 = 3; rw [hd6]
  -- Gates 23..24: `rGJ = GJ = (conj eJ bJ) · eJ⁻¹`
  have hGJ_eq : DyadBij.GJ = DyadBij.comp (DyadBij.conj DyadBij.eJ DyadBij.bJ) DyadBij.eJ.inv := by unfold DyadBij.GJ; rfl
  have hGJ_res := bPairWord_spec r_B3.1 d10 3
    [r_B3.2.neg, r_E.2.pos, r_B3.2.pos, r_E.2.neg]
    [r_E.2.pos, r_B3.2.neg, r_E.2.neg, r_B3.2.pos]
    [DyadBij.bJ.inv, DyadBij.eJ, DyadBij.bJ, DyadBij.eJ.inv]
    [DyadBij.eJ, DyadBij.bJ.inv, DyadBij.eJ.inv, DyadBij.bJ]
    DyadBij.GJ hwf10 (by simp) (by simp) rfl rfl
    DyadBij.isHomeo_GJ DyadBij.fixesGeOne_GJ
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_inv DyadBij.isHomeo_bJ; exact DyadBij.isHomeo_eJ; exact DyadBij.isHomeo_bJ; exact DyadBij.isHomeo_inv DyadBij.isHomeo_eJ)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_bJ DyadBij.fixesGeOne_bJ; exact heJ_F; exact DyadBij.fixesGeOne_bJ; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_eJ heJ_F)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_eJ; exact DyadBij.isHomeo_inv DyadBij.isHomeo_bJ; exact DyadBij.isHomeo_inv DyadBij.isHomeo_eJ; exact DyadBij.isHomeo_bJ)
    (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl | rfl; exact heJ_F; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_bJ DyadBij.fixesGeOne_bJ; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_eJ heJ_F; exact DyadBij.fixesGeOne_bJ)
    (by rw [hGJ_eq]; exact fun _ _ => Dyad.eqv_refl _) (by rw [hGJ_eq]; exact fun _ _ => Dyad.eqv_refl _)
    (fun i hi => by match i with
      | 0 => exact ⟨hB3_10.neg_lt, hB3_10.neg_dep.trans hd10_eq, by have h := hB3_10.agr_neg; rw [hd10_eq] at h; exact h⟩
      | 1 => exact ⟨hE_10.pos_lt, hE_10.pos_dep.trans hd9, by have h := hE_10.agr_pos; rw [hd9] at h; exact h⟩
      | 2 => exact ⟨hB3_10.pos_lt, hB3_10.pos_dep.trans hd10_eq, by have h := hB3_10.agr_pos; rw [hd10_eq] at h; exact h⟩
      | 3 => exact ⟨hE_10.neg_lt, hE_10.neg_dep.trans hd9, by have h := hE_10.agr_neg; rw [hd9] at h; exact h⟩
      | _ + 4 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
    (fun i hi => by match i with
      | 0 => exact ⟨hE_10.pos_lt, hE_10.pos_dep.trans hd9, by have h := hE_10.agr_pos; rw [hd9] at h; exact h⟩
      | 1 => exact ⟨hB3_10.neg_lt, hB3_10.neg_dep.trans hd10_eq, by have h := hB3_10.agr_neg; rw [hd10_eq] at h; exact h⟩
      | 2 => exact ⟨hE_10.neg_lt, hE_10.neg_dep.trans hd9, by have h := hE_10.agr_neg; rw [hd9] at h; exact h⟩
      | 3 => exact ⟨hB3_10.pos_lt, hB3_10.pos_dep.trans hd10_eq, by have h := hB3_10.agr_pos; rw [hd10_eq] at h; exact h⟩
      | _ + 4 => exact False.elim (by simp only [List.length_cons, List.length_nil] at hi; omega))
  rcases hGJ_res with ⟨d11, hwf11, hp11, hl11, hd11, hGJ_11⟩
  have hp8_11 := layerPref_trans hp9 (layerPref_trans hp10 hp11)
  have hp5_11 := layerPref_trans hp6 (layerPref_trans hp7 (layerPref_trans hp8 hp8_11))
  have hp1_11 := layerPref_trans hp2 (layerPref_trans hp3 (layerPref_trans hp35 hp5_11))
  have hp0_11 := layerPref_trans hIdEmit.2.1 hp1_11
  refine ⟨d11, hwf11, ?_, rfl, rfl, rfl, hd6, hd7, hd11, hd8,
    regValid_mono hwf0 hp0_11 hC0, regValid_mono hwf0 hp0_11 hC1,
    regValid_mono hIdEmit.1 hp1_11 hId1,
    regValid_mono hwf6 (layerPref_trans hp7 (layerPref_trans hp8 hp8_11)) hB_6,
    regValid_mono hwf7 (layerPref_trans hp8 hp8_11) hD_7,
    hGJ_11, regValid_mono hwf8 hp8_11 hH_8⟩
  have h0 : gs0.length = 4 := rfl
  have h1 : gs1.length = 5 := by change (bEmit gs0 (.lWord [])).1.length = 5; rw [hIdEmit.2.2.1, h0]
  have h2 : r_c0_1.1.length = 7 := by change (bPadStep gs1 _).1.length = 7; rw [hl2, h1]
  have h3 : r_c1_1.1.length = 9 := by change (bPadStep r_c0_1.1 _).1.length = 9; rw [hl3, h2]
  have h4 : r_c2.1.length = 11 := by change (bPairWord r_c1_1.1 _ _ _).1.length = 11; rw [hl4, h3]
  have h5 : r_c3.1.length = 13 := by change (bPairWord r_c2.1 _ _ _).1.length = 13; rw [hl5, h4]
  have h6 : r_B.1.length = 15 := by change (bPairWord r_c3.1 _ _ _).1.length = 15; rw [hl6, h5]
  have h7 : r_D.1.length = 17 := by change (bPairWord r_B.1 _ _ _).1.length = 17; rw [hl7, h6]
  have h8 : r_H.1.length = 19 := by change (bPairWord r_D.1 _ _ _).1.length = 19; rw [hl8, h7]
  have h9 : r_E.1.length = 21 := by change (bPairWord r_H.1 _ _ _).1.length = 21; rw [hl9, h8]
  have h10 : r_B3.1.length = 23 := by change (bPadStep r_E.1 _).1.length = 23; rw [hl10, h9]
  rw [hl11, h10]

-- Helper cell-algebra lemmas for `bNeg`, `bAnd`, `bOr`
private theorem bNeg_cell_spec (gs : List LayerGate) (deps : List Nat) (rT u : Reg) (fT fu : DyadBij)
    (Valid : Nat → Prop) (P : Nat → Bool)
    (hwf : LayerStateWF gs deps) (hT : RegValid gs deps rT fT) (hu : RegValid gs deps u fu)
    (hTcell : ∀ j, Valid j → DyadBij.ActsAsOnCell fT j DyadBij.GJ)
    (hucell : ∀ j, Valid j → DyadBij.ActsAsOnCell fu j (if P j then DyadBij.GJ else DyadBij.id)) :
    let res := bNeg gs rT u
    let d := max rT.dep u.dep
    ∃ deps' f', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
      res.1.length ≤ gs.length + 2 * d + 2 ∧ res.2.dep = d + 1 ∧
      RegValid res.1 deps' res.2 f' ∧
      (∀ j, Valid j → DyadBij.ActsAsOnCell f' j (if !(P j) then DyadBij.GJ else DyadBij.id)) := by
  unfold bNeg
  rcases bComp_spec gs deps rT (bInv u) fT fu.inv hwf hT (regValid_inv hu) with ⟨d1, hwf1, hp1, hl1, hd1, hr1⟩
  refine ⟨d1, DyadBij.comp fT fu.inv, hwf1, hp1, hl1, hd1, hr1, fun j hj => ?_⟩
  have hTj := hTcell j hj; have huj := hucell j hj
  cases hPj : P j with
  | true =>
    simp only [hPj, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at huj ⊢
    have hinv := DyadBij.actsAsOnCell_inv hu.homeo DyadBij.isHomeo_GJ DyadBij.fixesOutside_GJ huj
    have hc := DyadBij.actsAsOnCell_comp (DyadBij.isHomeo_inv hu.homeo)
      DyadBij.isHomeo_GJ (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ) DyadBij.fixesOutside_GJ hTj hinv
    exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comp DyadBij.isHomeo_GJ (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ))
      DyadBij.isHomeo_id (DyadBij.eqv_refl _) (DyadBij.comp_inv_right DyadBij.isHomeo_GJ) hc
  | false =>
    simp only [hPj, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at huj ⊢
    have hinv := DyadBij.actsAsOnCell_inv hu.homeo DyadBij.isHomeo_id (fun _ _ _ => Dyad.eqv_refl _) huj
    have hc := DyadBij.actsAsOnCell_comp (DyadBij.isHomeo_inv hu.homeo)
      DyadBij.isHomeo_GJ (DyadBij.isHomeo_inv DyadBij.isHomeo_id) DyadBij.fixesOutside_GJ hTj hinv
    exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comp DyadBij.isHomeo_GJ (DyadBij.isHomeo_inv DyadBij.isHomeo_id))
      DyadBij.isHomeo_GJ (DyadBij.eqv_refl _) (DyadBij.comp_id_right DyadBij.GJ) hc

private theorem bAnd_cell_spec (gs : List LayerGate) (deps : List Nat) (rD rBD u v : Reg)
    (fD fBD fu fv : DyadBij) (Valid : Nat → Prop) (P Q : Nat → Bool)
    (hwf : LayerStateWF gs deps)
    (hD : RegValid gs deps rD fD) (hBD : RegValid gs deps rBD fBD)
    (hu : RegValid gs deps u fu) (hv : RegValid gs deps v fv)
    (hDcell : ∀ j, Valid j → DyadBij.ActsAsOnCell fD j DyadBij.dJ)
    (hBDcell : ∀ j, Valid j → DyadBij.ActsAsOnCell fBD j (DyadBij.comp DyadBij.bJ.inv DyadBij.dJ))
    (hucell : ∀ j, Valid j → DyadBij.ActsAsOnCell fu j (if P j then DyadBij.GJ else DyadBij.id))
    (hvcell : ∀ j, Valid j → DyadBij.ActsAsOnCell fv j (if Q j then DyadBij.GJ else DyadBij.id)) :
    let res := bAnd gs rD rBD u v
    let dMax := max (max u.dep rD.dep) (max v.dep rBD.dep)
    ∃ deps' f', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
      res.1.length ≤ gs.length + 6 * dMax + 8 ∧ res.2.dep = dMax + 2 ∧
      RegValid res.1 deps' res.2 f' ∧
      (∀ j, Valid j → DyadBij.ActsAsOnCell f' j (if (P j && Q j) then DyadBij.GJ else DyadBij.id)) := by
  unfold bAnd; dsimp only
  rcases bConj_spec gs deps u rD fu fD hwf hu hD with ⟨d1, hwf1, hp1, hl1, hd1, ha1⟩
  have hv1 := regValid_mono hwf hp1 hv
  have hBD1 := regValid_mono hwf hp1 hBD
  rcases bConj_spec _ d1 v rBD fv fBD hwf1 hv1 hBD1 with ⟨d2, hwf2, hp2, hl2, hd2, hb2⟩
  have ha2 := regValid_mono hwf1 hp2 ha1
  rcases bComm_spec _ d2 _ _ _ _ hwf2 ha2 hb2 with ⟨d3, hwf3, hp3, hl3, hd3, hc3⟩
  have hd_eq : max (bConj gs u rD).2.dep (bConj (bConj gs u rD).1 v rBD).2.dep =
      max (max u.dep rD.dep) (max v.dep rBD.dep) + 1 := by omega
  refine ⟨d3, DyadBij.comm (DyadBij.conj fu fD) (DyadBij.conj fv fBD),
    hwf3, layerPref_trans hp1 (layerPref_trans hp2 hp3), by omega, by omega, hc3, fun j hj => ?_⟩
  have hbdOut : FixesOutside Dyad.quarter Dyad.halfOne (DyadBij.comp DyadBij.bJ.inv DyadBij.dJ) := fun x hx hor =>
    Dyad.eqv_trans (DyadBij.isHomeo_dJ.congr_fwd (DyadBij.isHomeo_bwd_eqv_of_fwd_eqv DyadBij.isHomeo_bJ hx (DyadBij.fixesOutside_bJ x hx hor)))
      (DyadBij.fixesOutside_dJ x hx hor)
  have hbdH : IsHomeo (DyadBij.comp DyadBij.bJ.inv DyadBij.dJ) :=
    DyadBij.isHomeo_comp (DyadBij.isHomeo_inv DyadBij.isHomeo_bJ) DyadBij.isHomeo_dJ
  have hP := hucell j hj; have hQ := hvcell j hj
  have hDj := hDcell j hj; have hBDj := hBDcell j hj
  have hConjOut : ∀ {m1 m2 : DyadBij}, IsHomeo m1 → IsHomeo m2 →
      FixesOutside Dyad.quarter Dyad.halfOne m1 → FixesOutside Dyad.quarter Dyad.halfOne m2 →
      FixesOutside Dyad.quarter Dyad.halfOne (DyadBij.conj m1 m2) := fun hm1 hm2 ho1 ho2 x hx hor =>
    Dyad.eqv_trans (hm2.congr_fwd (Dyad.eqv_trans (hm1.congr_fwd (DyadBij.isHomeo_bwd_eqv_of_fwd_eqv hm2 hx (ho2 x hx hor))) (ho1 x hx hor))) (ho2 x hx hor)
  cases hPj : P j <;> cases hQj : Q j
  · simp only [hPj, hQj, Bool.false_and, Bool.false_eq_true, ite_false] at hP hQ ⊢
    have ha := DyadBij.actsAsOnCell_conj hu.homeo hD.homeo DyadBij.isHomeo_id DyadBij.isHomeo_dJ (fun _ _ _ => Dyad.eqv_refl _) DyadBij.fixesOutside_dJ hP hDj
    have hb := DyadBij.actsAsOnCell_conj hv.homeo hBD.homeo DyadBij.isHomeo_id hbdH (fun _ _ _ => Dyad.eqv_refl _) hbdOut hQ hBDj
    have ha' := DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_conj DyadBij.isHomeo_id DyadBij.isHomeo_dJ) DyadBij.isHomeo_id (DyadBij.eqv_refl _) (DyadBij.conj_id_left DyadBij.isHomeo_dJ) ha
    have hb' := DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_conj DyadBij.isHomeo_id hbdH) DyadBij.isHomeo_id (DyadBij.eqv_refl _) (DyadBij.conj_id_left hbdH) hb
    exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comm DyadBij.isHomeo_id DyadBij.isHomeo_id) DyadBij.isHomeo_id
      (DyadBij.eqv_refl _) (DyadBij.comm_id_left DyadBij.isHomeo_id)
      (DyadBij.actsAsOnCell_comm (DyadBij.isHomeo_conj hu.homeo hD.homeo) (DyadBij.isHomeo_conj hv.homeo hBD.homeo)
        DyadBij.isHomeo_id DyadBij.isHomeo_id (fun _ _ _ => Dyad.eqv_refl _) (fun _ _ _ => Dyad.eqv_refl _) ha' hb')
  · simp only [hPj, hQj, Bool.false_and, Bool.false_eq_true, ite_false, ite_true] at hP hQ ⊢
    have ha := DyadBij.actsAsOnCell_conj hu.homeo hD.homeo DyadBij.isHomeo_id DyadBij.isHomeo_dJ (fun _ _ _ => Dyad.eqv_refl _) DyadBij.fixesOutside_dJ hP hDj
    have hb := DyadBij.actsAsOnCell_conj hv.homeo hBD.homeo DyadBij.isHomeo_GJ hbdH DyadBij.fixesOutside_GJ hbdOut hQ hBDj
    have ha' := DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_conj DyadBij.isHomeo_id DyadBij.isHomeo_dJ) DyadBij.isHomeo_id (DyadBij.eqv_refl _) (DyadBij.conj_id_left DyadBij.isHomeo_dJ) ha
    have hbOut := hConjOut DyadBij.isHomeo_GJ hbdH DyadBij.fixesOutside_GJ hbdOut
    exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comm DyadBij.isHomeo_id (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ hbdH)) DyadBij.isHomeo_id
      (DyadBij.eqv_refl _) (DyadBij.comm_id_left (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ hbdH))
      (DyadBij.actsAsOnCell_comm (DyadBij.isHomeo_conj hu.homeo hD.homeo) (DyadBij.isHomeo_conj hv.homeo hBD.homeo)
        DyadBij.isHomeo_id (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ hbdH) (fun _ _ _ => Dyad.eqv_refl _) hbOut ha' hb)
  · simp only [hPj, hQj, Bool.and_false, Bool.false_eq_true, ite_false, ite_true] at hP hQ ⊢
    have ha := DyadBij.actsAsOnCell_conj hu.homeo hD.homeo DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ DyadBij.fixesOutside_GJ DyadBij.fixesOutside_dJ hP hDj
    have hb := DyadBij.actsAsOnCell_conj hv.homeo hBD.homeo DyadBij.isHomeo_id hbdH (fun _ _ _ => Dyad.eqv_refl _) hbdOut hQ hBDj
    have hb' := DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_conj DyadBij.isHomeo_id hbdH) DyadBij.isHomeo_id (DyadBij.eqv_refl _) (DyadBij.conj_id_left hbdH) hb
    have haOut := hConjOut DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ DyadBij.fixesOutside_GJ DyadBij.fixesOutside_dJ
    exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comm (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ) DyadBij.isHomeo_id) DyadBij.isHomeo_id
      (DyadBij.eqv_refl _) (DyadBij.comm_id_right (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ))
      (DyadBij.actsAsOnCell_comm (DyadBij.isHomeo_conj hu.homeo hD.homeo) (DyadBij.isHomeo_conj hv.homeo hBD.homeo)
        (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ) DyadBij.isHomeo_id haOut (fun _ _ _ => Dyad.eqv_refl _) ha hb')
  · simp only [hPj, hQj, Bool.and_self, ite_true] at hP hQ ⊢
    have ha := DyadBij.actsAsOnCell_conj hu.homeo hD.homeo DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ DyadBij.fixesOutside_GJ DyadBij.fixesOutside_dJ hP hDj
    have hb := DyadBij.actsAsOnCell_conj hv.homeo hBD.homeo DyadBij.isHomeo_GJ hbdH DyadBij.fixesOutside_GJ hbdOut hQ hBDj
    have haOut := hConjOut DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ DyadBij.fixesOutside_GJ DyadBij.fixesOutside_dJ
    have hbOut := hConjOut DyadBij.isHomeo_GJ hbdH DyadBij.fixesOutside_GJ hbdOut
    exact DyadBij.actsAsOnCell_congr
      (DyadBij.isHomeo_comm (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ) (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ hbdH))
      DyadBij.isHomeo_GJ (DyadBij.eqv_refl _) DyadBij.theorem_GJ_bflw_commutator
      (DyadBij.actsAsOnCell_comm (DyadBij.isHomeo_conj hu.homeo hD.homeo) (DyadBij.isHomeo_conj hv.homeo hBD.homeo)
        (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ) (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ hbdH) haOut hbOut ha hb)

private theorem bOr_cell_spec (gs : List LayerGate) (deps : List Nat) (rD rBD rT u v : Reg)
    (fD fBD fT fu fv : DyadBij) (Valid : Nat → Prop) (P Q : Nat → Bool)
    (hwf : LayerStateWF gs deps)
    (hD : RegValid gs deps rD fD) (hBD : RegValid gs deps rBD fBD) (hT : RegValid gs deps rT fT)
    (hu : RegValid gs deps u fu) (hv : RegValid gs deps v fv)
    (hDcell : ∀ j, Valid j → DyadBij.ActsAsOnCell fD j DyadBij.dJ)
    (hBDcell : ∀ j, Valid j → DyadBij.ActsAsOnCell fBD j (DyadBij.comp DyadBij.bJ.inv DyadBij.dJ))
    (hTcell : ∀ j, Valid j → DyadBij.ActsAsOnCell fT j DyadBij.GJ)
    (hucell : ∀ j, Valid j → DyadBij.ActsAsOnCell fu j (if P j then DyadBij.GJ else DyadBij.id))
    (hvcell : ∀ j, Valid j → DyadBij.ActsAsOnCell fv j (if Q j then DyadBij.GJ else DyadBij.id)) :
    let res := bOr gs rD rBD rT u v
    let dMax := max (max rT.dep (max rD.dep rBD.dep)) (max u.dep v.dep)
    ∃ deps' f', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
      res.1.length ≤ gs.length + 12 * dMax + 26 ∧ res.2.dep ≤ dMax + 4 ∧
      RegValid res.1 deps' res.2 f' ∧
      (∀ j, Valid j → DyadBij.ActsAsOnCell f' j (if (P j || Q j) then DyadBij.GJ else DyadBij.id)) := by
  unfold bOr; dsimp only
  rcases bNeg_cell_spec gs deps rT u fT fu Valid P hwf hT hu hTcell hucell with ⟨d1, f1, hwf1, hp1, hl1, hd1, hr1, hc1⟩
  rcases bNeg_cell_spec _ d1 rT v fT fv Valid Q hwf1 (regValid_mono hwf hp1 hT) (regValid_mono hwf hp1 hv) hTcell hvcell
    with ⟨d2, f2, hwf2, hp2, hl2, hd2, hr2, hc2⟩
  have hp12 := layerPref_trans hp1 hp2
  rcases bAnd_cell_spec _ d2 rD rBD _ _ fD fBD f1 f2 Valid (fun j => !(P j)) (fun j => !(Q j))
    hwf2 (regValid_mono hwf hp12 hD) (regValid_mono hwf hp12 hBD) (regValid_mono hwf1 hp2 hr1) hr2
    hDcell hBDcell hc1 hc2 with ⟨d3, f3, hwf3, hp3, hl3, hd3, hr3, hc3⟩
  have hp123 := layerPref_trans hp12 hp3
  rcases bNeg_cell_spec _ d3 rT _ fT f3 Valid (fun j => (!(P j) && !(Q j)))
    hwf3 (regValid_mono hwf hp123 hT) hr3 hTcell hc3 with ⟨d4, f4, hwf4, hp4, hl4, hd4, hr4, hc4⟩
  refine ⟨d4, f4, hwf4, layerPref_trans hp123 hp4, by omega, by omega, hr4, fun j hj => ?_⟩
  have h := hc4 j hj
  cases hP : P j <;> cases hQ : Q j <;> simp only [hP, hQ] at h ⊢ <;> exact h

-- Keep composite builders opaque to elaborator `whnf` (kernel still reduces them in `by decide +kernel`!)
attribute [irreducible] bNeg bAnd bOr bEmitBase

-- Phase B: `bEmitPowersLoop` spec
theorem bEmitPowersLoop_spec (n : Nat) :
    ∀ (k : Nat) (gs : List LayerGate) (deps : List Nat) (cur : Reg),
      LayerStateWF gs deps → cur.dep = k → RegValid gs deps cur (DyadBij.iter DyadBij.c0 (2 ^ k)) →
      let res := bEmitPowersLoop gs cur n
      ∃ deps', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
        res.1.length = gs.length + 2 * n ∧ res.2.length = n ∧
        (∀ i, i < n → (res.2.getD i cur).dep = k + i ∧
          RegValid res.1 deps' (res.2.getD i cur) (DyadBij.iter DyadBij.c0 (2 ^ (k + i)))) := by
  induction n with
  | zero =>
    intro k gs deps cur hwf _ _
    exact ⟨deps, hwf, layerPref_refl gs deps, by simp [bEmitPowersLoop], rfl, fun _ hi => by simp at hi⟩
  | succ m ih =>
    intro k gs deps cur hwf hdep hcur
    unfold bEmitPowersLoop; dsimp only
    rcases bComp_spec gs deps cur cur (DyadBij.iter DyadBij.c0 (2 ^ k)) (DyadBij.iter DyadBij.c0 (2 ^ k)) hwf hcur hcur
      with ⟨d1, hwf1, hp1, _, hd1, hnxt⟩
    have hl1 : (bComp gs cur cur).1.length = gs.length + 2 := bComp_self_len gs cur
    have hpow2 : BijEqv (DyadBij.comp (DyadBij.iter DyadBij.c0 (2 ^ k)) (DyadBij.iter DyadBij.c0 (2 ^ k)))
        (DyadBij.iter DyadBij.c0 (2 ^ (k + 1))) := by
      have hexp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [hexp]; exact DyadBij.eqv_symm (DyadBij.iter_add DyadBij.isHomeo_c0 (2 ^ k) (2 ^ k))
    have hnxt' := regValid_congr hnxt (DyadBij.isHomeo_iter DyadBij.isHomeo_c0 _)
      (DyadBij.fixesGeOne_iter DyadBij.isHomeo_c0 DyadBij.fixesGeOne_c0 _) hpow2
    have hd1' : (bComp gs cur cur).2.dep = k + 1 := by omega
    rcases ih (k + 1) _ d1 _ hwf1 hd1' hnxt' with ⟨d2, hwf2, hp2, hl2, hrlen, hregs⟩
    refine ⟨d2, hwf2, layerPref_trans hp1 hp2, by omega, by simp [hrlen], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      exact ⟨hdep, regValid_mono hwf (layerPref_trans hp1 hp2) hcur⟩
    | succ r =>
      simp only [List.getD_cons_succ]
      have hget : (bEmitPowersLoop (bComp gs cur cur).1 (bComp gs cur cur).2 m).2.getD r cur =
                  (bEmitPowersLoop (bComp gs cur cur).1 (bComp gs cur cur).2 m).2.getD r (bComp gs cur cur).2 := by
        simp [List.getD, hrlen, show r < m from by omega]
      rw [hget]
      have hr' := hregs r (by omega)
      have hadd : k + 1 + r = k + (r + 1) := by omega
      rwa [hadd] at hr'

-- Phase C: `bEmitRepeatLoop` spec
private theorem repeat_step_cells {fu : DyadBij} {m : DyadBij} {k : Nat}
    (hfuH : IsHomeo fu) (hmH : IsHomeo m) (hmOut : FixesOutside Dyad.quarter Dyad.halfOne m)
    (hAbv : FixesAboveHalf fu) (P : Nat → Bool)
    (hP : ∀ j, j < 2 ^ k → P (j + 2 ^ k) = P j)
    (hcells : ∀ j, DyadBij.ActsAsOnCell fu j (if j < 2 ^ k ∧ P j = true then m else DyadBij.id)) :
    FixesAboveHalf (DyadBij.comp fu (DyadBij.conj fu (DyadBij.iter DyadBij.c0 (2 ^ k)))) ∧
    (∀ j, DyadBij.ActsAsOnCell (DyadBij.comp fu (DyadBij.conj fu (DyadBij.iter DyadBij.c0 (2 ^ k)))) j
      (if j < 2 ^ (k + 1) ∧ P j = true then m else DyadBij.id)) := by
  have hshH := DyadBij.isHomeo_conj hfuH (DyadBij.isHomeo_iter DyadBij.isHomeo_c0 (2 ^ k))
  have hshAbv := DyadBij.fixesAboveHalf_shift_pos hAbv (2 ^ k)
  refine ⟨fun x hx => Dyad.eqv_trans (hshH.congr_fwd (hAbv x hx)) (hshAbv x hx), fun j => ?_⟩
  by_cases hlt : j < 2 ^ k
  · have hlt2 : j < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have h1 := hcells j
    have h2 : DyadBij.ActsAsOnCell (DyadBij.conj fu (DyadBij.iter DyadBij.c0 (2 ^ k))) j DyadBij.id :=
      DyadBij.actsAsOnCell_shift_pos_lt hAbv hlt
    have hmIfH : IsHomeo (if P j = true then m else DyadBij.id) := by split; exact hmH; exact DyadBij.isHomeo_id
    have hmIfOut : FixesOutside Dyad.quarter Dyad.halfOne (if P j = true then m else DyadBij.id) := by
      split; exact hmOut; exact fun _ _ _ => Dyad.eqv_refl _
    simp only [hlt, hlt2, true_and] at h1 ⊢
    exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comp hmIfH DyadBij.isHomeo_id) hmIfH
      (DyadBij.eqv_refl _) (DyadBij.comp_id_right _)
      (DyadBij.actsAsOnCell_comp hshH hmIfH DyadBij.isHomeo_id hmIfOut h1 h2)
  · have h1 : DyadBij.ActsAsOnCell fu j DyadBij.id := by
      have h := hcells j; simp only [hlt, false_and, ite_false] at h; exact h
    have hj_eq : j = (j - 2 ^ k) + 2 ^ k := by omega
    by_cases hlt2 : j < 2 ^ (k + 1)
    · have hj'_lt : j - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hlt2; omega
      have h2' := hcells (j - 2 ^ k)
      simp only [hj'_lt, true_and] at h2'
      have hPeq : P (j - 2 ^ k) = P j := by have h := hP (j - 2 ^ k) hj'_lt; rw [← hj_eq] at h; exact h.symm
      simp only [hPeq] at h2'
      have hmIfH : IsHomeo (if P j = true then m else DyadBij.id) := by split; exact hmH; exact DyadBij.isHomeo_id
      have h2 : DyadBij.ActsAsOnCell (DyadBij.conj fu (DyadBij.iter DyadBij.c0 (2 ^ k))) j
          (if P j = true then m else DyadBij.id) := by
        have hsh := DyadBij.actsAsOnCell_shift_pos (s := 2 ^ k) hmIfH h2'
        rwa [← hj_eq] at hsh
      simp only [hlt2, true_and]
      exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comp DyadBij.isHomeo_id hmIfH) hmIfH
        (DyadBij.eqv_refl _) (DyadBij.comp_id_left _)
        (DyadBij.actsAsOnCell_comp hshH DyadBij.isHomeo_id hmIfH (fun _ _ _ => Dyad.eqv_refl _) h1 h2)
    · have hj'_ge : ¬ (j - 2 ^ k < 2 ^ k) := by rw [Nat.pow_succ] at hlt2; omega
      have h2' := hcells (j - 2 ^ k)
      simp only [hj'_ge, false_and, ite_false] at h2'
      have h2 : DyadBij.ActsAsOnCell (DyadBij.conj fu (DyadBij.iter DyadBij.c0 (2 ^ k))) j DyadBij.id := by
        rw [hj_eq]; exact DyadBij.actsAsOnCell_shift_pos DyadBij.isHomeo_id h2'
      simp only [hlt2, false_and, ite_false]
      exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comp DyadBij.isHomeo_id DyadBij.isHomeo_id) DyadBij.isHomeo_id
        (DyadBij.eqv_refl _) (DyadBij.comp_id_left _)
        (DyadBij.actsAsOnCell_comp hshH DyadBij.isHomeo_id DyadBij.isHomeo_id (fun _ _ _ => Dyad.eqv_refl _) h1 h2)

theorem bEmitRepeatLoop_spec (m : DyadBij) (hmH : IsHomeo m)
    (hmOut : FixesOutside Dyad.quarter Dyad.halfOne m) :
    ∀ (ps : List Reg) (k : Nat) (gs : List LayerGate) (deps : List Nat) (u : Reg) (fu : DyadBij),
      LayerStateWF gs deps → RegValid gs deps u fu →
      k ≤ u.dep →
      (∀ t, t < ps.length → (ps.getD t u).dep = k + t ∧
        RegValid gs deps (ps.getD t u) (DyadBij.iter DyadBij.c0 (2 ^ (k + t)))) →
      FixesAboveHalf fu →
      (∀ j, DyadBij.ActsAsOnCell fu j (if j < 2 ^ k then m else DyadBij.id)) →
      let res := bEmitRepeatLoop gs u ps
      ∃ deps' f', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
        res.1.length ≤ gs.length + ps.length * (2 * (u.dep + ps.length) + 2) ∧
        res.2.dep = u.dep + ps.length ∧
        RegValid res.1 deps' res.2 f' ∧ FixesAboveHalf f' ∧
        (∀ j, DyadBij.ActsAsOnCell f' j (if j < 2 ^ (k + ps.length) then m else DyadBij.id)) := by
  intro ps
  induction ps with
  | nil =>
    intro k gs deps u fu hwf hu _ _ hAbv hcells
    exact ⟨deps, fu, hwf, layerPref_refl gs deps, by simp [bEmitRepeatLoop], by simp [bEmitRepeatLoop],
      hu, hAbv, by simpa using hcells⟩
  | cons p rest ih =>
    intro k gs deps u fu hwf hu hkle hpows hAbv hcells
    unfold bEmitRepeatLoop; dsimp only
    have hp0 := hpows 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero] at hp0
    rcases bRepeatStep_spec gs deps u p fu (DyadBij.iter DyadBij.c0 (2 ^ k)) hwf hu hp0.2
      with ⟨d1, hwf1, hp1, hl1, hd1, hu1⟩
    have hd1_eq : (bRepeatStep gs u p).2.dep = u.dep + 1 := by omega
    have hstep := repeat_step_cells hu.homeo hmH hmOut hAbv (fun _ => true) (fun _ _ => rfl)
      (fun j => by simpa using hcells j)
    rcases ih (k + 1) _ d1 _ _ hwf1 hu1 (by omega)
      (fun t ht => by
        have h := hpows (t + 1) (by simp; omega)
        simp only [List.getD_cons_succ] at h
        have hget : rest.getD t (bRepeatStep gs u p).2 = rest.getD t u := by simp [List.getD, ht]
        rw [hget]
        have hadd : k + (t + 1) = k + 1 + t := by omega
        rw [hadd] at h
        exact ⟨h.1, regValid_mono hwf hp1 h.2⟩)
      hstep.1 (fun j => by simpa using hstep.2 j)
      with ⟨d2, f2, hwf2, hp2, hl2, hd2, hu2, hAbv2, hcells2⟩
    refine ⟨d2, f2, hwf2, layerPref_trans hp1 hp2, ?_, ?_, hu2, hAbv2, ?_⟩
    · simp only [List.length_cons]
      have hmax : max u.dep p.dep = u.dep := Nat.max_eq_left (by omega)
      have hmul : (rest.length + 1) * (2 * (u.dep + (rest.length + 1)) + 2) =
          rest.length * (2 * (u.dep + 1 + rest.length) + 2) + (2 * (u.dep + 1 + rest.length) + 2) := by
        have heq1 : u.dep + (rest.length + 1) = u.dep + 1 + rest.length := by omega
        rw [heq1, Nat.add_mul, Nat.one_mul]
      rw [hmax] at hl1; rw [hd1_eq] at hl2; rw [hmul]
      omega
    · simp only [List.length_cons]; omega
    · intro j; simp only [List.length_cons]
      simp only [show k + (rest.length + 1) = k + 1 + rest.length from by omega]
      exact hcells2 j

-- Phase D: `bEmitOneVarLoop` & `bEmitAllVarsAux` spec
private theorem shift_pos_var_cells {fu : DyadBij} {i : Nat}
    (hAbv : FixesAboveHalf fu)
    (hcells : ∀ j, DyadBij.ActsAsOnCell fu j (if j < 2 ^ i then DyadBij.GJ else DyadBij.id)) :
    FixesAboveHalf (DyadBij.conj fu (DyadBij.iter DyadBij.c0 (2 ^ i))) ∧
    (∀ j, DyadBij.ActsAsOnCell (DyadBij.conj fu (DyadBij.iter DyadBij.c0 (2 ^ i))) j
      (if j < 2 ^ (i + 1) ∧ bitOf j i = true then DyadBij.GJ else DyadBij.id)) := by
  refine ⟨DyadBij.fixesAboveHalf_shift_pos hAbv (2 ^ i), fun j => ?_⟩
  by_cases hlt : j < 2 ^ i
  · have hbit : bitOf j i = false := by unfold bitOf; rw [Nat.div_eq_of_lt hlt]; rfl
    simp only [hbit, Bool.false_eq_true, and_false, ite_false]
    exact DyadBij.actsAsOnCell_shift_pos_lt hAbv hlt
  · have hj_eq : j = (j - 2 ^ i) + 2 ^ i := by omega
    by_cases hlt2 : j < 2 ^ (i + 1)
    · have hj'_lt : j - 2 ^ i < 2 ^ i := by rw [Nat.pow_succ] at hlt2; omega
      have hbit : bitOf j i = true := by
        unfold bitOf
        have hdiv : j / 2 ^ i = 1 := by
          rw [hj_eq, Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hj'_lt]
        rw [hdiv]; rfl
      simp only [hlt2, hbit, and_self, ite_true]
      have h1 := hcells (j - 2 ^ i); simp only [hj'_lt, ite_true] at h1
      rw [hj_eq]; exact DyadBij.actsAsOnCell_shift_pos DyadBij.isHomeo_GJ h1
    · have hj'_ge : ¬ (j - 2 ^ i < 2 ^ i) := by rw [Nat.pow_succ] at hlt2; omega
      simp only [hlt2, false_and, ite_false]
      have h1 := hcells (j - 2 ^ i); simp only [hj'_ge, ite_false] at h1
      rw [hj_eq]; exact DyadBij.actsAsOnCell_shift_pos DyadBij.isHomeo_id h1

private theorem bEmitOneVarLoop_spec (i : Nat) :
    ∀ (ps : List Reg) (k : Nat) (gs : List LayerGate) (deps : List Nat) (u : Reg) (fu : DyadBij),
      LayerStateWF gs deps → RegValid gs deps u fu → k ≤ u.dep →
      (∀ t, t < ps.length → (ps.getD t u).dep = k + t ∧
        RegValid gs deps (ps.getD t u) (DyadBij.iter DyadBij.c0 (2 ^ (k + t)))) →
      FixesAboveHalf fu →
      (∀ j, DyadBij.ActsAsOnCell fu j
        (if j < 2 ^ k ∧ (if i < k then bitOf j i else true) = true then DyadBij.GJ else DyadBij.id)) →
      let res := bEmitOneVarLoop i k gs u ps
      ∃ deps' f', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
        res.1.length ≤ gs.length + ps.length * (2 * (u.dep + ps.length) + 2) ∧
        res.2.dep = u.dep + ps.length ∧
        RegValid res.1 deps' res.2 f' ∧ FixesAboveHalf f' ∧
        (∀ j, DyadBij.ActsAsOnCell f' j
          (if j < 2 ^ (k + ps.length) ∧ (if i < k + ps.length then bitOf j i else true) = true
           then DyadBij.GJ else DyadBij.id)) := by
  intro ps
  induction ps with
  | nil =>
    intro k gs deps u fu hwf hu _ _ hAbv hcells
    exact ⟨deps, fu, hwf, layerPref_refl gs deps, by simp [bEmitOneVarLoop], by simp [bEmitOneVarLoop],
      hu, hAbv, by simpa using hcells⟩
  | cons p rest ih =>
    intro k gs deps u fu hwf hu hkle hpows hAbv hcells
    unfold bEmitOneVarLoop; dsimp only
    have hp0 := hpows 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero] at hp0
    by_cases hki : k = i
    · have hbeq : (k == i) = true := beq_iff_eq.mpr hki
      simp only [hbeq, ite_true]
      rcases bConj_spec gs deps u p fu (DyadBij.iter DyadBij.c0 (2 ^ k)) hwf hu hp0.2
        with ⟨d1, hwf1, hp1, hl1, hd1, hu1⟩
      have hd1_eq : (bConj gs u p).2.dep = u.dep + 1 := by omega
      have hcells_pre : ∀ j, DyadBij.ActsAsOnCell fu j (if j < 2 ^ k then DyadBij.GJ else DyadBij.id) := by
        intro j; have h := hcells j
        have hnot : ¬ (i < k) := by omega
        simp only [hnot, ite_false, and_true] at h; exact h
      have hsh := shift_pos_var_cells (i := k) hAbv hcells_pre
      have hcells1 : ∀ j, DyadBij.ActsAsOnCell (DyadBij.conj fu (DyadBij.iter DyadBij.c0 (2 ^ k))) j
          (if j < 2 ^ (k + 1) ∧ (if i < k + 1 then bitOf j i else true) = true then DyadBij.GJ else DyadBij.id) := by
        intro j
        have hlt : k < k + 1 := by omega
        simp only [← hki, hlt, ite_true]
        exact hsh.2 j
      rcases ih (k + 1) _ d1 _ _ hwf1 hu1 (by omega)
        (fun t ht => by
          have h := hpows (t + 1) (by simp; omega)
          simp only [List.getD_cons_succ] at h
          have hget : rest.getD t (bConj gs u p).2 = rest.getD t u := by simp [List.getD, ht]
          rw [hget]; have hadd : k + (t + 1) = k + 1 + t := by omega
          rw [hadd] at h; exact ⟨h.1, regValid_mono hwf hp1 h.2⟩)
        hsh.1 hcells1 with ⟨d2, f2, hwf2, hp2, hl2, hd2, hu2, hAbv2, hcells2⟩
      refine ⟨d2, f2, hwf2, layerPref_trans hp1 hp2, ?_, ?_, hu2, hAbv2, ?_⟩
      · simp only [List.length_cons]
        have hmax : max u.dep p.dep = u.dep := Nat.max_eq_left (by omega)
        have hmul : (rest.length + 1) * (2 * (u.dep + (rest.length + 1)) + 2) =
            rest.length * (2 * (u.dep + 1 + rest.length) + 2) + (2 * (u.dep + 1 + rest.length) + 2) := by
          have heq1 : u.dep + (rest.length + 1) = u.dep + 1 + rest.length := by omega
          rw [heq1, Nat.add_mul, Nat.one_mul]
        rw [hmax] at hl1; rw [hd1_eq] at hl2; rw [hmul]
        omega
      · simp only [List.length_cons]; omega
      · intro j; simp only [List.length_cons]
        simp only [show k + (rest.length + 1) = k + 1 + rest.length from by omega]
        exact hcells2 j
    · have hbeq : (k == i) = false := beq_false_of_ne hki
      simp only [hbeq, Bool.false_eq_true, ite_false]
      rcases bRepeatStep_spec gs deps u p fu (DyadBij.iter DyadBij.c0 (2 ^ k)) hwf hu hp0.2
        with ⟨d1, hwf1, hp1, hl1, hd1, hu1⟩
      have hd1_eq : (bRepeatStep gs u p).2.dep = u.dep + 1 := by omega
      let P : Nat → Bool := fun j => if i < k then bitOf j i else true
      have hP_per : ∀ j, j < 2 ^ k → P (j + 2 ^ k) = P j := by
        intro j _; unfold P
        by_cases hik : i < k
        · simp only [hik, ite_true]; exact bitOf_add_pow2_lt hik
        · simp only [hik, ite_false]
      have hstep := repeat_step_cells hu.homeo DyadBij.isHomeo_GJ DyadBij.fixesOutside_GJ hAbv P hP_per hcells
      have hcells1 : ∀ j, DyadBij.ActsAsOnCell (DyadBij.comp fu (DyadBij.conj fu (DyadBij.iter DyadBij.c0 (2 ^ k)))) j
          (if j < 2 ^ (k + 1) ∧ (if i < k + 1 then bitOf j i else true) = true then DyadBij.GJ else DyadBij.id) := by
        intro j; have h := hstep.2 j
        have hiff : (i < k + 1) ↔ (i < k) := ⟨fun h => by omega, fun h => by omega⟩
        by_cases hik : i < k
        · have hik1 : i < k + 1 := hiff.mpr hik
          simp only [P, hik, hik1, ite_true] at h ⊢; exact h
        · have hik1 : ¬ (i < k + 1) := fun h' => hik (hiff.mp h')
          simp only [P, hik, hik1, ite_false] at h ⊢; exact h
      rcases ih (k + 1) _ d1 _ _ hwf1 hu1 (by omega)
        (fun t ht => by
          have h := hpows (t + 1) (by simp; omega)
          simp only [List.getD_cons_succ] at h
          have hget : rest.getD t (bRepeatStep gs u p).2 = rest.getD t u := by simp [List.getD, ht]
          rw [hget]; have hadd : k + (t + 1) = k + 1 + t := by omega
          rw [hadd] at h; exact ⟨h.1, regValid_mono hwf hp1 h.2⟩)
        hstep.1 hcells1 with ⟨d2, f2, hwf2, hp2, hl2, hd2, hu2, hAbv2, hcells2⟩
      refine ⟨d2, f2, hwf2, layerPref_trans hp1 hp2, ?_, ?_, hu2, hAbv2, ?_⟩
      · simp only [List.length_cons]
        have hmax : max u.dep p.dep = u.dep := Nat.max_eq_left (by omega)
        have hmul : (rest.length + 1) * (2 * (u.dep + (rest.length + 1)) + 2) =
            rest.length * (2 * (u.dep + 1 + rest.length) + 2) + (2 * (u.dep + 1 + rest.length) + 2) := by
          have heq1 : u.dep + (rest.length + 1) = u.dep + 1 + rest.length := by omega
          rw [heq1, Nat.add_mul, Nat.one_mul]
        rw [hmax] at hl1; rw [hd1_eq] at hl2; rw [hmul]
        omega
      · simp only [List.length_cons]; omega
      · intro j; simp only [List.length_cons]
        simp only [show k + (rest.length + 1) = k + 1 + rest.length from by omega]
        exact hcells2 j

theorem bEmitAllVarsAux_spec (rGJ : Reg) (pows : List Reg) (rDef : Reg) :
    ∀ (rem i : Nat) (gs : List LayerGate) (deps : List Nat),
      i + rem = pows.length →
      LayerStateWF gs deps → RegValid gs deps rGJ DyadBij.GJ → rGJ.dep = 4 →
      (∀ t, t < pows.length → (pows.getD t rDef).dep = t ∧
        RegValid gs deps (pows.getD t rDef) (DyadBij.iter DyadBij.c0 (2 ^ t))) →
      let res := bEmitAllVarsAux rGJ pows i rem gs
      ∃ deps', LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
        res.1.length ≤ gs.length + rem * (pows.length * (2 * (4 + pows.length) + 2)) ∧
        res.2.length = rem ∧
        (∀ idx, idx < rem → (res.2.getD idx rDef).dep = 4 + pows.length ∧
          ∃ fv, RegValid res.1 deps' (res.2.getD idx rDef) fv ∧
            ∀ j, j < 2 ^ pows.length → DyadBij.ActsAsOnCell fv j (if bitOf j (i + idx) then DyadBij.GJ else DyadBij.id)) := by
  intro rem
  induction rem with
  | zero =>
    intro i gs deps _ hwf _ _ _
    exact ⟨deps, hwf, layerPref_refl gs deps, by simp [bEmitAllVarsAux], rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ m ih =>
    intro i gs deps hsum hwf hGJ hGJdep hpows
    unfold bEmitAllVarsAux; dsimp only
    have hcells0 : ∀ j, DyadBij.ActsAsOnCell DyadBij.GJ j
        (if j < 2 ^ 0 ∧ (if i < 0 then bitOf j i else true) = true then DyadBij.GJ else DyadBij.id) := by
      intro j
      have h := DyadBij.actsAsOnCell_base_J DyadBij.fixesOutside_GJ j
      cases j with
      | zero => simpa only [Nat.pow_zero, Nat.zero_lt_succ, Nat.not_lt_zero, ite_false, true_and, ite_true] using h
      | succ m =>
        have hnot : ¬ (m + 1 < 2 ^ 0) := by omega
        simpa only [hnot, false_and, ite_false] using h
    rcases bEmitOneVarLoop_spec i pows 0 gs deps rGJ DyadBij.GJ hwf hGJ (Nat.zero_le _)
      (fun t ht => by
        have h := hpows t ht
        have hget : pows.getD t rGJ = pows.getD t rDef := by simp [List.getD, ht]
        rw [hget]; simpa only [Nat.zero_add] using h)
      DyadBij.fixesAboveHalf_GJ hcells0
      with ⟨d1, fv, hwf1, hp1, hl1, hdv1, hv1, _, hvcells⟩
    rcases ih (i + 1) _ d1 (by omega) hwf1 (regValid_mono hwf hp1 hGJ) hGJdep
      (fun t ht => ⟨(hpows t ht).1, regValid_mono hwf hp1 (hpows t ht).2⟩)
      with ⟨d2, hwf2, hp2, hl2, hrlen, hrest⟩
    refine ⟨d2, hwf2, layerPref_trans hp1 hp2, ?_, by simp [hrlen], fun idx hidx => ?_⟩
    · have hmul : (m + 1) * (pows.length * (2 * (4 + pows.length) + 2)) =
          m * (pows.length * (2 * (4 + pows.length) + 2)) + pows.length * (2 * (4 + pows.length) + 2) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hmul, hGJdep] at *; omega
    · cases idx with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        refine ⟨by omega, fv, regValid_mono hwf1 hp2 hv1, fun j hj => ?_⟩
        have hc := hvcells j
        have hi_lt : i < pows.length := by omega
        simp only [Nat.zero_add, hj, hi_lt, ite_true, true_and] at hc
        exact hc
      | succ r =>
        simp only [List.getD_cons_succ]
        have hr' := hrest r (by omega)
        have hadd : i + 1 + r = i + (r + 1) := by omega
        rwa [hadd] at hr'

attribute [irreducible] bEmitPowersLoop bEmitRepeatLoop bEmitOneVarLoop bEmitAllVarsAux

-- Phase E: Direct recursive `bEmitQBF` spec (works for ARBITRARY non-prenex QBFs!)
theorem bEmitQBF_spec (rId rD rBD rT : Reg) (pows vars : List Reg) (fD fBD fT : DyadBij) (N : Nat)
    (hpLen : pows.length = N) (hvLen : vars.length = N)
    (hDdep : rD.dep = 2 + N) (hBDdep : rBD.dep = 3 + N) (hTdep : rT.dep = 4 + N) (hIddep : rId.dep = 1)
    (hDcell : ∀ j, j < 2 ^ N → DyadBij.ActsAsOnCell fD j DyadBij.dJ)
    (hBDcell : ∀ j, j < 2 ^ N → DyadBij.ActsAsOnCell fBD j (DyadBij.comp DyadBij.bJ.inv DyadBij.dJ))
    (hTcell : ∀ j, j < 2 ^ N → DyadBij.ActsAsOnCell fT j DyadBij.GJ) :
    ∀ (φ : QBF) (d : Nat) (gs : List LayerGate) (deps : List Nat),
      d + countQuants φ ≤ N →
      LayerStateWF gs deps →
      RegValid gs deps rId DyadBij.id →
      RegValid gs deps rD fD →
      RegValid gs deps rBD fBD →
      RegValid gs deps rT fT →
      (∀ t, t < N → (pows.getD t rId).dep = t ∧
        RegValid gs deps (pows.getD t rId) (DyadBij.iter DyadBij.c0 (2 ^ t))) →
      (∀ i, i < N → (vars.getD i rId).dep = 4 + N ∧
        ∃ fv, RegValid gs deps (vars.getD i rId) fv ∧
          ∀ j, j < 2 ^ N → DyadBij.ActsAsOnCell fv j (if bitOf j i then DyadBij.GJ else DyadBij.id)) →
      let res := bEmitQBF rId rD rBD rT pows vars d gs φ
      ∃ deps' fu, LayerStateWF res.1 deps' ∧ LayerPref gs res.1 deps deps' ∧
        res.2.dep ≤ 4 + N + 6 * qbfSize φ ∧
        res.1.length ≤ gs.length + qbfSize φ * (16 * (4 + N + 6 * qbfSize φ) + 32) ∧
        RegValid res.1 deps' res.2 fu ∧
        (∀ j, j < 2 ^ d → DyadBij.ActsAsOnCell fu j (if evalQBFAt (bitsRev d j) φ then DyadBij.GJ else DyadBij.id)) := by
  intro φ
  induction φ with
  | var k =>
    intro d gs deps hdN hwf hId _ _ _ _ hvars
    simp only [bEmitQBF]
    by_cases hkd : k < d
    · simp only [hkd, ite_true]
      have hidx : d - 1 - k < N := by omega
      rcases hvars (d - 1 - k) hidx with ⟨hvdep, fv, hfv, hvcell⟩
      refine ⟨deps, fv, hwf, layerPref_refl gs deps, by simp only [qbfSize]; omega, by simp [qbfSize], hfv, fun j hj => ?_⟩
      have hjN : j < 2 ^ N := Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [evalQBFAt, bitsRev_getD_lt d j k hkd]
      exact hvcell j hjN
    · simp only [hkd, ite_false]
      refine ⟨deps, DyadBij.id, hwf, layerPref_refl gs deps, by simp only [qbfSize]; omega, by simp [qbfSize], hId, fun j _ => ?_⟩
      simp only [evalQBFAt, bitsRev_getD_ge d j k (by omega), Bool.false_eq_true, ite_false]
      exact DyadBij.actsAsOnCell_id_of_fixesOutside (fun _ _ _ => Dyad.eqv_refl _)
  | not a ih =>
    intro d gs deps hdN hwf hId hD hBD hT hpows hvars
    simp only [bEmitQBF]
    rcases ih d gs deps (by simp [countQuants] at hdN; exact hdN) hwf hId hD hBD hT hpows hvars
      with ⟨d1, fa, hwf1, hp1, hda, hla, hra, hca⟩
    rcases bNeg_cell_spec _ d1 rT _ fT fa (fun j => j < 2 ^ d) (fun j => evalQBFAt (bitsRev d j) a)
      hwf1 (regValid_mono hwf hp1 hT) hra
      (fun j hj => hTcell j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))) hca
      with ⟨d2, f2, hwf2, hp2, hl2, hd2, hr2, hc2⟩
    refine ⟨d2, f2, hwf2, layerPref_trans hp1 hp2, by simp [qbfSize]; omega, ?_, hr2, fun j hj => hc2 j hj⟩
    have hmul : qbfSize (.not a) * (16 * (4 + N + 6 * qbfSize (.not a)) + 32) ≥
        qbfSize a * (16 * (4 + N + 6 * qbfSize a) + 32) + (16 * (4 + N + 6 * qbfSize (.not a)) + 32) := by
      simp only [qbfSize]
      have hle : 16 * (4 + N + 6 * qbfSize a) + 32 ≤ 16 * (4 + N + 6 * (1 + qbfSize a)) + 32 := by omega
      have hm := Nat.mul_le_mul_left (qbfSize a) hle
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hmax : max rT.dep (bEmitQBF rId rD rBD rT pows vars d gs a).2.dep ≤ 4 + N + 6 * qbfSize (.not a) := by
      simp [qbfSize]; omega
    omega
  | and a b iha ihb =>
    intro d gs deps hdN hwf hId hD hBD hT hpows hvars
    simp only [bEmitQBF]
    simp only [countQuants] at hdN
    rcases iha d gs deps (by omega) hwf hId hD hBD hT hpows hvars
      with ⟨d1, fa, hwf1, hp1, hda, hla, hra, hca⟩
    rcases ihb d _ d1 (by omega) hwf1 (regValid_mono hwf hp1 hId) (regValid_mono hwf hp1 hD)
      (regValid_mono hwf hp1 hBD) (regValid_mono hwf hp1 hT)
      (fun t ht => ⟨(hpows t ht).1, regValid_mono hwf hp1 (hpows t ht).2⟩)
      (fun i hi => let ⟨hd, fv, hfv, hfc⟩ := hvars i hi; ⟨hd, fv, regValid_mono hwf hp1 hfv, hfc⟩)
      with ⟨d2, fb, hwf2, hp2, hdb, hlb, hrb, hcb⟩
    have hp12 := layerPref_trans hp1 hp2
    rcases bAnd_cell_spec _ d2 rD rBD _ _ fD fBD fa fb (fun j => j < 2 ^ d)
      (fun j => evalQBFAt (bitsRev d j) a) (fun j => evalQBFAt (bitsRev d j) b)
      hwf2 (regValid_mono hwf hp12 hD) (regValid_mono hwf hp12 hBD) (regValid_mono hwf1 hp2 hra) hrb
      (fun j hj => hDcell j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))))
      (fun j hj => hBDcell j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))))
      hca hcb with ⟨d3, f3, hwf3, hp3, hl3, hd3, hr3, hc3⟩
    refine ⟨d3, f3, hwf3, layerPref_trans hp12 hp3, by simp [qbfSize]; omega, ?_, hr3, fun j hj => hc3 j hj⟩
    let Dbig := 4 + N + 6 * qbfSize (.and a b)
    have hD_a : 4 + N + 6 * qbfSize a ≤ Dbig := by simp [Dbig, qbfSize]; omega
    have hD_b : 4 + N + 6 * qbfSize b ≤ Dbig := by simp [Dbig, qbfSize]; omega
    have ha_le : qbfSize a * (16 * (4 + N + 6 * qbfSize a) + 32) ≤ qbfSize a * (16 * Dbig + 32) :=
      Nat.mul_le_mul_left _ (by omega)
    have hb_le : qbfSize b * (16 * (4 + N + 6 * qbfSize b) + 32) ≤ qbfSize b * (16 * Dbig + 32) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsz_eq : qbfSize (.and a b) * (16 * Dbig + 32) =
        (16 * Dbig + 32) + qbfSize a * (16 * Dbig + 32) + qbfSize b * (16 * Dbig + 32) := by
      simp only [qbfSize]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hmax : max (max (bEmitQBF rId rD rBD rT pows vars d gs a).2.dep rD.dep)
                    (max (bEmitQBF rId rD rBD rT pows vars d (bEmitQBF rId rD rBD rT pows vars d gs a).1 b).2.dep rBD.dep) ≤ Dbig := by
      omega
    change _ ≤ gs.length + qbfSize (.and a b) * (16 * Dbig + 32)
    rw [hsz_eq]; omega
  | or a b iha ihb =>
    intro d gs deps hdN hwf hId hD hBD hT hpows hvars
    simp only [bEmitQBF]
    simp only [countQuants] at hdN
    rcases iha d gs deps (by omega) hwf hId hD hBD hT hpows hvars
      with ⟨d1, fa, hwf1, hp1, hda, hla, hra, hca⟩
    rcases ihb d _ d1 (by omega) hwf1 (regValid_mono hwf hp1 hId) (regValid_mono hwf hp1 hD)
      (regValid_mono hwf hp1 hBD) (regValid_mono hwf hp1 hT)
      (fun t ht => ⟨(hpows t ht).1, regValid_mono hwf hp1 (hpows t ht).2⟩)
      (fun i hi => let ⟨hd, fv, hfv, hfc⟩ := hvars i hi; ⟨hd, fv, regValid_mono hwf hp1 hfv, hfc⟩)
      with ⟨d2, fb, hwf2, hp2, hdb, hlb, hrb, hcb⟩
    have hp12 := layerPref_trans hp1 hp2
    rcases bOr_cell_spec _ d2 rD rBD rT _ _ fD fBD fT fa fb (fun j => j < 2 ^ d)
      (fun j => evalQBFAt (bitsRev d j) a) (fun j => evalQBFAt (bitsRev d j) b)
      hwf2 (regValid_mono hwf hp12 hD) (regValid_mono hwf hp12 hBD) (regValid_mono hwf hp12 hT)
      (regValid_mono hwf1 hp2 hra) hrb
      (fun j hj => hDcell j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))))
      (fun j hj => hBDcell j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))))
      (fun j hj => hTcell j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))))
      hca hcb with ⟨d3, f3, hwf3, hp3, hl3, hd3, hr3, hc3⟩
    refine ⟨d3, f3, hwf3, layerPref_trans hp12 hp3, by simp [qbfSize]; omega, ?_, hr3, fun j hj => hc3 j hj⟩
    let Dbig := 4 + N + 6 * qbfSize (.or a b)
    have hD_a : 4 + N + 6 * qbfSize a ≤ Dbig := by simp [Dbig, qbfSize]; omega
    have hD_b : 4 + N + 6 * qbfSize b ≤ Dbig := by simp [Dbig, qbfSize]; omega
    have ha_le : qbfSize a * (16 * (4 + N + 6 * qbfSize a) + 32) ≤ qbfSize a * (16 * Dbig + 32) :=
      Nat.mul_le_mul_left _ (by omega)
    have hb_le : qbfSize b * (16 * (4 + N + 6 * qbfSize b) + 32) ≤ qbfSize b * (16 * Dbig + 32) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsz_eq : qbfSize (.or a b) * (16 * Dbig + 32) =
        (16 * Dbig + 32) + qbfSize a * (16 * Dbig + 32) + qbfSize b * (16 * Dbig + 32) := by
      simp only [qbfSize]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hmax : max (max rT.dep (max rD.dep rBD.dep))
                    (max (bEmitQBF rId rD rBD rT pows vars d gs a).2.dep
                         (bEmitQBF rId rD rBD rT pows vars d (bEmitQBF rId rD rBD rT pows vars d gs a).1 b).2.dep) ≤ Dbig := by
      omega
    change _ ≤ gs.length + qbfSize (.or a b) * (16 * Dbig + 32)
    rw [hsz_eq]; omega
  | forallQ body ih =>
    intro d gs deps hdN hwf hId hD hBD hT hpows hvars
    simp only [bEmitQBF]
    simp only [countQuants] at hdN
    have hd_lt : d < N := by omega
    rcases ih (d + 1) gs deps (by omega) hwf hId hD hBD hT hpows hvars
      with ⟨d1, fb, hwf1, hp1, hdb, hlb, hrb, hcb⟩
    have hp_d := hpows d hd_lt
    rcases bConj_spec _ d1 _ (bInv (pows.getD d rId)) fb (DyadBij.iter DyadBij.c0 (2 ^ d)).inv
      hwf1 hrb (regValid_inv (regValid_mono hwf hp1 hp_d.2)) with ⟨d2, hwf2, hp2, hl2, hd2, hsh⟩
    have hcb_lo : ∀ j, j < 2 ^ d →
        DyadBij.ActsAsOnCell fb j (if evalQBFAt (false :: bitsRev d j) body then DyadBij.GJ else DyadBij.id) := by
      intro j hj
      have hj1 : j < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      have h := hcb j hj1; simp only [bitsRev_succ_lt hj] at h; exact h
    have hcb_hi : ∀ j, j < 2 ^ d →
        DyadBij.ActsAsOnCell (DyadBij.conj fb (DyadBij.iter DyadBij.c0 (2 ^ d)).inv) j
          (if evalQBFAt (true :: bitsRev d j) body then DyadBij.GJ else DyadBij.id) := by
      intro j hj
      have hj1 : j + 2 ^ d < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      have h := hcb (j + 2 ^ d) hj1; simp only [bitsRev_succ_add hj] at h
      have hmH : IsHomeo (if evalQBFAt (true :: bitsRev d j) body then DyadBij.GJ else DyadBij.id) := by
        split; exact DyadBij.isHomeo_GJ; exact DyadBij.isHomeo_id
      exact DyadBij.actsAsOnCell_shift_neg hmH h
    have hp12 := layerPref_trans hp1 hp2
    rcases bAnd_cell_spec _ d2 rD rBD _ _ fD fBD fb (DyadBij.conj fb (DyadBij.iter DyadBij.c0 (2 ^ d)).inv)
      (fun j => j < 2 ^ d) (fun j => evalQBFAt (false :: bitsRev d j) body) (fun j => evalQBFAt (true :: bitsRev d j) body)
      hwf2 (regValid_mono hwf hp12 hD) (regValid_mono hwf hp12 hBD) (regValid_mono hwf1 hp2 hrb) hsh
      (fun j hj => hDcell j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))))
      (fun j hj => hBDcell j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))))
      hcb_lo hcb_hi with ⟨d3, f3, hwf3, hp3, hl3, hd3, hr3, hc3⟩
    have hinv_dep : (bInv (pows.getD d rId)).dep = d := hp_d.1
    rw [hinv_dep] at hl2 hd2
    refine ⟨d3, f3, hwf3, layerPref_trans hp12 hp3, by simp only [qbfSize]; omega, ?_, hr3, fun j hj => hc3 j hj⟩
    let Dbig := 4 + N + 6 * qbfSize (.forallQ body)
    have hDb : 4 + N + 6 * qbfSize body ≤ Dbig := by simp [Dbig, qbfSize]; omega
    have hDb1 : 4 + N + 6 * qbfSize body + 1 ≤ Dbig := by simp [Dbig, qbfSize]; omega
    have hb_le : qbfSize body * (16 * (4 + N + 6 * qbfSize body) + 32) ≤ qbfSize body * (16 * Dbig + 32) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsz_eq : qbfSize (.forallQ body) * (16 * Dbig + 32) =
        (16 * Dbig + 32) + qbfSize body * (16 * Dbig + 32) := by
      simp only [qbfSize]; rw [Nat.add_mul, Nat.one_mul]
    change _ ≤ gs.length + qbfSize (.forallQ body) * (16 * Dbig + 32)
    rw [hsz_eq]; omega
  | existsQ body ih =>
    intro d gs deps hdN hwf hId hD hBD hT hpows hvars
    simp only [bEmitQBF]
    simp only [countQuants] at hdN
    have hd_lt : d < N := by omega
    rcases ih (d + 1) gs deps (by omega) hwf hId hD hBD hT hpows hvars
      with ⟨d1, fb, hwf1, hp1, hdb, hlb, hrb, hcb⟩
    have hp_d := hpows d hd_lt
    rcases bConj_spec _ d1 _ (bInv (pows.getD d rId)) fb (DyadBij.iter DyadBij.c0 (2 ^ d)).inv
      hwf1 hrb (regValid_inv (regValid_mono hwf hp1 hp_d.2)) with ⟨d2, hwf2, hp2, hl2, hd2, hsh⟩
    have hcb_lo : ∀ j, j < 2 ^ d →
        DyadBij.ActsAsOnCell fb j (if evalQBFAt (false :: bitsRev d j) body then DyadBij.GJ else DyadBij.id) := by
      intro j hj
      have hj1 : j < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      have h := hcb j hj1; simp only [bitsRev_succ_lt hj] at h; exact h
    have hcb_hi : ∀ j, j < 2 ^ d →
        DyadBij.ActsAsOnCell (DyadBij.conj fb (DyadBij.iter DyadBij.c0 (2 ^ d)).inv) j
          (if evalQBFAt (true :: bitsRev d j) body then DyadBij.GJ else DyadBij.id) := by
      intro j hj
      have hj1 : j + 2 ^ d < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      have h := hcb (j + 2 ^ d) hj1; simp only [bitsRev_succ_add hj] at h
      have hmH : IsHomeo (if evalQBFAt (true :: bitsRev d j) body then DyadBij.GJ else DyadBij.id) := by
        split; exact DyadBij.isHomeo_GJ; exact DyadBij.isHomeo_id
      exact DyadBij.actsAsOnCell_shift_neg hmH h
    have hp12 := layerPref_trans hp1 hp2
    rcases bOr_cell_spec _ d2 rD rBD rT _ _ fD fBD fT fb (DyadBij.conj fb (DyadBij.iter DyadBij.c0 (2 ^ d)).inv)
      (fun j => j < 2 ^ d) (fun j => evalQBFAt (false :: bitsRev d j) body) (fun j => evalQBFAt (true :: bitsRev d j) body)
      hwf2 (regValid_mono hwf hp12 hD) (regValid_mono hwf hp12 hBD) (regValid_mono hwf hp12 hT)
      (regValid_mono hwf1 hp2 hrb) hsh
      (fun j hj => hDcell j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))))
      (fun j hj => hBDcell j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))))
      (fun j hj => hTcell j (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))))
      hcb_lo hcb_hi with ⟨d3, f3, hwf3, hp3, hl3, hd3, hr3, hc3⟩
    have hinv_dep : (bInv (pows.getD d rId)).dep = d := hp_d.1
    rw [hinv_dep] at hl2 hd2
    refine ⟨d3, f3, hwf3, layerPref_trans hp12 hp3, by simp only [qbfSize]; omega, ?_, hr3, fun j hj => hc3 j hj⟩
    let Dbig := 4 + N + 6 * qbfSize (.existsQ body)
    have hDb : 4 + N + 6 * qbfSize body ≤ Dbig := by simp [Dbig, qbfSize]; omega
    have hDb1 : 4 + N + 6 * qbfSize body + 1 ≤ Dbig := by simp [Dbig, qbfSize]; omega
    have hb_le : qbfSize body * (16 * (4 + N + 6 * qbfSize body) + 32) ≤ qbfSize body * (16 * Dbig + 32) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsz_eq : qbfSize (.existsQ body) * (16 * Dbig + 32) =
        (16 * Dbig + 32) + qbfSize body * (16 * Dbig + 32) := by
      simp only [qbfSize]; rw [Nat.add_mul, Nat.one_mul]
    change _ ≤ gs.length + qbfSize (.existsQ body) * (16 * Dbig + 32)
    rw [hsz_eq]; omega

attribute [irreducible] bEmitQBF

private theorem epilogue_dep_bound (N qS dT dQ dN : Nat)
    (hNS : N ≤ qS) (hT : dT = 4 + N) (hQ : dQ ≤ 4 + N + 6 * qS) (hN : dN = max dT dQ + 1) :
    dN + 1 ≤ 8 * (qS + 1) := by omega

private theorem epilogue_len_bound (N qS l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 dT dQ dN : Nat)
    (hNS : N ≤ qS) (hSpos : 1 ≤ qS)
    (hL0 : l0 = 25) (hL1 : l1 = l0 + 2 * N)
    (hL2 : l2 ≤ l1 + N * (2 * (2 + N) + 2))
    (hL3 : l3 ≤ l2 + N * (2 * (2 + N) + 2))
    (hL4 : l4 ≤ l3 + N * (2 * (4 + N) + 2))
    (hL5 : l5 ≤ l4 + 2 * (2 + N) + 2)
    (hL6 : l6 ≤ l5 + N * (N * (2 * (4 + N) + 2)))
    (hL7 : l7 ≤ l6 + qS * (16 * (4 + N + 6 * qS) + 32))
    (hT : dT = 4 + N) (hQ : dQ ≤ 4 + N + 6 * qS)
    (hL8 : l8 ≤ l7 + 2 * max dT dQ + 2) (hD8 : dN = max dT dQ + 1)
    (hL9 : l9 = l8 + 2 * (dN - 4)) (hL10 : l10 = l9 + 2 * (dN - 2)) (hL11 : l11 = l10 + 1) :
    l11 ≤ 256 * (qS + 1) ^ 3 := by
  let S := qS + 1
  have hS3 : S ^ 3 = S * (S * S) := by rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
  have hS2_le : S * S ≤ S ^ 3 := by rw [hS3]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hS1_le : S ≤ S * S := Nat.le_mul_of_pos_left _ (by omega)
  have hmul_b : N * (2 * (2 + N) + 2) ≤ 4 * (S * S) := by
    have hm := Nat.mul_le_mul (show N ≤ S from by omega) (show 2 * (2 + N) + 2 ≤ 4 * S from by omega)
    have hr : S * (4 * S) = 4 * (S * S) := by ac_rfl
    omega
  have hmul_t : N * (2 * (4 + N) + 2) ≤ 6 * (S * S) := by
    have hm := Nat.mul_le_mul (show N ≤ S from by omega) (show 2 * (4 + N) + 2 ≤ 6 * S from by omega)
    have hr : S * (6 * S) = 6 * (S * S) := by ac_rfl
    omega
  have hmul_v : N * (N * (2 * (4 + N) + 2)) ≤ 6 * S ^ 3 := by
    have hm := Nat.mul_le_mul (show N ≤ S from by omega) hmul_t
    have hr : S * (6 * (S * S)) = 6 * S ^ 3 := by rw [hS3]; ac_rfl
    omega
  have hmul_q : qS * (16 * (4 + N + 6 * qS) + 32) ≤ 144 * (S * S) := by
    have hm := Nat.mul_le_mul (show qS ≤ S from by omega) (show 16 * (4 + N + 6 * qS) + 32 ≤ 144 * S from by omega)
    have hr : S * (144 * S) = 144 * (S * S) := by ac_rfl
    omega
  have hSdef : S = qS + 1 := rfl
  change l11 ≤ 256 * S ^ 3
  rw [hS3]; omega

/-- **Complete Exact Semantic & Polynomial-Size Theorem for `compileBFLWLayered`**! -/
theorem theorem_compileBFLWLayered_exact (φ : QBF) :
    let lp := compileBFLWLayered φ
    ∃ deps fOut,
      LayerStateWF lp.gates deps ∧
      lp.out < lp.gates.length ∧
      lp.gates.length ≤ 256 * (qbfSize φ + 1) ^ 3 ∧
      lp.depth ≤ 8 * (qbfSize φ + 1) ∧
      IsHomeo fOut ∧ FixesGeOne fOut ∧
      DyadBij.AgreesOnPow2 (5 + lp.depth) (evalLayerGate .nb lp.gates lp.out)
        (DyadBij.dOpIter (5 + lp.depth) fOut) ∧
      Dyad.Eqv (fOut.fwd Dyad.halfOne) (if evalQBF φ then Dyad.sevenSixteenths else Dyad.nineSixteenths) := by
  unfold compileBFLWLayered; dsimp only
  let N := countQuants φ
  let base := bEmitBase
  rcases bEmitBase_spec with ⟨d0, hwf0, hl0, hdC0, hdC1, hdId, hdB, hdD, hdGJ, hdH,
    hC0, hC1, hId, hB0, hD0, hGJ0, hH0⟩
  have hGJd : base.rGJ.dep = 4 := hdGJ
  have hHd : base.rH.dep = 2 := hdH
  let resPows := bEmitPowersLoop base.gates base.rC0 N
  rcases bEmitPowersLoop_spec N 0 base.gates d0 base.rC0 hwf0 hdC0 hC0
    with ⟨d1, hwf1, hp1, hl1, hpLen0, hpows1_raw⟩
  have hpLen : resPows.2.length = N := hpLen0
  have hpows1 : ∀ i, i < N → (resPows.2.getD i base.rC0).dep = i ∧
      RegValid resPows.1 d1 (resPows.2.getD i base.rC0)
        (DyadBij.iter DyadBij.c0 (2 ^ i)) := fun i hi => by
    simpa only [Nat.zero_add] using hpows1_raw i hi
  have hB1 := regValid_mono hwf0 hp1 hB0
  have hD1 := regValid_mono hwf0 hp1 hD0
  have hGJ1 := regValid_mono hwf0 hp1 hGJ0
  have hH1 := regValid_mono hwf0 hp1 hH0
  have hId1 := regValid_mono hwf0 hp1 hId
  have hpows_get : ∀ t, t < N → ∀ (rDef : Reg), resPows.2.getD t rDef =
      resPows.2.getD t base.rC0 := fun t ht rDef => by
    simp [List.getD, hpLen, ht]
  -- Repeat `B, D, T`
  let resB := bEmitRepeatLoop resPows.1 base.rB resPows.2
  rcases bEmitRepeatLoop_spec DyadBij.bJ DyadBij.isHomeo_bJ DyadBij.fixesOutside_bJ
    resPows.2 0 resPows.1 d1 base.rB DyadBij.bJ hwf1 hB1 (Nat.zero_le _)
    (fun t ht => by rw [hpows_get t (by omega)]; exact hpows1_raw t (by omega))
    DyadBij.fixesAboveHalf_bJ (fun j => by simpa using DyadBij.actsAsOnCell_base_J DyadBij.fixesOutside_bJ j)
    with ⟨d2, fB, hwf2, hp2, hl2, hdepB, hB2, _, hBcell⟩
  let resD := bEmitRepeatLoop resB.1 base.rD resPows.2
  rcases bEmitRepeatLoop_spec DyadBij.dJ DyadBij.isHomeo_dJ DyadBij.fixesOutside_dJ
    resPows.2 0 resB.1 d2 base.rD DyadBij.dJ hwf2 (regValid_mono hwf1 hp2 hD1) (Nat.zero_le _)
    (fun t ht => by rw [hpows_get t (by omega)]; exact ⟨(hpows1_raw t (by omega)).1, regValid_mono hwf1 hp2 (hpows1_raw t (by omega)).2⟩)
    DyadBij.fixesAboveHalf_dJ (fun j => by simpa using DyadBij.actsAsOnCell_base_J DyadBij.fixesOutside_dJ j)
    with ⟨d3, fD, hwf3, hp3, hl3, hdepD, hD3, _, hDcell⟩
  have hp13 := layerPref_trans hp2 hp3
  let resT := bEmitRepeatLoop resD.1 base.rGJ resPows.2
  rcases bEmitRepeatLoop_spec DyadBij.GJ DyadBij.isHomeo_GJ DyadBij.fixesOutside_GJ
    resPows.2 0 resD.1 d3 base.rGJ DyadBij.GJ hwf3 (regValid_mono hwf1 hp13 hGJ1) (Nat.zero_le _)
    (fun t ht => by rw [hpows_get t (by omega)]; exact ⟨(hpows1_raw t (by omega)).1, regValid_mono hwf1 hp13 (hpows1_raw t (by omega)).2⟩)
    DyadBij.fixesAboveHalf_GJ (fun j => by simpa using DyadBij.actsAsOnCell_base_J DyadBij.fixesOutside_GJ j)
    with ⟨d4, fT, hwf4, hp4, hl4, hdepT, hT4, _, hTcell⟩
  have hp14 := layerPref_trans hp13 hp4
  -- `BD = B⁻¹ · D`
  let resBD := bComp resT.1 (bInv resB.2) resD.2
  rcases bComp_spec resT.1 d4 (bInv resB.2) resD.2 fB.inv fD hwf4
    (regValid_inv (regValid_mono hwf2 (layerPref_trans hp3 hp4) hB2)) (regValid_mono hwf3 hp4 hD3)
    with ⟨d5, hwf5, hp5, hl5, hdepBD, hBD5⟩
  have hp15 := layerPref_trans hp14 hp5
  have hBDcell : ∀ j, j < 2 ^ N → DyadBij.ActsAsOnCell (DyadBij.comp fB.inv fD) j (DyadBij.comp DyadBij.bJ.inv DyadBij.dJ) := by
    intro j hj
    have hBj := hBcell j; simp only [Nat.zero_add, hpLen, hj, ite_true] at hBj
    have hDj := hDcell j; simp only [Nat.zero_add, hpLen, hj, ite_true] at hDj
    have hBi := DyadBij.actsAsOnCell_inv hB2.homeo DyadBij.isHomeo_bJ DyadBij.fixesOutside_bJ hBj
    have hbOut : FixesOutside Dyad.quarter Dyad.halfOne DyadBij.bJ.inv := fun x hx hor =>
      DyadBij.isHomeo_bwd_eqv_of_fwd_eqv DyadBij.isHomeo_bJ hx (DyadBij.fixesOutside_bJ x hx hor)
    exact DyadBij.actsAsOnCell_comp hD3.homeo (DyadBij.isHomeo_inv DyadBij.isHomeo_bJ) DyadBij.isHomeo_dJ hbOut hBi hDj
  -- `vars`
  let resVars := bEmitAllVarsAux base.rGJ resPows.2 0 N resBD.1
  rcases bEmitAllVarsAux_spec base.rGJ resPows.2 base.rId N 0 resBD.1 d5
    (by omega) hwf5 (regValid_mono hwf1 hp15 hGJ1) hdGJ
    (fun t ht => by rw [hpows_get t (by omega)]; exact ⟨(hpows1 t (by omega)).1, regValid_mono hwf1 hp15 (hpows1 t (by omega)).2⟩)
    with ⟨d6, hwf6, hp6, hl6, hvLen, hvars6⟩
  have hp16 := layerPref_trans hp15 hp6
  -- `bEmitQBF`
  have hBdep_eq : resB.2.dep = 2 + N := by change (bEmitRepeatLoop _ _ _).2.dep = _; rw [hdepB, hdB, hpLen]
  have hDdep_eq : resD.2.dep = 2 + N := by change (bEmitRepeatLoop _ _ _).2.dep = _; rw [hdepD, hdD, hpLen]
  have hTdep_eq : resT.2.dep = 4 + N := by change (bEmitRepeatLoop _ _ _).2.dep = _; rw [hdepT, hdGJ, hpLen]
  have hBDdep_eq : resBD.2.dep = 3 + N := by
    change (bComp _ _ _).2.dep = _; rw [hdepBD]; dsimp only [bInv]; rw [hBdep_eq, hDdep_eq, Nat.max_self]; omega
  let resQ := bEmitQBF base.rId resD.2 resBD.2 resT.2 resPows.2 resVars.2 0 resVars.1 φ
  rcases bEmitQBF_spec base.rId resD.2 resBD.2 resT.2 resPows.2 resVars.2 fD (DyadBij.comp fB.inv fD) fT N hpLen hvLen
    hDdep_eq hBDdep_eq hTdep_eq hdId
    (fun j hj => by have h := hDcell j; simpa [Nat.zero_add, hpLen, hj] using h)
    hBDcell
    (fun j hj => by have h := hTcell j; simpa [Nat.zero_add, hpLen, hj] using h)
    φ 0 resVars.1 d6 (by omega) hwf6 (regValid_mono hwf1 hp16 hId1)
    (regValid_mono hwf3 (layerPref_trans hp4 (layerPref_trans hp5 hp6)) hD3)
    (regValid_mono hwf5 hp6 hBD5)
    (regValid_mono hwf4 (layerPref_trans hp5 hp6) hT4)
    (fun t ht => by rw [hpows_get t ht]; exact ⟨(hpows1 t ht).1, regValid_mono hwf1 hp16 (hpows1 t ht).2⟩)
    (fun i hi => by
      rcases hvars6 i hi with ⟨hvd, fv, hfv, hfc⟩
      have hvd' : (resVars.2.getD i base.rId).dep = 4 + N := by
        change ((bEmitAllVarsAux base.rGJ resPows.2 0 N resBD.1).2.getD i base.rId).dep = 4 + N
        rw [hvd, hpLen]
      exact ⟨hvd', fv, hfv, fun j hj => by simpa [Nat.zero_add, hpLen] using hfc j (by rwa [hpLen])⟩)
    with ⟨d7, fuQ, hwf7, hp7, hduQ, hl7, huQ7, huQcell⟩
  have hp17 := layerPref_trans hp16 hp7
  -- Epilogue
  unfold bEmitEpilogue; dsimp only
  have hT7 := regValid_mono hwf4 (layerPref_trans hp5 (layerPref_trans hp6 hp7)) hT4
  have hGJ7 := regValid_mono hwf1 hp17 hGJ1
  have hH7 := regValid_mono hwf1 hp17 hH1
  let resNeg := bNeg resQ.1 resT.2 resQ.2
  rcases bNeg_cell_spec resQ.1 d7 resT.2 resQ.2 fT fuQ (fun j => j = 0) (fun _ => evalQBF φ)
    hwf7 hT7 huQ7
    (fun j hj => by subst hj; have h := hTcell 0; simpa [Nat.zero_add, hpLen, Nat.two_pow_pos] using h)
    (fun j hj => by subst hj; exact huQcell 0 (by decide))
    with ⟨d8, fNeg, hwf8, hp8, hl8, hdNeg, hNeg8, hNegCell⟩
  have hdNeg_ge4 : 4 ≤ resNeg.2.dep := by change 4 ≤ (bNeg _ _ _).2.dep; rw [hdNeg, hTdep_eq]; omega
  let resGJ := bPadTo resNeg.1 base.rGJ resNeg.2.dep
  rcases bPadTo_spec resNeg.1 d8 base.rGJ resNeg.2.dep DyadBij.GJ hwf8 (regValid_mono hwf7 hp8 hGJ7) (by omega)
    with ⟨d9, hwf9, hp9, hl9, hdGJ9, hGJ9⟩
  let resH := bPadTo resGJ.1 base.rH resNeg.2.dep
  rcases bPadTo_spec resGJ.1 d9 base.rH resNeg.2.dep DyadBij.hRead hwf9 (regValid_mono hwf7 (layerPref_trans hp8 hp9) hH7) (by omega)
    with ⟨d10, hwf10, hp10, hl10, hdH10, hH10⟩
  have hNeg10 := regValid_mono hwf8 (layerPref_trans hp9 hp10) hNeg8
  have hGJ10 := regValid_mono hwf9 hp10 hGJ9
  let fList := [DyadBij.hRead.inv, fNeg, fNeg, DyadBij.GJ.inv, DyadBij.hRead]
  let fOut := DyadBij.composeList fList
  let wOut := [resH.2.neg, resNeg.2.pos, resNeg.2.pos, resGJ.2.neg, resH.2.pos]
  have hOut := bEmit_word_spec resH.1 d10 resNeg.2.dep wOut fList hwf10 (by simp [wOut]) rfl
    (fun g hg => by simp [fList] at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_inv DyadBij.isHomeo_hRead; exact hNeg8.homeo; exact DyadBij.isHomeo_inv DyadBij.isHomeo_GJ; exact DyadBij.isHomeo_hRead)
    (fun g hg => by simp [fList] at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_hRead DyadBij.fixesGeOne_hRead; exact hNeg8.fixes; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_GJ DyadBij.fixesGeOne_GJ; exact DyadBij.fixesGeOne_hRead)
    (fun i hi => by match i with
      | 0 => exact ⟨hH10.neg_lt, hH10.neg_dep.trans hdH10, by have h := hH10.agr_neg; rw [hdH10] at h; exact h⟩
      | 1 | 2 => exact ⟨hNeg10.pos_lt, hNeg10.pos_dep, hNeg10.agr_pos⟩
      | 3 => exact ⟨hGJ10.neg_lt, hGJ10.neg_dep.trans hdGJ9, by have h := hGJ10.agr_neg; rw [hdGJ9] at h; exact h⟩
      | 4 => exact ⟨hH10.pos_lt, hH10.pos_dep.trans hdH10, by have h := hH10.agr_pos; rw [hdH10] at h; exact h⟩
      | _ + 5 => exact False.elim (by simp only [wOut, List.length_cons, List.length_nil] at hi; omega))
  dsimp only at hOut
  -- Exact evaluation of `fOut.fwd (1/2)`:
  have hfOut_half : Dyad.Eqv (fOut.fwd Dyad.halfOne) (if evalQBF φ then Dyad.sevenSixteenths else Dyad.nineSixteenths) := by
    have hNeg0 := hNegCell 0 rfl
    have hNegH := hNeg8.homeo
    have h1 := DyadBij.hRead_bwd_half
    have h2 : Dyad.Eqv (fNeg.fwd (DyadBij.hRead.bwd Dyad.halfOne)) (fNeg.fwd Dyad.nine32) := hNegH.congr_fwd h1
    cases hφ : evalQBF φ with
    | true =>
      simp only [hφ, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hNeg0 ⊢
      have hfn1 : Dyad.Eqv (fNeg.fwd Dyad.nine32) Dyad.nine32 := hNeg0 Dyad.nine32 (by decide) (by decide)
      have hfn2 : Dyad.Eqv (fNeg.fwd (fNeg.fwd (DyadBij.hRead.bwd Dyad.halfOne))) Dyad.nine32 :=
        Dyad.eqv_trans (hNegH.congr_fwd (Dyad.eqv_trans h2 hfn1)) hfn1
      have hgj : Dyad.Eqv (DyadBij.GJ.bwd (fNeg.fwd (fNeg.fwd (DyadBij.hRead.bwd Dyad.halfOne)))) Dyad.thirtyfive128 :=
        Dyad.eqv_trans (DyadBij.isHomeo_GJ.congr_bwd hfn2) DyadBij.GJ_inv_at_nine32
      exact Dyad.eqv_trans (DyadBij.isHomeo_hRead.congr_fwd hgj) DyadBij.hRead_at_thirtyfive128
    | false =>
      simp only [hφ, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hNeg0 ⊢
      have hfn1 : Dyad.Eqv (fNeg.fwd Dyad.nine32) Dyad.nineteen64 :=
        Dyad.eqv_trans (hNeg0 Dyad.nine32 (by decide) (by decide)) DyadBij.GJ_at_nine32
      have hfn2 : Dyad.Eqv (fNeg.fwd (fNeg.fwd (DyadBij.hRead.bwd Dyad.halfOne))) (DyadBij.GJ.fwd Dyad.nineteen64) :=
        Dyad.eqv_trans (hNegH.congr_fwd (Dyad.eqv_trans h2 hfn1)) (hNeg0 Dyad.nineteen64 (by decide) (by decide))
      have hgj : Dyad.Eqv (DyadBij.GJ.bwd (fNeg.fwd (fNeg.fwd (DyadBij.hRead.bwd Dyad.halfOne)))) Dyad.nineteen64 :=
        Dyad.eqv_trans (DyadBij.isHomeo_GJ.congr_bwd hfn2) (DyadBij.isHomeo_GJ.bwd_fwd (by decide))
      exact Dyad.eqv_trans (DyadBij.isHomeo_hRead.congr_fwd hgj) DyadBij.hRead_at_nineteen64
  -- Polynomial size & depth bounds:
  have hL2 : resB.1.length ≤ resPows.1.length + N * (2 * (2 + N) + 2) := by
    have h := hl2; rw [hpLen, hdB] at h; exact h
  have hL3 : resD.1.length ≤ resB.1.length + N * (2 * (2 + N) + 2) := by
    have h := hl3; rw [hpLen, hdD] at h; exact h
  have hL4 : resT.1.length ≤ resD.1.length + N * (2 * (4 + N) + 2) := by
    have h := hl4; rw [hpLen, hdGJ] at h; exact h
  have hL5 : resBD.1.length ≤ resT.1.length + 2 * (2 + N) + 2 := by
    have hmax_bd : max (bInv resB.2).dep resD.2.dep = 2 + N := by
      dsimp only [bInv]; rw [hBdep_eq, hDdep_eq, Nat.max_self]
    have h := hl5; rw [hmax_bd] at h; exact h
  have hL6 : resVars.1.length ≤ resBD.1.length + N * (N * (2 * (4 + N) + 2)) := by
    have h := hl6; rw [hpLen] at h; exact h
  have hL9 : resGJ.1.length = resNeg.1.length + 2 * (resNeg.2.dep - 4) := by
    have h := hl9; rw [hGJd] at h; exact h
  have hL10 : resH.1.length = resGJ.1.length + 2 * (resNeg.2.dep - 2) := by
    have h := hl10; rw [hHd] at h; exact h
  have hlen_bound : (bEmit resH.1 (.lWord wOut)).1.length ≤ 256 * (qbfSize φ + 1) ^ 3 :=
    epilogue_len_bound N (qbfSize φ) base.gates.length resPows.1.length resB.1.length resD.1.length
      resT.1.length resBD.1.length resVars.1.length resQ.1.length resNeg.1.length resGJ.1.length
      resH.1.length (bEmit resH.1 (.lWord wOut)).1.length resT.2.dep resQ.2.dep resNeg.2.dep
      (countQuants_le_qbfSize φ) (qbfSize_pos φ) hl0 hl1 hL2 hL3 hL4 hL5 hL6 hl7 hTdep_eq hduQ
      hl8 hdNeg hL9 hL10 hOut.2.2.1
  have hdep_bound : resNeg.2.dep + 1 ≤ 8 * (qbfSize φ + 1) :=
    epilogue_dep_bound N (qbfSize φ) resT.2.dep resQ.2.dep resNeg.2.dep
      (countQuants_le_qbfSize φ) hTdep_eq hduQ hdNeg
  refine ⟨_, fOut, hOut.1, hOut.2.2.2.1, hlen_bound, hdep_bound,
    DyadBij.isHomeo_composeList (fun g hg => by simp [fList] at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_inv DyadBij.isHomeo_hRead; exact hNeg8.homeo; exact DyadBij.isHomeo_inv DyadBij.isHomeo_GJ; exact DyadBij.isHomeo_hRead),
    DyadBij.fixesGeOne_composeList
      (fun g hg => by simp [fList] at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.isHomeo_inv DyadBij.isHomeo_hRead; exact hNeg8.homeo; exact DyadBij.isHomeo_inv DyadBij.isHomeo_GJ; exact DyadBij.isHomeo_hRead)
      (fun g hg => by simp [fList] at hg; rcases hg with rfl | rfl | rfl | rfl; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_hRead DyadBij.fixesGeOne_hRead; exact hNeg8.fixes; exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_GJ DyadBij.fixesGeOne_GJ; exact DyadBij.fixesGeOne_hRead),
    hOut.2.2.2.2.2, hfOut_half⟩

/-- **Complete Closed-UTLC BFLW Semantic Compiler `compileBFLW : QBF → ClosedTerm`**! -/
def compileBFLW (φ : QBF) : ClosedTerm :=
  let lp := compileBFLWLayered φ
  ⟨compileLayeredToUTLC lp, by
    rcases theorem_compileBFLWLayered_exact φ with ⟨deps, _, hwf, hout, _⟩
    exact compileLayerGatesToUTLC_closed lp.depth lp.out lp.gates [] deps hwf hout⟩

-- -----------------------------------------------------------------------------
-- Dual-Mode (`NB`/`BF`) `OpNet` Trace Semantics, Pure `NB` Semantic Readout
-- (ZERO `time` field!), & Exact `BF` Mode Erasure Theorem!
-- -----------------------------------------------------------------------------

inductive OpEvent where
  | la (branchBit : Bool)
  | pn (cmp : Ordering)
  | ln
  | erase
  deriving DecidableEq, Repr

def OpEvent.isComm : OpEvent → Bool
  | .pn .lt => true
  | .pn .gt => true
  | _       => false

def countComms (tr : List OpEvent) : Nat := (tr.filter OpEvent.isComm).length

def extractPNTrace (tr : List OpEvent) : List Ordering :=
  tr.filterMap (fun e => match e with | .pn o => some o | _ => none)

def pnBoxCompare (v loopV : DyadBij) : Ordering :=
  Dyad.cmp ((DyadBij.comp v loopV).fwd Dyad.one) (v.fwd Dyad.one)

theorem pnBoxCompare_fixesGeOne {v loopV : DyadBij} (hv1 : Dyad.Le Dyad.one (v.fwd Dyad.one))
    (hfix : FixesGeOne loopV) :
    pnBoxCompare v loopV = Ordering.eq ∧ pnBoxCompare v loopV = pnBoxCompare v DyadBij.id := by
  unfold pnBoxCompare DyadBij.comp; dsimp only
  have h1 : Dyad.cmp (loopV.fwd (v.fwd Dyad.one)) (v.fwd Dyad.one) = Ordering.eq :=
    Dyad.cmp_eq_iff.mpr (hfix (v.fwd Dyad.one) hv1)
  have h2 : Dyad.cmp (v.fwd Dyad.one) (v.fwd Dyad.one) = Ordering.eq :=
    Dyad.cmp_eq_iff.mpr (Dyad.eqv_refl _)
  exact ⟨h1, h1.trans h2.symm⟩

def lnFanWire (wb w : DyadBij) : DyadBij :=
  DyadBij.comp DyadBij.genx (DyadBij.lift (DyadBij.comp wb w.inv))

theorem lnFanWire_ge_one {wb w : DyadBij} (hwb : IsHomeo wb) (hw : IsHomeo w) :
    Dyad.Le Dyad.one ((lnFanWire wb w).fwd Dyad.one) := by
  unfold lnFanWire DyadBij.comp; dsimp only
  have hx1 : Dyad.Eqv (DyadBij.genx.fwd Dyad.one) Dyad.two :=
    Dyad.eqv_trans (DyadBij.genx_of_le_one (Dyad.le_refl _)) (by decide)
  have hgt : Dyad.Lt Dyad.one (DyadBij.genx.fwd Dyad.one) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hx1)).mp (by decide)
  have hl := DyadBij.lift_of_gt_one (DyadBij.comp wb w.inv) hgt
  have hpos := (DyadBij.isHomeo_comp hwb (DyadBij.isHomeo_inv hw)).pos_fwd (Dyad.subOne_pos hgt)
  exact Dyad.le_of_lt ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hl)).mp (Dyad.addOne_gt_one hpos))

structure BoxOpNetState where
  mode  : BridgeMode
  boxes : List DyadBij
  trace : List OpEvent

def eraseFixesGeOneBoxes (st : BoxOpNetState) : BoxOpNetState :=
  { st with boxes := st.boxes.map (fun _ => DyadBij.id) }

def stepLayerOpNet (st : BoxOpNetState) (g : LayerGate) : BoxOpNetState :=
  let v := match g with
    | .lP0      => DyadBij.boxP0 st.mode
    | .lP1      => DyadBij.boxP1 st.mode
    | .lN0      => DyadBij.boxN0 st.mode
    | .lN1      => DyadBij.boxN1 st.mode
    | .lWord ws => DyadBij.boxWord (ws.map (fun a => st.boxes.getD a DyadBij.id))
  let pnRes := pnBoxCompare (lnFanWire DyadBij.id DyadBij.id) v
  let stepEvs : List OpEvent := match g with
    | .lP0 | .lP1 => [OpEvent.la (st.mode == .nb), OpEvent.ln, OpEvent.pn pnRes]
    | .lN0 | .lN1 => [OpEvent.la (st.mode == .nb), OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]
    | .lWord ws   => List.replicate ws.length (OpEvent.la false) ++ [OpEvent.ln, OpEvent.pn pnRes]
  ⟨st.mode, st.boxes ++ [v], st.trace ++ stepEvs⟩

def runLayeredOpNet (mode : BridgeMode) (lp : LayeredBoxProg) : BoxOpNetState × DyadBij :=
  let st := lp.gates.foldl stepLayerOpNet ⟨mode, [], []⟩
  let vOut := st.boxes.getD lp.out DyadBij.id
  let wTest := DyadBij.readoutTestWire mode lp.depth vOut
  let finalBit : Bool := match mode with
    | .nb => Dyad.leb (wTest.fwd Dyad.one) Dyad.one
    | .bf => false
  ({ st with trace := st.trace ++ [OpEvent.la finalBit, OpEvent.erase, OpEvent.erase] }, wTest)

def stepLayerOpNetErased (st : BoxOpNetState) (g : LayerGate) : BoxOpNetState :=
  let pnRes := pnBoxCompare (lnFanWire DyadBij.id DyadBij.id) DyadBij.id
  let stepEvs : List OpEvent := match g with
    | .lP0 | .lP1 => [OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]
    | .lN0 | .lN1 => [OpEvent.la false, OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]
    | .lWord ws   => List.replicate ws.length (OpEvent.la false) ++ [OpEvent.ln, OpEvent.pn pnRes]
  ⟨.bf, st.boxes ++ [DyadBij.id], st.trace ++ stepEvs⟩

def runLayeredOpNetErased (lp : LayeredBoxProg) : BoxOpNetState :=
  let st := lp.gates.foldl stepLayerOpNetErased ⟨.bf, [], []⟩
  { st with trace := st.trace ++ [OpEvent.la false, OpEvent.erase, OpEvent.erase] }

private theorem list_take_succ_getD {α : Type} (xs : List α) (d : α) (m : Nat) (hm : m < xs.length) :
    xs.take (m + 1) = xs.take m ++ [xs.getD m d] := by
  induction xs generalizing m with
  | nil => simp at hm
  | cons x tl ih =>
    cases m with
    | zero => rfl
    | succ r =>
      simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append]
      exact congrArg (List.cons x) (ih r (by simp at hm; omega))

private theorem filter_replicate_la_comm (n : Nat) :
    (List.replicate n (OpEvent.la false)).filter OpEvent.isComm = [] := by
  induction n with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, OpEvent.isComm, ih]

private theorem filterMap_replicate_la_pn (n : Nat) :
    (List.replicate n (OpEvent.la false)).filterMap (fun e => match e with | .pn o => some o | _ => none) = [] := by
  induction n with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

theorem runLayeredOpNet_spec (mode : BridgeMode) (lp : LayeredBoxProg) (deps : List Nat)
    (hwf : LayerStateWF lp.gates deps) :
    let res := runLayeredOpNet mode lp
    res.1.boxes.length = lp.gates.length ∧
    (∀ i, i < lp.gates.length → res.1.boxes.getD i DyadBij.id = evalLayerGate mode lp.gates i) ∧
    (∀ i, i < lp.gates.length → FixesGeOne (res.1.boxes.getD i DyadBij.id)) ∧
    res.1.trace.length ≤ 8 * lp.gates.length + 3 ∧
    countComms res.1.trace = 0 ∧
    extractPNTrace res.1.trace = List.replicate lp.gates.length Ordering.eq := by
  have hfold : ∀ (k : Nat), k ≤ lp.gates.length →
      let st := (lp.gates.take k).foldl stepLayerOpNet ⟨mode, [], []⟩
      st.mode = mode ∧ st.boxes.length = k ∧
      (∀ i, i < k → st.boxes.getD i DyadBij.id = evalLayerGate mode lp.gates i) ∧
      st.trace.length ≤ 8 * k ∧ countComms st.trace = 0 ∧
      extractPNTrace st.trace = List.replicate k Ordering.eq := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi), by simp, rfl, rfl⟩
    | succ m ih =>
      intro hle
      have hm : m < lp.gates.length := by omega
      rw [list_take_succ_getD lp.gates .lP0 m hm, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hst := ih (by omega); dsimp only at hst
      generalize hst_def : (lp.gates.take m).foldl stepLayerOpNet ⟨mode, [], []⟩ = st
      rw [hst_def] at hst
      rcases hst with ⟨hmode, hblen, hboxes, htlen, hcomms, hpntr⟩
      unfold stepLayerOpNet; dsimp only
      have hg_wf := hwf.2 m hm
      have hv_eq : (match lp.gates.getD m .lP0 with
        | .lP0 => DyadBij.boxP0 st.mode | .lP1 => DyadBij.boxP1 st.mode
        | .lN0 => DyadBij.boxN0 st.mode | .lN1 => DyadBij.boxN1 st.mode
        | .lWord ws => DyadBij.boxWord (ws.map (fun a => st.boxes.getD a DyadBij.id))) =
        evalLayerGate mode lp.gates m := by
        rw [hmode]; unfold evalLayerGate evalLayerGateVal
        cases hg : lp.gates.getD m .lP0 with
        | lP0 | lP1 | lN0 | lN1 => rfl
        | lWord ws =>
          rw [hg] at hg_wf; unfold LayerGateWF at hg_wf; dsimp only
          congr 1; apply List.map_congr_left
          intro a ha
          have ha_lt := (hg_wf.2.2 a ha).1
          rw [hboxes a ha_lt, evalLayerGateVal_indep mode hwf (fun _ _ => rfl) (a + 1) m a (Nat.lt_trans ha_lt hm) (by omega) ha_lt]; rfl
      have hpn_eq : pnBoxCompare (lnFanWire DyadBij.id DyadBij.id)
          (match lp.gates.getD m .lP0 with
           | .lP0 => DyadBij.boxP0 st.mode | .lP1 => DyadBij.boxP1 st.mode
           | .lN0 => DyadBij.boxN0 st.mode | .lN1 => DyadBij.boxN1 st.mode
           | .lWord ws => DyadBij.boxWord (ws.map (fun a => st.boxes.getD a DyadBij.id))) = Ordering.eq := by
        rw [hv_eq]
        exact (pnBoxCompare_fixesGeOne (lnFanWire_ge_one DyadBij.isHomeo_id DyadBij.isHomeo_id)
          (fixesGeOne_evalLayerGate mode lp.gates m)).1
      refine ⟨hmode, by simp [hblen], ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases him : i < m
        · rw [list_getD_append_left _ _ i DyadBij.id (by omega)]; exact hboxes i him
        · have heq : i = m := by omega
          have hsnoc := list_getD_snoc_eq st.boxes
            (match lp.gates.getD m .lP0 with
             | .lP0 => DyadBij.boxP0 st.mode | .lP1 => DyadBij.boxP1 st.mode
             | .lN0 => DyadBij.boxN0 st.mode | .lN1 => DyadBij.boxN1 st.mode
             | .lWord ws => DyadBij.boxWord (ws.map (fun a => st.boxes.getD a DyadBij.id))) DyadBij.id
          rw [hblen] at hsnoc; rw [heq, hsnoc, hv_eq]
      · cases hg : lp.gates.getD m .lP0 with
        | lP0 | lP1 | lN0 | lN1 => simp; omega
        | lWord ws =>
          rw [hg] at hg_wf; unfold LayerGateWF at hg_wf
          have hwl : ws.length ≤ 6 := hg_wf.1
          simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · unfold countComms at hcomms ⊢
        rw [List.filter_append, List.length_append, hcomms, Nat.zero_add, hpn_eq]
        cases lp.gates.getD m .lP0 with
        | lP0 | lP1 | lN0 | lN1 => rfl
        | lWord ws => rw [List.filter_append, filter_replicate_la_comm]; rfl
      · unfold extractPNTrace at hpntr ⊢
        rw [List.filterMap_append, hpntr, hpn_eq]
        have hstep_pn : List.filterMap (fun e => match e with | .pn o => some o | _ => none)
            (match lp.gates.getD m .lP0 with
             | .lP0 | .lP1 => [OpEvent.la (st.mode == .nb), OpEvent.ln, OpEvent.pn Ordering.eq]
             | .lN0 | .lN1 => [OpEvent.la (st.mode == .nb), OpEvent.la false, OpEvent.ln, OpEvent.pn Ordering.eq]
             | .lWord ws   => List.replicate ws.length (OpEvent.la false) ++ [OpEvent.ln, OpEvent.pn Ordering.eq]) = [Ordering.eq] := by
          cases lp.gates.getD m .lP0 with
          | lP0 | lP1 | lN0 | lN1 => rfl
          | lWord ws => rw [List.filterMap_append, filterMap_replicate_la_pn]; rfl
        rw [hstep_pn, List.replicate_succ']
  have hfull := hfold lp.gates.length (Nat.le_refl _)
  rw [List.take_length] at hfull
  rcases hfull with ⟨_, hblen, hboxes, htlen, hcomms, hpntr⟩
  unfold runLayeredOpNet; dsimp only
  refine ⟨hblen, hboxes, fun i hi => by rw [hboxes i hi]; exact fixesGeOne_evalLayerGate mode lp.gates i,
    by simp; omega, ?_, ?_⟩
  · unfold countComms at hcomms ⊢; rw [List.filter_append, List.length_append, hcomms]; rfl
  · unfold extractPNTrace at hpntr ⊢; rw [List.filterMap_append, hpntr]; simp

/-- Pure semantic `NB`-mode halting & readout relation (ZERO operational `time` field!).
    Exact honest scope: inductive `OpNet` box-schedule semantics over well-formed `LayeredBoxProg`
    matching `68B6` (`NBvsBFPSPACEDichotomy.lean`). -/
def NBHaltsWithTestWire (T : ClosedTerm) (u : Nat) (wTest : DyadBij) : Prop :=
  ∃ (lp : LayeredBoxProg) (deps : List Nat),
    LayerStateWF lp.gates deps ∧
    lp.out < lp.gates.length ∧
    T.term = compileLayeredToUTLC lp ∧
    (runLayeredOpNet .nb lp).1.trace.length ≤ u ∧
    countComms (runLayeredOpNet .nb lp).1.trace = 0 ∧
    (runLayeredOpNet .nb lp).2 = wTest

/-- **Pure Semantic `NB` Existence & Exact `7/8` vs `9/8` Readout Theorem (`theorem_bflw_nb_semantic_readout`)**:
    For EVERY `φ : QBF`:
    1. `compileBFLW φ` halts in `≤ nbBudget φ` `OpNet` steps with `0` `COMM`s producing test wire `w`,
    2. `w(1) = 7/8 ≤ 1` when `evalQBF φ = true`, and `w(1) = 9/8 > 1` when `evalQBF φ = false`,
    3. `Dyad.leb (w.fwd 1) 1 = evalQBF φ` (ZERO `time` field!). -/
theorem theorem_bflw_nb_semantic_readout (φ : QBF) :
    let lp := compileBFLWLayered φ
    let w := (runLayeredOpNet .nb lp).2
    NBHaltsWithTestWire (compileBFLW φ) (nbBudget φ) w ∧
    (evalQBF φ = true  → Dyad.Eqv (w.fwd Dyad.one) Dyad.sevenEighths) ∧
    (evalQBF φ = false → Dyad.Eqv (w.fwd Dyad.one) Dyad.nineEighths) ∧
    Dyad.leb (w.fwd Dyad.one) Dyad.one = evalQBF φ := by
  dsimp only
  rcases theorem_compileBFLWLayered_exact φ with ⟨deps, fOut, hwf, hout, _, _, hfH, hfF, hagr, hhalf⟩
  have hop := runLayeredOpNet_spec .nb (compileBFLWLayered φ) deps hwf; dsimp only at hop
  have hhalts : NBHaltsWithTestWire (compileBFLW φ) (nbBudget φ) (runLayeredOpNet .nb (compileBFLWLayered φ)).2 :=
    ⟨compileBFLWLayered φ, deps, hwf, hout, rfl, hop.2.2.2.1, hop.2.2.2.2.1, rfl⟩
  have hvOut_eq : (runLayeredOpNet .nb (compileBFLWLayered φ)).2 =
      DyadBij.readoutTestWire .nb (compileBFLWLayered φ).depth
        (evalLayerGate .nb (compileBFLWLayered φ).gates (compileBFLWLayered φ).out) := by
    have hb := hop.2.1 (compileBFLWLayered φ).out hout
    unfold runLayeredOpNet at hb ⊢; dsimp only at hb ⊢
    rw [hb]
  have hread : Dyad.Eqv ((runLayeredOpNet .nb (compileBFLWLayered φ)).2.fwd Dyad.one)
      (Dyad.dbl (fOut.fwd Dyad.halfOne)) := by
    rw [hvOut_eq]
    exact DyadBij.readoutTestWire_nb_exact (compileBFLWLayered φ).depth
      (isHomeo_evalLayerGate .nb _ _) hfH hfF hagr
  have hres : Dyad.Eqv ((runLayeredOpNet .nb (compileBFLWLayered φ)).2.fwd Dyad.one)
      (if evalQBF φ then Dyad.sevenEighths else Dyad.nineEighths) := by
    cases hφ : evalQBF φ with
    | true =>
      rw [hφ] at hhalf; simp only [ite_true] at hhalf ⊢
      exact Dyad.eqv_trans hread (Dyad.eqv_trans (Dyad.dbl_congr hhalf) (by decide))
    | false =>
      rw [hφ] at hhalf; simp only [Bool.false_eq_true, ite_false] at hhalf ⊢
      exact Dyad.eqv_trans hread (Dyad.eqv_trans (Dyad.dbl_congr hhalf) (by decide))
  refine ⟨hhalts, ?_, ?_, ?_⟩
  · intro ht; rw [ht] at hres; exact hres
  · intro hf; rw [hf] at hres; exact hres
  · cases hφ : evalQBF φ with
    | true =>
      rw [hφ] at hres; simp only [ite_true] at hres
      exact Dyad.leb_true_iff.mpr ((Dyad.le_congr (Dyad.eqv_symm hres) (Dyad.eqv_refl _)).mp (by decide))
    | false =>
      rw [hφ] at hres; simp only [Bool.false_eq_true, ite_false] at hres
      exact Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hres)).mp (by decide))

/-- **Exact `BF` Mode Erasure Theorem on `compileBFLW φ` (`theorem_bflw_bf_mode_erasure`)**:
    On the EXACT SAME `compileBFLW φ`:
    1. Every register box `V` satisfies `FixesGeOne V` AND `70K1`'s `bfBridge` erasure identity
       `conj V (betaFreeBridge w) ≈ dOp V` for every homeomorphism `w`,
    2. Under `BF` mode (`BridgeMode.bf`), `countComms = 0`, AND
    3. `eraseFixesGeOneBoxes` maps every register box identically to `DyadBij.id` with
       bit-for-bit identical full traces and `PN` traces (`List.replicate _ Ordering.eq`)! -/
theorem theorem_bflw_bf_mode_erasure (φ : QBF) :
    let lp := compileBFLWLayered φ
    let resBF := (runLayeredOpNet .bf lp).1
    let erasedBF := runLayeredOpNetErased lp
    (∀ i, i < lp.gates.length → FixesGeOne (resBF.boxes.getD i DyadBij.id)) ∧
    (∀ i (w : DyadBij), i < lp.gates.length → IsHomeo w →
      BijEqv (DyadBij.conj (resBF.boxes.getD i DyadBij.id) (DyadBij.betaFreeBridge w))
             (DyadBij.dOp (resBF.boxes.getD i DyadBij.id))) ∧
    countComms resBF.trace = 0 ∧
    eraseFixesGeOneBoxes resBF = erasedBF ∧
    resBF.trace = erasedBF.trace ∧
    extractPNTrace resBF.trace = List.replicate lp.gates.length Ordering.eq := by
  dsimp only
  rcases theorem_compileBFLWLayered_exact φ with ⟨deps, _, hwf, _, _⟩
  let lp := compileBFLWLayered φ
  have hop := runLayeredOpNet_spec .bf lp deps hwf; dsimp only at hop
  have hfold : ∀ k, k ≤ lp.gates.length →
      let sReal := (lp.gates.take k).foldl stepLayerOpNet ⟨.bf, [], []⟩
      let sErased := (lp.gates.take k).foldl stepLayerOpNetErased ⟨.bf, [], []⟩
      sReal.mode = .bf ∧ sReal.boxes.length = k ∧
      (∀ i, i < k → sReal.boxes.getD i DyadBij.id = evalLayerGate .bf lp.gates i) ∧
      eraseFixesGeOneBoxes sReal = sErased := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi), rfl⟩
    | succ m ih =>
      intro hle
      have hm : m < lp.gates.length := by omega
      rw [list_take_succ_getD lp.gates .lP0 m hm, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hst := ih (by omega); dsimp only at hst
      generalize hdef1 : (lp.gates.take m).foldl stepLayerOpNet ⟨.bf, [], []⟩ = sReal
      generalize hdef2 : (lp.gates.take m).foldl stepLayerOpNetErased ⟨.bf, [], []⟩ = sErased
      rw [hdef1, hdef2] at hst
      rcases hst with ⟨hmode, hblen, hboxes, herase⟩
      have htr_eq : sReal.trace = sErased.trace := by
        simpa [eraseFixesGeOneBoxes] using congrArg BoxOpNetState.trace herase
      have hbox_map : sReal.boxes.map (fun _ => DyadBij.id) = sErased.boxes := by
        simpa [eraseFixesGeOneBoxes] using congrArg BoxOpNetState.boxes herase
      have hg_wf := hwf.2 m hm
      unfold stepLayerOpNet stepLayerOpNetErased; dsimp only
      have hv_eq : (match lp.gates.getD m .lP0 with
        | .lP0 => DyadBij.boxP0 sReal.mode | .lP1 => DyadBij.boxP1 sReal.mode
        | .lN0 => DyadBij.boxN0 sReal.mode | .lN1 => DyadBij.boxN1 sReal.mode
        | .lWord ws => DyadBij.boxWord (ws.map (fun a => sReal.boxes.getD a DyadBij.id))) =
        evalLayerGate .bf lp.gates m := by
        rw [hmode]; unfold evalLayerGate evalLayerGateVal
        cases hg : lp.gates.getD m .lP0 with
        | lP0 | lP1 | lN0 | lN1 => rfl
        | lWord ws =>
          rw [hg] at hg_wf; unfold LayerGateWF at hg_wf; dsimp only
          congr 1; apply List.map_congr_left; intro a ha
          have ha_lt := (hg_wf.2.2 a ha).1
          rw [hboxes a ha_lt, evalLayerGateVal_indep .bf hwf (fun _ _ => rfl) (a + 1) m a (Nat.lt_trans ha_lt hm) (by omega) ha_lt]; rfl
      have hpn_same : pnBoxCompare (lnFanWire DyadBij.id DyadBij.id)
          (match lp.gates.getD m .lP0 with
           | .lP0 => DyadBij.boxP0 sReal.mode | .lP1 => DyadBij.boxP1 sReal.mode
           | .lN0 => DyadBij.boxN0 sReal.mode | .lN1 => DyadBij.boxN1 sReal.mode
           | .lWord ws => DyadBij.boxWord (ws.map (fun a => sReal.boxes.getD a DyadBij.id))) =
          pnBoxCompare (lnFanWire DyadBij.id DyadBij.id) DyadBij.id := by
        rw [hv_eq]
        exact (pnBoxCompare_fixesGeOne (lnFanWire_ge_one DyadBij.isHomeo_id DyadBij.isHomeo_id)
          (fixesGeOne_evalLayerGate .bf lp.gates m)).2
      refine ⟨hmode, by simp [hblen], ?_, ?_⟩
      · intro i hi
        by_cases him : i < m
        · rw [list_getD_append_left _ _ i DyadBij.id (by omega)]; exact hboxes i him
        · have heq : i = m := by omega
          have hsnoc := list_getD_snoc_eq sReal.boxes
            (match lp.gates.getD m .lP0 with
             | .lP0 => DyadBij.boxP0 sReal.mode | .lP1 => DyadBij.boxP1 sReal.mode
             | .lN0 => DyadBij.boxN0 sReal.mode | .lN1 => DyadBij.boxN1 sReal.mode
             | .lWord ws => DyadBij.boxWord (ws.map (fun a => sReal.boxes.getD a DyadBij.id))) DyadBij.id
          rw [hblen] at hsnoc; rw [heq, hsnoc, hv_eq]
      · unfold eraseFixesGeOneBoxes; dsimp only
        rw [hpn_same, hmode, List.map_append, hbox_map, htr_eq]
        cases lp.gates.getD m .lP0 <;> rfl
  have hfull := hfold lp.gates.length (Nat.le_refl _)
  rw [List.take_length] at hfull
  have heq : eraseFixesGeOneBoxes (runLayeredOpNet .bf lp).1 = runLayeredOpNetErased lp := by
    unfold runLayeredOpNet runLayeredOpNetErased eraseFixesGeOneBoxes; dsimp only
    have h1 := hfull.2.2.2
    have h1m := congrArg BoxOpNetState.mode h1
    have h1b := congrArg BoxOpNetState.boxes h1
    have h1t := congrArg BoxOpNetState.trace h1
    dsimp only [eraseFixesGeOneBoxes] at h1m h1b h1t
    rw [h1m, h1b, h1t]
  have htr : (runLayeredOpNet .bf lp).1.trace = (runLayeredOpNetErased lp).trace := by
    simpa [eraseFixesGeOneBoxes] using congrArg BoxOpNetState.trace heq
  refine ⟨hop.2.2.1, fun i w hi hw => ?_, hop.2.2.2.2.1, heq, htr, hop.2.2.2.2.2⟩
  rw [hop.2.1 i hi]
  exact DyadBij.theorem_bfBridge_conj_erases_to_dOp hw (isHomeo_evalLayerGate .bf lp.gates i) (fixesGeOne_evalLayerGate .bf lp.gates i)

-- =============================================================================
-- SECTION 2: CONCRETE FIXED SMALL-STEP OPERATIONAL MACHINE (`UnitRAM`),
--            UNIT-COST GUARDS, PR #10 ANTI-VACUITY LOWER BOUNDS, & `seqProg`
-- =============================================================================

/-- Three binary stacks: `s0` (input), `s1` (output), `s2` (scratch). -/
inductive BitStkId where
  | s0 | s1 | s2
  deriving DecidableEq, Repr

/-- Two natural-number stacks: `stk` (work stack), `gstk` (emitted gate stream). -/
inductive NatStkId where
  | stk | gstk
  deriving DecidableEq, Repr

/-- Twelve fixed scalar natural-number registers (`r0..r11`). -/
inductive RegId where
  | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11
  deriving DecidableEq, Repr

/-- Fixed 20-instruction elementary unit-cost operational machine syntax (`UnitRAM`).
    Crucially, there is NO unit-cost `add`, `mul`, `pow`, or `shl` instruction:
    every step increments any register by at most `+1`, pushes at most `+1` stack/mem entry,
    and pushes at most `+1` bit! -/
inductive Instr where
  | zero     (r : RegId)
  | inc      (r : RegId)
  | dec      (r : RegId)
  | mov      (dst src : RegId)
  | sub      (dst src : RegId)
  | div2Push (bs : BitStkId) (r : RegId)
  | pushMem  (r : RegId)
  | popMem
  | load     (dst idx : RegId)
  | store    (idx src : RegId)
  | pushStk  (ns : NatStkId) (r : RegId)
  | popStk   (ns : NatStkId) (dst : RegId)
  | pushBit  (bs : BitStkId) (b : Bool)
  | ifZero   (r : RegId) (th el : List Instr)
  | ifEq     (ra rb : RegId) (th el : List Instr)
  | ifBit    (bs : BitStkId) (onEmpty onFalse onTrue : List Instr)
  | whileNz  (r : RegId) (body : List Instr)
  | whileBit (bs : BitStkId) (onFalse onTrue : List Instr)
  | whileStk (ns : NatStkId) (body : List Instr)
  | whileMem (body : List Instr)

/-- A concrete finite `UnitRAM` program is a finite list of elementary instructions. -/
abbrev Prog := List Instr

/-- Complete machine state of `UnitRAM`. -/
structure MState where
  s0   : List Bool
  s1   : List Bool
  s2   : List Bool
  stk  : List Nat
  gstk : List Nat
  mem  : List Nat
  r0   : Nat
  r1   : Nat
  r2   : Nat
  r3   : Nat
  r4   : Nat
  r5   : Nat
  r6   : Nat
  r7   : Nat
  r8   : Nat
  r9   : Nat
  r10  : Nat
  r11  : Nat
  deriving DecidableEq, Repr

/-- Execution configuration: remaining continuation bytecode `code` + machine state `st`. -/
structure Config where
  code : Prog
  st   : MState

def initState (xs : List Bool) : MState :=
  ⟨xs, [], [], [], [], [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def initConfig (p : Prog) (xs : List Bool) : Config := ⟨p, initState xs⟩

def MState.getBitStk (st : MState) : BitStkId → List Bool
  | .s0 => st.s0 | .s1 => st.s1 | .s2 => st.s2

def MState.setBitStk (st : MState) : BitStkId → List Bool → MState
  | .s0, v => { st with s0 := v }
  | .s1, v => { st with s1 := v }
  | .s2, v => { st with s2 := v }

def MState.getNatStk (st : MState) : NatStkId → List Nat
  | .stk => st.stk | .gstk => st.gstk

def MState.setNatStk (st : MState) : NatStkId → List Nat → MState
  | .stk,  v => { st with stk  := v }
  | .gstk, v => { st with gstk := v }

def MState.getReg (st : MState) : RegId → Nat
  | .r0  => st.r0  | .r1  => st.r1  | .r2  => st.r2  | .r3  => st.r3
  | .r4  => st.r4  | .r5  => st.r5  | .r6  => st.r6  | .r7  => st.r7
  | .r8  => st.r8  | .r9  => st.r9  | .r10 => st.r10 | .r11 => st.r11

def MState.setReg (st : MState) : RegId → Nat → MState
  | .r0,  v => { st with r0  := v } | .r1,  v => { st with r1  := v }
  | .r2,  v => { st with r2  := v } | .r3,  v => { st with r3  := v }
  | .r4,  v => { st with r4  := v } | .r5,  v => { st with r5  := v }
  | .r6,  v => { st with r6  := v } | .r7,  v => { st with r7  := v }
  | .r8,  v => { st with r8  := v } | .r9,  v => { st with r9  := v }
  | .r10, v => { st with r10 := v } | .r11, v => { st with r11 := v }

/-- Single deterministic small-step transition `step1 : Config → Option Config`. -/
def step1 (c : Config) : Option Config :=
  match c.code with
  | [] => none
  | .zero r :: k =>
    some ⟨k, c.st.setReg r 0⟩
  | .inc r :: k =>
    some ⟨k, c.st.setReg r (c.st.getReg r + 1)⟩
  | .dec r :: k =>
    some ⟨k, c.st.setReg r (c.st.getReg r - 1)⟩
  | .mov dst src :: k =>
    some ⟨k, c.st.setReg dst (c.st.getReg src)⟩
  | .sub dst src :: k =>
    some ⟨k, c.st.setReg dst (c.st.getReg dst - c.st.getReg src)⟩
  | .div2Push bs r :: k =>
    let v := c.st.getReg r
    let b := (v % 2 == 1)
    let st1 := c.st.setReg r (v / 2)
    some ⟨k, st1.setBitStk bs (b :: st1.getBitStk bs)⟩
  | .pushMem r :: k =>
    some ⟨k, { c.st with mem := c.st.mem ++ [c.st.getReg r] }⟩
  | .popMem :: k =>
    some ⟨k, { c.st with mem := c.st.mem.tail }⟩
  | .load dst idx :: k =>
    some ⟨k, c.st.setReg dst (c.st.mem.getD (c.st.getReg idx) 0)⟩
  | .store idx src :: k =>
    some ⟨k, { c.st with mem := c.st.mem.set (c.st.getReg idx) (c.st.getReg src) }⟩
  | .pushStk ns r :: k =>
    some ⟨k, c.st.setNatStk ns (c.st.getReg r :: c.st.getNatStk ns)⟩
  | .popStk ns dst :: k =>
    match c.st.getNatStk ns with
    | []      => some ⟨k, c.st.setReg dst 0⟩
    | v :: tl => some ⟨k, (c.st.setNatStk ns tl).setReg dst v⟩
  | .pushBit bs b :: k =>
    some ⟨k, c.st.setBitStk bs (b :: c.st.getBitStk bs)⟩
  | .ifZero r th el :: k =>
    match c.st.getReg r with
    | 0     => some ⟨th ++ k, c.st⟩
    | _ + 1 => some ⟨el ++ k, c.st⟩
  | .ifEq ra rb th el :: k =>
    if c.st.getReg ra == c.st.getReg rb then some ⟨th ++ k, c.st⟩ else some ⟨el ++ k, c.st⟩
  | .ifBit bs onEmpty onFalse onTrue :: k =>
    match c.st.getBitStk bs with
    | []          => some ⟨onEmpty ++ k, c.st⟩
    | false :: tl => some ⟨onFalse ++ k, c.st.setBitStk bs tl⟩
    | true  :: tl => some ⟨onTrue  ++ k, c.st.setBitStk bs tl⟩
  | .whileNz r body :: k =>
    match c.st.getReg r with
    | 0     => some ⟨k, c.st⟩
    | _ + 1 => some ⟨body ++ (.whileNz r body :: k), c.st⟩
  | .whileBit bs onFalse onTrue :: k =>
    match c.st.getBitStk bs with
    | []          => some ⟨k, c.st⟩
    | false :: tl => some ⟨onFalse ++ (.whileBit bs onFalse onTrue :: k), c.st.setBitStk bs tl⟩
    | true  :: tl => some ⟨onTrue  ++ (.whileBit bs onFalse onTrue :: k), c.st.setBitStk bs tl⟩
  | .whileStk ns body :: k =>
    match c.st.getNatStk ns with
    | []     => some ⟨k, c.st⟩
    | _ :: _ => some ⟨body ++ (.whileStk ns body :: k), c.st⟩
  | .whileMem body :: k =>
    match c.st.mem with
    | []     => some ⟨k, c.st⟩
    | _ :: _ => some ⟨body ++ (.whileMem body :: k), c.st⟩

/-- Inductive exact small-step operational execution relation `Steps c1 t c2`. -/
inductive Steps : Config → Nat → Config → Prop where
  | refl (c : Config) : Steps c 0 c
  | step {c1 c2 c3 : Config} {t : Nat} : step1 c1 = some c2 → Steps c2 t c3 → Steps c1 (t + 1) c3

/-- Unary fuel-bounded evaluator (for proofs). -/
def runSteps : Nat → Config → Config
  | 0, c => c
  | n + 1, c =>
    match step1 c with
    | none    => c
    | some c' => runSteps n c'

/-- Binary-tree fuel-bounded evaluator (`2^e` max steps, recursion depth `e`, returns `(cfg, stepsUsed)`).
    Enables executing tens of thousands of small steps inside Lean's kernel via `by decide +kernel`! -/
def runPow2 : Nat → Config → Config × Nat
  | 0, c =>
    match step1 c with
    | none    => (c, 0)
    | some c' => (c', 1)
  | e + 1, c =>
    match c.code with
    | []     => (c, 0)
    | _ :: _ =>
      let r1 := runPow2 e c
      match r1.1.code with
      | []     => r1
      | _ :: _ =>
        let r2 := runPow2 e r1.1
        (r2.1, Nat.add r1.2 r2.2)

theorem steps_trans {c1 c2 c3 : Config} {t1 t2 : Nat}
    (h1 : Steps c1 t1 c2) (h2 : Steps c2 t2 c3) : Steps c1 (t1 + t2) c3 := by
  induction h1 with
  | refl _ => simpa using h2
  | @step a b _ m hs _ ih =>
    have h := Steps.step hs (ih h2)
    have hadd : m + t2 + 1 = m + 1 + t2 := by omega
    rwa [hadd] at h

theorem steps_one {c1 c2 : Config} (h : step1 c1 = some c2) : Steps c1 1 c2 :=
  Steps.step h (Steps.refl c2)

theorem steps_det {c1 c2 c3 : Config} {t : Nat}
    (h1 : Steps c1 t c2) (h2 : Steps c1 t c3) : c2 = c3 := by
  induction h1 generalizing c3 with
  | refl _ => cases h2; rfl
  | @step a b _ m hs _ ih =>
    cases h2 with
    | step hs' hr' =>
      rw [hs] at hs'; injection hs' with heq; subst heq; exact ih hr'

theorem steps_of_halted {st : MState} {t : Nat} {c' : Config}
    (h : Steps ⟨[], st⟩ t c') : t = 0 ∧ c' = ⟨[], st⟩ := by
  cases h with
  | refl _ => exact ⟨rfl, rfl⟩
  | step hs _ => simp [step1] at hs

theorem steps_det_halted {c : Config} {t1 t2 : Nat} {s1 s2 : MState}
    (h1 : Steps c t1 ⟨[], s1⟩) (h2 : Steps c t2 ⟨[], s2⟩) : t1 = t2 ∧ s1 = s2 := by
  generalize hc : (⟨[], s1⟩ : Config) = cend at h1
  induction h1 generalizing t2 s1 with
  | refl _ =>
    subst hc
    rcases steps_of_halted h2 with ⟨ht, hce⟩
    injection hce with _ hs; exact ⟨ht.symm, hs.symm⟩
  | @step a b _ m hs _ ih =>
    subst hc
    cases h2 with
    | refl => simp [step1] at hs
    | step hs' hr' =>
      rw [hs] at hs'; injection hs' with heq; subst heq
      rcases ih hr' rfl with ⟨ht, hst⟩; exact ⟨by omega, hst⟩

theorem runSteps_of_steps {c1 c2 : Config} {t : Nat} (h : Steps c1 t c2) : runSteps t c1 = c2 := by
  induction h with
  | refl _ => rfl
  | @step a b _ m hs _ ih => simp [runSteps, hs, ih]

theorem runPow2_sound (e : Nat) : ∀ (c : Config), Steps c (runPow2 e c).2 (runPow2 e c).1 := by
  induction e with
  | zero =>
    intro c; unfold runPow2
    cases hs : step1 c with
    | none    => exact Steps.refl c
    | some c' => exact steps_one hs
  | succ m ih =>
    intro c; unfold runPow2
    cases hc : c.code with
    | nil => exact Steps.refl c
    | cons _ _ =>
      dsimp only
      have h1 := ih c
      cases h1c : (runPow2 m c).1.code with
      | nil => exact h1
      | cons _ _ =>
        have h2 := ih (runPow2 m c).1
        exact steps_trans h1 h2

/-- Frame independence: appending a continuation suffix `k` commutes with `step1`. -/
theorem step1_frame {p p' : Prog} {st st' : MState} (k : Prog)
    (h : step1 ⟨p, st⟩ = some ⟨p', st'⟩) : step1 ⟨p ++ k, st⟩ = some ⟨p' ++ k, st'⟩ := by
  cases p with
  | nil => simp [step1] at h
  | cons ins rest =>
    cases ins with
    | zero r | inc r | dec r | mov r _ | sub r _ | div2Push _ r | pushMem r | popMem | load r _ | store _ r | pushStk _ r | pushBit _ _ =>
      simp only [List.cons_append, step1, Option.some.injEq, Config.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | popStk ns dst =>
      simp only [List.cons_append, step1] at h ⊢
      cases hns : st.getNatStk ns <;> simp only [hns, Option.some.injEq, Config.mk.injEq] at h ⊢ <;>
        rcases h with ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    | ifZero r th el =>
      simp only [List.cons_append, step1] at h ⊢
      cases hreg : st.getReg r <;> simp only [hreg, Option.some.injEq, Config.mk.injEq] at h ⊢ <;>
        rcases h with ⟨rfl, rfl⟩ <;> simp [List.append_assoc]
    | ifEq ra rb th el =>
      simp only [List.cons_append, step1] at h ⊢
      cases heq : (st.getReg ra == st.getReg rb) <;>
        simp only [heq, Bool.false_eq_true, ite_true, ite_false, Option.some.injEq, Config.mk.injEq] at h ⊢ <;>
        rcases h with ⟨rfl, rfl⟩ <;> simp [List.append_assoc]
    | ifBit bs onE onF onT =>
      simp only [List.cons_append, step1] at h ⊢
      cases hbs : st.getBitStk bs with
      | nil =>
        simp only [hbs, Option.some.injEq, Config.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl⟩; simp [List.append_assoc]
      | cons b tl =>
        cases b <;> simp only [hbs, Option.some.injEq, Config.mk.injEq] at h ⊢ <;>
          rcases h with ⟨rfl, rfl⟩ <;> simp [List.append_assoc]
    | whileNz r body =>
      simp only [List.cons_append, step1] at h ⊢
      cases hreg : st.getReg r <;> simp only [hreg, Option.some.injEq, Config.mk.injEq] at h ⊢ <;>
        rcases h with ⟨rfl, rfl⟩ <;> simp [List.append_assoc]
    | whileBit bs onF onT =>
      simp only [List.cons_append, step1] at h ⊢
      cases hbs : st.getBitStk bs with
      | nil =>
        simp only [hbs, Option.some.injEq, Config.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      | cons b tl =>
        cases b <;> simp only [hbs, Option.some.injEq, Config.mk.injEq] at h ⊢ <;>
          rcases h with ⟨rfl, rfl⟩ <;> simp [List.append_assoc]
    | whileStk ns body =>
      simp only [List.cons_append, step1] at h ⊢
      cases hns : st.getNatStk ns <;> simp only [hns, Option.some.injEq, Config.mk.injEq] at h ⊢ <;>
        rcases h with ⟨rfl, rfl⟩ <;> simp [List.append_assoc]
    | whileMem body =>
      simp only [List.cons_append, step1] at h ⊢
      cases hm : st.mem <;> simp only [hm, Option.some.injEq, Config.mk.injEq] at h ⊢ <;>
        rcases h with ⟨rfl, rfl⟩ <;> simp [List.append_assoc]

theorem steps_frame {p p' : Prog} {st st' : MState} {t : Nat} (k : Prog)
    (h : Steps ⟨p, st⟩ t ⟨p', st'⟩) : Steps ⟨p ++ k, st⟩ t ⟨p' ++ k, st'⟩ := by
  generalize hc1 : (⟨p, st⟩ : Config) = c1 at h
  generalize hc2 : (⟨p', st'⟩ : Config) = c2 at h
  induction h generalizing p st p' st' with
  | refl _ =>
    subst hc1; injection hc2 with hp hst; subst hp; subst hst; exact Steps.refl _
  | @step a b c m hs _ ih =>
    subst hc1; subst hc2
    cases b with
    | mk pb stb =>
      exact Steps.step (step1_frame k hs) (ih rfl rfl)

theorem steps_append {p1 p2 : Prog} {s0 s1 s2 : MState} {t1 t2 : Nat}
    (h1 : Steps ⟨p1, s0⟩ t1 ⟨[], s1⟩) (h2 : Steps ⟨p2, s1⟩ t2 ⟨[], s2⟩) :
    Steps ⟨p1 ++ p2, s0⟩ (t1 + t2) ⟨[], s2⟩ := by
  have h1' := steps_frame p2 h1
  simp only [List.nil_append] at h1'
  exact steps_trans h1' h2

-- -----------------------------------------------------------------------------
-- Unit-Cost Sanity Guards (Proving NO Unit-Cost Mul / Add / Pow / Shift Cheats!)
-- -----------------------------------------------------------------------------

def listMaxNat : List Nat → Nat
  | []      => 0
  | x :: xs => max x (listMaxNat xs)

theorem listMaxNat_append (xs ys : List Nat) :
    listMaxNat (xs ++ ys) = max (listMaxNat xs) (listMaxNat ys) := by
  induction xs with
  | nil => simp [listMaxNat]
  | cons x tl ih => simp [listMaxNat, ih, Nat.max_assoc]

theorem listMaxNat_tail_le (xs : List Nat) : listMaxNat xs.tail ≤ listMaxNat xs := by
  cases xs with
  | nil => exact Nat.le_refl 0
  | cons x tl => exact Nat.le_max_right x (listMaxNat tl)

theorem listMaxNat_getD_le (xs : List Nat) (i : Nat) : xs.getD i 0 ≤ listMaxNat xs := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl 0
  | cons x tl ih =>
    cases i with
    | zero => exact Nat.le_max_left x (listMaxNat tl)
    | succ r => exact Nat.le_trans (ih r) (Nat.le_max_right x (listMaxNat tl))

theorem listMaxNat_set_le (xs : List Nat) (i v : Nat) :
    listMaxNat (xs.set i v) ≤ max v (listMaxNat xs) := by
  induction xs generalizing i with
  | nil => simp [listMaxNat]
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, listMaxNat]
      have h1 : v ≤ max v (max x (listMaxNat tl)) := Nat.le_max_left _ _
      have h2 : listMaxNat tl ≤ max v (max x (listMaxNat tl)) :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      exact Nat.max_le.mpr ⟨h1, h2⟩
    | succ r =>
      simp only [List.set_cons_succ, listMaxNat]
      have hih := ih r
      omega

def MState.regsList (st : MState) : List Nat :=
  [st.r0, st.r1, st.r2, st.r3, st.r4, st.r5, st.r6, st.r7, st.r8, st.r9, st.r10, st.r11]

def MState.maxReg (st : MState) : Nat := listMaxNat st.regsList

def MState.maxVal (st : MState) : Nat :=
  max st.maxReg (max (listMaxNat st.mem) (max (listMaxNat st.stk) (listMaxNat st.gstk)))

def MState.totalNatCells (st : MState) : Nat :=
  st.mem.length + st.stk.length + st.gstk.length

def MState.totalBits (st : MState) : Nat :=
  st.s0.length + st.s1.length + st.s2.length

private theorem listMaxNat_le_of_mem {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ listMaxNat xs := by
  induction xs with
  | nil => simp at h
  | cons y tl ih =>
    simp only [listMaxNat]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private theorem listMaxNat_le_iff {xs : List Nat} {m : Nat} :
    listMaxNat xs ≤ m ↔ ∀ x ∈ xs, x ≤ m := by
  induction xs with
  | nil => simp [listMaxNat]
  | cons y tl ih =>
    simp only [listMaxNat, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun h => ⟨Nat.le_trans (Nat.le_max_left _ _) h, ih.mp (Nat.le_trans (Nat.le_max_right _ _) h)⟩,
           fun ⟨hy, htl⟩ => Nat.max_le.mpr ⟨hy, ih.mpr htl⟩⟩

theorem getReg_le_maxReg (st : MState) (r : RegId) : st.getReg r ≤ st.maxReg := by
  apply listMaxNat_le_of_mem
  cases r <;> simp [MState.getReg, MState.regsList]

theorem getReg_le_maxVal (st : MState) (r : RegId) : st.getReg r ≤ st.maxVal :=
  Nat.le_trans (getReg_le_maxReg st r) (Nat.le_max_left _ _)

theorem setReg_maxReg_le (st : MState) (r : RegId) (v : Nat) :
    (st.setReg r v).maxReg ≤ max v st.maxReg := by
  apply listMaxNat_le_iff.mpr
  intro x hx
  have hmem : x = v ∨ x ∈ st.regsList := by
    cases r <;> simp only [MState.setReg, MState.regsList, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr (by simp)
  rcases hmem with rfl | hst
  · exact Nat.le_max_left _ _
  · exact Nat.le_trans (listMaxNat_le_of_mem hst) (Nat.le_max_right _ _)

theorem setReg_maxVal_le (st : MState) (r : RegId) (v : Nat) :
    (st.setReg r v).maxVal ≤ max v st.maxVal := by
  have h1 := setReg_maxReg_le st r v
  have h2 : (st.setReg r v).mem = st.mem := by cases r <;> rfl
  have h3 : (st.setReg r v).stk = st.stk := by cases r <;> rfl
  have h4 : (st.setReg r v).gstk = st.gstk := by cases r <;> rfl
  unfold MState.maxVal; rw [h2, h3, h4]; omega

theorem setBitStk_maxVal (st : MState) (bs : BitStkId) (v : List Bool) :
    (st.setBitStk bs v).maxVal = st.maxVal := by cases bs <;> rfl

theorem setReg_totalNatCells (st : MState) (r : RegId) (v : Nat) :
    (st.setReg r v).totalNatCells = st.totalNatCells := by cases r <;> rfl

theorem setReg_totalBits (st : MState) (r : RegId) (v : Nat) :
    (st.setReg r v).totalBits = st.totalBits := by cases r <;> rfl

theorem setBitStk_totalNatCells (st : MState) (bs : BitStkId) (v : List Bool) :
    (st.setBitStk bs v).totalNatCells = st.totalNatCells := by cases bs <;> rfl

theorem setNatStk_totalBits (st : MState) (ns : NatStkId) (v : List Nat) :
    (st.setNatStk ns v).totalBits = st.totalBits := by cases ns <;> rfl

theorem setBitStk_cons_totalBits (st : MState) (bs : BitStkId) (b : Bool) :
    (st.setBitStk bs (b :: st.getBitStk bs)).totalBits = st.totalBits + 1 := by
  cases bs <;> simp [MState.setBitStk, MState.getBitStk, MState.totalBits] <;> omega

theorem step1_unit_cost {c1 c2 : Config} (h : step1 c1 = some c2) :
    c2.st.maxVal ≤ c1.st.maxVal + 1 ∧
    c2.st.totalNatCells ≤ c1.st.totalNatCells + 1 ∧
    c2.st.totalBits ≤ c1.st.totalBits + 1 := by
  cases hc1 : c1 with | mk code st =>
  cases hc2 : c2 with | mk code' st' =>
  subst hc1; subst hc2; dsimp only
  cases code with
  | nil => simp [step1] at h
  | cons ins rest =>
    cases ins with
    | zero r =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hm := setReg_maxVal_le st r 0
      rw [setReg_totalNatCells, setReg_totalBits]
      exact ⟨by omega, Nat.le_succ _, Nat.le_succ _⟩
    | inc r =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hr := getReg_le_maxVal st r
      have hm := setReg_maxVal_le st r (st.getReg r + 1)
      rw [setReg_totalNatCells, setReg_totalBits]
      exact ⟨by omega, Nat.le_succ _, Nat.le_succ _⟩
    | dec r =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hr := getReg_le_maxVal st r
      have hm := setReg_maxVal_le st r (st.getReg r - 1)
      rw [setReg_totalNatCells, setReg_totalBits]
      exact ⟨by omega, Nat.le_succ _, Nat.le_succ _⟩
    | mov dst src =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hr := getReg_le_maxVal st src
      have hm := setReg_maxVal_le st dst (st.getReg src)
      rw [setReg_totalNatCells, setReg_totalBits]
      exact ⟨by omega, Nat.le_succ _, Nat.le_succ _⟩
    | sub dst src =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hr := getReg_le_maxVal st dst
      have hm := setReg_maxVal_le st dst (st.getReg dst - st.getReg src)
      rw [setReg_totalNatCells, setReg_totalBits]
      exact ⟨by omega, Nat.le_succ _, Nat.le_succ _⟩
    | div2Push bs r =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hr := getReg_le_maxVal st r
      have hdiv : st.getReg r / 2 ≤ st.getReg r := Nat.div_le_self _ _
      have hm := setReg_maxVal_le st r (st.getReg r / 2)
      rw [setBitStk_maxVal, setBitStk_totalNatCells, setReg_totalNatCells,
          setBitStk_cons_totalBits, setReg_totalBits]
      exact ⟨by omega, Nat.le_succ _, Nat.le_refl _⟩
    | pushMem r =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hr := getReg_le_maxVal st r
      have hmr : ({ st with mem := st.mem ++ [st.getReg r] } : MState).maxReg = st.maxReg := rfl
      refine ⟨?_, ?_, Nat.le_succ _⟩
      · unfold MState.maxVal at hr ⊢; dsimp only at hr ⊢
        rw [hmr, listMaxNat_append]; simp only [listMaxNat]; omega
      · simp [MState.totalNatCells]; omega
    | popMem =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have htm := listMaxNat_tail_le st.mem
      have hmr : ({ st with mem := st.mem.tail } : MState).maxReg = st.maxReg := rfl
      refine ⟨?_, ?_, Nat.le_succ _⟩
      · unfold MState.maxVal; dsimp only; rw [hmr]; omega
      · simp only [MState.totalNatCells, List.length_tail]; omega
    | load dst idx =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hget : st.mem.getD (st.getReg idx) 0 ≤ listMaxNat st.mem := listMaxNat_getD_le st.mem _
      have hm := setReg_maxVal_le st dst (st.mem.getD (st.getReg idx) 0)
      rw [setReg_totalNatCells, setReg_totalBits]
      refine ⟨?_, Nat.le_succ _, Nat.le_succ _⟩
      unfold MState.maxVal at hm ⊢; omega
    | store idx src =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hr := getReg_le_maxVal st src
      have hset := listMaxNat_set_le st.mem (st.getReg idx) (st.getReg src)
      have hmr : ({ st with mem := st.mem.set (st.getReg idx) (st.getReg src) } : MState).maxReg = st.maxReg := rfl
      refine ⟨?_, ?_, Nat.le_succ _⟩
      · unfold MState.maxVal at hr ⊢; dsimp only at hr ⊢; rw [hmr]; omega
      · simp [MState.totalNatCells]
    | pushStk ns r =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      have hr := getReg_le_maxVal st r
      rw [setNatStk_totalBits]
      cases ns with
      | stk =>
        have hmr : ({ st with stk := st.getReg r :: st.stk } : MState).maxReg = st.maxReg := rfl
        refine ⟨?_, ?_, Nat.le_succ _⟩
        · unfold MState.maxVal at hr ⊢; dsimp only [MState.setNatStk, MState.getNatStk] at hr ⊢
          rw [hmr]; simp only [listMaxNat]; omega
        · simp [MState.setNatStk, MState.getNatStk, MState.totalNatCells]; omega
      | gstk =>
        have hmr : ({ st with gstk := st.getReg r :: st.gstk } : MState).maxReg = st.maxReg := rfl
        refine ⟨?_, ?_, Nat.le_succ _⟩
        · unfold MState.maxVal at hr ⊢; dsimp only [MState.setNatStk, MState.getNatStk] at hr ⊢
          rw [hmr]; simp only [listMaxNat]; omega
        · simp [MState.setNatStk, MState.getNatStk, MState.totalNatCells]; omega
    | popStk ns dst =>
      simp only [step1] at h
      cases hns : st.getNatStk ns with
      | nil =>
        rw [hns] at h; simp only [Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        have hm := setReg_maxVal_le st dst 0
        rw [setReg_totalNatCells, setReg_totalBits]
        exact ⟨by omega, Nat.le_succ _, Nat.le_succ _⟩
      | cons v tl =>
        rw [hns] at h; simp only [Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        have hv_le : v ≤ st.maxVal := by
          cases ns <;> simp only [MState.getNatStk] at hns <;> unfold MState.maxVal <;>
            rw [hns] <;> simp only [listMaxNat] <;> omega
        have hmr : (st.setNatStk ns tl).maxReg = st.maxReg := by cases ns <;> rfl
        have htl_mv : (st.setNatStk ns tl).maxVal ≤ st.maxVal := by
          cases ns <;> simp only [MState.getNatStk] at hns <;>
            unfold MState.maxVal <;> rw [hmr] <;> dsimp only [MState.setNatStk] <;>
            rw [hns] <;> simp only [listMaxNat] <;> omega
        have hm := setReg_maxVal_le (st.setNatStk ns tl) dst v
        rw [setReg_totalNatCells, setReg_totalBits, setNatStk_totalBits]
        refine ⟨by omega, ?_, Nat.le_succ _⟩
        cases ns <;> simp only [MState.getNatStk] at hns <;>
          simp only [MState.setNatStk, MState.totalNatCells, hns, List.length_cons] <;> omega
    | pushBit bs b =>
      simp only [step1, Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      rw [setBitStk_maxVal, setBitStk_totalNatCells, setBitStk_cons_totalBits]
      exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_refl _⟩
    | ifZero r th el =>
      simp only [step1] at h
      cases hr : st.getReg r <;> simp only [hr, Option.some.injEq, Config.mk.injEq] at h <;>
        rcases h with ⟨_, rfl⟩ <;> exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
    | ifEq ra rb th el =>
      simp only [step1] at h
      cases heq : (st.getReg ra == st.getReg rb) <;>
        simp only [heq, Bool.false_eq_true, ite_true, ite_false, Option.some.injEq, Config.mk.injEq] at h <;>
        rcases h with ⟨_, rfl⟩ <;> exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
    | ifBit bs onE onF onT =>
      simp only [step1] at h
      cases hbs : st.getBitStk bs with
      | nil =>
        rw [hbs] at h; simp only [Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
      | cons b tl =>
        cases b <;> rw [hbs] at h <;> simp only [Option.some.injEq, Config.mk.injEq] at h <;>
          rcases h with ⟨_, rfl⟩ <;> rw [setBitStk_maxVal, setBitStk_totalNatCells] <;>
          refine ⟨Nat.le_succ _, Nat.le_succ _, ?_⟩ <;>
          (cases bs <;> unfold MState.getBitStk at hbs <;>
            simp [MState.setBitStk, MState.totalBits, hbs] <;> omega)
    | whileNz r body =>
      simp only [step1] at h
      cases hr : st.getReg r <;> simp only [hr, Option.some.injEq, Config.mk.injEq] at h <;>
        rcases h with ⟨_, rfl⟩ <;> exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
    | whileBit bs onF onT =>
      simp only [step1] at h
      cases hbs : st.getBitStk bs with
      | nil =>
        rw [hbs] at h; simp only [Option.some.injEq, Config.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
      | cons b tl =>
        cases b <;> rw [hbs] at h <;> simp only [Option.some.injEq, Config.mk.injEq] at h <;>
          rcases h with ⟨_, rfl⟩ <;> rw [setBitStk_maxVal, setBitStk_totalNatCells] <;>
          refine ⟨Nat.le_succ _, Nat.le_succ _, ?_⟩ <;>
          (cases bs <;> unfold MState.getBitStk at hbs <;>
            simp [MState.setBitStk, MState.totalBits, hbs] <;> omega)
    | whileStk ns body =>
      simp only [step1] at h
      cases hns : st.getNatStk ns <;> simp only [hns, Option.some.injEq, Config.mk.injEq] at h <;>
        rcases h with ⟨_, rfl⟩ <;> exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
    | whileMem body =>
      simp only [step1] at h
      cases hm : st.mem <;> simp only [hm, Option.some.injEq, Config.mk.injEq] at h <;>
        rcases h with ⟨_, rfl⟩ <;> exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩

/-- **Unit-Cost Guard Theorem**: Over ANY `t` small steps from `initConfig p xs`:
    1. Every register, memory cell, and stack value is `≤ t` (NO unit-cost mul/exp cheat!),
    2. Total memory + stack cells `≤ t`,
    3. Total bits across `s0, s1, s2` is `≤ |xs| + t`! -/
theorem theorem_unit_cost_guards {p : Prog} {xs : List Bool} {t : Nat} {cf : Config}
    (h : Steps (initConfig p xs) t cf) :
    cf.st.maxVal ≤ t ∧ cf.st.totalNatCells ≤ t ∧ cf.st.totalBits ≤ xs.length + t := by
  have hgen : ∀ {c1 c2 : Config} {n : Nat}, Steps c1 n c2 →
      c2.st.maxVal ≤ c1.st.maxVal + n ∧
      c2.st.totalNatCells ≤ c1.st.totalNatCells + n ∧
      c2.st.totalBits ≤ c1.st.totalBits + n := by
    intro c1 c2 n hr
    induction hr with
    | refl _ => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | @step a b c m hs _ ih =>
      have h1 := step1_unit_cost hs; exact ⟨by omega, by omega, by omega⟩
  have hg := hgen h
  have h0_mv : (initConfig p xs).st.maxVal = 0 := rfl
  have h0_nc : (initConfig p xs).st.totalNatCells = 0 := rfl
  have h0_tb : (initConfig p xs).st.totalBits = xs.length := by simp [initConfig, initState, MState.totalBits]
  exact ⟨by omega, by omega, by omega⟩

-- -----------------------------------------------------------------------------
-- Operational Decision, Transduction, `TQBF_in_P_Op`, and `NB_DetPolyRAM_Op`
-- -----------------------------------------------------------------------------

/-- Output bit extraction from `s1` (`headD false`: `[true, ...]` = `true`, otherwise `false`). -/
def readBoolOut (st : MState) : Bool := st.s1.headD false

/-- `p` halts on `xs` in exact `t` small steps and outputs Boolean `b`. -/
def HaltsWithBool (p : Prog) (xs : List Bool) (t : Nat) (b : Bool) : Prop :=
  ∃ sf : MState, Steps (initConfig p xs) t ⟨[], sf⟩ ∧ readBoolOut sf = b

/-- `p` halts on `xs` in exact `t` small steps and outputs bitstring `ys` on `s1`. -/
def Transduces (p : Prog) (xs : List Bool) (t : Nat) (ys : List Bool) : Prop :=
  ∃ sf : MState, Steps (initConfig p xs) t ⟨[], sf⟩ ∧ sf.s1 = ys

/-- Operational polynomial-time decision of `L : List Bool → Bool` in `UnitRAM`. -/
def DecidesInPolyTime (L : List Bool → Bool) : Prop :=
  ∃ (p : Prog) (C d : Nat),
    ∀ xs : List Bool, ∃ t : Nat, t ≤ C * (xs.length + 1) ^ d ∧ HaltsWithBool p xs t (L xs)

/-- Operational polynomial-time transduction `F : List Bool → List Bool` in `UnitRAM`. -/
def ComputesInPolyTime (F : List Bool → List Bool) : Prop :=
  ∃ (p : Prog) (C d : Nat),
    ∀ xs : List Bool, ∃ t : Nat, t ≤ C * (xs.length + 1) ^ d ∧ Transduces p xs t (F xs)

/-- Concrete `TQBF` decision language on `encodeQBF φ`. -/
def TQBF_in_P_Op : Prop :=
  ∃ (p : Prog) (C d : Nat),
    ∀ φ : QBF, ∃ t : Nat,
      t ≤ C * ((encodeQBF φ).length + 1) ^ d ∧ HaltsWithBool p (encodeQBF φ) t (evalQBF φ)

/-- **Pure Operational Polynomial-Time `NB` Decider (`NB_DetPolyRAM_Op`)** — ZERO `time` field!
    A fixed `UnitRAM` bytecode program `p` running in `t ≤ C * (|encodeNBInput T u| + 1)^d`
    concrete small steps decides `Dyad.leb (w.fwd 1) 1` on EVERY `(T, u)` satisfying the pure
    semantic halting relation `NBHaltsWithTestWire T u w`. -/
def NB_DetPolyRAM_Op : Prop :=
  ∃ (p : Prog) (C d : Nat),
    ∀ (T : ClosedTerm) (u : Nat) (w : DyadBij),
      NBHaltsWithTestWire T u w →
      ∃ t : Nat, t ≤ C * ((encodeNBInput T u).length + 1) ^ d ∧
        HaltsWithBool p (encodeNBInput T u) t (Dyad.leb (w.fwd Dyad.one) Dyad.one)

-- -----------------------------------------------------------------------------
-- PR #10 Anti-Vacuity Lower Bounds (Prefix Blindness, NO 0-Step, NO Constant-Step!)
-- -----------------------------------------------------------------------------

/-- Two states agree on EVERYTHING except `s0`, and their `s0` stacks share a length-`k` prefix. -/
def AgreeUpToPrefix (k : Nat) (a b : MState) : Prop :=
  a.s0.take k = b.s0.take k ∧
  a.s1 = b.s1 ∧ a.s2 = b.s2 ∧ a.stk = b.stk ∧ a.gstk = b.gstk ∧ a.mem = b.mem ∧
  a.r0 = b.r0 ∧ a.r1 = b.r1 ∧ a.r2 = b.r2 ∧ a.r3 = b.r3 ∧ a.r4 = b.r4 ∧ a.r5 = b.r5 ∧
  a.r6 = b.r6 ∧ a.r7 = b.r7 ∧ a.r8 = b.r8 ∧ a.r9 = b.r9 ∧ a.r10 = b.r10 ∧ a.r11 = b.r11

theorem agreeUpToPrefix_mono {k1 k2 : Nat} {a b : MState} (hle : k1 ≤ k2)
    (h : AgreeUpToPrefix k2 a b) : AgreeUpToPrefix k1 a b := by
  refine ⟨?_, h.2⟩
  have ht := congrArg (List.take k1) h.1
  rwa [List.take_take, List.take_take, Nat.min_eq_left hle] at ht

private theorem agreeUpToPrefix_getReg {k : Nat} {a b : MState} (h : AgreeUpToPrefix k a b) (r : RegId) :
    a.getReg r = b.getReg r := by
  rcases h with ⟨_, _, _, _, _, _, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  cases r <;> simp [MState.getReg, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem agreeUpToPrefix_setReg {k : Nat} {a b : MState} (h : AgreeUpToPrefix k a b) (r : RegId) (v : Nat) :
    AgreeUpToPrefix k (a.setReg r v) (b.setReg r v) := by
  rcases h with ⟨hs0, hs1, hs2, hst, hgs, hm, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  cases r <;> refine ⟨hs0, hs1, hs2, hst, hgs, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first | assumption | rfl)

private theorem agreeUpToPrefix_pushS0 {k : Nat} {a b : MState} (h : AgreeUpToPrefix k a b) (bit : Bool) :
    AgreeUpToPrefix k { a with s0 := bit :: a.s0 } { b with s0 := bit :: b.s0 } := by
  rcases h with ⟨hs0, hrest⟩
  refine ⟨?_, hrest⟩
  cases k with
  | zero => rfl
  | succ m =>
    have h1 := congrArg (List.take m) hs0
    rw [List.take_take, List.take_take, Nat.min_eq_left (Nat.le_succ m)] at h1
    simp [List.take_succ_cons, h1]

theorem step1_prefix_blind {k : Nat} {p : Prog} {a b : MState} {c1' : Config}
    (hagr : AgreeUpToPrefix (k + 1) a b) (hs1 : step1 ⟨p, a⟩ = some c1') :
    ∃ st2', step1 ⟨p, b⟩ = some ⟨c1'.code, st2'⟩ ∧ AgreeUpToPrefix k c1'.st st2' := by
  have hagr_k := agreeUpToPrefix_mono (Nat.le_succ k) hagr
  have hget : ∀ r, a.getReg r = b.getReg r := agreeUpToPrefix_getReg hagr
  rcases hagr with ⟨hs0, hs1e, hs2e, hstke, hgstke, hmeme, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11⟩
  cases p with
  | nil => simp [step1] at hs1
  | cons ins rest =>
    cases ins with
    | zero r =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      exact ⟨b.setReg r 0, rfl, agreeUpToPrefix_setReg hagr_k r 0⟩
    | inc r =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      refine ⟨b.setReg r (b.getReg r + 1), rfl, ?_⟩
      rw [← hget r]; exact agreeUpToPrefix_setReg hagr_k r _
    | dec r =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      refine ⟨b.setReg r (b.getReg r - 1), rfl, ?_⟩
      rw [← hget r]; exact agreeUpToPrefix_setReg hagr_k r _
    | mov dst src =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      refine ⟨b.setReg dst (b.getReg src), rfl, ?_⟩
      rw [← hget src]; exact agreeUpToPrefix_setReg hagr_k dst _
    | sub dst src =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      refine ⟨b.setReg dst (b.getReg dst - b.getReg src), rfl, ?_⟩
      rw [← hget dst, ← hget src]; exact agreeUpToPrefix_setReg hagr_k dst _
    | div2Push bs r =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      refine ⟨_, rfl, ?_⟩
      dsimp only; rw [← hget r]
      have hsr := agreeUpToPrefix_setReg hagr_k r (a.getReg r / 2)
      cases bs with
      | s0 => exact agreeUpToPrefix_pushS0 hsr _
      | s1 => rcases hsr with ⟨h0, h1, hrest⟩; exact ⟨h0, congrArg (List.cons _) h1, hrest⟩
      | s2 => rcases hsr with ⟨h0, h1, h2, hrest⟩; exact ⟨h0, h1, congrArg (List.cons _) h2, hrest⟩
    | pushMem r =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      refine ⟨_, rfl, ?_⟩
      rcases hagr_k with ⟨h0, h1, h2, h3, h4, h5, hrest⟩
      exact ⟨h0, h1, h2, h3, h4, by rw [h5, hget r], hrest⟩
    | popMem =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      refine ⟨_, rfl, ?_⟩
      rcases hagr_k with ⟨h0, h1, h2, h3, h4, h5, hrest⟩
      exact ⟨h0, h1, h2, h3, h4, by rw [h5], hrest⟩
    | load dst idx =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      refine ⟨_, rfl, ?_⟩
      rw [← hget idx, ← hmeme]; exact agreeUpToPrefix_setReg hagr_k dst _
    | store idx src =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      refine ⟨_, rfl, ?_⟩
      rcases hagr_k with ⟨h0, h1, h2, h3, h4, h5, hrest⟩
      exact ⟨h0, h1, h2, h3, h4, by rw [h5, hget idx, hget src], hrest⟩
    | pushStk ns r =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      refine ⟨_, rfl, ?_⟩
      rcases hagr_k with ⟨h0, h1, h2, h3, h4, h5, hrest⟩
      cases ns with
      | stk  => exact ⟨h0, h1, h2, by simp [MState.setNatStk, MState.getNatStk, h3, hget r], h4, h5, hrest⟩
      | gstk => exact ⟨h0, h1, h2, h3, by simp [MState.setNatStk, MState.getNatStk, h4, hget r], h5, hrest⟩
    | popStk ns dst =>
      have hns_eq : a.getNatStk ns = b.getNatStk ns := by cases ns <;> assumption
      simp only [step1] at hs1 ⊢; rw [← hns_eq]
      cases hns : a.getNatStk ns with
      | nil =>
        rw [hns] at hs1; simp only [Option.some.injEq] at hs1; subst hs1
        exact ⟨b.setReg dst 0, rfl, agreeUpToPrefix_setReg hagr_k dst 0⟩
      | cons v tl =>
        rw [hns] at hs1; simp only [Option.some.injEq] at hs1; subst hs1
        have htl : AgreeUpToPrefix k (a.setNatStk ns tl) (b.setNatStk ns tl) := by
          rcases hagr_k with ⟨h0, h1, h2, h3, h4, h5, hrest⟩
          cases ns with
          | stk  => exact ⟨h0, h1, h2, rfl, h4, h5, hrest⟩
          | gstk => exact ⟨h0, h1, h2, h3, rfl, h5, hrest⟩
        exact ⟨_, rfl, agreeUpToPrefix_setReg htl dst v⟩
    | pushBit bs bit =>
      simp only [step1, Option.some.injEq] at hs1; subst hs1
      refine ⟨_, rfl, ?_⟩
      cases bs with
      | s0 => exact agreeUpToPrefix_pushS0 hagr_k bit
      | s1 => rcases hagr_k with ⟨h0, h1, hrest⟩; exact ⟨h0, congrArg (List.cons bit) h1, hrest⟩
      | s2 => rcases hagr_k with ⟨h0, h1, h2, hrest⟩; exact ⟨h0, h1, congrArg (List.cons bit) h2, hrest⟩
    | ifZero r th el =>
      simp only [step1] at hs1 ⊢; rw [← hget r]
      cases hval : a.getReg r <;> rw [hval] at hs1 <;> simp only [Option.some.injEq] at hs1 <;> subst hs1 <;>
        exact ⟨b, rfl, hagr_k⟩
    | ifEq ra rb th el =>
      simp only [step1] at hs1 ⊢; rw [← hget ra, ← hget rb]
      cases heq : (a.getReg ra == a.getReg rb) <;>
        simp only [heq, Bool.false_eq_true, ite_true, ite_false, Option.some.injEq] at hs1 ⊢ <;> subst hs1 <;>
        exact ⟨b, rfl, hagr_k⟩
    | ifBit bs onE onF onT =>
      cases bs with
      | s0 =>
        simp only [step1, MState.getBitStk, MState.setBitStk] at hs1 ⊢
        cases ha0 : a.s0 with
        | nil =>
          cases hb0 : b.s0 with
          | nil => rw [ha0] at hs1; simp only [Option.some.injEq] at hs1; subst hs1; exact ⟨b, rfl, hagr_k⟩
          | cons _ _ => rw [ha0, hb0] at hs0; simp at hs0
        | cons x tla =>
          cases hb0 : b.s0 with
          | nil => rw [ha0, hb0] at hs0; simp at hs0
          | cons y tlb =>
            rw [ha0, hb0, List.take_succ_cons, List.take_succ_cons] at hs0
            injection hs0 with hxy htl
            subst hxy
            cases x <;> rw [ha0] at hs1 <;> simp only [Option.some.injEq] at hs1 <;> subst hs1 <;>
              exact ⟨_, rfl, ⟨htl, hs1e, hs2e, hstke, hgstke, hmeme, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11⟩⟩
      | s1 =>
        simp only [step1, MState.getBitStk, MState.setBitStk] at hs1 ⊢; rw [← hs1e]
        cases ha1 : a.s1 with
        | nil => rw [ha1] at hs1; simp only [Option.some.injEq] at hs1; subst hs1; exact ⟨b, rfl, hagr_k⟩
        | cons x tl =>
          cases x <;> rw [ha1] at hs1 <;> simp only [Option.some.injEq] at hs1 <;> subst hs1 <;>
            exact ⟨_, rfl, ⟨hagr_k.1, rfl, hs2e, hstke, hgstke, hmeme, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11⟩⟩
      | s2 =>
        simp only [step1, MState.getBitStk, MState.setBitStk] at hs1 ⊢; rw [← hs2e]
        cases ha2 : a.s2 with
        | nil => rw [ha2] at hs1; simp only [Option.some.injEq] at hs1; subst hs1; exact ⟨b, rfl, hagr_k⟩
        | cons x tl =>
          cases x <;> rw [ha2] at hs1 <;> simp only [Option.some.injEq] at hs1 <;> subst hs1 <;>
            exact ⟨_, rfl, ⟨hagr_k.1, hs1e, rfl, hstke, hgstke, hmeme, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11⟩⟩
    | whileNz r body =>
      simp only [step1] at hs1 ⊢; rw [← hget r]
      cases hval : a.getReg r <;> rw [hval] at hs1 <;> simp only [Option.some.injEq] at hs1 <;> subst hs1 <;>
        exact ⟨b, rfl, hagr_k⟩
    | whileBit bs onF onT =>
      cases bs with
      | s0 =>
        simp only [step1, MState.getBitStk, MState.setBitStk] at hs1 ⊢
        cases ha0 : a.s0 with
        | nil =>
          cases hb0 : b.s0 with
          | nil => rw [ha0] at hs1; simp only [Option.some.injEq] at hs1; subst hs1; exact ⟨b, rfl, hagr_k⟩
          | cons _ _ => rw [ha0, hb0] at hs0; simp at hs0
        | cons x tla =>
          cases hb0 : b.s0 with
          | nil => rw [ha0, hb0] at hs0; simp at hs0
          | cons y tlb =>
            rw [ha0, hb0, List.take_succ_cons, List.take_succ_cons] at hs0
            injection hs0 with hxy htl
            subst hxy
            cases x <;> rw [ha0] at hs1 <;> simp only [Option.some.injEq] at hs1 <;> subst hs1 <;>
              exact ⟨_, rfl, ⟨htl, hs1e, hs2e, hstke, hgstke, hmeme, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11⟩⟩
      | s1 =>
        simp only [step1, MState.getBitStk, MState.setBitStk] at hs1 ⊢; rw [← hs1e]
        cases ha1 : a.s1 with
        | nil => rw [ha1] at hs1; simp only [Option.some.injEq] at hs1; subst hs1; exact ⟨b, rfl, hagr_k⟩
        | cons x tl =>
          cases x <;> rw [ha1] at hs1 <;> simp only [Option.some.injEq] at hs1 <;> subst hs1 <;>
            exact ⟨_, rfl, ⟨hagr_k.1, rfl, hs2e, hstke, hgstke, hmeme, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11⟩⟩
      | s2 =>
        simp only [step1, MState.getBitStk, MState.setBitStk] at hs1 ⊢; rw [← hs2e]
        cases ha2 : a.s2 with
        | nil => rw [ha2] at hs1; simp only [Option.some.injEq] at hs1; subst hs1; exact ⟨b, rfl, hagr_k⟩
        | cons x tl =>
          cases x <;> rw [ha2] at hs1 <;> simp only [Option.some.injEq] at hs1 <;> subst hs1 <;>
            exact ⟨_, rfl, ⟨hagr_k.1, hs1e, rfl, hstke, hgstke, hmeme, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11⟩⟩
    | whileStk ns body =>
      have hns_eq : a.getNatStk ns = b.getNatStk ns := by cases ns <;> assumption
      simp only [step1] at hs1 ⊢; rw [← hns_eq]
      cases hns : a.getNatStk ns <;> rw [hns] at hs1 <;> simp only [Option.some.injEq] at hs1 <;> subst hs1 <;>
        exact ⟨b, rfl, hagr_k⟩
    | whileMem body =>
      simp only [step1] at hs1 ⊢; rw [← hmeme]
      cases hm : a.mem <;> rw [hm] at hs1 <;> simp only [Option.some.injEq] at hs1 <;> subst hs1 <;>
        exact ⟨b, rfl, hagr_k⟩

/-- **Input Prefix Blindness Theorem (`theorem_input_prefix_blindness`)**:
    Any `UnitRAM` program halting in `t` small steps on `xs` produces the EXACT SAME output `s1`
    in the EXACT SAME `t` steps on EVERY input `ys` sharing the first `t` bits (`xs.take t = ys.take t`). -/
theorem theorem_input_prefix_blindness {p : Prog} {xs ys : List Bool} {t : Nat} {sfa : MState}
    (hpref : xs.take t = ys.take t) (hrun : Steps (initConfig p xs) t ⟨[], sfa⟩) :
    ∃ sfb : MState, Steps (initConfig p ys) t ⟨[], sfb⟩ ∧ sfa.s1 = sfb.s1 := by
  have hgen : ∀ (n : Nat) {p0 : Prog} {a b : MState} {cf : Config},
      AgreeUpToPrefix n a b → Steps ⟨p0, a⟩ n cf →
      ∃ sb, Steps ⟨p0, b⟩ n ⟨cf.code, sb⟩ ∧ AgreeUpToPrefix 0 cf.st sb := by
    intro n
    induction n with
    | zero =>
      intro p0 a b cf hagr hr
      cases hr with
      | refl => exact ⟨b, Steps.refl _, hagr⟩
    | succ m ih =>
      intro p0 a b cf hagr hr
      cases hr with
      | step hs hr' =>
        rcases step1_prefix_blind hagr hs with ⟨b1, hs2, hagr1⟩
        rcases ih hagr1 hr' with ⟨sb, hr2, hagr0⟩
        exact ⟨sb, Steps.step hs2 hr2, hagr0⟩
  have hinit : AgreeUpToPrefix t (initState xs) (initState ys) :=
    ⟨hpref, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hgen t hinit hrun with ⟨sfb, hrunb, hagr0⟩
  exact ⟨sfb, hrunb, hagr0.2.1⟩

/-- Double-negation padding of a `QBF` (preserves `evalQBF`, adds `6 * n` shared prefix bits!). -/
def padNot2 : Nat → QBF → QBF
  | 0,     φ => φ
  | n + 1, φ => .not (.not (padNot2 n φ))

theorem evalQBF_padNot2 (n : Nat) (φ : QBF) : evalQBF (padNot2 n φ) = evalQBF φ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [padNot2, evalQBF, evalQBFAt] at ih ⊢
    rw [ih]; cases evalQBFAt [] φ <;> rfl

theorem encodeQBF_padNot2_prefix (n : Nat) (φ ψ : QBF) :
    (encodeQBF (padNot2 n φ)).take (6 * n) = (encodeQBF (padNot2 n ψ)).take (6 * n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h6 : 6 * (m + 1) = 6 * m + 6 := by omega
    rw [h6]
    simp only [padNot2, encodeQBF, List.cons_append, List.nil_append, List.take_succ_cons]
    exact congrArg (List.cons false) (congrArg (List.cons false) (congrArg (List.cons true)
      (congrArg (List.cons false) (congrArg (List.cons false) (congrArg (List.cons true) ih)))))

/-- Concrete witness QBFs: `∃x. x` (true) and `∀x. x` (false). -/
def qbfTrueWitness  : QBF := .existsQ (.var 0)
def qbfFalseWitness : QBF := .forallQ (.var 0)

theorem evalQBF_witnesses : evalQBF qbfTrueWitness = true ∧ evalQBF qbfFalseWitness = false := by
  decide

/-- **PR #10 Anti-Vacuity Theorem 1 (`theorem_no_zero_step_tqbf`)**:
    NO `UnitRAM` program can decide `TQBF` in `0` small steps (proving PR #10's `CheckTime.lean`
    zero-step attack is 100% IMPOSSIBLE in `UnitRAM`!). -/
theorem theorem_no_zero_step_tqbf :
    ¬ ∃ p : Prog, ∀ φ : QBF, HaltsWithBool p (encodeQBF φ) 0 (evalQBF φ) := by
  rintro ⟨p, hp⟩
  rcases hp qbfTrueWitness with ⟨sT, hrunT, houtT⟩
  rcases hp qbfFalseWitness with ⟨sF, hrunF, houtF⟩
  have hpref : (encodeQBF qbfTrueWitness).take 0 = (encodeQBF qbfFalseWitness).take 0 := rfl
  rcases theorem_input_prefix_blindness hpref hrunT with ⟨sF', hrunF', hs1eq⟩
  have hdet := steps_det hrunF hrunF'
  injection hdet with _ hsEq
  rw [hsEq] at houtF
  have hread : readBoolOut sT = readBoolOut sF' := congrArg (fun l => l.headD false) hs1eq
  rw [evalQBF_witnesses.1] at houtT
  rw [evalQBF_witnesses.2] at houtF
  rw [← hread, houtT] at houtF
  exact Bool.noConfusion houtF

/-- **PR #10 Anti-Vacuity Theorem 2 (`theorem_no_constant_step_tqbf`)**:
    NO `UnitRAM` program can decide `TQBF` in ANY constant `≤ K` small steps! -/
theorem theorem_no_constant_step_tqbf :
    ¬ ∃ (p : Prog) (K : Nat), ∀ φ : QBF, ∃ t ≤ K, HaltsWithBool p (encodeQBF φ) t (evalQBF φ) := by
  rintro ⟨p, K, hp⟩
  let φT := padNot2 K qbfTrueWitness
  let φF := padNot2 K qbfFalseWitness
  rcases hp φT with ⟨tT, htT, sT, hrunT, houtT⟩
  rcases hp φF with ⟨tF, _, sF, hrunF, houtF⟩
  have hpref : (encodeQBF φT).take tT = (encodeQBF φF).take tT := by
    have h6 := encodeQBF_padNot2_prefix K qbfTrueWitness qbfFalseWitness
    have ht := congrArg (List.take tT) h6
    rwa [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at ht
  rcases theorem_input_prefix_blindness hpref hrunT with ⟨sF', hrunF', hs1eq⟩
  have hdet := (steps_det_halted hrunF hrunF').2
  rw [hdet] at houtF
  have hread : readBoolOut sT = readBoolOut sF' := congrArg (fun l => l.headD false) hs1eq
  have hevT : evalQBF φT = true := by rw [evalQBF_padNot2, evalQBF_witnesses.1]
  have hevF : evalQBF φF = false := by rw [evalQBF_padNot2, evalQBF_witnesses.2]
  rw [hevT] at houtT; rw [hevF] at houtF
  rw [← hread, houtT] at houtF
  exact Bool.noConfusion houtF

-- -----------------------------------------------------------------------------
-- Universal In-Model Sequential Composition `seqProg p1 p2`
-- -----------------------------------------------------------------------------

/-- Concrete finite `UnitRAM` sequential composition:
    runs `p1`, cleans all scratch state (`s0, s2, mem, stk, gstk, r0..r11`),
    copies `s1` verbatim into `s0` via `s1 → s2 → s0`, and runs `p2` from exact `initState mid`! -/
def seqProg (p1 p2 : Prog) : Prog :=
  p1 ++
  [ .whileBit .s0 [] [],
    .whileBit .s2 [] [],
    .whileMem [.popMem],
    .whileStk .stk [.popStk .stk .r0],
    .whileStk .gstk [.popStk .gstk .r0],
    .whileBit .s1 [.pushBit .s2 false] [.pushBit .s2 true],
    .whileBit .s2 [.pushBit .s0 false] [.pushBit .s0 true],
    .zero .r0, .zero .r1, .zero .r2, .zero .r3,
    .zero .r4, .zero .r5, .zero .r6, .zero .r7,
    .zero .r8, .zero .r9, .zero .r10, .zero .r11 ] ++
  p2

private theorem drain_s0_steps : ∀ (xs : List Bool) (st : MState),
    st.s0 = xs → Steps ⟨[.whileBit .s0 [] []], st⟩ (xs.length + 1) ⟨[], { st with s0 := [] }⟩
  | [], st, h => by
    have hs : step1 ⟨[.whileBit .s0 [] []], st⟩ = some ⟨[], { st with s0 := [] }⟩ := by
      simp [step1, MState.getBitStk, h]; cases st; simp_all
    exact steps_one hs
  | b :: tl, st, h => by
    have hstep : step1 ⟨[.whileBit .s0 [] []], st⟩ = some ⟨[.whileBit .s0 [] []], { st with s0 := tl }⟩ := by
      cases b <;> simp [step1, MState.getBitStk, MState.setBitStk, h]
    have hih := drain_s0_steps tl { st with s0 := tl } rfl
    have hcomb := Steps.step hstep hih
    simpa [Nat.add_assoc, Nat.add_comm] using hcomb

private theorem drain_s2_steps : ∀ (xs : List Bool) (st : MState),
    st.s2 = xs → Steps ⟨[.whileBit .s2 [] []], st⟩ (xs.length + 1) ⟨[], { st with s2 := [] }⟩
  | [], st, h => by
    have hs : step1 ⟨[.whileBit .s2 [] []], st⟩ = some ⟨[], { st with s2 := [] }⟩ := by
      simp [step1, MState.getBitStk, h]; cases st; simp_all
    exact steps_one hs
  | b :: tl, st, h => by
    have hstep : step1 ⟨[.whileBit .s2 [] []], st⟩ = some ⟨[.whileBit .s2 [] []], { st with s2 := tl }⟩ := by
      cases b <;> simp [step1, MState.getBitStk, MState.setBitStk, h]
    have hih := drain_s2_steps tl { st with s2 := tl } rfl
    have hcomb := Steps.step hstep hih
    simpa [Nat.add_assoc, Nat.add_comm] using hcomb

private theorem drain_mem_steps : ∀ (xs : List Nat) (st : MState),
    st.mem = xs → Steps ⟨[.whileMem [.popMem]], st⟩ (2 * xs.length + 1) ⟨[], { st with mem := [] }⟩
  | [], st, h => by
    have hs : step1 ⟨[.whileMem [.popMem]], st⟩ = some ⟨[], { st with mem := [] }⟩ := by
      simp [step1, h]; cases st; simp_all
    exact steps_one hs
  | _ :: tl, st, h => by
    have h1 : step1 ⟨[.whileMem [.popMem]], st⟩ = some ⟨[.popMem, .whileMem [.popMem]], st⟩ := by
      simp [step1, h]
    have h2 : step1 ⟨[.popMem, .whileMem [.popMem]], st⟩ = some ⟨[.whileMem [.popMem]], { st with mem := tl }⟩ := by
      simp [step1, h]
    have hih := drain_mem_steps tl { st with mem := tl } rfl
    have hcomb := Steps.step h1 (Steps.step h2 hih)
    have harith : 2 * tl.length + 1 + 1 + 1 = 2 * (tl.length + 1) + 1 := by omega
    rwa [harith] at hcomb

private theorem drain_stk_steps : ∀ (xs : List Nat) (st : MState),
    st.stk = xs → ∃ r0', Steps ⟨[.whileStk .stk [.popStk .stk .r0]], st⟩ (2 * xs.length + 1)
      ⟨[], { st with stk := [], r0 := r0' }⟩
  | [], st, h => by
    refine ⟨st.r0, steps_one ?_⟩
    simp [step1, MState.getNatStk, h]; cases st; simp_all
  | v :: tl, st, h => by
    have h1 : step1 ⟨[.whileStk .stk [.popStk .stk .r0]], st⟩ =
        some ⟨[.popStk .stk .r0, .whileStk .stk [.popStk .stk .r0]], st⟩ := by
      simp [step1, MState.getNatStk, h]
    have h2 : step1 ⟨[.popStk .stk .r0, .whileStk .stk [.popStk .stk .r0]], st⟩ =
        some ⟨[.whileStk .stk [.popStk .stk .r0]], { st with stk := tl, r0 := v }⟩ := by
      simp [step1, MState.getNatStk, MState.setNatStk, MState.setReg, h]
    rcases drain_stk_steps tl { st with stk := tl, r0 := v } rfl with ⟨r0', hih⟩
    refine ⟨r0', ?_⟩
    have hcomb := Steps.step h1 (Steps.step h2 hih)
    have harith : 2 * tl.length + 1 + 1 + 1 = 2 * (tl.length + 1) + 1 := by omega
    rwa [harith] at hcomb

private theorem drain_gstk_steps : ∀ (xs : List Nat) (st : MState),
    st.gstk = xs → ∃ r0', Steps ⟨[.whileStk .gstk [.popStk .gstk .r0]], st⟩ (2 * xs.length + 1)
      ⟨[], { st with gstk := [], r0 := r0' }⟩
  | [], st, h => by
    refine ⟨st.r0, steps_one ?_⟩
    simp [step1, MState.getNatStk, h]; cases st; simp_all
  | v :: tl, st, h => by
    have h1 : step1 ⟨[.whileStk .gstk [.popStk .gstk .r0]], st⟩ =
        some ⟨[.popStk .gstk .r0, .whileStk .gstk [.popStk .gstk .r0]], st⟩ := by
      simp [step1, MState.getNatStk, h]
    have h2 : step1 ⟨[.popStk .gstk .r0, .whileStk .gstk [.popStk .gstk .r0]], st⟩ =
        some ⟨[.whileStk .gstk [.popStk .gstk .r0]], { st with gstk := tl, r0 := v }⟩ := by
      simp [step1, MState.getNatStk, MState.setNatStk, MState.setReg, h]
    rcases drain_gstk_steps tl { st with gstk := tl, r0 := v } rfl with ⟨r0', hih⟩
    refine ⟨r0', ?_⟩
    have hcomb := Steps.step h1 (Steps.step h2 hih)
    have harith : 2 * tl.length + 1 + 1 + 1 = 2 * (tl.length + 1) + 1 := by omega
    rwa [harith] at hcomb

private theorem rev_s1_to_s2_steps : ∀ (xs acc : List Bool) (st : MState),
    st.s1 = xs → st.s2 = acc →
    Steps ⟨[.whileBit .s1 [.pushBit .s2 false] [.pushBit .s2 true]], st⟩ (2 * xs.length + 1)
      ⟨[], { st with s1 := [], s2 := xs.reverseAux acc }⟩
  | [], acc, st, h1, h2 => by
    refine steps_one ?_
    simp [step1, MState.getBitStk, h1]; cases st; simp_all
  | b :: tl, acc, st, h1, h2 => by
    have hs1 : step1 ⟨[.whileBit .s1 [.pushBit .s2 false] [.pushBit .s2 true]], st⟩ =
        some ⟨[.pushBit .s2 b, .whileBit .s1 [.pushBit .s2 false] [.pushBit .s2 true]], { st with s1 := tl }⟩ := by
      cases b <;> simp [step1, MState.getBitStk, MState.setBitStk, h1]
    have hs2 : step1 ⟨[.pushBit .s2 b, .whileBit .s1 [.pushBit .s2 false] [.pushBit .s2 true]], { st with s1 := tl }⟩ =
        some ⟨[.whileBit .s1 [.pushBit .s2 false] [.pushBit .s2 true]], { st with s1 := tl, s2 := b :: acc }⟩ := by
      simp [step1, MState.getBitStk, MState.setBitStk, h2]
    have hih := rev_s1_to_s2_steps tl (b :: acc) { st with s1 := tl, s2 := b :: acc } rfl rfl
    have hcomb := Steps.step hs1 (Steps.step hs2 hih)
    have harith : 2 * tl.length + 1 + 1 + 1 = 2 * (tl.length + 1) + 1 := by omega
    rw [harith] at hcomb; exact hcomb

private theorem rev_s2_to_s0_steps : ∀ (xs acc : List Bool) (st : MState),
    st.s2 = xs → st.s0 = acc →
    Steps ⟨[.whileBit .s2 [.pushBit .s0 false] [.pushBit .s0 true]], st⟩ (2 * xs.length + 1)
      ⟨[], { st with s2 := [], s0 := xs.reverseAux acc }⟩
  | [], acc, st, h1, h2 => by
    refine steps_one ?_
    simp [step1, MState.getBitStk, h1]; cases st; simp_all
  | b :: tl, acc, st, h1, h2 => by
    have hs1 : step1 ⟨[.whileBit .s2 [.pushBit .s0 false] [.pushBit .s0 true]], st⟩ =
        some ⟨[.pushBit .s0 b, .whileBit .s2 [.pushBit .s0 false] [.pushBit .s0 true]], { st with s2 := tl }⟩ := by
      cases b <;> simp [step1, MState.getBitStk, MState.setBitStk, h1]
    have hs2 : step1 ⟨[.pushBit .s0 b, .whileBit .s2 [.pushBit .s0 false] [.pushBit .s0 true]], { st with s2 := tl }⟩ =
        some ⟨[.whileBit .s2 [.pushBit .s0 false] [.pushBit .s0 true]], { st with s2 := tl, s0 := b :: acc }⟩ := by
      simp [step1, MState.getBitStk, MState.setBitStk, h2]
    have hih := rev_s2_to_s0_steps tl (b :: acc) { st with s2 := tl, s0 := b :: acc } rfl rfl
    have hcomb := Steps.step hs1 (Steps.step hs2 hih)
    have harith : 2 * tl.length + 1 + 1 + 1 = 2 * (tl.length + 1) + 1 := by omega
    rw [harith] at hcomb; exact hcomb

private theorem zero_one_reg (r : RegId) (st : MState) :
    Steps ⟨[.zero r], st⟩ 1 ⟨[], st.setReg r 0⟩ := steps_one rfl

private theorem zero_all_regs_steps (st : MState) :
    Steps ⟨[.zero .r0, .zero .r1, .zero .r2, .zero .r3, .zero .r4, .zero .r5,
            .zero .r6, .zero .r7, .zero .r8, .zero .r9, .zero .r10, .zero .r11], st⟩ 12
      ⟨[], { st with r0 := 0, r1 := 0, r2 := 0, r3 := 0, r4 := 0, r5 := 0,
                     r6 := 0, r7 := 0, r8 := 0, r9 := 0, r10 := 0, r11 := 0 }⟩ := by
  cases st
  exact Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.step rfl
    (Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.step rfl
    (Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _))))))))))))

/-- **Universal Exact Sequential Composition Theorem (`theorem_seqProg_halts`)**:
    For ANY `p1, p2 : Prog`, if `p1` transduces `xs ↦ mid` in `t1` small steps and `p2` halts on
    `mid` with Boolean `b` in `t2` small steps, then `seqProg p1 p2` halts on `xs` with Boolean `b`
    in `t ≤ 7 * t1 + 4 * xs.length + 19 + t2` exact operational small steps! -/
theorem theorem_seqProg_halts {p1 p2 : Prog} {xs mid : List Bool} {t1 t2 : Nat} {b : Bool}
    (h1 : Transduces p1 xs t1 mid) (h2 : HaltsWithBool p2 mid t2 b) :
    ∃ t : Nat, t ≤ 7 * t1 + 4 * xs.length + 19 + t2 ∧ HaltsWithBool (seqProg p1 p2) xs t b := by
  rcases h1 with ⟨sf1, hrun1, hs1_mid⟩
  rcases h2 with ⟨sf2, hrun2, hout2⟩
  have hguards := theorem_unit_cost_guards hrun1
  have h_s0 := drain_s0_steps sf1.s0 sf1 rfl
  let st1 := { sf1 with s0 := [] }
  have h_s2 := drain_s2_steps st1.s2 st1 rfl
  let st2 := { st1 with s2 := [] }
  have h_mem := drain_mem_steps st2.mem st2 rfl
  let st3 := { st2 with mem := [] }
  rcases drain_stk_steps st3.stk st3 rfl with ⟨r0a, h_stk⟩
  let st4 := { st3 with stk := [], r0 := r0a }
  rcases drain_gstk_steps st4.gstk st4 rfl with ⟨r0b, h_gstk⟩
  let st5 := { st4 with gstk := [], r0 := r0b }
  have h_rev1 := rev_s1_to_s2_steps mid [] st5 hs1_mid rfl
  let st6 := { st5 with s1 := [], s2 := mid.reverseAux [] }
  have h_rev2 := rev_s2_to_s0_steps (mid.reverseAux []) [] st6 rfl rfl
  let st7 := { st6 with s2 := [], s0 := (mid.reverseAux []).reverseAux [] }
  have h_zr := zero_all_regs_steps st7
  have h_init : ({ st7 with r0 := 0, r1 := 0, r2 := 0, r3 := 0, r4 := 0, r5 := 0,
                            r6 := 0, r7 := 0, r8 := 0, r9 := 0, r10 := 0, r11 := 0 } : MState) = initState mid := by
    simp [st7, st6, st5, st4, st3, initState]
  rw [h_init] at h_zr
  -- Chain all steps via `steps_append`
  have hc1 := steps_append h_s0 h_s2
  have hc2 := steps_append hc1 h_mem
  have hc3 := steps_append hc2 h_stk
  have hc4 := steps_append hc3 h_gstk
  have hc5 := steps_append hc4 h_rev1
  have hc6 := steps_append hc5 h_rev2
  have hc7 := steps_append hc6 h_zr
  have hc8 := steps_append hrun1 hc7
  have hc9 := steps_append hc8 hrun2
  have hrev_len : (mid.reverseAux []).length = mid.length := by
    simp
  have hmid_le : mid.length ≤ sf1.totalBits := by
    unfold MState.totalBits; rw [hs1_mid]; omega
  have htb : sf1.s0.length + sf1.s2.length + mid.length = sf1.totalBits := by
    unfold MState.totalBits; rw [hs1_mid]; omega
  have hnc : sf1.mem.length + sf1.stk.length + sf1.gstk.length = sf1.totalNatCells := rfl
  refine ⟨t1 + (sf1.s0.length + 1 + (st1.s2.length + 1) + (2 * st2.mem.length + 1) +
               (2 * st3.stk.length + 1) + (2 * st4.gstk.length + 1) +
               (2 * mid.length + 1) + (2 * (mid.reverseAux []).length + 1) + 12) + t2,
          ?_, sf2, ?_, hout2⟩
  · dsimp only [st1, st2, st3, st4] at hguards ⊢
    rw [hrev_len]
    omega
  · simpa [seqProg, initConfig, List.append_assoc] using hc9

-- =============================================================================
-- SECTION 3: CONCRETE EXECUTABLE `UnitRAM` BYTECODE `bflwCompileProg : Prog`
--            LOWERING `compileBFLW` + `nbBudget` ITSELF INTO SMALL-STEP EXECUTION
-- =============================================================================

/-- Gate record encoding pushed onto `gstk` in forward order (reversed once onto `stk` in Phase G). -/
def encGate : LayerGate → List Nat
  | .lP0      => [0]
  | .lP1      => [1]
  | .lN0      => [2]
  | .lN1      => [3]
  | .lWord ws => 4 :: ws.length :: ws

def pushConstBits (bs : List Bool) : Prog := bs.reverse.map (.pushBit .s1)

def setImm (r : RegId) (k : Nat) : Prog := .zero r :: List.replicate k (.inc r)

def emitWordRegs (rs : List RegId) : Prog :=
  setImm .r8 4 ++ [.pushStk .gstk .r8] ++
  setImm .r8 rs.length ++ [.pushStk .gstk .r8] ++
  rs.map (.pushStk .gstk) ++ [.inc .r11]

def subPairWord (wP wN : List RegId) : Prog :=
  [ .mov .r7 .r11 ] ++
  emitWordRegs wP ++
  emitWordRegs wN ++
  [ .mov .r8 .r11, .dec .r8,
    .mov .r0 .r7, .mov .r1 .r8, .mov .r2 .r6, .inc .r2 ]

def subMaxDepth : Prog :=
  [ .mov .r7 .r2,
    .sub .r7 .r5,
    .ifZero .r7 [.mov .r6 .r5] [.mov .r6 .r2] ]

def subPadU : Prog :=
  [ .mov .r7 .r6,
    .sub .r7 .r2,
    .whileNz .r7 (
      [ .dec .r7 ] ++
      emitWordRegs [.r0] ++
      emitWordRegs [.r1] ++
      [ .mov .r1 .r11, .dec .r1,
        .mov .r0 .r1,  .dec .r0,
        .inc .r2 ]
    ) ]

def subPadV : Prog :=
  [ .mov .r7 .r6,
    .sub .r7 .r5,
    .whileNz .r7 (
      [ .dec .r7 ] ++
      emitWordRegs [.r3] ++
      emitWordRegs [.r4] ++
      [ .mov .r4 .r11, .dec .r4,
        .mov .r3 .r4,  .dec .r3,
        .inc .r5 ]
    ) ]

def subComp : Prog :=
  subMaxDepth ++ subPadU ++ subPadV ++ subPairWord [.r0, .r3] [.r4, .r1]

def subConj : Prog :=
  subMaxDepth ++ subPadU ++ subPadV ++ subPairWord [.r4, .r0, .r3] [.r4, .r1, .r3]

def subComm : Prog :=
  subMaxDepth ++ subPadU ++ subPadV ++ subPairWord [.r1, .r4, .r0, .r3] [.r4, .r1, .r3, .r0]

def subRepeatStep : Prog :=
  subMaxDepth ++ subPadU ++ subPadV ++ subPairWord [.r0, .r4, .r0, .r3] [.r4, .r1, .r3, .r1]

def loadRegAtImm (addr : Nat) (rp rn rd : RegId) : Prog :=
  setImm .r8 addr ++ [.load rp .r8, .inc .r8, .load rn .r8, .inc .r8, .load rd .r8]

def storeRegAtImm (addr : Nat) (rp rn rd : RegId) : Prog :=
  setImm .r8 addr ++ [.store .r8 rp, .inc .r8, .store .r8 rn, .inc .r8, .store .r8 rd]

def loadRegAtR7 (rp rn rd : RegId) : Prog :=
  [.mov .r8 .r7, .load rp .r8, .inc .r8, .load rn .r8, .inc .r8, .load rd .r8]

def pushRegStk (rp rn rd : RegId) : Prog :=
  [.pushStk .stk rd, .pushStk .stk rn, .pushStk .stk rp]

def popRegStk (rp rn rd : RegId) : Prog :=
  [.popStk .stk rp, .popStk .stk rn, .popStk .stk rd]

def subNeg : Prog :=
  [ .mov .r3 .r1, .mov .r4 .r0, .mov .r5 .r2 ] ++
  loadRegAtImm 27 .r0 .r1 .r2 ++
  subComp

def subAnd : Prog :=
  pushRegStk .r3 .r4 .r5 ++
  loadRegAtImm 24 .r3 .r4 .r5 ++
  subConj ++
  popRegStk .r3 .r4 .r5 ++
  pushRegStk .r0 .r1 .r2 ++
  [ .mov .r0 .r3, .mov .r1 .r4, .mov .r2 .r5 ] ++
  loadRegAtImm 30 .r3 .r4 .r5 ++
  subConj ++
  [ .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2 ] ++
  popRegStk .r0 .r1 .r2 ++
  subComm

def subOr : Prog :=
  pushRegStk .r3 .r4 .r5 ++
  subNeg ++
  popRegStk .r3 .r4 .r5 ++
  pushRegStk .r0 .r1 .r2 ++
  [ .mov .r0 .r3, .mov .r1 .r4, .mov .r2 .r5 ] ++
  subNeg ++
  [ .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2 ] ++
  popRegStk .r0 .r1 .r2 ++
  subAnd ++
  subNeg

-- Phase 0: Scan `encodeQBF φ` on `s0`, set `r10 := countQuants φ`, restore `s0 = encodeQBF φ`
def skipBinNatS0ToS2 : Prog :=
  [ .zero .r1, .inc .r1,
    .whileNz .r1
      [ .ifBit .s0
          [.zero .r1]
          [.pushBit .s2 false, .zero .r1]
          [.pushBit .s2 true,
           .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]] ] ]

def subCountQuants : Prog :=
  [ .zero .r0, .inc .r0, .zero .r10,
    .whileNz .r0
      [ .dec .r0,
        .ifBit .s0 []
          [ .pushBit .s2 false,
            .ifBit .s0 []
              [ .pushBit .s2 false,
                .ifBit .s0 []
                  ([ .pushBit .s2 false ] ++ skipBinNatS0ToS2)
                  [ .pushBit .s2 true, .inc .r0 ] ]
              [ .pushBit .s2 true,
                .ifBit .s0 []
                  [ .pushBit .s2 false, .inc .r0, .inc .r0 ]
                  [ .pushBit .s2 true,  .inc .r0, .inc .r0 ] ] ]
          [ .pushBit .s2 true,
            .ifBit .s0 []
              [ .pushBit .s2 false,
                .ifBit .s0 []
                  [ .pushBit .s2 false, .inc .r10, .inc .r0 ]
                  [ .pushBit .s2 true,  .inc .r10, .inc .r0 ] ]
              [ .pushBit .s2 true ] ] ],
    .whileBit .s2 [.pushBit .s0 false] [.pushBit .s0 true] ]

-- Phase A: Emit fixed 25-gate BFLW base header + 33-cell `mem` table (`rC0..rH`, slots for `rB, rD, rT, rBD`)
def emitConstNatListGstk (ns : List Nat) : Prog :=
  ns.flatMap (fun v => setImm .r0 v ++ [.pushStk .gstk .r0])

def pushConstNatListMem (ns : List Nat) : Prog :=
  ns.flatMap (fun v => setImm .r0 v ++ [.pushMem .r0])

def baseMemInit : List Nat :=
  [ bEmitBase.rC0.pos, bEmitBase.rC0.neg, bEmitBase.rC0.dep,
    bEmitBase.rC1.pos, bEmitBase.rC1.neg, bEmitBase.rC1.dep,
    bEmitBase.rId.pos, bEmitBase.rId.neg, bEmitBase.rId.dep,
    bEmitBase.rB.pos,  bEmitBase.rB.neg,  bEmitBase.rB.dep,
    bEmitBase.rD.pos,  bEmitBase.rD.neg,  bEmitBase.rD.dep,
    bEmitBase.rGJ.pos, bEmitBase.rGJ.neg, bEmitBase.rGJ.dep,
    bEmitBase.rH.pos,  bEmitBase.rH.neg,  bEmitBase.rH.dep,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ]

def subEmitBase : Prog :=
  emitConstNatListGstk (bEmitBase.gates.flatMap encGate) ++
  pushConstNatListMem baseMemInit ++
  setImm .r11 25

-- Phase B: `bEmitPowersLoop` (`pows[0..N-1]` appended at `mem[33..33+3*N-1]`)
def subEmitPowers : Prog :=
  loadRegAtImm 0 .r0 .r1 .r2 ++
  [ .mov .r9 .r10,
    .whileNz .r9 (
      [ .dec .r9,
        .pushMem .r0, .pushMem .r1, .pushMem .r2,
        .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2 ] ++
      subComp
    ) ]

-- Phase C: `rB`, `rD`, `rT`, `rBD` stored at `mem[21..32]`
def subEmitRepeatAt (srcAddr dstAddr : Nat) : Prog :=
  loadRegAtImm srcAddr .r0 .r1 .r2 ++
  setImm .r7 33 ++
  [ .pushStk .stk .r7,
    .mov .r9 .r10,
    .whileNz .r9 (
      [ .dec .r9,
        .popStk .stk .r7 ] ++
      loadRegAtR7 .r3 .r4 .r5 ++
      [ .inc .r7, .inc .r7, .inc .r7,
        .pushStk .stk .r7 ] ++
      subRepeatStep
    ),
    .popStk .stk .r7 ] ++
  storeRegAtImm dstAddr .r0 .r1 .r2

def subEmitRepeatsAndBD : Prog :=
  subEmitRepeatAt 9  21 ++
  subEmitRepeatAt 12 24 ++
  subEmitRepeatAt 15 27 ++
  loadRegAtImm 21 .r1 .r0 .r2 ++  -- U := bInv rB
  loadRegAtImm 24 .r3 .r4 .r5 ++  -- V := rD
  subComp ++
  storeRegAtImm 30 .r0 .r1 .r2

-- Phase D: `bEmitAllVarsAux` (`vars[0..N-1]` appended at `mem[33+3*N..33+6*N-1]`)
def subEmitAllVars : Prog :=
  [ .zero .r7,
    .pushStk .stk .r7,
    .pushStk .stk .r10,
    .whileStk .stk
      [ .popStk .stk .r6,
        .popStk .stk .r7,
        .ifZero .r6 [] (
          [ .dec .r6,
            .mov .r8 .r7, .inc .r8,
            .pushStk .stk .r8,
            .pushStk .stk .r6,
            .pushStk .stk .r7,
            .zero .r8,
            .pushStk .stk .r8 ] ++
          setImm .r8 33 ++
          [ .pushStk .stk .r8 ] ++
          loadRegAtImm 15 .r0 .r1 .r2 ++
          [ .mov .r9 .r10,
            .whileNz .r9 (
              [ .dec .r9,
                .popStk .stk .r7 ] ++
              loadRegAtR7 .r3 .r4 .r5 ++
              [ .inc .r7, .inc .r7, .inc .r7,
                .popStk .stk .r8,
                .popStk .stk .r6,
                .ifEq .r8 .r6
                  ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subConj)
                  ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subRepeatStep) ]
            ),
            .popStk .stk .r7,
            .popStk .stk .r7,
            .popStk .stk .r7,
            .pushMem .r0, .pushMem .r1, .pushMem .r2 ]
        ) ],
    .zero .r9 ]

-- Phase E: Explicit work-stack `subEmitQBF` with adversarial-proof `subDecodeBoundedNat`
def skipBinNatS0Discard : Prog :=
  [ .zero .r4, .inc .r4,
    .whileNz .r4
      [ .ifBit .s0
          [.zero .r4]
          [.zero .r4]
          [.ifBit .s0 [.zero .r4] [] []] ] ]

/-- Decodes `encodeBinNat k` from `s0`, bounded against `r9 = d`, in `O(d + |encodeBinNat k|)` steps:
    returns `r2 = 0 ∧ r0 = k` if `k < d`, or `r2 > 0` if `k ≥ d`. -/
def subDecodeBoundedNat : Prog :=
  [ .ifZero .r9
      (skipBinNatS0Discard ++ [.zero .r2, .inc .r2])
      [ .zero .r0,
        .zero .r1, .inc .r1,
        .zero .r2,
        .zero .r3,
        .zero .r4, .inc .r4,
        .whileNz .r4
          [ .ifBit .s0
              [.zero .r4]
              [.zero .r4]
              [ .ifBit .s0 [.zero .r4] []
                  [ .ifZero .r3
                      [ .ifZero .r2
                          [ .mov .r5 .r1,
                            .whileNz .r5 [.dec .r5, .inc .r0],
                            .mov .r5 .r9, .sub .r5 .r0,
                            .ifZero .r5 [.inc .r2] [] ]
                          [] ]
                      [.inc .r2] ],
                .ifZero .r3
                  [ .mov .r5 .r1,
                    .whileNz .r5 [.dec .r5, .inc .r1],
                    .mov .r5 .r9, .sub .r5 .r1,
                    .ifZero .r5 [.inc .r3] [] ]
                  [] ] ] ] ]

def subLoadVarOrId : Prog :=
  subDecodeBoundedNat ++
  [ .ifZero .r2
      ( -- k < d: compute idx = d - 1 - k, addr = 33 + 3 * N + 3 * idx
        [ .mov .r6 .r9, .dec .r6, .sub .r6 .r0 ] ++
        setImm .r7 33 ++
        [ .mov .r8 .r10,
          .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7],
          .mov .r8 .r6,
          .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7] ] ++
        loadRegAtR7 .r0 .r1 .r2 )
      (loadRegAtImm 6 .r0 .r1 .r2) ]

def subLoadPowInvAtR9 : Prog :=
  setImm .r7 33 ++
  [ .mov .r8 .r9,
    .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7] ] ++
  loadRegAtR7 .r4 .r3 .r5 -- swapped: V := bInv pows[d]

def qbfLoopInstr : Instr :=
  .whileStk .stk
    [ .popStk .stk .r6,
      -- tag 0: EVAL
      .ifZero .r6
        [ .ifBit .s0 []
            [ .ifBit .s0 []
                [ .ifBit .s0 []
                    subLoadVarOrId                                                              -- 000: var
                    (setImm .r6 1 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6]) ]       -- 001: not
                [ .ifBit .s0 []
                    (setImm .r6 2 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6])         -- 010: and
                    (setImm .r6 4 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6]) ] ]     -- 011: or
            [ .ifBit .s0 []
                [ .ifBit .s0 []
                    ([.inc .r9] ++ setImm .r6 6 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6])  -- 100: forallQ
                    ([.inc .r9] ++ setImm .r6 7 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6]) ] -- 101: existsQ
                [] ] ]
        [ .dec .r6,
          -- tag 1: CONT_NOT
          .ifZero .r6 subNeg
            [ .dec .r6,
              -- tag 2: CONT_AND_1
              .ifZero .r6 (pushRegStk .r0 .r1 .r2 ++ setImm .r6 3 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6])
                [ .dec .r6,
                  -- tag 3: CONT_AND_2
                  .ifZero .r6 ([.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ popRegStk .r0 .r1 .r2 ++ subAnd)
                    [ .dec .r6,
                      -- tag 4: CONT_OR_1
                      .ifZero .r6 (pushRegStk .r0 .r1 .r2 ++ setImm .r6 5 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6])
                        [ .dec .r6,
                          -- tag 5: CONT_OR_2
                          .ifZero .r6 ([.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ popRegStk .r0 .r1 .r2 ++ subOr)
                            [ .dec .r6,
                              -- tag 6: CONT_FORALL
                              .ifZero .r6
                                ([.dec .r9] ++ pushRegStk .r0 .r1 .r2 ++ subLoadPowInvAtR9 ++ subConj ++
                                 [.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ popRegStk .r0 .r1 .r2 ++ subAnd)
                                -- tag 7: CONT_EXISTS
                                ([.dec .r9] ++ pushRegStk .r0 .r1 .r2 ++ subLoadPowInvAtR9 ++ subConj ++
                                 [.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ popRegStk .r0 .r1 .r2 ++ subOr) ] ] ] ] ] ] ]

def subEmitQBF : Prog :=
  [.zero .r9, .zero .r6, .pushStk .stk .r6, qbfLoopInstr]

-- Phase F: `bEmitEpilogue` (leaves `r9 = lp.depth`, `r11 = lp.gates.length`, `stk = []`)
def subEmitEpilogue : Prog :=
  subNeg ++
  pushRegStk .r0 .r1 .r2 ++
  [.mov .r6 .r2] ++
  loadRegAtImm 15 .r0 .r1 .r2 ++
  subPadU ++
  [.mov .r3 .r1] ++
  loadRegAtImm 18 .r0 .r1 .r2 ++
  subPadU ++
  popRegStk .r4 .r5 .r6 ++
  emitWordRegs [.r1, .r4, .r4, .r3, .r0] ++
  [.mov .r9 .r6, .inc .r9]

-- Phase G: Stream `encodeNBInput (compileBFLW φ) (nbBudget φ)` right-to-left directly onto `s1`
def subPushBinNatR0 : Prog :=
  [ .pushBit .s1 false,
    .whileNz .r0 [.div2Push .s2 .r0],
    .whileBit .s2 [.pushBit .s1 false, .pushBit .s1 true] [.pushBit .s1 true, .pushBit .s1 true] ]

def subStreamGates : Prog :=
  [ .zero .r10,
    .whileStk .stk
      [ .popStk .stk .r1,
        .ifZero .r1 (pushConstBits (encodeUTLC utP0))
          [ .dec .r1,
            .ifZero .r1 (pushConstBits (encodeUTLC utP1))
              [ .dec .r1,
                .ifZero .r1 (pushConstBits (encodeUTLC utN0))
                  [ .dec .r1,
                    .ifZero .r1 (pushConstBits (encodeUTLC utN1))
                      (pushConstBits [false, false, false] ++
                       [ .popStk .stk .r2,
                         .whileNz .r2
                           ([ .dec .r2, .popStk .stk .r3, .mov .r0 .r10, .sub .r0 .r3 ] ++
                            subPushBinNatR0 ++
                            pushConstBits [true, false, false, false]) ] ++
                       pushConstBits [false, true]) ] ] ],
        .inc .r10 ] ]

def subStreamReadout : Prog :=
  [ .mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0,
    .whileNz .r0 (.dec .r0 :: pushConstBits (encodeUTLC utI)),
    .mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0,
    .whileNz .r0 (.dec .r0 :: pushConstBits [true, false, false, true]) ] ++
  pushConstBits [true, false, false, false, false] ++
  [ .mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0,
    .whileNz .r0 (.dec .r0 :: pushConstBits (encodeUTLC utI)) ] ++
  pushConstBits (encodeUTLC utS) ++
  [ .mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0,
    .whileNz .r0 (.dec .r0 :: pushConstBits [true, false, false, true]) ] ++
  pushConstBits [true, false]

def subEmitUTLCAndBudget : Prog :=
  -- 1. Emit `encodeBinNat (8 * M + 3)`
  [ .zero .r0, .inc .r0, .inc .r0, .inc .r0,
    .mov .r1 .r11,
    .whileNz .r1 [.dec .r1, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0] ] ++
  subPushBinNatR0 ++
  -- 2. Reverse `gstk → stk`
  [ .whileStk .gstk [.popStk .gstk .r0, .pushStk .stk .r0] ] ++
  -- 3. Stream all `M` gate definitions (`rhs 0 .. rhs (M-1)`)
  subStreamGates ++
  -- 4. Stream `readout`
  subStreamReadout ++
  -- 5. Stream `M` copies of `[true, false, false, true]` (outer `let` bindings)
  [ .mov .r0 .r11,
    .whileNz .r0 (.dec .r0 :: pushConstBits [true, false, false, true]) ]

/-- **THE CONCRETE EXECUTABLE `UnitRAM` BYTECODE COMPILER `bflwCompileProg : Prog`**!
    A single fixed finite `UnitRAM` program that literally lowers `compileBFLW` + `nbBudget`
    for EVERY `φ : QBF` directly into small-step operational execution! -/
def bflwCompileProg : Prog :=
  subCountQuants ++
  subEmitBase ++
  subEmitPowers ++
  subEmitRepeatsAndBD ++
  subEmitAllVars ++
  subEmitQBF ++
  subEmitEpilogue ++
  subEmitUTLCAndBudget

-- Quick kernel smoke check on 1-var QBF `∃x. x`!
def qbfExX : QBF := .existsQ (.var 0)

-- =============================================================================
-- SECTION 3B: EXACT OPERATIONAL VERIFICATION OF `bflwCompileProg` (PHASES 0..D)
-- =============================================================================

/-- Canonical `gstk` representation of an emitted gate prefix `gs`. -/
def gstkOf (gs : List LayerGate) : List Nat := (gs.flatMap encGate).reverse

theorem gstkOf_snoc (gs : List LayerGate) (g : LayerGate) :
    gstkOf (gs ++ [g]) = (encGate g).reverse ++ gstkOf gs := by
  unfold gstkOf
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_append]

/-- Flat 3-cell memory encoding of `Reg` lists (`pows`, `vars`). -/
def flatReg (r : Reg) : List Nat := [r.pos, r.neg, r.dep]

def flatRegs : List Reg → List Nat
  | []      => []
  | r :: rs => flatReg r ++ flatRegs rs

theorem flatRegs_length (rs : List Reg) : (flatRegs rs).length = 3 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r tl ih => simp [flatRegs, flatReg, ih]; omega

theorem flatRegs_append (rs1 rs2 : List Reg) :
    flatRegs (rs1 ++ rs2) = flatRegs rs1 ++ flatRegs rs2 := by
  induction rs1 with
  | nil => rfl
  | cons r tl ih => simp [flatRegs, ih, List.append_assoc]

/-- Register triple `r` stored in `mem[addr..addr+2]`. -/
def memHasReg (mem : List Nat) (addr : Nat) (r : Reg) : Prop :=
  mem.getD addr 0 = r.pos ∧ mem.getD (addr + 1) 0 = r.neg ∧ mem.getD (addr + 2) 0 = r.dep

theorem memHasReg_append_left {m1 m2 : List Nat} {addr : Nat} {r : Reg}
    (hlt : addr + 2 < m1.length) (h : memHasReg m1 addr r) : memHasReg (m1 ++ m2) addr r := by
  refine ⟨?_, ?_, ?_⟩
  · rw [list_getD_append_left m1 m2 addr 0 (by omega)]; exact h.1
  · rw [list_getD_append_left m1 m2 (addr + 1) 0 (by omega)]; exact h.2.1
  · rw [list_getD_append_left m1 m2 (addr + 2) 0 (by omega)]; exact h.2.2

theorem memHasReg_of_set_disjoint {mem : List Nat} {a1 a2 v : Nat} {r : Reg}
    (hdisj : a2 ≠ a1 ∧ a2 ≠ a1 + 1 ∧ a2 ≠ a1 + 2) (h : memHasReg mem a1 r) :
    memHasReg (mem.set a2 v) a1 r := by
  have hget : ∀ (xs : List Nat) (i j v : Nat), j ≠ i → (xs.set j v).getD i 0 = xs.getD i 0 := by
    intro xs; induction xs with
    | nil => intro _ _ _ _; rfl
    | cons x tl ih =>
      intro i j v hne
      cases j with
      | zero =>
        cases i with
        | zero => exact False.elim (hne rfl)
        | succ r => rfl
      | succ j' =>
        cases i with
        | zero => rfl
        | succ i' => exact ih i' j' v (fun h => hne (congrArg Nat.succ h))
  exact ⟨(hget mem a1 a2 v hdisj.1).trans h.1,
         (hget mem (a1 + 1) a2 v hdisj.2.1).trans h.2.1,
         (hget mem (a1 + 2) a2 v hdisj.2.2).trans h.2.2⟩

theorem list_getD_set_eq : ∀ (xs : List Nat) (i v : Nat), i < xs.length → (xs.set i v).getD i 0 = v
  | [], _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _, _ => rfl
  | _ :: tl, i + 1, v, hi => list_getD_set_eq tl i v (by simp at hi; omega)

theorem list_getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α) :
    (xs ++ ys).getD (xs.length + i) d = ys.getD i d := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.length_cons, List.cons_append]
    have hadd : tl.length + 1 + i = (tl.length + i) + 1 := by omega
    rw [hadd, List.getD_cons_succ]; exact ih

theorem memHasReg_flatRegs (pref suf : List Nat) :
    ∀ (rs : List Reg) (i : Nat) (rDef : Reg), i < rs.length →
      memHasReg (pref ++ flatRegs rs ++ suf) (pref.length + 3 * i) (rs.getD i rDef)
  | [], _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | r :: tl, 0, _, _ => by
    simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero, flatRegs, flatReg, List.append_assoc]
    refine ⟨?_, ?_, ?_⟩
    · have h := list_getD_append_right pref (r.pos :: r.neg :: r.dep :: (flatRegs tl ++ suf)) 0 0
      simpa only [Nat.add_zero, List.cons_append, List.nil_append, List.getD_cons_zero] using h
    · have h := list_getD_append_right pref (r.pos :: r.neg :: r.dep :: (flatRegs tl ++ suf)) 1 0
      simpa only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero] using h
    · have h := list_getD_append_right pref (r.pos :: r.neg :: r.dep :: (flatRegs tl ++ suf)) 2 0
      simpa only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero] using h
  | r :: tl, i + 1, rDef, hi => by
    simp only [List.getD_cons_succ, flatRegs, List.append_assoc]
    have hassoc : pref ++ (flatReg r ++ (flatRegs tl ++ suf)) = (pref ++ flatReg r) ++ flatRegs tl ++ suf := by
      simp [List.append_assoc]
    rw [hassoc]
    have hlen : (pref ++ flatReg r).length = pref.length + 3 := by simp [flatReg]
    have hadd : pref.length + 3 * (i + 1) = (pref ++ flatReg r).length + 3 * i := by omega
    rw [hadd]
    exact memHasReg_flatRegs (pref ++ flatReg r) suf tl i rDef (by simp at hi; omega)

-- -----------------------------------------------------------------------------
-- Elementary `UnitRAM` Step Lemmas (`pushConstBits`, `setImm`, `emitWordRegs`, ...)
-- -----------------------------------------------------------------------------

theorem pushConstBits_steps (bs : List Bool) :
    ∀ (st : MState), Steps ⟨pushConstBits bs, st⟩ bs.length ⟨[], { st with s1 := bs ++ st.s1 }⟩ := by
  induction bs with
  | nil => intro st; exact Steps.refl _
  | cons b tl ih =>
    intro st
    unfold pushConstBits
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    have h1 := ih st
    have h2 : Steps ⟨[.pushBit .s1 b], { st with s1 := tl ++ st.s1 }⟩ 1
        ⟨[], { st with s1 := b :: (tl ++ st.s1) }⟩ := steps_one rfl
    exact steps_append h1 h2

theorem setImm_steps (r : RegId) (k : Nat) (st : MState) :
    Steps ⟨setImm r k, st⟩ (k + 1) ⟨[], st.setReg r k⟩ := by
  have hrep : ∀ (n cur : Nat) (s : MState), s.getReg r = cur →
      Steps ⟨List.replicate n (.inc r), s⟩ n ⟨[], s.setReg r (cur + n)⟩ := by
    intro n
    induction n with
    | zero =>
      intro cur s hget
      have hset : s.setReg r (cur + 0) = s := by
        rw [Nat.add_zero, ← hget]; cases r <;> cases s <;> rfl
      rw [hset]; exact Steps.refl _
    | succ m ih =>
      intro cur s hget
      have hs1 : step1 ⟨.inc r :: List.replicate m (.inc r), s⟩ =
          some ⟨List.replicate m (.inc r), s.setReg r (cur + 1)⟩ := by
        simp [step1, hget]
      have hget1 : (s.setReg r (cur + 1)).getReg r = cur + 1 := by
        cases r <;> rfl
      have hih := ih (cur + 1) (s.setReg r (cur + 1)) hget1
      have hset2 : (s.setReg r (cur + 1)).setReg r (cur + 1 + m) = s.setReg r (cur + (m + 1)) := by
        have ha : cur + 1 + m = cur + (m + 1) := by omega
        rw [ha]; cases r <;> rfl
      rw [hset2] at hih
      exact Steps.step hs1 hih
  unfold setImm
  have h0 : step1 ⟨.zero r :: List.replicate k (.inc r), st⟩ = some ⟨List.replicate k (.inc r), st.setReg r 0⟩ := rfl
  have h1 := hrep k 0 (st.setReg r 0) (by cases r <;> rfl)
  have hset : (st.setReg r 0).setReg r (0 + k) = st.setReg r k := by
    rw [Nat.zero_add]; cases r <;> rfl
  rw [hset] at h1
  exact Steps.step h0 h1

theorem emitWordRegs_steps (rs : List RegId) (hno8 : .r8 ∉ rs) (gs : List LayerGate) (st : MState)
    (hr11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs) :
    Steps ⟨emitWordRegs rs, st⟩ (2 * rs.length + 9)
      ⟨[], { st with r8 := rs.length, r11 := gs.length + 1,
                     gstk := gstkOf (gs ++ [.lWord (rs.map st.getReg)]) }⟩ := by
  have hpush_rs : ∀ (ls : List RegId) (s : MState), .r8 ∉ ls →
      Steps ⟨ls.map (.pushStk .gstk), s⟩ ls.length
        ⟨[], { s with gstk := (ls.map s.getReg).reverse ++ s.gstk }⟩ := by
    intro ls
    induction ls with
    | nil => intro s _; exact Steps.refl _
    | cons r tl ih =>
      intro s hnot
      have h1 : step1 ⟨.pushStk .gstk r :: tl.map (.pushStk .gstk), s⟩ =
          some ⟨tl.map (.pushStk .gstk), { s with gstk := s.getReg r :: s.gstk }⟩ := rfl
      have hih := ih { s with gstk := s.getReg r :: s.gstk } (fun h => hnot (List.mem_cons_of_mem _ h))
      have hmap : tl.map ({ s with gstk := s.getReg r :: s.gstk } : MState).getReg = tl.map s.getReg := by
        apply List.map_congr_left; intro x _; cases x <;> rfl
      rw [hmap] at hih
      have hcomb := Steps.step h1 hih
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using hcomb
  unfold emitWordRegs
  have s1 := setImm_steps .r8 4 st
  have s2 : Steps ⟨[.pushStk .gstk .r8], st.setReg .r8 4⟩ 1
      ⟨[], { st with r8 := 4, gstk := 4 :: st.gstk }⟩ := steps_one rfl
  have s3 := setImm_steps .r8 rs.length { st with r8 := 4, gstk := 4 :: st.gstk }
  have s4 : Steps ⟨[.pushStk .gstk .r8], ({ st with r8 := 4, gstk := 4 :: st.gstk } : MState).setReg .r8 rs.length⟩ 1
      ⟨[], { st with r8 := rs.length, gstk := rs.length :: 4 :: st.gstk }⟩ := steps_one rfl
  let stMid : MState := { st with r8 := rs.length, gstk := rs.length :: 4 :: st.gstk }
  have s5 := hpush_rs rs stMid hno8
  have hmap_eq : rs.map stMid.getReg = rs.map st.getReg := by
    apply List.map_congr_left; intro x hx
    have hne : x ≠ .r8 := fun h => hno8 (h ▸ hx)
    cases x <;> first | rfl | exact False.elim (hne rfl)
  rw [hmap_eq] at s5
  have s6 : Steps ⟨[.inc .r11], { stMid with gstk := (rs.map st.getReg).reverse ++ stMid.gstk }⟩ 1
      ⟨[], { st with r8 := rs.length, r11 := gs.length + 1,
                     gstk := gstkOf (gs ++ [.lWord (rs.map st.getReg)]) }⟩ := by
    refine steps_one ?_
    simp only [step1, MState.getReg, MState.setReg, stMid, hr11, hgstk, gstkOf_snoc, encGate]
    simp [List.append_assoc]
  have c1 := steps_append s1 s2
  have c2 := steps_append c1 s3
  have c3 := steps_append c2 s4
  have c4 := steps_append c3 s5
  have c5 := steps_append c4 s6
  have ht : 4 + 1 + 1 + (rs.length + 1) + 1 + rs.length + 1 = 2 * rs.length + 9 := by omega
  rw [← ht]
  simpa [List.append_assoc] using c5

theorem steps_append_le {p1 p2 : Prog} {s0 s1 s2 : MState} {B1 B2 : Nat}
    (h1 : ∃ t1 ≤ B1, Steps ⟨p1, s0⟩ t1 ⟨[], s1⟩)
    (h2 : ∃ t2 ≤ B2, Steps ⟨p2, s1⟩ t2 ⟨[], s2⟩) :
    ∃ t ≤ B1 + B2, Steps ⟨p1 ++ p2, s0⟩ t ⟨[], s2⟩ := by
  rcases h1 with ⟨t1, ht1, hs1⟩
  rcases h2 with ⟨t2, ht2, hs2⟩
  exact ⟨t1 + t2, Nat.add_le_add ht1 ht2, steps_append hs1 hs2⟩

theorem subPairWord_steps (wP wN : List RegId)
    (hP : ∀ r ∈ wP, r ≠ .r7 ∧ r ≠ .r8 ∧ r ≠ .r11)
    (hN : ∀ r ∈ wN, r ≠ .r7 ∧ r ≠ .r8 ∧ r ≠ .r11)
    (gs : List LayerGate) (d : Nat) (st : MState)
    (hr6 : st.r6 = d) (hr11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs) :
    let res := bPairWord gs d (wP.map st.getReg) (wN.map st.getReg)
    ∃ r7' r8', Steps ⟨subPairWord wP wN, st⟩ (2 * wP.length + 2 * wN.length + 25)
      ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                     r7 := r7', r8 := r8', r11 := res.1.length, gstk := gstkOf res.1 }⟩ := by
  dsimp only
  unfold bPairWord bEmit; dsimp only
  unfold subPairWord
  have h1 : Steps ⟨[.mov .r7 .r11], st⟩ 1 ⟨[], { st with r7 := gs.length }⟩ := by
    refine steps_one ?_; simp [step1, MState.getReg, MState.setReg, hr11]
  let st1 : MState := { st with r7 := gs.length }
  have hmapP : wP.map st1.getReg = wP.map st.getReg := by
    apply List.map_congr_left; intro r hr
    have hne := (hP r hr).1
    cases r <;> first | rfl | exact False.elim (hne rfl)
  have h2 := emitWordRegs_steps wP (fun h => (hP .r8 h).2.1 rfl) gs st1 hr11 hgstk
  rw [hmapP] at h2
  let gs1 := gs ++ [.lWord (wP.map st.getReg)]
  let st2 : MState := { st1 with r8 := wP.length, r11 := gs1.length, gstk := gstkOf gs1 }
  have hst2_eq : { st1 with r8 := wP.length, r11 := gs.length + 1, gstk := gstkOf gs1 } = st2 := by
    simp [st2, gs1]
  rw [hst2_eq] at h2
  have hmapN : wN.map st2.getReg = wN.map st.getReg := by
    apply List.map_congr_left; intro r hr
    rcases hN r hr with ⟨h7, h8, h11⟩
    cases r <;> first | rfl | exact False.elim (h7 rfl) | exact False.elim (h8 rfl) | exact False.elim (h11 rfl)
  have h3 := emitWordRegs_steps wN (fun h => (hN .r8 h).2.1 rfl) gs1 st2 rfl rfl
  rw [hmapN] at h3
  let gs2 := gs1 ++ [.lWord (wN.map st.getReg)]
  let st3 : MState := { st2 with r8 := wN.length, r11 := gs1.length + 1, gstk := gstkOf gs2 }
  have h4 : Steps ⟨[.mov .r8 .r11, .dec .r8, .mov .r0 .r7, .mov .r1 .r8, .mov .r2 .r6, .inc .r2], st3⟩ 6
      ⟨[], { st with r0 := gs.length, r1 := gs.length + 1, r2 := d + 1,
                     r7 := gs.length, r8 := gs.length + 1, r11 := gs2.length, gstk := gstkOf gs2 }⟩ := by
    have hs1 : step1 ⟨[.mov .r8 .r11, .dec .r8, .mov .r0 .r7, .mov .r1 .r8, .mov .r2 .r6, .inc .r2], st3⟩ =
        some ⟨[.dec .r8, .mov .r0 .r7, .mov .r1 .r8, .mov .r2 .r6, .inc .r2], { st3 with r8 := gs1.length + 1 }⟩ := rfl
    have hs2 : step1 ⟨[.dec .r8, .mov .r0 .r7, .mov .r1 .r8, .mov .r2 .r6, .inc .r2], { st3 with r8 := gs1.length + 1 }⟩ =
        some ⟨[.mov .r0 .r7, .mov .r1 .r8, .mov .r2 .r6, .inc .r2], { st3 with r8 := gs1.length }⟩ := rfl
    have hs3 : step1 ⟨[.mov .r0 .r7, .mov .r1 .r8, .mov .r2 .r6, .inc .r2], { st3 with r8 := gs1.length }⟩ =
        some ⟨[.mov .r1 .r8, .mov .r2 .r6, .inc .r2], { st3 with r8 := gs1.length, r0 := gs.length }⟩ := rfl
    have hs4 : step1 ⟨[.mov .r1 .r8, .mov .r2 .r6, .inc .r2], { st3 with r8 := gs1.length, r0 := gs.length }⟩ =
        some ⟨[.mov .r2 .r6, .inc .r2], { st3 with r8 := gs1.length, r0 := gs.length, r1 := gs1.length }⟩ := rfl
    have hs5 : step1 ⟨[.mov .r2 .r6, .inc .r2], { st3 with r8 := gs1.length, r0 := gs.length, r1 := gs1.length }⟩ =
        some ⟨[.inc .r2], { st3 with r8 := gs1.length, r0 := gs.length, r1 := gs1.length, r2 := d }⟩ := by
      simp [step1, MState.getReg, MState.setReg, st3, st2, st1, hr6]
    have hs6 : step1 ⟨[.inc .r2], { st3 with r8 := gs1.length, r0 := gs.length, r1 := gs1.length, r2 := d }⟩ =
        some ⟨[], { st with r0 := gs.length, r1 := gs.length + 1, r2 := d + 1,
                            r7 := gs.length, r8 := gs.length + 1, r11 := gs2.length, gstk := gstkOf gs2 }⟩ := by
      simp [step1, MState.getReg, MState.setReg, st3, st2, st1, gs2, gs1]
    exact Steps.step hs1 (Steps.step hs2 (Steps.step hs3 (Steps.step hs4 (Steps.step hs5 (Steps.step hs6 (Steps.refl _))))))
  have hc := steps_append (steps_append (steps_append h1 h2) h3) h4
  have ht : 1 + (2 * wP.length + 9) + (2 * wN.length + 9) + 6 = 2 * wP.length + 2 * wN.length + 25 := by omega
  rw [ht] at hc
  refine ⟨gs.length, gs.length + 1, ?_⟩
  have hgs1_len : gs1.length = gs.length + 1 := by simp [gs1]
  simpa [List.append_assoc, gs2, gs1, hgs1_len] using hc

theorem subMaxDepth_steps (st : MState) :
    ∃ r7', Steps ⟨subMaxDepth, st⟩ 4 ⟨[], { st with r6 := max st.r2 st.r5, r7 := r7' }⟩ := by
  unfold subMaxDepth
  have hs1 : step1 ⟨[.mov .r7 .r2, .sub .r7 .r5, .ifZero .r7 [.mov .r6 .r5] [.mov .r6 .r2]], st⟩ =
      some ⟨[.sub .r7 .r5, .ifZero .r7 [.mov .r6 .r5] [.mov .r6 .r2]], { st with r7 := st.r2 }⟩ := rfl
  have hs2 : step1 ⟨[.sub .r7 .r5, .ifZero .r7 [.mov .r6 .r5] [.mov .r6 .r2]], { st with r7 := st.r2 }⟩ =
      some ⟨[.ifZero .r7 [.mov .r6 .r5] [.mov .r6 .r2]], { st with r7 := st.r2 - st.r5 }⟩ := rfl
  refine ⟨st.r2 - st.r5, ?_⟩
  cases hsub : st.r2 - st.r5 with
  | zero =>
    have hmax : max st.r2 st.r5 = st.r5 := Nat.max_eq_right (by omega)
    have hs2' : step1 ⟨[.sub .r7 .r5, .ifZero .r7 [.mov .r6 .r5] [.mov .r6 .r2]], { st with r7 := st.r2 }⟩ =
        some ⟨[.ifZero .r7 [.mov .r6 .r5] [.mov .r6 .r2]], { st with r7 := 0 }⟩ := by rw [← hsub]; exact hs2
    have hs3 : step1 ⟨[.ifZero .r7 [.mov .r6 .r5] [.mov .r6 .r2]], { st with r7 := 0 }⟩ =
        some ⟨[.mov .r6 .r5], { st with r7 := 0 }⟩ := rfl
    have hs4 : step1 ⟨[.mov .r6 .r5], { st with r7 := 0 }⟩ =
        some ⟨[], { st with r6 := max st.r2 st.r5, r7 := 0 }⟩ := by
      simp [step1, MState.getReg, MState.setReg, hmax]
    exact Steps.step hs1 (Steps.step hs2' (Steps.step hs3 (Steps.step hs4 (Steps.refl _))))
  | succ k =>
    have hmax : max st.r2 st.r5 = st.r2 := Nat.max_eq_left (by omega)
    have hs2' : step1 ⟨[.sub .r7 .r5, .ifZero .r7 [.mov .r6 .r5] [.mov .r6 .r2]], { st with r7 := st.r2 }⟩ =
        some ⟨[.ifZero .r7 [.mov .r6 .r5] [.mov .r6 .r2]], { st with r7 := k + 1 }⟩ := by rw [← hsub]; exact hs2
    have hs3 : step1 ⟨[.ifZero .r7 [.mov .r6 .r5] [.mov .r6 .r2]], { st with r7 := k + 1 }⟩ =
        some ⟨[.mov .r6 .r2], { st with r7 := k + 1 }⟩ := rfl
    have hs4 : step1 ⟨[.mov .r6 .r2], { st with r7 := k + 1 }⟩ =
        some ⟨[], { st with r6 := max st.r2 st.r5, r7 := k + 1 }⟩ := by
      simp [step1, MState.getReg, MState.setReg, hmax]
    exact Steps.step hs1 (Steps.step hs2' (Steps.step hs3 (Steps.step hs4 (Steps.refl _))))

private theorem subPadU_loop_steps :
    ∀ (k : Nat) (gs : List LayerGate) (u : Reg) (st : MState),
      st.r0 = u.pos → st.r1 = u.neg → st.r2 = u.dep → st.r7 = k →
      st.r11 = gs.length → st.gstk = gstkOf gs →
      let res := bPadDiff gs u k
      ∃ r8', Steps ⟨[.whileNz .r7 ([.dec .r7] ++ emitWordRegs [.r0] ++ emitWordRegs [.r1] ++
                     [.mov .r1 .r11, .dec .r1, .mov .r0 .r1, .dec .r0, .inc .r2])], st⟩
        (29 * k + 1)
        ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                       r7 := 0, r8 := r8', r11 := res.1.length, gstk := gstkOf res.1 }⟩
  | 0, gs, u, st, h0, h1, h2, h7, h11, hgstk => by
    refine ⟨st.r8, steps_one ?_⟩
    simp only [bPadDiff, step1, MState.getReg, h7]
    cases st; simp_all
  | k + 1, gs, u, st, h0, h1, h2, h7, h11, hgstk => by
    let body : Prog := [.dec .r7] ++ emitWordRegs [.r0] ++ emitWordRegs [.r1] ++
                       [.mov .r1 .r11, .dec .r1, .mov .r0 .r1, .dec .r0, .inc .r2]
    let wLoop : Instr := .whileNz .r7 body
    have hs1 : step1 ⟨[wLoop], st⟩ = some ⟨body ++ [wLoop], st⟩ := by
      simp [wLoop, step1, MState.getReg, h7]
    have hdec : Steps ⟨[.dec .r7], st⟩ 1 ⟨[], { st with r7 := k }⟩ := by
      refine steps_one ?_; simp [step1, MState.getReg, MState.setReg, h7]
    let st1 : MState := { st with r7 := k }
    have hem1 := emitWordRegs_steps [.r0] (by decide) gs st1 h11 hgstk
    let gs1 := gs ++ [.lWord [u.pos]]
    have hst1_map : [RegId.r0].map st1.getReg = [u.pos] := by simp [st1, MState.getReg, h0]
    rw [hst1_map] at hem1
    let st2 : MState := { st1 with r8 := 1, r11 := gs1.length, gstk := gstkOf gs1 }
    have hst2_eq : { st1 with r8 := [RegId.r0].length, r11 := gs.length + 1, gstk := gstkOf gs1 } = st2 := by
      simp [st2, gs1]
    rw [hst2_eq] at hem1
    have hem2 := emitWordRegs_steps [.r1] (by decide) gs1 st2 rfl rfl
    have hst2_map : [RegId.r1].map st2.getReg = [u.neg] := by simp [st2, st1, MState.getReg, h1]
    rw [hst2_map] at hem2
    let gs2 := gs1 ++ [.lWord [u.neg]]
    let st3 : MState := { st2 with r8 := 1, r11 := gs1.length + 1, gstk := gstkOf gs2 }
    have hst3_eq : { st2 with r8 := [RegId.r1].length, r11 := gs1.length + 1, gstk := gstkOf gs2 } = st3 := rfl
    rw [hst3_eq] at hem2
    have htail : Steps ⟨[.mov .r1 .r11, .dec .r1, .mov .r0 .r1, .dec .r0, .inc .r2], st3⟩ 5
        ⟨[], { st with r0 := gs.length, r1 := gs.length + 1, r2 := u.dep + 1,
                       r7 := k, r8 := 1, r11 := gs2.length, gstk := gstkOf gs2 }⟩ := by
      have s1 : step1 ⟨[.mov .r1 .r11, .dec .r1, .mov .r0 .r1, .dec .r0, .inc .r2], st3⟩ =
          some ⟨[.dec .r1, .mov .r0 .r1, .dec .r0, .inc .r2], { st3 with r1 := gs1.length + 1 }⟩ := rfl
      have s2 : step1 ⟨[.dec .r1, .mov .r0 .r1, .dec .r0, .inc .r2], { st3 with r1 := gs1.length + 1 }⟩ =
          some ⟨[.mov .r0 .r1, .dec .r0, .inc .r2], { st3 with r1 := gs1.length }⟩ := rfl
      have s3 : step1 ⟨[.mov .r0 .r1, .dec .r0, .inc .r2], { st3 with r1 := gs1.length }⟩ =
          some ⟨[.dec .r0, .inc .r2], { st3 with r1 := gs1.length, r0 := gs1.length }⟩ := rfl
      have s4 : step1 ⟨[.dec .r0, .inc .r2], { st3 with r1 := gs1.length, r0 := gs1.length }⟩ =
          some ⟨[.inc .r2], { st3 with r1 := gs1.length, r0 := gs.length }⟩ := by
        simp [step1, MState.getReg, MState.setReg, gs1]
      have s5 : step1 ⟨[.inc .r2], { st3 with r1 := gs1.length, r0 := gs.length }⟩ =
          some ⟨[], { st with r0 := gs.length, r1 := gs.length + 1, r2 := u.dep + 1,
                              r7 := k, r8 := 1, r11 := gs2.length, gstk := gstkOf gs2 }⟩ := by
        have h1l : gs1.length = gs.length + 1 := by simp [gs1]
        have h2l : gs2.length = gs1.length + 1 := by simp [gs2]
        simp only [step1, MState.getReg, MState.setReg, st3, st2, st1, h2, h1l, h2l]
      exact Steps.step s1 (Steps.step s2 (Steps.step s3 (Steps.step s4 (Steps.step s5 (Steps.refl _)))))
    have hbody := steps_append (steps_append (steps_append hdec hem1) hem2) htail
    let u1 : Reg := ⟨gs.length, gs.length + 1, u.dep + 1⟩
    let stNext : MState := { st with r0 := u1.pos, r1 := u1.neg, r2 := u1.dep,
                                     r7 := k, r8 := 1, r11 := gs2.length, gstk := gstkOf gs2 }
    rcases subPadU_loop_steps k gs2 u1 stNext rfl rfl rfl rfl rfl rfl with ⟨r8', hih⟩
    have hstep_full := Steps.step hs1 (steps_append (by simpa [body, List.append_assoc] using hbody) hih)
    have hpad : bPadDiff gs u (k + 1) = bPadDiff gs2 u1 k := by
      rw [bPadDiff]; unfold bPadStep bEmit; simp [gs2, gs1, u1]
    have harith : 28 + (29 * k + 1) + 1 = 29 * (k + 1) + 1 := by omega
    rw [harith] at hstep_full
    refine ⟨r8', ?_⟩
    rw [hpad]
    exact hstep_full

theorem subPadU_steps (gs : List LayerGate) (u : Reg) (d : Nat) (st : MState)
    (h0 : st.r0 = u.pos) (h1 : st.r1 = u.neg) (h2 : st.r2 = u.dep)
    (h6 : st.r6 = d) (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs) :
    let res := bPadTo gs u d
    ∃ r7' r8', Steps ⟨subPadU, st⟩ (29 * (d - u.dep) + 3)
      ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                     r7 := r7', r8 := r8', r11 := res.1.length, gstk := gstkOf res.1 }⟩ := by
  unfold subPadU bPadTo
  have s1 : step1 ⟨[.mov .r7 .r6, .sub .r7 .r2,
    .whileNz .r7 ([.dec .r7] ++ emitWordRegs [.r0] ++ emitWordRegs [.r1] ++
      [.mov .r1 .r11, .dec .r1, .mov .r0 .r1, .dec .r0, .inc .r2])], st⟩ =
    some ⟨[.sub .r7 .r2,
      .whileNz .r7 ([.dec .r7] ++ emitWordRegs [.r0] ++ emitWordRegs [.r1] ++
        [.mov .r1 .r11, .dec .r1, .mov .r0 .r1, .dec .r0, .inc .r2])], { st with r7 := d }⟩ := by
    simp [step1, MState.getReg, MState.setReg, h6]
  have s2 : step1 ⟨[.sub .r7 .r2,
      .whileNz .r7 ([.dec .r7] ++ emitWordRegs [.r0] ++ emitWordRegs [.r1] ++
        [.mov .r1 .r11, .dec .r1, .mov .r0 .r1, .dec .r0, .inc .r2])], { st with r7 := d }⟩ =
    some ⟨[.whileNz .r7 ([.dec .r7] ++ emitWordRegs [.r0] ++ emitWordRegs [.r1] ++
      [.mov .r1 .r11, .dec .r1, .mov .r0 .r1, .dec .r0, .inc .r2])], { st with r7 := d - u.dep }⟩ := by
    simp [step1, MState.getReg, MState.setReg, h2]
  rcases subPadU_loop_steps (d - u.dep) gs u { st with r7 := d - u.dep } h0 h1 h2 rfl h11 hgstk with ⟨r8', hlp⟩
  refine ⟨0, r8', ?_⟩
  have hcomb := Steps.step s1 (Steps.step s2 hlp)
  have ht : 29 * (d - u.dep) + 1 + 1 + 1 = 29 * (d - u.dep) + 3 := by omega
  rw [ht] at hcomb
  exact hcomb

private theorem subPadV_loop_steps :
    ∀ (k : Nat) (gs : List LayerGate) (v : Reg) (st : MState),
      st.r3 = v.pos → st.r4 = v.neg → st.r5 = v.dep → st.r7 = k →
      st.r11 = gs.length → st.gstk = gstkOf gs →
      let res := bPadDiff gs v k
      ∃ r8', Steps ⟨[.whileNz .r7 ([.dec .r7] ++ emitWordRegs [.r3] ++ emitWordRegs [.r4] ++
                     [.mov .r4 .r11, .dec .r4, .mov .r3 .r4, .dec .r3, .inc .r5])], st⟩
        (29 * k + 1)
        ⟨[], { st with r3 := res.2.pos, r4 := res.2.neg, r5 := res.2.dep,
                       r7 := 0, r8 := r8', r11 := res.1.length, gstk := gstkOf res.1 }⟩
  | 0, gs, v, st, h3, h4, h5, h7, h11, hgstk => by
    refine ⟨st.r8, steps_one ?_⟩
    simp only [bPadDiff, step1, MState.getReg, h7]
    cases st; simp_all
  | k + 1, gs, v, st, h3, h4, h5, h7, h11, hgstk => by
    let body : Prog := [.dec .r7] ++ emitWordRegs [.r3] ++ emitWordRegs [.r4] ++
                       [.mov .r4 .r11, .dec .r4, .mov .r3 .r4, .dec .r3, .inc .r5]
    let wLoop : Instr := .whileNz .r7 body
    have hs1 : step1 ⟨[wLoop], st⟩ = some ⟨body ++ [wLoop], st⟩ := by
      simp [wLoop, step1, MState.getReg, h7]
    have hdec : Steps ⟨[.dec .r7], st⟩ 1 ⟨[], { st with r7 := k }⟩ := by
      refine steps_one ?_; simp [step1, MState.getReg, MState.setReg, h7]
    let st1 : MState := { st with r7 := k }
    have hem1 := emitWordRegs_steps [.r3] (by decide) gs st1 h11 hgstk
    let gs1 := gs ++ [.lWord [v.pos]]
    have hst1_map : [RegId.r3].map st1.getReg = [v.pos] := by simp [st1, MState.getReg, h3]
    rw [hst1_map] at hem1
    let st2 : MState := { st1 with r8 := 1, r11 := gs1.length, gstk := gstkOf gs1 }
    have hst2_eq : { st1 with r8 := [RegId.r3].length, r11 := gs.length + 1, gstk := gstkOf gs1 } = st2 := by
      simp [st2, gs1]
    rw [hst2_eq] at hem1
    have hem2 := emitWordRegs_steps [.r4] (by decide) gs1 st2 rfl rfl
    have hst2_map : [RegId.r4].map st2.getReg = [v.neg] := by simp [st2, st1, MState.getReg, h4]
    rw [hst2_map] at hem2
    let gs2 := gs1 ++ [.lWord [v.neg]]
    let st3 : MState := { st2 with r8 := 1, r11 := gs1.length + 1, gstk := gstkOf gs2 }
    have hst3_eq : { st2 with r8 := [RegId.r4].length, r11 := gs1.length + 1, gstk := gstkOf gs2 } = st3 := rfl
    rw [hst3_eq] at hem2
    have htail : Steps ⟨[.mov .r4 .r11, .dec .r4, .mov .r3 .r4, .dec .r3, .inc .r5], st3⟩ 5
        ⟨[], { st with r3 := gs.length, r4 := gs.length + 1, r5 := v.dep + 1,
                       r7 := k, r8 := 1, r11 := gs2.length, gstk := gstkOf gs2 }⟩ := by
      have s1 : step1 ⟨[.mov .r4 .r11, .dec .r4, .mov .r3 .r4, .dec .r3, .inc .r5], st3⟩ =
          some ⟨[.dec .r4, .mov .r3 .r4, .dec .r3, .inc .r5], { st3 with r4 := gs1.length + 1 }⟩ := rfl
      have s2 : step1 ⟨[.dec .r4, .mov .r3 .r4, .dec .r3, .inc .r5], { st3 with r4 := gs1.length + 1 }⟩ =
          some ⟨[.mov .r3 .r4, .dec .r3, .inc .r5], { st3 with r4 := gs1.length }⟩ := rfl
      have s3 : step1 ⟨[.mov .r3 .r4, .dec .r3, .inc .r5], { st3 with r4 := gs1.length }⟩ =
          some ⟨[.dec .r3, .inc .r5], { st3 with r4 := gs1.length, r3 := gs1.length }⟩ := rfl
      have s4 : step1 ⟨[.dec .r3, .inc .r5], { st3 with r4 := gs1.length, r3 := gs1.length }⟩ =
          some ⟨[.inc .r5], { st3 with r4 := gs1.length, r3 := gs.length }⟩ := by
        simp [step1, MState.getReg, MState.setReg, gs1]
      have s5 : step1 ⟨[.inc .r5], { st3 with r4 := gs1.length, r3 := gs.length }⟩ =
          some ⟨[], { st with r3 := gs.length, r4 := gs.length + 1, r5 := v.dep + 1,
                              r7 := k, r8 := 1, r11 := gs2.length, gstk := gstkOf gs2 }⟩ := by
        have h1l : gs1.length = gs.length + 1 := by simp [gs1]
        have h2l : gs2.length = gs1.length + 1 := by simp [gs2]
        simp only [step1, MState.getReg, MState.setReg, st3, st2, st1, h5, h1l, h2l]
      exact Steps.step s1 (Steps.step s2 (Steps.step s3 (Steps.step s4 (Steps.step s5 (Steps.refl _)))))
    have hbody := steps_append (steps_append (steps_append hdec hem1) hem2) htail
    let v1 : Reg := ⟨gs.length, gs.length + 1, v.dep + 1⟩
    let stNext : MState := { st with r3 := v1.pos, r4 := v1.neg, r5 := v1.dep,
                                     r7 := k, r8 := 1, r11 := gs2.length, gstk := gstkOf gs2 }
    rcases subPadV_loop_steps k gs2 v1 stNext rfl rfl rfl rfl rfl rfl with ⟨r8', hih⟩
    have hstep_full := Steps.step hs1 (steps_append (by simpa [body, List.append_assoc] using hbody) hih)
    have hpad : bPadDiff gs v (k + 1) = bPadDiff gs2 v1 k := by
      rw [bPadDiff]; unfold bPadStep bEmit; simp [gs2, gs1, v1]
    have harith : 28 + (29 * k + 1) + 1 = 29 * (k + 1) + 1 := by omega
    rw [harith] at hstep_full
    refine ⟨r8', ?_⟩
    rw [hpad]
    exact hstep_full

theorem subPadV_steps (gs : List LayerGate) (v : Reg) (d : Nat) (st : MState)
    (h3 : st.r3 = v.pos) (h4 : st.r4 = v.neg) (h5 : st.r5 = v.dep)
    (h6 : st.r6 = d) (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs) :
    let res := bPadTo gs v d
    ∃ r7' r8', Steps ⟨subPadV, st⟩ (29 * (d - v.dep) + 3)
      ⟨[], { st with r3 := res.2.pos, r4 := res.2.neg, r5 := res.2.dep,
                     r7 := r7', r8 := r8', r11 := res.1.length, gstk := gstkOf res.1 }⟩ := by
  unfold subPadV bPadTo
  have s1 : step1 ⟨[.mov .r7 .r6, .sub .r7 .r5,
    .whileNz .r7 ([.dec .r7] ++ emitWordRegs [.r3] ++ emitWordRegs [.r4] ++
      [.mov .r4 .r11, .dec .r4, .mov .r3 .r4, .dec .r3, .inc .r5])], st⟩ =
    some ⟨[.sub .r7 .r5,
      .whileNz .r7 ([.dec .r7] ++ emitWordRegs [.r3] ++ emitWordRegs [.r4] ++
        [.mov .r4 .r11, .dec .r4, .mov .r3 .r4, .dec .r3, .inc .r5])], { st with r7 := d }⟩ := by
    simp [step1, MState.getReg, MState.setReg, h6]
  have s2 : step1 ⟨[.sub .r7 .r5,
      .whileNz .r7 ([.dec .r7] ++ emitWordRegs [.r3] ++ emitWordRegs [.r4] ++
        [.mov .r4 .r11, .dec .r4, .mov .r3 .r4, .dec .r3, .inc .r5])], { st with r7 := d }⟩ =
    some ⟨[.whileNz .r7 ([.dec .r7] ++ emitWordRegs [.r3] ++ emitWordRegs [.r4] ++
      [.mov .r4 .r11, .dec .r4, .mov .r3 .r4, .dec .r3, .inc .r5])], { st with r7 := d - v.dep }⟩ := by
    simp [step1, MState.getReg, MState.setReg, h5]
  rcases subPadV_loop_steps (d - v.dep) gs v { st with r7 := d - v.dep } h3 h4 h5 rfl h11 hgstk with ⟨r8', hlp⟩
  refine ⟨0, r8', ?_⟩
  have hcomb := Steps.step s1 (Steps.step s2 hlp)
  have ht : 29 * (d - v.dep) + 1 + 1 + 1 = 29 * (d - v.dep) + 3 := by omega
  rw [ht] at hcomb
  exact hcomb

-- Unified helper for `subComp`, `subConj`, `subComm`, `subRepeatStep`
private theorem subBinaryWordOp_steps (wP wN : List RegId)
    (hP : ∀ r ∈ wP, r ≠ .r7 ∧ r ≠ .r8 ∧ r ≠ .r11)
    (hN : ∀ r ∈ wN, r ≠ .r7 ∧ r ≠ .r8 ∧ r ≠ .r11)
    (hwLen : wP.length ≤ 4 ∧ wN.length ≤ 4)
    (gs : List LayerGate) (u v : Reg) (st : MState)
    (h0 : st.r0 = u.pos) (h1 : st.r1 = u.neg) (h2 : st.r2 = u.dep)
    (h3 : st.r3 = v.pos) (h4 : st.r4 = v.neg) (h5 : st.r5 = v.dep)
    (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs) :
    let d := max u.dep v.dep
    let p1 := bPadTo gs u d
    let p2 := bPadTo p1.1 v d
    let st2 : MState := { st with r0 := p1.2.pos, r1 := p1.2.neg, r2 := p1.2.dep,
                                  r3 := p2.2.pos, r4 := p2.2.neg, r5 := p2.2.dep,
                                  r6 := d, r11 := p2.1.length, gstk := gstkOf p2.1 }
    let res := bPairWord p2.1 d (wP.map st2.getReg) (wN.map st2.getReg)
    ∃ t r3' r4' r5' r6' r7' r8', t ≤ 29 * d + 51 ∧
      Steps ⟨subMaxDepth ++ subPadU ++ subPadV ++ subPairWord wP wN, st⟩ t
        ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                       r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                       r11 := res.1.length, gstk := gstkOf res.1 }⟩ := by
  dsimp only
  let d := max u.dep v.dep
  let p1 := bPadTo gs u d
  let p2 := bPadTo p1.1 v d
  rcases subMaxDepth_steps st with ⟨r7a, sMax⟩
  have hmax_eq : max st.r2 st.r5 = d := by rw [h2, h5]
  rw [hmax_eq] at sMax
  let st1 : MState := { st with r6 := d, r7 := r7a }
  rcases subPadU_steps gs u d st1 h0 h1 h2 rfl h11 hgstk with ⟨r7b, r8b, sPadU⟩
  let st1b : MState := { st1 with r0 := p1.2.pos, r1 := p1.2.neg, r2 := p1.2.dep,
                                  r7 := r7b, r8 := r8b, r11 := p1.1.length, gstk := gstkOf p1.1 }
  rcases subPadV_steps p1.1 v d st1b h3 h4 h5 rfl rfl rfl with ⟨r7c, r8c, sPadV⟩
  let st2c : MState := { st1b with r3 := p2.2.pos, r4 := p2.2.neg, r5 := p2.2.dep,
                                   r7 := r7c, r8 := r8c, r11 := p2.1.length, gstk := gstkOf p2.1 }
  rcases subPairWord_steps wP wN hP hN p2.1 d st2c rfl rfl rfl with ⟨r7d, r8d, sPair⟩
  let st2 : MState := { st with r0 := p1.2.pos, r1 := p1.2.neg, r2 := p1.2.dep,
                                r3 := p2.2.pos, r4 := p2.2.neg, r5 := p2.2.dep,
                                r6 := d, r11 := p2.1.length, gstk := gstkOf p2.1 }
  have hmapP : wP.map st2c.getReg = wP.map st2.getReg := by
    apply List.map_congr_left; intro r hr
    rcases hP r hr with ⟨h7, h8, _⟩
    cases r <;> first | rfl | exact False.elim (h7 rfl) | exact False.elim (h8 rfl)
  have hmapN : wN.map st2c.getReg = wN.map st2.getReg := by
    apply List.map_congr_left; intro r hr
    rcases hN r hr with ⟨h7, h8, _⟩
    cases r <;> first | rfl | exact False.elim (h7 rfl) | exact False.elim (h8 rfl)
  rw [hmapP, hmapN] at sPair
  have hc := steps_append (steps_append (steps_append sMax sPadU) sPadV) sPair
  refine ⟨4 + (29 * (d - u.dep) + 3) + (29 * (d - v.dep) + 3) + (2 * wP.length + 2 * wN.length + 25),
    p2.2.pos, p2.2.neg, p2.2.dep, d, r7d, r8d, ?_, ?_⟩
  · have hd_min : (d - u.dep) + (d - v.dep) ≤ d := by omega
    omega
  · simpa [st2c, st1b, st1, List.append_assoc] using hc

theorem subComp_steps (gs : List LayerGate) (u v : Reg) (st : MState)
    (h0 : st.r0 = u.pos) (h1 : st.r1 = u.neg) (h2 : st.r2 = u.dep)
    (h3 : st.r3 = v.pos) (h4 : st.r4 = v.neg) (h5 : st.r5 = v.dep)
    (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs) :
    let res := bComp gs u v
    ∃ t r3' r4' r5' r6' r7' r8', t ≤ 29 * max u.dep v.dep + 51 ∧
      Steps ⟨subComp, st⟩ t
        ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                       r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                       r11 := res.1.length, gstk := gstkOf res.1 }⟩ := by
  unfold subComp bComp
  exact subBinaryWordOp_steps [.r0, .r3] [.r4, .r1]
    (by decide) (by decide) (by decide) gs u v st h0 h1 h2 h3 h4 h5 h11 hgstk

theorem subConj_steps (gs : List LayerGate) (u v : Reg) (st : MState)
    (h0 : st.r0 = u.pos) (h1 : st.r1 = u.neg) (h2 : st.r2 = u.dep)
    (h3 : st.r3 = v.pos) (h4 : st.r4 = v.neg) (h5 : st.r5 = v.dep)
    (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs) :
    let res := bConj gs u v
    ∃ t r3' r4' r5' r6' r7' r8', t ≤ 29 * max u.dep v.dep + 51 ∧
      Steps ⟨subConj, st⟩ t
        ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                       r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                       r11 := res.1.length, gstk := gstkOf res.1 }⟩ := by
  unfold subConj bConj
  exact subBinaryWordOp_steps [.r4, .r0, .r3] [.r4, .r1, .r3]
    (by decide) (by decide) (by decide) gs u v st h0 h1 h2 h3 h4 h5 h11 hgstk

theorem subComm_steps (gs : List LayerGate) (u v : Reg) (st : MState)
    (h0 : st.r0 = u.pos) (h1 : st.r1 = u.neg) (h2 : st.r2 = u.dep)
    (h3 : st.r3 = v.pos) (h4 : st.r4 = v.neg) (h5 : st.r5 = v.dep)
    (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs) :
    let res := bComm gs u v
    ∃ t r3' r4' r5' r6' r7' r8', t ≤ 29 * max u.dep v.dep + 51 ∧
      Steps ⟨subComm, st⟩ t
        ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                       r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                       r11 := res.1.length, gstk := gstkOf res.1 }⟩ := by
  unfold subComm bComm
  exact subBinaryWordOp_steps [.r1, .r4, .r0, .r3] [.r4, .r1, .r3, .r0]
    (by decide) (by decide) (by decide) gs u v st h0 h1 h2 h3 h4 h5 h11 hgstk

theorem subRepeatStep_steps (gs : List LayerGate) (u p : Reg) (st : MState)
    (h0 : st.r0 = u.pos) (h1 : st.r1 = u.neg) (h2 : st.r2 = u.dep)
    (h3 : st.r3 = p.pos) (h4 : st.r4 = p.neg) (h5 : st.r5 = p.dep)
    (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs) :
    let res := bRepeatStep gs u p
    ∃ t r3' r4' r5' r6' r7' r8', t ≤ 29 * max u.dep p.dep + 51 ∧
      Steps ⟨subRepeatStep, st⟩ t
        ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                       r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                       r11 := res.1.length, gstk := gstkOf res.1 }⟩ := by
  unfold subRepeatStep bRepeatStep
  exact subBinaryWordOp_steps [.r0, .r4, .r0, .r3] [.r4, .r1, .r3, .r1]
    (by decide) (by decide) (by decide) gs u p st h0 h1 h2 h3 h4 h5 h11 hgstk

-- Memory load/store & stack push/pop step lemmas
theorem loadRegAtImm_r012_steps (addr : Nat) (r : Reg) (st : MState) (hm : memHasReg st.mem addr r) :
    Steps ⟨loadRegAtImm addr .r0 .r1 .r2, st⟩ (addr + 6)
      ⟨[], { st with r0 := r.pos, r1 := r.neg, r2 := r.dep, r8 := addr + 2 }⟩ := by
  unfold loadRegAtImm
  have s0 := setImm_steps .r8 addr st
  have st0 : st.setReg .r8 addr = { st with r8 := addr } := rfl
  rw [st0] at s0
  have s1 : Steps ⟨[.load .r0 .r8, .inc .r8, .load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r8 := addr }⟩ 5
      ⟨[], { st with r0 := r.pos, r1 := r.neg, r2 := r.dep, r8 := addr + 2 }⟩ := by
    have a1 : step1 ⟨[.load .r0 .r8, .inc .r8, .load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r8 := addr }⟩ =
        some ⟨[.inc .r8, .load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r0 := r.pos, r8 := addr }⟩ := by
      simp only [step1, MState.getReg, MState.setReg, hm.1]
    have a2 : step1 ⟨[.inc .r8, .load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r0 := r.pos, r8 := addr }⟩ =
        some ⟨[.load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r0 := r.pos, r8 := addr + 1 }⟩ := rfl
    have a3 : step1 ⟨[.load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r0 := r.pos, r8 := addr + 1 }⟩ =
        some ⟨[.inc .r8, .load .r2 .r8], { st with r0 := r.pos, r1 := r.neg, r8 := addr + 1 }⟩ := by
      simp only [step1, MState.getReg, MState.setReg, hm.2.1]
    have a4 : step1 ⟨[.inc .r8, .load .r2 .r8], { st with r0 := r.pos, r1 := r.neg, r8 := addr + 1 }⟩ =
        some ⟨[.load .r2 .r8], { st with r0 := r.pos, r1 := r.neg, r8 := addr + 2 }⟩ := rfl
    have a5 : step1 ⟨[.load .r2 .r8], { st with r0 := r.pos, r1 := r.neg, r8 := addr + 2 }⟩ =
        some ⟨[], { st with r0 := r.pos, r1 := r.neg, r2 := r.dep, r8 := addr + 2 }⟩ := by
      simp only [step1, MState.getReg, MState.setReg, hm.2.2]
    exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.step a5 (Steps.refl _)))))
  have ht : addr + 1 + 5 = addr + 6 := by omega
  rw [← ht]; exact steps_append s0 s1

theorem loadRegAtImm_r102_steps (addr : Nat) (r : Reg) (st : MState) (hm : memHasReg st.mem addr r) :
    Steps ⟨loadRegAtImm addr .r1 .r0 .r2, st⟩ (addr + 6)
      ⟨[], { st with r0 := r.neg, r1 := r.pos, r2 := r.dep, r8 := addr + 2 }⟩ := by
  unfold loadRegAtImm
  have s0 := setImm_steps .r8 addr st
  have st0 : st.setReg .r8 addr = { st with r8 := addr } := rfl
  rw [st0] at s0
  have s1 : Steps ⟨[.load .r1 .r8, .inc .r8, .load .r0 .r8, .inc .r8, .load .r2 .r8], { st with r8 := addr }⟩ 5
      ⟨[], { st with r0 := r.neg, r1 := r.pos, r2 := r.dep, r8 := addr + 2 }⟩ := by
    have a1 : step1 ⟨[.load .r1 .r8, .inc .r8, .load .r0 .r8, .inc .r8, .load .r2 .r8], { st with r8 := addr }⟩ =
        some ⟨[.inc .r8, .load .r0 .r8, .inc .r8, .load .r2 .r8], { st with r1 := r.pos, r8 := addr }⟩ := by
      simp only [step1, MState.getReg, MState.setReg, hm.1]
    have a2 : step1 ⟨[.inc .r8, .load .r0 .r8, .inc .r8, .load .r2 .r8], { st with r1 := r.pos, r8 := addr }⟩ =
        some ⟨[.load .r0 .r8, .inc .r8, .load .r2 .r8], { st with r1 := r.pos, r8 := addr + 1 }⟩ := rfl
    have a3 : step1 ⟨[.load .r0 .r8, .inc .r8, .load .r2 .r8], { st with r1 := r.pos, r8 := addr + 1 }⟩ =
        some ⟨[.inc .r8, .load .r2 .r8], { st with r0 := r.neg, r1 := r.pos, r8 := addr + 1 }⟩ := by
      simp only [step1, MState.getReg, MState.setReg, hm.2.1]
    have a4 : step1 ⟨[.inc .r8, .load .r2 .r8], { st with r0 := r.neg, r1 := r.pos, r8 := addr + 1 }⟩ =
        some ⟨[.load .r2 .r8], { st with r0 := r.neg, r1 := r.pos, r8 := addr + 2 }⟩ := rfl
    have a5 : step1 ⟨[.load .r2 .r8], { st with r0 := r.neg, r1 := r.pos, r8 := addr + 2 }⟩ =
        some ⟨[], { st with r0 := r.neg, r1 := r.pos, r2 := r.dep, r8 := addr + 2 }⟩ := by
      simp only [step1, MState.getReg, MState.setReg, hm.2.2]
    exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.step a5 (Steps.refl _)))))
  have ht : addr + 1 + 5 = addr + 6 := by omega
  rw [← ht]; exact steps_append s0 s1

theorem loadRegAtImm_r345_steps (addr : Nat) (r : Reg) (st : MState) (hm : memHasReg st.mem addr r) :
    Steps ⟨loadRegAtImm addr .r3 .r4 .r5, st⟩ (addr + 6)
      ⟨[], { st with r3 := r.pos, r4 := r.neg, r5 := r.dep, r8 := addr + 2 }⟩ := by
  unfold loadRegAtImm
  have s0 := setImm_steps .r8 addr st
  have st0 : st.setReg .r8 addr = { st with r8 := addr } := rfl
  rw [st0] at s0
  have s1 : Steps ⟨[.load .r3 .r8, .inc .r8, .load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r8 := addr }⟩ 5
      ⟨[], { st with r3 := r.pos, r4 := r.neg, r5 := r.dep, r8 := addr + 2 }⟩ := by
    have a1 : step1 ⟨[.load .r3 .r8, .inc .r8, .load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r8 := addr }⟩ =
        some ⟨[.inc .r8, .load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r3 := r.pos, r8 := addr }⟩ := by
      simp only [step1, MState.getReg, MState.setReg, hm.1]
    have a2 : step1 ⟨[.inc .r8, .load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r3 := r.pos, r8 := addr }⟩ =
        some ⟨[.load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r3 := r.pos, r8 := addr + 1 }⟩ := rfl
    have a3 : step1 ⟨[.load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r3 := r.pos, r8 := addr + 1 }⟩ =
        some ⟨[.inc .r8, .load .r5 .r8], { st with r3 := r.pos, r4 := r.neg, r8 := addr + 1 }⟩ := by
      simp only [step1, MState.getReg, MState.setReg, hm.2.1]
    have a4 : step1 ⟨[.inc .r8, .load .r5 .r8], { st with r3 := r.pos, r4 := r.neg, r8 := addr + 1 }⟩ =
        some ⟨[.load .r5 .r8], { st with r3 := r.pos, r4 := r.neg, r8 := addr + 2 }⟩ := rfl
    have a5 : step1 ⟨[.load .r5 .r8], { st with r3 := r.pos, r4 := r.neg, r8 := addr + 2 }⟩ =
        some ⟨[], { st with r3 := r.pos, r4 := r.neg, r5 := r.dep, r8 := addr + 2 }⟩ := by
      simp only [step1, MState.getReg, MState.setReg, hm.2.2]
    exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.step a5 (Steps.refl _)))))
  have ht : addr + 1 + 5 = addr + 6 := by omega
  rw [← ht]; exact steps_append s0 s1

theorem loadRegAtR7_r012_steps (addr : Nat) (r : Reg) (st : MState)
    (h7 : st.r7 = addr) (hm : memHasReg st.mem addr r) :
    Steps ⟨loadRegAtR7 .r0 .r1 .r2, st⟩ 6
      ⟨[], { st with r0 := r.pos, r1 := r.neg, r2 := r.dep, r8 := addr + 2 }⟩ := by
  unfold loadRegAtR7
  have a0 : step1 ⟨[.mov .r8 .r7, .load .r0 .r8, .inc .r8, .load .r1 .r8, .inc .r8, .load .r2 .r8], st⟩ =
      some ⟨[.load .r0 .r8, .inc .r8, .load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r8 := addr }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, h7]
  have a1 : step1 ⟨[.load .r0 .r8, .inc .r8, .load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r8 := addr }⟩ =
      some ⟨[.inc .r8, .load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r0 := r.pos, r8 := addr }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, hm.1]
  have a2 : step1 ⟨[.inc .r8, .load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r0 := r.pos, r8 := addr }⟩ =
      some ⟨[.load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r0 := r.pos, r8 := addr + 1 }⟩ := rfl
  have a3 : step1 ⟨[.load .r1 .r8, .inc .r8, .load .r2 .r8], { st with r0 := r.pos, r8 := addr + 1 }⟩ =
      some ⟨[.inc .r8, .load .r2 .r8], { st with r0 := r.pos, r1 := r.neg, r8 := addr + 1 }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, hm.2.1]
  have a4 : step1 ⟨[.inc .r8, .load .r2 .r8], { st with r0 := r.pos, r1 := r.neg, r8 := addr + 1 }⟩ =
      some ⟨[.load .r2 .r8], { st with r0 := r.pos, r1 := r.neg, r8 := addr + 2 }⟩ := rfl
  have a5 : step1 ⟨[.load .r2 .r8], { st with r0 := r.pos, r1 := r.neg, r8 := addr + 2 }⟩ =
      some ⟨[], { st with r0 := r.pos, r1 := r.neg, r2 := r.dep, r8 := addr + 2 }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, hm.2.2]
  exact Steps.step a0 (Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.step a5 (Steps.refl _))))))

theorem loadRegAtR7_r345_steps (addr : Nat) (r : Reg) (st : MState)
    (h7 : st.r7 = addr) (hm : memHasReg st.mem addr r) :
    Steps ⟨loadRegAtR7 .r3 .r4 .r5, st⟩ 6
      ⟨[], { st with r3 := r.pos, r4 := r.neg, r5 := r.dep, r8 := addr + 2 }⟩ := by
  unfold loadRegAtR7
  have a0 : step1 ⟨[.mov .r8 .r7, .load .r3 .r8, .inc .r8, .load .r4 .r8, .inc .r8, .load .r5 .r8], st⟩ =
      some ⟨[.load .r3 .r8, .inc .r8, .load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r8 := addr }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, h7]
  have a1 : step1 ⟨[.load .r3 .r8, .inc .r8, .load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r8 := addr }⟩ =
      some ⟨[.inc .r8, .load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r3 := r.pos, r8 := addr }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, hm.1]
  have a2 : step1 ⟨[.inc .r8, .load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r3 := r.pos, r8 := addr }⟩ =
      some ⟨[.load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r3 := r.pos, r8 := addr + 1 }⟩ := rfl
  have a3 : step1 ⟨[.load .r4 .r8, .inc .r8, .load .r5 .r8], { st with r3 := r.pos, r8 := addr + 1 }⟩ =
      some ⟨[.inc .r8, .load .r5 .r8], { st with r3 := r.pos, r4 := r.neg, r8 := addr + 1 }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, hm.2.1]
  have a4 : step1 ⟨[.inc .r8, .load .r5 .r8], { st with r3 := r.pos, r4 := r.neg, r8 := addr + 1 }⟩ =
      some ⟨[.load .r5 .r8], { st with r3 := r.pos, r4 := r.neg, r8 := addr + 2 }⟩ := rfl
  have a5 : step1 ⟨[.load .r5 .r8], { st with r3 := r.pos, r4 := r.neg, r8 := addr + 2 }⟩ =
      some ⟨[], { st with r3 := r.pos, r4 := r.neg, r5 := r.dep, r8 := addr + 2 }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, hm.2.2]
  exact Steps.step a0 (Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.step a5 (Steps.refl _))))))

theorem loadRegAtR7_r435_steps (addr : Nat) (r : Reg) (st : MState)
    (h7 : st.r7 = addr) (hm : memHasReg st.mem addr r) :
    Steps ⟨loadRegAtR7 .r4 .r3 .r5, st⟩ 6
      ⟨[], { st with r3 := r.neg, r4 := r.pos, r5 := r.dep, r8 := addr + 2 }⟩ := by
  unfold loadRegAtR7
  have a0 : step1 ⟨[.mov .r8 .r7, .load .r4 .r8, .inc .r8, .load .r3 .r8, .inc .r8, .load .r5 .r8], st⟩ =
      some ⟨[.load .r4 .r8, .inc .r8, .load .r3 .r8, .inc .r8, .load .r5 .r8], { st with r8 := addr }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, h7]
  have a1 : step1 ⟨[.load .r4 .r8, .inc .r8, .load .r3 .r8, .inc .r8, .load .r5 .r8], { st with r8 := addr }⟩ =
      some ⟨[.inc .r8, .load .r3 .r8, .inc .r8, .load .r5 .r8], { st with r4 := r.pos, r8 := addr }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, hm.1]
  have a2 : step1 ⟨[.inc .r8, .load .r3 .r8, .inc .r8, .load .r5 .r8], { st with r4 := r.pos, r8 := addr }⟩ =
      some ⟨[.load .r3 .r8, .inc .r8, .load .r5 .r8], { st with r4 := r.pos, r8 := addr + 1 }⟩ := rfl
  have a3 : step1 ⟨[.load .r3 .r8, .inc .r8, .load .r5 .r8], { st with r4 := r.pos, r8 := addr + 1 }⟩ =
      some ⟨[.inc .r8, .load .r5 .r8], { st with r3 := r.neg, r4 := r.pos, r8 := addr + 1 }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, hm.2.1]
  have a4 : step1 ⟨[.inc .r8, .load .r5 .r8], { st with r3 := r.neg, r4 := r.pos, r8 := addr + 1 }⟩ =
      some ⟨[.load .r5 .r8], { st with r3 := r.neg, r4 := r.pos, r8 := addr + 2 }⟩ := rfl
  have a5 : step1 ⟨[.load .r5 .r8], { st with r3 := r.neg, r4 := r.pos, r8 := addr + 2 }⟩ =
      some ⟨[], { st with r3 := r.neg, r4 := r.pos, r5 := r.dep, r8 := addr + 2 }⟩ := by
    simp only [step1, MState.getReg, MState.setReg, hm.2.2]
  exact Steps.step a0 (Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.step a5 (Steps.refl _))))))

def memStoreReg (mem : List Nat) (addr : Nat) (r : Reg) : List Nat :=
  ((mem.set addr r.pos).set (addr + 1) r.neg).set (addr + 2) r.dep

theorem memStoreReg_length (mem : List Nat) (addr : Nat) (r : Reg) :
    (memStoreReg mem addr r).length = mem.length := by
  simp [memStoreReg]

theorem memStoreReg_self (mem : List Nat) (addr : Nat) (r : Reg) (hlt : addr + 2 < mem.length) :
    memHasReg (memStoreReg mem addr r) addr r := by
  unfold memStoreReg
  have hget : ∀ (xs : List Nat) (i j v : Nat), j ≠ i → (xs.set j v).getD i 0 = xs.getD i 0 := by
    intro xs; induction xs with
    | nil => intro _ _ _ _; rfl
    | cons _ tl ih =>
      intro i j v hne
      cases j with
      | zero => cases i with | zero => exact False.elim (hne rfl) | succ _ => rfl
      | succ j' => cases i with | zero => rfl | succ i' => exact ih i' j' v (fun h => hne (congrArg Nat.succ h))
  refine ⟨?_, ?_, ?_⟩
  · rw [hget _ addr (addr + 2) r.dep (by omega), hget _ addr (addr + 1) r.neg (by omega)]
    exact list_getD_set_eq mem addr r.pos (by omega)
  · rw [hget _ (addr + 1) (addr + 2) r.dep (by omega)]
    exact list_getD_set_eq _ (addr + 1) r.neg (by simp; omega)
  · exact list_getD_set_eq _ (addr + 2) r.dep (by simp; omega)

theorem memStoreReg_disjoint {mem : List Nat} {a1 a2 : Nat} {r1 r2 : Reg}
    (hdisj : a1 + 2 < a2 ∨ a2 + 2 < a1) (h : memHasReg mem a1 r1) :
    memHasReg (memStoreReg mem a2 r2) a1 r1 := by
  unfold memStoreReg
  have h1 := memHasReg_of_set_disjoint (a2 := a2) (v := r2.pos) ⟨by omega, by omega, by omega⟩ h
  have h2 := memHasReg_of_set_disjoint (a2 := a2 + 1) (v := r2.neg) ⟨by omega, by omega, by omega⟩ h1
  exact memHasReg_of_set_disjoint (a2 := a2 + 2) (v := r2.dep) ⟨by omega, by omega, by omega⟩ h2

theorem storeRegAtImm_r012_steps (addr : Nat) (r : Reg) (st : MState)
    (h0 : st.r0 = r.pos) (h1 : st.r1 = r.neg) (h2 : st.r2 = r.dep) :
    Steps ⟨storeRegAtImm addr .r0 .r1 .r2, st⟩ (addr + 6)
      ⟨[], { st with r8 := addr + 2, mem := memStoreReg st.mem addr r }⟩ := by
  unfold storeRegAtImm memStoreReg
  have s0 := setImm_steps .r8 addr st
  have st0 : st.setReg .r8 addr = { st with r8 := addr } := rfl
  rw [st0] at s0
  have s1 : Steps ⟨[.store .r8 .r0, .inc .r8, .store .r8 .r1, .inc .r8, .store .r8 .r2], { st with r8 := addr }⟩ 5
      ⟨[], { st with r8 := addr + 2, mem := ((st.mem.set addr r.pos).set (addr + 1) r.neg).set (addr + 2) r.dep }⟩ := by
    have a1 : step1 ⟨[.store .r8 .r0, .inc .r8, .store .r8 .r1, .inc .r8, .store .r8 .r2], { st with r8 := addr }⟩ =
        some ⟨[.inc .r8, .store .r8 .r1, .inc .r8, .store .r8 .r2], { st with r8 := addr, mem := st.mem.set addr r.pos }⟩ := by
      simp [step1, MState.getReg, h0]
    have a2 : step1 ⟨[.inc .r8, .store .r8 .r1, .inc .r8, .store .r8 .r2], { st with r8 := addr, mem := st.mem.set addr r.pos }⟩ =
        some ⟨[.store .r8 .r1, .inc .r8, .store .r8 .r2], { st with r8 := addr + 1, mem := st.mem.set addr r.pos }⟩ := rfl
    have a3 : step1 ⟨[.store .r8 .r1, .inc .r8, .store .r8 .r2], { st with r8 := addr + 1, mem := st.mem.set addr r.pos }⟩ =
        some ⟨[.inc .r8, .store .r8 .r2], { st with r8 := addr + 1, mem := (st.mem.set addr r.pos).set (addr + 1) r.neg }⟩ := by
      simp [step1, MState.getReg, h1]
    have a4 : step1 ⟨[.inc .r8, .store .r8 .r2], { st with r8 := addr + 1, mem := (st.mem.set addr r.pos).set (addr + 1) r.neg }⟩ =
        some ⟨[.store .r8 .r2], { st with r8 := addr + 2, mem := (st.mem.set addr r.pos).set (addr + 1) r.neg }⟩ := rfl
    have a5 : step1 ⟨[.store .r8 .r2], { st with r8 := addr + 2, mem := (st.mem.set addr r.pos).set (addr + 1) r.neg }⟩ =
        some ⟨[], { st with r8 := addr + 2, mem := ((st.mem.set addr r.pos).set (addr + 1) r.neg).set (addr + 2) r.dep }⟩ := by
      simp [step1, MState.getReg, h2]
    exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.step a5 (Steps.refl _)))))
  have ht : addr + 1 + 5 = addr + 6 := by omega
  rw [← ht]; exact steps_append s0 s1

theorem pushRegStk_r012_steps (st : MState) :
    Steps ⟨pushRegStk .r0 .r1 .r2, st⟩ 3 ⟨[], { st with stk := st.r0 :: st.r1 :: st.r2 :: st.stk }⟩ :=
  Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _)))

theorem pushRegStk_r345_steps (st : MState) :
    Steps ⟨pushRegStk .r3 .r4 .r5, st⟩ 3 ⟨[], { st with stk := st.r3 :: st.r4 :: st.r5 :: st.stk }⟩ :=
  Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _)))

theorem popRegStk_r012_steps (a b c : Nat) (tl : List Nat) (st : MState) (hs : st.stk = a :: b :: c :: tl) :
    Steps ⟨popRegStk .r0 .r1 .r2, st⟩ 3 ⟨[], { st with r0 := a, r1 := b, r2 := c, stk := tl }⟩ := by
  unfold popRegStk
  have s1 : step1 ⟨[.popStk .stk .r0, .popStk .stk .r1, .popStk .stk .r2], st⟩ =
      some ⟨[.popStk .stk .r1, .popStk .stk .r2], { st with r0 := a, stk := b :: c :: tl }⟩ := by
    simp [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hs]
  exact Steps.step s1 (Steps.step rfl (Steps.step rfl (Steps.refl _)))

theorem popRegStk_r345_steps (a b c : Nat) (tl : List Nat) (st : MState) (hs : st.stk = a :: b :: c :: tl) :
    Steps ⟨popRegStk .r3 .r4 .r5, st⟩ 3 ⟨[], { st with r3 := a, r4 := b, r5 := c, stk := tl }⟩ := by
  unfold popRegStk
  have s1 : step1 ⟨[.popStk .stk .r3, .popStk .stk .r4, .popStk .stk .r5], st⟩ =
      some ⟨[.popStk .stk .r4, .popStk .stk .r5], { st with r3 := a, stk := b :: c :: tl }⟩ := by
    simp [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hs]
  exact Steps.step s1 (Steps.step rfl (Steps.step rfl (Steps.refl _)))

theorem popRegStk_r456_steps (a b c : Nat) (tl : List Nat) (st : MState) (hs : st.stk = a :: b :: c :: tl) :
    Steps ⟨popRegStk .r4 .r5 .r6, st⟩ 3 ⟨[], { st with r4 := a, r5 := b, r6 := c, stk := tl }⟩ := by
  unfold popRegStk
  have s1 : step1 ⟨[.popStk .stk .r4, .popStk .stk .r5, .popStk .stk .r6], st⟩ =
      some ⟨[.popStk .stk .r5, .popStk .stk .r6], { st with r4 := a, stk := b :: c :: tl }⟩ := by
    simp [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hs]
  exact Steps.step s1 (Steps.step rfl (Steps.step rfl (Steps.refl _)))

-- Composite BFLW ops: `subNeg`, `subAnd`, `subOr`
theorem subNeg_steps (gs : List LayerGate) (rT u : Reg) (st : MState)
    (h0 : st.r0 = u.pos) (h1 : st.r1 = u.neg) (h2 : st.r2 = u.dep)
    (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs)
    (hmemT : memHasReg st.mem 27 rT) :
    let res := bNeg gs rT u
    ∃ t r3' r4' r5' r6' r7' r8', t ≤ 29 * max rT.dep u.dep + 90 ∧
      Steps ⟨subNeg, st⟩ t
        ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                       r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                       r11 := res.1.length, gstk := gstkOf res.1 }⟩ := by
  unfold subNeg bNeg
  have s1 : Steps ⟨[.mov .r3 .r1, .mov .r4 .r0, .mov .r5 .r2], st⟩ 3
      ⟨[], { st with r3 := u.neg, r4 := u.pos, r5 := u.dep }⟩ := by
    have a1 : step1 ⟨[.mov .r3 .r1, .mov .r4 .r0, .mov .r5 .r2], st⟩ =
        some ⟨[.mov .r4 .r0, .mov .r5 .r2], { st with r3 := u.neg }⟩ := by
      simp [step1, MState.getReg, MState.setReg, h1]
    have a2 : step1 ⟨[.mov .r4 .r0, .mov .r5 .r2], { st with r3 := u.neg }⟩ =
        some ⟨[.mov .r5 .r2], { st with r3 := u.neg, r4 := u.pos }⟩ := by
      simp [step1, MState.getReg, MState.setReg, h0]
    have a3 : step1 ⟨[.mov .r5 .r2], { st with r3 := u.neg, r4 := u.pos }⟩ =
        some ⟨[], { st with r3 := u.neg, r4 := u.pos, r5 := u.dep }⟩ := by
      simp [step1, MState.getReg, MState.setReg, h2]
    exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.refl _)))
  let st1 : MState := { st with r3 := u.neg, r4 := u.pos, r5 := u.dep }
  have s2 := loadRegAtImm_r012_steps 27 rT st1 hmemT
  let st2 : MState := { st1 with r0 := rT.pos, r1 := rT.neg, r2 := rT.dep, r8 := 29 }
  rcases subComp_steps gs rT (bInv u) st2 rfl rfl rfl rfl rfl rfl h11 hgstk
    with ⟨tc, r3', r4', r5', r6', r7', r8', htc, s3⟩
  refine ⟨3 + 33 + tc, r3', r4', r5', r6', r7', r8', by dsimp [bInv] at htc; omega, ?_⟩
  simpa [st2, st1, List.append_assoc] using steps_append (steps_append s1 s2) s3

theorem subAnd_steps (gs : List LayerGate) (rD rBD u v : Reg) (st : MState)
    (h0 : st.r0 = u.pos) (h1 : st.r1 = u.neg) (h2 : st.r2 = u.dep)
    (h3 : st.r3 = v.pos) (h4 : st.r4 = v.neg) (h5 : st.r5 = v.dep)
    (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs)
    (hmemD : memHasReg st.mem 24 rD) (hmemBD : memHasReg st.mem 30 rBD) :
    let res := bAnd gs rD rBD u v
    let dMax := max (max u.dep rD.dep) (max v.dep rBD.dep)
    ∃ t r3' r4' r5' r6' r7' r8', t ≤ 100 * dMax + 300 ∧
      Steps ⟨subAnd, st⟩ t
        ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                       r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                       r11 := res.1.length, gstk := gstkOf res.1 }⟩ := by
  dsimp only
  unfold subAnd bAnd; dsimp only
  let pA := bConj gs u rD
  let pB := bConj pA.1 v rBD
  have s1 := pushRegStk_r345_steps st
  let st1 : MState := { st with stk := v.pos :: v.neg :: v.dep :: st.stk }
  have hst1 : { st with stk := st.r3 :: st.r4 :: st.r5 :: st.stk } = st1 := by simp [st1, h3, h4, h5]
  rw [hst1] at s1
  have s2 := loadRegAtImm_r345_steps 24 rD st1 hmemD
  let st2 : MState := { st1 with r3 := rD.pos, r4 := rD.neg, r5 := rD.dep, r8 := 26 }
  rcases subConj_steps gs u rD st2 h0 h1 h2 rfl rfl rfl h11 hgstk
    with ⟨t1, r3a, r4a, r5a, r6a, r7a, r8a, ht1, s3⟩
  let st3 : MState := { st2 with r0 := pA.2.pos, r1 := pA.2.neg, r2 := pA.2.dep,
                                 r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                 r11 := pA.1.length, gstk := gstkOf pA.1 }
  have s4 := popRegStk_r345_steps v.pos v.neg v.dep st.stk st3 rfl
  let st4 : MState := { st3 with r3 := v.pos, r4 := v.neg, r5 := v.dep, stk := st.stk }
  have s5 := pushRegStk_r012_steps st4
  let st5 : MState := { st4 with stk := pA.2.pos :: pA.2.neg :: pA.2.dep :: st.stk }
  have s6 : Steps ⟨[.mov .r0 .r3, .mov .r1 .r4, .mov .r2 .r5], st5⟩ 3
      ⟨[], { st5 with r0 := v.pos, r1 := v.neg, r2 := v.dep }⟩ :=
    Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _)))
  let st6 : MState := { st5 with r0 := v.pos, r1 := v.neg, r2 := v.dep }
  have s7 := loadRegAtImm_r345_steps 30 rBD st6 hmemBD
  let st7 : MState := { st6 with r3 := rBD.pos, r4 := rBD.neg, r5 := rBD.dep, r8 := 32 }
  rcases subConj_steps pA.1 v rBD st7 rfl rfl rfl rfl rfl rfl rfl rfl
    with ⟨t2, r3b, r4b, r5b, r6b, r7b, r8b, ht2, s8⟩
  let st8 : MState := { st7 with r0 := pB.2.pos, r1 := pB.2.neg, r2 := pB.2.dep,
                                 r3 := r3b, r4 := r4b, r5 := r5b, r6 := r6b, r7 := r7b, r8 := r8b,
                                 r11 := pB.1.length, gstk := gstkOf pB.1 }
  have s9 : Steps ⟨[.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2], st8⟩ 3
      ⟨[], { st8 with r3 := pB.2.pos, r4 := pB.2.neg, r5 := pB.2.dep }⟩ :=
    Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _)))
  let st9 : MState := { st8 with r3 := pB.2.pos, r4 := pB.2.neg, r5 := pB.2.dep }
  have s10 := popRegStk_r012_steps pA.2.pos pA.2.neg pA.2.dep st.stk st9 rfl
  let st10 : MState := { st9 with r0 := pA.2.pos, r1 := pA.2.neg, r2 := pA.2.dep, stk := st.stk }
  rcases subComm_steps pB.1 pA.2 pB.2 st10 rfl rfl rfl rfl rfl rfl rfl rfl
    with ⟨t3, r3c, r4c, r5c, r6c, r7c, r8c, ht3, s11⟩
  have hdpA : pA.2.dep = max u.dep rD.dep + 1 := by unfold pA bConj bPairWord; rfl
  have hdpB : pB.2.dep = max v.dep rBD.dep + 1 := by unfold pB bConj bPairWord; rfl
  have hc := steps_append (steps_append (steps_append (steps_append (steps_append
    (steps_append (steps_append (steps_append (steps_append (steps_append s1 s2) s3) s4) s5) s6) s7) s8) s9) s10) s11
  refine ⟨3 + (24 + 6) + t1 + 3 + 3 + 3 + (30 + 6) + t2 + 3 + 3 + t3, r3c, r4c, r5c, r6c, r7c, r8c, ?_, ?_⟩
  · omega
  · simpa [st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, List.append_assoc] using hc

theorem subOr_steps (gs : List LayerGate) (rD rBD rT u v : Reg) (st : MState)
    (h0 : st.r0 = u.pos) (h1 : st.r1 = u.neg) (h2 : st.r2 = u.dep)
    (h3 : st.r3 = v.pos) (h4 : st.r4 = v.neg) (h5 : st.r5 = v.dep)
    (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs)
    (hmemD : memHasReg st.mem 24 rD) (hmemBD : memHasReg st.mem 30 rBD) (hmemT : memHasReg st.mem 27 rT) :
    let res := bOr gs rD rBD rT u v
    let dMax := max (max rT.dep (max rD.dep rBD.dep)) (max u.dep v.dep)
    ∃ t r3' r4' r5' r6' r7' r8', t ≤ 200 * dMax + 800 ∧
      Steps ⟨subOr, st⟩ t
        ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                       r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                       r11 := res.1.length, gstk := gstkOf res.1 }⟩ := by
  dsimp only
  unfold subOr bOr; dsimp only
  let p1 := bNeg gs rT u
  let p2 := bNeg p1.1 rT v
  let p3 := bAnd p2.1 rD rBD p1.2 p2.2
  have s1 := pushRegStk_r345_steps st
  let st1 : MState := { st with stk := v.pos :: v.neg :: v.dep :: st.stk }
  have hst1 : { st with stk := st.r3 :: st.r4 :: st.r5 :: st.stk } = st1 := by simp [st1, h3, h4, h5]
  rw [hst1] at s1
  rcases subNeg_steps gs rT u st1 h0 h1 h2 h11 hgstk hmemT with ⟨t1, r3a, r4a, r5a, r6a, r7a, r8a, ht1, s2⟩
  let st2 : MState := { st1 with r0 := p1.2.pos, r1 := p1.2.neg, r2 := p1.2.dep,
                                 r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                 r11 := p1.1.length, gstk := gstkOf p1.1 }
  have s3 := popRegStk_r345_steps v.pos v.neg v.dep st.stk st2 rfl
  let st3 : MState := { st2 with r3 := v.pos, r4 := v.neg, r5 := v.dep, stk := st.stk }
  have s4 := pushRegStk_r012_steps st3
  let st4 : MState := { st3 with stk := p1.2.pos :: p1.2.neg :: p1.2.dep :: st.stk }
  have s5 : Steps ⟨[.mov .r0 .r3, .mov .r1 .r4, .mov .r2 .r5], st4⟩ 3
      ⟨[], { st4 with r0 := v.pos, r1 := v.neg, r2 := v.dep }⟩ :=
    Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _)))
  let st5 : MState := { st4 with r0 := v.pos, r1 := v.neg, r2 := v.dep }
  rcases subNeg_steps p1.1 rT v st5 rfl rfl rfl rfl rfl hmemT with ⟨t2, r3b, r4b, r5b, r6b, r7b, r8b, ht2, s6⟩
  let st6 : MState := { st5 with r0 := p2.2.pos, r1 := p2.2.neg, r2 := p2.2.dep,
                                 r3 := r3b, r4 := r4b, r5 := r5b, r6 := r6b, r7 := r7b, r8 := r8b,
                                 r11 := p2.1.length, gstk := gstkOf p2.1 }
  have s7 : Steps ⟨[.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2], st6⟩ 3
      ⟨[], { st6 with r3 := p2.2.pos, r4 := p2.2.neg, r5 := p2.2.dep }⟩ :=
    Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _)))
  let st7 : MState := { st6 with r3 := p2.2.pos, r4 := p2.2.neg, r5 := p2.2.dep }
  have s8 := popRegStk_r012_steps p1.2.pos p1.2.neg p1.2.dep st.stk st7 rfl
  let st8 : MState := { st7 with r0 := p1.2.pos, r1 := p1.2.neg, r2 := p1.2.dep, stk := st.stk }
  rcases subAnd_steps p2.1 rD rBD p1.2 p2.2 st8 rfl rfl rfl rfl rfl rfl rfl rfl hmemD hmemBD
    with ⟨t3, r3c, r4c, r5c, r6c, r7c, r8c, ht3, s9⟩
  let st9 : MState := { st8 with r0 := p3.2.pos, r1 := p3.2.neg, r2 := p3.2.dep,
                                 r3 := r3c, r4 := r4c, r5 := r5c, r6 := r6c, r7 := r7c, r8 := r8c,
                                 r11 := p3.1.length, gstk := gstkOf p3.1 }
  rcases subNeg_steps p3.1 rT p3.2 st9 rfl rfl rfl rfl rfl hmemT
    with ⟨t4, r3d, r4d, r5d, r6d, r7d, r8d, ht4, s10⟩
  have hdp1 : p1.2.dep = max rT.dep u.dep + 1 := by unfold p1 bNeg bComp bPairWord bInv; rfl
  have hdp2 : p2.2.dep = max rT.dep v.dep + 1 := by unfold p2 bNeg bComp bPairWord bInv; rfl
  have hdp3 : p3.2.dep = max (max p1.2.dep rD.dep + 1) (max p2.2.dep rBD.dep + 1) + 1 := by
    unfold p3 bAnd bComm bConj bPairWord; rfl
  have hc := steps_append (steps_append (steps_append (steps_append (steps_append
    (steps_append (steps_append (steps_append (steps_append s1 s2) s3) s4) s5) s6) s7) s8) s9) s10
  refine ⟨3 + t1 + 3 + 3 + 3 + t2 + 3 + 3 + t3 + t4, r3d, r4d, r5d, r6d, r7d, r8d, ?_, ?_⟩
  · omega
  · simpa [st9, st8, st7, st6, st5, st4, st3, st2, st1, List.append_assoc] using hc

-- -----------------------------------------------------------------------------
-- Phase 0 Verification: `subCountQuants_steps`
-- -----------------------------------------------------------------------------

private theorem reverseAux_append {α : Type} (xs ys acc : List α) :
    (xs ++ ys).reverseAux acc = ys.reverseAux (xs.reverseAux acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x tl ih => exact ih (x :: acc)

private theorem skipBinNatS0ToS2_loop_aux :
    ∀ (fuel k : Nat), k < fuel → ∀ (rest acc : List Bool) (st : MState),
      st.r1 = 1 → st.s0 = encodeBinNat k ++ rest → st.s2 = acc →
      ∃ t ≤ 5 * (encodeBinNat k).length,
        Steps ⟨[.whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
                 [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], st⟩ t
              ⟨[], { st with r1 := 0, s0 := rest, s2 := (encodeBinNat k).reverseAux acc }⟩
  | 0, _, hlt, _, _, _, _, _, _ => False.elim (Nat.not_lt_zero _ hlt)
  | _ + 1, 0, _, rest, acc, st, hr1, hs0, hs2 => by
    rw [encodeBinNat_zero] at hs0 ⊢
    refine ⟨5, by decide, ?_⟩
    have a1 : step1 ⟨[.whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
                 [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], st⟩ =
      some ⟨[.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
               [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]],
             .whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
               [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], st⟩ := by
      simp [step1, MState.getReg, hr1]
    have a2 : step1 ⟨[.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
               [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]],
             .whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
               [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], st⟩ =
      some ⟨[.pushBit .s2 false, .zero .r1,
             .whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
               [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], { st with s0 := rest }⟩ := by
      simp [step1, MState.getBitStk, MState.setBitStk, hs0]
    have a3 : step1 ⟨[.pushBit .s2 false, .zero .r1,
             .whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
               [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], { st with s0 := rest }⟩ =
      some ⟨[.zero .r1,
             .whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
               [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], { st with s0 := rest, s2 := false :: acc }⟩ := by
      simp [step1, MState.getBitStk, MState.setBitStk, hs2]
    have a4 : step1 ⟨[.zero .r1,
             .whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
               [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], { st with s0 := rest, s2 := false :: acc }⟩ =
      some ⟨[.whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
               [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], { st with r1 := 0, s0 := rest, s2 := false :: acc }⟩ := rfl
    have a5 : step1 ⟨[.whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
               [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], { st with r1 := 0, s0 := rest, s2 := false :: acc }⟩ =
      some ⟨[], { st with r1 := 0, s0 := rest, s2 := false :: acc }⟩ := rfl
    exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.step a5 (Steps.refl _)))))
  | fuel + 1, m + 1, hlt, rest, acc, st, hr1, hs0, hs2 => by
    have hdiv : (m + 1) / 2 < fuel :=
      Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.succ_pos m) (Nat.lt_succ_self 1)) (Nat.le_of_lt_succ hlt)
    let bit := ((m + 1) % 2 == 1)
    rw [encodeBinNat_succ] at hs0 ⊢
    let wLoop : Instr := .whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
      [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]
    have a1 : step1 ⟨[wLoop], st⟩ = some ⟨[.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
        [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]], wLoop], st⟩ := by
      simp [wLoop, step1, MState.getReg, hr1]
    have a2 : step1 ⟨[.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
        [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]], wLoop], st⟩ =
      some ⟨[.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true], wLoop],
            { st with s0 := bit :: (encodeBinNat ((m + 1) / 2) ++ rest) }⟩ := by
      simp [step1, MState.getBitStk, MState.setBitStk, hs0, bit]
    have a3 : step1 ⟨[.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true], wLoop],
            { st with s0 := bit :: (encodeBinNat ((m + 1) / 2) ++ rest) }⟩ =
      some ⟨[.ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true], wLoop],
            { st with s0 := bit :: (encodeBinNat ((m + 1) / 2) ++ rest), s2 := true :: acc }⟩ := by
      simp [step1, MState.getBitStk, MState.setBitStk, hs2]
    have a4 : step1 ⟨[.ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true], wLoop],
            { st with s0 := bit :: (encodeBinNat ((m + 1) / 2) ++ rest), s2 := true :: acc }⟩ =
      some ⟨[.pushBit .s2 bit, wLoop],
            { st with s0 := encodeBinNat ((m + 1) / 2) ++ rest, s2 := true :: acc }⟩ := by
      cases bit <;> simp [step1, MState.getBitStk, MState.setBitStk]
    have a5 : step1 ⟨[.pushBit .s2 bit, wLoop],
            { st with s0 := encodeBinNat ((m + 1) / 2) ++ rest, s2 := true :: acc }⟩ =
      some ⟨[wLoop], { st with s0 := encodeBinNat ((m + 1) / 2) ++ rest, s2 := bit :: true :: acc }⟩ := rfl
    let stN : MState := { st with s0 := encodeBinNat ((m + 1) / 2) ++ rest, s2 := bit :: true :: acc }
    rcases skipBinNatS0ToS2_loop_aux fuel ((m + 1) / 2) hdiv rest (bit :: true :: acc) stN hr1 rfl rfl with ⟨t', ht', hih⟩
    refine ⟨t' + 5, by simp; omega, ?_⟩
    exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.step a5 hih))))

theorem skipBinNatS0ToS2_steps (k : Nat) (rest acc : List Bool) (st : MState)
    (hs0 : st.s0 = encodeBinNat k ++ rest) (hs2 : st.s2 = acc) :
    ∃ t ≤ 5 * (encodeBinNat k).length + 2,
      Steps ⟨skipBinNatS0ToS2, st⟩ t
        ⟨[], { st with r1 := 0, s0 := rest, s2 := (encodeBinNat k).reverseAux acc }⟩ := by
  unfold skipBinNatS0ToS2
  have a1 : step1 ⟨[.zero .r1, .inc .r1,
      .whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
        [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], st⟩ =
    some ⟨[.inc .r1,
      .whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
        [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], { st with r1 := 0 }⟩ := rfl
  have a2 : step1 ⟨[.inc .r1,
      .whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
        [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], { st with r1 := 0 }⟩ =
    some ⟨[.whileNz .r1 [.ifBit .s0 [.zero .r1] [.pushBit .s2 false, .zero .r1]
        [.pushBit .s2 true, .ifBit .s0 [.zero .r1] [.pushBit .s2 false] [.pushBit .s2 true]]]], { st with r1 := 1 }⟩ := rfl
  rcases skipBinNatS0ToS2_loop_aux (k + 1) k (Nat.lt_succ_self k) rest acc { st with r1 := 1 } rfl hs0 hs2 with ⟨t, ht, hlp⟩
  exact ⟨t + 2, by omega, Steps.step a1 (Steps.step a2 hlp)⟩

private def countQuantsWhile : Instr :=
  .whileNz .r0
    [ .dec .r0,
      .ifBit .s0 []
        [ .pushBit .s2 false,
          .ifBit .s0 []
            [ .pushBit .s2 false,
              .ifBit .s0 []
                ([ .pushBit .s2 false ] ++ skipBinNatS0ToS2)
                [ .pushBit .s2 true, .inc .r0 ] ]
            [ .pushBit .s2 true,
              .ifBit .s0 []
                [ .pushBit .s2 false, .inc .r0, .inc .r0 ]
                [ .pushBit .s2 true,  .inc .r0, .inc .r0 ] ] ]
        [ .pushBit .s2 true,
          .ifBit .s0 []
            [ .pushBit .s2 false,
              .ifBit .s0 []
                [ .pushBit .s2 false, .inc .r10, .inc .r0 ]
                [ .pushBit .s2 true,  .inc .r10, .inc .r0 ] ]
            [ .pushBit .s2 true ] ] ]

private theorem countQuantsLoop_step (φ : QBF) :
    ∀ (rem q : Nat) (rest acc : List Bool) (st : MState),
      st.r0 = rem + 1 → st.r10 = q → st.s0 = encodeQBF φ ++ rest → st.s2 = acc →
      ∃ t r1', t ≤ 10 * (encodeQBF φ).length ∧
        Steps ⟨[countQuantsWhile], st⟩ t
              ⟨[countQuantsWhile], { st with r0 := rem, r1 := r1', r10 := q + countQuants φ,
                                             s0 := rest, s2 := (encodeQBF φ).reverseAux acc }⟩ := by
  induction φ with
  | var k =>
    intro rem q rest acc st hr0 hr10 hs0 hs2
    simp only [encodeQBF, countQuants, Nat.add_zero] at hs0 ⊢
    have hpref : Steps ⟨[countQuantsWhile], st⟩ 8
        ⟨skipBinNatS0ToS2 ++ [countQuantsWhile],
         { st with r0 := rem, s0 := encodeBinNat k ++ rest, s2 := false :: false :: false :: acc }⟩ := by
      refine Steps.step (by simp only [countQuantsWhile, step1, MState.getReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0, List.cons_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs2]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, List.nil_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      exact Steps.refl _
    let st1 : MState := { st with r0 := rem, s0 := encodeBinNat k ++ rest, s2 := false :: false :: false :: acc }
    rcases skipBinNatS0ToS2_steps k rest (false :: false :: false :: acc) st1 rfl rfl with ⟨ts, hts, hskip⟩
    have hskip' := steps_frame [countQuantsWhile] hskip
    simp only [List.nil_append] at hskip'
    refine ⟨8 + ts, 0, by simp; omega, ?_⟩
    have hc := steps_trans hpref hskip'
    simpa [st1, hr10, List.reverseAux] using hc
  | not a ih =>
    intro rem q rest acc st hr0 hr10 hs0 hs2
    simp only [encodeQBF, countQuants] at hs0 ⊢
    have hpref : Steps ⟨[countQuantsWhile], st⟩ 9
        ⟨[countQuantsWhile],
         { st with r0 := rem + 1, s0 := encodeQBF a ++ rest, s2 := true :: false :: false :: acc }⟩ := by
      refine Steps.step (by simp only [countQuantsWhile, step1, MState.getReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0, List.cons_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs2]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, List.nil_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      exact Steps.refl _
    let st1 : MState := { st with r0 := rem + 1, s0 := encodeQBF a ++ rest, s2 := true :: false :: false :: acc }
    rcases ih rem q rest (true :: false :: false :: acc) st1 rfl hr10 rfl rfl with ⟨ta, r1', hta, hra⟩
    refine ⟨9 + ta, r1', by simp; omega, ?_⟩
    simpa [st1, List.reverseAux] using steps_trans hpref hra
  | and a b iha ihb =>
    intro rem q rest acc st hr0 hr10 hs0 hs2
    simp only [encodeQBF, countQuants, List.append_assoc] at hs0 ⊢
    have hpref : Steps ⟨[countQuantsWhile], st⟩ 10
        ⟨[countQuantsWhile],
         { st with r0 := rem + 2, s0 := encodeQBF a ++ (encodeQBF b ++ rest), s2 := false :: true :: false :: acc }⟩ := by
      refine Steps.step (by simp only [countQuantsWhile, step1, MState.getReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0, List.cons_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs2]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, List.nil_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      exact Steps.refl _
    let st1 : MState := { st with r0 := rem + 2, s0 := encodeQBF a ++ (encodeQBF b ++ rest), s2 := false :: true :: false :: acc }
    rcases iha (rem + 1) q (encodeQBF b ++ rest) (false :: true :: false :: acc) st1 rfl hr10 rfl rfl with ⟨ta, r1a, hta, hra⟩
    let st2 : MState := { st1 with r0 := rem + 1, r1 := r1a, r10 := q + countQuants a,
                                   s0 := encodeQBF b ++ rest, s2 := (encodeQBF a).reverseAux (false :: true :: false :: acc) }
    rcases ihb rem (q + countQuants a) rest ((encodeQBF a).reverseAux (false :: true :: false :: acc)) st2 rfl rfl rfl rfl
      with ⟨tb, r1b, htb, hrb⟩
    refine ⟨10 + ta + tb, r1b, by simp; omega, ?_⟩
    have hc := steps_trans (steps_trans hpref hra) hrb
    have hrev : (false :: true :: false :: (encodeQBF a ++ encodeQBF b)).reverseAux acc =
        (encodeQBF b).reverseAux ((encodeQBF a).reverseAux (false :: true :: false :: acc)) := by
      simp [List.reverseAux]
    have hq : q + countQuants a + countQuants b = q + (countQuants a + countQuants b) := by omega
    simpa [st2, st1, hrev, hq] using hc
  | or a b iha ihb =>
    intro rem q rest acc st hr0 hr10 hs0 hs2
    simp only [encodeQBF, countQuants, List.append_assoc] at hs0 ⊢
    have hpref : Steps ⟨[countQuantsWhile], st⟩ 10
        ⟨[countQuantsWhile],
         { st with r0 := rem + 2, s0 := encodeQBF a ++ (encodeQBF b ++ rest), s2 := true :: true :: false :: acc }⟩ := by
      refine Steps.step (by simp only [countQuantsWhile, step1, MState.getReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0, List.cons_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs2]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, List.nil_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      exact Steps.refl _
    let st1 : MState := { st with r0 := rem + 2, s0 := encodeQBF a ++ (encodeQBF b ++ rest), s2 := true :: true :: false :: acc }
    rcases iha (rem + 1) q (encodeQBF b ++ rest) (true :: true :: false :: acc) st1 rfl hr10 rfl rfl with ⟨ta, r1a, hta, hra⟩
    let st2 : MState := { st1 with r0 := rem + 1, r1 := r1a, r10 := q + countQuants a,
                                   s0 := encodeQBF b ++ rest, s2 := (encodeQBF a).reverseAux (true :: true :: false :: acc) }
    rcases ihb rem (q + countQuants a) rest ((encodeQBF a).reverseAux (true :: true :: false :: acc)) st2 rfl rfl rfl rfl
      with ⟨tb, r1b, htb, hrb⟩
    refine ⟨10 + ta + tb, r1b, by simp; omega, ?_⟩
    have hc := steps_trans (steps_trans hpref hra) hrb
    have hrev : (false :: true :: true :: (encodeQBF a ++ encodeQBF b)).reverseAux acc =
        (encodeQBF b).reverseAux ((encodeQBF a).reverseAux (true :: true :: false :: acc)) := by
      simp [List.reverseAux]
    have hq : q + countQuants a + countQuants b = q + (countQuants a + countQuants b) := by omega
    simpa [st2, st1, hrev, hq] using hc
  | forallQ body ih =>
    intro rem q rest acc st hr0 hr10 hs0 hs2
    simp only [encodeQBF, countQuants] at hs0 ⊢
    have hpref : Steps ⟨[countQuantsWhile], st⟩ 10
        ⟨[countQuantsWhile],
         { st with r0 := rem + 1, r10 := q + 1, s0 := encodeQBF body ++ rest, s2 := false :: false :: true :: acc }⟩ := by
      refine Steps.step (by simp only [countQuantsWhile, step1, MState.getReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0, List.cons_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs2]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, List.nil_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr10]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      exact Steps.refl _
    let st1 : MState := { st with r0 := rem + 1, r10 := q + 1, s0 := encodeQBF body ++ rest, s2 := false :: false :: true :: acc }
    rcases ih rem (q + 1) rest (false :: false :: true :: acc) st1 rfl rfl rfl rfl with ⟨tb, r1', htb, hrb⟩
    refine ⟨10 + tb, r1', by simp; omega, ?_⟩
    have hq : q + 1 + countQuants body = q + (1 + countQuants body) := by omega
    simpa [st1, List.reverseAux, hq] using steps_trans hpref hrb
  | existsQ body ih =>
    intro rem q rest acc st hr0 hr10 hs0 hs2
    simp only [encodeQBF, countQuants] at hs0 ⊢
    have hpref : Steps ⟨[countQuantsWhile], st⟩ 10
        ⟨[countQuantsWhile],
         { st with r0 := rem + 1, r10 := q + 1, s0 := encodeQBF body ++ rest, s2 := true :: false :: true :: acc }⟩ := by
      refine Steps.step (by simp only [countQuantsWhile, step1, MState.getReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0, List.cons_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs2]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, List.nil_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr10]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      exact Steps.refl _
    let st1 : MState := { st with r0 := rem + 1, r10 := q + 1, s0 := encodeQBF body ++ rest, s2 := true :: false :: true :: acc }
    rcases ih rem (q + 1) rest (true :: false :: true :: acc) st1 rfl rfl rfl rfl with ⟨tb, r1', htb, hrb⟩
    refine ⟨10 + tb, r1', by simp; omega, ?_⟩
    have hq : q + 1 + countQuants body = q + (1 + countQuants body) := by omega
    simpa [st1, List.reverseAux, hq] using steps_trans hpref hrb

theorem subCountQuants_steps (φ : QBF) :
    ∃ t r1', t ≤ 12 * (encodeQBF φ).length + 5 ∧
      Steps ⟨subCountQuants, initState (encodeQBF φ)⟩ t
            ⟨[], { initState (encodeQBF φ) with r1 := r1', r10 := countQuants φ }⟩ := by
  let st0 := initState (encodeQBF φ)
  have hinit : Steps ⟨[.zero .r0, .inc .r0, .zero .r10], st0⟩ 3 ⟨[], { st0 with r0 := 1 }⟩ :=
    Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _)))
  rcases countQuantsLoop_step φ 0 0 [] [] { st0 with r0 := 1 } rfl rfl (by simp [st0, initState]) rfl
    with ⟨tlp, r1', htlp, hlp⟩
  let st1 : MState := { st0 with r0 := 0, r1 := r1', r10 := countQuants φ, s0 := [], s2 := (encodeQBF φ).reverseAux [] }
  have hlp' : Steps ⟨[countQuantsWhile], { st0 with r0 := 1 }⟩ tlp ⟨[countQuantsWhile], st1⟩ := by
    simpa [st1, st0, initState] using hlp
  have hexit : Steps ⟨[countQuantsWhile], st1⟩ 1 ⟨[], st1⟩ := steps_one rfl
  have hrev := rev_s2_to_s0_steps ((encodeQBF φ).reverseAux []) [] st1 rfl rfl
  have hrev_inv : ((encodeQBF φ).reverseAux []).reverseAux [] = encodeQBF φ := by simp
  have hrev_len : ((encodeQBF φ).reverseAux []).length = (encodeQBF φ).length := by simp
  have hsub_eq : subCountQuants =
      ([.zero .r0, .inc .r0, .zero .r10] ++ [countQuantsWhile]) ++
      [.whileBit .s2 [.pushBit .s0 false] [.pushBit .s0 true]] := rfl
  rw [hsub_eq]
  have hc := steps_append (steps_append hinit (steps_trans hlp' hexit)) hrev
  refine ⟨3 + (tlp + 1) + (2 * ((encodeQBF φ).reverseAux []).length + 1), r1', by rw [hrev_len]; omega, ?_⟩
  simpa [st1, st0, initState, hrev_inv] using hc

-- -----------------------------------------------------------------------------
-- Phase A Verification: `subEmitBase_steps`
-- -----------------------------------------------------------------------------

private def natListSteps : List Nat → Nat
  | []      => 0
  | v :: tl => v + 2 + natListSteps tl

private theorem emitConstNatListGstk_steps :
    ∀ (ns : List Nat) (st : MState),
      ∃ r0', Steps ⟨emitConstNatListGstk ns, st⟩ (natListSteps ns)
        ⟨[], { st with r0 := r0', gstk := ns.reverse ++ st.gstk }⟩
  | [], st => ⟨st.r0, by simpa [emitConstNatListGstk, natListSteps] using Steps.refl ⟨[], st⟩⟩
  | v :: tl, st => by
    unfold emitConstNatListGstk natListSteps
    simp only [List.flatMap_cons]
    have s1 := setImm_steps .r0 v st
    have st1 : st.setReg .r0 v = { st with r0 := v } := rfl
    rw [st1] at s1
    have s2 : Steps ⟨[.pushStk .gstk .r0], { st with r0 := v }⟩ 1
        ⟨[], { st with r0 := v, gstk := v :: st.gstk }⟩ := steps_one rfl
    rcases emitConstNatListGstk_steps tl { st with r0 := v, gstk := v :: st.gstk } with ⟨r0', s3⟩
    have hc := steps_append (steps_append s1 s2) s3
    have ht : v + 1 + 1 + natListSteps tl = v + 2 + natListSteps tl := by omega
    rw [ht] at hc
    refine ⟨r0', ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using hc

private theorem pushConstNatListMem_steps :
    ∀ (ns : List Nat) (st : MState),
      ∃ r0', Steps ⟨pushConstNatListMem ns, st⟩ (natListSteps ns)
        ⟨[], { st with r0 := r0', mem := st.mem ++ ns }⟩
  | [], st => ⟨st.r0, by simpa [pushConstNatListMem, natListSteps] using Steps.refl ⟨[], st⟩⟩
  | v :: tl, st => by
    unfold pushConstNatListMem natListSteps
    simp only [List.flatMap_cons]
    have s1 := setImm_steps .r0 v st
    have st1 : st.setReg .r0 v = { st with r0 := v } := rfl
    rw [st1] at s1
    have s2 : Steps ⟨[.pushMem .r0], { st with r0 := v }⟩ 1
        ⟨[], { st with r0 := v, mem := st.mem ++ [v] }⟩ := steps_one rfl
    rcases pushConstNatListMem_steps tl { st with r0 := v, mem := st.mem ++ [v] } with ⟨r0', s3⟩
    have hc := steps_append (steps_append s1 s2) s3
    have ht : v + 1 + 1 + natListSteps tl = v + 2 + natListSteps tl := by omega
    rw [ht] at hc
    refine ⟨r0', ?_⟩
    simpa [List.append_assoc] using hc

private theorem subEmitBase_const_bound :
    natListSteps (bEmitBase.gates.flatMap encGate) + natListSteps baseMemInit + 26 ≤ 4000 := by
  decide +kernel

private theorem baseMemInit_slots :
    baseMemInit.length = 33 ∧
    memHasReg baseMemInit 0  bEmitBase.rC0 ∧
    memHasReg baseMemInit 3  bEmitBase.rC1 ∧
    memHasReg baseMemInit 6  bEmitBase.rId ∧
    memHasReg baseMemInit 9  bEmitBase.rB  ∧
    memHasReg baseMemInit 12 bEmitBase.rD  ∧
    memHasReg baseMemInit 15 bEmitBase.rGJ ∧
    memHasReg baseMemInit 18 bEmitBase.rH :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem subEmitBase_steps (st : MState) (hgstk : st.gstk = []) (hmem : st.mem = []) :
    ∃ t r0', t ≤ 4000 ∧
      Steps ⟨subEmitBase, st⟩ t
        ⟨[], { st with r0 := r0', r11 := bEmitBase.gates.length,
                       gstk := gstkOf bEmitBase.gates, mem := baseMemInit }⟩ := by
  unfold subEmitBase
  rcases emitConstNatListGstk_steps (bEmitBase.gates.flatMap encGate) st with ⟨r0a, s1⟩
  have hgs_eq : (bEmitBase.gates.flatMap encGate).reverse ++ st.gstk = gstkOf bEmitBase.gates := by
    rw [hgstk, List.append_nil]; rfl
  rw [hgs_eq] at s1
  rcases pushConstNatListMem_steps baseMemInit { st with r0 := r0a, gstk := gstkOf bEmitBase.gates } with ⟨r0b, s2⟩
  have hm_eq : st.mem ++ baseMemInit = baseMemInit := by rw [hmem, List.nil_append]
  rw [hm_eq] at s2
  have s3 := setImm_steps .r11 25 { st with r0 := r0b, gstk := gstkOf bEmitBase.gates, mem := baseMemInit }
  have hlen25 : bEmitBase.gates.length = 25 := by decide +kernel
  have hc := steps_append (steps_append s1 s2) s3
  refine ⟨natListSteps (bEmitBase.gates.flatMap encGate) + natListSteps baseMemInit + 26, r0b,
          subEmitBase_const_bound, ?_⟩
  rw [hlen25]
  simpa [MState.setReg, List.append_assoc] using hc

-- -----------------------------------------------------------------------------
-- Phase B Verification: `subEmitPowers_steps`
-- -----------------------------------------------------------------------------

private theorem subEmitPowers_loop_steps :
    ∀ (n k : Nat) (gs : List LayerGate) (cur : Reg) (st : MState),
      st.r0 = cur.pos → st.r1 = cur.neg → st.r2 = cur.dep → cur.dep = k →
      st.r9 = n → st.r11 = gs.length → st.gstk = gstkOf gs →
      let res := bEmitPowersLoop gs cur n
      ∃ t r0' r1' r2' r3' r4' r5' r6' r7' r8',
        t ≤ n * (29 * (k + n) + 60) + 1 ∧
        Steps ⟨[.whileNz .r9 ([.dec .r9, .pushMem .r0, .pushMem .r1, .pushMem .r2,
                 .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ subComp)], st⟩ t
          ⟨[], { st with r0 := r0', r1 := r1', r2 := r2', r3 := r3', r4 := r4',
                         r5 := r5', r6 := r6', r7 := r7', r8 := r8', r9 := 0,
                         r11 := res.1.length, gstk := gstkOf res.1,
                         mem := st.mem ++ flatRegs res.2 }⟩
  | 0, k, gs, cur, st, _, _, _, _, hr9, hr11, hgstk => by
    refine ⟨1, st.r0, st.r1, st.r2, st.r3, st.r4, st.r5, st.r6, st.r7, st.r8, by omega, steps_one ?_⟩
    simp only [bEmitPowersLoop, flatRegs, List.append_nil, step1, MState.getReg, hr9]
    cases st; simp_all
  | n + 1, k, gs, cur, st, h0, h1, h2, hk, hr9, hr11, hgstk => by
    let body : Prog := [.dec .r9, .pushMem .r0, .pushMem .r1, .pushMem .r2,
                        .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ subComp
    let wLoop : Instr := .whileNz .r9 body
    have hs0 : step1 ⟨[wLoop], st⟩ = some ⟨body ++ [wLoop], st⟩ := by
      simp [wLoop, step1, MState.getReg, hr9]
    have hpre : Steps ⟨[.dec .r9, .pushMem .r0, .pushMem .r1, .pushMem .r2,
                        .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2], st⟩ 7
        ⟨[], { st with r3 := cur.pos, r4 := cur.neg, r5 := cur.dep, r9 := n,
                       mem := st.mem ++ flatReg cur }⟩ := by
      have a1 : step1 ⟨[.dec .r9, .pushMem .r0, .pushMem .r1, .pushMem .r2,
                         .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2], st⟩ =
          some ⟨[.pushMem .r0, .pushMem .r1, .pushMem .r2,
                 .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2], { st with r9 := n }⟩ := by
        simp [step1, MState.getReg, MState.setReg, hr9]
      have a2 : step1 ⟨[.pushMem .r0, .pushMem .r1, .pushMem .r2,
                         .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2], { st with r9 := n }⟩ =
          some ⟨[.pushMem .r1, .pushMem .r2, .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2],
                { st with r9 := n, mem := st.mem ++ [cur.pos] }⟩ := by
        simp [step1, MState.getReg, h0]
      have a3 : step1 ⟨[.pushMem .r1, .pushMem .r2, .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2],
                       { st with r9 := n, mem := st.mem ++ [cur.pos] }⟩ =
          some ⟨[.pushMem .r2, .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2],
                { st with r9 := n, mem := st.mem ++ [cur.pos] ++ [cur.neg] }⟩ := by
        simp [step1, MState.getReg, h1]
      have a4 : step1 ⟨[.pushMem .r2, .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2],
                       { st with r9 := n, mem := st.mem ++ [cur.pos] ++ [cur.neg] }⟩ =
          some ⟨[.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2],
                { st with r9 := n, mem := st.mem ++ [cur.pos] ++ [cur.neg] ++ [cur.dep] }⟩ := by
        simp [step1, MState.getReg, h2]
      have a5 : step1 ⟨[.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2],
                       { st with r9 := n, mem := st.mem ++ [cur.pos] ++ [cur.neg] ++ [cur.dep] }⟩ =
          some ⟨[.mov .r4 .r1, .mov .r5 .r2],
                { st with r3 := cur.pos, r9 := n, mem := st.mem ++ [cur.pos] ++ [cur.neg] ++ [cur.dep] }⟩ := by
        simp [step1, MState.getReg, MState.setReg, h0]
      have a6 : step1 ⟨[.mov .r4 .r1, .mov .r5 .r2],
                       { st with r3 := cur.pos, r9 := n, mem := st.mem ++ [cur.pos] ++ [cur.neg] ++ [cur.dep] }⟩ =
          some ⟨[.mov .r5 .r2],
                { st with r3 := cur.pos, r4 := cur.neg, r9 := n, mem := st.mem ++ [cur.pos] ++ [cur.neg] ++ [cur.dep] }⟩ := by
        simp [step1, MState.getReg, MState.setReg, h1]
      have a7 : step1 ⟨[.mov .r5 .r2],
                       { st with r3 := cur.pos, r4 := cur.neg, r9 := n, mem := st.mem ++ [cur.pos] ++ [cur.neg] ++ [cur.dep] }⟩ =
          some ⟨[],
                { st with r3 := cur.pos, r4 := cur.neg, r5 := cur.dep, r9 := n, mem := st.mem ++ flatReg cur }⟩ := by
        simp [step1, MState.getReg, MState.setReg, h2, flatReg, List.append_assoc]
      exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.step a5 (Steps.step a6 (Steps.step a7 (Steps.refl _)))))))
    let st1 : MState := { st with r3 := cur.pos, r4 := cur.neg, r5 := cur.dep, r9 := n,
                                  mem := st.mem ++ flatReg cur }
    let compRes := bComp gs cur cur
    rcases subComp_steps gs cur cur st1 h0 h1 h2 rfl rfl rfl hr11 hgstk
      with ⟨tc, r3a, r4a, r5a, r6a, r7a, r8a, htc, hcomp⟩
    let st2 : MState := { st1 with r0 := compRes.2.pos, r1 := compRes.2.neg, r2 := compRes.2.dep,
                                   r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                   r11 := compRes.1.length, gstk := gstkOf compRes.1 }
    have hnxt_dep : compRes.2.dep = k + 1 := by
      have : compRes.2.dep = max cur.dep cur.dep + 1 := by unfold compRes bComp bPairWord; rfl
      rw [this, Nat.max_self, hk]
    rcases subEmitPowers_loop_steps n (k + 1) compRes.1 compRes.2 st2 rfl rfl rfl hnxt_dep rfl rfl rfl
      with ⟨trest, r0', r1', r2', r3', r4', r5', r6', r7', r8', htrest, hih⟩
    have hbody := steps_append hpre hcomp
    have hfull := Steps.step hs0 (steps_append (by simpa [body, List.append_assoc] using hbody) hih)
    refine ⟨(7 + tc + trest) + 1, r0', r1', r2', r3', r4', r5', r6', r7', r8', ?_, ?_⟩
    · have hm : max cur.dep cur.dep = k := by rw [Nat.max_self, hk]
      rw [hm] at htc
      have hkn : k + 1 + n = k + (n + 1) := by omega
      rw [hkn] at htrest
      have hmul : (n + 1) * (29 * (k + (n + 1)) + 60) =
          (29 * (k + (n + 1)) + 60) + n * (29 * (k + (n + 1)) + 60) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    · simpa [bEmitPowersLoop, compRes, st2, st1, flatRegs, List.append_assoc] using hfull

theorem subEmitPowers_steps (N : Nat) (st : MState)
    (h10 : st.r10 = N) (h11 : st.r11 = bEmitBase.gates.length)
    (hgstk : st.gstk = gstkOf bEmitBase.gates) (hmem : st.mem = baseMemInit) :
    let res := bEmitPowersLoop bEmitBase.gates bEmitBase.rC0 N
    ∃ t r0' r1' r2' r3' r4' r5' r6' r7' r8',
      t ≤ N * (29 * N + 60) + 10 ∧
      Steps ⟨subEmitPowers, st⟩ t
        ⟨[], { st with r0 := r0', r1 := r1', r2 := r2', r3 := r3', r4 := r4',
                       r5 := r5', r6 := r6', r7 := r7', r8 := r8', r9 := 0,
                       r11 := res.1.length, gstk := gstkOf res.1,
                       mem := baseMemInit ++ flatRegs res.2 }⟩ := by
  unfold subEmitPowers
  have hload := loadRegAtImm_r012_steps 0 bEmitBase.rC0 st (by rw [hmem]; exact baseMemInit_slots.2.1)
  let st1 : MState := { st with r0 := bEmitBase.rC0.pos, r1 := bEmitBase.rC0.neg, r2 := bEmitBase.rC0.dep, r8 := 2 }
  have hmov : Steps ⟨[.mov .r9 .r10], st1⟩ 1 ⟨[], { st1 with r9 := N }⟩ := by
    refine steps_one ?_; simp [step1, MState.getReg, MState.setReg, st1, h10]
  have hdC0 : bEmitBase.rC0.dep = 0 := by decide +kernel
  rcases subEmitPowers_loop_steps N 0 bEmitBase.gates bEmitBase.rC0 { st1 with r9 := N }
    rfl rfl rfl hdC0 rfl h11 hgstk
    with ⟨tlp, r0', r1', r2', r3', r4', r5', r6', r7', r8', htlp, hlp⟩
  have hprog_eq : loadRegAtImm 0 .r0 .r1 .r2 ++ [.mov .r9 .r10,
      .whileNz .r9 ([.dec .r9, .pushMem .r0, .pushMem .r1, .pushMem .r2,
        .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ subComp)] =
      (loadRegAtImm 0 .r0 .r1 .r2 ++ [.mov .r9 .r10]) ++
      [.whileNz .r9 ([.dec .r9, .pushMem .r0, .pushMem .r1, .pushMem .r2,
        .mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ subComp)] := by simp [List.append_assoc]
  rw [hprog_eq]
  have hc := steps_append (steps_append hload hmov) hlp
  refine ⟨0 + 6 + 1 + tlp, r0', r1', r2', r3', r4', r5', r6', r7', r8', by rw [Nat.zero_add] at htlp; omega, ?_⟩
  simpa [st1, hmem] using hc

-- -----------------------------------------------------------------------------
-- Phase C Verification: `subEmitRepeatAt_steps` & `subEmitRepeatsAndBD_steps`
-- -----------------------------------------------------------------------------

private def regZero : Reg := ⟨0, 0, 0⟩

private theorem subEmitRepeat_loop_steps :
    ∀ (ps : List Reg) (D0 ptr : Nat) (gs : List LayerGate) (u : Reg) (kstk : List Nat) (st : MState),
      st.r0 = u.pos → st.r1 = u.neg → st.r2 = u.dep →
      st.r9 = ps.length → st.r11 = gs.length → st.gstk = gstkOf gs →
      st.stk = ptr :: kstk →
      u.dep ≤ D0 →
      (∀ i, i < ps.length → (ps.getD i regZero).dep ≤ D0 + i) →
      (∀ i, i < ps.length → memHasReg st.mem (ptr + 3 * i) (ps.getD i regZero)) →
      let res := bEmitRepeatLoop gs u ps
      ∃ t r3' r4' r5' r6' r7' r8',
        t ≤ ps.length * (29 * (D0 + ps.length) + 65) + 1 ∧
        Steps ⟨[.whileNz .r9 ([.dec .r9, .popStk .stk .r7] ++ loadRegAtR7 .r3 .r4 .r5 ++
                 [.inc .r7, .inc .r7, .inc .r7, .pushStk .stk .r7] ++ subRepeatStep)], st⟩ t
          ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                         r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                         r9 := 0, r11 := res.1.length, gstk := gstkOf res.1,
                         stk := (ptr + 3 * ps.length) :: kstk }⟩
  | [], D0, ptr, gs, u, kstk, st, h0, h1, h2, hr9, hr11, hgstk, hstk, _, _, _ => by
    refine ⟨1, st.r3, st.r4, st.r5, st.r6, st.r7, st.r8, by omega, steps_one ?_⟩
    simp only [bEmitRepeatLoop, List.length_nil, Nat.mul_zero, Nat.add_zero, step1, MState.getReg, hr9]
    cases st; simp_all
  | p :: tl, D0, ptr, gs, u, kstk, st, h0, h1, h2, hr9, hr11, hgstk, hstk, huD, hpD, hmem => by
    let body : Prog := [.dec .r9, .popStk .stk .r7] ++ loadRegAtR7 .r3 .r4 .r5 ++
                       [.inc .r7, .inc .r7, .inc .r7, .pushStk .stk .r7] ++ subRepeatStep
    let wLoop : Instr := .whileNz .r9 body
    have hs0 : step1 ⟨[wLoop], st⟩ = some ⟨body ++ [wLoop], st⟩ := by
      simp [wLoop, step1, MState.getReg, hr9]
    have hpre : Steps ⟨[.dec .r9, .popStk .stk .r7], st⟩ 2
        ⟨[], { st with r7 := ptr, r9 := tl.length, stk := kstk }⟩ := by
      have a1 : step1 ⟨[.dec .r9, .popStk .stk .r7], st⟩ =
          some ⟨[.popStk .stk .r7], { st with r9 := tl.length }⟩ := by
        simp [step1, MState.getReg, MState.setReg, hr9]
      have a2 : step1 ⟨[.popStk .stk .r7], { st with r9 := tl.length }⟩ =
          some ⟨[], { st with r7 := ptr, r9 := tl.length, stk := kstk }⟩ := by
        simp [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]
      exact Steps.step a1 (Steps.step a2 (Steps.refl _))
    let st1 : MState := { st with r7 := ptr, r9 := tl.length, stk := kstk }
    have hmem0 : memHasReg st1.mem ptr p := by simpa [st1] using hmem 0 (by simp)
    have hload := loadRegAtR7_r345_steps ptr p st1 rfl hmem0
    let st2 : MState := { st1 with r3 := p.pos, r4 := p.neg, r5 := p.dep, r8 := ptr + 2 }
    have hpush : Steps ⟨[.inc .r7, .inc .r7, .inc .r7, .pushStk .stk .r7], st2⟩ 4
        ⟨[], { st2 with r7 := ptr + 3, stk := (ptr + 3) :: kstk }⟩ :=
      Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _))))
    let st3 : MState := { st2 with r7 := ptr + 3, stk := (ptr + 3) :: kstk }
    let repRes := bRepeatStep gs u p
    rcases subRepeatStep_steps gs u p st3 h0 h1 h2 rfl rfl rfl hr11 hgstk
      with ⟨tr, r3a, r4a, r5a, r6a, r7a, r8a, htr, hrep⟩
    let st4 : MState := { st3 with r0 := repRes.2.pos, r1 := repRes.2.neg, r2 := repRes.2.dep,
                                   r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                   r11 := repRes.1.length, gstk := gstkOf repRes.1 }
    have hp0 : p.dep ≤ D0 := by simpa using hpD 0 (by simp)
    have hu1_dep : repRes.2.dep ≤ D0 + 1 := by
      have : repRes.2.dep = max u.dep p.dep + 1 := by unfold repRes bRepeatStep bPairWord; rfl
      omega
    have htlD : ∀ i, i < tl.length → (tl.getD i regZero).dep ≤ (D0 + 1) + i := fun i hi => by
      have h := hpD (i + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at h; omega
    have htlM : ∀ i, i < tl.length → memHasReg st4.mem ((ptr + 3) + 3 * i) (tl.getD i regZero) := fun i hi => by
      have h := hmem (i + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at h
      have ha : ptr + 3 * (i + 1) = (ptr + 3) + 3 * i := by omega
      rwa [ha] at h
    rcases subEmitRepeat_loop_steps tl (D0 + 1) (ptr + 3) repRes.1 repRes.2 kstk st4
      rfl rfl rfl rfl rfl rfl rfl hu1_dep htlD htlM
      with ⟨trest, r3', r4', r5', r6', r7', r8', htrest, hih⟩
    have hbody := steps_append (steps_append (steps_append hpre hload) hpush) hrep
    have hfull := Steps.step hs0 (steps_append (by simpa [body, List.append_assoc] using hbody) hih)
    refine ⟨(2 + 6 + 4 + tr + trest) + 1, r3', r4', r5', r6', r7', r8', ?_, ?_⟩
    · have hDn : D0 + 1 + tl.length = D0 + (tl.length + 1) := by omega
      rw [hDn] at htrest
      have hmul : (tl.length + 1) * (29 * (D0 + (tl.length + 1)) + 65) =
          (29 * (D0 + (tl.length + 1)) + 65) + tl.length * (29 * (D0 + (tl.length + 1)) + 65) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simp only [List.length_cons]
      omega
    · have hptr : ptr + 3 + 3 * tl.length = ptr + 3 * (tl.length + 1) := by omega
      simpa [bEmitRepeatLoop, repRes, st4, st3, st2, st1, hptr] using hfull

theorem subEmitRepeatAt_steps (srcAddr dstAddr D0 : Nat) (gs : List LayerGate) (u : Reg)
    (pows : List Reg) (st : MState)
    (hsrc : memHasReg st.mem srcAddr u)
    (h10 : st.r10 = pows.length) (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs)
    (huD : u.dep ≤ D0)
    (hpD : ∀ i, i < pows.length → (pows.getD i regZero).dep ≤ D0 + i)
    (hpM : ∀ i, i < pows.length → memHasReg st.mem (33 + 3 * i) (pows.getD i regZero)) :
    let res := bEmitRepeatLoop gs u pows
    ∃ t r3' r4' r5' r6' r7' r8',
      t ≤ pows.length * (29 * (D0 + pows.length) + 65) + srcAddr + dstAddr + 55 ∧
      Steps ⟨subEmitRepeatAt srcAddr dstAddr, st⟩ t
        ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                       r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                       r9 := 0, r11 := res.1.length, gstk := gstkOf res.1,
                       mem := memStoreReg st.mem dstAddr res.2 }⟩ := by
  unfold subEmitRepeatAt
  have s1 := loadRegAtImm_r012_steps srcAddr u st hsrc
  let st1 : MState := { st with r0 := u.pos, r1 := u.neg, r2 := u.dep, r8 := srcAddr + 2 }
  have s2 := setImm_steps .r7 33 st1
  let st2 : MState := { st1 with r7 := 33 }
  have s3 : Steps ⟨[.pushStk .stk .r7, .mov .r9 .r10], st2⟩ 2
      ⟨[], { st2 with stk := 33 :: st.stk, r9 := pows.length }⟩ := by
    have a1 : step1 ⟨[.pushStk .stk .r7, .mov .r9 .r10], st2⟩ =
        some ⟨[.mov .r9 .r10], { st2 with stk := 33 :: st.stk }⟩ := rfl
    have a2 : step1 ⟨[.mov .r9 .r10], { st2 with stk := 33 :: st.stk }⟩ =
        some ⟨[], { st2 with stk := 33 :: st.stk, r9 := pows.length }⟩ := by
      simp [step1, MState.getReg, MState.setReg, st2, st1, h10]
    exact Steps.step a1 (Steps.step a2 (Steps.refl _))
  let st3 : MState := { st2 with stk := 33 :: st.stk, r9 := pows.length }
  rcases subEmitRepeat_loop_steps pows D0 33 gs u st.stk st3
    rfl rfl rfl rfl h11 hgstk rfl huD hpD hpM
    with ⟨tlp, r3a, r4a, r5a, r6a, r7a, r8a, htlp, s4⟩
  let res := bEmitRepeatLoop gs u pows
  let st4 : MState := { st3 with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                                 r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                 r9 := 0, r11 := res.1.length, gstk := gstkOf res.1,
                                 stk := (33 + 3 * pows.length) :: st.stk }
  have s5 : Steps ⟨[.popStk .stk .r7], st4⟩ 1 ⟨[], { st4 with r7 := 33 + 3 * pows.length, stk := st.stk }⟩ :=
    steps_one rfl
  let st5 : MState := { st4 with r7 := 33 + 3 * pows.length, stk := st.stk }
  have s6 := storeRegAtImm_r012_steps dstAddr res.2 st5 rfl rfl rfl
  have hc := steps_append (steps_append (steps_append (steps_append (steps_append s1 s2) s3) s4) s5) s6
  refine ⟨srcAddr + 6 + (33 + 1) + 2 + tlp + 1 + (dstAddr + 6), r3a, r4a, r5a, r6a, 33 + 3 * pows.length, dstAddr + 2, by omega, ?_⟩
  simpa [st5, st4, st3, st2, st1, MState.setReg, List.append_assoc] using hc

/-- Memory layout predicate after Phases A–C (`mem` holds base table + `rB, rD, rT, rBD` + `pows`). -/
def MemHasPhaseC (mem : List Nat) (rB rD rT rBD : Reg) (pows : List Reg) : Prop :=
  mem.length = 33 + 3 * pows.length ∧
  memHasReg mem 0  bEmitBase.rC0 ∧
  memHasReg mem 3  bEmitBase.rC1 ∧
  memHasReg mem 6  bEmitBase.rId ∧
  memHasReg mem 9  bEmitBase.rB  ∧
  memHasReg mem 12 bEmitBase.rD  ∧
  memHasReg mem 15 bEmitBase.rGJ ∧
  memHasReg mem 18 bEmitBase.rH  ∧
  memHasReg mem 21 rB ∧
  memHasReg mem 24 rD ∧
  memHasReg mem 27 rT ∧
  memHasReg mem 30 rBD ∧
  (∀ i, i < pows.length → memHasReg mem (33 + 3 * i) (pows.getD i regZero))

theorem subEmitRepeatsAndBD_steps (N : Nat) (st : MState)
    (h10 : st.r10 = N)
    (h11 : st.r11 = (bEmitPowersLoop bEmitBase.gates bEmitBase.rC0 N).1.length)
    (hgstk : st.gstk = gstkOf (bEmitPowersLoop bEmitBase.gates bEmitBase.rC0 N).1)
    (hmem : st.mem = baseMemInit ++ flatRegs (bEmitPowersLoop bEmitBase.gates bEmitBase.rC0 N).2) :
    let rPows := bEmitPowersLoop bEmitBase.gates bEmitBase.rC0 N
    let rB    := bEmitRepeatLoop rPows.1 bEmitBase.rB rPows.2
    let rD    := bEmitRepeatLoop rB.1 bEmitBase.rD rPows.2
    let rT    := bEmitRepeatLoop rD.1 bEmitBase.rGJ rPows.2
    let rBD   := bComp rT.1 (bInv rB.2) rD.2
    ∃ t mem' r0' r1' r2' r3' r4' r5' r6' r7' r8',
      t ≤ 3 * (N * (29 * (4 + N) + 65) + 100) + 29 * (2 + N) + 160 ∧
      MemHasPhaseC mem' rB.2 rD.2 rT.2 rBD.2 rPows.2 ∧
      Steps ⟨subEmitRepeatsAndBD, st⟩ t
        ⟨[], { st with r0 := r0', r1 := r1', r2 := r2', r3 := r3', r4 := r4',
                       r5 := r5', r6 := r6', r7 := r7', r8 := r8', r9 := 0,
                       r11 := rBD.1.length, gstk := gstkOf rBD.1, mem := mem' }⟩ := by
  dsimp only
  let rPows := bEmitPowersLoop bEmitBase.gates bEmitBase.rC0 N
  let rB    := bEmitRepeatLoop rPows.1 bEmitBase.rB rPows.2
  let rD    := bEmitRepeatLoop rB.1 bEmitBase.rD rPows.2
  let rT    := bEmitRepeatLoop rD.1 bEmitBase.rGJ rPows.2
  let rBD   := bComp rT.1 (bInv rB.2) rD.2
  -- Extract `rPows` length & depths from `bEmitPowersLoop_spec`
  rcases bEmitBase_spec with ⟨d0, hwf0, _, hdC0, _, _, hdB, hdD, hdGJ, _, hC0, _⟩
  rcases bEmitPowersLoop_spec N 0 bEmitBase.gates d0 bEmitBase.rC0 hwf0 hdC0 hC0
    with ⟨_, _, _, _, hpLen0, hpDeps0⟩
  have hpLen : rPows.2.length = N := hpLen0
  have hpDep_bound : ∀ (D0 i : Nat), i < rPows.2.length → (rPows.2.getD i regZero).dep ≤ D0 + i := fun D0 i hi => by
    have hget : rPows.2.getD i regZero = rPows.2.getD i bEmitBase.rC0 := by simp [List.getD, hi]
    rw [hget]
    have h := (hpDeps0 i (by omega)).1
    change (rPows.2.getD i bEmitBase.rC0).dep = 0 + i at h
    omega
  have hm0_len : st.mem.length = 33 + 3 * rPows.2.length := by
    rw [hmem, List.length_append, baseMemInit_slots.1, flatRegs_length]
  have hm0_base : ∀ addr r, addr + 2 < 33 → memHasReg baseMemInit addr r → memHasReg st.mem addr r := fun addr r hlt hr => by
    rw [hmem]; exact memHasReg_append_left (by rw [baseMemInit_slots.1]; exact hlt) hr
  have hm0_pows : ∀ i, i < rPows.2.length → memHasReg st.mem (33 + 3 * i) (rPows.2.getD i regZero) := fun i hi => by
    rw [hmem]
    have h := memHasReg_flatRegs baseMemInit [] rPows.2 i regZero hi
    simpa [baseMemInit_slots.1] using h
  -- 1. Repeat `rB` (9 → 21)
  rcases subEmitRepeatAt_steps 9 21 4 rPows.1 bEmitBase.rB rPows.2 st
    (hm0_base 9 bEmitBase.rB (by omega) baseMemInit_slots.2.2.2.2.1)
    (by omega) h11 hgstk (by omega) (hpDep_bound 4) hm0_pows
    with ⟨t1, r3a, r4a, r5a, r6a, r7a, r8a, ht1, s1⟩
  let m1 := memStoreReg st.mem 21 rB.2
  let st1 : MState := { st with r0 := rB.2.pos, r1 := rB.2.neg, r2 := rB.2.dep,
                                r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                r9 := 0, r11 := rB.1.length, gstk := gstkOf rB.1, mem := m1 }
  have hm1_pows : ∀ i, i < rPows.2.length → memHasReg m1 (33 + 3 * i) (rPows.2.getD i regZero) := fun i hi =>
    memStoreReg_disjoint (Or.inr (by omega)) (hm0_pows i hi)
  -- 2. Repeat `rD` (12 → 24)
  rcases subEmitRepeatAt_steps 12 24 4 rB.1 bEmitBase.rD rPows.2 st1
    (memStoreReg_disjoint (Or.inl (by omega)) (hm0_base 12 bEmitBase.rD (by omega) baseMemInit_slots.2.2.2.2.2.1))
    (by simp only [st1, h10, hpLen]) rfl rfl (by omega) (hpDep_bound 4) hm1_pows
    with ⟨t2, r3b, r4b, r5b, r6b, r7b, r8b, ht2, s2⟩
  let m2 := memStoreReg m1 24 rD.2
  let st2 : MState := { st1 with r0 := rD.2.pos, r1 := rD.2.neg, r2 := rD.2.dep,
                                 r3 := r3b, r4 := r4b, r5 := r5b, r6 := r6b, r7 := r7b, r8 := r8b,
                                 r9 := 0, r11 := rD.1.length, gstk := gstkOf rD.1, mem := m2 }
  have hm2_pows : ∀ i, i < rPows.2.length → memHasReg m2 (33 + 3 * i) (rPows.2.getD i regZero) := fun i hi =>
    memStoreReg_disjoint (Or.inr (by omega)) (hm1_pows i hi)
  -- 3. Repeat `rT` (15 → 27)
  rcases subEmitRepeatAt_steps 15 27 4 rD.1 bEmitBase.rGJ rPows.2 st2
    (memStoreReg_disjoint (Or.inl (by omega)) (memStoreReg_disjoint (Or.inl (by omega))
      (hm0_base 15 bEmitBase.rGJ (by omega) baseMemInit_slots.2.2.2.2.2.2.1)))
    (by simp only [st2, st1, h10, hpLen]) rfl rfl (by omega) (hpDep_bound 4) hm2_pows
    with ⟨t3, r3c, r4c, r5c, r6c, r7c, r8c, ht3, s3⟩
  let m3 := memStoreReg m2 27 rT.2
  let st3 : MState := { st2 with r0 := rT.2.pos, r1 := rT.2.neg, r2 := rT.2.dep,
                                 r3 := r3c, r4 := r4c, r5 := r5c, r6 := r6c, r7 := r7c, r8 := r8c,
                                 r9 := 0, r11 := rT.1.length, gstk := gstkOf rT.1, mem := m3 }
  have hm3_B : memHasReg m3 21 rB.2 :=
    memStoreReg_disjoint (Or.inl (by omega)) (memStoreReg_disjoint (Or.inl (by omega))
      (memStoreReg_self st.mem 21 rB.2 (by omega)))
  have hm3_D : memHasReg m3 24 rD.2 :=
    memStoreReg_disjoint (Or.inl (by omega))
      (memStoreReg_self m1 24 rD.2 (by rw [memStoreReg_length]; omega))
  -- 4. Compute `rBD := bComp rT.1 (bInv rB.2) rD.2` and store at 30
  have s4 := loadRegAtImm_r102_steps 21 rB.2 st3 hm3_B
  let st4 : MState := { st3 with r0 := rB.2.neg, r1 := rB.2.pos, r2 := rB.2.dep, r8 := 23 }
  have s5 := loadRegAtImm_r345_steps 24 rD.2 st4 hm3_D
  let st5 : MState := { st4 with r3 := rD.2.pos, r4 := rD.2.neg, r5 := rD.2.dep, r8 := 26 }
  rcases subComp_steps rT.1 (bInv rB.2) rD.2 st5 rfl rfl rfl rfl rfl rfl rfl rfl
    with ⟨t6, r3d, r4d, r5d, r6d, r7d, r8d, ht6, s6⟩
  let st6 : MState := { st5 with r0 := rBD.2.pos, r1 := rBD.2.neg, r2 := rBD.2.dep,
                                 r3 := r3d, r4 := r4d, r5 := r5d, r6 := r6d, r7 := r7d, r8 := r8d,
                                 r11 := rBD.1.length, gstk := gstkOf rBD.1 }
  have s7 := storeRegAtImm_r012_steps 30 rBD.2 st6 rfl rfl rfl
  let m4 := memStoreReg m3 30 rBD.2
  -- Compute exact `rB.2.dep` & `rD.2.dep` for step bound
  have hrep_dep : ∀ (ps : List Reg) (gs0 : List LayerGate) (u0 : Reg) (D0 : Nat),
      u0.dep ≤ D0 → (∀ i, i < ps.length → (ps.getD i regZero).dep ≤ D0 + i) →
      (bEmitRepeatLoop gs0 u0 ps).2.dep ≤ D0 + ps.length := by
    intro ps
    induction ps with
    | nil => intro _ _ _ h _; simpa [bEmitRepeatLoop] using h
    | cons p tl ih =>
      intro gs0 u0 D0 hu hp
      unfold bEmitRepeatLoop; dsimp only
      have hp0 : p.dep ≤ D0 := by simpa using hp 0 (by simp)
      have h1 : (bRepeatStep gs0 u0 p).2.dep ≤ D0 + 1 := by
        have : (bRepeatStep gs0 u0 p).2.dep = max u0.dep p.dep + 1 := by unfold bRepeatStep bPairWord; rfl
        omega
      have hih := ih (bRepeatStep gs0 u0 p).1 (bRepeatStep gs0 u0 p).2 (D0 + 1) h1 (fun i hi => by
        have h := hp (i + 1) (by simp; omega); simp only [List.getD_cons_succ] at h; omega)
      simp only [List.length_cons]; omega
  have hdB2 : rB.2.dep ≤ 2 + N := by
    have h := hrep_dep rPows.2 rPows.1 bEmitBase.rB 2 (by omega) (hpDep_bound 2)
    change rB.2.dep ≤ 2 + rPows.2.length at h; omega
  have hdD2 : rD.2.dep ≤ 2 + N := by
    have h := hrep_dep rPows.2 rB.1 bEmitBase.rD 2 (by omega) (hpDep_bound 2)
    change rD.2.dep ≤ 2 + rPows.2.length at h; omega
  -- Prove `MemHasPhaseC m4`
  have hm4_presBase : ∀ addr r, addr + 2 < 21 → memHasReg baseMemInit addr r → memHasReg m4 addr r := fun addr r hlt hr =>
    memStoreReg_disjoint (Or.inl (by omega)) (memStoreReg_disjoint (Or.inl (by omega))
      (memStoreReg_disjoint (Or.inl (by omega)) (memStoreReg_disjoint (Or.inl (by omega))
        (hm0_base addr r (by omega) hr))))
  have hm4_spec : MemHasPhaseC m4 rB.2 rD.2 rT.2 rBD.2 rPows.2 := by
    refine ⟨by simp [m4, m3, m2, m1, memStoreReg_length, hm0_len],
      hm4_presBase 0  bEmitBase.rC0 (by omega) baseMemInit_slots.2.1,
      hm4_presBase 3  bEmitBase.rC1 (by omega) baseMemInit_slots.2.2.1,
      hm4_presBase 6  bEmitBase.rId (by omega) baseMemInit_slots.2.2.2.1,
      hm4_presBase 9  bEmitBase.rB  (by omega) baseMemInit_slots.2.2.2.2.1,
      hm4_presBase 12 bEmitBase.rD  (by omega) baseMemInit_slots.2.2.2.2.2.1,
      hm4_presBase 15 bEmitBase.rGJ (by omega) baseMemInit_slots.2.2.2.2.2.2.1,
      hm4_presBase 18 bEmitBase.rH  (by omega) baseMemInit_slots.2.2.2.2.2.2.2,
      memStoreReg_disjoint (Or.inl (by omega)) hm3_B,
      memStoreReg_disjoint (Or.inl (by omega)) hm3_D,
      memStoreReg_disjoint (Or.inl (by omega)) (memStoreReg_self m2 27 rT.2 (by simp [m2, m1, memStoreReg_length, hm0_len]; omega)),
      memStoreReg_self m3 30 rBD.2 (by simp [m3, m2, m1, memStoreReg_length, hm0_len]; omega),
      fun i hi => memStoreReg_disjoint (Or.inr (by omega)) (memStoreReg_disjoint (Or.inr (by omega)) (hm2_pows i hi))⟩
  have hc := steps_append (steps_append (steps_append (steps_append (steps_append (steps_append s1 s2) s3) s4) s5) s6) s7
  unfold subEmitRepeatsAndBD
  refine ⟨t1 + t2 + t3 + (21 + 6) + (24 + 6) + t6 + (30 + 6), m4,
    rBD.2.pos, rBD.2.neg, rBD.2.dep, r3d, r4d, r5d, r6d, r7d, 32, ?_, hm4_spec, ?_⟩
  · rw [hpLen] at ht1 ht2 ht3; dsimp only [bInv] at ht6; omega
  · simpa [st6, st5, st4, st3, st2, st1, m4, m3, m2, m1, List.append_assoc] using hc

-- -----------------------------------------------------------------------------
-- Phase D Verification: `subEmitAllVars_steps`
-- -----------------------------------------------------------------------------

private def oneVarInnerWhile : Instr :=
  .whileNz .r9 (
    [ .dec .r9,
      .popStk .stk .r7 ] ++
    loadRegAtR7 .r3 .r4 .r5 ++
    [ .inc .r7, .inc .r7, .inc .r7,
      .popStk .stk .r8,
      .popStk .stk .r6,
      .ifEq .r8 .r6
        ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subConj)
        ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subRepeatStep) ]
  )

private theorem subEmitOneVar_loop_steps :
    ∀ (ps : List Reg) (target k D0 ptr : Nat) (gs : List LayerGate) (u : Reg) (kstk : List Nat) (st : MState),
      st.r0 = u.pos → st.r1 = u.neg → st.r2 = u.dep →
      st.r9 = ps.length → st.r11 = gs.length → st.gstk = gstkOf gs →
      st.stk = ptr :: k :: target :: kstk →
      u.dep ≤ D0 →
      (∀ t, t < ps.length → (ps.getD t regZero).dep ≤ D0 + t) →
      (∀ t, t < ps.length → memHasReg st.mem (ptr + 3 * t) (ps.getD t regZero)) →
      let res := bEmitOneVarLoop target k gs u ps
      ∃ t r3' r4' r5' r6' r7' r8',
        t ≤ ps.length * (29 * (D0 + ps.length) + 75) + 1 ∧
        Steps ⟨[oneVarInnerWhile], st⟩ t
          ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                         r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                         r9 := 0, r11 := res.1.length, gstk := gstkOf res.1,
                         stk := (ptr + 3 * ps.length) :: (k + ps.length) :: target :: kstk }⟩
  | [], target, k, D0, ptr, gs, u, kstk, st, h0, h1, h2, hr9, hr11, hgstk, hstk, _, _, _ => by
    refine ⟨1, st.r3, st.r4, st.r5, st.r6, st.r7, st.r8, by omega, steps_one ?_⟩
    simp only [bEmitOneVarLoop, List.length_nil, Nat.mul_zero, Nat.add_zero, oneVarInnerWhile, step1, MState.getReg, hr9]
    cases st; simp_all
  | p :: tl, target, k, D0, ptr, gs, u, kstk, st, h0, h1, h2, hr9, hr11, hgstk, hstk, huD, hpD, hmem => by
    let body : Prog :=
      [ .dec .r9, .popStk .stk .r7 ] ++ loadRegAtR7 .r3 .r4 .r5 ++
      [ .inc .r7, .inc .r7, .inc .r7, .popStk .stk .r8, .popStk .stk .r6,
        .ifEq .r8 .r6
          ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subConj)
          ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subRepeatStep) ]
    have hs0 : step1 ⟨[oneVarInnerWhile], st⟩ = some ⟨body ++ [oneVarInnerWhile], st⟩ := by
      simp [oneVarInnerWhile, body, step1, MState.getReg, hr9]
    have hpre : Steps ⟨[.dec .r9, .popStk .stk .r7], st⟩ 2
        ⟨[], { st with r7 := ptr, r9 := tl.length, stk := k :: target :: kstk }⟩ := by
      have a1 : step1 ⟨[.dec .r9, .popStk .stk .r7], st⟩ =
          some ⟨[.popStk .stk .r7], { st with r9 := tl.length }⟩ := by
        simp [step1, MState.getReg, MState.setReg, hr9]
      have a2 : step1 ⟨[.popStk .stk .r7], { st with r9 := tl.length }⟩ =
          some ⟨[], { st with r7 := ptr, r9 := tl.length, stk := k :: target :: kstk }⟩ := by
        simp [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]
      exact Steps.step a1 (Steps.step a2 (Steps.refl _))
    let st1 : MState := { st with r7 := ptr, r9 := tl.length, stk := k :: target :: kstk }
    have hmem0 : memHasReg st1.mem ptr p := by simpa [st1] using hmem 0 (by simp)
    have hload := loadRegAtR7_r345_steps ptr p st1 rfl hmem0
    let st2 : MState := { st1 with r3 := p.pos, r4 := p.neg, r5 := p.dep, r8 := ptr + 2 }
    have hmid : Steps ⟨[.inc .r7, .inc .r7, .inc .r7, .popStk .stk .r8, .popStk .stk .r6], st2⟩ 5
        ⟨[], { st2 with r6 := target, r7 := ptr + 3, r8 := k, stk := kstk }⟩ :=
      Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _)))))
    let st3 : MState := { st2 with r6 := target, r7 := ptr + 3, r8 := k, stk := kstk }
    let stepRes := if k == target then bConj gs u p else bRepeatStep gs u p
    have hbranch : ∃ tb r3a r4a r5a r6a r7a r8a, tb ≤ 29 * max u.dep p.dep + 56 ∧
        Steps ⟨[.ifEq .r8 .r6
          ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subConj)
          ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subRepeatStep)], st3⟩ tb
          ⟨[], { st3 with r0 := stepRes.2.pos, r1 := stepRes.2.neg, r2 := stepRes.2.dep,
                          r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                          r11 := stepRes.1.length, gstk := gstkOf stepRes.1,
                          stk := (ptr + 3) :: (k + 1) :: target :: kstk }⟩ := by
      have hpush4 : Steps ⟨[.inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7], st3⟩ 4
          ⟨[], { st3 with r8 := k + 1, stk := (ptr + 3) :: (k + 1) :: target :: kstk }⟩ :=
        Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _))))
      let st3b : MState := { st3 with r8 := k + 1, stk := (ptr + 3) :: (k + 1) :: target :: kstk }
      cases hkeq : (k == target) with
      | true =>
        have hif : step1 ⟨[.ifEq .r8 .r6
            ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subConj)
            ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subRepeatStep)], st3⟩ =
          some ⟨([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subConj), st3⟩ := by
          simp [step1, MState.getReg, st3, hkeq]
        rcases subConj_steps gs u p st3b h0 h1 h2 rfl rfl rfl hr11 hgstk
          with ⟨tc, r3a, r4a, r5a, r6a, r7a, r8a, htc, hc⟩
        refine ⟨1 + (4 + tc), r3a, r4a, r5a, r6a, r7a, r8a, by omega, ?_⟩
        have hcomb := Steps.step hif (steps_append hpush4 hc)
        have ht : 4 + tc + 1 = 1 + (4 + tc) := by omega
        rw [ht] at hcomb
        simpa [stepRes, hkeq, st3b] using hcomb
      | false =>
        have hif : step1 ⟨[.ifEq .r8 .r6
            ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subConj)
            ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subRepeatStep)], st3⟩ =
          some ⟨([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subRepeatStep), st3⟩ := by
          simp [step1, MState.getReg, st3, hkeq]
        rcases subRepeatStep_steps gs u p st3b h0 h1 h2 rfl rfl rfl hr11 hgstk
          with ⟨tc, r3a, r4a, r5a, r6a, r7a, r8a, htc, hc⟩
        refine ⟨1 + (4 + tc), r3a, r4a, r5a, r6a, r7a, r8a, by omega, ?_⟩
        have hcomb := Steps.step hif (steps_append hpush4 hc)
        have ht : 4 + tc + 1 = 1 + (4 + tc) := by omega
        rw [ht] at hcomb
        simpa [stepRes, hkeq, st3b] using hcomb
    rcases hbranch with ⟨tb, r3a, r4a, r5a, r6a, r7a, r8a, htb, hbr⟩
    let st4 : MState := { st3 with r0 := stepRes.2.pos, r1 := stepRes.2.neg, r2 := stepRes.2.dep,
                                   r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                   r11 := stepRes.1.length, gstk := gstkOf stepRes.1,
                                   stk := (ptr + 3) :: (k + 1) :: target :: kstk }
    have hp0 : p.dep ≤ D0 := by simpa using hpD 0 (by simp)
    have hu1_dep : stepRes.2.dep ≤ D0 + 1 := by
      have : stepRes.2.dep = max u.dep p.dep + 1 := by
        unfold stepRes
        split
        · unfold bConj bPairWord; rfl
        · unfold bRepeatStep bPairWord; rfl
      omega
    have htlD : ∀ t, t < tl.length → (tl.getD t regZero).dep ≤ (D0 + 1) + t := fun t ht => by
      have h := hpD (t + 1) (by simp; omega); simp only [List.getD_cons_succ] at h; omega
    have htlM : ∀ t, t < tl.length → memHasReg st4.mem ((ptr + 3) + 3 * t) (tl.getD t regZero) := fun t ht => by
      have h := hmem (t + 1) (by simp; omega); simp only [List.getD_cons_succ] at h
      have ha : ptr + 3 * (t + 1) = (ptr + 3) + 3 * t := by omega
      rwa [ha] at h
    rcases subEmitOneVar_loop_steps tl target (k + 1) (D0 + 1) (ptr + 3) stepRes.1 stepRes.2 kstk st4
      rfl rfl rfl rfl rfl rfl rfl hu1_dep htlD htlM
      with ⟨trest, r3', r4', r5', r6', r7', r8', htrest, hih⟩
    have hbody := steps_append (steps_append (steps_append hpre hload) hmid) hbr
    have hbody_eq : ([.dec .r9, .popStk .stk .r7] ++ loadRegAtR7 .r3 .r4 .r5 ++
        [.inc .r7, .inc .r7, .inc .r7, .popStk .stk .r8, .popStk .stk .r6]) ++
        [.ifEq .r8 .r6
          ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subConj)
          ([ .inc .r8, .pushStk .stk .r6, .pushStk .stk .r8, .pushStk .stk .r7 ] ++ subRepeatStep)] = body := by
      simp [body, List.append_assoc]
    rw [hbody_eq] at hbody
    have hfull := Steps.step hs0 (steps_append hbody hih)
    refine ⟨(2 + 6 + 5 + tb + trest) + 1, r3', r4', r5', r6', r7', r8', ?_, ?_⟩
    · have hDn : D0 + 1 + tl.length = D0 + (tl.length + 1) := by omega
      rw [hDn] at htrest
      have hmul : (tl.length + 1) * (29 * (D0 + (tl.length + 1)) + 75) =
          (29 * (D0 + (tl.length + 1)) + 75) + tl.length * (29 * (D0 + (tl.length + 1)) + 75) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simp only [List.length_cons]
      omega
    · have hptr : ptr + 3 + 3 * tl.length = ptr + 3 * (tl.length + 1) := by omega
      have hk1 : k + 1 + tl.length = k + (tl.length + 1) := by omega
      simpa [bEmitOneVarLoop, stepRes, st4, st3, st2, st1, hptr, hk1] using hfull

private def allVarsOuterWhile : Instr :=
  .whileStk .stk
    [ .popStk .stk .r6,
      .popStk .stk .r7,
      .ifZero .r6 [] (
        [ .dec .r6,
          .mov .r8 .r7, .inc .r8,
          .pushStk .stk .r8,
          .pushStk .stk .r6,
          .pushStk .stk .r7,
          .zero .r8,
          .pushStk .stk .r8 ] ++
        setImm .r8 33 ++
        [ .pushStk .stk .r8 ] ++
        loadRegAtImm 15 .r0 .r1 .r2 ++
        [ .mov .r9 .r10,
          oneVarInnerWhile,
          .popStk .stk .r7,
          .popStk .stk .r7,
          .popStk .stk .r7,
          .pushMem .r0, .pushMem .r1, .pushMem .r2 ]
      ) ]

private theorem subEmitAllVars_loop_steps (pows : List Reg)
    (hpD : ∀ t, t < pows.length → (pows.getD t regZero).dep ≤ 4 + t) :
    ∀ (rem i : Nat) (gs : List LayerGate) (st : MState),
      st.r10 = pows.length → st.r11 = gs.length → st.gstk = gstkOf gs →
      st.stk = [rem, i] →
      33 + 3 * pows.length ≤ st.mem.length →
      memHasReg st.mem 15 bEmitBase.rGJ →
      (∀ t, t < pows.length → memHasReg st.mem (33 + 3 * t) (pows.getD t regZero)) →
      let res := bEmitAllVarsAux bEmitBase.rGJ pows i rem gs
      ∃ t r0' r1' r2' r3' r4' r5' r6' r7' r8' r9',
        t ≤ rem * (pows.length * (29 * (4 + pows.length) + 75) + 80) + 5 ∧
        Steps ⟨[allVarsOuterWhile], st⟩ t
          ⟨[], { st with r0 := r0', r1 := r1', r2 := r2', r3 := r3', r4 := r4',
                         r5 := r5', r6 := r6', r7 := r7', r8 := r8', r9 := r9',
                         r11 := res.1.length, gstk := gstkOf res.1,
                         stk := [], mem := st.mem ++ flatRegs res.2 }⟩
  | 0, i, gs, st, _, hr11, hgstk, hstk, _, _, _ => by
    refine ⟨5, st.r0, st.r1, st.r2, st.r3, st.r4, st.r5, 0, i, st.r8, st.r9, by omega, ?_⟩
    simp only [bEmitAllVarsAux, flatRegs, List.append_nil]
    rw [← hr11, ← hgstk]
    refine Steps.step (by simp only [allVarsOuterWhile, step1, MState.getNatStk, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk]; rfl) ?_
    exact Steps.refl _
  | rem + 1, i, gs, st, h10, h11, hgstk, hstk, hmlen, hmGJ, hmPows => by
    let st1 : MState := { st with r6 := rem + 1, r7 := i, stk := [] }
    have hs1 : Steps ⟨[allVarsOuterWhile], st⟩ 4
        ⟨(([ .dec .r6, .mov .r8 .r7, .inc .r8, .pushStk .stk .r8, .pushStk .stk .r6,
             .pushStk .stk .r7, .zero .r8, .pushStk .stk .r8 ] ++
          setImm .r8 33 ++
          [ .pushStk .stk .r8 ] ++
          loadRegAtImm 15 .r0 .r1 .r2 ++
          [ .mov .r9 .r10, oneVarInnerWhile,
            .popStk .stk .r7, .popStk .stk .r7, .popStk .stk .r7,
            .pushMem .r0, .pushMem .r1, .pushMem .r2 ]) ++ [allVarsOuterWhile]),
         st1⟩ := by
      refine Steps.step (by simp only [allVarsOuterWhile, step1, MState.getNatStk, hstk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
      exact Steps.refl _
    let st2 : MState := { st with r6 := rem, r7 := i, r8 := 0, stk := [0, i, rem, i + 1] }
    have hs2 : Steps ⟨[.dec .r6, .mov .r8 .r7, .inc .r8, .pushStk .stk .r8, .pushStk .stk .r6,
                       .pushStk .stk .r7, .zero .r8, .pushStk .stk .r8], st1⟩ 8 ⟨[], st2⟩ := by
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, st1]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
      exact Steps.refl _
    have hs3 := setImm_steps .r8 33 st2
    let st3 : MState := { st with r6 := rem, r7 := i, r8 := 33, stk := [0, i, rem, i + 1] }
    have hs3' : Steps ⟨setImm .r8 33, st2⟩ 34 ⟨[], st3⟩ := hs3
    let st4 : MState := { st with r6 := rem, r7 := i, r8 := 33, stk := [33, 0, i, rem, i + 1] }
    have hs4 : Steps ⟨[.pushStk .stk .r8], st3⟩ 1 ⟨[], st4⟩ := steps_one rfl
    have hs5 := loadRegAtImm_r012_steps 15 bEmitBase.rGJ st4 hmGJ
    let st5 : MState := { st with r0 := bEmitBase.rGJ.pos, r1 := bEmitBase.rGJ.neg, r2 := bEmitBase.rGJ.dep,
                                  r6 := rem, r7 := i, r8 := 17, stk := [33, 0, i, rem, i + 1] }
    have hs5' : Steps ⟨loadRegAtImm 15 .r0 .r1 .r2, st4⟩ 21 ⟨[], st5⟩ := hs5
    let st6 : MState := { st with r0 := bEmitBase.rGJ.pos, r1 := bEmitBase.rGJ.neg, r2 := bEmitBase.rGJ.dep,
                                  r6 := rem, r7 := i, r8 := 17, r9 := pows.length, stk := [33, 0, i, rem, i + 1] }
    have hs6 : Steps ⟨[.mov .r9 .r10], st5⟩ 1 ⟨[], st6⟩ := by
      refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, st5, st6, h10]
    have hdGJ : bEmitBase.rGJ.dep = 4 := by decide +kernel
    let varRes := bEmitOneVarLoop i 0 gs bEmitBase.rGJ pows
    rcases subEmitOneVar_loop_steps pows i 0 4 33 gs bEmitBase.rGJ [rem, i + 1] st6
      rfl rfl rfl rfl h11 hgstk rfl (by omega) hpD hmPows
      with ⟨tv, r3a, r4a, r5a, r6a, r7a, r8a, htv, hs7⟩
    let st7 : MState := { st with r0 := varRes.2.pos, r1 := varRes.2.neg, r2 := varRes.2.dep,
                                  r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                  r9 := 0, r11 := varRes.1.length, gstk := gstkOf varRes.1,
                                  stk := [33 + 3 * pows.length, 0 + pows.length, i, rem, i + 1] }
    let st8 : MState := { st with r0 := varRes.2.pos, r1 := varRes.2.neg, r2 := varRes.2.dep,
                                  r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := i, r8 := r8a,
                                  r9 := 0, r11 := varRes.1.length, gstk := gstkOf varRes.1,
                                  stk := [rem, i + 1], mem := st.mem ++ flatReg varRes.2 }
    have hs8 : Steps ⟨[.popStk .stk .r7, .popStk .stk .r7, .popStk .stk .r7,
                       .pushMem .r0, .pushMem .r1, .pushMem .r2], st7⟩ 6 ⟨[], st8⟩ := by
      refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, st7]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, List.append_assoc]; rfl) ?_
      exact Steps.refl _
    have hmlen8 : 33 + 3 * pows.length ≤ st8.mem.length := by simp only [st8, List.length_append, flatReg]; omega
    have hmGJ8 : memHasReg st8.mem 15 bEmitBase.rGJ :=
      memHasReg_append_left (by omega) hmGJ
    have hmPows8 : ∀ t, t < pows.length → memHasReg st8.mem (33 + 3 * t) (pows.getD t regZero) := fun t ht =>
      memHasReg_append_left (by omega) (hmPows t ht)
    rcases subEmitAllVars_loop_steps pows hpD rem (i + 1) varRes.1 st8
      (by simp only [st8, h10]) rfl rfl rfl hmlen8 hmGJ8 hmPows8
      with ⟨trest, r0', r1', r2', r3', r4', r5', r6', r7', r8', r9', htrest, hih⟩
    have hbody := steps_append (steps_append (steps_append (steps_append (steps_append (steps_append hs2 hs3') hs4) hs5') hs6) hs7) hs8
    have hfull := steps_trans hs1 (steps_append (by simpa [List.append_assoc] using hbody) hih)
    refine ⟨4 + (8 + 34 + 1 + 21 + 1 + tv + 6 + trest), r0', r1', r2', r3', r4', r5', r6', r7', r8', r9', ?_, ?_⟩
    · have hmul : (rem + 1) * (pows.length * (29 * (4 + pows.length) + 75) + 80) =
          (pows.length * (29 * (4 + pows.length) + 75) + 80) +
          rem * (pows.length * (29 * (4 + pows.length) + 75) + 80) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    · simpa [bEmitAllVarsAux, varRes, st8, flatRegs, List.append_assoc] using hfull

/-- Complete memory invariant after Phases A–D (ready for Phase E `subEmitQBF` and Phase F `subEmitEpilogue`). -/
def MemHasPhaseD (mem : List Nat) (rB rD rT rBD : Reg) (pows vars : List Reg) : Prop :=
  mem.length = 33 + 3 * pows.length + 3 * vars.length ∧
  memHasReg mem 6  bEmitBase.rId ∧
  memHasReg mem 15 bEmitBase.rGJ ∧
  memHasReg mem 18 bEmitBase.rH  ∧
  memHasReg mem 21 rB ∧
  memHasReg mem 24 rD ∧
  memHasReg mem 27 rT ∧
  memHasReg mem 30 rBD ∧
  (∀ i, i < pows.length → memHasReg mem (33 + 3 * i) (pows.getD i regZero)) ∧
  (∀ i, i < vars.length → memHasReg mem (33 + 3 * pows.length + 3 * i) (vars.getD i regZero))

theorem subEmitAllVars_steps (N : Nat) (gs : List LayerGate) (rB rD rT rBD : Reg) (pows : List Reg) (st : MState)
    (hpLen : pows.length = N)
    (hpD : ∀ t, t < pows.length → (pows.getD t regZero).dep ≤ 4 + t)
    (h10 : st.r10 = N) (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs)
    (hstk : st.stk = []) (hmem : MemHasPhaseC st.mem rB rD rT rBD pows) :
    let res := bEmitAllVarsAux bEmitBase.rGJ pows 0 N gs
    ∃ t r0' r1' r2' r3' r4' r5' r6' r7' r8',
      t ≤ N * (N * (29 * (4 + N) + 75) + 80) + 10 ∧
      MemHasPhaseD (st.mem ++ flatRegs res.2) rB rD rT rBD pows res.2 ∧
      Steps ⟨subEmitAllVars, st⟩ t
        ⟨[], { st with r0 := r0', r1 := r1', r2 := r2', r3 := r3', r4 := r4',
                       r5 := r5', r6 := r6', r7 := r7', r8 := r8', r9 := 0,
                       r11 := res.1.length, gstk := gstkOf res.1,
                       stk := [], mem := st.mem ++ flatRegs res.2 }⟩ := by
  dsimp only
  let res := bEmitAllVarsAux bEmitBase.rGJ pows 0 N gs
  have hpre : Steps ⟨[.zero .r7, .pushStk .stk .r7, .pushStk .stk .r10], st⟩ 3
      ⟨[], { st with r7 := 0, stk := [N, 0] }⟩ := by
    refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.getReg, hstk]; rfl) ?_
    refine Steps.step ?_ (Steps.refl _)
    simp only [step1, MState.getNatStk, MState.setNatStk, MState.getReg]; rw [h10]
  rcases hmem with ⟨hmlen, _, _, hmId, _, _, hmGJ, hmH, hmB, hmD, hmT, hmBD, hmPows⟩
  let st1 : MState := { st with r7 := 0, stk := [N, 0] }
  rcases subEmitAllVars_loop_steps pows hpD N 0 gs st1
    (by simp only [st1, h10, hpLen]) h11 hgstk rfl (by simp only [st1]; omega) hmGJ hmPows
    with ⟨tlp, r0', r1', r2', r3', r4', r5', r6', r7', r8', r9', htlp, hlp⟩
  let st2 : MState := { st with r0 := r0', r1 := r1', r2 := r2', r3 := r3', r4 := r4',
                                r5 := r5', r6 := r6', r7 := r7', r8 := r8', r9 := r9',
                                r11 := res.1.length, gstk := gstkOf res.1,
                                stk := [], mem := st.mem ++ flatRegs res.2 }
  have hzr9 : Steps ⟨[.zero .r9], st2⟩ 1 ⟨[], { st2 with r9 := 0 }⟩ := steps_one rfl
  have hsub_eq : subEmitAllVars = ([.zero .r7, .pushStk .stk .r7, .pushStk .stk .r10] ++ [allVarsOuterWhile]) ++ [.zero .r9] := rfl
  rw [hsub_eq]
  have hc := steps_append (steps_append hpre hlp) hzr9
  have hmD_spec : MemHasPhaseD (st.mem ++ flatRegs res.2) rB rD rT rBD pows res.2 := by
    refine ⟨by rw [List.length_append, hmlen, flatRegs_length],
      memHasReg_append_left (by omega) hmId,
      memHasReg_append_left (by omega) hmGJ,
      memHasReg_append_left (by omega) hmH,
      memHasReg_append_left (by omega) hmB,
      memHasReg_append_left (by omega) hmD,
      memHasReg_append_left (by omega) hmT,
      memHasReg_append_left (by omega) hmBD,
      fun i hi => memHasReg_append_left (by omega) (hmPows i hi),
      fun i hi => ?_⟩
    have h := memHasReg_flatRegs st.mem [] res.2 i regZero hi
    simpa [hmlen] using h
  refine ⟨3 + tlp + 1, r0', r1', r2', r3', r4', r5', r6', r7', r8', by rw [hpLen] at htlp; omega, hmD_spec, ?_⟩
  simpa [st2, st1] using hc

-- -----------------------------------------------------------------------------
-- Phase E Verification: Adversarial-Proof `subDecodeBoundedNat` & `subEmitQBF_steps`
-- -----------------------------------------------------------------------------

private theorem skipBinNatS0Discard_loop_aux :
    ∀ (fuel k : Nat), k < fuel → ∀ (rest : List Bool) (st : MState),
      st.r4 = 1 → st.s0 = encodeBinNat k ++ rest →
      ∃ t ≤ 4 * (encodeBinNat k).length,
        Steps ⟨[.whileNz .r4 [.ifBit .s0 [.zero .r4] [.zero .r4] [.ifBit .s0 [.zero .r4] [] []]]], st⟩ t
              ⟨[], { st with r4 := 0, s0 := rest }⟩
  | 0, _, hlt, _, _, _, _ => False.elim (Nat.not_lt_zero _ hlt)
  | _ + 1, 0, _, rest, st, hr4, hs0 => by
    rw [encodeBinNat_zero] at hs0 ⊢
    refine ⟨4, by decide, ?_⟩
    refine Steps.step (by simp only [step1, MState.getReg, hr4]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0, List.cons_append, List.nil_append]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    exact Steps.refl _
  | fuel + 1, m + 1, hlt, rest, st, hr4, hs0 => by
    have hdiv : (m + 1) / 2 < fuel :=
      Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.succ_pos m) (Nat.lt_succ_self 1)) (Nat.le_of_lt_succ hlt)
    let bit := ((m + 1) % 2 == 1)
    rw [encodeBinNat_succ] at hs0 ⊢
    have hpre : Steps ⟨[.whileNz .r4 [.ifBit .s0 [.zero .r4] [.zero .r4] [.ifBit .s0 [.zero .r4] [] []]]], st⟩ 3
        ⟨[.whileNz .r4 [.ifBit .s0 [.zero .r4] [.zero .r4] [.ifBit .s0 [.zero .r4] [] []]]],
         { st with s0 := encodeBinNat ((m + 1) / 2) ++ rest }⟩ := by
      refine Steps.step (by simp only [step1, MState.getReg, hr4]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0, List.cons_append]; rfl) ?_
      cases hbit : ((m + 1) % 2 == 1) <;>
        (refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, List.nil_append]; rfl) ?_; exact Steps.refl _)
    rcases skipBinNatS0Discard_loop_aux fuel ((m + 1) / 2) hdiv rest { st with s0 := encodeBinNat ((m + 1) / 2) ++ rest } hr4 rfl
      with ⟨t', ht', hih⟩
    exact ⟨3 + t', by simp; omega, steps_trans hpre hih⟩

theorem skipBinNatS0Discard_steps (k : Nat) (rest : List Bool) (st : MState)
    (hs0 : st.s0 = encodeBinNat k ++ rest) :
    ∃ t ≤ 4 * (encodeBinNat k).length + 2,
      Steps ⟨skipBinNatS0Discard, st⟩ t ⟨[], { st with r4 := 0, s0 := rest }⟩ := by
  have hinit : Steps ⟨[.zero .r4, .inc .r4], st⟩ 2 ⟨[], { st with r4 := 1 }⟩ :=
    Steps.step rfl (Steps.step rfl (Steps.refl _))
  rcases skipBinNatS0Discard_loop_aux (k + 1) k (Nat.lt_succ_self k) rest { st with r4 := 1 } rfl hs0
    with ⟨t, ht, hlp⟩
  have hprog : skipBinNatS0Discard =
      [.zero .r4, .inc .r4] ++ [.whileNz .r4 [.ifBit .s0 [.zero .r4] [.zero .r4] [.ifBit .s0 [.zero .r4] [] []]]] := rfl
  rw [hprog]
  exact ⟨2 + t, by omega, steps_append hinit hlp⟩

private theorem addR1ToR0_steps :
    ∀ (a : Nat) (st : MState), st.r5 = a →
      Steps ⟨[.whileNz .r5 [.dec .r5, .inc .r0]], st⟩ (3 * a + 1)
            ⟨[], { st with r0 := st.r0 + a, r5 := 0 }⟩
  | 0, st, h5 => by
    refine steps_one ?_; simp only [step1, MState.getReg, h5, Nat.add_zero]; cases st; simp_all
  | a + 1, st, h5 => by
    have hpre : Steps ⟨[.whileNz .r5 [.dec .r5, .inc .r0]], st⟩ 3
        ⟨[.whileNz .r5 [.dec .r5, .inc .r0]], { st with r0 := st.r0 + 1, r5 := a }⟩ := by
      refine Steps.step (by simp only [step1, MState.getReg, h5]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, h5]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      exact Steps.refl _
    have hih := addR1ToR0_steps a { st with r0 := st.r0 + 1, r5 := a } rfl
    have hcomb := steps_trans hpre hih
    have ht : 3 + (3 * a + 1) = 3 * (a + 1) + 1 := by omega
    have ha : st.r0 + 1 + a = st.r0 + (a + 1) := by omega
    rw [ht] at hcomb
    simpa only [ha] using hcomb

private theorem addR1ToR1_steps :
    ∀ (a : Nat) (st : MState), st.r5 = a →
      Steps ⟨[.whileNz .r5 [.dec .r5, .inc .r1]], st⟩ (3 * a + 1)
            ⟨[], { st with r1 := st.r1 + a, r5 := 0 }⟩
  | 0, st, h5 => by
    refine steps_one ?_; simp only [step1, MState.getReg, h5, Nat.add_zero]; cases st; simp_all
  | a + 1, st, h5 => by
    have hpre : Steps ⟨[.whileNz .r5 [.dec .r5, .inc .r1]], st⟩ 3
        ⟨[.whileNz .r5 [.dec .r5, .inc .r1]], { st with r1 := st.r1 + 1, r5 := a }⟩ := by
      refine Steps.step (by simp only [step1, MState.getReg, h5]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, h5]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      exact Steps.refl _
    have hih := addR1ToR1_steps a { st with r1 := st.r1 + 1, r5 := a } rfl
    have hcomb := steps_trans hpre hih
    have ht : 3 + (3 * a + 1) = 3 * (a + 1) + 1 := by omega
    have ha : st.r1 + 1 + a = st.r1 + (a + 1) := by omega
    rw [ht] at hcomb
    simpa only [ha] using hcomb

private def decodeWhileInstr : Instr :=
  .whileNz .r4
    [ .ifBit .s0
        [.zero .r4]
        [.zero .r4]
        [ .ifBit .s0 [.zero .r4] []
            [ .ifZero .r3
                [ .ifZero .r2
                    [ .mov .r5 .r1,
                      .whileNz .r5 [.dec .r5, .inc .r0],
                      .mov .r5 .r9, .sub .r5 .r0,
                      .ifZero .r5 [.inc .r2] [] ]
                    [] ]
                [.inc .r2] ],
          .ifZero .r3
            [ .mov .r5 .r1,
              .whileNz .r5 [.dec .r5, .inc .r1],
              .mov .r5 .r9, .sub .r5 .r1,
              .ifZero .r5 [.inc .r3] [] ]
            [] ] ]

private def decodePot (d pow : Nat) : Nat → Nat
  | 0     => 12 * d - 6 * pow
  | _ + 1 => 0

private theorem decodeLoop_aux :
    ∀ (fuel k : Nat), k < fuel →
    ∀ (d acc pow ovf powOvf : Nat) (rest : List Bool) (st : MState),
      1 ≤ d → st.r9 = d →
      st.r0 = acc → st.r1 = pow → st.r2 = ovf → st.r3 = powOvf → st.r4 = 1 →
      st.s0 = encodeBinNat k ++ rest →
      (ovf = 0 → acc < d) →
      (powOvf = 0 → 1 ≤ pow ∧ pow ≤ d) →
      ∃ t r0' r1' r2' r3' r5',
        t ≤ decodePot d pow powOvf + 18 * (encodeBinNat k).length + 4 ∧
        ((ovf = 0 ∧ (k = 0 ∨ (powOvf = 0 ∧ acc + k * pow < d)) → r2' = 0 ∧ r0' = acc + k * pow) ∧
         (¬ (ovf = 0 ∧ (k = 0 ∨ (powOvf = 0 ∧ acc + k * pow < d))) → 0 < r2')) ∧
        Steps ⟨[decodeWhileInstr], st⟩ t
              ⟨[], { st with r0 := r0', r1 := r1', r2 := r2', r3 := r3', r4 := 0, r5 := r5', s0 := rest }⟩
  | 0, _, hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => False.elim (Nat.not_lt_zero _ hlt)
  | _ + 1, 0, _, d, acc, pow, ovf, powOvf, rest, st, _, _, h0, h1, h2, h3, h4, hs0, _, _ => by
    rw [encodeBinNat_zero] at hs0 ⊢
    refine ⟨4, acc, pow, ovf, powOvf, st.r5, by omega,
      ⟨fun h => ⟨h.1, by rw [Nat.zero_mul, Nat.add_zero]⟩,
       fun h => match ovf, h with | 0, h => False.elim (h ⟨rfl, Or.inl rfl⟩) | _ + 1, _ => Nat.zero_lt_succ _⟩, ?_⟩
    refine Steps.step (by simp only [decodeWhileInstr, step1, MState.getReg, h4]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0, List.cons_append, List.nil_append]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    have heq : { st with r4 := 0, s0 := rest } =
        { st with r0 := acc, r1 := pow, r2 := ovf, r3 := powOvf, r4 := 0, r5 := st.r5, s0 := rest } := by
      cases st; simp_all
    rw [heq]; exact Steps.refl _
  | fuel + 1, m + 1, hlt, d, acc, pow, ovf, powOvf, rest, st, hd, hr9, h0, h1, h2, h3, h4, hs0, hovf, hpow => by
    have hdiv : (m + 1) / 2 < fuel :=
      Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.succ_pos m) (Nat.lt_succ_self 1)) (Nat.le_of_lt_succ hlt)
    let bit := ((m + 1) % 2 == 1)
    let q := (m + 1) / 2
    have hdm : 2 * q + (if bit then 1 else 0) = m + 1 := by
      have h1 := Nat.div_add_mod (m + 1) 2
      have h2 := Nat.mod_lt (m + 1) (Nat.zero_lt_succ 1)
      dsimp only [bit, q]
      cases hmod : (m + 1) % 2 with
      | zero => rw [hmod] at h1; exact h1
      | succ r => cases r with | zero => rw [hmod] at h1; exact h1 | succ _ => rw [hmod] at h2; omega
    rw [encodeBinNat_succ] at hs0 ⊢
    let doubleProg : Prog :=
      [ .ifZero .r3
          [ .mov .r5 .r1,
            .whileNz .r5 [.dec .r5, .inc .r1],
            .mov .r5 .r9, .sub .r5 .r1,
            .ifZero .r5 [.inc .r3] [] ]
          [] ]
    let bitProg : Prog :=
      [ .ifZero .r3
          [ .ifZero .r2
              [ .mov .r5 .r1,
                .whileNz .r5 [.dec .r5, .inc .r0],
                .mov .r5 .r9, .sub .r5 .r0,
                .ifZero .r5 [.inc .r2] [] ]
              [] ]
          [.inc .r2] ]
    let stA : MState := { st with s0 := encodeBinNat q ++ rest }
    -- Execute bit update (`st → stB`)
    have hBit : ∃ tb acc1 ovf1 r5a,
        tb ≤ (match powOvf with | 0 => 3 * pow + 11 | _ + 1 => 5) ∧
        (if bit then
           if powOvf = 0 then
             if ovf = 0 then
               acc1 = acc + pow ∧ (if acc + pow < d then ovf1 = 0 else 0 < ovf1)
             else 0 < ovf1
           else 0 < ovf1
         else acc1 = acc ∧ ovf1 = ovf) ∧
        Steps ⟨[decodeWhileInstr], st⟩ tb
              ⟨doubleProg ++ [decodeWhileInstr], { stA with r0 := acc1, r2 := ovf1, r5 := r5a }⟩ := by
      cases hbit : bit with
      | false =>
        refine ⟨3, acc, ovf, st.r5, by cases powOvf <;> (dsimp only; omega), by simp only [Bool.false_eq_true, ite_false, and_self], ?_⟩
        refine Steps.step (by simp only [decodeWhileInstr, step1, MState.getReg, h4]; rfl) ?_
        refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0, List.cons_append]; rfl) ?_
        refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, bit, hbit, List.nil_append]; rfl) ?_
        have heq : stA = { stA with r0 := acc, r2 := ovf, r5 := st.r5 } := by
          dsimp only [stA]; cases st; simp_all
        rw [← heq]; exact Steps.refl _
      | true =>
        have hpop : Steps ⟨[decodeWhileInstr], st⟩ 3 ⟨bitProg ++ (doubleProg ++ [decodeWhileInstr]), stA⟩ := by
          refine Steps.step (by simp only [decodeWhileInstr, step1, MState.getReg, h4]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0, List.cons_append]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, bit, hbit, List.cons_append]; rfl) ?_
          exact Steps.refl _
        cases powOvf with
        | succ po' =>
          have hinc : Steps ⟨bitProg, stA⟩ 2 ⟨[], { stA with r2 := ovf + 1 }⟩ := by
            have s1 : step1 ⟨bitProg, stA⟩ = some ⟨[.inc .r2], stA⟩ := by
              simp [bitProg, step1, MState.getReg, stA, h3]
            have s2 : step1 ⟨[.inc .r2], stA⟩ = some ⟨[], { stA with r2 := ovf + 1 }⟩ := by
              simp [step1, MState.getReg, MState.setReg, stA, h2]
            exact Steps.step s1 (Steps.step s2 (Steps.refl _))
          refine ⟨3 + 2, acc, ovf + 1, st.r5, by dsimp only; omega, by simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.zero_lt_succ], ?_⟩
          have hf := steps_frame (doubleProg ++ [decodeWhileInstr]) hinc
          simp only [List.nil_append] at hf
          have heq : { stA with r2 := ovf + 1 } = { stA with r0 := acc, r2 := ovf + 1, r5 := st.r5 } := by
            dsimp only [stA]; cases st; simp_all
          rw [heq] at hf
          exact steps_trans hpop hf
        | zero =>
          cases ovf with
          | succ ov' =>
            have hskip : Steps ⟨bitProg, stA⟩ 2 ⟨[], stA⟩ := by
              have s1 : step1 ⟨bitProg, stA⟩ = some ⟨[.ifZero .r2 [.mov .r5 .r1, .whileNz .r5 [.dec .r5, .inc .r0], .mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []] []], stA⟩ := by
                simp [bitProg, step1, MState.getReg, stA, h3]
              have s2 : step1 ⟨[.ifZero .r2 [.mov .r5 .r1, .whileNz .r5 [.dec .r5, .inc .r0], .mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []] []], stA⟩ = some ⟨[], stA⟩ := by
                simp [step1, MState.getReg, stA, h2]
              exact Steps.step s1 (Steps.step s2 (Steps.refl _))
            refine ⟨3 + 2, acc, ov' + 1, st.r5, by dsimp only; omega, by simp only [ite_true, Nat.succ_ne_zero, ite_false, Nat.zero_lt_succ], ?_⟩
            have hf := steps_frame (doubleProg ++ [decodeWhileInstr]) hskip
            simp only [List.nil_append] at hf
            have heq : stA = { stA with r0 := acc, r2 := ov' + 1, r5 := st.r5 } := by
              dsimp only [stA]; cases st; simp_all
            rw [← heq]; exact steps_trans hpop hf
          | zero =>
            have hbp1 : Steps ⟨bitProg, stA⟩ 3
                ⟨[.whileNz .r5 [.dec .r5, .inc .r0]] ++ [.mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []],
                 { stA with r5 := pow }⟩ := by
              have s1 : step1 ⟨bitProg, stA⟩ =
                  some ⟨[.ifZero .r2 [.mov .r5 .r1, .whileNz .r5 [.dec .r5, .inc .r0], .mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []] []], stA⟩ := by
                simp [bitProg, step1, MState.getReg, stA, h3]
              have s2 : step1 ⟨[.ifZero .r2 [.mov .r5 .r1, .whileNz .r5 [.dec .r5, .inc .r0], .mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []] []], stA⟩ =
                  some ⟨[.mov .r5 .r1, .whileNz .r5 [.dec .r5, .inc .r0], .mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []], stA⟩ := by
                simp [step1, MState.getReg, stA, h2]
              have s3 : step1 ⟨[.mov .r5 .r1, .whileNz .r5 [.dec .r5, .inc .r0], .mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []], stA⟩ =
                  some ⟨[.whileNz .r5 [.dec .r5, .inc .r0], .mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []], { stA with r5 := pow }⟩ := by
                simp [step1, MState.getReg, MState.setReg, stA, h1]
              exact Steps.step s1 (Steps.step s2 (Steps.step s3 (Steps.refl _)))
            have hadd := addR1ToR0_steps pow { stA with r5 := pow } rfl
            have hadd_eq : { stA with r0 := stA.r0 + pow, r5 := 0 } = { stA with r0 := acc + pow, r5 := 0 } := by
              simp only [stA, h0]
            rw [hadd_eq] at hadd
            have hadd' := steps_frame [.mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []] hadd
            simp only [List.nil_append] at hadd'
            let stA2 : MState := { stA with r0 := acc + pow, r5 := 0 }
            cases hdiff : d - (acc + pow) with
            | zero =>
              have hge : ¬ (acc + pow < d) := by omega
              have hchk : Steps ⟨[.mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []], stA2⟩ 4
                  ⟨[], { stA with r0 := acc + pow, r2 := 1, r5 := 0 }⟩ := by
                have a1 : step1 ⟨[.mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []], stA2⟩ =
                    some ⟨[.sub .r5 .r0, .ifZero .r5 [.inc .r2] []], { stA2 with r5 := d }⟩ := by
                  simp [step1, MState.getReg, MState.setReg, stA2, stA, hr9]
                have a2 : step1 ⟨[.sub .r5 .r0, .ifZero .r5 [.inc .r2] []], { stA2 with r5 := d }⟩ =
                    some ⟨[.ifZero .r5 [.inc .r2] []], { stA2 with r5 := 0 }⟩ := by
                  simp [step1, MState.getReg, MState.setReg, stA2, hdiff]
                have a3 : step1 ⟨[.ifZero .r5 [.inc .r2] []], { stA2 with r5 := 0 }⟩ =
                    some ⟨[.inc .r2], { stA2 with r5 := 0 }⟩ := rfl
                have a4 : step1 ⟨[.inc .r2], { stA2 with r5 := 0 }⟩ =
                    some ⟨[], { stA with r0 := acc + pow, r2 := 1, r5 := 0 }⟩ := by
                  simp [step1, MState.getReg, MState.setReg, stA2, stA, h2]
                exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.refl _))))
              have hball := steps_trans (steps_trans hbp1 hadd') hchk
              have hf := steps_frame (doubleProg ++ [decodeWhileInstr]) hball
              simp only [List.nil_append] at hf
              refine ⟨3 + (3 + (3 * pow + 1) + 4), acc + pow, 1, 0, by dsimp only; omega, by simp only [ite_true, hge, ite_false, Nat.zero_lt_succ, and_self], steps_trans hpop hf⟩
            | succ diff' =>
              have hlt' : acc + pow < d := by omega
              have hchk : Steps ⟨[.mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []], stA2⟩ 3
                  ⟨[], { stA with r0 := acc + pow, r2 := 0, r5 := diff' + 1 }⟩ := by
                have a1 : step1 ⟨[.mov .r5 .r9, .sub .r5 .r0, .ifZero .r5 [.inc .r2] []], stA2⟩ =
                    some ⟨[.sub .r5 .r0, .ifZero .r5 [.inc .r2] []], { stA2 with r5 := d }⟩ := by
                  simp [step1, MState.getReg, MState.setReg, stA2, stA, hr9]
                have a2 : step1 ⟨[.sub .r5 .r0, .ifZero .r5 [.inc .r2] []], { stA2 with r5 := d }⟩ =
                    some ⟨[.ifZero .r5 [.inc .r2] []], { stA2 with r5 := diff' + 1 }⟩ := by
                  simp [step1, MState.getReg, MState.setReg, stA2, hdiff]
                have a3 : step1 ⟨[.ifZero .r5 [.inc .r2] []], { stA2 with r5 := diff' + 1 }⟩ =
                    some ⟨[], { stA with r0 := acc + pow, r2 := 0, r5 := diff' + 1 }⟩ := by
                  simp only [step1, MState.getReg, List.nil_append]
                  congr 1; dsimp only [stA2, stA]; cases st; simp_all
                exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.refl _)))
              have hball := steps_trans (steps_trans hbp1 hadd') hchk
              have hf := steps_frame (doubleProg ++ [decodeWhileInstr]) hball
              simp only [List.nil_append] at hf
              refine ⟨3 + (3 + (3 * pow + 1) + 3), acc + pow, 0, diff' + 1, by dsimp only; omega, by simp only [ite_true, hlt', and_self], steps_trans hpop hf⟩
    rcases hBit with ⟨tb, acc1, ovf1, r5a, htb, hbitSpec, sBit⟩
    let stB : MState := { stA with r0 := acc1, r2 := ovf1, r5 := r5a }
    -- Execute doubling update (`stB → stC`)
    have hDbl : ∃ td pow1 powOvf1 r5b,
        td ≤ (match powOvf with | 0 => 3 * pow + 7 | _ + 1 => 1) ∧
        (if powOvf = 0 then
           pow1 = 2 * pow ∧ (if 2 * pow < d then powOvf1 = 0 else powOvf1 = 1)
         else powOvf1 = powOvf ∧ 0 < powOvf1) ∧
        Steps ⟨doubleProg, stB⟩ td ⟨[], { stB with r1 := pow1, r3 := powOvf1, r5 := r5b }⟩ := by
      cases powOvf with
      | succ po' =>
        refine ⟨1, pow, po' + 1, r5a, by dsimp only; omega, by simp only [Nat.succ_ne_zero, ite_false, Nat.zero_lt_succ, and_self], ?_⟩
        refine steps_one ?_
        simp only [doubleProg, step1, MState.getReg, stB, stA, h3, List.nil_append]
        congr 1; dsimp only [stB, stA]; cases st; simp_all
      | zero =>
        have hdp1 : Steps ⟨doubleProg, stB⟩ 2
            ⟨[.whileNz .r5 [.dec .r5, .inc .r1]] ++ [.mov .r5 .r9, .sub .r5 .r1, .ifZero .r5 [.inc .r3] []],
             { stB with r5 := pow }⟩ := by
          have s1 : step1 ⟨doubleProg, stB⟩ =
              some ⟨[.mov .r5 .r1, .whileNz .r5 [.dec .r5, .inc .r1], .mov .r5 .r9, .sub .r5 .r1, .ifZero .r5 [.inc .r3] []], stB⟩ := by
            simp [doubleProg, step1, MState.getReg, stB, stA, h3]
          have s2 : step1 ⟨[.mov .r5 .r1, .whileNz .r5 [.dec .r5, .inc .r1], .mov .r5 .r9, .sub .r5 .r1, .ifZero .r5 [.inc .r3] []], stB⟩ =
              some ⟨[.whileNz .r5 [.dec .r5, .inc .r1], .mov .r5 .r9, .sub .r5 .r1, .ifZero .r5 [.inc .r3] []], { stB with r5 := pow }⟩ := by
            simp [step1, MState.getReg, MState.setReg, stB, stA, h1]
          exact Steps.step s1 (Steps.step s2 (Steps.refl _))
        have hadd := addR1ToR1_steps pow { stB with r5 := pow } rfl
        have hadd_eq : { stB with r1 := stB.r1 + pow, r5 := 0 } = { stB with r1 := 2 * pow, r5 := 0 } := by
          simp only [stB, stA, h1]; congr 1; omega
        rw [hadd_eq] at hadd
        have hadd' := steps_frame [.mov .r5 .r9, .sub .r5 .r1, .ifZero .r5 [.inc .r3] []] hadd
        simp only [List.nil_append] at hadd'
        let stB2 : MState := { stB with r1 := 2 * pow, r5 := 0 }
        cases hdiff : d - 2 * pow with
        | zero =>
          have hge : ¬ (2 * pow < d) := by omega
          have hchk : Steps ⟨[.mov .r5 .r9, .sub .r5 .r1, .ifZero .r5 [.inc .r3] []], stB2⟩ 4
              ⟨[], { stB with r1 := 2 * pow, r3 := 1, r5 := 0 }⟩ := by
            have a1 : step1 ⟨[.mov .r5 .r9, .sub .r5 .r1, .ifZero .r5 [.inc .r3] []], stB2⟩ =
                some ⟨[.sub .r5 .r1, .ifZero .r5 [.inc .r3] []], { stB2 with r5 := d }⟩ := by
              simp [step1, MState.getReg, MState.setReg, stB2, stB, stA, hr9]
            have a2 : step1 ⟨[.sub .r5 .r1, .ifZero .r5 [.inc .r3] []], { stB2 with r5 := d }⟩ =
                some ⟨[.ifZero .r5 [.inc .r3] []], { stB2 with r5 := 0 }⟩ := by
              simp [step1, MState.getReg, MState.setReg, stB2, hdiff]
            have a3 : step1 ⟨[.ifZero .r5 [.inc .r3] []], { stB2 with r5 := 0 }⟩ =
                some ⟨[.inc .r3], { stB2 with r5 := 0 }⟩ := rfl
            have a4 : step1 ⟨[.inc .r3], { stB2 with r5 := 0 }⟩ =
                some ⟨[], { stB with r1 := 2 * pow, r3 := 1, r5 := 0 }⟩ := by
              simp [step1, MState.getReg, MState.setReg, stB2, stB, stA, h3]
            exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.step a4 (Steps.refl _))))
          refine ⟨2 + (3 * pow + 1) + 4, 2 * pow, 1, 0, by dsimp only; omega, by simp only [ite_true, hge, ite_false, and_self],
            steps_trans (steps_trans hdp1 hadd') hchk⟩
        | succ diff' =>
          have hlt' : 2 * pow < d := by omega
          have hchk : Steps ⟨[.mov .r5 .r9, .sub .r5 .r1, .ifZero .r5 [.inc .r3] []], stB2⟩ 3
              ⟨[], { stB with r1 := 2 * pow, r3 := 0, r5 := diff' + 1 }⟩ := by
            have a1 : step1 ⟨[.mov .r5 .r9, .sub .r5 .r1, .ifZero .r5 [.inc .r3] []], stB2⟩ =
                some ⟨[.sub .r5 .r1, .ifZero .r5 [.inc .r3] []], { stB2 with r5 := d }⟩ := by
              simp [step1, MState.getReg, MState.setReg, stB2, stB, stA, hr9]
            have a2 : step1 ⟨[.sub .r5 .r1, .ifZero .r5 [.inc .r3] []], { stB2 with r5 := d }⟩ =
                some ⟨[.ifZero .r5 [.inc .r3] []], { stB2 with r5 := diff' + 1 }⟩ := by
              simp [step1, MState.getReg, MState.setReg, stB2, hdiff]
            have a3 : step1 ⟨[.ifZero .r5 [.inc .r3] []], { stB2 with r5 := diff' + 1 }⟩ =
                some ⟨[], { stB with r1 := 2 * pow, r3 := 0, r5 := diff' + 1 }⟩ := by
              simp only [step1, MState.getReg, List.nil_append]
              congr 1; dsimp only [stB2, stB, stA]; cases st; simp_all
            exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.refl _)))
          refine ⟨2 + (3 * pow + 1) + 3, 2 * pow, 0, diff' + 1, by dsimp only; omega, by simp only [ite_true, hlt', and_self],
            steps_trans (steps_trans hdp1 hadd') hchk⟩
    rcases hDbl with ⟨td, pow1, powOvf1, r5b, htd, hdblSpec, sDbl⟩
    let stC : MState := { stB with r1 := pow1, r3 := powOvf1, r5 := r5b }
    have hovf1 : ovf1 = 0 → acc1 < d := by
      intro h01
      cases hbit : bit with
      | false => rw [hbit] at hbitSpec; simp only [Bool.false_eq_true, ite_false] at hbitSpec; exact hbitSpec.1 ▸ hovf (hbitSpec.2 ▸ h01)
      | true =>
        rw [hbit] at hbitSpec; simp only [ite_true] at hbitSpec
        cases powOvf with
        | succ _ => simp only [Nat.succ_ne_zero, ite_false] at hbitSpec; omega
        | zero =>
          simp only [ite_true] at hbitSpec
          cases ovf with
          | succ _ => simp only [Nat.succ_ne_zero, ite_false] at hbitSpec; omega
          | zero =>
            simp only [ite_true] at hbitSpec
            by_cases hlt' : acc + pow < d
            · rw [hbitSpec.1]; exact hlt'
            · simp only [hlt', ite_false] at hbitSpec; omega
    have hpow1 : powOvf1 = 0 → 1 ≤ pow1 ∧ pow1 ≤ d := by
      intro hpo1
      cases powOvf with
      | succ _ => simp only [Nat.succ_ne_zero, ite_false] at hdblSpec; omega
      | zero =>
        simp only [ite_true] at hdblSpec
        have hp0 := hpow rfl
        by_cases hlt' : 2 * pow < d
        · rw [hdblSpec.1]; exact ⟨by omega, by omega⟩
        · simp only [hlt', ite_false] at hdblSpec; omega
    rcases decodeLoop_aux fuel q hdiv d acc1 pow1 ovf1 powOvf1 rest stC hd hr9 rfl rfl rfl rfl h4 rfl hovf1 hpow1
      with ⟨trest, r0', r1', r2', r3', r5', htrest, hresSpec, sRest⟩
    have hpot_drop : tb + td + decodePot d pow1 powOvf1 ≤ decodePot d pow powOvf + 18 := by
      cases powOvf with
      | succ po' =>
        dsimp only at htb htd
        have hpo1 : powOvf1 = po' + 1 := by simp only [Nat.succ_ne_zero, ite_false] at hdblSpec; exact hdblSpec.1
        rw [hpo1]; simp only [decodePot]; omega
      | zero =>
        dsimp only at htb htd
        have hp0 := hpow rfl
        simp only [ite_true] at hdblSpec
        by_cases hlt' : 2 * pow < d
        · simp only [hlt', ite_true] at hdblSpec
          rw [hdblSpec.1, hdblSpec.2]; simp only [decodePot]; omega
        · simp only [hlt', ite_false] at hdblSpec
          rw [hdblSpec.2]; simp only [decodePot]; omega
    have hsem : (ovf = 0 ∧ (m + 1 = 0 ∨ (powOvf = 0 ∧ acc + (m + 1) * pow < d)) → r2' = 0 ∧ r0' = acc + (m + 1) * pow) ∧
                (¬ (ovf = 0 ∧ (m + 1 = 0 ∨ (powOvf = 0 ∧ acc + (m + 1) * pow < d))) → 0 < r2') := by
      constructor
      · rintro ⟨hov0, h0 | ⟨hpo0, hltM⟩⟩
        · omega
        · subst hov0; subst hpo0
          simp only [ite_true] at hdblSpec
          have hp0 := hpow rfl
          cases hbit : bit with
          | false =>
            rw [hbit] at hbitSpec hdm; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hbitSpec hdm
            have hqpos : 0 < q := by omega
            have hlt2 : 2 * pow < d := by
              have h1 : 2 * pow ≤ 2 * q * pow := Nat.mul_le_mul_right pow (by omega)
              rw [hdm] at h1; omega
            simp only [hlt2, ite_true] at hdblSpec
            have hsum : acc1 + q * pow1 = acc + (m + 1) * pow := by
              rw [hbitSpec.1, hdblSpec.1, ← hdm]
              have hq2 : q * (2 * pow) = 2 * q * pow := by ac_rfl
              rw [hq2]
            have hres := hresSpec.1 ⟨hbitSpec.2, Or.inr ⟨hdblSpec.2, by omega⟩⟩
            exact ⟨hres.1, hres.2.trans hsum⟩
          | true =>
            rw [hbit] at hbitSpec hdm; simp only [ite_true] at hbitSpec hdm
            have hlt1 : acc + pow < d := by
              have : 1 * pow ≤ (m + 1) * pow := Nat.mul_le_mul_right pow (by omega)
              omega
            simp only [hlt1, ite_true] at hbitSpec
            by_cases hq0 : q = 0
            · have hm1 : m + 1 = 1 := by omega
              have hres := hresSpec.1 ⟨hbitSpec.2, Or.inl hq0⟩
              refine ⟨hres.1, ?_⟩
              rw [hres.2, hbitSpec.1, hq0, hm1]; omega
            · have hqpos : 0 < q := by omega
              have hlt2 : 2 * pow < d := by
                have : 2 * pow ≤ 2 * q * pow := Nat.mul_le_mul_right pow (by omega)
                have : (2 * q + 1) * pow = 2 * q * pow + pow := by rw [Nat.add_mul, Nat.one_mul]
                rw [← hdm] at hltM; omega
              simp only [hlt2, ite_true] at hdblSpec
              have hsum : acc1 + q * pow1 = acc + (m + 1) * pow := by
                rw [hbitSpec.1, hdblSpec.1, ← hdm]
                have h1 : (2 * q + 1) * pow = 2 * q * pow + pow := by rw [Nat.add_mul, Nat.one_mul]
                have h2 : q * (2 * pow) = 2 * q * pow := by ac_rfl
                rw [h1, h2]; omega
              have hres := hresSpec.1 ⟨hbitSpec.2, Or.inr ⟨hdblSpec.2, by omega⟩⟩
              exact ⟨hres.1, hres.2.trans hsum⟩
      · intro hgood
        apply hresSpec.2
        intro ⟨hov1, hor⟩
        apply hgood
        cases hbit : bit with
        | false =>
          have hbf : acc1 = acc ∧ ovf1 = ovf := by simp only [hbit, Bool.false_eq_true, ite_false] at hbitSpec; exact hbitSpec
          rw [hbit] at hdm; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hdm
          have hqpos : 0 < q := by omega
          rcases hor with hq0 | ⟨hpo1, hltq⟩
          · omega
          · cases powOvf with
            | succ _ => simp only [Nat.succ_ne_zero, ite_false] at hdblSpec; omega
            | zero =>
              simp only [ite_true] at hdblSpec
              have hsum : acc1 + q * pow1 = acc + (m + 1) * pow := by
                rw [hbf.1, hdblSpec.1, ← hdm]
                have hq2 : q * (2 * pow) = 2 * q * pow := by ac_rfl
                rw [hq2]
              exact ⟨by omega, Or.inr ⟨rfl, by omega⟩⟩
        | true =>
          rw [hbit] at hbitSpec hdm; simp only [ite_true] at hbitSpec hdm
          cases powOvf with
          | succ _ => simp only [Nat.succ_ne_zero, ite_false] at hbitSpec; omega
          | zero =>
            simp only [ite_true] at hbitSpec hdblSpec
            cases ovf with
            | succ _ => simp only [Nat.succ_ne_zero, ite_false] at hbitSpec; omega
            | zero =>
              simp only [ite_true] at hbitSpec
              by_cases hlt1 : acc + pow < d
              · simp only [hlt1, ite_true] at hbitSpec
                rcases hor with hq0 | ⟨hpo1, hltq⟩
                · have hm1 : m + 1 = 1 := by omega
                  exact ⟨rfl, Or.inr ⟨rfl, by rw [hm1]; omega⟩⟩
                · have hsum : acc1 + q * pow1 = acc + (m + 1) * pow := by
                    rw [hbitSpec.1, hdblSpec.1, ← hdm]
                    have h1 : (2 * q + 1) * pow = 2 * q * pow + pow := by rw [Nat.add_mul, Nat.one_mul]
                    have h2 : q * (2 * pow) = 2 * q * pow := by ac_rfl
                    rw [h1, h2]; omega
                  exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
              · simp only [hlt1, ite_false] at hbitSpec; omega
    have sDbl' := steps_frame [decodeWhileInstr] sDbl
    simp only [List.nil_append] at sDbl'
    have hfull := steps_trans (steps_trans sBit sDbl') sRest
    refine ⟨tb + td + trest, r0', r1', r2', r3', r5', ?_, hsem, ?_⟩
    · dsimp only [q] at htrest; simp only [List.length_cons]; omega
    · simpa only [stC, stB, stA] using hfull

theorem subDecodeBoundedNat_steps (k d : Nat) (rest : List Bool) (st : MState)
    (hr9 : st.r9 = d) (hs0 : st.s0 = encodeBinNat k ++ rest) :
    ∃ t r0' r1' r2' r3' r4' r5',
      t ≤ 12 * d + 18 * (encodeBinNat k).length + 12 ∧
      ((k < d → r2' = 0 ∧ r0' = k) ∧ (¬ k < d → 0 < r2')) ∧
      Steps ⟨subDecodeBoundedNat, st⟩ t
            ⟨[], { st with r0 := r0', r1 := r1', r2 := r2', r3 := r3', r4 := r4', r5 := r5', s0 := rest }⟩ := by
  unfold subDecodeBoundedNat
  cases d with
  | zero =>
    rcases skipBinNatS0Discard_steps k rest st hs0 with ⟨ts, hts, hskip⟩
    have hset2 : Steps ⟨[.zero .r2, .inc .r2], { st with r4 := 0, s0 := rest }⟩ 2
        ⟨[], { st with r2 := 1, r4 := 0, s0 := rest }⟩ :=
      Steps.step rfl (Steps.step rfl (Steps.refl _))
    refine ⟨(ts + 2) + 1, st.r0, st.r1, 1, st.r3, 0, st.r5, by omega, ⟨fun h => by omega, fun _ => by omega⟩, ?_⟩
    refine Steps.step (by simp only [step1, MState.getReg, hr9, List.append_nil]; rfl) ?_
    have heq : { st with r2 := 1, r4 := 0, s0 := rest } =
        { st with r0 := st.r0, r1 := st.r1, r2 := 1, r3 := st.r3, r4 := 0, r5 := st.r5, s0 := rest } := by
      cases st; rfl
    rw [← heq]; exact steps_append hskip hset2
  | succ d' =>
    have hinit : Steps ⟨[.ifZero .r9 (skipBinNatS0Discard ++ [.zero .r2, .inc .r2])
          [.zero .r0, .zero .r1, .inc .r1, .zero .r2, .zero .r3, .zero .r4, .inc .r4, decodeWhileInstr]], st⟩ 8
        ⟨[decodeWhileInstr], { st with r0 := 0, r1 := 1, r2 := 0, r3 := 0, r4 := 1 }⟩ := by
      refine Steps.step (by simp only [step1, MState.getReg, hr9, List.append_nil]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      exact Steps.refl _
    let st1 : MState := { st with r0 := 0, r1 := 1, r2 := 0, r3 := 0, r4 := 1 }
    rcases decodeLoop_aux (k + 1) k (Nat.lt_succ_self k) (d' + 1) 0 1 0 0 rest st1
      (by omega) hr9 rfl rfl rfl rfl rfl hs0 (fun _ => Nat.zero_lt_succ d') (fun _ => ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le d')⟩)
      with ⟨tlp, r0', r1', r2', r3', r5', htlp, hsem, hlp⟩
    refine ⟨8 + tlp, r0', r1', r2', r3', 0, r5', ?_, ?_, ?_⟩
    · clear hsem; simp only [decodePot] at htlp; omega
    · refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · have h := hsem.1 ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
        exact ⟨h.1, by omega⟩
      · exact hsem.2 (fun ⟨_, h⟩ => by rcases h with rfl | ⟨_, h⟩ <;> omega)
    · simpa only [st1] using steps_trans hinit hlp

private theorem mul3AddR7_steps :
    ∀ (cnt cur : Nat) (st : MState), st.r7 = cur → st.r8 = cnt →
      Steps ⟨[.whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7]], st⟩ (5 * cnt + 1)
            ⟨[], { st with r7 := cur + 3 * cnt, r8 := 0 }⟩
  | 0, cur, st, h7, h8 => by
    refine steps_one ?_; simp only [step1, MState.getReg, h8, Nat.mul_zero, Nat.add_zero]; cases st; simp_all
  | cnt + 1, cur, st, h7, h8 => by
    have hpre : Steps ⟨[.whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7]], st⟩ 5
        ⟨[.whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7]], { st with r7 := cur + 3, r8 := cnt }⟩ := by
      refine Steps.step (by simp only [step1, MState.getReg, h8]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, h8]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, h7]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      exact Steps.refl _
    have hih := mul3AddR7_steps cnt (cur + 3) { st with r7 := cur + 3, r8 := cnt } rfl rfl
    have hc := steps_trans hpre hih
    have ht : 5 + (5 * cnt + 1) = 5 * (cnt + 1) + 1 := by omega
    have ha : cur + 3 + 3 * cnt = cur + 3 * (cnt + 1) := by omega
    rw [ht, ha] at hc; exact hc

theorem subLoadVarOrId_steps (k d N : Nat) (rest : List Bool) (rB rD rT rBD : Reg) (pows vars : List Reg) (st : MState)
    (hpLen : pows.length = N) (hvLen : vars.length = N) (hdN : d ≤ N)
    (hr9 : st.r9 = d) (hr10 : st.r10 = N) (hs0 : st.s0 = encodeBinNat k ++ rest)
    (hmem : MemHasPhaseD st.mem rB rD rT rBD pows vars) :
    let res := if k < d then vars.getD (d - 1 - k) bEmitBase.rId else bEmitBase.rId
    ∃ t r3' r4' r5' r6' r7' r8',
      t ≤ 25 * N + 18 * (encodeBinNat k).length + 70 ∧
      Steps ⟨subLoadVarOrId, st⟩ t
            ⟨[], { st with r0 := res.pos, r1 := res.neg, r2 := res.dep,
                           r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8', s0 := rest }⟩ := by
  dsimp only
  unfold subLoadVarOrId
  rcases subDecodeBoundedNat_steps k d rest st hr9 hs0 with ⟨td, r0a, r1a, r2a, r3a, r4a, r5a, htd, hsem, sDec⟩
  let st1 : MState := { st with r0 := r0a, r1 := r1a, r2 := r2a, r3 := r3a, r4 := r4a, r5 := r5a, s0 := rest }
  by_cases hlt : k < d
  · simp only [hlt, ite_true]
    rcases hsem.1 hlt with ⟨hr2a, hr0a⟩
    let idx := d - 1 - k
    have hidx_lt : idx < N := by omega
    have h1 : Steps ⟨[.mov .r6 .r9, .dec .r6, .sub .r6 .r0], st1⟩ 3 ⟨[], { st1 with r6 := idx }⟩ := by
      have a1 : step1 ⟨[.mov .r6 .r9, .dec .r6, .sub .r6 .r0], st1⟩ = some ⟨[.dec .r6, .sub .r6 .r0], { st1 with r6 := d }⟩ := by
        simp [step1, MState.getReg, MState.setReg, st1, hr9]
      have a2 : step1 ⟨[.dec .r6, .sub .r6 .r0], { st1 with r6 := d }⟩ = some ⟨[.sub .r6 .r0], { st1 with r6 := d - 1 }⟩ := rfl
      have a3 : step1 ⟨[.sub .r6 .r0], { st1 with r6 := d - 1 }⟩ = some ⟨[], { st1 with r6 := idx }⟩ := by
        simp [step1, MState.getReg, MState.setReg, st1, hr0a, idx]
      exact Steps.step a1 (Steps.step a2 (Steps.step a3 (Steps.refl _)))
    let st2 : MState := { st1 with r6 := idx }
    have h2 := setImm_steps .r7 33 st2
    let st3 : MState := { st2 with r7 := 33 }
    have h3a : Steps ⟨[.mov .r8 .r10], st3⟩ 1 ⟨[], { st3 with r8 := N }⟩ := by
      refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, st3, st2, st1, hr10]
    have h3b := mul3AddR7_steps N 33 { st3 with r8 := N } rfl rfl
    let st4 : MState := { st3 with r7 := 33 + 3 * N, r8 := 0 }
    have h4a : Steps ⟨[.mov .r8 .r6], st4⟩ 1 ⟨[], { st4 with r8 := idx }⟩ := steps_one rfl
    have h4b := mul3AddR7_steps idx (33 + 3 * N) { st4 with r8 := idx } rfl rfl
    let st5 : MState := { st3 with r7 := 33 + 3 * N + 3 * idx, r8 := 0 }
    have hvget : vars.getD idx regZero = vars.getD idx bEmitBase.rId := by simp [List.getD, hvLen, hidx_lt]
    have hmV : memHasReg st5.mem (33 + 3 * N + 3 * idx) (vars.getD idx bEmitBase.rId) := by
      rw [← hvget, ← hpLen]; exact hmem.2.2.2.2.2.2.2.2.2 idx (by omega)
    have h5 := loadRegAtR7_r012_steps (33 + 3 * N + 3 * idx) (vars.getD idx bEmitBase.rId) st5 rfl hmV
    have hmid : Steps ⟨[.mov .r8 .r10, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7],
                        .mov .r8 .r6, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7]], st3⟩
                      (1 + (5 * N + 1) + 1 + (5 * idx + 1)) ⟨[], st5⟩ := by
      have hc1 := steps_append h3a h3b
      have hc2 := steps_append hc1 h4a
      have hc3 := steps_append hc2 h4b
      simpa only [List.append_assoc, List.cons_append, List.nil_append, st4, st5] using hc3
    have hbranch : Steps ⟨[.ifZero .r2
        ([.mov .r6 .r9, .dec .r6, .sub .r6 .r0] ++ setImm .r7 33 ++
         [.mov .r8 .r10, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7],
          .mov .r8 .r6, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7]] ++
         loadRegAtR7 .r0 .r1 .r2) (loadRegAtImm 6 .r0 .r1 .r2)], st1⟩
        (3 + (33 + 1) + (1 + (5 * N + 1) + 1 + (5 * idx + 1)) + 6 + 1)
        ⟨[], { st5 with r0 := (vars.getD idx bEmitBase.rId).pos, r1 := (vars.getD idx bEmitBase.rId).neg,
                        r2 := (vars.getD idx bEmitBase.rId).dep, r8 := 33 + 3 * N + 3 * idx + 2 }⟩ := by
      have hs : step1 ⟨[.ifZero .r2
          ([.mov .r6 .r9, .dec .r6, .sub .r6 .r0] ++ setImm .r7 33 ++
           [.mov .r8 .r10, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7],
            .mov .r8 .r6, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7]] ++
           loadRegAtR7 .r0 .r1 .r2) (loadRegAtImm 6 .r0 .r1 .r2)], st1⟩ =
          some ⟨([.mov .r6 .r9, .dec .r6, .sub .r6 .r0] ++ setImm .r7 33 ++
           [.mov .r8 .r10, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7],
            .mov .r8 .r6, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7]] ++
           loadRegAtR7 .r0 .r1 .r2), st1⟩ := by
        simp only [step1, MState.getReg, st1, hr2a, List.append_nil]
      exact Steps.step hs (steps_append (steps_append (steps_append h1 h2) hmid) h5)
    have hfull := steps_append sDec hbranch
    refine ⟨td + (3 + (33 + 1) + (1 + (5 * N + 1) + 1 + (5 * idx + 1)) + 6 + 1),
      r3a, r4a, r5a, idx, 33 + 3 * N + 3 * idx, 33 + 3 * N + 3 * idx + 2, by omega, ?_⟩
    simpa only [st5, st3, st2, st1, List.append_assoc] using hfull
  · simp only [hlt, ite_false]
    have hr2pos := hsem.2 hlt
    cases hr2a : r2a with
    | zero => exact False.elim (by omega)
    | succ r2' =>
      have hload := loadRegAtImm_r012_steps 6 bEmitBase.rId st1 hmem.2.1
      have hbranch : Steps ⟨[.ifZero .r2
          ([.mov .r6 .r9, .dec .r6, .sub .r6 .r0] ++ setImm .r7 33 ++
           [.mov .r8 .r10, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7],
            .mov .r8 .r6, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7]] ++
           loadRegAtR7 .r0 .r1 .r2) (loadRegAtImm 6 .r0 .r1 .r2)], st1⟩ (6 + 6 + 1)
          ⟨[], { st1 with r0 := bEmitBase.rId.pos, r1 := bEmitBase.rId.neg, r2 := bEmitBase.rId.dep, r8 := 6 + 2 }⟩ := by
        have hs : step1 ⟨[.ifZero .r2
            ([.mov .r6 .r9, .dec .r6, .sub .r6 .r0] ++ setImm .r7 33 ++
             [.mov .r8 .r10, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7],
              .mov .r8 .r6, .whileNz .r8 [.dec .r8, .inc .r7, .inc .r7, .inc .r7]] ++
             loadRegAtR7 .r0 .r1 .r2) (loadRegAtImm 6 .r0 .r1 .r2)], st1⟩ =
            some ⟨loadRegAtImm 6 .r0 .r1 .r2, st1⟩ := by
          simp only [step1, MState.getReg, st1, hr2a, List.append_nil]
        exact Steps.step hs hload
      have hfull := steps_append sDec hbranch
      refine ⟨td + (6 + 6 + 1), r3a, r4a, r5a, st.r6, st.r7, 6 + 2, by omega, ?_⟩
      simpa only [st1] using hfull

theorem subLoadPowInvAtR9_steps (d : Nat) (pows : List Reg) (st : MState)
    (hr9 : st.r9 = d) (hd : d < pows.length)
    (hmp : ∀ i, i < pows.length → memHasReg st.mem (33 + 3 * i) (pows.getD i regZero)) :
    let p := pows.getD d bEmitBase.rId
    Steps ⟨subLoadPowInvAtR9, st⟩ (5 * d + 42)
      ⟨[], { st with r3 := p.neg, r4 := p.pos, r5 := p.dep, r7 := 33 + 3 * d, r8 := 33 + 3 * d + 2 }⟩ := by
  dsimp only
  unfold subLoadPowInvAtR9
  have s1 := setImm_steps .r7 33 st
  let st1 : MState := { st with r7 := 33 }
  have s2a : Steps ⟨[.mov .r8 .r9], st1⟩ 1 ⟨[], { st1 with r8 := d }⟩ := by
    refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, st1, hr9]
  have s2b := mul3AddR7_steps d 33 { st1 with r8 := d } rfl rfl
  let st2 : MState := { st with r7 := 33 + 3 * d, r8 := 0 }
  have hpget : pows.getD d regZero = pows.getD d bEmitBase.rId := by simp [List.getD, hd]
  have hmpd : memHasReg st2.mem (33 + 3 * d) (pows.getD d bEmitBase.rId) := by rw [← hpget]; exact hmp d hd
  have s3 := loadRegAtR7_r435_steps (33 + 3 * d) (pows.getD d bEmitBase.rId) st2 rfl hmpd
  have hc := steps_append (steps_append s1 (steps_append s2a s2b)) s3
  have ht : 33 + 1 + (1 + (5 * d + 1)) + 6 = 5 * d + 42 := by omega
  rw [ht] at hc
  simpa only [st2, st1, List.append_assoc, List.cons_append, List.nil_append] using hc

-- Standalone lightweight depth bound for `bEmitQBF` (used in Phase E step-bound induction)
private theorem bEmitQBF_dep_le (rId rD rBD rT : Reg) (pows vars : List Reg) (N : Nat)
    (hpLen : pows.length = N) (hvLen : vars.length = N)
    (hdId : rId.dep = 1) (hdD : rD.dep = 2 + N) (hdBD : rBD.dep = 3 + N) (hdT : rT.dep = 4 + N)
    (hpD : ∀ i, i < N → (pows.getD i rId).dep = i)
    (hvD : ∀ i, i < N → (vars.getD i rId).dep = 4 + N) :
    ∀ (φ : QBF) (d : Nat) (gs : List LayerGate), d + countQuants φ ≤ N →
      (bEmitQBF rId rD rBD rT pows vars d gs φ).2.dep ≤ 4 + N + 6 * qbfSize φ := by
  intro φ
  induction φ with
  | var k =>
    intro d gs hd; simp only [bEmitQBF, qbfSize]
    by_cases hlt : k < d
    · simp only [hlt, ite_true]; have h := hvD (d - 1 - k) (by simp [countQuants] at hd; omega); omega
    · simp only [hlt, ite_false]; omega
  | not a ih =>
    intro d gs hd; simp only [bEmitQBF, qbfSize]
    have ha := ih d gs (by simp [countQuants] at hd; omega)
    have hneg : ∀ g u, (bNeg g rT u).2.dep = max rT.dep u.dep + 1 := fun _ _ => by unfold bNeg bComp bPairWord bInv; rfl
    rw [hneg]; omega
  | and a b iha ihb =>
    intro d gs hd; simp only [bEmitQBF, qbfSize]
    have ha := iha d gs (by simp [countQuants] at hd; omega)
    have hb := ihb d (bEmitQBF rId rD rBD rT pows vars d gs a).1 (by simp [countQuants] at hd; omega)
    have hand : ∀ g u v, (bAnd g rD rBD u v).2.dep = max (max u.dep rD.dep + 1) (max v.dep rBD.dep + 1) + 1 :=
      fun _ _ _ => by unfold bAnd bComm bConj bPairWord; rfl
    rw [hand]; omega
  | or a b iha ihb =>
    intro d gs hd; simp only [bEmitQBF, qbfSize]
    have ha := iha d gs (by simp [countQuants] at hd; omega)
    have hb := ihb d (bEmitQBF rId rD rBD rT pows vars d gs a).1 (by simp [countQuants] at hd; omega)
    have hor : ∀ g u v, (bOr g rD rBD rT u v).2.dep ≤ max (max rT.dep (max rD.dep rBD.dep)) (max u.dep v.dep) + 4 := by
      intro g u v; unfold bOr bNeg bAnd bComm bConj bComp bPairWord bInv; dsimp only; omega
    have h := hor (bEmitQBF rId rD rBD rT pows vars d (bEmitQBF rId rD rBD rT pows vars d gs a).1 b).1
      (bEmitQBF rId rD rBD rT pows vars d gs a).2
      (bEmitQBF rId rD rBD rT pows vars d (bEmitQBF rId rD rBD rT pows vars d gs a).1 b).2
    omega
  | forallQ body ih =>
    intro d gs hd; simp only [bEmitQBF, qbfSize]
    have hb := ih (d + 1) gs (by simp [countQuants] at hd; omega)
    have hp := hpD d (by simp [countQuants] at hd; omega)
    have hcj : ∀ g u v, (bConj g u v).2.dep = max u.dep v.dep + 1 := fun _ _ _ => by unfold bConj bPairWord; rfl
    have hand : ∀ g u v, (bAnd g rD rBD u v).2.dep = max (max u.dep rD.dep + 1) (max v.dep rBD.dep + 1) + 1 :=
      fun _ _ _ => by unfold bAnd bComm bConj bPairWord; rfl
    rw [hand, hcj]; dsimp only [bInv]; omega
  | existsQ body ih =>
    intro d gs hd; simp only [bEmitQBF, qbfSize]
    have hb := ih (d + 1) gs (by simp [countQuants] at hd; omega)
    have hp := hpD d (by simp [countQuants] at hd; omega)
    have hcj : ∀ g u v, (bConj g u v).2.dep = max u.dep v.dep + 1 := fun _ _ _ => by unfold bConj bPairWord; rfl
    have hor : ∀ g u v, (bOr g rD rBD rT u v).2.dep ≤ max (max rT.dep (max rD.dep rBD.dep)) (max u.dep v.dep) + 4 := by
      intro g u v; unfold bOr bNeg bAnd bComm bConj bComp bPairWord bInv; dsimp only; omega
    have h := hor (bConj (bEmitQBF rId rD rBD rT pows vars (d + 1) gs body).1
      (bEmitQBF rId rD rBD rT pows vars (d + 1) gs body).2 (bInv (pows.getD d rId))).1
      (bEmitQBF rId rD rBD rT pows vars (d + 1) gs body).2
      (bConj (bEmitQBF rId rD rBD rT pows vars (d + 1) gs body).1
        (bEmitQBF rId rD rBD rT pows vars (d + 1) gs body).2 (bInv (pows.getD d rId))).2
    rw [hcj] at h; dsimp only [bInv] at h ⊢; omega

private theorem qbfLoop_var_pre (rest : List Bool) (kstk : List Nat) (st : MState)
    (hstk : st.stk = 0 :: kstk) (hs0 : st.s0 = false :: false :: false :: rest) :
    Steps ⟨[qbfLoopInstr], st⟩ 6
      ⟨subLoadVarOrId ++ [qbfLoopInstr], { st with r6 := 0, s0 := rest, stk := kstk }⟩ := by
  refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
  exact Steps.refl _

private theorem qbfLoop_not_pre (rest : List Bool) (kstk : List Nat) (st : MState)
    (hstk : st.stk = 0 :: kstk) (hs0 : st.s0 = false :: false :: true :: rest) :
    Steps ⟨[qbfLoopInstr], st⟩ 11
      ⟨[qbfLoopInstr], { st with r6 := 0, s0 := rest, stk := 0 :: 1 :: kstk }⟩ := by
  refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
  refine Steps.step (by simp only [step1, setImm, List.replicate, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
  exact Steps.refl _

private theorem qbfLoop_not_cont (kstk : List Nat) (st : MState) (hstk : st.stk = 1 :: kstk) :
    Steps ⟨[qbfLoopInstr], st⟩ 5 ⟨subNeg ++ [qbfLoopInstr], { st with r6 := 0, stk := kstk }⟩ := by
  refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
  exact Steps.refl _

private theorem qbfLoop_and_pre (rest : List Bool) (kstk : List Nat) (st : MState)
    (hstk : st.stk = 0 :: kstk) (hs0 : st.s0 = false :: true :: false :: rest) :
    Steps ⟨[qbfLoopInstr], st⟩ 12
      ⟨[qbfLoopInstr], { st with r6 := 0, s0 := rest, stk := 0 :: 2 :: kstk }⟩ := by
  refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
  refine Steps.step (by simp only [step1, setImm, List.replicate, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
  exact Steps.refl _

private theorem qbfLoop_and_cont1 (kstk : List Nat) (st : MState) (hstk : st.stk = 2 :: kstk) :
    Steps ⟨[qbfLoopInstr], st⟩ 17
      ⟨[qbfLoopInstr], { st with r6 := 0, stk := 0 :: 3 :: st.r0 :: st.r1 :: st.r2 :: kstk }⟩ := by
  have h1 : Steps ⟨[qbfLoopInstr], st⟩ 7
      ⟨pushRegStk .r0 .r1 .r2 ++ (setImm .r6 3 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6, qbfLoopInstr]),
       { st with r6 := 0, stk := kstk }⟩ := by
    refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    simp only [List.append_assoc]; exact Steps.refl _
  let st1 : MState := { st with r6 := 0, stk := kstk }
  have h2 := steps_frame (setImm .r6 3 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6, qbfLoopInstr]) (pushRegStk_r012_steps st1)
  simp only [List.nil_append] at h2
  let st2 : MState := { st1 with stk := st.r0 :: st.r1 :: st.r2 :: kstk }
  have h3 : Steps ⟨setImm .r6 3 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6, qbfLoopInstr], st2⟩ 7
      ⟨[qbfLoopInstr], { st2 with r6 := 0, stk := 0 :: 3 :: st.r0 :: st.r1 :: st.r2 :: kstk }⟩ := by
    refine Steps.step (by simp only [setImm, List.replicate, step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk, st2]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
    exact Steps.refl _
  exact steps_trans (steps_trans h1 h2) h3

private theorem qbfLoop_and_cont2 (a0 a1 a2 : Nat) (kstk : List Nat) (st : MState)
    (hstk : st.stk = 3 :: a0 :: a1 :: a2 :: kstk) :
    Steps ⟨[qbfLoopInstr], st⟩ 15
      ⟨subAnd ++ [qbfLoopInstr],
       { st with r0 := a0, r1 := a1, r2 := a2, r3 := st.r0, r4 := st.r1, r5 := st.r2, r6 := 0, stk := kstk }⟩ := by
  have h1 : Steps ⟨[qbfLoopInstr], st⟩ 12
      ⟨popRegStk .r0 .r1 .r2 ++ (subAnd ++ [qbfLoopInstr]),
       { st with r3 := st.r0, r4 := st.r1, r5 := st.r2, r6 := 0, stk := a0 :: a1 :: a2 :: kstk }⟩ := by
    refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    simp only [List.append_assoc]; exact Steps.refl _
  let st1 : MState := { st with r3 := st.r0, r4 := st.r1, r5 := st.r2, r6 := 0, stk := a0 :: a1 :: a2 :: kstk }
  have h2 := steps_frame (subAnd ++ [qbfLoopInstr]) (popRegStk_r012_steps a0 a1 a2 kstk st1 rfl)
  simp only [List.nil_append] at h2
  exact steps_trans h1 h2

private theorem qbfLoop_or_pre (rest : List Bool) (kstk : List Nat) (st : MState)
    (hstk : st.stk = 0 :: kstk) (hs0 : st.s0 = false :: true :: true :: rest) :
    Steps ⟨[qbfLoopInstr], st⟩ 14
      ⟨[qbfLoopInstr], { st with r6 := 0, s0 := rest, stk := 0 :: 4 :: kstk }⟩ := by
  refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
  refine Steps.step (by simp only [step1, setImm, List.replicate, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
  refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
  exact Steps.refl _

private theorem qbfLoop_or_cont1 (kstk : List Nat) (st : MState) (hstk : st.stk = 4 :: kstk) :
    Steps ⟨[qbfLoopInstr], st⟩ 23
      ⟨[qbfLoopInstr], { st with r6 := 0, stk := 0 :: 5 :: st.r0 :: st.r1 :: st.r2 :: kstk }⟩ := by
  have h1 : Steps ⟨[qbfLoopInstr], st⟩ 11
      ⟨pushRegStk .r0 .r1 .r2 ++ (setImm .r6 5 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6, qbfLoopInstr]),
       { st with r6 := 0, stk := kstk }⟩ := by
    refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    simp only [List.append_assoc]; exact Steps.refl _
  let st1 : MState := { st with r6 := 0, stk := kstk }
  have h2 := steps_frame (setImm .r6 5 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6, qbfLoopInstr]) (pushRegStk_r012_steps st1)
  simp only [List.nil_append] at h2
  let st2 : MState := { st1 with stk := st.r0 :: st.r1 :: st.r2 :: kstk }
  have h3 : Steps ⟨setImm .r6 5 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6, qbfLoopInstr], st2⟩ 9
      ⟨[qbfLoopInstr], { st2 with r6 := 0, stk := 0 :: 5 :: st.r0 :: st.r1 :: st.r2 :: kstk }⟩ := by
    refine Steps.step (by simp only [setImm, List.replicate, step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk, st2]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
    exact Steps.refl _
  exact steps_trans (steps_trans h1 h2) h3

private theorem qbfLoop_or_cont2 (a0 a1 a2 : Nat) (kstk : List Nat) (st : MState)
    (hstk : st.stk = 5 :: a0 :: a1 :: a2 :: kstk) :
    Steps ⟨[qbfLoopInstr], st⟩ 19
      ⟨subOr ++ [qbfLoopInstr],
       { st with r0 := a0, r1 := a1, r2 := a2, r3 := st.r0, r4 := st.r1, r5 := st.r2, r6 := 0, stk := kstk }⟩ := by
  have h1 : Steps ⟨[qbfLoopInstr], st⟩ 16
      ⟨popRegStk .r0 .r1 .r2 ++ (subOr ++ [qbfLoopInstr]),
       { st with r3 := st.r0, r4 := st.r1, r5 := st.r2, r6 := 0, stk := a0 :: a1 :: a2 :: kstk }⟩ := by
    refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    simp only [List.append_assoc]; exact Steps.refl _
  let st1 : MState := { st with r3 := st.r0, r4 := st.r1, r5 := st.r2, r6 := 0, stk := a0 :: a1 :: a2 :: kstk }
  have h2 := steps_frame (subOr ++ [qbfLoopInstr]) (popRegStk_r012_steps a0 a1 a2 kstk st1 rfl)
  simp only [List.nil_append] at h2
  exact steps_trans h1 h2

private theorem qbfLoop_forall_pre (d : Nat) (rest : List Bool) (kstk : List Nat) (st : MState)
    (hr9 : st.r9 = d) (hstk : st.stk = 0 :: kstk) (hs0 : st.s0 = true :: false :: false :: rest) :
    Steps ⟨[qbfLoopInstr], st⟩ 17
      ⟨[qbfLoopInstr], { st with r6 := 0, r9 := d + 1, s0 := rest, stk := 0 :: 6 :: kstk }⟩ := by
  have h1 : Steps ⟨[qbfLoopInstr], st⟩ 7
      ⟨setImm .r6 6 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6, qbfLoopInstr],
       { st with r6 := 0, r9 := d + 1, s0 := rest, stk := kstk }⟩ := by
    refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr9]; rfl) ?_
    simp only [List.append_assoc]; exact Steps.refl _
  let st1 : MState := { st with r6 := 0, r9 := d + 1, s0 := rest, stk := kstk }
  have h2 : Steps ⟨setImm .r6 6 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6, qbfLoopInstr], st1⟩ 10
      ⟨[qbfLoopInstr], { st1 with r6 := 0, stk := 0 :: 6 :: kstk }⟩ := by
    refine Steps.step (by simp only [setImm, List.replicate, step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk, st1]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
    exact Steps.refl _
  exact steps_trans h1 h2

private theorem qbfLoop_forall_cont (d : Nat) (kstk : List Nat) (st : MState)
    (hr9 : st.r9 = d + 1) (hstk : st.stk = 6 :: kstk) :
    Steps ⟨[qbfLoopInstr], st⟩ 19
      ⟨(subLoadPowInvAtR9 ++ subConj ++
        [.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ popRegStk .r0 .r1 .r2 ++ subAnd) ++ [qbfLoopInstr],
       { st with r6 := 0, r9 := d, stk := st.r0 :: st.r1 :: st.r2 :: kstk }⟩ := by
  let restCode : Prog :=
    (subLoadPowInvAtR9 ++ subConj ++
     [.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ popRegStk .r0 .r1 .r2 ++ subAnd) ++ [qbfLoopInstr]
  have h1 : Steps ⟨[qbfLoopInstr], st⟩ 16
      ⟨pushRegStk .r0 .r1 .r2 ++ restCode, { st with r6 := 0, r9 := d, stk := kstk }⟩ := by
    refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr9]; rfl) ?_
    simp only [restCode, List.append_assoc]; exact Steps.refl _
  let st1 : MState := { st with r6 := 0, r9 := d, stk := kstk }
  have h2 := steps_frame restCode (pushRegStk_r012_steps st1)
  simp only [List.nil_append] at h2
  exact steps_trans h1 h2

private theorem qbfLoop_exists_pre (d : Nat) (rest : List Bool) (kstk : List Nat) (st : MState)
    (hr9 : st.r9 = d) (hstk : st.stk = 0 :: kstk) (hs0 : st.s0 = true :: false :: true :: rest) :
    Steps ⟨[qbfLoopInstr], st⟩ 18
      ⟨[qbfLoopInstr], { st with r6 := 0, r9 := d + 1, s0 := rest, stk := 0 :: 7 :: kstk }⟩ := by
  have h1 : Steps ⟨[qbfLoopInstr], st⟩ 7
      ⟨setImm .r6 7 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6, qbfLoopInstr],
       { st with r6 := 0, r9 := d + 1, s0 := rest, stk := kstk }⟩ := by
    refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs0]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr9]; rfl) ?_
    simp only [List.append_assoc]; exact Steps.refl _
  let st1 : MState := { st with r6 := 0, r9 := d + 1, s0 := rest, stk := kstk }
  have h2 : Steps ⟨setImm .r6 7 ++ [.pushStk .stk .r6, .zero .r6, .pushStk .stk .r6, qbfLoopInstr], st1⟩ 11
      ⟨[qbfLoopInstr], { st1 with r6 := 0, stk := 0 :: 7 :: kstk }⟩ := by
    refine Steps.step (by simp only [setImm, List.replicate, step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk, st1]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk]; rfl) ?_
    exact Steps.refl _
  exact steps_trans h1 h2

private theorem qbfLoop_exists_cont (d : Nat) (kstk : List Nat) (st : MState)
    (hr9 : st.r9 = d + 1) (hstk : st.stk = 7 :: kstk) :
    Steps ⟨[qbfLoopInstr], st⟩ 19
      ⟨(subLoadPowInvAtR9 ++ subConj ++
        [.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ popRegStk .r0 .r1 .r2 ++ subOr) ++ [qbfLoopInstr],
       { st with r6 := 1, r9 := d, stk := st.r0 :: st.r1 :: st.r2 :: kstk }⟩ := by
  let restCode : Prog :=
    (subLoadPowInvAtR9 ++ subConj ++
     [.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2] ++ popRegStk .r0 .r1 .r2 ++ subOr) ++ [qbfLoopInstr]
  have h1 : Steps ⟨[qbfLoopInstr], st⟩ 16
      ⟨pushRegStk .r0 .r1 .r2 ++ restCode, { st with r6 := 1, r9 := d, stk := kstk }⟩ := by
    refine Steps.step (by simp only [qbfLoopInstr, step1, MState.getNatStk, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr9]; rfl) ?_
    simp only [restCode, List.append_assoc]; exact Steps.refl _
  let st1 : MState := { st with r6 := 1, r9 := d, stk := kstk }
  have h2 := steps_frame restCode (pushRegStk_r012_steps st1)
  simp only [List.nil_append] at h2
  exact steps_trans h1 h2

private theorem qbfLoop_eval_steps (rB rD rT rBD : Reg) (pows vars : List Reg) (N : Nat)
    (hpLen : pows.length = N) (hvLen : vars.length = N)
    (hdD : rD.dep = 2 + N) (hdBD : rBD.dep = 3 + N) (hdT : rT.dep = 4 + N)
    (hpD : ∀ i, i < N → (pows.getD i bEmitBase.rId).dep = i)
    (hvD : ∀ i, i < N → (vars.getD i bEmitBase.rId).dep = 4 + N) :
    ∀ (φ : QBF) (d : Nat) (gs : List LayerGate) (rest : List Bool) (kstk : List Nat) (st : MState),
      d + countQuants φ ≤ N →
      st.r9 = d → st.r10 = N → st.r11 = gs.length → st.gstk = gstkOf gs →
      st.s0 = encodeQBF φ ++ rest → st.stk = 0 :: kstk →
      MemHasPhaseD st.mem rB rD rT rBD pows vars →
      let res := bEmitQBF bEmitBase.rId rD rBD rT pows vars d gs φ
      ∃ t r3' r4' r5' r6' r7' r8',
        t ≤ qbfSize φ * (250 * (4 + N + 6 * qbfSize φ) + 30 * N + 1200) + 18 * (encodeQBF φ).length ∧
        Steps ⟨[qbfLoopInstr], st⟩ t
              ⟨[qbfLoopInstr], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                                         r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                                         r11 := res.1.length, gstk := gstkOf res.1,
                                         s0 := rest, stk := kstk }⟩ := by
  have hdId : bEmitBase.rId.dep = 1 := by decide +kernel
  intro φ
  induction φ with
  | var k =>
    intro d gs rest kstk st hd hr9 hr10 hr11 hgstk hs0 hstk hmem
    simp only [encodeQBF, List.cons_append, List.nil_append] at hs0
    have hpre := qbfLoop_var_pre (encodeBinNat k ++ rest) kstk st hstk hs0
    let st1 : MState := { st with r6 := 0, s0 := encodeBinNat k ++ rest, stk := kstk }
    rcases subLoadVarOrId_steps k d N rest rB rD rT rBD pows vars st1 hpLen hvLen (by simp [countQuants] at hd; omega)
      hr9 hr10 rfl hmem with ⟨tv, r3', r4', r5', r6', r7', r8', htv, sv⟩
    have sv' := steps_frame [qbfLoopInstr] sv
    simp only [List.nil_append] at sv'
    refine ⟨6 + tv, r3', r4', r5', r6', r7', r8', by simp only [qbfSize, encodeQBF, List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
    simp only [bEmitQBF]
    have hc := steps_trans hpre sv'
    by_cases hlt : k < d
    · simp only [hlt, ite_true] at hc ⊢; simpa only [st1, hr11, hgstk] using hc
    · simp only [hlt, ite_false] at hc ⊢; simpa only [st1, hr11, hgstk] using hc
  | not a ih =>
    intro d gs rest kstk st hd hr9 hr10 hr11 hgstk hs0 hstk hmem
    simp only [encodeQBF, List.cons_append, List.nil_append] at hs0
    have hpre := qbfLoop_not_pre (encodeQBF a ++ rest) kstk st hstk hs0
    let st1 : MState := { st with r6 := 0, s0 := encodeQBF a ++ rest, stk := 0 :: 1 :: kstk }
    let resA := bEmitQBF bEmitBase.rId rD rBD rT pows vars d gs a
    rcases ih d gs rest (1 :: kstk) st1 (by simp [countQuants] at hd; omega) hr9 hr10 hr11 hgstk rfl rfl hmem
      with ⟨ta, r3a, r4a, r5a, r6a, r7a, r8a, hta, sa⟩
    let st2 : MState := { st with r0 := resA.2.pos, r1 := resA.2.neg, r2 := resA.2.dep,
                                  r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                  r11 := resA.1.length, gstk := gstkOf resA.1, s0 := rest, stk := 1 :: kstk }
    have hcont := qbfLoop_not_cont kstk st2 rfl
    rcases subNeg_steps resA.1 rT resA.2 { st2 with r6 := 0, stk := kstk } rfl rfl rfl rfl rfl hmem.2.2.2.2.2.2.1
      with ⟨tn, r3', r4', r5', r6', r7', r8', htn, sn⟩
    have sn' := steps_frame [qbfLoopInstr] sn
    simp only [List.nil_append] at sn'
    have hda := bEmitQBF_dep_le bEmitBase.rId rD rBD rT pows vars N hpLen hvLen hdId hdD hdBD hdT hpD hvD
      a d gs (by simp [countQuants] at hd; omega)
    refine ⟨11 + ta + 5 + tn, r3', r4', r5', r6', r7', r8', ?_, ?_⟩
    · let Dbig := 4 + N + 6 * qbfSize (.not a)
      have hDb : 4 + N + 6 * qbfSize a ≤ Dbig := by simp [Dbig, qbfSize]; omega
      have ha_le : qbfSize a * (250 * (4 + N + 6 * qbfSize a) + 30 * N + 1200) ≤
          qbfSize a * (250 * Dbig + 30 * N + 1200) := Nat.mul_le_mul_left _ (by omega)
      have hsz : qbfSize (.not a) * (250 * Dbig + 30 * N + 1200) =
          (250 * Dbig + 30 * N + 1200) + qbfSize a * (250 * Dbig + 30 * N + 1200) := by
        simp only [qbfSize]; rw [Nat.add_mul, Nat.one_mul]
      change 11 + ta + 5 + tn ≤ qbfSize (.not a) * (250 * Dbig + 30 * N + 1200) + 18 * (encodeQBF (.not a)).length
      rw [hsz]; simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil]
      change resA.2.dep ≤ 4 + N + 6 * qbfSize a at hda; omega
    · simp only [bEmitQBF]
      have hc := steps_trans (steps_trans (steps_trans hpre sa) hcont) sn'
      simpa only [st2, st1, resA] using hc
  | and a b iha ihb =>
    intro d gs rest kstk st hd hr9 hr10 hr11 hgstk hs0 hstk hmem
    simp only [encodeQBF, List.append_assoc, List.cons_append, List.nil_append] at hs0
    have hpre := qbfLoop_and_pre (encodeQBF a ++ (encodeQBF b ++ rest)) kstk st hstk hs0
    let st1 : MState := { st with r6 := 0, s0 := encodeQBF a ++ (encodeQBF b ++ rest), stk := 0 :: 2 :: kstk }
    let resA := bEmitQBF bEmitBase.rId rD rBD rT pows vars d gs a
    rcases iha d gs (encodeQBF b ++ rest) (2 :: kstk) st1 (by simp [countQuants] at hd; omega)
      hr9 hr10 hr11 hgstk rfl rfl hmem with ⟨ta, r3a, r4a, r5a, r6a, r7a, r8a, hta, sa⟩
    let st2 : MState := { st with r0 := resA.2.pos, r1 := resA.2.neg, r2 := resA.2.dep,
                                  r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                  r11 := resA.1.length, gstk := gstkOf resA.1,
                                  s0 := encodeQBF b ++ rest, stk := 2 :: kstk }
    have hcont1 := qbfLoop_and_cont1 kstk st2 rfl
    let st3 : MState := { st2 with r6 := 0, stk := 0 :: 3 :: resA.2.pos :: resA.2.neg :: resA.2.dep :: kstk }
    let resB := bEmitQBF bEmitBase.rId rD rBD rT pows vars d resA.1 b
    rcases ihb d resA.1 rest (3 :: resA.2.pos :: resA.2.neg :: resA.2.dep :: kstk) st3 (by simp [countQuants] at hd; omega)
      hr9 hr10 rfl rfl rfl rfl hmem with ⟨tb, r3b, r4b, r5b, r6b, r7b, r8b, htb, sb⟩
    let st4 : MState := { st with r0 := resB.2.pos, r1 := resB.2.neg, r2 := resB.2.dep,
                                  r3 := r3b, r4 := r4b, r5 := r5b, r6 := r6b, r7 := r7b, r8 := r8b,
                                  r11 := resB.1.length, gstk := gstkOf resB.1,
                                  s0 := rest, stk := 3 :: resA.2.pos :: resA.2.neg :: resA.2.dep :: kstk }
    have hcont2 := qbfLoop_and_cont2 resA.2.pos resA.2.neg resA.2.dep kstk st4 rfl
    let st5 : MState := { st4 with r0 := resA.2.pos, r1 := resA.2.neg, r2 := resA.2.dep,
                                   r3 := resB.2.pos, r4 := resB.2.neg, r5 := resB.2.dep, r6 := 0, stk := kstk }
    rcases subAnd_steps resB.1 rD rBD resA.2 resB.2 st5 rfl rfl rfl rfl rfl rfl rfl rfl
      hmem.2.2.2.2.2.1 hmem.2.2.2.2.2.2.2.1 with ⟨tand, r3', r4', r5', r6', r7', r8', htand, sand⟩
    have sand' := steps_frame [qbfLoopInstr] sand
    simp only [List.nil_append] at sand'
    have hda := bEmitQBF_dep_le bEmitBase.rId rD rBD rT pows vars N hpLen hvLen hdId hdD hdBD hdT hpD hvD
      a d gs (by simp [countQuants] at hd; omega)
    have hdb := bEmitQBF_dep_le bEmitBase.rId rD rBD rT pows vars N hpLen hvLen hdId hdD hdBD hdT hpD hvD
      b d resA.1 (by simp [countQuants] at hd; omega)
    refine ⟨12 + ta + 17 + tb + 15 + tand, r3', r4', r5', r6', r7', r8', ?_, ?_⟩
    · let Dbig := 4 + N + 6 * qbfSize (.and a b)
      have ha_le : qbfSize a * (250 * (4 + N + 6 * qbfSize a) + 30 * N + 1200) ≤
          qbfSize a * (250 * Dbig + 30 * N + 1200) := Nat.mul_le_mul_left _ (by simp [Dbig, qbfSize]; omega)
      have hb_le : qbfSize b * (250 * (4 + N + 6 * qbfSize b) + 30 * N + 1200) ≤
          qbfSize b * (250 * Dbig + 30 * N + 1200) := Nat.mul_le_mul_left _ (by simp [Dbig, qbfSize]; omega)
      have hsz : qbfSize (.and a b) * (250 * Dbig + 30 * N + 1200) =
          (250 * Dbig + 30 * N + 1200) + qbfSize a * (250 * Dbig + 30 * N + 1200) +
          qbfSize b * (250 * Dbig + 30 * N + 1200) := by
        simp only [qbfSize]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      change 12 + ta + 17 + tb + 15 + tand ≤ qbfSize (.and a b) * (250 * Dbig + 30 * N + 1200) + 18 * (encodeQBF (.and a b)).length
      rw [hsz]; simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil]
      change resA.2.dep ≤ 4 + N + 6 * qbfSize a at hda
      change resB.2.dep ≤ 4 + N + 6 * qbfSize b at hdb
      have hDb_def : Dbig = 4 + N + 6 * (1 + qbfSize a + qbfSize b) := rfl
      omega
    · simp only [bEmitQBF]
      have hc := steps_trans (steps_trans (steps_trans (steps_trans (steps_trans hpre sa) hcont1) sb) hcont2) sand'
      simpa only [st5, st4, st3, st2, st1, resB, resA] using hc
  | or a b iha ihb =>
    intro d gs rest kstk st hd hr9 hr10 hr11 hgstk hs0 hstk hmem
    simp only [encodeQBF, List.append_assoc, List.cons_append, List.nil_append] at hs0
    have hpre := qbfLoop_or_pre (encodeQBF a ++ (encodeQBF b ++ rest)) kstk st hstk hs0
    let st1 : MState := { st with r6 := 0, s0 := encodeQBF a ++ (encodeQBF b ++ rest), stk := 0 :: 4 :: kstk }
    let resA := bEmitQBF bEmitBase.rId rD rBD rT pows vars d gs a
    rcases iha d gs (encodeQBF b ++ rest) (4 :: kstk) st1 (by simp [countQuants] at hd; omega)
      hr9 hr10 hr11 hgstk rfl rfl hmem with ⟨ta, r3a, r4a, r5a, r6a, r7a, r8a, hta, sa⟩
    let st2 : MState := { st with r0 := resA.2.pos, r1 := resA.2.neg, r2 := resA.2.dep,
                                  r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                  r11 := resA.1.length, gstk := gstkOf resA.1,
                                  s0 := encodeQBF b ++ rest, stk := 4 :: kstk }
    have hcont1 := qbfLoop_or_cont1 kstk st2 rfl
    let st3 : MState := { st2 with r6 := 0, stk := 0 :: 5 :: resA.2.pos :: resA.2.neg :: resA.2.dep :: kstk }
    let resB := bEmitQBF bEmitBase.rId rD rBD rT pows vars d resA.1 b
    rcases ihb d resA.1 rest (5 :: resA.2.pos :: resA.2.neg :: resA.2.dep :: kstk) st3 (by simp [countQuants] at hd; omega)
      hr9 hr10 rfl rfl rfl rfl hmem with ⟨tb, r3b, r4b, r5b, r6b, r7b, r8b, htb, sb⟩
    let st4 : MState := { st with r0 := resB.2.pos, r1 := resB.2.neg, r2 := resB.2.dep,
                                  r3 := r3b, r4 := r4b, r5 := r5b, r6 := r6b, r7 := r7b, r8 := r8b,
                                  r11 := resB.1.length, gstk := gstkOf resB.1,
                                  s0 := rest, stk := 5 :: resA.2.pos :: resA.2.neg :: resA.2.dep :: kstk }
    have hcont2 := qbfLoop_or_cont2 resA.2.pos resA.2.neg resA.2.dep kstk st4 rfl
    let st5 : MState := { st4 with r0 := resA.2.pos, r1 := resA.2.neg, r2 := resA.2.dep,
                                   r3 := resB.2.pos, r4 := resB.2.neg, r5 := resB.2.dep, r6 := 0, stk := kstk }
    rcases subOr_steps resB.1 rD rBD rT resA.2 resB.2 st5 rfl rfl rfl rfl rfl rfl rfl rfl
      hmem.2.2.2.2.2.1 hmem.2.2.2.2.2.2.2.1 hmem.2.2.2.2.2.2.1
      with ⟨tor, r3', r4', r5', r6', r7', r8', htor, sor⟩
    have sor' := steps_frame [qbfLoopInstr] sor
    simp only [List.nil_append] at sor'
    have hda := bEmitQBF_dep_le bEmitBase.rId rD rBD rT pows vars N hpLen hvLen hdId hdD hdBD hdT hpD hvD
      a d gs (by simp [countQuants] at hd; omega)
    have hdb := bEmitQBF_dep_le bEmitBase.rId rD rBD rT pows vars N hpLen hvLen hdId hdD hdBD hdT hpD hvD
      b d resA.1 (by simp [countQuants] at hd; omega)
    refine ⟨14 + ta + 23 + tb + 19 + tor, r3', r4', r5', r6', r7', r8', ?_, ?_⟩
    · let Dbig := 4 + N + 6 * qbfSize (.or a b)
      have ha_le : qbfSize a * (250 * (4 + N + 6 * qbfSize a) + 30 * N + 1200) ≤
          qbfSize a * (250 * Dbig + 30 * N + 1200) := Nat.mul_le_mul_left _ (by simp [Dbig, qbfSize]; omega)
      have hb_le : qbfSize b * (250 * (4 + N + 6 * qbfSize b) + 30 * N + 1200) ≤
          qbfSize b * (250 * Dbig + 30 * N + 1200) := Nat.mul_le_mul_left _ (by simp [Dbig, qbfSize]; omega)
      have hsz : qbfSize (.or a b) * (250 * Dbig + 30 * N + 1200) =
          (250 * Dbig + 30 * N + 1200) + qbfSize a * (250 * Dbig + 30 * N + 1200) +
          qbfSize b * (250 * Dbig + 30 * N + 1200) := by
        simp only [qbfSize]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      change 14 + ta + 23 + tb + 19 + tor ≤ qbfSize (.or a b) * (250 * Dbig + 30 * N + 1200) + 18 * (encodeQBF (.or a b)).length
      rw [hsz]; simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil]
      change resA.2.dep ≤ 4 + N + 6 * qbfSize a at hda
      change resB.2.dep ≤ 4 + N + 6 * qbfSize b at hdb
      have hDb_def : Dbig = 4 + N + 6 * (1 + qbfSize a + qbfSize b) := rfl
      omega
    · simp only [bEmitQBF]
      have hc := steps_trans (steps_trans (steps_trans (steps_trans (steps_trans hpre sa) hcont1) sb) hcont2) sor'
      simpa only [st5, st4, st3, st2, st1, resB, resA] using hc
  | forallQ body ih =>
    intro d gs rest kstk st hd hr9 hr10 hr11 hgstk hs0 hstk hmem
    simp only [encodeQBF, List.cons_append, List.nil_append] at hs0
    have hpre := qbfLoop_forall_pre d (encodeQBF body ++ rest) kstk st hr9 hstk hs0
    let st1 : MState := { st with r6 := 0, r9 := d + 1, s0 := encodeQBF body ++ rest, stk := 0 :: 6 :: kstk }
    let resU := bEmitQBF bEmitBase.rId rD rBD rT pows vars (d + 1) gs body
    rcases ih (d + 1) gs rest (6 :: kstk) st1 (by simp [countQuants] at hd; omega)
      rfl hr10 hr11 hgstk rfl rfl hmem with ⟨tb, r3a, r4a, r5a, r6a, r7a, r8a, htb, sb⟩
    let st2 : MState := { st with r0 := resU.2.pos, r1 := resU.2.neg, r2 := resU.2.dep,
                                  r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                  r9 := d + 1, r11 := resU.1.length, gstk := gstkOf resU.1,
                                  s0 := rest, stk := 6 :: kstk }
    have hcont := qbfLoop_forall_cont d kstk st2 rfl rfl
    let st3 : MState := { st2 with r6 := 0, r9 := d, stk := resU.2.pos :: resU.2.neg :: resU.2.dep :: kstk }
    let p := pows.getD d bEmitBase.rId
    have hd_lt : d < pows.length := by simp [countQuants] at hd; omega
    have spow := subLoadPowInvAtR9_steps d pows st3 rfl hd_lt hmem.2.2.2.2.2.2.2.2.1
    let st4 : MState := { st3 with r3 := p.neg, r4 := p.pos, r5 := p.dep, r7 := 33 + 3 * d, r8 := 33 + 3 * d + 2 }
    let resSh := bConj resU.1 resU.2 (bInv p)
    rcases subConj_steps resU.1 resU.2 (bInv p) st4 rfl rfl rfl rfl rfl rfl rfl rfl
      with ⟨tcj, r3b, r4b, r5b, r6b, r7b, r8b, htcj, scj⟩
    let st5 : MState := { st4 with r0 := resSh.2.pos, r1 := resSh.2.neg, r2 := resSh.2.dep,
                                   r3 := r3b, r4 := r4b, r5 := r5b, r6 := r6b, r7 := r7b, r8 := r8b,
                                   r11 := resSh.1.length, gstk := gstkOf resSh.1 }
    have smov : Steps ⟨[.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2], st5⟩ 3
        ⟨[], { st5 with r3 := resSh.2.pos, r4 := resSh.2.neg, r5 := resSh.2.dep }⟩ :=
      Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _)))
    let st6 : MState := { st5 with r3 := resSh.2.pos, r4 := resSh.2.neg, r5 := resSh.2.dep }
    have spop := popRegStk_r012_steps resU.2.pos resU.2.neg resU.2.dep kstk st6 rfl
    let st7 : MState := { st6 with r0 := resU.2.pos, r1 := resU.2.neg, r2 := resU.2.dep, stk := kstk }
    rcases subAnd_steps resSh.1 rD rBD resU.2 resSh.2 st7 rfl rfl rfl rfl rfl rfl rfl rfl
      hmem.2.2.2.2.2.1 hmem.2.2.2.2.2.2.2.1 with ⟨tand, r3', r4', r5', r6', r7', r8', htand, sand⟩
    have htail := steps_frame [qbfLoopInstr] (steps_append (steps_append (steps_append (steps_append spow scj) smov) spop) sand)
    simp only [List.nil_append] at htail
    have hdu := bEmitQBF_dep_le bEmitBase.rId rD rBD rT pows vars N hpLen hvLen hdId hdD hdBD hdT hpD hvD
      body (d + 1) gs (by simp [countQuants] at hd; omega)
    have hdp : p.dep = d := hpD d (by omega)
    have hdsh : resSh.2.dep = max resU.2.dep d + 1 := by
      have : resSh.2.dep = max resU.2.dep (bInv p).dep + 1 := by unfold resSh bConj bPairWord; rfl
      rw [this]; dsimp only [bInv]; rw [hdp]
    refine ⟨17 + tb + 19 + ((5 * d + 42) + tcj + 3 + 3 + tand), r3', r4', r5', r6', r7', r8', ?_, ?_⟩
    · let Dbig := 4 + N + 6 * qbfSize (.forallQ body)
      have hb_le : qbfSize body * (250 * (4 + N + 6 * qbfSize body) + 30 * N + 1200) ≤
          qbfSize body * (250 * Dbig + 30 * N + 1200) := Nat.mul_le_mul_left _ (by simp [Dbig, qbfSize]; omega)
      have hsz : qbfSize (.forallQ body) * (250 * Dbig + 30 * N + 1200) =
          (250 * Dbig + 30 * N + 1200) + qbfSize body * (250 * Dbig + 30 * N + 1200) := by
        simp only [qbfSize]; rw [Nat.add_mul, Nat.one_mul]
      change 17 + tb + 19 + ((5 * d + 42) + tcj + 3 + 3 + tand) ≤
        qbfSize (.forallQ body) * (250 * Dbig + 30 * N + 1200) + 18 * (encodeQBF (.forallQ body)).length
      rw [hsz]; simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil]
      change resU.2.dep ≤ 4 + N + 6 * qbfSize body at hdu
      dsimp only [bInv] at htcj
      have hDb_def : Dbig = 4 + N + 6 * (1 + qbfSize body) := rfl
      omega
    · simp only [bEmitQBF]
      have hc := steps_trans (steps_trans (steps_trans hpre sb) hcont) htail
      simpa only [st7, st6, st5, st4, st3, st2, st1, resSh, resU, p, hr9] using hc
  | existsQ body ih =>
    intro d gs rest kstk st hd hr9 hr10 hr11 hgstk hs0 hstk hmem
    simp only [encodeQBF, List.cons_append, List.nil_append] at hs0
    have hpre := qbfLoop_exists_pre d (encodeQBF body ++ rest) kstk st hr9 hstk hs0
    let st1 : MState := { st with r6 := 0, r9 := d + 1, s0 := encodeQBF body ++ rest, stk := 0 :: 7 :: kstk }
    let resU := bEmitQBF bEmitBase.rId rD rBD rT pows vars (d + 1) gs body
    rcases ih (d + 1) gs rest (7 :: kstk) st1 (by simp [countQuants] at hd; omega)
      rfl hr10 hr11 hgstk rfl rfl hmem with ⟨tb, r3a, r4a, r5a, r6a, r7a, r8a, htb, sb⟩
    let st2 : MState := { st with r0 := resU.2.pos, r1 := resU.2.neg, r2 := resU.2.dep,
                                  r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                  r9 := d + 1, r11 := resU.1.length, gstk := gstkOf resU.1,
                                  s0 := rest, stk := 7 :: kstk }
    have hcont := qbfLoop_exists_cont d kstk st2 rfl rfl
    let st3 : MState := { st2 with r6 := 1, r9 := d, stk := resU.2.pos :: resU.2.neg :: resU.2.dep :: kstk }
    let p := pows.getD d bEmitBase.rId
    have hd_lt : d < pows.length := by simp [countQuants] at hd; omega
    have spow := subLoadPowInvAtR9_steps d pows st3 rfl hd_lt hmem.2.2.2.2.2.2.2.2.1
    let st4 : MState := { st3 with r3 := p.neg, r4 := p.pos, r5 := p.dep, r7 := 33 + 3 * d, r8 := 33 + 3 * d + 2 }
    let resSh := bConj resU.1 resU.2 (bInv p)
    rcases subConj_steps resU.1 resU.2 (bInv p) st4 rfl rfl rfl rfl rfl rfl rfl rfl
      with ⟨tcj, r3b, r4b, r5b, r6b, r7b, r8b, htcj, scj⟩
    let st5 : MState := { st4 with r0 := resSh.2.pos, r1 := resSh.2.neg, r2 := resSh.2.dep,
                                   r3 := r3b, r4 := r4b, r5 := r5b, r6 := r6b, r7 := r7b, r8 := r8b,
                                   r11 := resSh.1.length, gstk := gstkOf resSh.1 }
    have smov : Steps ⟨[.mov .r3 .r0, .mov .r4 .r1, .mov .r5 .r2], st5⟩ 3
        ⟨[], { st5 with r3 := resSh.2.pos, r4 := resSh.2.neg, r5 := resSh.2.dep }⟩ :=
      Steps.step rfl (Steps.step rfl (Steps.step rfl (Steps.refl _)))
    let st6 : MState := { st5 with r3 := resSh.2.pos, r4 := resSh.2.neg, r5 := resSh.2.dep }
    have spop := popRegStk_r012_steps resU.2.pos resU.2.neg resU.2.dep kstk st6 rfl
    let st7 : MState := { st6 with r0 := resU.2.pos, r1 := resU.2.neg, r2 := resU.2.dep, stk := kstk }
    rcases subOr_steps resSh.1 rD rBD rT resU.2 resSh.2 st7 rfl rfl rfl rfl rfl rfl rfl rfl
      hmem.2.2.2.2.2.1 hmem.2.2.2.2.2.2.2.1 hmem.2.2.2.2.2.2.1
      with ⟨tor, r3', r4', r5', r6', r7', r8', htor, sor⟩
    have htail := steps_frame [qbfLoopInstr] (steps_append (steps_append (steps_append (steps_append spow scj) smov) spop) sor)
    simp only [List.nil_append] at htail
    have hdu := bEmitQBF_dep_le bEmitBase.rId rD rBD rT pows vars N hpLen hvLen hdId hdD hdBD hdT hpD hvD
      body (d + 1) gs (by simp [countQuants] at hd; omega)
    have hdp : p.dep = d := hpD d (by omega)
    have hdsh : resSh.2.dep = max resU.2.dep d + 1 := by
      have : resSh.2.dep = max resU.2.dep (bInv p).dep + 1 := by unfold resSh bConj bPairWord; rfl
      rw [this]; dsimp only [bInv]; rw [hdp]
    refine ⟨18 + tb + 19 + ((5 * d + 42) + tcj + 3 + 3 + tor), r3', r4', r5', r6', r7', r8', ?_, ?_⟩
    · let Dbig := 4 + N + 6 * qbfSize (.existsQ body)
      have hb_le : qbfSize body * (250 * (4 + N + 6 * qbfSize body) + 30 * N + 1200) ≤
          qbfSize body * (250 * Dbig + 30 * N + 1200) := Nat.mul_le_mul_left _ (by simp [Dbig, qbfSize]; omega)
      have hsz : qbfSize (.existsQ body) * (250 * Dbig + 30 * N + 1200) =
          (250 * Dbig + 30 * N + 1200) + qbfSize body * (250 * Dbig + 30 * N + 1200) := by
        simp only [qbfSize]; rw [Nat.add_mul, Nat.one_mul]
      change 18 + tb + 19 + ((5 * d + 42) + tcj + 3 + 3 + tor) ≤
        qbfSize (.existsQ body) * (250 * Dbig + 30 * N + 1200) + 18 * (encodeQBF (.existsQ body)).length
      rw [hsz]; simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil]
      change resU.2.dep ≤ 4 + N + 6 * qbfSize body at hdu
      dsimp only [bInv] at htcj
      have hDb_def : Dbig = 4 + N + 6 * (1 + qbfSize body) := rfl
      omega
    · simp only [bEmitQBF]
      have hc := steps_trans (steps_trans (steps_trans hpre sb) hcont) htail
      simpa only [st7, st6, st5, st4, st3, st2, st1, resSh, resU, p, hr9] using hc

theorem subEmitQBF_steps (φ : QBF) (rB rD rT rBD : Reg) (pows vars : List Reg) (N : Nat)
    (gs : List LayerGate) (st : MState)
    (hN : countQuants φ = N) (hpLen : pows.length = N) (hvLen : vars.length = N)
    (hdD : rD.dep = 2 + N) (hdBD : rBD.dep = 3 + N) (hdT : rT.dep = 4 + N)
    (hpD : ∀ i, i < N → (pows.getD i bEmitBase.rId).dep = i)
    (hvD : ∀ i, i < N → (vars.getD i bEmitBase.rId).dep = 4 + N)
    (hr10 : st.r10 = N) (hr11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs)
    (hs0 : st.s0 = encodeQBF φ) (hstk : st.stk = [])
    (hmem : MemHasPhaseD st.mem rB rD rT rBD pows vars) :
    let res := bEmitQBF bEmitBase.rId rD rBD rT pows vars 0 gs φ
    ∃ t r3' r4' r5' r6' r7' r8',
      t ≤ qbfSize φ * (250 * (4 + N + 6 * qbfSize φ) + 30 * N + 1200) + 18 * (encodeQBF φ).length + 4 ∧
      Steps ⟨subEmitQBF, st⟩ t
            ⟨[], { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                           r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                           r9 := 0, r11 := res.1.length, gstk := gstkOf res.1, s0 := [], stk := [] }⟩ := by
  dsimp only
  have hpre : Steps ⟨[.zero .r9, .zero .r6, .pushStk .stk .r6], st⟩ 3
      ⟨[], { st with r6 := 0, r9 := 0, stk := [0] }⟩ := by
    refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.setReg]; rfl) ?_
    refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk, hstk]; rfl) ?_
    exact Steps.refl _
  let st1 : MState := { st with r6 := 0, r9 := 0, stk := [0] }
  let res := bEmitQBF bEmitBase.rId rD rBD rT pows vars 0 gs φ
  rcases qbfLoop_eval_steps rB rD rT rBD pows vars N hpLen hvLen hdD hdBD hdT hpD hvD
    φ 0 gs [] [] st1 (by omega) rfl hr10 hr11 hgstk (by simp [st1, hs0]) rfl hmem
    with ⟨tlp, r3', r4', r5', r6', r7', r8', htlp, slp⟩
  let st2 : MState := { st with r0 := res.2.pos, r1 := res.2.neg, r2 := res.2.dep,
                                r3 := r3', r4 := r4', r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                                r9 := 0, r11 := res.1.length, gstk := gstkOf res.1, s0 := [], stk := [] }
  have hexit : Steps ⟨[qbfLoopInstr], st2⟩ 1 ⟨[], st2⟩ := steps_one rfl
  have hsub : subEmitQBF = [.zero .r9, .zero .r6, .pushStk .stk .r6] ++ [qbfLoopInstr] := rfl
  rw [hsub]
  refine ⟨3 + (tlp + 1), r3', r4', r5', r6', r7', r8', by omega, ?_⟩
  exact steps_append hpre (steps_trans slp hexit)

-- -----------------------------------------------------------------------------
-- Phase F Verification: `subEmitEpilogue_steps`
-- -----------------------------------------------------------------------------

theorem subEmitEpilogue_steps (gs : List LayerGate) (rB rD rT rBD uQ : Reg) (st : MState)
    (h0 : st.r0 = uQ.pos) (h1 : st.r1 = uQ.neg) (h2 : st.r2 = uQ.dep)
    (h11 : st.r11 = gs.length) (hgstk : st.gstk = gstkOf gs) (hstk : st.stk = [])
    (hmem : MemHasPhaseD st.mem rB rD rT rBD pows vars) :
    let lp := bEmitEpilogue rT bEmitBase.rGJ bEmitBase.rH gs uQ
    ∃ t r0' r1' r2' r3' r4' r5' r6' r7' r8',
      t ≤ 90 * (max rT.dep uQ.dep + 1) + 170 ∧
      lp.out = lp.gates.length - 1 ∧
      Steps ⟨subEmitEpilogue, st⟩ t
        ⟨[], { st with r0 := r0', r1 := r1', r2 := r2', r3 := r3', r4 := r4',
                       r5 := r5', r6 := r6', r7 := r7', r8 := r8',
                       r9 := lp.depth, r11 := lp.gates.length, gstk := gstkOf lp.gates, stk := [] }⟩ := by
  dsimp only
  unfold subEmitEpilogue bEmitEpilogue; dsimp only
  let rNeg := bNeg gs rT uQ
  let d := rNeg.2.dep
  let rGJ1 := bPadTo rNeg.1 bEmitBase.rGJ d
  let rH1  := bPadTo rGJ1.1 bEmitBase.rH d
  let rOut := bEmit rH1.1 (.lWord [rH1.2.neg, rNeg.2.pos, rNeg.2.pos, rGJ1.2.neg, rH1.2.pos])
  -- 1. `subNeg`
  rcases subNeg_steps gs rT uQ st h0 h1 h2 h11 hgstk hmem.2.2.2.2.2.2.1
    with ⟨t1, r3a, r4a, r5a, r6a, r7a, r8a, ht1, s1⟩
  let st1 : MState := { st with r0 := rNeg.2.pos, r1 := rNeg.2.neg, r2 := rNeg.2.dep,
                                r3 := r3a, r4 := r4a, r5 := r5a, r6 := r6a, r7 := r7a, r8 := r8a,
                                r11 := rNeg.1.length, gstk := gstkOf rNeg.1 }
  -- 2. `pushRegStk .r0 .r1 .r2`
  have s2 := pushRegStk_r012_steps st1
  let st2 : MState := { st1 with stk := [rNeg.2.pos, rNeg.2.neg, d] }
  have hst2_eq : { st1 with stk := st1.r0 :: st1.r1 :: st1.r2 :: st1.stk } = st2 := by simp [st2, st1, hstk, d]
  rw [hst2_eq] at s2
  -- 3. `[.mov .r6 .r2]`
  have s3 : Steps ⟨[.mov .r6 .r2], st2⟩ 1 ⟨[], { st2 with r6 := d }⟩ := steps_one rfl
  let st3 : MState := { st2 with r6 := d }
  -- 4. `loadRegAtImm 15 .r0 .r1 .r2` (`bEmitBase.rGJ`)
  have s4 := loadRegAtImm_r012_steps 15 bEmitBase.rGJ st3 hmem.2.2.1
  let st4 : MState := { st3 with r0 := bEmitBase.rGJ.pos, r1 := bEmitBase.rGJ.neg, r2 := bEmitBase.rGJ.dep, r8 := 17 }
  -- 5. `subPadU` (`rGJ1`)
  rcases subPadU_steps rNeg.1 bEmitBase.rGJ d st4 rfl rfl rfl rfl rfl rfl with ⟨r7b, r8b, s5⟩
  let st5 : MState := { st4 with r0 := rGJ1.2.pos, r1 := rGJ1.2.neg, r2 := rGJ1.2.dep,
                                 r7 := r7b, r8 := r8b, r11 := rGJ1.1.length, gstk := gstkOf rGJ1.1 }
  -- 6. `[.mov .r3 .r1]`
  have s6 : Steps ⟨[.mov .r3 .r1], st5⟩ 1 ⟨[], { st5 with r3 := rGJ1.2.neg }⟩ := steps_one rfl
  let st6 : MState := { st5 with r3 := rGJ1.2.neg }
  -- 7. `loadRegAtImm 18 .r0 .r1 .r2` (`bEmitBase.rH`)
  have s7 := loadRegAtImm_r012_steps 18 bEmitBase.rH st6 hmem.2.2.2.1
  let st7 : MState := { st6 with r0 := bEmitBase.rH.pos, r1 := bEmitBase.rH.neg, r2 := bEmitBase.rH.dep, r8 := 20 }
  -- 8. `subPadU` (`rH1`)
  rcases subPadU_steps rGJ1.1 bEmitBase.rH d st7 rfl rfl rfl rfl rfl rfl with ⟨r7c, r8c, s8⟩
  let st8 : MState := { st7 with r0 := rH1.2.pos, r1 := rH1.2.neg, r2 := rH1.2.dep,
                                 r7 := r7c, r8 := r8c, r11 := rH1.1.length, gstk := gstkOf rH1.1 }
  -- 9. `popRegStk .r4 .r5 .r6`
  have s9 := popRegStk_r456_steps rNeg.2.pos rNeg.2.neg d [] st8 rfl
  let st9 : MState := { st8 with r4 := rNeg.2.pos, r5 := rNeg.2.neg, r6 := d, stk := [] }
  -- 10. `emitWordRegs [.r1, .r4, .r4, .r3, .r0]`
  have s10 := emitWordRegs_steps [.r1, .r4, .r4, .r3, .r0] (by decide) rH1.1 st9 rfl rfl
  have hmap10 : [RegId.r1, .r4, .r4, .r3, .r0].map st9.getReg =
      [rH1.2.neg, rNeg.2.pos, rNeg.2.pos, rGJ1.2.neg, rH1.2.pos] := rfl
  rw [hmap10] at s10
  let st10 : MState := { st9 with r8 := 5, r11 := rOut.1.length, gstk := gstkOf rOut.1 }
  have hst10_eq : { st9 with r8 := [RegId.r1, .r4, .r4, .r3, .r0].length, r11 := rH1.1.length + 1,
                             gstk := gstkOf (rH1.1 ++ [.lWord [rH1.2.neg, rNeg.2.pos, rNeg.2.pos, rGJ1.2.neg, rH1.2.pos]]) } = st10 := by
    simp [st10, rOut, bEmit]
  rw [hst10_eq] at s10
  -- 11. `[.mov .r9 .r6, .inc .r9]`
  have s11 : Steps ⟨[.mov .r9 .r6, .inc .r9], st10⟩ 2 ⟨[], { st10 with r9 := d + 1 }⟩ :=
    Steps.step rfl (Steps.step rfl (Steps.refl _))
  have hc := steps_append (steps_append (steps_append (steps_append (steps_append
    (steps_append (steps_append (steps_append (steps_append (steps_append s1 s2) s3) s4) s5) s6) s7) s8) s9) s10) s11
  have hd_eq : d = max rT.dep uQ.dep + 1 := by unfold d rNeg bNeg bComp bPairWord bInv; rfl
  have hout : rOut.2 = rOut.1.length - 1 := by simp [rOut, bEmit]
  refine ⟨t1 + 3 + 1 + (15 + 6) + (29 * (d - bEmitBase.rGJ.dep) + 3) + 1 + (18 + 6) +
          (29 * (d - bEmitBase.rH.dep) + 3) + 3 + (2 * 5 + 9) + 2,
          rH1.2.pos, rH1.2.neg, rH1.2.dep, rGJ1.2.neg, rNeg.2.pos, rNeg.2.neg, d, r7c, 5,
          by omega, hout, ?_⟩
  simpa only [st10, st9, st8, st7, st6, st5, st4, st3, st2, st1, List.append_assoc] using hc

-- -----------------------------------------------------------------------------
-- Phase G Verification: `subPushBinNatR0`, `subStreamGates`, `subStreamReadout`,
--                       `subEmitUTLCAndBudget_steps`
-- -----------------------------------------------------------------------------

private def toBitsRevAux : Nat → Nat → List Bool → List Bool
  | 0, _, acc => acc
  | _ + 1, 0, acc => acc
  | f + 1, m + 1, acc => toBitsRevAux f ((m + 1) / 2) (((m + 1) % 2 == 1) :: acc)

private def pushPairs : List Bool → List Bool → List Bool
  | [],      s1 => s1
  | b :: tl, s1 => pushPairs tl (true :: b :: s1)

private theorem pushPairs_toBitsRevAux :
    ∀ (fuel v : Nat), v < fuel → ∀ (bs acc : List Bool),
      pushPairs (toBitsRevAux fuel v bs) (false :: acc) = pushPairs bs (encodeBinNat v ++ acc)
  | 0, _, hlt, _, _ => False.elim (Nat.not_lt_zero _ hlt)
  | _ + 1, 0, _, bs, acc => by rw [toBitsRevAux, encodeBinNat_zero]; rfl
  | f + 1, m + 1, hlt, bs, acc => by
    have hdiv : (m + 1) / 2 < f :=
      Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.succ_pos m) (Nat.lt_succ_self 1)) (Nat.le_of_lt_succ hlt)
    rw [toBitsRevAux, encodeBinNat_succ, pushPairs_toBitsRevAux f ((m + 1) / 2) hdiv]
    rfl

private theorem toBitsRevAux_len_le :
    ∀ (fuel v : Nat) (bs : List Bool), (toBitsRevAux fuel v bs).length ≤ v + bs.length
  | 0, _, _ => by simp [toBitsRevAux]
  | _ + 1, 0, _ => by simp [toBitsRevAux]
  | f + 1, m + 1, bs => by
    rw [toBitsRevAux]
    have hih := toBitsRevAux_len_le f ((m + 1) / 2) (((m + 1) % 2 == 1) :: bs)
    simp only [List.length_cons] at hih
    have hdiv : (m + 1) / 2 ≤ m := by omega
    omega

private theorem div2Push_loop_steps :
    ∀ (fuel v : Nat), v < fuel → ∀ (bs : List Bool) (st : MState),
      st.r0 = v → st.s2 = bs →
      Steps ⟨[.whileNz .r0 [.div2Push .s2 .r0]], st⟩
            (2 * ((toBitsRevAux fuel v bs).length - bs.length) + 1)
            ⟨[], { st with r0 := 0, s2 := toBitsRevAux fuel v bs }⟩
  | 0, _, hlt, _, _, _, _ => False.elim (Nat.not_lt_zero _ hlt)
  | _ + 1, 0, _, bs, st, h0, hs2 => by
    rw [toBitsRevAux, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    refine steps_one ?_; simp only [step1, MState.getReg, h0]; cases st; simp_all
  | f + 1, m + 1, hlt, bs, st, h0, hs2 => by
    have hdiv : (m + 1) / 2 < f :=
      Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.succ_pos m) (Nat.lt_succ_self 1)) (Nat.le_of_lt_succ hlt)
    let bit := ((m + 1) % 2 == 1)
    have hpre : Steps ⟨[.whileNz .r0 [.div2Push .s2 .r0]], st⟩ 2
        ⟨[.whileNz .r0 [.div2Push .s2 .r0]], { st with r0 := (m + 1) / 2, s2 := bit :: bs }⟩ := by
      refine Steps.step (by simp only [step1, MState.getReg, h0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, MState.getBitStk, MState.setBitStk, h0, hs2]; rfl) ?_
      exact Steps.refl _
    have hih := div2Push_loop_steps f ((m + 1) / 2) hdiv (bit :: bs) { st with r0 := (m + 1) / 2, s2 := bit :: bs } rfl rfl
    have hc := steps_trans hpre hih
    have hge : bs.length + 1 ≤ (toBitsRevAux f ((m + 1) / 2) (bit :: bs)).length := by
      have hmono : ∀ (fu x : Nat) (acc : List Bool), acc.length ≤ (toBitsRevAux fu x acc).length := by
        intro fu; induction fu with
        | zero => intro _ _; exact Nat.le_refl _
        | succ fu' ih =>
          intro x acc; cases x with
          | zero => exact Nat.le_refl _
          | succ x' =>
            rw [toBitsRevAux]
            have h1 := ih ((x' + 1) / 2) (((x' + 1) % 2 == 1) :: acc)
            simp only [List.length_cons] at h1
            exact Nat.le_trans (Nat.le_succ acc.length) h1
      exact hmono f ((m + 1) / 2) (bit :: bs)
    rw [toBitsRevAux]
    have ht : 2 + (2 * ((toBitsRevAux f ((m + 1) / 2) (bit :: bs)).length - (bit :: bs).length) + 1) =
        2 * ((toBitsRevAux f ((m + 1) / 2) (bit :: bs)).length - bs.length) + 1 := by
      simp only [List.length_cons]; omega
    rw [ht] at hc; exact hc

private theorem pushPairs_loop_steps :
    ∀ (bs acc : List Bool) (st : MState), st.s2 = bs → st.s1 = acc →
      Steps ⟨[.whileBit .s2 [.pushBit .s1 false, .pushBit .s1 true] [.pushBit .s1 true, .pushBit .s1 true]], st⟩
            (3 * bs.length + 1)
            ⟨[], { st with s2 := [], s1 := pushPairs bs acc }⟩
  | [], acc, st, hs2, hs1 => by
    refine steps_one ?_; simp only [step1, MState.getBitStk, hs2, pushPairs]; cases st; simp_all
  | b :: tl, acc, st, hs2, hs1 => by
    have hpre : Steps ⟨[.whileBit .s2 [.pushBit .s1 false, .pushBit .s1 true] [.pushBit .s1 true, .pushBit .s1 true]], st⟩ 3
        ⟨[.whileBit .s2 [.pushBit .s1 false, .pushBit .s1 true] [.pushBit .s1 true, .pushBit .s1 true]],
         { st with s2 := tl, s1 := true :: b :: acc }⟩ := by
      cases b with
      | false =>
        refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs2]; rfl) ?_
        refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs1]; rfl) ?_
        refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
        exact Steps.refl _
      | true =>
        refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs2]; rfl) ?_
        refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk, hs1]; rfl) ?_
        refine Steps.step (by simp only [step1, MState.getBitStk, MState.setBitStk]; rfl) ?_
        exact Steps.refl _
    have hih := pushPairs_loop_steps tl (true :: b :: acc) { st with s2 := tl, s1 := true :: b :: acc } rfl rfl
    have hc := steps_trans hpre hih
    have ht : 3 + (3 * tl.length + 1) = 3 * (tl.length + 1) + 1 := by omega
    rw [ht] at hc; exact hc

theorem subPushBinNatR0_steps (v : Nat) (st : MState) (h0 : st.r0 = v) (hs2 : st.s2 = []) :
    ∃ t ≤ 5 * v + 3,
      Steps ⟨subPushBinNatR0, st⟩ t ⟨[], { st with r0 := 0, s2 := [], s1 := encodeBinNat v ++ st.s1 }⟩ := by
  have s1 : Steps ⟨[.pushBit .s1 false], st⟩ 1 ⟨[], { st with s1 := false :: st.s1 }⟩ := steps_one rfl
  let st1 : MState := { st with s1 := false :: st.s1 }
  have s2 := div2Push_loop_steps (v + 1) v (Nat.lt_succ_self v) [] st1 h0 hs2
  let bits := toBitsRevAux (v + 1) v []
  let st2 : MState := { st1 with r0 := 0, s2 := bits }
  have s3 := pushPairs_loop_steps bits (false :: st.s1) st2 rfl rfl
  have hpp := pushPairs_toBitsRevAux (v + 1) v (Nat.lt_succ_self v) [] st.s1
  have hlen := toBitsRevAux_len_le (v + 1) v []
  have hprog : subPushBinNatR0 =
      ([.pushBit .s1 false] ++ [.whileNz .r0 [.div2Push .s2 .r0]]) ++
      [.whileBit .s2 [.pushBit .s1 false, .pushBit .s1 true] [.pushBit .s1 true, .pushBit .s1 true]] := rfl
  rw [hprog]
  have hc := steps_append (steps_append s1 s2) s3
  refine ⟨1 + (2 * (bits.length - ([] : List Bool).length) + 1) + (3 * bits.length + 1), by dsimp only [bits]; simp only [List.length_nil, Nat.sub_zero] at hlen ⊢; omega, ?_⟩
  rw [hpp] at hc
  simpa only [pushPairs, st2, st1, bits] using hc

private theorem rev_gstk_to_stk_steps :
    ∀ (xs acc : List Nat) (st : MState), st.gstk = xs → st.stk = acc →
      ∃ r0', Steps ⟨[.whileStk .gstk [.popStk .gstk .r0, .pushStk .stk .r0]], st⟩ (3 * xs.length + 1)
                   ⟨[], { st with r0 := r0', gstk := [], stk := xs.reverseAux acc }⟩
  | [], acc, st, hgs, hst => ⟨st.r0, steps_one (by simp only [step1, MState.getNatStk, hgs, List.reverseAux]; cases st; simp_all)⟩
  | v :: tl, acc, st, hgs, hst => by
    have hpre : Steps ⟨[.whileStk .gstk [.popStk .gstk .r0, .pushStk .stk .r0]], st⟩ 3
        ⟨[.whileStk .gstk [.popStk .gstk .r0, .pushStk .stk .r0]],
         { st with r0 := v, gstk := tl, stk := v :: acc }⟩ := by
      refine Steps.step (by simp only [step1, MState.getNatStk, hgs]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hgs]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.getNatStk, MState.setNatStk, hst]; rfl) ?_
      exact Steps.refl _
    rcases rev_gstk_to_stk_steps tl (v :: acc) { st with r0 := v, gstk := tl, stk := v :: acc } rfl rfl with ⟨r0', hih⟩
    refine ⟨r0', ?_⟩
    have hc := steps_trans hpre hih
    have ht : 3 + (3 * tl.length + 1) = 3 * (tl.length + 1) + 1 := by omega
    rw [ht] at hc; exact hc

private def repeatBits : Nat → List Bool → List Bool
  | 0, _      => []
  | k + 1, bs => bs ++ repeatBits k bs

private theorem repeatBits_snoc (k : Nat) (bs : List Bool) :
    repeatBits k bs ++ bs = bs ++ repeatBits k bs := by
  induction k with
  | zero => simp [repeatBits]
  | succ m ih => simp [repeatBits, List.append_assoc, ih]

private theorem whilePushConstBits_steps (bs : List Bool) :
    ∀ (k : Nat) (st : MState), st.r0 = k →
      Steps ⟨[.whileNz .r0 (.dec .r0 :: pushConstBits bs)], st⟩ ((bs.length + 2) * k + 1)
            ⟨[], { st with r0 := 0, s1 := repeatBits k bs ++ st.s1 }⟩
  | 0, st, h0 => by
    refine steps_one ?_; simp only [step1, MState.getReg, h0, repeatBits, List.nil_append]; cases st; simp_all
  | k + 1, st, h0 => by
    have hpre : Steps ⟨[.whileNz .r0 (.dec .r0 :: pushConstBits bs)], st⟩ 2
        ⟨pushConstBits bs ++ [.whileNz .r0 (.dec .r0 :: pushConstBits bs)], { st with r0 := k }⟩ := by
      refine Steps.step (by simp only [step1, MState.getReg, h0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, h0]; rfl) ?_
      exact Steps.refl _
    have hp := steps_frame [.whileNz .r0 (.dec .r0 :: pushConstBits bs)] (pushConstBits_steps bs { st with r0 := k })
    simp only [List.nil_append] at hp
    have hih := whilePushConstBits_steps bs k { st with r0 := k, s1 := bs ++ st.s1 } rfl
    have hc := steps_trans (steps_trans hpre hp) hih
    have ht : 2 + bs.length + ((bs.length + 2) * k + 1) = (bs.length + 2) * (k + 1) + 1 := by
      rw [Nat.mul_succ]; omega
    have hrep : repeatBits k bs ++ (bs ++ st.s1) = repeatBits (k + 1) bs ++ st.s1 := by
      rw [← List.append_assoc, repeatBits_snoc, repeatBits, List.append_assoc]
    rw [ht, hrep] at hc; exact hc

private def gateRHS (curDepth : Nat) : LayerGate → UTLC
  | .lP0      => utP0
  | .lP1      => utP1
  | .lN0      => utN0
  | .lN1      => utN1
  | .lWord ws => .lam (utApplyWord curDepth ws (.var 0))

private def streamGatesBits : Nat → List LayerGate → List Bool → List Bool
  | _, [], acc => acc
  | d, g :: rest, acc => streamGatesBits (d + 1) rest (encodeUTLC (gateRHS d g) ++ acc)

private theorem encodeUTLC_compileLayerGatesToUTLC (depth out : Nat) :
    ∀ (curDepth : Nat) (gs : List LayerGate) (acc : List Bool),
      encodeUTLC (compileLayerGatesToUTLC depth out curDepth gs) ++ acc =
      repeatBits gs.length [true, false, false, true] ++
      encodeUTLC (compileLayerGatesToUTLC depth out (curDepth + gs.length) []) ++
      streamGatesBits curDepth gs acc
  | curDepth, [], acc => by simp [repeatBits, streamGatesBits]
  | curDepth, g :: rest, acc => by
    have hstep : compileLayerGatesToUTLC depth out curDepth (g :: rest) =
        .app (.lam (compileLayerGatesToUTLC depth out (curDepth + 1) rest)) (gateRHS curDepth g) := by
      cases g <;> rfl
    rw [hstep]
    simp only [encodeUTLC, List.length_cons, repeatBits, streamGatesBits, List.append_assoc]
    have hih := encodeUTLC_compileLayerGatesToUTLC depth out (curDepth + 1) rest (encodeUTLC (gateRHS curDepth g) ++ acc)
    have hadd : curDepth + 1 + rest.length = curDepth + (rest.length + 1) := by omega
    rw [hadd] at hih
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hih ⊢
    rw [hih]

private theorem encodeUTLC_utIterW (k : Nat) (t : UTLC) :
    encodeUTLC (utIterW k t) = repeatBits k [true, false, false, true] ++ encodeUTLC t ++ repeatBits k (encodeUTLC utI) := by
  induction k with
  | zero => simp [utIterW, repeatBits]
  | succ m ih =>
    simp only [utIterW, utW, encodeUTLC, ih, repeatBits, List.append_assoc, List.cons_append, List.nil_append]
    rw [repeatBits_snoc]

private theorem streamWord_loop_steps (curDepth : Nat) :
    ∀ (ws : List Nat) (accT : UTLC) (tailStk : List Nat) (tailS1 : List Bool) (st : MState),
      st.r2 = ws.length → st.r10 = curDepth → st.stk = ws ++ tailStk →
      st.s1 = encodeUTLC accT ++ tailS1 → st.s2 = [] →
      ∃ t r0' r3',
        t ≤ ws.length * (5 * curDepth + 15) + 1 ∧
        Steps ⟨[.whileNz .r2 ([.dec .r2, .popStk .stk .r3, .mov .r0 .r10, .sub .r0 .r3] ++
                 subPushBinNatR0 ++ pushConstBits [true, false, false, false])], st⟩ t
              ⟨[], { st with r0 := r0', r2 := 0, r3 := r3', stk := tailStk,
                             s1 := encodeUTLC (utApplyWord curDepth ws accT) ++ tailS1, s2 := [] }⟩
  | [], accT, tailStk, tailS1, st, hr2, _, hstk, hs1, hs2 => by
    refine ⟨1, st.r0, st.r3, by omega, steps_one ?_⟩
    simp only [utApplyWord, step1, MState.getReg, hr2]; cases st; simp_all
  | a :: rest, accT, tailStk, tailS1, st, hr2, hr10, hstk, hs1, hs2 => by
    let body : Prog := [.dec .r2, .popStk .stk .r3, .mov .r0 .r10, .sub .r0 .r3] ++
                       subPushBinNatR0 ++ pushConstBits [true, false, false, false]
    let wLoop : Instr := .whileNz .r2 body
    have hpre : Steps ⟨[wLoop], st⟩ 5
        ⟨(subPushBinNatR0 ++ pushConstBits [true, false, false, false]) ++ [wLoop],
         { st with r0 := curDepth - a, r2 := rest.length, r3 := a, stk := rest ++ tailStk }⟩ := by
      refine Steps.step (by simp only [wLoop, body, step1, MState.getReg, hr2]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr2]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk, List.cons_append]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, hr10]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      simp only [List.append_eq, List.nil_append, List.append_assoc, List.cons_append,
                 List.length_cons, Nat.add_sub_cancel, wLoop, body, ← hr10]
      exact Steps.refl _
    let st1 : MState := { st with r0 := curDepth - a, r2 := rest.length, r3 := a, stk := rest ++ tailStk }
    rcases subPushBinNatR0_steps (curDepth - a) st1 rfl hs2 with ⟨tp, htp, sp⟩
    let st2 : MState := { st1 with r0 := 0, s2 := [], s1 := encodeBinNat (curDepth - a) ++ st.s1 }
    have s4 := pushConstBits_steps [true, false, false, false] st2
    let st3 : MState := { st2 with s1 := [true, false, false, false] ++ (encodeBinNat (curDepth - a) ++ st.s1) }
    have hs1_next : st3.s1 = encodeUTLC (.app (.var (curDepth - a)) accT) ++ tailS1 := by
      simp only [st3, hs1, encodeUTLC, List.append_assoc, List.cons_append, List.nil_append]
    rcases streamWord_loop_steps curDepth rest (.app (.var (curDepth - a)) accT) tailStk tailS1 st3
      rfl hr10 rfl hs1_next rfl with ⟨trest, r0', r3', htrest, sih⟩
    have hmid := steps_frame [wLoop] (steps_append sp s4)
    simp only [List.nil_append] at hmid
    have hfull := steps_trans (steps_trans hpre hmid) sih
    refine ⟨5 + (tp + 4) + trest, r0', r3', ?_, ?_⟩
    · have hmul : (rest.length + 1) * (5 * curDepth + 15) =
          (5 * curDepth + 15) + rest.length * (5 * curDepth + 15) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simp only [List.length_cons]; omega
    · simpa only [utApplyWord, st3, st2, st1] using hfull

private theorem utBase_encode_lens :
    (encodeUTLC utP0).length ≤ 600 ∧ (encodeUTLC utP1).length ≤ 600 ∧
    (encodeUTLC utN0).length ≤ 600 ∧ (encodeUTLC utN1).length ≤ 600 := by
  decide +kernel

private def streamGatesWhile : Instr :=
  .whileStk .stk
    [ .popStk .stk .r1,
      .ifZero .r1 (pushConstBits (encodeUTLC utP0))
        [ .dec .r1,
          .ifZero .r1 (pushConstBits (encodeUTLC utP1))
            [ .dec .r1,
              .ifZero .r1 (pushConstBits (encodeUTLC utN0))
                [ .dec .r1,
                  .ifZero .r1 (pushConstBits (encodeUTLC utN1))
                    (pushConstBits [false, false, false] ++
                     [ .popStk .stk .r2,
                       .whileNz .r2
                         ([ .dec .r2, .popStk .stk .r3, .mov .r0 .r10, .sub .r0 .r3 ] ++
                          subPushBinNatR0 ++
                          pushConstBits [true, false, false, false]) ] ++
                     pushConstBits [false, true]) ] ] ],
      .inc .r10 ]

private theorem streamGates_loop_steps (M : Nat) :
    ∀ (gs : List LayerGate) (curDepth : Nat) (st : MState),
      curDepth + gs.length ≤ M →
      (∀ g ∈ gs, match g with | .lWord ws => ws.length ≤ 6 | _ => True) →
      st.r10 = curDepth → st.stk = gs.flatMap encGate → st.s2 = [] →
      ∃ t r0' r1' r2' r3',
        t ≤ gs.length * (30 * M + 650) + 1 ∧
        Steps ⟨[streamGatesWhile], st⟩ t
              ⟨[], { st with r0 := r0', r1 := r1', r2 := r2', r3 := r3',
                             r10 := curDepth + gs.length, stk := [],
                             s1 := streamGatesBits curDepth gs st.s1, s2 := [] }⟩
  | [], curDepth, st, _, _, h10, hstk, hs2 => by
    refine ⟨1, st.r0, st.r1, st.r2, st.r3, by omega, steps_one ?_⟩
    simp only [streamGatesWhile, streamGatesBits, List.length_nil, Nat.add_zero, step1, MState.getNatStk, hstk]
    cases st; simp_all
  | g :: rest, curDepth, st, hM, hwfG, h10, hstk, hs2 => by
    have hwf_head := hwfG g (List.mem_cons_self ..)
    have hwf_tail : ∀ x ∈ rest, match x with | .lWord ws => ws.length ≤ 6 | _ => True :=
      fun x hx => hwfG x (List.mem_cons_of_mem _ hx)
    have hflat : (g :: rest).flatMap encGate = encGate g ++ rest.flatMap encGate := rfl
    rw [hflat] at hstk
    have hstep1 : ∃ t1 r0a r1a r2a r3a,
        t1 ≤ 30 * M + 650 ∧
        Steps ⟨[streamGatesWhile], st⟩ t1
              ⟨[streamGatesWhile], { st with r0 := r0a, r1 := r1a, r2 := r2a, r3 := r3a,
                                             r10 := curDepth + 1, stk := rest.flatMap encGate,
                                             s1 := encodeUTLC (gateRHS curDepth g) ++ st.s1, s2 := [] }⟩ := by
      cases g with
      | lP0 =>
        have hpre : Steps ⟨[streamGatesWhile], st⟩ 3
            ⟨pushConstBits (encodeUTLC utP0) ++ [.inc .r10, streamGatesWhile],
             { st with r1 := 0, stk := rest.flatMap encGate }⟩ := by
          refine Steps.step (by simp only [streamGatesWhile, step1, MState.getNatStk, hstk, encGate, List.cons_append]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk, encGate, List.cons_append, List.nil_append]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          exact Steps.refl _
        have hp := steps_frame [.inc .r10, streamGatesWhile] (pushConstBits_steps (encodeUTLC utP0) { st with r1 := 0, stk := rest.flatMap encGate })
        simp only [List.nil_append] at hp
        have hinc : Steps ⟨[.inc .r10, streamGatesWhile], { st with r1 := 0, stk := rest.flatMap encGate, s1 := encodeUTLC utP0 ++ st.s1 }⟩ 1
            ⟨[streamGatesWhile], { st with r1 := 0, r10 := curDepth + 1, stk := rest.flatMap encGate, s1 := encodeUTLC utP0 ++ st.s1 }⟩ := by
          refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, h10]
        refine ⟨3 + (encodeUTLC utP0).length + 1, st.r0, 0, st.r2, st.r3, by have := utBase_encode_lens.1; omega, ?_⟩
        simpa only [gateRHS, hs2] using steps_trans (steps_trans hpre hp) hinc
      | lP1 =>
        have hpre : Steps ⟨[streamGatesWhile], st⟩ 5
            ⟨pushConstBits (encodeUTLC utP1) ++ [.inc .r10, streamGatesWhile],
             { st with r1 := 0, stk := rest.flatMap encGate }⟩ := by
          refine Steps.step (by simp only [streamGatesWhile, step1, MState.getNatStk, hstk, encGate, List.cons_append]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk, encGate, List.cons_append, List.nil_append]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          exact Steps.refl _
        have hp := steps_frame [.inc .r10, streamGatesWhile] (pushConstBits_steps (encodeUTLC utP1) { st with r1 := 0, stk := rest.flatMap encGate })
        simp only [List.nil_append] at hp
        have hinc : Steps ⟨[.inc .r10, streamGatesWhile], { st with r1 := 0, stk := rest.flatMap encGate, s1 := encodeUTLC utP1 ++ st.s1 }⟩ 1
            ⟨[streamGatesWhile], { st with r1 := 0, r10 := curDepth + 1, stk := rest.flatMap encGate, s1 := encodeUTLC utP1 ++ st.s1 }⟩ := by
          refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, h10]
        refine ⟨5 + (encodeUTLC utP1).length + 1, st.r0, 0, st.r2, st.r3, by have := utBase_encode_lens.2.1; omega, ?_⟩
        simpa only [gateRHS, hs2] using steps_trans (steps_trans hpre hp) hinc
      | lN0 =>
        have hpre : Steps ⟨[streamGatesWhile], st⟩ 7
            ⟨pushConstBits (encodeUTLC utN0) ++ [.inc .r10, streamGatesWhile],
             { st with r1 := 0, stk := rest.flatMap encGate }⟩ := by
          refine Steps.step (by simp only [streamGatesWhile, step1, MState.getNatStk, hstk, encGate, List.cons_append]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk, encGate, List.cons_append, List.nil_append]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          exact Steps.refl _
        have hp := steps_frame [.inc .r10, streamGatesWhile] (pushConstBits_steps (encodeUTLC utN0) { st with r1 := 0, stk := rest.flatMap encGate })
        simp only [List.nil_append] at hp
        have hinc : Steps ⟨[.inc .r10, streamGatesWhile], { st with r1 := 0, stk := rest.flatMap encGate, s1 := encodeUTLC utN0 ++ st.s1 }⟩ 1
            ⟨[streamGatesWhile], { st with r1 := 0, r10 := curDepth + 1, stk := rest.flatMap encGate, s1 := encodeUTLC utN0 ++ st.s1 }⟩ := by
          refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, h10]
        refine ⟨7 + (encodeUTLC utN0).length + 1, st.r0, 0, st.r2, st.r3, by have := utBase_encode_lens.2.2.1; omega, ?_⟩
        simpa only [gateRHS, hs2] using steps_trans (steps_trans hpre hp) hinc
      | lN1 =>
        have hpre : Steps ⟨[streamGatesWhile], st⟩ 9
            ⟨pushConstBits (encodeUTLC utN1) ++ [.inc .r10, streamGatesWhile],
             { st with r1 := 0, stk := rest.flatMap encGate }⟩ := by
          refine Steps.step (by simp only [streamGatesWhile, step1, MState.getNatStk, hstk, encGate, List.cons_append]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk, encGate, List.cons_append, List.nil_append]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          exact Steps.refl _
        have hp := steps_frame [.inc .r10, streamGatesWhile] (pushConstBits_steps (encodeUTLC utN1) { st with r1 := 0, stk := rest.flatMap encGate })
        simp only [List.nil_append] at hp
        have hinc : Steps ⟨[.inc .r10, streamGatesWhile], { st with r1 := 0, stk := rest.flatMap encGate, s1 := encodeUTLC utN1 ++ st.s1 }⟩ 1
            ⟨[streamGatesWhile], { st with r1 := 0, r10 := curDepth + 1, stk := rest.flatMap encGate, s1 := encodeUTLC utN1 ++ st.s1 }⟩ := by
          refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, h10]
        refine ⟨9 + (encodeUTLC utN1).length + 1, st.r0, 0, st.r2, st.r3, by have := utBase_encode_lens.2.2.2; omega, ?_⟩
        simpa only [gateRHS, hs2] using steps_trans (steps_trans hpre hp) hinc
      | lWord ws =>
        have hpre : Steps ⟨[streamGatesWhile], st⟩ 9
            ⟨(pushConstBits [false, false, false] ++
              [.popStk .stk .r2,
               .whileNz .r2 ([.dec .r2, .popStk .stk .r3, .mov .r0 .r10, .sub .r0 .r3] ++
                 subPushBinNatR0 ++ pushConstBits [true, false, false, false])] ++
              pushConstBits [false, true]) ++ [.inc .r10, streamGatesWhile],
             { st with r1 := 1, stk := ws.length :: (ws ++ rest.flatMap encGate) }⟩ := by
          refine Steps.step (by simp only [streamGatesWhile, step1, MState.getNatStk, hstk, encGate, List.cons_append]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getNatStk, MState.setNatStk, MState.setReg, hstk, encGate, List.cons_append]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
          refine Steps.step (by simp only [step1, MState.getReg]; rfl) ?_
          exact Steps.refl _
        let st1 : MState := { st with r1 := 1, stk := ws.length :: (ws ++ rest.flatMap encGate) }
        have sp0 := pushConstBits_steps [false, false, false] st1
        let st2 : MState := { st1 with s1 := [false, false, false] ++ st.s1 }
        have spop : Steps ⟨[.popStk .stk .r2], st2⟩ 1 ⟨[], { st2 with r2 := ws.length, stk := ws ++ rest.flatMap encGate }⟩ :=
          steps_one rfl
        let st3 : MState := { st2 with r2 := ws.length, stk := ws ++ rest.flatMap encGate }
        have hs1_var0 : st3.s1 = encodeUTLC (.var 0) ++ st.s1 := rfl
        rcases streamWord_loop_steps curDepth ws (.var 0) (rest.flatMap encGate) st.s1 st3 rfl h10 rfl hs1_var0 hs2
          with ⟨tw, r0a, r3a, htw, sw⟩
        let st4 : MState := { st3 with r0 := r0a, r2 := 0, r3 := r3a, stk := rest.flatMap encGate,
                                       s1 := encodeUTLC (utApplyWord curDepth ws (.var 0)) ++ st.s1, s2 := [] }
        have slam := pushConstBits_steps [false, true] st4
        let st5 : MState := { st4 with s1 := [false, true] ++ (encodeUTLC (utApplyWord curDepth ws (.var 0)) ++ st.s1) }
        have hbody := steps_frame [.inc .r10, streamGatesWhile] (steps_append (steps_append (steps_append sp0 spop) sw) slam)
        simp only [List.nil_append, List.append_assoc] at hbody
        have hinc : Steps ⟨[.inc .r10, streamGatesWhile], st5⟩ 1 ⟨[streamGatesWhile], { st5 with r10 := curDepth + 1 }⟩ := by
          refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, st5, st4, st3, st2, st1, h10]
        have hws_le : ws.length ≤ 6 := hwf_head
        have hmul6 : ws.length * (5 * curDepth + 15) ≤ 6 * (5 * M + 15) :=
          Nat.mul_le_mul hws_le (by simp only [List.length_cons] at hM; omega)
        refine ⟨9 + (3 + 1 + tw + 2) + 1, r0a, 1, 0, r3a, by omega, ?_⟩
        have hc := steps_trans (steps_trans (by simpa only [List.append_assoc] using hpre) hbody) hinc
        simpa only [st5, st4, st3, st2, st1, gateRHS, encodeUTLC, List.append_assoc, List.cons_append, List.nil_append] using hc
    rcases hstep1 with ⟨t1, r0a, r1a, r2a, r3a, ht1, s1⟩
    let stNext : MState := { st with r0 := r0a, r1 := r1a, r2 := r2a, r3 := r3a,
                                     r10 := curDepth + 1, stk := rest.flatMap encGate,
                                     s1 := encodeUTLC (gateRHS curDepth g) ++ st.s1, s2 := [] }
    rcases streamGates_loop_steps M rest (curDepth + 1) stNext (by simp only [List.length_cons] at hM; omega) hwf_tail rfl rfl rfl
      with ⟨trest, r0', r1', r2', r3', htrest, sih⟩
    refine ⟨t1 + trest, r0', r1', r2', r3', ?_, ?_⟩
    · have hmul : (rest.length + 1) * (30 * M + 650) = (30 * M + 650) + rest.length * (30 * M + 650) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simp only [List.length_cons]; omega
    · have hadd : curDepth + 1 + rest.length = curDepth + (rest.length + 1) := by omega
      simpa only [stNext, streamGatesBits, List.length_cons, hadd] using steps_trans s1 sih

private theorem incR0_steps :
    ∀ (k v : Nat) (st : MState), st.r0 = v →
      Steps ⟨List.replicate k (.inc .r0), st⟩ k ⟨[], { st with r0 := v + k }⟩
  | 0, v, st, h0 => by
    simp only [List.replicate, Nat.add_zero]
    have hst : { st with r0 := v } = st := by cases st; simp_all
    rw [hst]; exact Steps.refl _
  | k + 1, v, st, h0 => by
    have h1 : Steps ⟨[.inc .r0], st⟩ 1 ⟨[], { st with r0 := v + 1 }⟩ := by
      refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, h0]
    have h2 := incR0_steps k (v + 1) { st with r0 := v + 1 } rfl
    have hc := steps_append h1 h2
    have hrep : List.replicate (k + 1) (Instr.inc RegId.r0) = [Instr.inc RegId.r0] ++ List.replicate k (Instr.inc RegId.r0) := rfl
    have ht : 1 + k = k + 1 := by omega
    have ha : v + 1 + k = v + (k + 1) := by omega
    rw [← hrep, ht, ha] at hc; exact hc

private theorem movR0R9_add_steps (k depth : Nat) (st : MState) (hr9 : st.r9 = depth) :
    Steps ⟨.mov .r0 .r9 :: List.replicate k (.inc .r0), st⟩ (1 + k) ⟨[], { st with r0 := depth + k }⟩ := by
  have h1 : Steps ⟨[.mov .r0 .r9], st⟩ 1 ⟨[], { st with r0 := depth }⟩ := by
    refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, hr9]
  exact steps_append h1 (incR0_steps k depth { st with r0 := depth } rfl)

theorem subStreamReadout_steps (depth total : Nat) (st : MState) (hr9 : st.r9 = depth) (htot : 1 ≤ total) :
    ∃ t ≤ 160 * depth + 1000,
      Steps ⟨subStreamReadout, st⟩ t
        ⟨[], { st with r0 := 0,
                       s1 := encodeUTLC (compileLayerGatesToUTLC depth (total - 1) total []) ++ st.s1 }⟩ := by
  have hlenI : (encodeUTLC utI).length = 5 := by decide
  have hlenS : (encodeUTLC utS).length = 12 := by decide
  -- Segment 1: `depth + 8` copies of `encodeUTLC utI`
  have h1a : Steps ⟨[.mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0], st⟩ 9
      ⟨[], { st with r0 := depth + 8 }⟩ := movR0R9_add_steps 8 depth st hr9
  have h1b := whilePushConstBits_steps (encodeUTLC utI) (depth + 8) { st with r0 := depth + 8 } rfl
  let st1 : MState := { st with r0 := 0, s1 := repeatBits (depth + 8) (encodeUTLC utI) ++ st.s1 }
  -- Segment 2: `depth + 7` copies of `[true, false, false, true]`
  have h2a : Steps ⟨[.mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0], st1⟩ 8
      ⟨[], { st1 with r0 := depth + 7 }⟩ := movR0R9_add_steps 7 depth st1 hr9
  have h2b := whilePushConstBits_steps [true, false, false, true] (depth + 7) { st1 with r0 := depth + 7 } rfl
  let st2 : MState := { st1 with r0 := 0, s1 := repeatBits (depth + 7) [true, false, false, true] ++ st1.s1 }
  -- Segment 3: `[true, false, false, false, false]`
  have h3 := pushConstBits_steps [true, false, false, false, false] st2
  let st3 : MState := { st2 with s1 := [true, false, false, false, false] ++ st2.s1 }
  -- Segment 4: `depth + 6` copies of `encodeUTLC utI`
  have h4a : Steps ⟨[.mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0], st3⟩ 7
      ⟨[], { st3 with r0 := depth + 6 }⟩ := movR0R9_add_steps 6 depth st3 hr9
  have h4b := whilePushConstBits_steps (encodeUTLC utI) (depth + 6) { st3 with r0 := depth + 6 } rfl
  let st4 : MState := { st3 with r0 := 0, s1 := repeatBits (depth + 6) (encodeUTLC utI) ++ st3.s1 }
  -- Segment 5: `encodeUTLC utS`
  have h5 := pushConstBits_steps (encodeUTLC utS) st4
  let st5 : MState := { st4 with s1 := encodeUTLC utS ++ st4.s1 }
  -- Segment 6: `depth + 6` copies of `[true, false, false, true]`
  have h6a : Steps ⟨[.mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0], st5⟩ 7
      ⟨[], { st5 with r0 := depth + 6 }⟩ := movR0R9_add_steps 6 depth st5 hr9
  have h6b := whilePushConstBits_steps [true, false, false, true] (depth + 6) { st5 with r0 := depth + 6 } rfl
  let st6 : MState := { st5 with r0 := 0, s1 := repeatBits (depth + 6) [true, false, false, true] ++ st5.s1 }
  -- Segment 7: `[true, false]`
  have h7 := pushConstBits_steps [true, false] st6
  have hc := steps_append (steps_append (steps_append (steps_append (steps_append (steps_append
    (steps_append (steps_append (steps_append (steps_append h1a h1b) h2a) h2b) h3) h4a) h4b) h5) h6a) h6b) h7
  -- Bitstring equivalence with `encodeUTLC (compileLayerGatesToUTLC depth (total - 1) total [])`
  have hbits : [true, false] ++ st6.s1 =
      encodeUTLC (compileLayerGatesToUTLC depth (total - 1) total []) ++ st.s1 := by
    have hfo : total - 1 - (total - 1) = 0 := by omega
    have ha1 : depth + 7 - 1 = depth + 6 := by omega
    unfold compileLayerGatesToUTLC; dsimp only
    rw [hfo, ha1]
    change [true, false] ++ st6.s1 =
      ([true, false] ++ encodeUTLC (utIterW (depth + 6) utS) ++
        ([true, false] ++ ([false, false] ++ encodeBinNat 0) ++
          encodeUTLC (utIterW (depth + 7) utI))) ++ st.s1
    rw [encodeBinNat_zero, encodeUTLC_utIterW, encodeUTLC_utIterW]
    have h8 : repeatBits (depth + 8) (encodeUTLC utI) = encodeUTLC utI ++ repeatBits (depth + 7) (encodeUTLC utI) := rfl
    simp only [st6, st5, st4, st3, st2, st1, h8, List.append_assoc, List.cons_append, List.nil_append]
  have hst_eq : { st6 with s1 := [true, false] ++ st6.s1 } =
      { st with r0 := 0, s1 := encodeUTLC (compileLayerGatesToUTLC depth (total - 1) total []) ++ st.s1 } := by
    rw [hbits]
  have hprog : subStreamReadout =
      ((((((((([.mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0] ++
        [.whileNz .r0 (.dec .r0 :: pushConstBits (encodeUTLC utI))]) ++
        [.mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0]) ++
        [.whileNz .r0 (.dec .r0 :: pushConstBits [true, false, false, true])]) ++
        pushConstBits [true, false, false, false, false]) ++
        [.mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0]) ++
        [.whileNz .r0 (.dec .r0 :: pushConstBits (encodeUTLC utI))]) ++
        pushConstBits (encodeUTLC utS)) ++
        [.mov .r0 .r9, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0]) ++
        [.whileNz .r0 (.dec .r0 :: pushConstBits [true, false, false, true])]) ++
        pushConstBits [true, false] := by
    unfold subStreamReadout; simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨_, ?_, by rw [hprog, ← hst_eq]; exact hc⟩
  simp only [List.length_cons, List.length_nil, hlenI, hlenS]; omega

private theorem mul8AddR0_steps :
    ∀ (cnt cur : Nat) (st : MState), st.r0 = cur → st.r1 = cnt →
      Steps ⟨[.whileNz .r1 [.dec .r1, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0]], st⟩
            (10 * cnt + 1)
            ⟨[], { st with r0 := cur + 8 * cnt, r1 := 0 }⟩
  | 0, cur, st, h0, h1 => by
    refine steps_one ?_; simp only [step1, MState.getReg, h1, Nat.mul_zero, Nat.add_zero]; cases st; simp_all
  | cnt + 1, cur, st, h0, h1 => by
    have hpre : Steps ⟨[.whileNz .r1 [.dec .r1, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0]], st⟩ 10
        ⟨[.whileNz .r1 [.dec .r1, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0, .inc .r0]],
         { st with r0 := cur + 8, r1 := cnt }⟩ := by
      refine Steps.step (by simp only [step1, MState.getReg, h1]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, h1]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg, h0]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      refine Steps.step (by simp only [step1, MState.getReg, MState.setReg]; rfl) ?_
      exact Steps.refl _
    have hih := mul8AddR0_steps cnt (cur + 8) { st with r0 := cur + 8, r1 := cnt } rfl rfl
    have hc := steps_trans hpre hih
    have ht : 10 + (10 * cnt + 1) = 10 * (cnt + 1) + 1 := by omega
    have ha : cur + 8 + 8 * cnt = cur + 8 * (cnt + 1) := by omega
    rw [ht, ha] at hc; exact hc

private theorem flatMap_encGate_len_le :
    ∀ (gs : List LayerGate),
      (∀ g ∈ gs, match g with | .lWord ws => ws.length ≤ 6 | _ => True) →
      (gs.flatMap encGate).length ≤ 8 * gs.length
  | [], _ => by simp
  | g :: tl, hwf => by
    have hg := hwf g (List.mem_cons_self ..)
    have htl := flatMap_encGate_len_le tl (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    have hglen : (encGate g).length ≤ 8 := by
      cases g with
      | lP0 | lP1 | lN0 | lN1 => decide
      | lWord ws => simp only [encGate, List.length_cons]; omega
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem subEmitUTLCAndBudget_steps (lp : LayeredBoxProg) (st : MState)
    (hout : lp.out = lp.gates.length - 1) (hpos : 1 ≤ lp.gates.length)
    (hwfG : ∀ g ∈ lp.gates, match g with | .lWord ws => ws.length ≤ 6 | _ => True)
    (hr9 : st.r9 = lp.depth) (hr11 : st.r11 = lp.gates.length)
    (hgstk : st.gstk = gstkOf lp.gates) (hstk : st.stk = []) (hs1 : st.s1 = []) (hs2 : st.s2 = []) :
    ∃ t sf, t ≤ 30 * lp.gates.length ^ 2 + 750 * lp.gates.length + 160 * lp.depth + 1100 ∧
      Steps ⟨subEmitUTLCAndBudget, st⟩ t ⟨[], sf⟩ ∧
      sf.s1 = encodeNBInputRaw (compileLayeredToUTLC lp) (8 * lp.gates.length + 3) := by
  unfold subEmitUTLCAndBudget
  let M := lp.gates.length
  -- 1. Compute `8 * M + 3` in `r0` and push `encodeBinNat (8 * M + 3)` onto `s1`
  have s1a : Steps ⟨[.zero .r0, .inc .r0, .inc .r0, .inc .r0, .mov .r1 .r11], st⟩ 5
      ⟨[], { st with r0 := 3, r1 := M }⟩ := by
    have a0 : Steps ⟨[.zero .r0], st⟩ 1 ⟨[], { st with r0 := 0 }⟩ := steps_one rfl
    have a1 := incR0_steps 3 0 { st with r0 := 0 } rfl
    have a2 : Steps ⟨[.mov .r1 .r11], { st with r0 := 3 }⟩ 1 ⟨[], { st with r0 := 3, r1 := M }⟩ := by
      refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, hr11, M]
    exact steps_append (steps_append a0 a1) a2
  have s1b := mul8AddR0_steps M 3 { st with r0 := 3, r1 := M } rfl rfl
  let st1 : MState := { st with r0 := 8 * M + 3, r1 := 0 }
  have h38 : 3 + 8 * M = 8 * M + 3 := by omega
  rw [h38] at s1b
  rcases subPushBinNatR0_steps (8 * M + 3) st1 rfl hs2 with ⟨tb, htb, s1c⟩
  let st2 : MState := { st1 with r0 := 0, s2 := [], s1 := encodeBinNat (8 * M + 3) }
  have hst2_eq : { st1 with r0 := 0, s2 := [], s1 := encodeBinNat (8 * M + 3) ++ st1.s1 } = st2 := by
    simp [st2, st1, hs1]
  rw [hst2_eq] at s1c
  -- 2. Reverse `gstk → stk`
  rcases rev_gstk_to_stk_steps (gstkOf lp.gates) [] st2 hgstk hstk with ⟨r0a, s2⟩
  have hrev_inv : (gstkOf lp.gates).reverseAux [] = lp.gates.flatMap encGate := by
    unfold gstkOf; simp
  have hrev_len : (gstkOf lp.gates).length ≤ 8 * M := by
    unfold gstkOf; rw [List.length_reverse]; exact flatMap_encGate_len_le lp.gates hwfG
  let st3 : MState := { st2 with r0 := r0a, gstk := [], stk := lp.gates.flatMap encGate }
  rw [hrev_inv] at s2
  -- 3. `subStreamGates`
  have s3a : Steps ⟨[.zero .r10], st3⟩ 1 ⟨[], { st3 with r10 := 0 }⟩ := steps_one rfl
  rcases streamGates_loop_steps M lp.gates 0 { st3 with r10 := 0 } (by omega) hwfG rfl rfl rfl
    with ⟨tg, r0b, r1b, r2b, r3b, htg, s3b⟩
  let st4 : MState := { st3 with r0 := r0b, r1 := r1b, r2 := r2b, r3 := r3b,
                                 r10 := M, stk := [],
                                 s1 := streamGatesBits 0 lp.gates (encodeBinNat (8 * M + 3)), s2 := [] }
  have hs3b_eq : { st3 with r0 := r0b, r1 := r1b, r2 := r2b, r3 := r3b,
                            r10 := 0 + M, stk := [],
                            s1 := streamGatesBits 0 lp.gates st3.s1, s2 := [] } = st4 := by
    simp [st4, st3, st2]
  rw [hs3b_eq] at s3b
  -- 4. `subStreamReadout`
  rcases subStreamReadout_steps lp.depth M st4 hr9 hpos with ⟨tr, htr, s4⟩
  let st5 : MState := { st4 with r0 := 0, s1 := encodeUTLC (compileLayerGatesToUTLC lp.depth (M - 1) M []) ++ st4.s1 }
  -- 5. Stream `M` copies of `[true, false, false, true]`
  have s5a : Steps ⟨[.mov .r0 .r11], st5⟩ 1 ⟨[], { st5 with r0 := M }⟩ := by
    refine steps_one ?_; simp only [step1, MState.getReg, MState.setReg, st5, st4, st3, st2, st1, hr11, M]
  have s5b := whilePushConstBits_steps [true, false, false, true] M { st5 with r0 := M } rfl
  let sf : MState := { st5 with r0 := 0, s1 := repeatBits M [true, false, false, true] ++ st5.s1 }
  have hsubG : subStreamGates = [.zero .r10] ++ [streamGatesWhile] := rfl
  have hc1 := steps_append (steps_append s1a s1b) s1c
  have hc2 := steps_append hc1 s2
  have hc3 := steps_append hc2 (steps_append s3a s3b)
  have hc4 := steps_append hc3 s4
  have hc5 := steps_append hc4 (steps_append s5a s5b)
  have hs1_final : sf.s1 = encodeNBInputRaw (compileLayeredToUTLC lp) (8 * M + 3) := by
    rw [encodeNBInputRaw_eq]
    unfold compileLayeredToUTLC
    have henc := encodeUTLC_compileLayerGatesToUTLC lp.depth (M - 1) 0 lp.gates (encodeBinNat (8 * M + 3))
    rw [Nat.zero_add] at henc
    rw [hout, henc]
    simp only [sf, st5, st4, M, List.append_assoc]
  have hM2 : M * (30 * M + 650) = 30 * M ^ 2 + 650 * M := by
    rw [Nat.pow_two, Nat.mul_add]; ac_rfl
  dsimp only [M] at hM2 hrev_len htb htg htr
  refine ⟨5 + (10 * M + 1) + tb + (3 * (gstkOf lp.gates).length + 1) + (1 + tg) + tr + (1 + ((4 + 2) * M + 1)),
          sf, by dsimp only [M]; omega, ?_, hs1_final⟩
  rw [hsubG]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hc5

-- =============================================================================
-- SECTION 3C: MAIN ZERO-HYPOTHESIS CONCRETE BYTECODE COMPILER THEOREMS
-- =============================================================================

private theorem layerStateWF_all_word_len_le {gs : List LayerGate} {deps : List Nat}
    (hwf : LayerStateWF gs deps) :
    ∀ g ∈ gs, match g with | .lWord ws => ws.length ≤ 6 | _ => True := by
  have hgen : ∀ (xs : List LayerGate) (i : Nat),
      (∀ k, k < xs.length → match xs.getD k .lP0 with | .lWord ws => ws.length ≤ 6 | _ => True) →
      ∀ g ∈ xs, match g with | .lWord ws => ws.length ≤ 6 | _ => True := by
    intro xs
    induction xs with
    | nil => intro _ _ _ hg; simp at hg
    | cons x tl ih =>
      intro _ hall g hg
      rcases List.mem_cons.mp hg with rfl | htl
      · exact hall 0 (by simp)
      · exact ih 0 (fun k hk => hall (k + 1) (by simp; omega)) g htl
  apply hgen gs 0
  intro k hk
  have h := hwf.2 k hk
  cases hg : gs.getD k .lP0 with
  | lP0 | lP1 | lN0 | lN1 => trivial
  | lWord ws => rw [hg] at h; exact h.1

private theorem bflwCompileProg_poly_arith (L N qS M dep t0 tA tB tC tD tE tF tG : Nat)
    (hLpos : 1 ≤ L) (hNL : N ≤ L) (hQL : qS + 1 ≤ L)
    (hM : M ≤ 256 * L ^ 3) (hdep : dep ≤ 8 * L)
    (ht0 : t0 ≤ 12 * L + 5)
    (htA : tA ≤ 4000)
    (htB : tB ≤ N * (29 * N + 60) + 10)
    (htC : tC ≤ 3 * (N * (29 * (4 + N) + 65) + 100) + 29 * (2 + N) + 160)
    (htD : tD ≤ N * (N * (29 * (4 + N) + 75) + 80) + 10)
    (htE : tE ≤ qS * (250 * (4 + N + 6 * qS) + 30 * N + 1200) + 18 * L + 4)
    (htF : tF ≤ 90 * (4 + N + 6 * qS + 1) + 170)
    (htG : tG ≤ 30 * M ^ 2 + 750 * M + 160 * dep + 1100) :
    t0 + tA + tB + tC + tD + tE + tF + tG ≤ 4_000_000 * L ^ 6 := by
  have hL2 : L ≤ L ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left L hLpos
  have hL3 : L ^ 2 ≤ L ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hLpos
  have hL6 : L ^ 3 ≤ L ^ 6 := by
    have : L ^ 6 = L ^ 3 * L ^ 3 := by rw [← Nat.pow_add]
    rw [this]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hLpos)
  have h1L : 1 ≤ L ^ 6 := Nat.pow_pos hLpos
  have hB' : tB ≤ 89 * L ^ 2 + 10 := by
    have h1 := Nat.mul_le_mul hNL (show 29 * N + 60 ≤ 89 * L from by omega)
    have h2 : L * (89 * L) = 89 * L ^ 2 := by rw [Nat.pow_two]; ac_rfl
    omega
  have hC' : tC ≤ 660 * L ^ 2 + 520 := by
    have h1 := Nat.mul_le_mul hNL (show 29 * (4 + N) + 65 ≤ 210 * L from by omega)
    have h2 : L * (210 * L) = 210 * L ^ 2 := by rw [Nat.pow_two]; ac_rfl
    omega
  have hD' : tD ≤ 300 * L ^ 3 + 10 := by
    have h1 := Nat.mul_le_mul hNL (show 29 * (4 + N) + 75 ≤ 220 * L from by omega)
    have h2 : L * (220 * L) = 220 * L ^ 2 := by rw [Nat.pow_two]; ac_rfl
    have h3 := Nat.mul_le_mul hNL (show N * (29 * (4 + N) + 75) + 80 ≤ 300 * L ^ 2 from by omega)
    have h4 : L * (300 * L ^ 2) = 300 * L ^ 3 := by
      have : L * (300 * L ^ 2) = 300 * (L ^ 2 * L) := by ac_rfl
      rw [this, ← Nat.pow_succ]
    omega
  have hE' : tE ≤ 4000 * L ^ 2 + 18 * L + 4 := by
    have h1 := Nat.mul_le_mul (show qS ≤ L from by omega)
      (show 250 * (4 + N + 6 * qS) + 30 * N + 1200 ≤ 4000 * L from by omega)
    have h2 : L * (4000 * L) = 4000 * L ^ 2 := by rw [Nat.pow_two]; ac_rfl
    omega
  have hF' : tF ≤ 1200 * L + 170 := by omega
  have hM2 : M ^ 2 ≤ 65536 * L ^ 6 := by
    have h1 : M ^ 2 ≤ (256 * L ^ 3) ^ 2 := Nat.pow_le_pow_left hM 2
    have h2 : (256 * L ^ 3) ^ 2 = 65536 * L ^ 6 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    omega
  omega

private theorem bEmitOneVarLoop_dep (target : Nat) :
    ∀ (ps : List Reg) (k : Nat) (gs : List LayerGate) (u : Reg),
      k ≤ u.dep →
      (∀ t, t < ps.length → (ps.getD t bEmitBase.rId).dep = k + t) →
      (bEmitOneVarLoop target k gs u ps).2.dep = u.dep + ps.length
  | [], _, _, _, _, _ => by simp [bEmitOneVarLoop]
  | p :: tl, k, gs, u, hku, hp => by
    unfold bEmitOneVarLoop; dsimp only
    have hp0 : p.dep = k := by simpa using hp 0 (by simp)
    have hstep_dep : (if k == target then bConj gs u p else bRepeatStep gs u p).2.dep = u.dep + 1 := by
      split
      · have : (bConj gs u p).2.dep = max u.dep p.dep + 1 := by unfold bConj bPairWord; rfl
        omega
      · have : (bRepeatStep gs u p).2.dep = max u.dep p.dep + 1 := by unfold bRepeatStep bPairWord; rfl
        omega
    have htl : ∀ t, t < tl.length → (tl.getD t bEmitBase.rId).dep = (k + 1) + t := fun t ht => by
      have h := hp (t + 1) (by simp; omega); simp only [List.getD_cons_succ] at h; omega
    have hih := bEmitOneVarLoop_dep target tl (k + 1)
      (if k == target then bConj gs u p else bRepeatStep gs u p).1
      (if k == target then bConj gs u p else bRepeatStep gs u p).2 (by omega) htl
    simp only [List.length_cons]; omega

private theorem bEmitAllVarsAux_len_dep (pows : List Reg)
    (hp : ∀ t, t < pows.length → (pows.getD t bEmitBase.rId).dep = t) :
    ∀ (rem i : Nat) (gs : List LayerGate),
      (bEmitAllVarsAux bEmitBase.rGJ pows i rem gs).2.length = rem ∧
      (∀ j, j < rem → ((bEmitAllVarsAux bEmitBase.rGJ pows i rem gs).2.getD j bEmitBase.rId).dep = 4 + pows.length)
  | 0, _, _ => ⟨by simp [bEmitAllVarsAux], fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | rem + 1, i, gs => by
    unfold bEmitAllVarsAux; dsimp only
    have hdGJ : bEmitBase.rGJ.dep = 4 := by decide +kernel
    have h1 := bEmitOneVarLoop_dep i pows 0 gs bEmitBase.rGJ (Nat.zero_le _) (fun t ht => by simpa using hp t ht)
    have hih := bEmitAllVarsAux_len_dep pows hp rem (i + 1) (bEmitOneVarLoop i 0 gs bEmitBase.rGJ pows).1
    refine ⟨by simp [hih.1], fun j hj => ?_⟩
    cases j with
    | zero => simp only [List.getD_cons_zero]; omega
    | succ r => simp only [List.getD_cons_succ]; exact hih.2 r (by omega)

/-- **MAIN SECTION 3 THEOREM (`theorem_bflwCompileProg_exact_poly_steps`)**:
    ZERO `ComputesInPolyTime` hypothesis! The single concrete finite `UnitRAM` bytecode program
    `bflwCompileProg : Prog` compiles EVERY `φ : QBF` in `t ≤ 4_000_000 * (|encodeQBF φ| + 1)^6`
    concrete small-step `UnitRAM` transitions directly into the EXACT binary string
    `encodeNBInput (compileBFLW φ) (nbBudget φ)`! -/
theorem theorem_bflwCompileProg_exact_poly_steps (φ : QBF) :
    ∃ t : Nat, t ≤ 4_000_000 * ((encodeQBF φ).length + 1) ^ 6 ∧
      Transduces bflwCompileProg (encodeQBF φ) t (encodeNBInput (compileBFLW φ) (nbBudget φ)) := by
  let N := countQuants φ
  let base := bEmitBase
  let rPows := bEmitPowersLoop base.gates base.rC0 N
  let rB    := bEmitRepeatLoop rPows.1 base.rB rPows.2
  let rD    := bEmitRepeatLoop rB.1 base.rD rPows.2
  let rT    := bEmitRepeatLoop rD.1 base.rGJ rPows.2
  let rBD   := bComp rT.1 (bInv rB.2) rD.2
  let rVars := bEmitAllVarsAux base.rGJ rPows.2 0 N rBD.1
  let rQ    := bEmitQBF base.rId rD.2 rBD.2 rT.2 rPows.2 rVars.2 0 rVars.1 φ
  let lp    := compileBFLWLayered φ
  have hlp_def : lp = bEmitEpilogue rT.2 base.rGJ base.rH rQ.1 rQ.2 := rfl
  -- Purely syntactic length & depth invariants (zero `DyadBij` context!)
  have hdId : base.rId.dep = 1 := by decide +kernel
  have hdC0 : base.rC0.dep = 0 := by decide +kernel
  have hdB0 : base.rB.dep = 2 := by decide +kernel
  have hdD0 : base.rD.dep = 2 := by decide +kernel
  have hdGJ0 : base.rGJ.dep = 4 := by decide +kernel
  have hpLen_dep : ∀ (n k : Nat) (gs : List LayerGate) (cur : Reg), cur.dep = k →
      (bEmitPowersLoop gs cur n).2.length = n ∧
      (∀ i, i < n → ((bEmitPowersLoop gs cur n).2.getD i base.rId).dep = k + i) := by
    intro n
    induction n with
    | zero => intro _ _ _ _; exact ⟨by simp [bEmitPowersLoop], fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ m ih =>
      intro k gs cur hcur
      unfold bEmitPowersLoop; dsimp only
      have hnxt : (bComp gs cur cur).2.dep = k + 1 := by
        have : (bComp gs cur cur).2.dep = max cur.dep cur.dep + 1 := by unfold bComp bPairWord; rfl
        rw [this, Nat.max_self, hcur]
      have hih := ih (k + 1) (bComp gs cur cur).1 (bComp gs cur cur).2 hnxt
      refine ⟨by simp [hih.1], fun i hi => ?_⟩
      cases i with
      | zero => simp only [List.getD_cons_zero, Nat.add_zero]; exact hcur
      | succ r => simp only [List.getD_cons_succ]; have h := hih.2 r (by omega); omega
  rcases hpLen_dep N 0 base.gates base.rC0 hdC0 with ⟨hpLen0, hpDeps0⟩
  have hpLen : rPows.2.length = N := hpLen0
  have hpDeps : ∀ i, i < N → (rPows.2.getD i base.rId).dep = i := fun i hi => by
    have h := hpDeps0 i hi; change (rPows.2.getD i base.rId).dep = 0 + i at h; omega
  have hpD4 : ∀ t, t < rPows.2.length → (rPows.2.getD t regZero).dep ≤ 4 + t := fun t ht => by
    have hget : rPows.2.getD t regZero = rPows.2.getD t base.rId := by simp [List.getD, ht]
    rw [hget, hpDeps t (by omega)]; omega
  have hrep_dep : ∀ (ps : List Reg) (k : Nat) (gs : List LayerGate) (u : Reg),
      k ≤ u.dep → (∀ t, t < ps.length → (ps.getD t base.rId).dep = k + t) →
      (bEmitRepeatLoop gs u ps).2.dep = u.dep + ps.length := by
    intro ps
    induction ps with
    | nil => intro _ _ _ _ _; simp [bEmitRepeatLoop]
    | cons p tl ih =>
      intro k gs u hku hp
      unfold bEmitRepeatLoop; dsimp only
      have hp0 : p.dep = k := by simpa using hp 0 (by simp)
      have h1 : (bRepeatStep gs u p).2.dep = u.dep + 1 := by
        have : (bRepeatStep gs u p).2.dep = max u.dep p.dep + 1 := by unfold bRepeatStep bPairWord; rfl
        omega
      have htl : ∀ t, t < tl.length → (tl.getD t base.rId).dep = (k + 1) + t := fun t ht => by
        have h := hp (t + 1) (by simp; omega); simp only [List.getD_cons_succ] at h; omega
      have hih := ih (k + 1) (bRepeatStep gs u p).1 (bRepeatStep gs u p).2 (by omega) htl
      simp only [List.length_cons]; omega
  have hBdep : rB.2.dep = 2 + N := by
    have h := hrep_dep rPows.2 0 rPows.1 base.rB (Nat.zero_le _) (fun t ht => by simpa using hpDeps t (by omega))
    change rB.2.dep = base.rB.dep + rPows.2.length at h; omega
  have hDdep : rD.2.dep = 2 + N := by
    have h := hrep_dep rPows.2 0 rB.1 base.rD (Nat.zero_le _) (fun t ht => by simpa using hpDeps t (by omega))
    change rD.2.dep = base.rD.dep + rPows.2.length at h; omega
  have hTdep : rT.2.dep = 4 + N := by
    have h := hrep_dep rPows.2 0 rD.1 base.rGJ (Nat.zero_le _) (fun t ht => by simpa using hpDeps t (by omega))
    change rT.2.dep = base.rGJ.dep + rPows.2.length at h; omega
  have hBDdep : rBD.2.dep = 3 + N := by
    have : rBD.2.dep = max (bInv rB.2).dep rD.2.dep + 1 := by unfold rBD bComp bPairWord; rfl
    rw [this]; dsimp only [bInv]; rw [hBdep, hDdep, Nat.max_self]; omega
  rcases bEmitAllVarsAux_len_dep rPows.2 (fun t ht => hpDeps t (by omega)) N 0 rBD.1 with ⟨hvLen0, hvDeps0⟩
  have hvLen : rVars.2.length = N := hvLen0
  have hvDeps : ∀ i, i < N → (rVars.2.getD i base.rId).dep = 4 + N := fun i hi => by
    have h := hvDeps0 i hi; change (rVars.2.getD i base.rId).dep = 4 + rPows.2.length at h; omega
  -- Phase 0: `subCountQuants`
  rcases subCountQuants_steps φ with ⟨t0, r1_0, ht0, s0⟩
  let st0 : MState := { initState (encodeQBF φ) with r1 := r1_0, r10 := N }
  -- Phase A: `subEmitBase`
  rcases subEmitBase_steps st0 rfl rfl with ⟨tA, r0_A, htA, sA⟩
  let stA : MState := { st0 with r0 := r0_A, r11 := base.gates.length, gstk := gstkOf base.gates, mem := baseMemInit }
  -- Phase B: `subEmitPowers`
  rcases subEmitPowers_steps N stA rfl rfl rfl rfl with ⟨tB, r0_B, r1_B, r2_B, r3_B, r4_B, r5_B, r6_B, r7_B, r8_B, htB, sB⟩
  let stB : MState := { stA with r0 := r0_B, r1 := r1_B, r2 := r2_B, r3 := r3_B, r4 := r4_B,
                                 r5 := r5_B, r6 := r6_B, r7 := r7_B, r8 := r8_B, r9 := 0,
                                 r11 := rPows.1.length, gstk := gstkOf rPows.1, mem := baseMemInit ++ flatRegs rPows.2 }
  -- Phase C: `subEmitRepeatsAndBD`
  rcases subEmitRepeatsAndBD_steps N stB rfl rfl rfl rfl
    with ⟨tC, memC, r0_C, r1_C, r2_C, r3_C, r4_C, r5_C, r6_C, r7_C, r8_C, htC, hmemC, sC⟩
  let stC : MState := { stB with r0 := r0_C, r1 := r1_C, r2 := r2_C, r3 := r3_C, r4 := r4_C,
                                 r5 := r5_C, r6 := r6_C, r7 := r7_C, r8 := r8_C, r9 := 0,
                                 r11 := rBD.1.length, gstk := gstkOf rBD.1, mem := memC }
  -- Phase D: `subEmitAllVars`
  rcases subEmitAllVars_steps N rBD.1 rB.2 rD.2 rT.2 rBD.2 rPows.2 stC hpLen hpD4 rfl rfl rfl rfl hmemC
    with ⟨tD, r0_D, r1_D, r2_D, r3_D, r4_D, r5_D, r6_D, r7_D, r8_D, htD, hmemD, sD⟩
  let stD : MState := { stC with r0 := r0_D, r1 := r1_D, r2 := r2_D, r3 := r3_D, r4 := r4_D,
                                 r5 := r5_D, r6 := r6_D, r7 := r7_D, r8 := r8_D, r9 := 0,
                                 r11 := rVars.1.length, gstk := gstkOf rVars.1, stk := [], mem := memC ++ flatRegs rVars.2 }
  -- Phase E: `subEmitQBF`
  rcases subEmitQBF_steps φ rB.2 rD.2 rT.2 rBD.2 rPows.2 rVars.2 N rVars.1 stD rfl hpLen hvLen
    hDdep hBDdep hTdep hpDeps hvDeps rfl rfl rfl rfl rfl hmemD
    with ⟨tE, r3_E, r4_E, r5_E, r6_E, r7_E, r8_E, htE, sE⟩
  let stE : MState := { stD with r0 := rQ.2.pos, r1 := rQ.2.neg, r2 := rQ.2.dep,
                                 r3 := r3_E, r4 := r4_E, r5 := r5_E, r6 := r6_E, r7 := r7_E, r8 := r8_E,
                                 r9 := 0, r11 := rQ.1.length, gstk := gstkOf rQ.1, s0 := [], stk := [] }
  -- Phase F: `subEmitEpilogue`
  rcases subEmitEpilogue_steps rQ.1 rB.2 rD.2 rT.2 rBD.2 rQ.2 stE rfl rfl rfl rfl rfl rfl hmemD
    with ⟨tF, r0_F, r1_F, r2_F, r3_F, r4_F, r5_F, r6_F, r7_F, r8_F, htF, houtLp, sF⟩
  let stF : MState := { stE with r0 := r0_F, r1 := r1_F, r2 := r2_F, r3 := r3_F, r4 := r4_F,
                                 r5 := r5_F, r6 := r6_F, r7 := r7_F, r8 := r8_F,
                                 r9 := lp.depth, r11 := lp.gates.length, gstk := gstkOf lp.gates, stk := [] }
  -- Phase G: `subEmitUTLCAndBudget`
  rcases theorem_compileBFLWLayered_exact φ with ⟨depsLp, _, hwfLp, houtLt, hMbound, hdepBound, _⟩
  have hwfG := layerStateWF_all_word_len_le hwfLp
  have hposLp : 1 ≤ lp.gates.length := by have : lp.out < lp.gates.length := houtLt; omega
  rcases subEmitUTLCAndBudget_steps lp stF houtLp hposLp hwfG rfl rfl rfl rfl rfl rfl
    with ⟨tG, sf, htG, sG, hsfOut⟩
  -- Combine all 8 phases
  have hc := steps_append (steps_append (steps_append (steps_append (steps_append (steps_append (steps_append s0 sA) sB) sC) sD) sE) sF) sG
  have hQdep := bEmitQBF_dep_le base.rId rD.2 rBD.2 rT.2 rPows.2 rVars.2 N hpLen hvLen hdId hDdep hBDdep hTdep hpDeps hvDeps φ 0 rVars.1 (by omega)
  have hLpos : 1 ≤ (encodeQBF φ).length + 1 := by omega
  have hqS_le : qbfSize φ ≤ (encodeQBF φ).length := qbfSize_le_encodeQBF_len φ
  have hN_le : N ≤ (encodeQBF φ).length + 1 := Nat.le_trans (countQuants_le_qbfSize φ) (by omega)
  have hM_L : lp.gates.length ≤ 256 * ((encodeQBF φ).length + 1) ^ 3 :=
    Nat.le_trans hMbound (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega) 3))
  have hdep_L : lp.depth ≤ 8 * ((encodeQBF φ).length + 1) :=
    Nat.le_trans hdepBound (by omega)
  have htot := bflwCompileProg_poly_arith ((encodeQBF φ).length + 1) N (qbfSize φ) lp.gates.length lp.depth
    t0 tA tB tC tD tE tF tG hLpos hN_le (by omega) hM_L hdep_L (by omega) htA htB htC htD
    (by omega) (by change rQ.2.dep ≤ 4 + N + 6 * qbfSize φ at hQdep; omega) htG
  refine ⟨t0 + tA + tB + tC + tD + tE + tF + tG, htot, sf, ?_, ?_⟩
  · simpa only [bflwCompileProg, initConfig, List.append_assoc] using hc
  · exact hsfOut

/-- Concrete `ComputesInPolyTime` closure on `QBF` inputs (replacing `71D1`'s ONE remaining hypothesis!). -/
theorem theorem_compileBFLW_in_P_Op :
    ∃ (p : Prog) (C d : Nat),
      ∀ φ : QBF, ∃ t : Nat,
        t ≤ C * ((encodeQBF φ).length + 1) ^ d ∧
        Transduces p (encodeQBF φ) t (encodeNBInput (compileBFLW φ) (nbBudget φ)) :=
  ⟨bflwCompileProg, 4_000_000, 6, theorem_bflwCompileProg_exact_poly_steps⟩

-- =============================================================================
-- SECTION 4: 100% ZERO-HYPOTHESIS END-TO-END OPERATIONAL CONTRAPOSITIVE
-- =============================================================================

private theorem end_to_end_poly_bound (L C_nb d_nb t1 t2 t : Nat) (hL : 1 ≤ L)
    (ht1 : t1 ≤ 4_000_000 * L ^ 6)
    (ht2 : t2 ≤ C_nb * (4_000_002 * L ^ 6) ^ d_nb)
    (ht  : t ≤ 7 * t1 + 4 * L + 19 + t2) :
    t ≤ (28_000_023 + C_nb * 4_000_002 ^ d_nb) * L ^ (6 * d_nb + 6) := by
  have h1L : 1 ≤ L ^ 6 := Nat.pow_pos hL
  have hLL6 : L ≤ L ^ 6 := by
    have : L ^ 6 = L * L ^ 5 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [this]; exact Nat.le_mul_of_pos_right L (Nat.pow_pos hL)
  have hL6_le : L ^ 6 ≤ L ^ (6 * d_nb + 6) := Nat.pow_le_pow_right hL (by omega)
  have hL6d_le : L ^ (6 * d_nb) ≤ L ^ (6 * d_nb + 6) := Nat.pow_le_pow_right hL (by omega)
  have hpart1 : 7 * t1 + 4 * L + 19 ≤ 28_000_023 * L ^ (6 * d_nb + 6) := by
    have h1 : 7 * t1 + 4 * L + 19 ≤ 28_000_023 * L ^ 6 := by omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 28_000_023 hL6_le)
  have hpart2 : t2 ≤ (C_nb * 4_000_002 ^ d_nb) * L ^ (6 * d_nb + 6) := by
    have hpow : (4_000_002 * L ^ 6) ^ d_nb = 4_000_002 ^ d_nb * L ^ (6 * d_nb) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    rw [hpow] at ht2
    have hmul : C_nb * (4_000_002 ^ d_nb * L ^ (6 * d_nb)) = (C_nb * 4_000_002 ^ d_nb) * L ^ (6 * d_nb) := by ac_rfl
    rw [hmul] at ht2
    exact Nat.le_trans ht2 (Nat.mul_le_mul_left _ hL6d_le)
  rw [Nat.add_mul]
  omega

/-- **THE 100% ZERO-HYPOTHESIS END-TO-END OPERATIONAL CONTRAPOSITIVE (`theorem_end_to_end_NB_DetPolyRAM_Op_implies_TQBF_in_P_Op`)**:
    NO side `ComputesInPolyTime` compiler hypothesis!
    Composes `seqProg bflwCompileProg p_nb` inside the EXACT SAME fixed 20-instruction unit-cost
    operational machine `UnitRAM` to prove:
      `NB_DetPolyRAM_Op → TQBF_in_P_Op`. -/
theorem theorem_end_to_end_NB_DetPolyRAM_Op_implies_TQBF_in_P_Op :
    NB_DetPolyRAM_Op → TQBF_in_P_Op := by
  rintro ⟨p_nb, C_nb, d_nb, h_nb⟩
  refine ⟨seqProg bflwCompileProg p_nb, 28_000_023 + C_nb * 4_000_002 ^ d_nb, 6 * d_nb + 6, ?_⟩
  intro φ
  -- 1. Pure semantic `NB` readout for `compileBFLW φ` (ZERO `time` field!)
  rcases theorem_bflw_nb_semantic_readout φ with ⟨hhalts, _, _, hread⟩
  -- 2. Concrete operational bytecode execution of `bflwCompileProg` on `encodeQBF φ`
  rcases theorem_bflwCompileProg_exact_poly_steps φ with ⟨t1, ht1, htrans⟩
  rcases htrans with ⟨sf1, hrun1, hs1_eq⟩
  -- 3. Unit-cost guard bounds `|encodeNBInput (compileBFLW φ) (nbBudget φ)|` polynomially!
  have hguards := theorem_unit_cost_guards hrun1
  dsimp only [initConfig] at hguards
  have hmid_len : (encodeNBInput (compileBFLW φ) (nbBudget φ)).length ≤ (encodeQBF φ).length + t1 := by
    have h1 : sf1.s1.length ≤ sf1.totalBits := by unfold MState.totalBits; omega
    rw [hs1_eq] at h1; omega
  let L := (encodeQBF φ).length + 1
  change t1 ≤ 4_000_000 * L ^ 6 at ht1
  have hL : 1 ≤ L := by omega
  have hLL6 : L ≤ L ^ 6 := by
    have : L ^ 6 = L * L ^ 5 := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [this]; exact Nat.le_mul_of_pos_right L (Nat.pow_pos hL)
  have h1L6 : 1 ≤ L ^ 6 := Nat.pow_pos hL
  have hmid_poly : (encodeNBInput (compileBFLW φ) (nbBudget φ)).length + 1 ≤ 4_000_002 * L ^ 6 := by
    have : (encodeQBF φ).length ≤ L := by omega
    omega
  -- 4. Run the hypothesized polynomial-time `NB` decider `p_nb` on the exact compiler output
  rcases h_nb (compileBFLW φ) (nbBudget φ) (runLayeredOpNet .nb (compileBFLWLayered φ)).2 hhalts
    with ⟨t2, ht2, hdec2⟩
  rw [hread] at hdec2
  have ht2_poly : t2 ≤ C_nb * (4_000_002 * L ^ 6) ^ d_nb :=
    Nat.le_trans ht2 (Nat.mul_le_mul_left C_nb (Nat.pow_le_pow_left hmid_poly d_nb))
  -- 5. Compose inside `UnitRAM` via `theorem_seqProg_halts`!
  rcases theorem_seqProg_halts ⟨sf1, hrun1, hs1_eq⟩ hdec2 with ⟨t, ht, hseq⟩
  exact ⟨t, end_to_end_poly_bound L C_nb d_nb t1 t2 t hL ht1 ht2_poly (by omega), hseq⟩

/-- **ZERO-HYPOTHESIS CONDITIONAL REFUTATION (`theorem_end_to_end_P_ne_PSPACE_refutes_NB_DetPolyRAM_Op`)**:
    Under operational `P ≠ PSPACE` (`¬ TQBF_in_P_Op`), NO deterministic polynomial-time `UnitRAM`
    machine can decide `NB`-mode test-wire readout (`¬ NB_DetPolyRAM_Op`). -/
theorem theorem_end_to_end_P_ne_PSPACE_refutes_NB_DetPolyRAM_Op :
    ¬ TQBF_in_P_Op → ¬ NB_DetPolyRAM_Op :=
  fun hP hNB => hP (theorem_end_to_end_NB_DetPolyRAM_Op_implies_TQBF_in_P_Op hNB)

-- =============================================================================
-- SECTION 5: TEN PURE-KERNEL `by decide +kernel` (`∅`-POSTULATE) WITNESSES &
--            GRAND MASTER CAPSTONE (`track71k1_zero_hypothesis_end_to_end_master`)
-- =============================================================================

/-- Short-circuiting exponential-fuel small-step executor for fast pure-kernel verification. -/
def runPow2Fast : Nat → Config → Config × Nat
  | 0, c => match step1 c with | some c' => (c', 1) | none => (c, 0)
  | e + 1, c =>
    let (c1, n1) := runPow2Fast e c
    if c1.code.isEmpty then (c1, n1)
    else
      let (c2, n2) := runPow2Fast e c1
      (c2, n1 + n2)

theorem runPow2Fast_sound (e : Nat) :
    ∀ (c : Config), Steps c (runPow2Fast e c).2 (runPow2Fast e c).1 := by
  induction e with
  | zero =>
    intro c; unfold runPow2Fast
    cases h : step1 c with
    | none => exact Steps.refl c
    | some c' => exact Steps.step h (Steps.refl c')
  | succ k ih =>
    intro c; unfold runPow2Fast
    let r1 := runPow2Fast k c
    change Steps c (if r1.1.code.isEmpty then (r1.1, r1.2) else let (c2, n2) := runPow2Fast k r1.1; (c2, r1.2 + n2)).2
      (if r1.1.code.isEmpty then (r1.1, r1.2) else let (c2, n2) := runPow2Fast k r1.1; (c2, r1.2 + n2)).1
    cases h1 : r1.1.code.isEmpty with
    | true => simp only [ite_true]; exact ih c
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact steps_trans (ih c) (ih r1.1)

-- Concrete 1-variable and 2-variable QBF benchmark formulas
def qbfImp (a b : QBF) : QBF := .not (.and a (.not b))
def qbfIff (a b : QBF) : QBF := .and (qbfImp a b) (qbfImp b a)

def qbf_ex_x        : QBF := .existsQ (.var 0)
def qbf_all_x       : QBF := .forallQ (.var 0)
def qbf_ex_not_x    : QBF := .existsQ (.not (.var 0))
def qbf_all_x_or_nx : QBF := .forallQ (.or (.var 0) (.not (.var 0)))
def qbf_ex_all_imp  : QBF := .existsQ (.forallQ (qbfImp (.var 1) (.var 0)))
def qbf_all_ex_iff  : QBF := .forallQ (.existsQ (qbfIff (.var 1) (.var 0)))

/-- Pure computable verifier: executes concrete bytecode `bflwCompileProg` on `encodeQBF φ`,
    checks exact step count, halting, bit-for-bit match against
    `encodeNBInputRaw (compileLayeredToUTLC (compileBFLWLayered φ)) (nbBudget φ)`,
    closedness of the compiled UTLC term, and exact `evalQBF` truth value. -/
def checkCompileExecFast (e : Nat) (φ : QBF) (expectedSteps : Nat) (expectedVal : Bool) : Bool :=
  let res := runPow2Fast e (initConfig bflwCompileProg (encodeQBF φ))
  let lp := compileBFLWLayered φ
  let t := compileLayeredToUTLC lp
  let expectedOut := encodeNBInputRaw t (nbBudget φ)
  res.1.code.isEmpty && (res.2 == expectedSteps) &&
  (res.1.st.s1 == expectedOut) && t.isClosed && (evalQBF φ == expectedVal)

set_option maxHeartbeats 600000 in
/-- Witness 1 (`∅` postulates): Live kernel execution of `bflwCompileProg` on `∃x. x`
    (19,227 small steps, 154 gates, depth 12, `nbBudget = 1235`, 5,121 output bits). -/
theorem witness_01_bflwCompileProg_exec_ex_x :
    checkCompileExecFast 15 qbf_ex_x 19227 true = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
/-- Witness 2 (`∅` postulates): Live kernel execution of `bflwCompileProg` on `∀x. x`
    (16,159 small steps, 122 gates, depth 10, `nbBudget = 979`, 4,381 output bits). -/
theorem witness_02_bflwCompileProg_exec_all_x :
    checkCompileExecFast 15 qbf_all_x 16159 false = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
/-- Witness 3 (`∅` postulates): Live kernel execution of `bflwCompileProg` on `∃x. ¬x`
    (21,044 small steps, 174 gates, depth 13, `nbBudget = 1395`, 5,553 output bits). -/
theorem witness_03_bflwCompileProg_exec_ex_not_x :
    checkCompileExecFast 15 qbf_ex_not_x 21044 true = true := by
  decide +kernel

set_option maxHeartbeats 800000 in
/-- Witness 4 (`∅` postulates): Live kernel execution of `bflwCompileProg` on `∀x. x ∨ ¬x`
    (25,534 small steps, 220 gates, depth 15, `nbBudget = 1763`, 6,611 output bits). -/
theorem witness_04_bflwCompileProg_exec_all_x_or_nx :
    checkCompileExecFast 15 qbf_all_x_or_nx 25534 true = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
/-- Witness 5 (`∅` postulates): Live kernel execution of `bflwCompileProg` on 2-var `∃x. ∀y. x → y`
    (44,416 small steps, 418 gates, depth 20, `nbBudget = 3347`, 11,211 output bits). -/
theorem witness_05_bflwCompileProg_exec_ex_all_imp :
    checkCompileExecFast 16 qbf_ex_all_imp 44416 true = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- Witness 6 (`∅` postulates): Live kernel execution of `bflwCompileProg` on 2-var `∀x. ∃y. x ↔ y`
    (54,220 small steps, 514 gates, depth 22, `nbBudget = 4115`, 13,509 output bits). -/
theorem witness_06_bflwCompileProg_exec_all_ex_iff :
    checkCompileExecFast 16 qbf_all_ex_iff 54220 true = true := by
  decide +kernel

/-- Witness 7 (`∅` postulates): Exact `NB` readout `7/8 ≤ 1` vs `9/8 > 1` matching `evalQBF`. -/
def checkNBReadoutWitness : Bool :=
  let fTrue  := DyadBij.composeList [DyadBij.hRead.inv, DyadBij.id, DyadBij.id, DyadBij.GJ.inv, DyadBij.hRead]
  let fFalse := DyadBij.composeList [DyadBij.hRead.inv, DyadBij.GJ, DyadBij.hRead]
  let vT := (DyadBij.readoutTestWire .nb 0 (DyadBij.dOpIter 5 fTrue)).fwd Dyad.one
  let vF := (DyadBij.readoutTestWire .nb 0 (DyadBij.dOpIter 5 fFalse)).fwd Dyad.one
  (Dyad.cmp vT Dyad.sevenEighths == .eq) &&
  (Dyad.cmp vF Dyad.nineEighths == .eq) &&
  (Dyad.leb vT Dyad.one == evalQBF qbf_ex_x) &&
  (Dyad.leb vF Dyad.one == evalQBF qbf_all_x)

theorem witness_07_nb_readout_7_8_vs_9_8 : checkNBReadoutWitness = true := by
  decide +kernel

/-- Witness 8 (`∅` postulates): Exact encode/decode roundtrips for all 6 QBFs and compiled `NB` input. -/
def checkEncodeDecodeWitness : Bool :=
  let qs := [qbf_ex_x, qbf_all_x, qbf_ex_not_x, qbf_all_x_or_nx, qbf_ex_all_imp, qbf_all_ex_iff]
  let qOk := qs.all (fun φ => decodeQBF (encodeQBF φ) == some (φ, []))
  let t2 := compileLayeredToUTLC (compileBFLWLayered qbf_all_x)
  let u2 := nbBudget qbf_all_x
  let nbOk := decodeNBInput (encodeNBInputRaw t2 u2) == some (t2, u2, [])
  qOk && nbOk

theorem witness_08_encode_decode_roundtrips : checkEncodeDecodeWitness = true := by
  decide +kernel

/-- Witness 9 (`∅` postulates): Live kernel execution of `seqProg` in-model sequential composition. -/
def checkSeqProgWitness : Bool :=
  let p1 : Prog := [.ifBit .s0 [] [.pushBit .s1 true, .pushBit .s1 false] [.pushBit .s1 false, .pushBit .s1 true]]
  let p2 : Prog := [.ifBit .s0 [.pushBit .s1 false] [.pushBit .s1 false] [.pushBit .s1 true]]
  let res1 := runPow2Fast 6 (initConfig (seqProg p1 p2) [true])
  let res0 := runPow2Fast 6 (initConfig (seqProg p1 p2) [false])
  res1.1.code.isEmpty && (readBoolOut res1.1.st == true) &&
  res0.1.code.isEmpty && (readBoolOut res0.1.st == false)

theorem witness_09_seqProg_live_composition : checkSeqProgWitness = true := by
  decide +kernel

/-- Witness 10 (`∅` postulates): Prefix blindness (`padNot2`), `70K1` `bfBridge` erasure on `GJ`,
    and `BF`-mode zero-`COMM` erased trace verification on `compileBFLWLayered qbf_all_x`. -/
def checkPrefixAndBFErasureWitness : Bool :=
  let eT := encodeQBF (padNot2 2 qbfTrueWitness)
  let eF := encodeQBF (padNot2 2 qbfFalseWitness)
  let prefOk := (eT.take 12 == eF.take 12) && (evalQBF (padNot2 2 qbfTrueWitness) == true) &&
                (evalQBF (padNot2 2 qbfFalseWitness) == false)
  let lhs := DyadBij.conj DyadBij.GJ (DyadBij.betaFreeBridge DyadBij.c0)
  let rhs := DyadBij.dOp DyadBij.GJ
  let pts : List Dyad := [Dyad.halfOne, Dyad.nine32, Dyad.one, ⟨3, 1⟩]
  let bf70k1Ok := pts.all (fun x => Dyad.cmp (lhs.fwd x) (rhs.fwd x) == .eq)
  let lp := compileBFLWLayered qbf_all_x
  let erased := runLayeredOpNetErased lp
  let bfTraceOk := (countComms erased.trace == 0) && (extractPNTrace erased.trace == List.replicate lp.gates.length Ordering.eq)
  prefOk && bf70k1Ok && bfTraceOk

theorem witness_10_prefix_blindness_and_70k1_bf_erasure : checkPrefixAndBFErasureWitness = true := by
  decide +kernel

private theorem transduces_of_checkCompileExecFast (e steps : Nat) (φ : QBF) (expectedVal : Bool)
    (h : checkCompileExecFast e φ steps expectedVal = true) :
    Transduces bflwCompileProg (encodeQBF φ) steps (encodeNBInput (compileBFLW φ) (nbBudget φ)) ∧
    (compileBFLW φ).term.isClosed = true ∧ evalQBF φ = expectedVal := by
  unfold checkCompileExecFast at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hcode, hsteps⟩, hs1⟩, hcl⟩, hev⟩
  have hs := runPow2Fast_sound e (initConfig bflwCompileProg (encodeQBF φ))
  rw [hsteps] at hs
  refine ⟨⟨(runPow2Fast e (initConfig bflwCompileProg (encodeQBF φ))).1.st, ?_, hs1⟩, hcl, hev⟩
  cases hcf : (runPow2Fast e (initConfig bflwCompileProg (encodeQBF φ))).1 with
  | mk cd st =>
    rw [hcf] at hcode hs; dsimp only at hcode ⊢
    cases cd with
    | nil => exact hs
    | cons _ _ => exact Bool.noConfusion hcode

/-- Exact concrete `Transduces` + closedness bridge for all 6 live kernel-executed QBF formulas. -/
theorem theorem_kernel_exec_bridge_all_six :
    (Transduces bflwCompileProg (encodeQBF qbf_ex_x)        19227 (encodeNBInput (compileBFLW qbf_ex_x)        (nbBudget qbf_ex_x))        ∧ (compileBFLW qbf_ex_x).term.isClosed = true        ∧ evalQBF qbf_ex_x = true) ∧
    (Transduces bflwCompileProg (encodeQBF qbf_all_x)       16159 (encodeNBInput (compileBFLW qbf_all_x)       (nbBudget qbf_all_x))       ∧ (compileBFLW qbf_all_x).term.isClosed = true       ∧ evalQBF qbf_all_x = false) ∧
    (Transduces bflwCompileProg (encodeQBF qbf_ex_not_x)    21044 (encodeNBInput (compileBFLW qbf_ex_not_x)    (nbBudget qbf_ex_not_x))    ∧ (compileBFLW qbf_ex_not_x).term.isClosed = true    ∧ evalQBF qbf_ex_not_x = true) ∧
    (Transduces bflwCompileProg (encodeQBF qbf_all_x_or_nx) 25534 (encodeNBInput (compileBFLW qbf_all_x_or_nx) (nbBudget qbf_all_x_or_nx)) ∧ (compileBFLW qbf_all_x_or_nx).term.isClosed = true ∧ evalQBF qbf_all_x_or_nx = true) ∧
    (Transduces bflwCompileProg (encodeQBF qbf_ex_all_imp)  44416 (encodeNBInput (compileBFLW qbf_ex_all_imp)  (nbBudget qbf_ex_all_imp))  ∧ (compileBFLW qbf_ex_all_imp).term.isClosed = true  ∧ evalQBF qbf_ex_all_imp = true) ∧
    (Transduces bflwCompileProg (encodeQBF qbf_all_ex_iff)  54220 (encodeNBInput (compileBFLW qbf_all_ex_iff)  (nbBudget qbf_all_ex_iff))  ∧ (compileBFLW qbf_all_ex_iff).term.isClosed = true  ∧ evalQBF qbf_all_ex_iff = true) :=
  ⟨transduces_of_checkCompileExecFast 15 19227 qbf_ex_x true witness_01_bflwCompileProg_exec_ex_x,
   transduces_of_checkCompileExecFast 15 16159 qbf_all_x false witness_02_bflwCompileProg_exec_all_x,
   transduces_of_checkCompileExecFast 15 21044 qbf_ex_not_x true witness_03_bflwCompileProg_exec_ex_not_x,
   transduces_of_checkCompileExecFast 15 25534 qbf_all_x_or_nx true witness_04_bflwCompileProg_exec_all_x_or_nx,
   transduces_of_checkCompileExecFast 16 44416 qbf_ex_all_imp true witness_05_bflwCompileProg_exec_ex_all_imp,
   transduces_of_checkCompileExecFast 16 54220 qbf_all_ex_iff true witness_06_bflwCompileProg_exec_all_ex_iff⟩

/-- **GRAND MASTER CAPSTONE (`track71k1_zero_hypothesis_end_to_end_master`)**:
    Complete zero-hypothesis closure of Track `71D1`'s remaining `ComputesInPolyTime` side condition:
    1. Bijective binary encodings (`decodeQBF_encode`, `decodeNBInput_encode`),
    2. PR-#10-bulletproof anti-vacuity lower bounds (`theorem_no_zero_step_tqbf`, `theorem_no_constant_step_tqbf`),
    3. Pure semantic `NB` `7/8` vs `9/8` readout (`theorem_bflw_nb_semantic_readout`, ZERO `time` field),
    4. Exact `BF` mode erasure & `70K1` `bfBridge` erasure on `compileBFLW φ` (`theorem_bflw_bf_mode_erasure`),
    5. Concrete finite `UnitRAM` bytecode `bflwCompileProg` lowering `compileBFLW` in `≤ 4_000_000 * (|encodeQBF φ| + 1)^6`
       small steps (`theorem_bflwCompileProg_exact_poly_steps`),
    6. 100% zero-hypothesis end-to-end operational contrapositive and conditional refutation
       (`NB_DetPolyRAM_Op → TQBF_in_P_Op` and `¬ TQBF_in_P_Op → ¬ NB_DetPolyRAM_Op`),
    7. All 10 pure-kernel (`∅`-postulate) live execution & algebraic witnesses. -/
theorem track71k1_zero_hypothesis_end_to_end_master :
    (∀ φ : QBF, decodeQBF (encodeQBF φ) = some (φ, [])) ∧
    (∀ (T : ClosedTerm) (u : Nat), decodeNBInput (encodeNBInput T u) = some (T.term, u, [])) ∧
    (¬ ∃ p : Prog, ∀ φ : QBF, HaltsWithBool p (encodeQBF φ) 0 (evalQBF φ)) ∧
    (¬ ∃ (p : Prog) (K : Nat), ∀ φ : QBF, ∃ t ≤ K, HaltsWithBool p (encodeQBF φ) t (evalQBF φ)) ∧
    (∀ φ : QBF,
      let w := (runLayeredOpNet .nb (compileBFLWLayered φ)).2
      NBHaltsWithTestWire (compileBFLW φ) (nbBudget φ) w ∧
      (evalQBF φ = true → Dyad.Eqv (w.fwd Dyad.one) Dyad.sevenEighths) ∧
      (evalQBF φ = false → Dyad.Eqv (w.fwd Dyad.one) Dyad.nineEighths) ∧
      Dyad.leb (w.fwd Dyad.one) Dyad.one = evalQBF φ) ∧
    (∀ φ : QBF,
      let lp := compileBFLWLayered φ
      let resBF := (runLayeredOpNet .bf lp).1
      countComms resBF.trace = 0 ∧
      eraseFixesGeOneBoxes resBF = runLayeredOpNetErased lp ∧
      resBF.trace = (runLayeredOpNetErased lp).trace) ∧
    (∀ φ : QBF, ∃ t : Nat, t ≤ 4_000_000 * ((encodeQBF φ).length + 1) ^ 6 ∧
      Transduces bflwCompileProg (encodeQBF φ) t (encodeNBInput (compileBFLW φ) (nbBudget φ))) ∧
    (NB_DetPolyRAM_Op → TQBF_in_P_Op) ∧
    (¬ TQBF_in_P_Op → ¬ NB_DetPolyRAM_Op) ∧
    ((Transduces bflwCompileProg (encodeQBF qbf_ex_x)        19227 (encodeNBInput (compileBFLW qbf_ex_x)        (nbBudget qbf_ex_x))        ∧ (compileBFLW qbf_ex_x).term.isClosed = true        ∧ evalQBF qbf_ex_x = true) ∧
     (Transduces bflwCompileProg (encodeQBF qbf_all_x)       16159 (encodeNBInput (compileBFLW qbf_all_x)       (nbBudget qbf_all_x))       ∧ (compileBFLW qbf_all_x).term.isClosed = true       ∧ evalQBF qbf_all_x = false) ∧
     (Transduces bflwCompileProg (encodeQBF qbf_ex_not_x)    21044 (encodeNBInput (compileBFLW qbf_ex_not_x)    (nbBudget qbf_ex_not_x))    ∧ (compileBFLW qbf_ex_not_x).term.isClosed = true    ∧ evalQBF qbf_ex_not_x = true) ∧
     (Transduces bflwCompileProg (encodeQBF qbf_all_x_or_nx) 25534 (encodeNBInput (compileBFLW qbf_all_x_or_nx) (nbBudget qbf_all_x_or_nx)) ∧ (compileBFLW qbf_all_x_or_nx).term.isClosed = true ∧ evalQBF qbf_all_x_or_nx = true) ∧
     (Transduces bflwCompileProg (encodeQBF qbf_ex_all_imp)  44416 (encodeNBInput (compileBFLW qbf_ex_all_imp)  (nbBudget qbf_ex_all_imp))  ∧ (compileBFLW qbf_ex_all_imp).term.isClosed = true  ∧ evalQBF qbf_ex_all_imp = true) ∧
     (Transduces bflwCompileProg (encodeQBF qbf_all_ex_iff)  54220 (encodeNBInput (compileBFLW qbf_all_ex_iff)  (nbBudget qbf_all_ex_iff))  ∧ (compileBFLW qbf_all_ex_iff).term.isClosed = true  ∧ evalQBF qbf_all_ex_iff = true)) ∧
    (checkNBReadoutWitness = true ∧ checkEncodeDecodeWitness = true ∧
     checkSeqProgWitness = true ∧ checkPrefixAndBFErasureWitness = true) :=
  ⟨decodeQBF_encode,
   decodeNBInput_encode,
   theorem_no_zero_step_tqbf,
   theorem_no_constant_step_tqbf,
   theorem_bflw_nb_semantic_readout,
   fun φ =>
     let h := theorem_bflw_bf_mode_erasure φ
     ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
   theorem_bflwCompileProg_exact_poly_steps,
   theorem_end_to_end_NB_DetPolyRAM_Op_implies_TQBF_in_P_Op,
   theorem_end_to_end_P_ne_PSPACE_refutes_NB_DetPolyRAM_Op,
   theorem_kernel_exec_bridge_all_six,
   ⟨witness_07_nb_readout_7_8_vs_9_8, witness_08_encode_decode_roundtrips,
    witness_09_seqProg_live_composition, witness_10_prefix_blindness_and_70k1_bf_erasure⟩⟩

end S8S10.FullBFLWOperationalTQBFCompiler
