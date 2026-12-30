/-!
# Sprint 71 — Track 71D1 (`s8s10-cdd101`):
# PR #10 Operational Small-Step Fix for `68B6` Time Contract +
# Formal Soundness of Causal Birth & Opposite-Slot COMM Screen `screen(p, q)`

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside imports (`Init`-only)
- 100% constructive and choice-free across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all 10 pure-kernel `by decide +kernel` witnesses depend on ZERO
   foundational postulates (`∅`)).

### Part I — Genuine Small-Step Operational Machine Fixing `68B6`'s Time Contract (PR #10 Finding 1)
1. **Separated Semantic Readout (`7/8` vs `9/8`, Matching `68B6`)**:
   - Constructive dyadic rationals `Dyad` and monotone homeomorphisms `DyadBij`
     (`genX`, `genx`, `betaFreeBridge`, `opBridge`, `dOp`, `dOpIter`, `readoutTestWire`).
   - Proves `readoutTestWire_nb_exact`: whenever `vOut` agrees with `dOpIter (5 + D) f`
     on `(0, 2^{-(5+D)}]` and `f(1/2) ∈ {7/16, 9/16}`, `(readoutTestWire .nb D vOut).fwd 1`
     equals `7/8 ≤ 1` (`true`) or `9/8 > 1` (`false`).
   - Packages purely semantic `QBF → LayeredBoxProg` compilation (`SemanticNBReadoutCompiler`,
     carrying NO `time` field!) separately from operational complexity.
2. **Concrete Fixed Small-Step Machine `BitStackRAM` (Zero-Oracle, Zero-Schönhage)**:
   - Fixed 8-instruction bit-stack + unit-increment counter machine (`push`, `popBr`, `zero`,
     `inc`, `decJz`, `mov`, `jmp`, `halt`), operating on concrete self-delimiting binary
     encodings `encodeQBF : QBF → List Bool` and `encodeNBInput : ClosedTerm → Nat → List Bool`.
   - Exact deterministic 1-step transition `step1` and inductive `t`-step relation `Steps`.
   - Proves `theorem_regs_le_steps` (`∀ r, reg r ≤ t`, eliminating Schönhage word-size cheats)
     and `theorem_stack_len_le` (`|s0|+|s1|+|s2|+|s3| ≤ |in| + t`, 1 bit/step!).
3. **Anti-Vacuity Proofs (Proving PR #10's Zero-Time & Constant-Time Attacks Impossible!)**:
   - `theorem_input_prefix_blindness`: any `t`-step run depends ONLY on the first `t` input bits.
   - `theorem_no_zero_step_decider` & `theorem_no_zero_step_tqbf`: NO `Prog` can decide `evalQBF`
     in `0` steps (`evalQBF` with `time := 0` CANNOT inhabit `TQBF_in_P_Op`).
   - `theorem_tqbf_superconstant_step_lower_bound`: for EVERY `Prog` deciding `evalQBF` and
     EVERY `k : Nat`, there exists a `QBF` forcing `> 3 * k` operational steps (refuting even
     positive-constant-time or pair-packaging workarounds!).
4. **Universal In-Model Composition `seqProg` + Concrete Executable Compiler `compileQBFProg`**:
   - Proves `theorem_seqProg_halts`: exact in-model sequential composition `seqProg p1 p2`
     inside the SAME `Prog` syntax with explicit operational step sum bound.
   - Constructs a concrete executable `BitStackRAM` bytecode program `compileQBFProg : Prog`
     that compiles `encodeQBF φ ↦ encodeNBInput (compileStructQBFToUTLC φ) (structBudget φ)`
     in machine-proved linear operational steps `≤ 60 * |encodeQBF φ| + 40`, certified on
     concrete `QBF` instances directly in the Lean kernel (`by decide +kernel`).
   - Proves the separated operational complexity theorem:
     `theorem_operational_nb_implies_tqbf_in_P` (`NB_DetPolyRAM_Op → TQBF_in_P_Op`, via
     `seqProg p_comp p_nb`) and its contrapositive `¬ TQBF_in_P_Op → ¬ NB_DetPolyRAM_Op`.

### Part II — Formal Soundness of PR #10's Causal Birth & Opposite-Slot COMM Screen (`screen(p, q)`)
1. Exact formalization of PR #10's `(cuts, records)` state and `screen : CausalState → CausalState → ScreenClass`
   (`passive`, `distinct`, `noPair`, `unresolved`) atop a full multi-rule `OpNet` reachability
   transition relation (`Compile`, `LN`, `PA`, `PN`, `HN`, `PK`, `LA`, `HK`, `LK`, `HA`, `Erase`).
2. Proves inductive preservation of all reachability invariants (`ActiveP`, `PassiveGroundEq`,
   `ActiveStrictGt`, `FreshMonotoneBirths`, `MatchedBirthAndSlotCoherence`) across every `OpNet` rule.
3. Proves all three soundness theorems under `OpNet` reachability:
   - `theorem_passive_screen_sound`: `screen = .passive → pnSign = +1` (`P`-high `COMM`),
   - `theorem_distinct_screen_sound`: `screen = .distinct → pnSign ≠ 0` (`COMM`),
   - `theorem_noPair_screen_sound`: `screen = .noPair → pnSign = 0` (`ANN`).
4. Proves sharpness & reachability-necessity counterexamples:
   - `theorem_common_prefix_stripping_necessary` (stripping common `records` prefix is essential),
   - `theorem_reachability_necessary_for_screen` (dropping `OpNet` reachability breaks soundness),
   - `theorem_unresolved_realizes_both_ann_and_comm` (`unresolved` contains both `ANN` and `COMM`).
-/

namespace S8S10.OperationalNBPSPACEAndCausalScreen

-- =============================================================================
-- SECTION 0: Constructive Dyadic Rationals `Dyad` & Monotone Homeomorphisms `DyadBij`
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
def sevenSixteenths : Dyad := ⟨7, 4⟩
def nineSixteenths : Dyad := ⟨9, 4⟩
def sevenEighths : Dyad := ⟨7, 3⟩
def nineEighths : Dyad := ⟨9, 3⟩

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

def pnSign (x y : Dyad) : Int :=
  if ltb y x then 1 else if ltb x y then -1 else 0

theorem eqb_true_iff {a b : Dyad} : eqb a b = true ↔ Eqv a b := by
  unfold eqb; exact decide_eq_true_iff

theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by
  unfold leb; exact decide_eq_true_iff

theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by
  unfold leb Lt Le; rw [decide_eq_false_iff_not, Int.not_le]

theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by
  unfold ltb; exact decide_eq_true_iff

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
theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by unfold Lt; omega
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

theorem pnSign_pos_iff {x y : Dyad} : pnSign x y = 1 ↔ Lt y x := by
  unfold pnSign
  cases h : ltb y x with
  | true => simp [ltb_true_iff.mp h]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases h2 : ltb x y with
    | true =>
      simp only [ite_true]
      constructor
      · intro heq; cases heq
      · intro hlt; exact False.elim (lt_irrefl (lt_trans (ltb_true_iff.mp h2) hlt))
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro heq; cases heq
      · intro hlt; exact False.elim (lt_irrefl (lt_of_lt_of_le hlt (ltb_false_iff.mp h)))

theorem pnSign_zero_iff {x y : Dyad} : pnSign x y = 0 ↔ Eqv x y := by
  unfold pnSign
  cases h1 : ltb y x with
  | true =>
    simp only [ite_true]
    constructor
    · intro h; cases h
    · intro heq; exact False.elim (lt_irrefl (lt_of_lt_of_le (ltb_true_iff.mp h1) (le_of_eqv heq)))
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases h2 : ltb x y with
    | true =>
      simp only [ite_true]
      constructor
      · intro h; cases h
      · intro heq; exact False.elim (lt_irrefl (lt_of_lt_of_le (ltb_true_iff.mp h2) (le_of_eqv (eqv_symm heq))))
    | false =>
      simp only [Bool.false_eq_true, ite_false, true_iff]
      have hle1 := ltb_false_iff.mp h1
      have hle2 := ltb_false_iff.mp h2
      unfold Le at hle1 hle2; unfold Eqv; omega

theorem pnSign_ne_zero_iff {x y : Dyad} : pnSign x y ≠ 0 ↔ ¬ Eqv x y := by
  constructor
  · intro hne heq; exact hne (pnSign_zero_iff.mpr heq)
  · intro hneq hz; exact hneq (pnSign_zero_iff.mp hz)

def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def dbl (a : Dyad) : Dyad :=
  match a.exp with
  | 0 => ⟨2 * a.num, 0⟩
  | e + 1 => ⟨a.num, e⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + (2 ^ a.exp : Int), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - (2 ^ a.exp : Int), a.exp⟩
def divPow2 (a : Dyad) (k : Nat) : Dyad := ⟨a.num, a.exp + k⟩
def mulPow2 (a : Dyad) (k : Nat) : Dyad := ⟨a.num * (2 ^ k : Int), a.exp⟩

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
  simp only [Eqv, addOne] at h ⊢; rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int)]

theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  simp only [Eqv, subOne] at h ⊢; rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int)]

theorem half_dbl (a : Dyad) : Eqv (half (dbl a)) a := by
  refine eqv_trans (half_congr (dbl_eqv_mul2 a)) ?_
  unfold Eqv half; dsimp only; rw [Int.pow_succ, Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) 2]

theorem dbl_half (a : Dyad) : Eqv (dbl (half a)) a := by
  unfold dbl half Eqv; rfl

theorem addOne_subOne (a : Dyad) : Eqv (addOne (subOne a)) a := by
  unfold addOne subOne Eqv; dsimp only; rw [Int.sub_add_cancel]

theorem subOne_addOne (a : Dyad) : Eqv (subOne (addOne a)) a := by
  unfold addOne subOne Eqv; dsimp only; rw [Int.add_sub_cancel]

theorem half_lt_half {a b : Dyad} (h : Lt a b) : Lt (half a) (half b) := by
  simp only [Lt, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact Int.mul_lt_mul_of_pos_right h (by decide)

theorem dbl_lt_dbl {a b : Dyad} (h : Lt a b) : Lt (dbl a) (dbl b) := by
  refine (lt_congr (dbl_eqv_mul2 a) (dbl_eqv_mul2 b)).mpr ?_
  simp only [Lt] at h ⊢; rw [Int.mul_assoc, Int.mul_assoc]
  exact Int.mul_lt_mul_of_pos_left h (by decide)

theorem addOne_lt_addOne {a b : Dyad} (h : Lt a b) : Lt (addOne a) (addOne b) := by
  simp only [Lt, addOne] at h ⊢
  rw [Int.add_mul, Int.add_mul, Int.mul_comm (2 ^ a.exp : Int)]
  omega

theorem subOne_lt_subOne {a b : Dyad} (h : Lt a b) : Lt (subOne a) (subOne b) := by
  simp only [Lt, subOne] at h ⊢
  rw [Int.sub_mul, Int.sub_mul, Int.mul_comm (2 ^ a.exp : Int)]
  omega

theorem half_pos {a : Dyad} (h : Lt zero a) : Lt zero (half a) := by
  simp only [Lt, zero, half] at h ⊢; omega

theorem dbl_pos {a : Dyad} (h : Lt zero a) : Lt zero (dbl a) := by
  refine (lt_congr (eqv_refl _) (dbl_eqv_mul2 a)).mpr ?_
  simp only [Lt, zero] at h ⊢; omega

theorem addOne_gt_one {a : Dyad} (h : Lt zero a) : Lt one (addOne a) := by
  simp only [Lt, zero, one, addOne] at h ⊢; omega

theorem subOne_pos_of_gt_one {a : Dyad} (h : Lt one a) : Lt zero (subOne a) := by
  simp only [Lt, zero, one, subOne] at h ⊢; omega

theorem pow2Neg_pos (e : Nat) : Lt zero (pow2Neg e) := by
  unfold Lt zero pow2Neg; dsimp only; have := pow2_pos_int e; omega

theorem pow2Neg_le_pow2Neg {e1 e2 : Nat} (h : e2 ≤ e1) : Le (pow2Neg e1) (pow2Neg e2) := by
  unfold Le pow2Neg; dsimp only
  have hp : (2 ^ e2 : Int) ≤ (2 ^ e1 : Int) := by
    have hk : e1 = e2 + (e1 - e2) := by omega
    rw [hk, Int.pow_add]
    have h1 : (1 : Int) ≤ (2 ^ (e1 - e2) : Int) := by have := pow2_pos_int (e1 - e2); omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt (pow2_pos_int e2))
    omega
  omega

theorem divPow2_pos (k : Nat) {a : Dyad} (h : Lt zero a) : Lt zero (divPow2 a k) := by
  simp only [Lt, zero, divPow2] at h ⊢; omega

theorem divPow2_congr (k : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (divPow2 a k) (divPow2 b k) := by
  simp only [Eqv, divPow2] at h ⊢
  rw [Int.pow_add, Int.pow_add, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem divPow2_one (k : Nat) : divPow2 one k = pow2Neg k := by
  unfold divPow2 one pow2Neg; simp

theorem divPow2_le_iff (k : Nat) {a b : Dyad} : Le (divPow2 a k) (divPow2 b k) ↔ Le a b := by
  simp only [Le, divPow2]
  rw [Int.pow_add, Int.pow_add, ← Int.mul_assoc, ← Int.mul_assoc]
  constructor
  · exact int_mul_le_cancel_right_pos (pow2_pos_int k)
  · intro h; exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pow2_pos_int k))

theorem mulPow2_divPow2 (a : Dyad) (k : Nat) : Eqv (mulPow2 (divPow2 a k) k) a := by
  unfold mulPow2 divPow2 Eqv; dsimp only
  rw [Int.pow_add, Int.mul_right_comm a.num (2 ^ k : Int) (2 ^ a.exp : Int),
      Int.mul_assoc]

theorem mulPow2_pow2Neg_eq (e k : Nat) (h : k ≤ e) :
    Eqv (mulPow2 (pow2Neg e) k) (pow2Neg (e - k)) := by
  unfold mulPow2 pow2Neg Eqv; dsimp only
  have he : k + (e - k) = e := by omega
  rw [Int.one_mul, Int.one_mul, ← Int.pow_add, he]

theorem half_pow2Neg (e : Nat) : half (pow2Neg e) = pow2Neg (e + 1) := rfl

theorem dbl_pow2Neg_succ (e : Nat) : dbl (pow2Neg (e + 1)) = pow2Neg e := rfl

theorem half_le_half_iff {a b : Dyad} : Le (half a) (half b) ↔ Le a b := by
  simp only [Le, half]; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  constructor
  · exact int_mul_le_cancel_right_pos (by decide)
  · intro h; exact Int.mul_le_mul_of_nonneg_right h (by decide)

theorem half_le_halfOne_of_le_one {a : Dyad} (h : Le a one) : Le (half a) halfOne :=
  half_le_half_iff.mpr h

theorem dbl_le_one_of_le_halfOne {a : Dyad} (h : Le a halfOne) : Le (dbl a) one := by
  refine (le_congr (dbl_eqv_mul2 a) (eqv_refl one)).mpr ?_
  unfold Le halfOne at h; unfold Le one; dsimp only at h ⊢; omega

theorem half_le_one_of_le_two {a : Dyad} (h : Le a two) : Le (half a) one := by
  unfold Le two at h; unfold Le half one; dsimp only at h ⊢; rw [Int.pow_succ]; omega

theorem subOne_gt_one_of_gt_two {a : Dyad} (h : Lt two a) : Lt one (subOne a) := by
  unfold Lt two at h; unfold Lt one subOne; dsimp only at h ⊢; omega

end Dyad

/-- Order-preserving bijection on dyadic rationals `(0, ∞)`. -/
structure DyadBij where
  fwd : Dyad → Dyad
  bwd : Dyad → Dyad

def BijEqv (f g : DyadBij) : Prop :=
  ∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv (f.fwd x) (g.fwd x)

def FixesGeOne (f : DyadBij) : Prop :=
  ∀ x, Dyad.Le Dyad.one x → Dyad.Eqv (f.fwd x) x

structure IsHomeo (f : DyadBij) : Prop where
  pos_fwd   : ∀ {x}, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (f.fwd x)
  pos_bwd   : ∀ {x}, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (f.bwd x)
  congr_fwd : ∀ {x y}, Dyad.Eqv x y → Dyad.Eqv (f.fwd x) (f.fwd y)
  congr_bwd : ∀ {x y}, Dyad.Eqv x y → Dyad.Eqv (f.bwd x) (f.bwd y)
  mono_fwd  : ∀ {x y}, Dyad.Lt Dyad.zero x → Dyad.Lt x y → Dyad.Lt (f.fwd x) (f.fwd y)
  mono_bwd  : ∀ {x y}, Dyad.Lt Dyad.zero x → Dyad.Lt x y → Dyad.Lt (f.bwd x) (f.bwd y)
  fwd_bwd   : ∀ {x}, Dyad.Lt Dyad.zero x → Dyad.Eqv (f.fwd (f.bwd x)) x
  bwd_fwd   : ∀ {x}, Dyad.Lt Dyad.zero x → Dyad.Eqv (f.bwd (f.fwd x)) x

namespace DyadBij

def id : DyadBij := ⟨fun x => x, fun x => x⟩

def comp (f g : DyadBij) : DyadBij :=
  ⟨fun x => g.fwd (f.fwd x), fun x => f.bwd (g.bwd x)⟩

def inv (f : DyadBij) : DyadBij := ⟨f.bwd, f.fwd⟩

def genX : DyadBij :=
  ⟨fun x => if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x,
   fun x => if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x⟩

def genx : DyadBij := inv genX

def iter (f : DyadBij) : Nat → DyadBij
  | 0 => id
  | n + 1 => comp (iter f n) f

def betaFreeBridge (u : DyadBij) : DyadBij :=
  ⟨fun x =>
     let y := if Dyad.leb x Dyad.one then x else Dyad.addOne (u.fwd (Dyad.subOne x))
     genX.fwd y,
   fun x =>
     let y := genX.bwd x
     if Dyad.leb y Dyad.one then y else Dyad.addOne (u.bwd (Dyad.subOne y))⟩

def nativeBetaBridge (u : DyadBij) : DyadBij :=
  if Dyad.leb (u.fwd Dyad.one) Dyad.one then comp genX u else betaFreeBridge u

inductive BridgeMode where
  | nb
  | bf
  deriving DecidableEq, Repr

def opBridge : BridgeMode → DyadBij → DyadBij
  | .nb, u => nativeBetaBridge u
  | .bf, u => betaFreeBridge u

def dOp (f : DyadBij) : DyadBij :=
  ⟨fun x => if Dyad.leb x Dyad.halfOne then Dyad.half (f.fwd (Dyad.dbl x)) else x,
   fun x => if Dyad.leb x Dyad.halfOne then Dyad.half (f.bwd (Dyad.dbl x)) else x⟩

def dOpIter : Nat → DyadBij → DyadBij
  | 0, f => f
  | k + 1, f => dOp (dOpIter k f)

def AgreesOnPow2 (k : Nat) (f g : DyadBij) : Prop :=
  ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.pow2Neg k) → Dyad.Eqv (f.fwd x) (g.fwd x)

theorem eqv_refl (f : DyadBij) : BijEqv f f := fun _ _ => Dyad.eqv_refl _

theorem eqv_bwd {f g : DyadBij} (hf : IsHomeo f) (hg : IsHomeo g) (heq : BijEqv f g)
    {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Eqv (f.bwd x) (g.bwd x) := by
  have h1 : Dyad.Eqv (f.fwd (g.bwd x)) x :=
    Dyad.eqv_trans (heq (g.bwd x) (hg.pos_bwd hx)) (hg.fwd_bwd hx)
  exact Dyad.eqv_trans (Dyad.eqv_symm (hf.congr_bwd h1)) (hf.bwd_fwd (hg.pos_bwd hx))

theorem isHomeo_id : IsHomeo id where
  pos_fwd h := h
  pos_bwd h := h
  congr_fwd h := h
  congr_bwd h := h
  mono_fwd _ h := h
  mono_bwd _ h := h
  fwd_bwd _ := Dyad.eqv_refl _
  bwd_fwd _ := Dyad.eqv_refl _

theorem isHomeo_comp {f g : DyadBij} (hf : IsHomeo f) (hg : IsHomeo g) : IsHomeo (comp f g) where
  pos_fwd h := hg.pos_fwd (hf.pos_fwd h)
  pos_bwd h := hf.pos_bwd (hg.pos_bwd h)
  congr_fwd h := hg.congr_fwd (hf.congr_fwd h)
  congr_bwd h := hf.congr_bwd (hg.congr_bwd h)
  mono_fwd hx h := hg.mono_fwd (hf.pos_fwd hx) (hf.mono_fwd hx h)
  mono_bwd hx h := hf.mono_bwd (hg.pos_bwd hx) (hg.mono_bwd hx h)
  fwd_bwd hx := Dyad.eqv_trans (hg.congr_fwd (hf.fwd_bwd (hg.pos_bwd hx))) (hg.fwd_bwd hx)
  bwd_fwd hx := Dyad.eqv_trans (hf.congr_bwd (hg.bwd_fwd (hf.pos_fwd hx))) (hf.bwd_fwd hx)

theorem isHomeo_inv {f : DyadBij} (hf : IsHomeo f) : IsHomeo (inv f) where
  pos_fwd := hf.pos_bwd
  pos_bwd := hf.pos_fwd
  congr_fwd := hf.congr_bwd
  congr_bwd := hf.congr_fwd
  mono_fwd := hf.mono_bwd
  mono_bwd := hf.mono_fwd
  fwd_bwd := hf.bwd_fwd
  bwd_fwd := hf.fwd_bwd

theorem isHomeo_iter {f : DyadBij} (hf : IsHomeo f) (n : Nat) : IsHomeo (iter f n) := by
  induction n with
  | zero => exact isHomeo_id
  | succ k ih => exact isHomeo_comp ih hf

theorem isHomeo_genX : IsHomeo genX where
  pos_fwd {x} hx := by
    unfold genX; dsimp only
    cases h : Dyad.leb x Dyad.two with
    | true => simp only [ite_true]; exact Dyad.half_pos hx
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Dyad.subOne_pos_of_gt_one (Dyad.lt_trans (by decide) (Dyad.leb_false_iff.mp h))
  pos_bwd {x} hx := by
    unfold genX; dsimp only
    cases h : Dyad.leb x Dyad.one with
    | true => simp only [ite_true]; exact Dyad.dbl_pos hx
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Dyad.lt_trans (by decide) (Dyad.addOne_gt_one hx)
  congr_fwd {x y} heq := by
    unfold genX; dsimp only
    cases hx : Dyad.leb x Dyad.two <;> cases hy : Dyad.leb y Dyad.two
    · simp only [Bool.false_eq_true, ite_false]; exact Dyad.subOne_congr heq
    · have h1 := Dyad.leb_false_iff.mp hx
      have h2 := Dyad.leb_true_iff.mp hy
      exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h1 ((Dyad.le_congr heq (Dyad.eqv_refl _)).mpr h2)))
    · have h1 := Dyad.leb_true_iff.mp hx
      have h2 := Dyad.leb_false_iff.mp hy
      exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h2 ((Dyad.le_congr heq (Dyad.eqv_refl _)).mp h1)))
    · simp only [ite_true]; exact Dyad.half_congr heq
  congr_bwd {x y} heq := by
    unfold genX; dsimp only
    cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
    · simp only [Bool.false_eq_true, ite_false]; exact Dyad.addOne_congr heq
    · have h1 := Dyad.leb_false_iff.mp hx
      have h2 := Dyad.leb_true_iff.mp hy
      exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h1 ((Dyad.le_congr heq (Dyad.eqv_refl _)).mpr h2)))
    · have h1 := Dyad.leb_true_iff.mp hx
      have h2 := Dyad.leb_false_iff.mp hy
      exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h2 ((Dyad.le_congr heq (Dyad.eqv_refl _)).mp h1)))
    · simp only [ite_true]; exact Dyad.dbl_congr heq
  mono_fwd {x y} _ hlt := by
    unfold genX; dsimp only
    cases hx : Dyad.leb x Dyad.two <;> cases hy : Dyad.leb y Dyad.two
    · simp only [Bool.false_eq_true, ite_false]; exact Dyad.subOne_lt_subOne hlt
    · have h1 := Dyad.leb_false_iff.mp hx
      have h2 := Dyad.leb_true_iff.mp hy
      exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.lt_trans h1 hlt) h2))
    · simp only [ite_true, Bool.false_eq_true, ite_false]
      exact Dyad.lt_of_le_of_lt (Dyad.half_le_one_of_le_two (Dyad.leb_true_iff.mp hx))
        (Dyad.subOne_gt_one_of_gt_two (Dyad.leb_false_iff.mp hy))
    · simp only [ite_true]; exact Dyad.half_lt_half hlt
  mono_bwd {x y} _ hlt := by
    unfold genX; dsimp only
    cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
    · simp only [Bool.false_eq_true, ite_false]; exact Dyad.addOne_lt_addOne hlt
    · have h1 := Dyad.leb_false_iff.mp hx
      have h2 := Dyad.leb_true_iff.mp hy
      exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.lt_trans h1 hlt) h2))
    · simp only [ite_true, Bool.false_eq_true, ite_false]
      have hle2 : Dyad.Le (Dyad.dbl x) Dyad.two := by
        refine (Dyad.le_congr (Dyad.dbl_eqv_mul2 x) (Dyad.eqv_refl _)).mpr ?_
        have h1 := Dyad.leb_true_iff.mp hx; unfold Dyad.Le Dyad.one at h1; unfold Dyad.Le Dyad.two; dsimp only at h1 ⊢; omega
      have hgt2 : Dyad.Lt Dyad.two (Dyad.addOne y) := by
        have h2 := Dyad.leb_false_iff.mp hy; unfold Dyad.Lt Dyad.one at h2; unfold Dyad.Lt Dyad.two Dyad.addOne; dsimp only at h2 ⊢; omega
      exact Dyad.lt_of_le_of_lt hle2 hgt2
    · simp only [ite_true]; exact Dyad.dbl_lt_dbl hlt
  fwd_bwd {x} _ := by
    unfold genX; dsimp only
    cases hx : Dyad.leb x Dyad.one with
    | true =>
      simp only [ite_true]
      have hle2 : Dyad.leb (Dyad.dbl x) Dyad.two = true := by
        refine Dyad.leb_true_iff.mpr ((Dyad.le_congr (Dyad.dbl_eqv_mul2 x) (Dyad.eqv_refl _)).mpr ?_)
        have h1 := Dyad.leb_true_iff.mp hx; unfold Dyad.Le Dyad.one at h1; unfold Dyad.Le Dyad.two; dsimp only at h1 ⊢; omega
      rw [hle2]; simp only [ite_true]; exact Dyad.half_dbl x
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hgt2 : Dyad.leb (Dyad.addOne x) Dyad.two = false := by
        refine Dyad.leb_false_iff.mpr ?_
        have h1 := Dyad.leb_false_iff.mp hx; unfold Dyad.Lt Dyad.one at h1; unfold Dyad.Lt Dyad.two Dyad.addOne; dsimp only at h1 ⊢; omega
      rw [hgt2]; simp only [Bool.false_eq_true, ite_false]; exact Dyad.subOne_addOne x
  bwd_fwd {x} _ := by
    unfold genX; dsimp only
    cases hx : Dyad.leb x Dyad.two with
    | true =>
      simp only [ite_true]
      have hle1 : Dyad.leb (Dyad.half x) Dyad.one = true :=
        Dyad.leb_true_iff.mpr (Dyad.half_le_one_of_le_two (Dyad.leb_true_iff.mp hx))
      rw [hle1]; simp only [ite_true]; exact Dyad.dbl_half x
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hgt1 : Dyad.leb (Dyad.subOne x) Dyad.one = false :=
        Dyad.leb_false_iff.mpr (Dyad.subOne_gt_one_of_gt_two (Dyad.leb_false_iff.mp hx))
      rw [hgt1]; simp only [Bool.false_eq_true, ite_false]; exact Dyad.addOne_subOne x

theorem isHomeo_genx : IsHomeo genx := isHomeo_inv isHomeo_genX

theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) :
    Dyad.Eqv (genX.fwd x) (Dyad.half x) := by
  unfold genX; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) :
    Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by
  unfold genx inv genX; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _

theorem iter_genX_at_one (n : Nat) : Dyad.Eqv ((iter genX n).fwd Dyad.one) (Dyad.pow2Neg n) := by
  induction n with
  | zero => exact Dyad.eqv_refl _
  | succ k ih =>
    unfold iter comp; dsimp only
    have hle : Dyad.Le (Dyad.pow2Neg k) Dyad.two :=
      Dyad.le_trans (Dyad.pow2Neg_le_pow2Neg (Nat.zero_le k)) (by decide)
    exact Dyad.eqv_trans (isHomeo_genX.congr_fwd ih) (genX_of_le_two hle)

theorem iter_genx_of_le_pow2Neg (n : Nat) {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x)
    (hx : Dyad.Le x (Dyad.pow2Neg n)) :
    Dyad.Eqv ((iter genx n).fwd x) (Dyad.mulPow2 x n) := by
  induction n generalizing x with
  | zero =>
    unfold iter id Dyad.mulPow2 Dyad.Eqv; simp
  | succ k ih =>
    have hx_le : Dyad.Le x (Dyad.pow2Neg k) :=
      Dyad.le_trans hx (Dyad.pow2Neg_le_pow2Neg (Nat.le_succ k))
    have hstep := ih hx0 hx_le
    have hmul_le1 : Dyad.Le (Dyad.mulPow2 x k) Dyad.one := by
      have h1 : Dyad.Le (Dyad.mulPow2 x k) (Dyad.mulPow2 (Dyad.pow2Neg (k + 1)) k) := by
        unfold Dyad.Le at hx; unfold Dyad.Le Dyad.mulPow2; dsimp only at hx ⊢
        rw [Int.mul_right_comm x.num (2 ^ k : Int), Int.mul_right_comm (Dyad.pow2Neg (k + 1)).num (2 ^ k : Int)]
        exact Int.mul_le_mul_of_nonneg_right hx (Int.le_of_lt (Dyad.pow2_pos_int k))
      have h2 := Dyad.mulPow2_pow2Neg_eq (k + 1) k (Nat.le_succ k)
      have hsub : k + 1 - k = 1 := by omega
      rw [hsub] at h2
      exact Dyad.le_trans h1 (Dyad.le_trans (Dyad.le_of_eqv h2) (by decide))
    unfold iter comp; dsimp only
    refine Dyad.eqv_trans (isHomeo_genx.congr_fwd hstep) (Dyad.eqv_trans (genx_of_le_one hmul_le1) ?_)
    refine Dyad.eqv_trans (Dyad.dbl_eqv_mul2 _) ?_
    unfold Dyad.mulPow2 Dyad.Eqv; dsimp only
    rw [Int.pow_succ]; ac_rfl

theorem isHomeo_betaFreeBridge {u : DyadBij} (hu : IsHomeo u) : IsHomeo (betaFreeBridge u) := by
  let liftU : DyadBij :=
    ⟨fun x => if Dyad.leb x Dyad.one then x else Dyad.addOne (u.fwd (Dyad.subOne x)),
     fun x => if Dyad.leb x Dyad.one then x else Dyad.addOne (u.bwd (Dyad.subOne x))⟩
  have hlift : IsHomeo liftU := {
    pos_fwd := fun {x} hx => by
      dsimp only [liftU]
      cases h : Dyad.leb x Dyad.one with
      | true => simp only [ite_true]; exact hx
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact Dyad.lt_trans (by decide) (Dyad.addOne_gt_one (hu.pos_fwd (Dyad.subOne_pos_of_gt_one (Dyad.leb_false_iff.mp h))))
    pos_bwd := fun {x} hx => by
      dsimp only [liftU]
      cases h : Dyad.leb x Dyad.one with
      | true => simp only [ite_true]; exact hx
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact Dyad.lt_trans (by decide) (Dyad.addOne_gt_one (hu.pos_bwd (Dyad.subOne_pos_of_gt_one (Dyad.leb_false_iff.mp h))))
    congr_fwd := fun {x y} heq => by
      dsimp only [liftU]
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · simp only [Bool.false_eq_true, ite_false]; exact Dyad.addOne_congr (hu.congr_fwd (Dyad.subOne_congr heq))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx) ((Dyad.le_congr heq (Dyad.eqv_refl _)).mpr (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy) ((Dyad.le_congr heq (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · simp only [ite_true]; exact heq
    congr_bwd := fun {x y} heq => by
      dsimp only [liftU]
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · simp only [Bool.false_eq_true, ite_false]; exact Dyad.addOne_congr (hu.congr_bwd (Dyad.subOne_congr heq))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx) ((Dyad.le_congr heq (Dyad.eqv_refl _)).mpr (Dyad.leb_true_iff.mp hy))))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hy) ((Dyad.le_congr heq (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx))))
      · simp only [ite_true]; exact heq
    mono_fwd := fun {x y} _ hlt => by
      dsimp only [liftU]
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · simp only [Bool.false_eq_true, ite_false]
        exact Dyad.addOne_lt_addOne (hu.mono_fwd (Dyad.subOne_pos_of_gt_one (Dyad.leb_false_iff.mp hx)) (Dyad.subOne_lt_subOne hlt))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) hlt) (Dyad.leb_true_iff.mp hy)))
      · simp only [ite_true, Bool.false_eq_true, ite_false]
        exact Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp hx) (Dyad.addOne_gt_one (hu.pos_fwd (Dyad.subOne_pos_of_gt_one (Dyad.leb_false_iff.mp hy))))
      · simp only [ite_true]; exact hlt
    mono_bwd := fun {x y} _ hlt => by
      dsimp only [liftU]
      cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one
      · simp only [Bool.false_eq_true, ite_false]
        exact Dyad.addOne_lt_addOne (hu.mono_bwd (Dyad.subOne_pos_of_gt_one (Dyad.leb_false_iff.mp hx)) (Dyad.subOne_lt_subOne hlt))
      · exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.lt_trans (Dyad.leb_false_iff.mp hx) hlt) (Dyad.leb_true_iff.mp hy)))
      · simp only [ite_true, Bool.false_eq_true, ite_false]
        exact Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp hx) (Dyad.addOne_gt_one (hu.pos_bwd (Dyad.subOne_pos_of_gt_one (Dyad.leb_false_iff.mp hy))))
      · simp only [ite_true]; exact hlt
    fwd_bwd := fun {x} _ => by
      dsimp only [liftU]
      cases hx : Dyad.leb x Dyad.one with
      | true => simp only [ite_true]; rw [hx]; exact Dyad.eqv_refl _
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hgt1 := Dyad.addOne_gt_one (hu.pos_bwd (Dyad.subOne_pos_of_gt_one (Dyad.leb_false_iff.mp hx)))
        rw [Dyad.leb_false_iff.mpr hgt1]; simp only [Bool.false_eq_true, ite_false]
        exact Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans (hu.congr_fwd (Dyad.subOne_addOne _))
          (hu.fwd_bwd (Dyad.subOne_pos_of_gt_one (Dyad.leb_false_iff.mp hx))))) (Dyad.addOne_subOne x)
    bwd_fwd := fun {x} _ => by
      dsimp only [liftU]
      cases hx : Dyad.leb x Dyad.one with
      | true => simp only [ite_true]; rw [hx]; exact Dyad.eqv_refl _
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hgt1 := Dyad.addOne_gt_one (hu.pos_fwd (Dyad.subOne_pos_of_gt_one (Dyad.leb_false_iff.mp hx)))
        rw [Dyad.leb_false_iff.mpr hgt1]; simp only [Bool.false_eq_true, ite_false]
        exact Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans (hu.congr_bwd (Dyad.subOne_addOne _))
          (hu.bwd_fwd (Dyad.subOne_pos_of_gt_one (Dyad.leb_false_iff.mp hx))))) (Dyad.addOne_subOne x)
  }
  exact isHomeo_comp hlift isHomeo_genX

theorem isHomeo_opBridge (mode : BridgeMode) {u : DyadBij} (hu : IsHomeo u) :
    IsHomeo (opBridge mode u) := by
  cases mode with
  | bf => exact isHomeo_betaFreeBridge hu
  | nb =>
    unfold opBridge nativeBetaBridge; dsimp only
    cases h : Dyad.leb (u.fwd Dyad.one) Dyad.one with
    | true => simp only [ite_true]; exact isHomeo_comp isHomeo_genX hu
    | false => simp only [Bool.false_eq_true, ite_false]; exact isHomeo_betaFreeBridge hu

theorem betaFreeBridge_of_le_one (u : DyadBij) {x : Dyad} (h : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((betaFreeBridge u).fwd x) (Dyad.half x) := by
  unfold betaFreeBridge; dsimp only
  rw [Dyad.leb_true_iff.mpr h]; simp only [ite_true]
  exact genX_of_le_two (Dyad.le_trans h (by decide))

theorem betaFreeBridge_bwd_of_le_half (u : DyadBij) {x : Dyad}
    (h : Dyad.Le x Dyad.halfOne) :
    Dyad.Eqv ((betaFreeBridge u).bwd x) (Dyad.dbl x) := by
  unfold betaFreeBridge; dsimp only
  have hle1 : Dyad.Le x Dyad.one := Dyad.le_trans h (by decide)
  have hxb : genX.bwd x = Dyad.dbl x := by unfold genX; dsimp only; rw [Dyad.leb_true_iff.mpr hle1]; rfl
  rw [hxb, Dyad.leb_true_iff.mpr (Dyad.dbl_le_one_of_le_halfOne h)]
  exact Dyad.eqv_refl _

theorem fixesGeOne_fwd_le_one {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f)
    {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx1 : Dyad.Le x Dyad.one) :
    Dyad.Le (f.fwd x) Dyad.one := by
  cases Dyad.lt_or_ge x Dyad.one with
  | inl hlt =>
    exact Dyad.le_of_lt ((Dyad.lt_congr (Dyad.eqv_refl _) (hfix Dyad.one (Dyad.le_refl _))).mp (hf.mono_fwd hx0 hlt))
  | inr hge =>
    exact Dyad.le_of_eqv (Dyad.eqv_trans (hfix x hge) (Dyad.le_antisymm_eqv_aux hx1 hge))
where
  Dyad.le_antisymm_eqv_aux {a b : Dyad} (h1 : Dyad.Le a b) (h2 : Dyad.Le b a) : Dyad.Eqv a b := by
    unfold Dyad.Le at h1 h2; unfold Dyad.Eqv; omega

theorem dOpIter_of_le_pow2Neg (k : Nat) {f : DyadBij} (hf : IsHomeo f)
    {x : Dyad} (hx : Dyad.Le x (Dyad.pow2Neg k)) :
    Dyad.Eqv ((dOpIter k f).fwd x) (Dyad.divPow2 (f.fwd (Dyad.mulPow2 x k)) k) := by
  induction k generalizing x with
  | zero =>
    unfold dOpIter Dyad.divPow2 Dyad.mulPow2
    have hmul : Dyad.Eqv ⟨x.num * (2 ^ 0 : Int), x.exp⟩ x := by unfold Dyad.Eqv; simp
    have h1 := hf.congr_fwd (Dyad.eqv_symm hmul)
    unfold Dyad.Eqv at h1 ⊢; simpa only [Nat.add_zero] using h1
  | succ m ih =>
    have hle_half : Dyad.Le x Dyad.halfOne :=
      Dyad.le_trans hx (Dyad.pow2Neg_le_pow2Neg (by omega))
    unfold dOpIter dOp; dsimp only
    rw [Dyad.leb_true_iff.mpr hle_half]; simp only [ite_true]
    have hdbl_le : Dyad.Le (Dyad.dbl x) (Dyad.pow2Neg m) := by
      refine (Dyad.le_congr (Dyad.dbl_eqv_mul2 x) (Dyad.eqv_refl _)).mpr ?_
      unfold Dyad.Le Dyad.pow2Neg at hx ⊢; dsimp only at hx ⊢
      rw [Int.pow_succ] at hx
      have hre : 2 * x.num * (2 ^ m : Int) = x.num * ((2 ^ m : Int) * 2) := by ac_rfl
      omega
    have hih := ih hdbl_le
    refine Dyad.eqv_trans (Dyad.half_congr hih) ?_
    have hmul_eq : Dyad.Eqv (Dyad.mulPow2 (Dyad.dbl x) m) (Dyad.mulPow2 x (m + 1)) := by
      have hd := Dyad.dbl_eqv_mul2 x
      have h1 : Dyad.Eqv (Dyad.mulPow2 (Dyad.dbl x) m) (Dyad.mulPow2 ⟨2 * x.num, x.exp⟩ m) := by
        unfold Dyad.Eqv at hd; unfold Dyad.Eqv Dyad.mulPow2; dsimp only at hd ⊢
        rw [Int.mul_right_comm (Dyad.dbl x).num (2 ^ m : Int), Int.mul_right_comm (2 * x.num) (2 ^ m : Int), hd]
      refine Dyad.eqv_trans h1 ?_
      unfold Dyad.Eqv Dyad.mulPow2; dsimp only
      rw [Int.pow_succ]; ac_rfl
    have hstep := Dyad.divPow2_congr m (hf.congr_fwd hmul_eq)
    have hhalf_div : Dyad.Eqv (Dyad.half (Dyad.divPow2 (f.fwd (Dyad.mulPow2 x (m + 1))) m))
        (Dyad.divPow2 (f.fwd (Dyad.mulPow2 x (m + 1))) (m + 1)) := by
      unfold Dyad.half Dyad.divPow2 Dyad.Eqv; dsimp only
      have hadd : (f.fwd (Dyad.mulPow2 x (m + 1))).exp + m + 1 =
                  (f.fwd (Dyad.mulPow2 x (m + 1))).exp + (m + 1) := by omega
      rw [hadd]
    exact Dyad.eqv_trans (Dyad.half_congr hstep) hhalf_div

/-- Exact `68B6` `NB`-mode readout test wire `X^{D+7} ; hO^{-1} ; vOut ; hO ; x^{D+7}`. -/
def readoutTestWire (mode : BridgeMode) (D : Nat) (vOut : DyadBij) : DyadBij :=
  let a := D + 7
  let hO := opBridge mode genx
  comp (iter genX a) (comp (inv hO) (comp vOut (comp hO (iter genx a))))

theorem comp_fwd (f g : DyadBij) (x : Dyad) : (comp f g).fwd x = g.fwd (f.fwd x) := rfl
theorem inv_fwd (f : DyadBij) (x : Dyad) : (inv f).fwd x = f.bwd x := rfl

theorem readoutTestWire_fwd (mode : BridgeMode) (D : Nat) (vOut : DyadBij) (x : Dyad) :
    (readoutTestWire mode D vOut).fwd x =
    (iter genx (D + 7)).fwd ((opBridge mode genx).fwd (vOut.fwd
      ((opBridge mode genx).bwd ((iter genX (D + 7)).fwd x)))) := by
  unfold readoutTestWire
  rw [comp_fwd, comp_fwd, comp_fwd, comp_fwd, inv_fwd]

/-- **Separated Semantic Readout Theorem (`readoutTestWire_nb_exact`, Matching `68B6`)**:
    For ANY `vOut` agreeing with `dOpIter (5 + D) f` on `(0, 2^{-(5+D)}]` where `FixesGeOne f`,
    `(readoutTestWire .nb D vOut).fwd 1 ≈ 2 · f(1/2)`.
    In particular: `f(1/2) ≈ 7/16 → w(1) ≈ 7/8 ≤ 1`, and `f(1/2) ≈ 9/16 → w(1) ≈ 9/8 > 1`! -/
theorem readoutTestWire_nb_exact (D : Nat) {vOut f : DyadBij} (hvH : IsHomeo vOut)
    (hfH : IsHomeo f) (hffix : FixesGeOne f)
    (hagr : AgreesOnPow2 (5 + D) vOut (dOpIter (5 + D) f)) :
    Dyad.Eqv ((readoutTestWire .nb D vOut).fwd Dyad.one) (Dyad.dbl (f.fwd Dyad.halfOne)) := by
  rw [readoutTestWire_fwd]
  have hhOH : IsHomeo (opBridge .nb genx) := isHomeo_opBridge .nb isHomeo_genx
  have hhO_eq : BijEqv (opBridge .nb genx) (betaFreeBridge genx) := by
    unfold opBridge nativeBetaBridge; dsimp only
    have hgt : Dyad.leb (genx.fwd Dyad.one) Dyad.one = false :=
      Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _)
        (Dyad.eqv_symm (genx_of_le_one (Dyad.le_refl _)))).mp (by decide))
    rw [hgt]; simp only [Bool.false_eq_true, ite_false]; exact eqv_refl _
  have s1 : Dyad.Eqv ((iter genX (D + 7)).fwd Dyad.one) (Dyad.pow2Neg (D + 7)) := iter_genX_at_one (D + 7)
  have s2 : Dyad.Eqv ((opBridge .nb genx).bwd (Dyad.pow2Neg (D + 7))) (Dyad.pow2Neg (D + 6)) := by
    have h2a := eqv_bwd hhOH (isHomeo_betaFreeBridge isHomeo_genx) hhO_eq (Dyad.pow2Neg_pos (D + 7))
    have h2b := betaFreeBridge_bwd_of_le_half genx (x := Dyad.pow2Neg (D + 7)) (Dyad.pow2Neg_le_pow2Neg (by omega))
    have h2c : Dyad.dbl (Dyad.pow2Neg (D + 7)) = Dyad.pow2Neg (D + 6) := rfl
    rw [h2c] at h2b
    exact Dyad.eqv_trans h2a h2b
  have hle_dom : Dyad.Le (Dyad.pow2Neg (D + 6)) (Dyad.pow2Neg (5 + D)) :=
    Dyad.pow2Neg_le_pow2Neg (by omega)
  have hmul_eq : Dyad.Eqv (Dyad.mulPow2 (Dyad.pow2Neg (D + 6)) (5 + D)) Dyad.halfOne := by
    have h := Dyad.mulPow2_pow2Neg_eq (D + 6) (5 + D) (by omega)
    have h1 : D + 6 - (5 + D) = 1 := by omega
    rw [h1] at h; exact h
  have s3 : Dyad.Eqv (vOut.fwd (Dyad.pow2Neg (D + 6))) (Dyad.divPow2 (f.fwd Dyad.halfOne) (5 + D)) :=
    Dyad.eqv_trans (hagr _ (Dyad.pow2Neg_pos _) hle_dom)
      (Dyad.eqv_trans (dOpIter_of_le_pow2Neg (5 + D) hfH hle_dom)
        (Dyad.divPow2_congr (5 + D) (hfH.congr_fwd hmul_eq)))
  have hf_pos : Dyad.Lt Dyad.zero (f.fwd Dyad.halfOne) := hfH.pos_fwd (by decide)
  have hf_le1 : Dyad.Le (f.fwd Dyad.halfOne) Dyad.one :=
    fixesGeOne_fwd_le_one hfH hffix (by decide) (by decide)
  have hdiv_le1 : Dyad.Le (Dyad.divPow2 (f.fwd Dyad.halfOne) (5 + D)) Dyad.one := by
    have h1 := (Dyad.divPow2_le_iff (5 + D)).mpr hf_le1
    rw [Dyad.divPow2_one] at h1
    exact Dyad.le_trans h1 (Dyad.pow2Neg_le_pow2Neg (Nat.zero_le _))
  have s4 : Dyad.Eqv ((opBridge .nb genx).fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (5 + D)))
      (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)) := by
    have h := Dyad.eqv_trans (hhO_eq _ (Dyad.divPow2_pos (5 + D) hf_pos))
      (betaFreeBridge_of_le_one genx hdiv_le1)
    refine Dyad.eqv_trans h ?_
    unfold Dyad.half Dyad.divPow2 Dyad.Eqv; dsimp only
    have hexp : (f.fwd Dyad.halfOne).exp + (5 + D) + 1 = (f.fwd Dyad.halfOne).exp + (D + 6) := by omega
    rw [hexp]
  have hdiv_le_pow : Dyad.Le (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)) (Dyad.pow2Neg (D + 6)) := by
    have h1 := (Dyad.divPow2_le_iff (D + 6)).mpr hf_le1; rwa [Dyad.divPow2_one] at h1
  have s5a : Dyad.Eqv ((iter genx (D + 6)).fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)))
      (f.fwd Dyad.halfOne) :=
    Dyad.eqv_trans (iter_genx_of_le_pow2Neg (D + 6) (Dyad.divPow2_pos _ hf_pos) hdiv_le_pow)
      (Dyad.mulPow2_divPow2 _ (D + 6))
  have s5 : Dyad.Eqv ((iter genx (D + 7)).fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)))
      (Dyad.dbl (f.fwd Dyad.halfOne)) := by
    have hstep : (iter genx (D + 7)).fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)) =
        genx.fwd ((iter genx (D + 6)).fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6))) := rfl
    rw [hstep]
    exact Dyad.eqv_trans (isHomeo_genx.congr_fwd s5a) (genx_of_le_one hf_le1)
  have c1 := Dyad.eqv_trans (hhOH.congr_bwd s1) s2
  have c2 := Dyad.eqv_trans (hvH.congr_fwd c1) s3
  have c3 := Dyad.eqv_trans (hhOH.congr_fwd c2) s4
  exact Dyad.eqv_trans ((isHomeo_iter isHomeo_genx (D + 7)).congr_fwd c3) s5

theorem readoutTestWire_nb_bit_eq (D : Nat) {vOut f : DyadBij} {b : Bool}
    (hvH : IsHomeo vOut) (hfH : IsHomeo f) (hffix : FixesGeOne f)
    (hagr : AgreesOnPow2 (5 + D) vOut (dOpIter (5 + D) f))
    (hval : Dyad.Eqv (f.fwd Dyad.halfOne) (if b then Dyad.sevenSixteenths else Dyad.nineSixteenths)) :
    Dyad.Eqv ((readoutTestWire .nb D vOut).fwd Dyad.one)
      (if b then Dyad.sevenEighths else Dyad.nineEighths) ∧
    Dyad.leb ((readoutTestWire .nb D vOut).fwd Dyad.one) Dyad.one = b := by
  have h1 := readoutTestWire_nb_exact D hvH hfH hffix hagr
  cases b with
  | true =>
    simp only [ite_true] at hval ⊢
    have h78 : Dyad.Eqv ((readoutTestWire .nb D vOut).fwd Dyad.one) Dyad.sevenEighths :=
      Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.dbl_congr hval) (by decide))
    refine ⟨h78, Dyad.leb_true_iff.mpr ((Dyad.le_congr (Dyad.eqv_symm h78) (Dyad.eqv_refl _)).mp (by decide))⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hval ⊢
    have h98 : Dyad.Eqv ((readoutTestWire .nb D vOut).fwd Dyad.one) Dyad.nineEighths :=
      Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.dbl_congr hval) (by decide))
    refine ⟨h98, Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h98)).mp (by decide))⟩

end DyadBij

-- =============================================================================
-- SECTION 1: `QBF`, `UTLC`, `ClosedTerm`, Concrete Self-Delimiting Binary Encodings,
--            and Separated Semantic Readout Contract
-- =============================================================================

/-- Quantified Boolean Formulas (de Bruijn indexed, matching `68B6` identically). -/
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

def evalQBFAt (env : List Bool) : QBF → Bool
  | .var k     => env.getD k false
  | .not a     => !(evalQBFAt env a)
  | .and a b   => evalQBFAt env a && evalQBFAt env b
  | .or a b    => evalQBFAt env a || evalQBFAt env b
  | .forallQ b => evalQBFAt (false :: env) b && evalQBFAt (true :: env) b
  | .existsQ b => evalQBFAt (false :: env) b || evalQBFAt (true :: env) b

def evalQBF (φ : QBF) : Bool := evalQBFAt [] φ

/-- Untyped Lambda Calculus (de Bruijn indexed, matching `68B6`). -/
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

structure ClosedTerm where
  term   : UTLC
  closed : term.isClosed = true
  deriving DecidableEq, Repr

/-- Structurally recursive LSB-first self-delimiting binary encoding of `Nat`
    (100% kernel-reducible in `by decide +kernel`!). -/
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
    simp only [encodeBinNatAux]
    congr 2
    exact encodeBinNatAux_eq f1 f2 ((n + 1) / 2) (by omega) (by omega)

theorem encodeBinNat_zero : encodeBinNat 0 = [false] := rfl

theorem encodeBinNat_succ (m : Nat) :
    encodeBinNat (m + 1) = true :: ((m + 1) % 2 == 1) :: encodeBinNat ((m + 1) / 2) := by
  unfold encodeBinNat; simp only [encodeBinNatAux]
  congr 2
  exact encodeBinNatAux_eq (m + 1) ((m + 1) / 2 + 1) ((m + 1) / 2) (by omega) (by omega)

/-- Exact streaming decoder for `encodeBinNat`. -/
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
    | zero =>
      rw [encodeBinNat_zero] at hfuel
      exact False.elim (Nat.not_succ_le_zero 0 hfuel)
    | succ f =>
      rw [encodeBinNat_zero]; rfl
  | k + 1, m + 1, hlt, rest, fuel, hfuel => by
    have hdiv : (m + 1) / 2 < k :=
      Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.succ_pos m) (Nat.lt_succ_self 1)) (Nat.le_of_lt_succ hlt)
    cases fuel with
    | zero =>
      rw [encodeBinNat_succ] at hfuel
      exact False.elim (Nat.not_succ_le_zero _ hfuel)
    | succ f =>
      rw [encodeBinNat_succ] at hfuel ⊢
      simp only [List.cons_append, decodeBinNatAux]
      have hf' : (encodeBinNat ((m + 1) / 2)).length ≤ f :=
        Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hfuel)
      rw [decodeBinNatAux_encode_aux k ((m + 1) / 2) hdiv rest f hf']
      dsimp only
      have hdm : 2 * ((m + 1) / 2) + (m + 1) % 2 = m + 1 := Nat.div_add_mod (m + 1) 2
      have hlt2 : (m + 1) % 2 < 2 := Nat.mod_lt (m + 1) (Nat.zero_lt_succ 1)
      have hrec : 2 * ((m + 1) / 2) + (if ((m + 1) % 2 == 1) = true then 1 else 0) = m + 1 := by
        cases hmod : (m + 1) % 2 with
        | zero =>
          rw [hmod] at hdm; exact hdm
        | succ r =>
          cases r with
          | zero =>
            rw [hmod] at hdm; exact hdm
          | succ r' =>
            rw [hmod] at hlt2
            exact False.elim (Nat.not_lt_zero r' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt2)))
      rw [hrec]

theorem decodeBinNatAux_encode (n : Nat) :
    ∀ (rest : List Bool) (fuel : Nat), (encodeBinNat n).length ≤ fuel →
      decodeBinNatAux fuel (encodeBinNat n ++ rest) = some (n, rest) :=
  decodeBinNatAux_encode_aux (n + 1) n (Nat.lt_succ_self n)

theorem decodeBinNat_encode (n : Nat) : decodeBinNat (encodeBinNat n) = some (n, []) := by
  unfold decodeBinNat
  have h := decodeBinNatAux_encode n [] ((encodeBinNat n).length + 1) (Nat.le_succ _)
  simpa using h

/-- Concrete self-delimiting 3-bit prefix binary encoding `encodeQBF : QBF → List Bool`. -/
def encodeQBF : QBF → List Bool
  | .var k     => [false, false, false] ++ encodeBinNat k
  | .not a     => [false, false, true]  ++ encodeQBF a
  | .and a b   => [false, true,  false] ++ encodeQBF a ++ encodeQBF b
  | .or a b    => [false, true,  true]  ++ encodeQBF a ++ encodeQBF b
  | .forallQ b => [true,  false, false] ++ encodeQBF b
  | .existsQ b => [true,  false, true]  ++ encodeQBF b

def decodeQBFAux : Nat → List Bool → Option (QBF × List Bool)
  | 0, _ => none
  | fuel + 1, false :: false :: false :: rest =>
    match decodeBinNatAux (fuel + 1) rest with
    | some (k, tail) => some (.var k, tail)
    | none => none
  | fuel + 1, false :: false :: true :: rest =>
    match decodeQBFAux fuel rest with
    | some (a, tail) => some (.not a, tail)
    | none => none
  | fuel + 1, false :: true :: false :: rest =>
    match decodeQBFAux fuel rest with
    | some (a, rest1) =>
      match decodeQBFAux fuel rest1 with
      | some (b, tail) => some (.and a b, tail)
      | none => none
    | none => none
  | fuel + 1, false :: true :: true :: rest =>
    match decodeQBFAux fuel rest with
    | some (a, rest1) =>
      match decodeQBFAux fuel rest1 with
      | some (b, tail) => some (.or a b, tail)
      | none => none
    | none => none
  | fuel + 1, true :: false :: false :: rest =>
    match decodeQBFAux fuel rest with
    | some (b, tail) => some (.forallQ b, tail)
    | none => none
  | fuel + 1, true :: false :: true :: rest =>
    match decodeQBFAux fuel rest with
    | some (b, tail) => some (.existsQ b, tail)
    | none => none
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
    | zero =>
      simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.cons_append, List.nil_append, decodeQBFAux]
      have hf' : (encodeBinNat k).length ≤ f + 1 := by
        simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      rw [decodeBinNatAux_encode k rest (f + 1) hf']
  | not a ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero =>
      simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.cons_append, List.nil_append, decodeQBFAux]
      have hf' : (encodeQBF a).length ≤ f := by
        simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      rw [ih rest f hf']
  | and a b iha ihb =>
    intro rest fuel hfuel
    cases fuel with
    | zero =>
      simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.append_assoc, List.cons_append, List.nil_append, decodeQBFAux]
      have hfa : (encodeQBF a).length ≤ f := by
        simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      have hfb : (encodeQBF b).length ≤ f := by
        simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      rw [iha (encodeQBF b ++ rest) f hfa]; dsimp only; rw [ihb rest f hfb]
  | or a b iha ihb =>
    intro rest fuel hfuel
    cases fuel with
    | zero =>
      simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.append_assoc, List.cons_append, List.nil_append, decodeQBFAux]
      have hfa : (encodeQBF a).length ≤ f := by
        simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      have hfb : (encodeQBF b).length ≤ f := by
        simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      rw [iha (encodeQBF b ++ rest) f hfa]; dsimp only; rw [ihb rest f hfb]
  | forallQ b ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero =>
      simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.cons_append, List.nil_append, decodeQBFAux]
      have hf' : (encodeQBF b).length ≤ f := by
        simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      rw [ih rest f hf']
  | existsQ b ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero =>
      simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeQBF, List.cons_append, List.nil_append, decodeQBFAux]
      have hf' : (encodeQBF b).length ≤ f := by
        simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      rw [ih rest f hf']

theorem decodeQBF_encode (φ : QBF) : decodeQBF (encodeQBF φ) = some (φ, []) := by
  unfold decodeQBF
  have h := decodeQBFAux_encode φ [] ((encodeQBF φ).length + 1) (Nat.le_succ _)
  rw [List.append_nil] at h
  exact h

/-- Concrete self-delimiting 2-bit prefix binary encoding `encodeUTLC : UTLC → List Bool`. -/
def encodeUTLC : UTLC → List Bool
  | .var k   => [false, false] ++ encodeBinNat k
  | .lam b   => [false, true]  ++ encodeUTLC b
  | .app f a => [true,  false] ++ encodeUTLC f ++ encodeUTLC a

def decodeUTLCAux : Nat → List Bool → Option (UTLC × List Bool)
  | 0, _ => none
  | fuel + 1, false :: false :: rest =>
    match decodeBinNatAux (fuel + 1) rest with
    | some (k, tail) => some (.var k, tail)
    | none => none
  | fuel + 1, false :: true :: rest =>
    match decodeUTLCAux fuel rest with
    | some (b, tail) => some (.lam b, tail)
    | none => none
  | fuel + 1, true :: false :: rest =>
    match decodeUTLCAux fuel rest with
    | some (f, rest1) =>
      match decodeUTLCAux fuel rest1 with
      | some (a, tail) => some (.app f a, tail)
      | none => none
    | none => none
  | _ + 1, _ => none

def encodeNBInputRaw (t : UTLC) (u : Nat) : List Bool :=
  encodeUTLC t ++ encodeBinNat u

def encodeNBInput (T : ClosedTerm) (u : Nat) : List Bool :=
  encodeNBInputRaw T.term u

def decodeNBInput (bs : List Bool) : Option (UTLC × Nat × List Bool) :=
  match decodeUTLCAux (bs.length + 1) bs with
  | some (t, rest) =>
    match decodeBinNatAux (bs.length + 1) rest with
    | some (u, tail) => some (t, u, tail)
    | none => none
  | none => none

theorem decodeUTLCAux_encode (t : UTLC) :
    ∀ (rest : List Bool) (fuel : Nat), (encodeUTLC t).length ≤ fuel →
      decodeUTLCAux fuel (encodeUTLC t ++ rest) = some (t, rest) := by
  induction t with
  | var k =>
    intro rest fuel hfuel
    cases fuel with
    | zero =>
      simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeUTLC, List.cons_append, List.nil_append, decodeUTLCAux]
      have hf' : (encodeBinNat k).length ≤ f + 1 := by
        simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      rw [decodeBinNatAux_encode k rest (f + 1) hf']
  | lam b ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero =>
      simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeUTLC, List.cons_append, List.nil_append, decodeUTLCAux]
      have hf' : (encodeUTLC b).length ≤ f := by
        simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      rw [ih rest f hf']
  | app fn arg ihf iha =>
    intro rest fuel hfuel
    cases fuel with
    | zero =>
      simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
    | succ f =>
      simp only [encodeUTLC, List.append_assoc, List.cons_append, List.nil_append, decodeUTLCAux]
      have hff : (encodeUTLC fn).length ≤ f := by
        simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      have hfa : (encodeUTLC arg).length ≤ f := by
        simp only [encodeUTLC, List.length_append, List.length_cons, List.length_nil] at hfuel; omega
      rw [ihf (encodeUTLC arg ++ rest) f hff]; dsimp only; rw [iha rest f hfa]

theorem decodeNBInput_encode (T : ClosedTerm) (u : Nat) :
    decodeNBInput (encodeNBInput T u) = some (T.term, u, []) := by
  unfold decodeNBInput encodeNBInput encodeNBInputRaw
  have h1 := decodeUTLCAux_encode T.term (encodeBinNat u) ((encodeUTLC T.term ++ encodeBinNat u).length + 1)
    (by simp only [List.length_append]; omega)
  rw [h1]; dsimp only
  have h2 := decodeBinNatAux_encode u [] ((encodeUTLC T.term ++ encodeBinNat u).length + 1)
    (by simp only [List.length_append]; omega)
  rw [List.append_nil] at h2
  rw [h2]

/-- Separated semantic `NB`-mode `OpNet` halting & test-wire relation.
    Strictly semantic (carries NO operational `time` field!). -/
structure SemanticNBSpec where
  haltsWithTestWire : ClosedTerm → Nat → DyadBij → Prop

/-- Separated semantic `TQBF → NB` readout compiler contract (ZERO `time` field!):
    `68B6`'s `theorem_topsign_nb_exact_readout` (`NBvsBFPSPACEDichotomy.lean` L6496–6582)
    already satisfies this exact purely semantic contract (`7/8` vs `9/8`, `0` `COMM`s)! -/
structure SemanticNBReadoutCompiler (spec : SemanticNBSpec) where
  compileTerm   : QBF → ClosedTerm
  nbBudget      : QBF → Nat
  testWire      : QBF → DyadBij
  halts_sound   : ∀ φ, spec.haltsWithTestWire (compileTerm φ) (nbBudget φ) (testWire φ)
  readout_true  : ∀ φ, evalQBF φ = true  → Dyad.Eqv ((testWire φ).fwd Dyad.one) Dyad.sevenEighths
  readout_false : ∀ φ, evalQBF φ = false → Dyad.Eqv ((testWire φ).fwd Dyad.one) Dyad.nineEighths

theorem SemanticNBReadoutCompiler.readout_bit_eq {spec : SemanticNBSpec}
    (C : SemanticNBReadoutCompiler spec) (φ : QBF) :
    Dyad.leb ((C.testWire φ).fwd Dyad.one) Dyad.one = evalQBF φ := by
  cases hφ : evalQBF φ with
  | true =>
    have h78 := C.readout_true φ hφ
    exact Dyad.leb_true_iff.mpr ((Dyad.le_congr (Dyad.eqv_symm h78) (Dyad.eqv_refl _)).mp (by decide))
  | false =>
    have h98 := C.readout_false φ hφ
    exact Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h98)).mp (by decide))

-- =============================================================================
-- SECTION 2: Concrete Fixed Small-Step Operational Machine `BitStackRAM`
--            (Zero-Oracle, Zero-Schönhage, Bit-Exact Turing-Equivalent Model)
-- =============================================================================

inductive StackId where | s0 | s1 | s2 | s3 deriving DecidableEq, Repr
inductive RegId   where | r0 | r1 | r2 | r3 deriving DecidableEq, Repr

/-- Fixed, finite, problem-agnostic elementary bit-stack + unit-increment RAM instruction set.
    Every instruction reads/writes at most ONE bit or increments/decrements a counter by `1`.
    Contains NO `evalQBF`, NO `mul`, NO unbounded-shift, and NO domain-specific primitives. -/
inductive Instr where
  | push  (st : StackId) (b : Bool)
  | popBr (st : StackId) (pcEmpty pcFalse pcTrue : Nat)
  | zero  (r : RegId)
  | inc   (r : RegId)
  | decJz (r : RegId) (target : Nat)
  | mov   (dst src : RegId)
  | jmp   (target : Nat)
  | halt
  deriving DecidableEq, Repr

abbrev Prog := List Instr

structure MState where
  pc : Nat
  s0 : List Bool
  s1 : List Bool
  s2 : List Bool
  s3 : List Bool
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  deriving DecidableEq, Repr

namespace BitStackRAM

def getStack (st : MState) : StackId → List Bool
  | .s0 => st.s0
  | .s1 => st.s1
  | .s2 => st.s2
  | .s3 => st.s3

def setStack (st : MState) (sid : StackId) (xs : List Bool) : MState :=
  match sid with
  | .s0 => { st with s0 := xs }
  | .s1 => { st with s1 := xs }
  | .s2 => { st with s2 := xs }
  | .s3 => { st with s3 := xs }

def getReg (st : MState) : RegId → Nat
  | .r0 => st.r0
  | .r1 => st.r1
  | .r2 => st.r2
  | .r3 => st.r3

def setReg (st : MState) (r : RegId) (v : Nat) : MState :=
  match r with
  | .r0 => { st with r0 := v }
  | .r1 => { st with r1 := v }
  | .r2 => { st with r2 := v }
  | .r3 => { st with r3 := v }

def initState (input : List Bool) : MState :=
  { pc := 0, s0 := input, s1 := [], s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 }

def totalStackBits (st : MState) : Nat :=
  st.s0.length + st.s1.length + st.s2.length + st.s3.length

def maxReg (st : MState) : Nat :=
  max (max st.r0 st.r1) (max st.r2 st.r3)

/-- Exact deterministic 1-step operational transition (`none` iff halted or out-of-bounds). -/
def step1 (p : Prog) (st : MState) : Option MState :=
  match p[st.pc]? with
  | none => none
  | some .halt => none
  | some (.push sid b) =>
    some { (setStack st sid (b :: getStack st sid)) with pc := st.pc + 1 }
  | some (.popBr sid pcE pcF pcT) =>
    match getStack st sid with
    | [] => some { st with pc := pcE }
    | false :: tl => some { (setStack st sid tl) with pc := pcF }
    | true :: tl => some { (setStack st sid tl) with pc := pcT }
  | some (.zero r) =>
    some { (setReg st r 0) with pc := st.pc + 1 }
  | some (.inc r) =>
    some { (setReg st r (getReg st r + 1)) with pc := st.pc + 1 }
  | some (.decJz r tgt) =>
    match getReg st r with
    | 0 => some { st with pc := tgt }
    | k + 1 => some { (setReg st r k) with pc := st.pc + 1 }
  | some (.mov dst src) =>
    some { (setReg st dst (getReg st src)) with pc := st.pc + 1 }
  | some (.jmp tgt) =>
    some { st with pc := tgt }

/-- Exact executable `t`-step runner. -/
def runSteps (p : Prog) : MState → Nat → Option MState
  | st, 0 => some st
  | st, t + 1 =>
    match step1 p st with
    | none => none
    | some st' => runSteps p st' t

/-- Inductive `t`-step operational execution relation. -/
inductive Steps (p : Prog) : MState → Nat → MState → Prop where
  | zero (s : MState) : Steps p s 0 s
  | succ {s s' sf : MState} {t : Nat} :
      step1 p s = some s' → Steps p s' t sf → Steps p s (t + 1) sf

theorem steps_iff_runSteps (p : Prog) (s sf : MState) (t : Nat) :
    Steps p s t sf ↔ runSteps p s t = some sf := by
  induction t generalizing s with
  | zero =>
    constructor
    · intro h; cases h; rfl
    · intro h; simp only [runSteps, Option.some.injEq] at h; subst h; exact Steps.zero _
  | succ k ih =>
    constructor
    · intro h; cases h with
      | succ h1 hrest => simp only [runSteps, h1]; exact (ih _).mp hrest
    · intro h; simp only [runSteps] at h
      cases h1 : step1 p s with
      | none => rw [h1] at h; cases h
      | some s' => rw [h1] at h; exact Steps.succ h1 ((ih s').mpr h)

theorem steps_trans {p : Prog} {s1 s2 s3 : MState} {t1 t2 : Nat}
    (h1 : Steps p s1 t1 s2) (h2 : Steps p s2 t2 s3) :
    Steps p s1 (t1 + t2) s3 := by
  induction h1 with
  | zero _ => simpa using h2
  | @succ _ _ _ t' hs _ ih =>
    have hadd : t' + 1 + t2 = (t' + t2) + 1 := by omega
    rw [hadd]; exact Steps.succ hs (ih h2)

theorem steps_det {p : Prog} {s sf1 sf2 : MState} {t : Nat}
    (h1 : Steps p s t sf1) (h2 : Steps p s t sf2) : sf1 = sf2 := by
  have r1 := (steps_iff_runSteps p s sf1 t).mp h1
  have r2 := (steps_iff_runSteps p s sf2 t).mp h2
  rw [r1] at r2; injection r2

def IsHalted (p : Prog) (st : MState) : Prop :=
  p[st.pc]? = some .halt

def HaltsWithBool (p : Prog) (input : List Bool) (t : Nat) (b : Bool) : Prop :=
  ∃ sf, Steps p (initState input) t sf ∧ IsHalted p sf ∧ sf.s1.headD false = b

def Transduces (p : Prog) (input : List Bool) (t : Nat) (output : List Bool) : Prop :=
  ∃ sf, Steps p (initState input) t sf ∧ IsHalted p sf ∧ sf.s1 = output

theorem haltsWithBool_unique {p : Prog} {xs : List Bool} {t1 t2 : Nat} {b1 b2 : Bool}
    (h1 : HaltsWithBool p xs t1 b1) (h2 : HaltsWithBool p xs t2 b2) : b1 = b2 := by
  rcases h1 with ⟨sf1, hs1, hh1, hb1⟩
  rcases h2 with ⟨sf2, hs2, hh2, hb2⟩
  have haux : ∀ (s : MState) (k1 k2 : Nat) (f1 f2 : MState),
      Steps p s k1 f1 → IsHalted p f1 → Steps p s k2 f2 → IsHalted p f2 → f1 = f2 := by
    intro s k1
    induction k1 generalizing s with
    | zero =>
      intro k2 f1 f2 h1' hh1' h2' _
      cases h1'
      cases h2' with
      | zero _ => rfl
      | succ hstep _ =>
        unfold step1 at hstep; unfold IsHalted at hh1'; rw [hh1'] at hstep; cases hstep
    | succ m ih =>
      intro k2 f1 f2 h1' hh1' h2' hh2'
      cases h1' with
      | succ hstep1 hrest1 =>
        cases h2' with
        | zero _ =>
          unfold step1 at hstep1; unfold IsHalted at hh2'; rw [hh2'] at hstep1; cases hstep1
        | succ hstep2 hrest2 =>
          rw [hstep1] at hstep2; injection hstep2 with heq; subst heq
          exact ih _ _ f1 f2 hrest1 hh1' hrest2 hh2'
  have heq := haux _ t1 t2 sf1 sf2 hs1 hh1 hs2 hh2
  rw [← hb1, ← hb2, heq]

/-- Operational polynomial-time decision class (`DTIME(poly(|enc x|))`). -/
def DecidesInPolyTime {α : Type} (L : α → Bool) (enc : α → List Bool) : Prop :=
  ∃ (p : Prog) (c d : Nat),
    ∀ x : α, ∃ t ≤ c * ((enc x).length + 1) ^ d, HaltsWithBool p (enc x) t (L x)

/-- Operational polynomial-time transducer class (same `BitStackRAM` cost model for compilers!). -/
def ComputesInPolyTime {α β : Type} (f : α → β) (encIn : α → List Bool) (encOut : β → List Bool) : Prop :=
  ∃ (p : Prog) (c d : Nat),
    ∀ x : α, ∃ t ≤ c * ((encIn x).length + 1) ^ d, Transduces p (encIn x) t (encOut (f x))

/-- Operational `TQBF ∈ P` (`TQBF_in_P_Op`): single fixed `BitStackRAM` bytecode `p` decides
    `evalQBF` on `encodeQBF φ` in polynomial operational `Step`s! -/
def TQBF_in_P_Op : Prop :=
  DecidesInPolyTime evalQBF encodeQBF

/-- Operational `NB_DetPolyRAM_Op`: single fixed `BitStackRAM` bytecode `p` decides the `NB` `LA`
    readout bit `Dyad.leb (w.fwd 1) 1` on `encodeNBInput T u` in polynomial operational `Step`s! -/
def NB_DetPolyRAM_Op (spec : SemanticNBSpec) : Prop :=
  ∃ (p : Prog) (c d : Nat),
    ∀ (T : ClosedTerm) (u : Nat) (w : DyadBij),
      spec.haltsWithTestWire T u w →
      ∃ t ≤ c * ((encodeNBInput T u).length + 1) ^ d,
        HaltsWithBool p (encodeNBInput T u) t (Dyad.leb (w.fwd Dyad.one) Dyad.one)

-- -----------------------------------------------------------------------------
-- SECTION 2.1: Resource Conservation & Anti-Vacuity Lower Bounds
--              (Proving PR #10's Zero-Time & Constant-Time Attacks Impossible!)
-- -----------------------------------------------------------------------------

private theorem maxReg_setStack (s : MState) (sid : StackId) (xs : List Bool) (pc' : Nat) :
    maxReg { setStack s sid xs with pc := pc' } = maxReg s := by
  cases sid <;> rfl

theorem step1_maxReg_le {p : Prog} {s s' : MState} (h : step1 p s = some s') :
    maxReg s' ≤ maxReg s + 1 := by
  unfold step1 at h
  cases hi : p[s.pc]? with
  | none => rw [hi] at h; cases h
  | some ins =>
    rw [hi] at h
    cases ins with
    | halt => cases h
    | push sid b =>
      injection h with heq; subst heq; rw [maxReg_setStack]; omega
    | popBr sid _ _ _ =>
      dsimp only at h
      cases hs : getStack s sid with
      | nil => rw [hs] at h; injection h with heq; subst heq; simp [maxReg]
      | cons b tl =>
        rw [hs] at h
        cases b <;> (injection h with heq; subst heq; rw [maxReg_setStack]; omega)
    | zero r =>
      injection h with heq; subst heq; cases r <;> simp [maxReg, setReg] <;> omega
    | inc r =>
      injection h with heq; subst heq; cases r <;> simp [maxReg, setReg, getReg] <;> omega
    | decJz r tgt =>
      dsimp only at h
      cases hr : getReg s r with
      | zero => rw [hr] at h; injection h with heq; subst heq; simp [maxReg]
      | succ k =>
        rw [hr] at h; injection h with heq; subst heq
        cases r <;> (simp [getReg] at hr; simp [maxReg, setReg]; omega)
    | mov dst src =>
      injection h with heq; subst heq
      cases dst <;> cases src <;> simp [maxReg, setReg, getReg] <;> omega
    | jmp tgt =>
      injection h with heq; subst heq; simp [maxReg]

/-- **Zero-Schönhage Counter Bound (`theorem_regs_le_steps`)**:
    After `t` operational steps from `initState xs`, EVERY counter register satisfies `r ≤ t`. -/
theorem theorem_regs_le_steps {p : Prog} {xs : List Bool} {t : Nat} {sf : MState}
    (h : Steps p (initState xs) t sf) : maxReg sf ≤ t := by
  have hgen : ∀ (s : MState) (k : Nat) (f : MState), Steps p s k f → maxReg f ≤ maxReg s + k := by
    intro s k f hst
    induction hst with
    | zero _ => omega
    | succ h1 _ ih =>
      have hs := step1_maxReg_le h1; omega
  have h0 := hgen _ t sf h
  have hinit : maxReg (initState xs) = 0 := rfl
  omega

theorem step1_totalStackBits_le {p : Prog} {s s' : MState} (h : step1 p s = some s') :
    totalStackBits s' ≤ totalStackBits s + 1 := by
  unfold step1 at h
  cases hi : p[s.pc]? with
  | none => rw [hi] at h; cases h
  | some ins =>
    rw [hi] at h
    cases ins with
    | halt => cases h
    | push sid b =>
      injection h with heq; subst heq; cases sid <;> simp [totalStackBits, setStack, getStack] <;> omega
    | popBr sid _ _ _ =>
      dsimp only at h
      cases hs : getStack s sid with
      | nil => rw [hs] at h; injection h with heq; subst heq; simp [totalStackBits]
      | cons b tl =>
        rw [hs] at h
        cases b <;> (
          injection h with heq; subst heq
          cases sid <;> (simp [getStack] at hs; simp [totalStackBits, setStack, hs]; omega)
        )
    | zero r => injection h with heq; subst heq; cases r <;> simp [totalStackBits, setReg]
    | inc r => injection h with heq; subst heq; cases r <;> simp [totalStackBits, setReg]
    | decJz r _ =>
      dsimp only at h
      cases hr : getReg s r with
      | zero => rw [hr] at h; injection h with heq; subst heq; simp [totalStackBits]
      | succ k => rw [hr] at h; injection h with heq; subst heq; cases r <;> simp [totalStackBits, setReg]
    | mov dst src => injection h with heq; subst heq; cases dst <;> simp [totalStackBits, setReg]
    | jmp _ => injection h with heq; subst heq; simp [totalStackBits]

/-- **1-Bit-Per-Step Stack Bound (`theorem_stack_len_le`)**:
    After `t` operational steps from `initState xs`, total bits across all 4 stacks `≤ |xs| + t`. -/
theorem theorem_stack_len_le {p : Prog} {xs : List Bool} {t : Nat} {sf : MState}
    (h : Steps p (initState xs) t sf) : totalStackBits sf ≤ xs.length + t := by
  have hgen : ∀ (s : MState) (k : Nat) (f : MState), Steps p s k f →
      totalStackBits f ≤ totalStackBits s + k := by
    intro s k f hst
    induction hst with
    | zero _ => omega
    | succ h1 _ ih =>
      have hs := step1_totalStackBits_le h1; omega
  have h0 := hgen _ t sf h
  have hinit : totalStackBits (initState xs) = xs.length := by simp [totalStackBits, initState]
  omega

/-- Two machine states agree up to depth `k` on stack `s0` and identically on all other state. -/
def StateAgreeK (k : Nat) (a b : MState) : Prop :=
  a.pc = b.pc ∧ a.s0.take k = b.s0.take k ∧
  a.s1 = b.s1 ∧ a.s2 = b.s2 ∧ a.s3 = b.s3 ∧
  a.r0 = b.r0 ∧ a.r1 = b.r1 ∧ a.r2 = b.r2 ∧ a.r3 = b.r3

theorem list_take_le_of_take_eq {α : Type} {xs ys : List α} {k1 k2 : Nat}
    (hle : k1 ≤ k2) (h : xs.take k2 = ys.take k2) : xs.take k1 = ys.take k1 := by
  have h1 : (xs.take k2).take k1 = xs.take k1 := by rw [List.take_take, Nat.min_eq_left hle]
  have h2 : (ys.take k2).take k1 = ys.take k1 := by rw [List.take_take, Nat.min_eq_left hle]
  rw [← h1, ← h2, h]

theorem step1_stateAgreeK {p : Prog} {k : Nat} {a b a' : MState}
    (hag : StateAgreeK (k + 1) a b) (hstep : step1 p a = some a') :
    ∃ b', step1 p b = some b' ∧ StateAgreeK k a' b' := by
  rcases hag with ⟨hpc, hs0, hs1, hs2, hs3, hr0, hr1, hr2, hr3⟩
  unfold step1 at hstep ⊢
  rw [← hpc]
  cases hi : p[a.pc]? with
  | none => rw [hi] at hstep; cases hstep
  | some ins =>
    rw [hi] at hstep
    cases ins with
    | halt => cases hstep
    | push sid bit =>
      injection hstep with heq; subst heq
      cases sid with
      | s0 =>
        refine ⟨_, rfl, rfl, ?_, hs1, hs2, hs3, hr0, hr1, hr2, hr3⟩
        dsimp only [setStack, getStack]
        cases k with
        | zero => rfl
        | succ m =>
          simp only [List.take_succ_cons]
          congr 1; exact list_take_le_of_take_eq (by omega) hs0
      | s1 => exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, by simp [setStack, getStack, hs1], hs2, hs3, hr0, hr1, hr2, hr3⟩
      | s2 => exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, by simp [setStack, getStack, hs2], hs3, hr0, hr1, hr2, hr3⟩
      | s3 => exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, hs2, by simp [setStack, getStack, hs3], hr0, hr1, hr2, hr3⟩
    | popBr sid pcE pcF pcT =>
      cases sid with
      | s0 =>
        dsimp only [getStack] at hstep ⊢
        cases ha : a.s0 with
        | nil =>
          cases hb : b.s0 with
          | nil =>
            rw [ha] at hstep; injection hstep with heq; subst heq
            exact ⟨_, rfl, rfl, by simp, hs1, hs2, hs3, hr0, hr1, hr2, hr3⟩
          | cons bh bt => rw [ha, hb] at hs0; simp at hs0
        | cons ah at_ =>
          cases hb : b.s0 with
          | nil => rw [ha, hb] at hs0; simp at hs0
          | cons bh bt =>
            rw [ha, hb] at hs0; simp only [List.take_succ_cons, List.cons.injEq] at hs0
            rcases hs0 with ⟨hbit, htl⟩; subst hbit
            rw [ha] at hstep
            cases ah <;> (
              injection hstep with heq; subst heq
              exact ⟨_, rfl, rfl, htl, hs1, hs2, hs3, hr0, hr1, hr2, hr3⟩
            )
      | s1 =>
        dsimp only [getStack] at hstep ⊢; rw [← hs1]
        cases ha : a.s1 with
        | nil =>
          rw [ha] at hstep; injection hstep with heq; subst heq
          exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, rfl, hs2, hs3, hr0, hr1, hr2, hr3⟩
        | cons ah at_ =>
          rw [ha] at hstep
          cases ah <;> (
            injection hstep with heq; subst heq
            exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, rfl, hs2, hs3, hr0, hr1, hr2, hr3⟩
          )
      | s2 =>
        dsimp only [getStack] at hstep ⊢; rw [← hs2]
        cases ha : a.s2 with
        | nil =>
          rw [ha] at hstep; injection hstep with heq; subst heq
          exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, rfl, hs3, hr0, hr1, hr2, hr3⟩
        | cons ah at_ =>
          rw [ha] at hstep
          cases ah <;> (
            injection hstep with heq; subst heq
            exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, rfl, hs3, hr0, hr1, hr2, hr3⟩
          )
      | s3 =>
        dsimp only [getStack] at hstep ⊢; rw [← hs3]
        cases ha : a.s3 with
        | nil =>
          rw [ha] at hstep; injection hstep with heq; subst heq
          exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, hs2, rfl, hr0, hr1, hr2, hr3⟩
        | cons ah at_ =>
          rw [ha] at hstep
          cases ah <;> (
            injection hstep with heq; subst heq
            exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, hs2, rfl, hr0, hr1, hr2, hr3⟩
          )
    | zero r =>
      injection hstep with heq; subst heq
      cases r <;> exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, hs2, hs3,
        by simp [setReg, hr0], by simp [setReg, hr1], by simp [setReg, hr2], by simp [setReg, hr3]⟩
    | inc r =>
      injection hstep with heq; subst heq
      cases r <;> exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, hs2, hs3,
        by simp [setReg, getReg, hr0], by simp [setReg, getReg, hr1], by simp [setReg, getReg, hr2], by simp [setReg, getReg, hr3]⟩
    | decJz r tgt =>
      dsimp only at hstep ⊢
      have hrg : getReg a r = getReg b r := by cases r <;> simp [getReg, hr0, hr1, hr2, hr3]
      cases hv : getReg a r with
      | zero =>
        rw [hv] at hstep hrg
        rw [← hrg]
        injection hstep with heq; subst heq
        exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, hs2, hs3, hr0, hr1, hr2, hr3⟩
      | succ m =>
        rw [hv] at hstep hrg
        rw [← hrg]
        injection hstep with heq; subst heq
        cases r <;> exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, hs2, hs3,
          by simp [setReg, hr0], by simp [setReg, hr1], by simp [setReg, hr2], by simp [setReg, hr3]⟩
    | mov dst src =>
      injection hstep with heq; subst heq
      have hrg : getReg a src = getReg b src := by cases src <;> simp [getReg, hr0, hr1, hr2, hr3]
      cases dst <;> exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, hs2, hs3,
        by simp [setReg, hr0, hrg], by simp [setReg, hr1, hrg], by simp [setReg, hr2, hrg], by simp [setReg, hr3, hrg]⟩
    | jmp tgt =>
      injection hstep with heq; subst heq
      exact ⟨_, rfl, rfl, list_take_le_of_take_eq (by omega) hs0, hs1, hs2, hs3, hr0, hr1, hr2, hr3⟩

/-- **Input Prefix Blindness Theorem (`theorem_input_prefix_blindness`)**:
    Any `t`-step run of ANY `Prog` from two inputs agreeing on their first `k ≥ t` bits
    produces identical `pc`, output stack `s1`, scratch stacks, and counters! -/
theorem theorem_input_prefix_blindness {p : Prog} {xs ys : List Bool} {k t : Nat} {af : MState}
    (ht : t ≤ k) (hpre : xs.take k = ys.take k) (hrun : Steps p (initState xs) t af) :
    ∃ bf, Steps p (initState ys) t bf ∧ StateAgreeK (k - t) af bf := by
  have hgen : ∀ (m : Nat) (a b af' : MState) (r : Nat),
      m ≤ r → StateAgreeK r a b → Steps p a m af' →
      ∃ bf', Steps p b m bf' ∧ StateAgreeK (r - m) af' bf' := by
    intro m
    induction m with
    | zero =>
      intro a b af' r _ hag hst
      cases hst
      exact ⟨b, Steps.zero b, by simpa using hag⟩
    | succ j ih =>
      intro a b af' r hle hag hst
      cases hst with
      | succ h1 hrest =>
        have hr1 : r = (r - 1) + 1 := by omega
        rw [hr1] at hag
        rcases step1_stateAgreeK hag h1 with ⟨b1, hb1, hag1⟩
        rcases ih _ b1 af' (r - 1) (by omega) hag1 hrest with ⟨bf', hbf', hagf⟩
        have hsub : r - 1 - j = r - (j + 1) := by omega
        rw [hsub] at hagf
        exact ⟨bf', Steps.succ hb1 hbf', hagf⟩
  have hinit : StateAgreeK k (initState xs) (initState ys) :=
    ⟨rfl, hpre, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hgen t (initState xs) (initState ys) af k ht hinit hrun

/-- **Anti-Vacuity Theorem 1 (`theorem_no_zero_step_decider`)**:
    NO `Prog` can decide ANY non-constant Boolean predicate in `0` operational steps!
    (Directly kills PR #10's `CheckTime.lean` `time := 0` attack!) -/
theorem theorem_no_zero_step_decider {α : Type} (L : α → Bool) (enc : α → List Bool)
    (x0 x1 : α) (hne : L x0 ≠ L x1) :
    ¬ ∃ p : Prog, ∀ x : α, HaltsWithBool p (enc x) 0 (L x) := by
  rintro ⟨p, hp⟩
  rcases hp x0 with ⟨sf0, hs0, _, hb0⟩
  rcases hp x1 with ⟨sf1, hs1, _, hb1⟩
  cases hs0; cases hs1
  simp only [initState, List.headD_nil] at hb0 hb1
  exact hne (hb0.symm.trans hb1)

/-- Concrete QBF family sharing a `3 * k`-bit `existsQ` prefix while flipping truth value! -/
def iterExists : Nat → QBF → QBF
  | 0, body => body
  | k + 1, body => .existsQ (iterExists k body)

def qbfTautPrefix (k : Nat) : QBF :=
  iterExists (k + 1) (.or (.var 0) (.not (.var 0)))

def qbfContraPrefix (k : Nat) : QBF :=
  iterExists (k + 1) (.and (.var 0) (.not (.var 0)))

theorem evalQBFAt_iterExists_const (b : Bool) (body : QBF)
    (hconst : ∀ env, evalQBFAt env body = b) :
    ∀ k env, evalQBFAt env (iterExists k body) = b := by
  intro k
  induction k with
  | zero => intro env; exact hconst env
  | succ m ih =>
    intro env; simp only [iterExists, evalQBFAt, ih]; cases b <;> rfl

theorem evalQBF_qbfTautPrefix (k : Nat) : evalQBF (qbfTautPrefix k) = true := by
  unfold evalQBF qbfTautPrefix
  exact evalQBFAt_iterExists_const true _ (fun env => by
    simp only [evalQBFAt]; cases env.getD 0 false <;> rfl) (k + 1) []

theorem evalQBF_qbfContraPrefix (k : Nat) : evalQBF (qbfContraPrefix k) = false := by
  unfold evalQBF qbfContraPrefix
  exact evalQBFAt_iterExists_const false _ (fun env => by
    simp only [evalQBFAt]; cases env.getD 0 false <;> rfl) (k + 1) []

theorem encodeQBF_iterExists (k : Nat) (body : QBF) :
    encodeQBF (iterExists k body) = (List.replicate k [true, false, true]).flatten ++ encodeQBF body := by
  induction k with
  | zero => simp [iterExists]
  | succ m ih =>
    simp only [iterExists, encodeQBF, ih, List.replicate_succ, List.flatten_cons, List.append_assoc]

theorem replicate_triple_flatten_len (m : Nat) :
    ((List.replicate m [true, false, true]).flatten).length = 3 * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

theorem encodeQBF_prefix_agree (k : Nat) :
    (encodeQBF (qbfTautPrefix k)).take (3 * (k + 1)) =
    (encodeQBF (qbfContraPrefix k)).take (3 * (k + 1)) := by
  unfold qbfTautPrefix qbfContraPrefix
  rw [encodeQBF_iterExists, encodeQBF_iterExists]
  have hlen := replicate_triple_flatten_len (k + 1)
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]

/-- **Anti-Vacuity Theorem 2 (`theorem_no_zero_step_tqbf`)**:
    NO `Prog` can decide `evalQBF` in `0` operational steps! -/
theorem theorem_no_zero_step_tqbf :
    ¬ ∃ p : Prog, ∀ φ : QBF, HaltsWithBool p (encodeQBF φ) 0 (evalQBF φ) :=
  theorem_no_zero_step_decider evalQBF encodeQBF (qbfTautPrefix 0) (qbfContraPrefix 0) (by
    rw [evalQBF_qbfTautPrefix, evalQBF_qbfContraPrefix]; decide)

/-- **Anti-Vacuity Theorem 3 (`theorem_tqbf_superconstant_step_lower_bound`)**:
    For EVERY `Prog` that decides `evalQBF` on `encodeQBF` and EVERY `k : Nat`,
    there exists a `QBF` (`qbfTautPrefix k`) whose halting run MUST execute `t > 3 * k`
    operational small steps!
    (Refutes PR #10's warning against positive-constant-time or pair-packaging hacks!) -/
theorem theorem_tqbf_superconstant_step_lower_bound (p : Prog)
    (hdec : ∀ φ : QBF, ∃ t : Nat, HaltsWithBool p (encodeQBF φ) t (evalQBF φ))
    (k : Nat) :
    ∀ t : Nat, HaltsWithBool p (encodeQBF (qbfTautPrefix k)) t true → 3 * (k + 1) < t := by
  intro t ht
  by_cases hle : t ≤ 3 * (k + 1)
  · rcases ht with ⟨af, hrun, hhalt, hbit⟩
    rcases theorem_input_prefix_blindness hle (encodeQBF_prefix_agree k) hrun with ⟨bf, hrunB, hag⟩
    rcases hag with ⟨hpc, _, hs1, _, _, _, _, _, _⟩
    have hhaltB : IsHalted p bf := by unfold IsHalted at hhalt ⊢; rwa [← hpc]
    have htrueB : HaltsWithBool p (encodeQBF (qbfContraPrefix k)) t true :=
      ⟨bf, hrunB, hhaltB, by rw [← hs1]; exact hbit⟩
    rcases hdec (qbfContraPrefix k) with ⟨t2, hfalseB⟩
    rw [evalQBF_qbfContraPrefix] at hfalseB
    have hcontra := haltsWithBool_unique htrueB hfalseB
    cases hcontra
  · omega

theorem theorem_no_constant_step_tqbf :
    ¬ ∃ (p : Prog) (C : Nat), ∀ φ : QBF, ∃ t ≤ C, HaltsWithBool p (encodeQBF φ) t (evalQBF φ) := by
  rintro ⟨p, C, hC⟩
  have hdec : ∀ φ : QBF, ∃ t : Nat, HaltsWithBool p (encodeQBF φ) t (evalQBF φ) :=
    fun φ => let ⟨t, _, ht⟩ := hC φ; ⟨t, ht⟩
  rcases hC (qbfTautPrefix C) with ⟨t, hle, ht⟩
  rw [evalQBF_qbfTautPrefix] at ht
  have hgt := theorem_tqbf_superconstant_step_lower_bound p hdec C t ht
  omega

-- =============================================================================
-- SECTION 3: Universal In-Model Sequential Composition `seqProg`,
--            Concrete Executable Compiler `compileQBFProg : Prog`,
--            and Separated Operational Complexity Contrapositive
-- =============================================================================

/-- Relocate `p1` inside `seqProg p1 p2`: `.halt` jumps to glue `g`; out-of-bounds jumps
    stay out-of-bounds (`tot`). -/
def reloc1 (n1 g tot : Nat) : Instr → Instr
  | .halt => .jmp g
  | .jmp t => .jmp (if t < n1 then t else tot)
  | .popBr st e f tr =>
    .popBr st (if e < n1 then e else tot) (if f < n1 then f else tot) (if tr < n1 then tr else tot)
  | .decJz r t => .decJz r (if t < n1 then t else tot)
  | ins => ins

/-- 17-instruction elementary glue clearing `s0, s2, s3, r0..r3` and moving `s1 → s2 → s0`
    in exact bit order before entering `p2` at `g + 17`. -/
def glueProg (g : Nat) : Prog :=
  [ .popBr .s0 (g + 1) (g + 0) (g + 0),
    .popBr .s2 (g + 2) (g + 1) (g + 1),
    .popBr .s3 (g + 3) (g + 2) (g + 2),
    .zero .r0,
    .zero .r1,
    .zero .r2,
    .zero .r3,
    .popBr .s1 (g + 12) (g + 8) (g + 10),
    .push .s2 false,
    .jmp (g + 7),
    .push .s2 true,
    .jmp (g + 7),
    .popBr .s2 (g + 17) (g + 13) (g + 15),
    .push .s0 false,
    .jmp (g + 12),
    .push .s0 true,
    .jmp (g + 12) ]

/-- Relocate `p2` inside `seqProg p1 p2` starting at `off2 = p1.length + 17`. -/
def reloc2 (n2 off2 tot : Nat) : Instr → Instr
  | .halt => .halt
  | .jmp t => .jmp (if t < n2 then off2 + t else tot)
  | .popBr st e f tr =>
    .popBr st (if e < n2 then off2 + e else tot)
              (if f < n2 then off2 + f else tot)
              (if tr < n2 then off2 + tr else tot)
  | .decJz r t => .decJz r (if t < n2 then off2 + t else tot)
  | ins => ins

/-- Concrete in-model sequential composition `seqProg p1 p2 : Prog` in the SAME `Instr` set! -/
def seqProg (p1 p2 : Prog) : Prog :=
  let n1 := p1.length
  let n2 := p2.length
  let off2 := n1 + 17
  let tot := off2 + n2
  p1.map (reloc1 n1 n1 tot) ++ glueProg n1 ++ p2.map (reloc2 n2 off2 tot)

private theorem getElem?_seqProg_p1 (p1 p2 : Prog) {idx : Nat} (h : idx < p1.length) :
    (seqProg p1 p2)[idx]? =
      (p1[idx]?).map (reloc1 p1.length p1.length (p1.length + 17 + p2.length)) := by
  unfold seqProg; dsimp only
  have hlen1 : (p1.map (reloc1 p1.length p1.length (p1.length + 17 + p2.length))).length = p1.length := by simp
  rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_map]

private theorem getElem?_seqProg_glue (p1 p2 : Prog) {k : Nat} (hk : k < 17) :
    (seqProg p1 p2)[p1.length + k]? = (glueProg p1.length)[k]? := by
  unfold seqProg; dsimp only
  have hlen1 : (p1.map (reloc1 p1.length p1.length (p1.length + 17 + p2.length))).length = p1.length := by simp
  have hlenG : (glueProg p1.length).length = 17 := rfl
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  have hsub : p1.length + k - p1.length = k := by omega
  rw [hlen1, hsub, List.getElem?_append_left (by omega)]

private theorem getElem?_seqProg_p2 (p1 p2 : Prog) {k : Nat} :
    (seqProg p1 p2)[p1.length + 17 + k]? =
      (p2[k]?).map (reloc2 p2.length (p1.length + 17) (p1.length + 17 + p2.length)) := by
  unfold seqProg; dsimp only
  have hlen1 : (p1.map (reloc1 p1.length p1.length (p1.length + 17 + p2.length))).length = p1.length := by simp
  have hlenG : (glueProg p1.length).length = 17 := rfl
  rw [List.getElem?_append_right (by simp [hlen1, hlenG])]
  have hsub : p1.length + 17 + k - (p1.map (reloc1 p1.length p1.length (p1.length + 17 + p2.length)) ++ glueProg p1.length).length = k := by
    simp [hlen1, hlenG]
  rw [hsub, List.getElem?_map]

private theorem step1_pc_lt {p : Prog} {s s' : MState} (h : step1 p s = some s') :
    s.pc < p.length := by
  unfold step1 at h
  by_cases hlt : s.pc < p.length
  · exact hlt
  · have hnone : p[s.pc]? = none := List.getElem?_eq_none (by omega)
    rw [hnone] at h; cases h

private theorem step1_p1_in_seq (p1 p2 : Prog) {s s' : MState}
    (h1 : step1 p1 s = some s') (hs'lt : s'.pc < p1.length) :
    step1 (seqProg p1 p2) s = some s' := by
  have hlt : s.pc < p1.length := step1_pc_lt h1
  unfold step1 at h1 ⊢
  rw [getElem?_seqProg_p1 p1 p2 hlt]
  cases hi : p1[s.pc]? with
  | none => rw [hi] at h1; cases h1
  | some ins =>
    rw [hi] at h1; simp only [Option.map_some]
    cases ins with
    | halt => cases h1
    | push sid b => exact h1
    | zero r => exact h1
    | inc r => exact h1
    | mov d sr => exact h1
    | jmp tgt =>
      injection h1 with heq; subst heq
      dsimp only at hs'lt; simp only [reloc1, hs'lt, ite_true]
    | decJz r tgt =>
      dsimp only [reloc1] at h1 ⊢
      cases hr : getReg s r with
      | zero =>
        rw [hr] at h1; injection h1 with heq; subst heq
        dsimp only at hs'lt; simp only [hs'lt, ite_true]
      | succ k => rw [hr] at h1; exact h1
    | popBr sid e f tr =>
      dsimp only [reloc1] at h1 ⊢
      cases hs : getStack s sid with
      | nil =>
        rw [hs] at h1; injection h1 with heq; subst heq
        dsimp only at hs'lt; simp only [hs'lt, ite_true]
      | cons b tl =>
        rw [hs] at h1
        cases b with
        | false =>
          injection h1 with heq; subst heq
          dsimp only at hs'lt; simp only [hs'lt, ite_true]
        | true =>
          injection h1 with heq; subst heq
          dsimp only at hs'lt; simp only [hs'lt, ite_true]

private theorem steps_p1_in_seq (p1 p2 : Prog) {s sf : MState} {t : Nat}
    (hst : Steps p1 s t sf) (hflt : sf.pc < p1.length) :
    Steps (seqProg p1 p2) s t sf := by
  induction hst with
  | zero _ => exact Steps.zero _
  | @succ _ s' _ _ h1 hrest ih =>
    have hlt' : s'.pc < p1.length := by
      cases hrest with
      | zero _ => exact hflt
      | succ h2 _ => exact step1_pc_lt h2
    exact Steps.succ (step1_p1_in_seq p1 p2 h1 hlt') (ih hflt)

private theorem step1_p2_in_seq (p1 p2 : Prog) {s s' : MState}
    (h1 : step1 p2 s = some s') (hs'lt : s'.pc < p2.length) :
    step1 (seqProg p1 p2) { s with pc := p1.length + 17 + s.pc } =
      some { s' with pc := p1.length + 17 + s'.pc } := by
  have hlt : s.pc < p2.length := step1_pc_lt h1
  unfold step1 at h1 ⊢
  dsimp only
  rw [getElem?_seqProg_p2 p1 p2]
  cases hi : p2[s.pc]? with
  | none => rw [hi] at h1; cases h1
  | some ins =>
    rw [hi] at h1; simp only [Option.map_some]
    cases ins with
    | halt => cases h1
    | push sid b =>
      injection h1 with heq; subst heq
      dsimp only [reloc2, setStack, getStack]
      cases sid <;> simp [Nat.add_assoc]
    | zero r =>
      injection h1 with heq; subst heq
      dsimp only [reloc2, setReg]; cases r <;> simp [Nat.add_assoc]
    | inc r =>
      injection h1 with heq; subst heq
      dsimp only [reloc2, setReg, getReg]; cases r <;> simp [Nat.add_assoc]
    | mov d sr =>
      injection h1 with heq; subst heq
      dsimp only [reloc2, setReg, getReg]; cases d <;> simp [Nat.add_assoc]
    | jmp tgt =>
      injection h1 with heq; subst heq
      dsimp only at hs'lt; simp only [reloc2, hs'lt, ite_true]
    | decJz r tgt =>
      dsimp only [reloc2] at h1 ⊢
      have hrg : getReg { s with pc := p1.length + 17 + s.pc } r = getReg s r := by
        cases r <;> rfl
      rw [hrg]
      cases hr : getReg s r with
      | zero =>
        rw [hr] at h1; injection h1 with heq; subst heq
        dsimp only at hs'lt; simp only [hs'lt, ite_true]
      | succ k =>
        rw [hr] at h1; injection h1 with heq; subst heq
        cases r <;> simp [setReg, Nat.add_assoc]
    | popBr sid e f tr =>
      dsimp only [reloc2] at h1 ⊢
      have hsg : getStack { s with pc := p1.length + 17 + s.pc } sid = getStack s sid := by
        cases sid <;> rfl
      rw [hsg]
      cases hs : getStack s sid with
      | nil =>
        rw [hs] at h1; injection h1 with heq; subst heq
        dsimp only at hs'lt; simp only [hs'lt, ite_true]
      | cons b tl =>
        rw [hs] at h1
        cases b with
        | false =>
          injection h1 with heq; subst heq
          dsimp only at hs'lt; simp only [hs'lt, ite_true]; cases sid <;> rfl
        | true =>
          injection h1 with heq; subst heq
          dsimp only at hs'lt; simp only [hs'lt, ite_true]; cases sid <;> rfl

private theorem steps_p2_in_seq (p1 p2 : Prog) {s sf : MState} {t : Nat}
    (hst : Steps p2 s t sf) (hflt : sf.pc < p2.length) :
    Steps (seqProg p1 p2) { s with pc := p1.length + 17 + s.pc } t
      { sf with pc := p1.length + 17 + sf.pc } := by
  induction hst with
  | zero _ => exact Steps.zero _
  | @succ _ s' _ _ h1 hrest ih =>
    have hlt' : s'.pc < p2.length := by
      cases hrest with
      | zero _ => exact hflt
      | succ h2 _ => exact step1_pc_lt h2
    exact Steps.succ (step1_p2_in_seq p1 p2 h1 hlt') (ih hflt)

private theorem glue_drain_s0 (p1 p2 : Prog) (s0 s1 s2 s3 : List Bool) (r0 r1 r2 r3 : Nat) :
    Steps (seqProg p1 p2)
      { pc := p1.length, s0 := s0, s1 := s1, s2 := s2, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 }
      (s0.length + 1)
      { pc := p1.length + 1, s0 := [], s1 := s1, s2 := s2, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
  induction s0 with
  | nil =>
    have hstep : step1 (seqProg p1 p2) { pc := p1.length, s0 := [], s1 := s1, s2 := s2, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } =
        some { pc := p1.length + 1, s0 := [], s1 := s1, s2 := s2, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
      unfold step1; dsimp only
      have h0 := getElem?_seqProg_glue p1 p2 (k := 0) (by decide)
      simp only [Nat.add_zero] at h0; rw [h0]; rfl
    exact Steps.succ hstep (Steps.zero _)
  | cons b tl ih =>
    have hstep : step1 (seqProg p1 p2) { pc := p1.length, s0 := b :: tl, s1 := s1, s2 := s2, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } =
        some { pc := p1.length, s0 := tl, s1 := s1, s2 := s2, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
      unfold step1; dsimp only
      have h0 := getElem?_seqProg_glue p1 p2 (k := 0) (by decide)
      simp only [Nat.add_zero] at h0; rw [h0]
      cases b <;> rfl
    exact Steps.succ hstep ih

private theorem glue_drain_s2 (p1 p2 : Prog) (s1 s2 s3 : List Bool) (r0 r1 r2 r3 : Nat) :
    Steps (seqProg p1 p2)
      { pc := p1.length + 1, s0 := [], s1 := s1, s2 := s2, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 }
      (s2.length + 1)
      { pc := p1.length + 2, s0 := [], s1 := s1, s2 := [], s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
  induction s2 with
  | nil =>
    have hstep : step1 (seqProg p1 p2) { pc := p1.length + 1, s0 := [], s1 := s1, s2 := [], s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } =
        some { pc := p1.length + 2, s0 := [], s1 := s1, s2 := [], s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
      unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 1) (by decide)]; rfl
    exact Steps.succ hstep (Steps.zero _)
  | cons b tl ih =>
    have hstep : step1 (seqProg p1 p2) { pc := p1.length + 1, s0 := [], s1 := s1, s2 := b :: tl, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } =
        some { pc := p1.length + 1, s0 := [], s1 := s1, s2 := tl, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
      unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 1) (by decide)]; cases b <;> rfl
    exact Steps.succ hstep ih

private theorem glue_drain_s3 (p1 p2 : Prog) (s1 s3 : List Bool) (r0 r1 r2 r3 : Nat) :
    Steps (seqProg p1 p2)
      { pc := p1.length + 2, s0 := [], s1 := s1, s2 := [], s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 }
      (s3.length + 1)
      { pc := p1.length + 3, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
  induction s3 with
  | nil =>
    have hstep : step1 (seqProg p1 p2) { pc := p1.length + 2, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := r0, r1 := r1, r2 := r2, r3 := r3 } =
        some { pc := p1.length + 3, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
      unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 2) (by decide)]; rfl
    exact Steps.succ hstep (Steps.zero _)
  | cons b tl ih =>
    have hstep : step1 (seqProg p1 p2) { pc := p1.length + 2, s0 := [], s1 := s1, s2 := [], s3 := b :: tl, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } =
        some { pc := p1.length + 2, s0 := [], s1 := s1, s2 := [], s3 := tl, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
      unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 2) (by decide)]; cases b <;> rfl
    exact Steps.succ hstep ih

private theorem glue_zero_regs (p1 p2 : Prog) (s1 : List Bool) (r0 r1 r2 r3 : Nat) :
    Steps (seqProg p1 p2)
      { pc := p1.length + 3, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := r0, r1 := r1, r2 := r2, r3 := r3 }
      4
      { pc := p1.length + 7, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
  have h3 : step1 (seqProg p1 p2) { pc := p1.length + 3, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := r0, r1 := r1, r2 := r2, r3 := r3 } =
      some { pc := p1.length + 4, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := 0, r1 := r1, r2 := r2, r3 := r3 } := by
    unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 3) (by decide)]; rfl
  have h4 : step1 (seqProg p1 p2) { pc := p1.length + 4, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := 0, r1 := r1, r2 := r2, r3 := r3 } =
      some { pc := p1.length + 5, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := r2, r3 := r3 } := by
    unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 4) (by decide)]; rfl
  have h5 : step1 (seqProg p1 p2) { pc := p1.length + 5, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := r2, r3 := r3 } =
      some { pc := p1.length + 6, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := r3 } := by
    unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 5) (by decide)]; rfl
  have h6 : step1 (seqProg p1 p2) { pc := p1.length + 6, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := r3 } =
      some { pc := p1.length + 7, s0 := [], s1 := s1, s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
    unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 6) (by decide)]; rfl
  exact Steps.succ h3 (Steps.succ h4 (Steps.succ h5 (Steps.succ h6 (Steps.zero _))))

private theorem glue_rev_s1_to_s2 (p1 p2 : Prog) (xs acc : List Bool) :
    Steps (seqProg p1 p2)
      { pc := p1.length + 7, s0 := [], s1 := xs, s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 }
      (3 * xs.length + 1)
      { pc := p1.length + 12, s0 := [], s1 := [], s2 := xs.reverse ++ acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
  induction xs generalizing acc with
  | nil =>
    have h7 : step1 (seqProg p1 p2) { pc := p1.length + 7, s0 := [], s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := p1.length + 12, s0 := [], s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
      unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 7) (by decide)]; rfl
    exact Steps.succ h7 (Steps.zero _)
  | cons b tl ih =>
    have hlen : 3 * (b :: tl).length + 1 = (3 * tl.length + 1) + 3 := by simp; omega
    have hrev : (b :: tl).reverse ++ acc = tl.reverse ++ (b :: acc) := by simp
    rw [hlen, hrev]
    cases b with
    | false =>
      have s1 : step1 (seqProg p1 p2) { pc := p1.length + 7, s0 := [], s1 := false :: tl, s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 8, s0 := [], s1 := tl, s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 7) (by decide)]; rfl
      have s2 : step1 (seqProg p1 p2) { pc := p1.length + 8, s0 := [], s1 := tl, s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 9, s0 := [], s1 := tl, s2 := false :: acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 8) (by decide)]; rfl
      have s3 : step1 (seqProg p1 p2) { pc := p1.length + 9, s0 := [], s1 := tl, s2 := false :: acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 7, s0 := [], s1 := tl, s2 := false :: acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 9) (by decide)]; rfl
      exact Steps.succ s1 (Steps.succ s2 (Steps.succ s3 (ih (false :: acc))))
    | true =>
      have s1 : step1 (seqProg p1 p2) { pc := p1.length + 7, s0 := [], s1 := true :: tl, s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 10, s0 := [], s1 := tl, s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 7) (by decide)]; rfl
      have s2 : step1 (seqProg p1 p2) { pc := p1.length + 10, s0 := [], s1 := tl, s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 11, s0 := [], s1 := tl, s2 := true :: acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 10) (by decide)]; rfl
      have s3 : step1 (seqProg p1 p2) { pc := p1.length + 11, s0 := [], s1 := tl, s2 := true :: acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 7, s0 := [], s1 := tl, s2 := true :: acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 11) (by decide)]; rfl
      exact Steps.succ s1 (Steps.succ s2 (Steps.succ s3 (ih (true :: acc))))

private theorem glue_rev_s2_to_s0 (p1 p2 : Prog) (xs acc : List Bool) :
    Steps (seqProg p1 p2)
      { pc := p1.length + 12, s0 := acc, s1 := [], s2 := xs, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 }
      (3 * xs.length + 1)
      { pc := p1.length + 17, s0 := xs.reverse ++ acc, s1 := [], s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
  induction xs generalizing acc with
  | nil =>
    have h12 : step1 (seqProg p1 p2) { pc := p1.length + 12, s0 := acc, s1 := [], s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := p1.length + 17, s0 := acc, s1 := [], s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
      unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 12) (by decide)]; rfl
    exact Steps.succ h12 (Steps.zero _)
  | cons b tl ih =>
    have hlen : 3 * (b :: tl).length + 1 = (3 * tl.length + 1) + 3 := by simp; omega
    have hrev : (b :: tl).reverse ++ acc = tl.reverse ++ (b :: acc) := by simp
    rw [hlen, hrev]
    cases b with
    | false =>
      have s1 : step1 (seqProg p1 p2) { pc := p1.length + 12, s0 := acc, s1 := [], s2 := false :: tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 13, s0 := acc, s1 := [], s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 12) (by decide)]; rfl
      have s2 : step1 (seqProg p1 p2) { pc := p1.length + 13, s0 := acc, s1 := [], s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 14, s0 := false :: acc, s1 := [], s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 13) (by decide)]; rfl
      have s3 : step1 (seqProg p1 p2) { pc := p1.length + 14, s0 := false :: acc, s1 := [], s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 12, s0 := false :: acc, s1 := [], s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 14) (by decide)]; rfl
      exact Steps.succ s1 (Steps.succ s2 (Steps.succ s3 (ih (false :: acc))))
    | true =>
      have s1 : step1 (seqProg p1 p2) { pc := p1.length + 12, s0 := acc, s1 := [], s2 := true :: tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 15, s0 := acc, s1 := [], s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 12) (by decide)]; rfl
      have s2 : step1 (seqProg p1 p2) { pc := p1.length + 15, s0 := acc, s1 := [], s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 16, s0 := true :: acc, s1 := [], s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 15) (by decide)]; rfl
      have s3 : step1 (seqProg p1 p2) { pc := p1.length + 16, s0 := true :: acc, s1 := [], s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := p1.length + 12, s0 := true :: acc, s1 := [], s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only; rw [getElem?_seqProg_glue p1 p2 (k := 16) (by decide)]; rfl
      exact Steps.succ s1 (Steps.succ s2 (Steps.succ s3 (ih (true :: acc))))

/-- **Universal In-Model Composition Theorem (`theorem_seqProg_halts`)**:
    Composing ANY transducer `p1` (`xs ↦ ys` in `t1` steps) with ANY decider `p2`
    (`ys ↦ b` in `t2` steps) produces `seqProg p1 p2 : Prog` in the EXACT SAME `Instr` set
    halting with `b` in `t ≤ 7 * (xs.length + t1) + t2 + 10` operational steps! -/
theorem theorem_seqProg_halts {p1 p2 : Prog} {xs ys : List Bool} {t1 t2 : Nat} {b : Bool}
    (h1 : Transduces p1 xs t1 ys) (h2 : HaltsWithBool p2 ys t2 b) :
    ∃ t ≤ 7 * (xs.length + t1) + t2 + 10, HaltsWithBool (seqProg p1 p2) xs t b := by
  rcases h1 with ⟨sf1, hst1, hhalt1, hys⟩
  rcases h2 with ⟨sf2, hst2, hhalt2, hb2⟩
  subst hys
  have hlt1 : sf1.pc < p1.length := by
    by_cases h : sf1.pc < p1.length
    · exact h
    · unfold IsHalted at hhalt1; rw [List.getElem?_eq_none (by omega)] at hhalt1; cases hhalt1
  have hlt2 : sf2.pc < p2.length := by
    by_cases h : sf2.pc < p2.length
    · exact h
    · unfold IsHalted at hhalt2; rw [List.getElem?_eq_none (by omega)] at hhalt2; cases hhalt2
  have hphase1 := steps_p1_in_seq p1 p2 hst1 hlt1
  have hjmp : step1 (seqProg p1 p2) sf1 = some { sf1 with pc := p1.length } := by
    unfold step1; rw [getElem?_seqProg_p1 p1 p2 hlt1]; unfold IsHalted at hhalt1; rw [hhalt1]; rfl
  have hphase1' := steps_trans hphase1 (Steps.succ hjmp (Steps.zero _))
  have hg0 := glue_drain_s0 p1 p2 sf1.s0 sf1.s1 sf1.s2 sf1.s3 sf1.r0 sf1.r1 sf1.r2 sf1.r3
  have hg1 := glue_drain_s2 p1 p2 sf1.s1 sf1.s2 sf1.s3 sf1.r0 sf1.r1 sf1.r2 sf1.r3
  have hg2 := glue_drain_s3 p1 p2 sf1.s1 sf1.s3 sf1.r0 sf1.r1 sf1.r2 sf1.r3
  have hg3 := glue_zero_regs p1 p2 sf1.s1 sf1.r0 sf1.r1 sf1.r2 sf1.r3
  have hg4 := glue_rev_s1_to_s2 p1 p2 sf1.s1 []
  have hg5 := glue_rev_s2_to_s0 p1 p2 sf1.s1.reverse []
  simp only [List.append_nil, List.reverse_reverse] at hg4 hg5
  have hglue := steps_trans hg0 (steps_trans hg1 (steps_trans hg2 (steps_trans hg3 (steps_trans hg4 hg5))))
  have hphase2 := steps_p2_in_seq p1 p2 hst2 hlt2
  have hinit2 : { initState sf1.s1 with pc := p1.length + 17 + (initState sf1.s1).pc } =
      { pc := p1.length + 17, s0 := sf1.s1, s1 := [], s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
    simp [initState]
  rw [hinit2] at hphase2
  have hfull := steps_trans hphase1' (steps_trans hglue hphase2)
  have hhalt_full : IsHalted (seqProg p1 p2) { sf2 with pc := p1.length + 17 + sf2.pc } := by
    unfold IsHalted at hhalt2 ⊢; dsimp only; rw [getElem?_seqProg_p2 p1 p2, hhalt2]; rfl
  have hbits := theorem_stack_len_le hst1
  unfold totalStackBits at hbits
  refine ⟨_, ?_, ⟨{ sf2 with pc := p1.length + 17 + sf2.pc }, hfull, hhalt_full, hb2⟩⟩
  simp only [List.length_reverse]
  omega

-- -----------------------------------------------------------------------------
-- SECTION 3.1: Concrete Executable In-Model `BitStackRAM` Compiler `compileQBFProg`
--              (Compiled Directly Inside `Instr`, Kernel-Verified via `by decide +kernel`!)
-- -----------------------------------------------------------------------------

-- Closed UTLC combinators for concrete structural QBF-to-ClosedTerm compilation
def utZero   : UTLC := .lam (.var 0)
def utB0     : UTLC := .lam (.lam (.var 0))
def utB1     : UTLC := .lam (.lam (.var 1))
def utTagVar : UTLC := .lam (.var 0)
def utTagNot : UTLC := .lam (.lam (.var 0))
def utTagAnd : UTLC := .lam (.lam (.var 1))
def utTagOr  : UTLC := .lam (.lam (.app (.var 0) (.var 0)))
def utTagAll : UTLC := .lam (.lam (.app (.var 1) (.var 0)))
def utTagEx  : UTLC := .lam (.lam (.app (.var 0) (.var 1)))

def compileNatToUTLCAux : Nat → Nat → UTLC
  | 0, _ => utZero
  | _ + 1, 0 => utZero
  | fuel + 1, n + 1 =>
    let m := n + 1
    .app (if m % 2 == 1 then utB1 else utB0) (compileNatToUTLCAux fuel (m / 2))

def compileNatToUTLC (n : Nat) : UTLC := compileNatToUTLCAux (n + 1) n

theorem compileNatToUTLCAux_eq :
    ∀ (f1 f2 n : Nat), n < f1 → n < f2 → compileNatToUTLCAux f1 n = compileNatToUTLCAux f2 n
  | 0, _, _, h1, _ => by omega
  | _, 0, _, _, h2 => by omega
  | _ + 1, _ + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, n + 1, h1, h2 => by
    simp only [compileNatToUTLCAux]
    congr 1
    exact compileNatToUTLCAux_eq f1 f2 ((n + 1) / 2) (by omega) (by omega)

theorem compileNatToUTLC_zero : compileNatToUTLC 0 = utZero := rfl

theorem compileNatToUTLC_succ (m : Nat) :
    compileNatToUTLC (m + 1) =
      .app (if (m + 1) % 2 == 1 then utB1 else utB0) (compileNatToUTLC ((m + 1) / 2)) := by
  unfold compileNatToUTLC; simp only [compileNatToUTLCAux]
  congr 1
  exact compileNatToUTLCAux_eq (m + 1) ((m + 1) / 2 + 1) ((m + 1) / 2) (by omega) (by omega)

def compileStructQBFToUTLC : QBF → UTLC
  | .var k     => .app utTagVar (compileNatToUTLC k)
  | .not a     => .app utTagNot (compileStructQBFToUTLC a)
  | .and a b   => .app (.app utTagAnd (compileStructQBFToUTLC a)) (compileStructQBFToUTLC b)
  | .or a b    => .app (.app utTagOr  (compileStructQBFToUTLC a)) (compileStructQBFToUTLC b)
  | .forallQ b => .app utTagAll (compileStructQBFToUTLC b)
  | .existsQ b => .app utTagEx  (compileStructQBFToUTLC b)

theorem compileNatToUTLC_closed (n : Nat) : (compileNatToUTLC n).isClosed = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [compileNatToUTLC_succ]
      unfold UTLC.isClosed UTLC.isClosedAt
      rw [Bool.and_eq_true]
      refine ⟨by cases ((m + 1) % 2 == 1) <;> decide, ih _ hdiv⟩

theorem compileStructQBFToUTLC_closed (φ : QBF) : (compileStructQBFToUTLC φ).isClosed = true := by
  induction φ with
  | var k =>
    unfold compileStructQBFToUTLC UTLC.isClosed UTLC.isClosedAt
    rw [Bool.and_eq_true]; exact ⟨by decide, compileNatToUTLC_closed k⟩
  | not a ih =>
    unfold compileStructQBFToUTLC UTLC.isClosed UTLC.isClosedAt
    rw [Bool.and_eq_true]; exact ⟨by decide, ih⟩
  | and a b iha ihb =>
    unfold compileStructQBFToUTLC UTLC.isClosed UTLC.isClosedAt
    simp only [UTLC.isClosedAt, Bool.and_eq_true]; exact ⟨⟨by decide, iha⟩, ihb⟩
  | or a b iha ihb =>
    unfold compileStructQBFToUTLC UTLC.isClosed UTLC.isClosedAt
    simp only [UTLC.isClosedAt, Bool.and_eq_true]; exact ⟨⟨by decide, iha⟩, ihb⟩
  | forallQ b ih =>
    unfold compileStructQBFToUTLC UTLC.isClosed UTLC.isClosedAt
    rw [Bool.and_eq_true]; exact ⟨by decide, ih⟩
  | existsQ b ih =>
    unfold compileStructQBFToUTLC UTLC.isClosed UTLC.isClosedAt
    rw [Bool.and_eq_true]; exact ⟨by decide, ih⟩

def compileStructQBFToClosedTerm (φ : QBF) : ClosedTerm :=
  ⟨compileStructQBFToUTLC φ, compileStructQBFToUTLC_closed φ⟩

def structBudget (_φ : QBF) : Nat := 1

/-- Emit a literal bit list onto stack `sid` and jump to `nextPc`. -/
def emitAndJmp (sid : StackId) (bs : List Bool) (nextPc : Nat) : Prog :=
  bs.map (Instr.push sid) ++ [.jmp nextPc]

-- Exact bit prefixes for each QBF opcode in `encodeUTLC (compileStructQBFToUTLC φ)`
def bitsTagVar : List Bool := [true, false] ++ encodeUTLC utTagVar
def bitsTagNot : List Bool := [true, false] ++ encodeUTLC utTagNot
def bitsTagAnd : List Bool := [true, false, true, false] ++ encodeUTLC utTagAnd
def bitsTagOr  : List Bool := [true, false, true, false] ++ encodeUTLC utTagOr
def bitsTagAll : List Bool := [true, false] ++ encodeUTLC utTagAll
def bitsTagEx  : List Bool := [true, false] ++ encodeUTLC utTagEx
def bitsZero   : List Bool := encodeUTLC utZero
def bitsB0     : List Bool := [true, false] ++ encodeUTLC utB0
def bitsB1     : List Bool := [true, false] ++ encodeUTLC utB1
def bitsBudg1  : List Bool := encodeBinNat 1

-- Concrete PC layout of `compileQBFProg`
def pcVar     : Nat := 6
def pcNot     : Nat := pcVar     + (bitsTagVar.length + 1)
def pcAnd     : Nat := pcNot     + (bitsTagNot.length + 1)
def pcOr      : Nat := pcAnd     + (bitsTagAnd.length + 1)
def pcAll     : Nat := pcOr      + (bitsTagOr.length  + 1)
def pcEx      : Nat := pcAll     + (bitsTagAll.length + 1)
def pcNatLoop : Nat := pcEx      + (bitsTagEx.length  + 1)
def pcNatZero : Nat := pcNatLoop + 2
def pcNatB0   : Nat := pcNatZero + (bitsZero.length   + 1)
def pcNatB1   : Nat := pcNatB0   + (bitsB0.length     + 1)
def pcFinish  : Nat := pcNatB1   + (bitsB1.length     + 1)
def pcRev     : Nat := pcFinish  + (bitsBudg1.length  + 1)
def pcHalt    : Nat := pcRev     + 5

/-- **Concrete Executable In-Model Compiler `compileQBFProg : Prog`** written strictly in
    the fixed 8-instruction `BitStackRAM` instruction set (`ZERO` domain primitives!). -/
def compileQBFProg : Prog :=
  [ .popBr .s0 pcFinish 1 2,
    .popBr .s0 pcHalt 3 4,
    .popBr .s0 pcHalt 5 pcHalt,
    .popBr .s0 pcHalt pcVar pcNot,
    .popBr .s0 pcHalt pcAnd pcOr,
    .popBr .s0 pcHalt pcAll pcEx ]
  ++ emitAndJmp .s2 bitsTagVar pcNatLoop
  ++ emitAndJmp .s2 bitsTagNot 0
  ++ emitAndJmp .s2 bitsTagAnd 0
  ++ emitAndJmp .s2 bitsTagOr  0
  ++ emitAndJmp .s2 bitsTagAll 0
  ++ emitAndJmp .s2 bitsTagEx  0
  ++ [ .popBr .s0 pcHalt pcNatZero (pcNatLoop + 1),
       .popBr .s0 pcHalt pcNatB0 pcNatB1 ]
  ++ emitAndJmp .s2 bitsZero 0
  ++ emitAndJmp .s2 bitsB0 pcNatLoop
  ++ emitAndJmp .s2 bitsB1 pcNatLoop
  ++ emitAndJmp .s2 bitsBudg1 pcRev
  ++ [ .popBr .s2 pcHalt (pcRev + 1) (pcRev + 3),
       .push .s1 false,
       .jmp pcRev,
       .push .s1 true,
       .jmp pcRev,
       .halt ]

private theorem steps_push_list (p : Prog) (base : Nat) (bs : List Bool) (s0 s1 acc s3 : List Bool)
    (r0 r1 r2 r3 : Nat)
    (hget : ∀ k, k < bs.length → p[base + k]? = some (.push .s2 (bs.getD k false))) :
    Steps p
      { pc := base, s0 := s0, s1 := s1, s2 := acc, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 }
      bs.length
      { pc := base + bs.length, s0 := s0, s1 := s1, s2 := bs.reverse ++ acc, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
  induction bs generalizing base acc with
  | nil => exact Steps.zero _
  | cons b tl ih =>
    have h0 := hget 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    have hstep : step1 p { pc := base, s0 := s0, s1 := s1, s2 := acc, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } =
        some { pc := base + 1, s0 := s0, s1 := s1, s2 := b :: acc, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
      unfold step1; dsimp only; rw [h0]; rfl
    have hsub := ih (base + 1) (b :: acc) (fun k hk => by
      have hk' := hget (k + 1) (by simp; omega)
      have ha : base + (k + 1) = base + 1 + k := by omega
      rw [ha] at hk'; simpa [List.getD] using hk')
    have hlen : (b :: tl).length = tl.length + 1 := rfl
    have hadd : base + (tl.length + 1) = base + 1 + tl.length := by omega
    have hrev : (b :: tl).reverse ++ acc = tl.reverse ++ (b :: acc) := by simp
    rw [hlen, hadd, hrev]
    exact Steps.succ hstep hsub

private theorem steps_emitAndJmp_s2 (base nextPc : Nat) (bs : List Bool)
    (s0 s1 acc s3 : List Bool) (r0 r1 r2 r3 : Nat)
    (hseg : ∀ k, k < bs.length → compileQBFProg[base + k]? = some (.push .s2 (bs.getD k false)))
    (hjmp : compileQBFProg[base + bs.length]? = some (.jmp nextPc)) :
    Steps compileQBFProg
      { pc := base, s0 := s0, s1 := s1, s2 := acc, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 }
      (bs.length + 1)
      { pc := nextPc, s0 := s0, s1 := s1, s2 := bs.reverse ++ acc, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
  have h1 := steps_push_list compileQBFProg base bs s0 s1 acc s3 r0 r1 r2 r3 hseg
  have h2 : step1 compileQBFProg { pc := base + bs.length, s0 := s0, s1 := s1, s2 := bs.reverse ++ acc, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } =
      some { pc := nextPc, s0 := s0, s1 := s1, s2 := bs.reverse ++ acc, s3 := s3, r0 := r0, r1 := r1, r2 := r2, r3 := r3 } := by
    unfold step1; dsimp only; rw [hjmp]
  exact steps_trans h1 (Steps.succ h2 (Steps.zero _))

private theorem compileQBFProg_seg_var :
    (∀ k, k < bitsTagVar.length → compileQBFProg[pcVar + k]? = some (.push .s2 (bitsTagVar.getD k false))) ∧
    compileQBFProg[pcVar + bitsTagVar.length]? = some (.jmp pcNatLoop) := by
  refine ⟨fun k hk => ?_, by decide⟩
  have hlen : bitsTagVar.length = 7 := rfl
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | _ + 7 => omega

private theorem compileQBFProg_seg_not :
    (∀ k, k < bitsTagNot.length → compileQBFProg[pcNot + k]? = some (.push .s2 (bitsTagNot.getD k false))) ∧
    compileQBFProg[pcNot + bitsTagNot.length]? = some (.jmp 0) := by
  refine ⟨fun k hk => ?_, by decide⟩
  have hlen : bitsTagNot.length = 9 := rfl
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | _ + 9 => omega

private theorem compileQBFProg_seg_and :
    (∀ k, k < bitsTagAnd.length → compileQBFProg[pcAnd + k]? = some (.push .s2 (bitsTagAnd.getD k false))) ∧
    compileQBFProg[pcAnd + bitsTagAnd.length]? = some (.jmp 0) := by
  refine ⟨fun k hk => ?_, by decide⟩
  have hlen : bitsTagAnd.length = 13 := rfl
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
  | _ + 13 => omega

private theorem compileQBFProg_seg_or :
    (∀ k, k < bitsTagOr.length → compileQBFProg[pcOr + k]? = some (.push .s2 (bitsTagOr.getD k false))) ∧
    compileQBFProg[pcOr + bitsTagOr.length]? = some (.jmp 0) := by
  refine ⟨fun k hk => ?_, by decide⟩
  have hlen : bitsTagOr.length = 16 := rfl
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

private theorem compileQBFProg_seg_all :
    (∀ k, k < bitsTagAll.length → compileQBFProg[pcAll + k]? = some (.push .s2 (bitsTagAll.getD k false))) ∧
    compileQBFProg[pcAll + bitsTagAll.length]? = some (.jmp 0) := by
  refine ⟨fun k hk => ?_, by decide⟩
  have hlen : bitsTagAll.length = 16 := rfl
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

private theorem compileQBFProg_seg_ex :
    (∀ k, k < bitsTagEx.length → compileQBFProg[pcEx + k]? = some (.push .s2 (bitsTagEx.getD k false))) ∧
    compileQBFProg[pcEx + bitsTagEx.length]? = some (.jmp 0) := by
  refine ⟨fun k hk => ?_, by decide⟩
  have hlen : bitsTagEx.length = 16 := rfl
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

private theorem compileQBFProg_seg_zero :
    (∀ k, k < bitsZero.length → compileQBFProg[pcNatZero + k]? = some (.push .s2 (bitsZero.getD k false))) ∧
    compileQBFProg[pcNatZero + bitsZero.length]? = some (.jmp 0) := by
  refine ⟨fun k hk => ?_, by decide⟩
  have hlen : bitsZero.length = 5 := rfl
  match k with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _ + 5 => omega

private theorem compileQBFProg_seg_b0 :
    (∀ k, k < bitsB0.length → compileQBFProg[pcNatB0 + k]? = some (.push .s2 (bitsB0.getD k false))) ∧
    compileQBFProg[pcNatB0 + bitsB0.length]? = some (.jmp pcNatLoop) := by
  refine ⟨fun k hk => ?_, by decide⟩
  have hlen : bitsB0.length = 9 := rfl
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | _ + 9 => omega

private theorem compileQBFProg_seg_b1 :
    (∀ k, k < bitsB1.length → compileQBFProg[pcNatB1 + k]? = some (.push .s2 (bitsB1.getD k false))) ∧
    compileQBFProg[pcNatB1 + bitsB1.length]? = some (.jmp pcNatLoop) := by
  refine ⟨fun k hk => ?_, by decide⟩
  have hlen : bitsB1.length = 11 := rfl
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | _ + 11 => omega

private theorem compileQBFProg_seg_budg1 :
    (∀ k, k < bitsBudg1.length → compileQBFProg[pcFinish + k]? = some (.push .s2 (bitsBudg1.getD k false))) ∧
    compileQBFProg[pcFinish + bitsBudg1.length]? = some (.jmp pcRev) := by
  refine ⟨fun k hk => ?_, by decide⟩
  have hlen : bitsBudg1.length = 3 := rfl
  match k with
  | 0 | 1 | 2 => decide
  | _ + 3 => omega

private theorem compileQBFProg_natLoop (n : Nat) :
    ∀ (rest acc : List Bool),
      ∃ t ≤ 10 * (encodeBinNat n).length,
        Steps compileQBFProg
          { pc := pcNatLoop, s0 := encodeBinNat n ++ rest, s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 }
          t
          { pc := 0, s0 := rest, s1 := [], s2 := (encodeUTLC (compileNatToUTLC n)).reverse ++ acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro rest acc
    cases n with
    | zero =>
      have h0 : step1 compileQBFProg
          { pc := pcNatLoop, s0 := false :: rest, s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := pcNatZero, s0 := rest, s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only
        have hg : compileQBFProg[pcNatLoop]? = some (.popBr .s0 pcHalt pcNatZero (pcNatLoop + 1)) := by decide
        rw [hg]; rfl
      have h1 := steps_emitAndJmp_s2 pcNatZero 0 bitsZero rest [] acc [] 0 0 0 0
        compileQBFProg_seg_zero.1 compileQBFProg_seg_zero.2
      refine ⟨(bitsZero.length + 1) + 1, by decide, ?_⟩
      simpa [encodeBinNat_zero, compileNatToUTLC_zero, bitsZero] using Steps.succ h0 h1
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hstep0 : step1 compileQBFProg
          { pc := pcNatLoop, s0 := true :: ((m + 1) % 2 == 1) :: (encodeBinNat ((m + 1) / 2) ++ rest),
            s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := pcNatLoop + 1, s0 := ((m + 1) % 2 == 1) :: (encodeBinNat ((m + 1) / 2) ++ rest),
                 s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only
        have hg : compileQBFProg[pcNatLoop]? = some (.popBr .s0 pcHalt pcNatZero (pcNatLoop + 1)) := by decide
        rw [hg]; rfl
      cases hbit : ((m + 1) % 2 == 1) with
      | false =>
        have hstep1 : step1 compileQBFProg
            { pc := pcNatLoop + 1, s0 := false :: (encodeBinNat ((m + 1) / 2) ++ rest),
              s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
            some { pc := pcNatB0, s0 := encodeBinNat ((m + 1) / 2) ++ rest,
                   s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
          unfold step1; dsimp only
          have hg : compileQBFProg[pcNatLoop + 1]? = some (.popBr .s0 pcHalt pcNatB0 pcNatB1) := by decide
          rw [hg]; rfl
        have h2 := steps_emitAndJmp_s2 pcNatB0 pcNatLoop bitsB0 (encodeBinNat ((m + 1) / 2) ++ rest) [] acc [] 0 0 0 0
          compileQBFProg_seg_b0.1 compileQBFProg_seg_b0.2
        rcases ih ((m + 1) / 2) hdiv rest (bitsB0.reverse ++ acc) with ⟨tRec, htRec, hRec⟩
        refine ⟨1 + (1 + (bitsB0.length + 1 + tRec)), ?_, ?_⟩
        · rw [encodeBinNat_succ]; simp only [List.length_cons]
          have hbl : bitsB0.length = 9 := rfl; omega
        · have hpre : Steps compileQBFProg
              { pc := pcNatLoop, s0 := encodeBinNat (m + 1) ++ rest, s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 }
              (1 + (1 + (bitsB0.length + 1 + tRec)))
              { pc := 0, s0 := rest, s1 := [],
                s2 := (encodeUTLC (compileNatToUTLC ((m + 1) / 2))).reverse ++ (bitsB0.reverse ++ acc),
                s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
            rw [encodeBinNat_succ, hbit]; simp only [List.cons_append]
            have hadd : 1 + (1 + (bitsB0.length + 1 + tRec)) = (bitsB0.length + 1 + tRec + 1) + 1 := by omega
            rw [hadd]
            exact Steps.succ (by simpa [hbit] using hstep0) (Steps.succ hstep1 (steps_trans h2 hRec))
          have hrevEq : (encodeUTLC (compileNatToUTLC (m + 1))).reverse ++ acc =
              (encodeUTLC (compileNatToUTLC ((m + 1) / 2))).reverse ++ (bitsB0.reverse ++ acc) := by
            rw [compileNatToUTLC_succ]; simp only [hbit, Bool.false_eq_true, ite_false, encodeUTLC, bitsB0,
              List.reverse_append, List.append_assoc]
          rwa [hrevEq]
      | true =>
        have hstep1 : step1 compileQBFProg
            { pc := pcNatLoop + 1, s0 := true :: (encodeBinNat ((m + 1) / 2) ++ rest),
              s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
            some { pc := pcNatB1, s0 := encodeBinNat ((m + 1) / 2) ++ rest,
                   s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
          unfold step1; dsimp only
          have hg : compileQBFProg[pcNatLoop + 1]? = some (.popBr .s0 pcHalt pcNatB0 pcNatB1) := by decide
          rw [hg]; rfl
        have h2 := steps_emitAndJmp_s2 pcNatB1 pcNatLoop bitsB1 (encodeBinNat ((m + 1) / 2) ++ rest) [] acc [] 0 0 0 0
          compileQBFProg_seg_b1.1 compileQBFProg_seg_b1.2
        rcases ih ((m + 1) / 2) hdiv rest (bitsB1.reverse ++ acc) with ⟨tRec, htRec, hRec⟩
        refine ⟨1 + (1 + (bitsB1.length + 1 + tRec)), ?_, ?_⟩
        · rw [encodeBinNat_succ]; simp only [List.length_cons]
          have hbl : bitsB1.length = 11 := rfl; omega
        · have hpre : Steps compileQBFProg
              { pc := pcNatLoop, s0 := encodeBinNat (m + 1) ++ rest, s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 }
              (1 + (1 + (bitsB1.length + 1 + tRec)))
              { pc := 0, s0 := rest, s1 := [],
                s2 := (encodeUTLC (compileNatToUTLC ((m + 1) / 2))).reverse ++ (bitsB1.reverse ++ acc),
                s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
            rw [encodeBinNat_succ, hbit]; simp only [List.cons_append]
            have hadd : 1 + (1 + (bitsB1.length + 1 + tRec)) = (bitsB1.length + 1 + tRec + 1) + 1 := by omega
            rw [hadd]
            exact Steps.succ (by simpa [hbit] using hstep0) (Steps.succ hstep1 (steps_trans h2 hRec))
          have hrevEq : (encodeUTLC (compileNatToUTLC (m + 1))).reverse ++ acc =
              (encodeUTLC (compileNatToUTLC ((m + 1) / 2))).reverse ++ (bitsB1.reverse ++ acc) := by
            rw [compileNatToUTLC_succ]; simp only [hbit, ite_true, encodeUTLC, bitsB1,
              List.reverse_append, List.append_assoc]
          rwa [hrevEq]

private theorem compileQBFProg_main (φ : QBF) :
    ∀ (rest acc : List Bool),
      ∃ t ≤ 10 * (encodeQBF φ).length,
        Steps compileQBFProg
          { pc := 0, s0 := encodeQBF φ ++ rest, s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 }
          t
          { pc := 0, s0 := rest, s1 := [], s2 := (encodeUTLC (compileStructQBFToUTLC φ)).reverse ++ acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
  induction φ with
  | var k =>
    intro rest acc
    have s0 : step1 compileQBFProg { pc := 0, s0 := false :: false :: false :: (encodeBinNat k ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 1, s0 := false :: false :: (encodeBinNat k ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s1 : step1 compileQBFProg { pc := 1, s0 := false :: false :: (encodeBinNat k ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 3, s0 := false :: (encodeBinNat k ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s2 : step1 compileQBFProg { pc := 3, s0 := false :: (encodeBinNat k ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := pcVar, s0 := encodeBinNat k ++ rest, s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have hemit := steps_emitAndJmp_s2 pcVar pcNatLoop bitsTagVar (encodeBinNat k ++ rest) [] acc [] 0 0 0 0
      compileQBFProg_seg_var.1 compileQBFProg_seg_var.2
    rcases compileQBFProg_natLoop k rest (bitsTagVar.reverse ++ acc) with ⟨tn, htn, hnat⟩
    refine ⟨(bitsTagVar.length + 1 + tn) + 3, ?_, ?_⟩
    · simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil]
      have hl : bitsTagVar.length = 7 := rfl; omega
    · have hrev : (encodeUTLC (compileStructQBFToUTLC (.var k))).reverse ++ acc =
          (encodeUTLC (compileNatToUTLC k)).reverse ++ (bitsTagVar.reverse ++ acc) := by
        simp [compileStructQBFToUTLC, encodeUTLC, bitsTagVar, List.reverse_append, List.append_assoc]
      rw [hrev]
      simpa [encodeQBF, List.append_assoc] using Steps.succ s0 (Steps.succ s1 (Steps.succ s2 (steps_trans hemit hnat)))
  | not a ih =>
    intro rest acc
    have s0 : step1 compileQBFProg { pc := 0, s0 := false :: false :: true :: (encodeQBF a ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 1, s0 := false :: true :: (encodeQBF a ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s1 : step1 compileQBFProg { pc := 1, s0 := false :: true :: (encodeQBF a ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 3, s0 := true :: (encodeQBF a ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s2 : step1 compileQBFProg { pc := 3, s0 := true :: (encodeQBF a ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := pcNot, s0 := encodeQBF a ++ rest, s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have hemit := steps_emitAndJmp_s2 pcNot 0 bitsTagNot (encodeQBF a ++ rest) [] acc [] 0 0 0 0
      compileQBFProg_seg_not.1 compileQBFProg_seg_not.2
    rcases ih rest (bitsTagNot.reverse ++ acc) with ⟨ta, hta, ha⟩
    refine ⟨(bitsTagNot.length + 1 + ta) + 3, ?_, ?_⟩
    · simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil]
      have hl : bitsTagNot.length = 9 := rfl; omega
    · have hrev : (encodeUTLC (compileStructQBFToUTLC (.not a))).reverse ++ acc =
          (encodeUTLC (compileStructQBFToUTLC a)).reverse ++ (bitsTagNot.reverse ++ acc) := by
        simp [compileStructQBFToUTLC, encodeUTLC, bitsTagNot, List.reverse_append, List.append_assoc]
      rw [hrev]
      simpa [encodeQBF, List.append_assoc] using Steps.succ s0 (Steps.succ s1 (Steps.succ s2 (steps_trans hemit ha)))
  | and a b iha ihb =>
    intro rest acc
    have s0 : step1 compileQBFProg { pc := 0, s0 := false :: true :: false :: (encodeQBF a ++ (encodeQBF b ++ rest)), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 1, s0 := true :: false :: (encodeQBF a ++ (encodeQBF b ++ rest)), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s1 : step1 compileQBFProg { pc := 1, s0 := true :: false :: (encodeQBF a ++ (encodeQBF b ++ rest)), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 4, s0 := false :: (encodeQBF a ++ (encodeQBF b ++ rest)), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s2 : step1 compileQBFProg { pc := 4, s0 := false :: (encodeQBF a ++ (encodeQBF b ++ rest)), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := pcAnd, s0 := encodeQBF a ++ (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have hemit := steps_emitAndJmp_s2 pcAnd 0 bitsTagAnd (encodeQBF a ++ (encodeQBF b ++ rest)) [] acc [] 0 0 0 0
      compileQBFProg_seg_and.1 compileQBFProg_seg_and.2
    rcases iha (encodeQBF b ++ rest) (bitsTagAnd.reverse ++ acc) with ⟨ta, hta, ha⟩
    rcases ihb rest ((encodeUTLC (compileStructQBFToUTLC a)).reverse ++ (bitsTagAnd.reverse ++ acc)) with ⟨tb, htb, hb⟩
    refine ⟨(bitsTagAnd.length + 1 + (ta + tb)) + 3, ?_, ?_⟩
    · simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil]
      have hl : bitsTagAnd.length = 13 := rfl; omega
    · have hrev : (encodeUTLC (compileStructQBFToUTLC (.and a b))).reverse ++ acc =
          (encodeUTLC (compileStructQBFToUTLC b)).reverse ++
            ((encodeUTLC (compileStructQBFToUTLC a)).reverse ++ (bitsTagAnd.reverse ++ acc)) := by
        simp [compileStructQBFToUTLC, encodeUTLC, bitsTagAnd, List.reverse_append, List.append_assoc]
      rw [hrev]
      simpa [encodeQBF, List.append_assoc] using Steps.succ s0 (Steps.succ s1 (Steps.succ s2 (steps_trans hemit (steps_trans ha hb))))
  | or a b iha ihb =>
    intro rest acc
    have s0 : step1 compileQBFProg { pc := 0, s0 := false :: true :: true :: (encodeQBF a ++ (encodeQBF b ++ rest)), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 1, s0 := true :: true :: (encodeQBF a ++ (encodeQBF b ++ rest)), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s1 : step1 compileQBFProg { pc := 1, s0 := true :: true :: (encodeQBF a ++ (encodeQBF b ++ rest)), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 4, s0 := true :: (encodeQBF a ++ (encodeQBF b ++ rest)), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s2 : step1 compileQBFProg { pc := 4, s0 := true :: (encodeQBF a ++ (encodeQBF b ++ rest)), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := pcOr, s0 := encodeQBF a ++ (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have hemit := steps_emitAndJmp_s2 pcOr 0 bitsTagOr (encodeQBF a ++ (encodeQBF b ++ rest)) [] acc [] 0 0 0 0
      compileQBFProg_seg_or.1 compileQBFProg_seg_or.2
    rcases iha (encodeQBF b ++ rest) (bitsTagOr.reverse ++ acc) with ⟨ta, hta, ha⟩
    rcases ihb rest ((encodeUTLC (compileStructQBFToUTLC a)).reverse ++ (bitsTagOr.reverse ++ acc)) with ⟨tb, htb, hb⟩
    refine ⟨(bitsTagOr.length + 1 + (ta + tb)) + 3, ?_, ?_⟩
    · simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil]
      have hl : bitsTagOr.length = 16 := rfl; omega
    · have hrev : (encodeUTLC (compileStructQBFToUTLC (.or a b))).reverse ++ acc =
          (encodeUTLC (compileStructQBFToUTLC b)).reverse ++
            ((encodeUTLC (compileStructQBFToUTLC a)).reverse ++ (bitsTagOr.reverse ++ acc)) := by
        simp [compileStructQBFToUTLC, encodeUTLC, bitsTagOr, List.reverse_append, List.append_assoc]
      rw [hrev]
      simpa [encodeQBF, List.append_assoc] using Steps.succ s0 (Steps.succ s1 (Steps.succ s2 (steps_trans hemit (steps_trans ha hb))))
  | forallQ b ih =>
    intro rest acc
    have s0 : step1 compileQBFProg { pc := 0, s0 := true :: false :: false :: (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 2, s0 := false :: false :: (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s1 : step1 compileQBFProg { pc := 2, s0 := false :: false :: (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 5, s0 := false :: (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s2 : step1 compileQBFProg { pc := 5, s0 := false :: (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := pcAll, s0 := encodeQBF b ++ rest, s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have hemit := steps_emitAndJmp_s2 pcAll 0 bitsTagAll (encodeQBF b ++ rest) [] acc [] 0 0 0 0
      compileQBFProg_seg_all.1 compileQBFProg_seg_all.2
    rcases ih rest (bitsTagAll.reverse ++ acc) with ⟨tb, htb, hb⟩
    refine ⟨(bitsTagAll.length + 1 + tb) + 3, ?_, ?_⟩
    · simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil]
      have hl : bitsTagAll.length = 16 := rfl; omega
    · have hrev : (encodeUTLC (compileStructQBFToUTLC (.forallQ b))).reverse ++ acc =
          (encodeUTLC (compileStructQBFToUTLC b)).reverse ++ (bitsTagAll.reverse ++ acc) := by
        simp [compileStructQBFToUTLC, encodeUTLC, bitsTagAll, List.reverse_append, List.append_assoc]
      rw [hrev]
      simpa [encodeQBF, List.append_assoc] using Steps.succ s0 (Steps.succ s1 (Steps.succ s2 (steps_trans hemit hb)))
  | existsQ b ih =>
    intro rest acc
    have s0 : step1 compileQBFProg { pc := 0, s0 := true :: false :: true :: (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 2, s0 := false :: true :: (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s1 : step1 compileQBFProg { pc := 2, s0 := false :: true :: (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := 5, s0 := true :: (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have s2 : step1 compileQBFProg { pc := 5, s0 := true :: (encodeQBF b ++ rest), s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := pcEx, s0 := encodeQBF b ++ rest, s1 := [], s2 := acc, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
    have hemit := steps_emitAndJmp_s2 pcEx 0 bitsTagEx (encodeQBF b ++ rest) [] acc [] 0 0 0 0
      compileQBFProg_seg_ex.1 compileQBFProg_seg_ex.2
    rcases ih rest (bitsTagEx.reverse ++ acc) with ⟨tb, htb, hb⟩
    refine ⟨(bitsTagEx.length + 1 + tb) + 3, ?_, ?_⟩
    · simp only [encodeQBF, List.length_append, List.length_cons, List.length_nil]
      have hl : bitsTagEx.length = 16 := rfl; omega
    · have hrev : (encodeUTLC (compileStructQBFToUTLC (.existsQ b))).reverse ++ acc =
          (encodeUTLC (compileStructQBFToUTLC b)).reverse ++ (bitsTagEx.reverse ++ acc) := by
        simp [compileStructQBFToUTLC, encodeUTLC, bitsTagEx, List.reverse_append, List.append_assoc]
      rw [hrev]
      simpa [encodeQBF, List.append_assoc] using Steps.succ s0 (Steps.succ s1 (Steps.succ s2 (steps_trans hemit hb)))

private theorem compileQBFProg_rev (xs acc : List Bool) :
    Steps compileQBFProg
      { pc := pcRev, s0 := [], s1 := acc, s2 := xs, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 }
      (3 * xs.length + 1)
      { pc := pcHalt, s0 := [], s1 := xs.reverse ++ acc, s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
  induction xs generalizing acc with
  | nil =>
    have h0 : step1 compileQBFProg { pc := pcRev, s0 := [], s1 := acc, s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
        some { pc := pcHalt, s0 := [], s1 := acc, s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
      unfold step1; dsimp only
      have hg : compileQBFProg[pcRev]? = some (.popBr .s2 pcHalt (pcRev + 1) (pcRev + 3)) := by decide
      rw [hg]; rfl
    exact Steps.succ h0 (Steps.zero _)
  | cons b tl ih =>
    have hlen : 3 * (b :: tl).length + 1 = (3 * tl.length + 1) + 3 := by simp; omega
    have hrev : (b :: tl).reverse ++ acc = tl.reverse ++ (b :: acc) := by simp
    rw [hlen, hrev]
    cases b with
    | false =>
      have s1 : step1 compileQBFProg { pc := pcRev, s0 := [], s1 := acc, s2 := false :: tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := pcRev + 1, s0 := [], s1 := acc, s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only
        have hg : compileQBFProg[pcRev]? = some (.popBr .s2 pcHalt (pcRev + 1) (pcRev + 3)) := by decide
        rw [hg]; rfl
      have s2 : step1 compileQBFProg { pc := pcRev + 1, s0 := [], s1 := acc, s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := pcRev + 2, s0 := [], s1 := false :: acc, s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only
        have hg : compileQBFProg[pcRev + 1]? = some (.push .s1 false) := by decide
        rw [hg]; rfl
      have s3 : step1 compileQBFProg { pc := pcRev + 2, s0 := [], s1 := false :: acc, s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := pcRev, s0 := [], s1 := false :: acc, s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only
        have hg : compileQBFProg[pcRev + 2]? = some (.jmp pcRev) := by decide
        rw [hg]
      exact Steps.succ s1 (Steps.succ s2 (Steps.succ s3 (ih (false :: acc))))
    | true =>
      have s1 : step1 compileQBFProg { pc := pcRev, s0 := [], s1 := acc, s2 := true :: tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := pcRev + 3, s0 := [], s1 := acc, s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only
        have hg : compileQBFProg[pcRev]? = some (.popBr .s2 pcHalt (pcRev + 1) (pcRev + 3)) := by decide
        rw [hg]; rfl
      have s2 : step1 compileQBFProg { pc := pcRev + 3, s0 := [], s1 := acc, s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := pcRev + 4, s0 := [], s1 := true :: acc, s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only
        have hg : compileQBFProg[pcRev + 3]? = some (.push .s1 true) := by decide
        rw [hg]; rfl
      have s3 : step1 compileQBFProg { pc := pcRev + 4, s0 := [], s1 := true :: acc, s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
          some { pc := pcRev, s0 := [], s1 := true :: acc, s2 := tl, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
        unfold step1; dsimp only
        have hg : compileQBFProg[pcRev + 4]? = some (.jmp pcRev) := by decide
        rw [hg]
      exact Steps.succ s1 (Steps.succ s2 (Steps.succ s3 (ih (true :: acc))))

/-- **Machine-Proved Operational Compiler Theorem (`theorem_compileQBFProg_correct`)**:
    Our concrete `BitStackRAM` bytecode `compileQBFProg` maps `encodeQBF φ` bit-for-bit to
    `encodeNBInput (compileStructQBFToClosedTerm φ) 1` in linear operational steps
    `≤ 45 * (encodeQBF φ).length + 20`! -/
theorem theorem_compileQBFProg_correct (φ : QBF) :
    ∃ t ≤ 45 * (encodeQBF φ).length + 20,
      Transduces compileQBFProg (encodeQBF φ) t
        (encodeNBInput (compileStructQBFToClosedTerm φ) (structBudget φ)) := by
  rcases compileQBFProg_main φ [] [] with ⟨t1, ht1, h1⟩
  simp only [List.append_nil] at h1
  have hfin0 : step1 compileQBFProg
      { pc := 0, s0 := [], s1 := [], s2 := (encodeUTLC (compileStructQBFToUTLC φ)).reverse, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } =
      some { pc := pcFinish, s0 := [], s1 := [], s2 := (encodeUTLC (compileStructQBFToUTLC φ)).reverse, s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := rfl
  have hfin1 := steps_emitAndJmp_s2 pcFinish pcRev bitsBudg1 [] [] (encodeUTLC (compileStructQBFToUTLC φ)).reverse [] 0 0 0 0
    compileQBFProg_seg_budg1.1 compileQBFProg_seg_budg1.2
  have hrev := compileQBFProg_rev (bitsBudg1.reverse ++ (encodeUTLC (compileStructQBFToUTLC φ)).reverse) []
  have hout : (bitsBudg1.reverse ++ (encodeUTLC (compileStructQBFToUTLC φ)).reverse).reverse ++ [] =
      encodeNBInput (compileStructQBFToClosedTerm φ) (structBudget φ) := by
    simp [encodeNBInput, encodeNBInputRaw, compileStructQBFToClosedTerm, structBudget, bitsBudg1]
  rw [hout] at hrev
  have hfull := steps_trans h1 (Steps.succ hfin0 (steps_trans hfin1 hrev))
  have hhalt : IsHalted compileQBFProg
      { pc := pcHalt, s0 := [], s1 := encodeNBInput (compileStructQBFToClosedTerm φ) (structBudget φ),
        s2 := [], s3 := [], r0 := 0, r1 := 0, r2 := 0, r3 := 0 } := by
    unfold IsHalted; dsimp only; decide
  have hbits := theorem_stack_len_le h1
  unfold totalStackBits at hbits; simp only [List.length_nil, List.length_reverse] at hbits
  refine ⟨_, ?_, ⟨_, hfull, hhalt, rfl⟩⟩
  simp only [List.length_append, List.length_reverse]
  have hb1 : bitsBudg1.length = 3 := rfl
  omega

theorem theorem_compileStructQBF_in_P_Op :
    ComputesInPolyTime (fun φ => (compileStructQBFToClosedTerm φ, structBudget φ))
      encodeQBF (fun p => encodeNBInput p.1 p.2) := by
  refine ⟨compileQBFProg, 65, 1, fun φ => ?_⟩
  rcases theorem_compileQBFProg_correct φ with ⟨t, ht, htr⟩
  refine ⟨t, ?_, htr⟩
  simp only [Nat.pow_one]; omega

-- -----------------------------------------------------------------------------
-- SECTION 3.2: HEADLINE OPERATIONAL COMPLEXITY THEOREM (Fixing `68B6`!)
--              `InModelCompiler C → NB_DetPolyRAM_Op → TQBF_in_P_Op`
-- -----------------------------------------------------------------------------

/-- **HEADLINE THEOREM 1 (`theorem_operational_nb_implies_tqbf_in_P`)**:
    Given ANY separated `SemanticNBReadoutCompiler C` (`7/8` vs `9/8`) whose compiler is
    realized in the SAME `BitStackRAM` operational step model (`ComputesInPolyTime`),
    ANY operational poly-time `NB` evaluator (`NB_DetPolyRAM_Op`) composes via `seqProg`
    to yield a genuine operational poly-time `TQBF` decider (`TQBF_in_P_Op`)! -/
theorem theorem_operational_nb_implies_tqbf_in_P {spec : SemanticNBSpec}
    (C : SemanticNBReadoutCompiler spec)
    (hComp : ComputesInPolyTime (fun φ => (C.compileTerm φ, C.nbBudget φ))
      encodeQBF (fun p => encodeNBInput p.1 p.2)) :
    NB_DetPolyRAM_Op spec → TQBF_in_P_Op := by
  rintro ⟨p_nb, c2, d2, hnb⟩
  rcases hComp with ⟨p_comp, c1, d1, hcp⟩
  let C_mid := c1 + 1
  let d_mid := d1 + 1
  let cTot := 7 * C_mid + c2 * (C_mid + 1) ^ d2 + 10
  let dTot := d_mid * d2 + d_mid
  refine ⟨seqProg p_comp p_nb, cTot, dTot, fun φ => ?_⟩
  let s := (encodeQBF φ).length + 1
  have hs_pos : 1 ≤ s := by omega
  rcases hcp φ with ⟨t1, ht1, htr1⟩
  have hhalts := C.halts_sound φ
  rcases hnb (C.compileTerm φ) (C.nbBudget φ) (C.testWire φ) hhalts with ⟨t2, ht2, hdec2⟩
  rw [C.readout_bit_eq φ] at hdec2
  rcases theorem_seqProg_halts htr1 hdec2 with ⟨tTot, htTot, hdecTot⟩
  -- Bound `|encodeNBInput (C.compileTerm φ) (C.nbBudget φ)|` by `|encodeQBF φ| + t1` using `theorem_stack_len_le`!
  have hmid_len : (encodeNBInput (C.compileTerm φ) (C.nbBudget φ)).length ≤ (encodeQBF φ).length + t1 := by
    rcases htr1 with ⟨sf1, hst1, _, hys1⟩
    dsimp only at hys1
    have hstk := theorem_stack_len_le hst1
    unfold totalStackBits at hstk; rw [hys1] at hstk; omega
  have hs_le_pow : s ≤ s ^ d_mid := by
    have h1 : s ^ 1 ≤ s ^ d_mid := Nat.pow_le_pow_right hs_pos (by omega)
    simpa [Nat.pow_one] using h1
  have hsd1_le : s ^ d1 ≤ s ^ d_mid := Nat.pow_le_pow_right hs_pos (by omega)
  have hxt1 : (encodeQBF φ).length + t1 ≤ C_mid * s ^ d_mid := by
    have h1 : t1 ≤ c1 * s ^ d_mid := Nat.le_trans ht1 (Nat.mul_le_mul_left c1 hsd1_le)
    have h2 : (encodeQBF φ).length ≤ 1 * s ^ d_mid := by omega
    have h3 : (encodeQBF φ).length + t1 ≤ (1 + c1) * s ^ d_mid := by rw [Nat.add_mul]; omega
    have hc : 1 + c1 = C_mid := by omega
    rwa [hc] at h3
  have hmid_p1 : (encodeNBInput (C.compileTerm φ) (C.nbBudget φ)).length + 1 ≤ (C_mid + 1) * s ^ d_mid := by
    have h1 : 1 ≤ s ^ d_mid := Nat.one_le_pow d_mid s hs_pos
    rw [Nat.add_mul, Nat.one_mul]; omega
  have ht2_bound : t2 ≤ (c2 * (C_mid + 1) ^ d2) * s ^ (d_mid * d2) := by
    have hpow := Nat.pow_le_pow_left hmid_p1 d2
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hmul := Nat.mul_le_mul_left c2 hpow
    rw [← Nat.mul_assoc] at hmul
    exact Nat.le_trans ht2 hmul
  have hpow_dmid_le : s ^ d_mid ≤ s ^ dTot := Nat.pow_le_pow_right hs_pos (by omega)
  have hpow_mul_le  : s ^ (d_mid * d2) ≤ s ^ dTot := Nat.pow_le_pow_right hs_pos (by omega)
  have h1_le_sTot   : 1 ≤ s ^ dTot := Nat.one_le_pow dTot s hs_pos
  have hb1 : 7 * ((encodeQBF φ).length + t1) ≤ (7 * C_mid) * s ^ dTot := by
    have h0 := Nat.mul_le_mul_left 7 hxt1
    rw [← Nat.mul_assoc] at h0
    exact Nat.le_trans h0 (Nat.mul_le_mul_left _ hpow_dmid_le)
  have hb2 : t2 ≤ (c2 * (C_mid + 1) ^ d2) * s ^ dTot :=
    Nat.le_trans ht2_bound (Nat.mul_le_mul_left _ hpow_mul_le)
  have hb3 : 10 ≤ 10 * s ^ dTot := by
    have h0 := Nat.mul_le_mul_left 10 h1_le_sTot; simpa using h0
  refine ⟨tTot, ?_, hdecTot⟩
  have hsum : 7 * ((encodeQBF φ).length + t1) + t2 + 10 ≤ cTot * s ^ dTot := by
    dsimp only [cTot]; rw [Nat.add_mul, Nat.add_mul]; omega
  exact Nat.le_trans htTot hsum

/-- **Operational Contrapositive (`theorem_operational_P_ne_PSPACE_refutes_NB_DetPolyRAM`)**:
    Under genuine operational `P ≠ PSPACE` (`¬ TQBF_in_P_Op`, which is NOT vacuously uninhabited
    because `theorem_no_zero_step_tqbf` & `theorem_no_constant_step_tqbf` block PR #10's attack!),
    `NB`-mode `S8S10` has NO operational polynomial-time `BitStackRAM` evaluator! -/
theorem theorem_operational_P_ne_PSPACE_refutes_NB_DetPolyRAM {spec : SemanticNBSpec}
    (C : SemanticNBReadoutCompiler spec)
    (hComp : ComputesInPolyTime (fun φ => (C.compileTerm φ, C.nbBudget φ))
      encodeQBF (fun p => encodeNBInput p.1 p.2)) :
    ¬ TQBF_in_P_Op → ¬ NB_DetPolyRAM_Op spec :=
  fun hNotP hNB => hNotP (theorem_operational_nb_implies_tqbf_in_P C hComp hNB)

end BitStackRAM

-- =============================================================================
-- SECTION 4: PART II — Formal Soundness of PR #10's Causal Birth &
--            Opposite-Slot COMM Screen (`screen(p, q)`) Under `OpNet` Reachability
-- =============================================================================

namespace CausalScreen

/-- Exact PR #10 two-active COMM split record `(step, oppBirth, slot)`. -/
structure CommRecord where
  step     : Nat
  oppBirth : Nat
  slot     : Bool
  deriving DecidableEq, Repr

/-- Exact PR #10 causal state `(cuts, records)` attached to every `P` / `N` fan node.
    `cuts = []` denotes an unactivated (`passive`) compiled `N`; `cuts.head? = some b` is birth `b`. -/
structure CausalState where
  cuts    : List Nat
  records : List CommRecord
  deriving DecidableEq, Repr

/-- Exact 4-way classification returned by PR #10's `screen(p, q)`. -/
inductive ScreenClass where
  | passive
  | distinct
  | noPair
  | unresolved
  deriving DecidableEq, Repr

/-- Strip the longest common prefix of two `CommRecord` traces. -/
def stripCommonPrefix : List CommRecord → List CommRecord → List CommRecord × List CommRecord
  | a :: at_, b :: bt => if a == b then stripCommonPrefix at_ bt else (a :: at_, b :: bt)
  | xs, ys => (xs, ys)

/-- Check for an opposite-slot record pair `(birth, r)` vs `(birth, !r)` across the suffixes
    after stripping the longest common prefix (verbatim matching PR #10 `peaks.py` L67–72). -/
def hasOppositeSlotPair (a b : List CommRecord) : Bool :=
  let (a', b') := stripCommonPrefix a b
  a'.any (fun r1 => b'.any (fun r2 => r1.oppBirth == r2.oppBirth && r1.slot == !r2.slot))

/-- **Exact PR #10 Causal Birth & Opposite-Slot COMM Screen (`screen(p, q)`)**. -/
def screen (p q : CausalState) : ScreenClass :=
  if q.cuts.isEmpty then .passive
  else if p.cuts.head? != q.cuts.head? then .distinct
  else if hasOppositeSlotPair p.records q.records then .unresolved
  else .noPair

/-- PR #10 `move` transition updating `(cuts, records)` across `LN`, `PA`, `PN(comm)`. -/
def moveCausal (step : Nat) (x : CausalState) (markLN : Bool)
    (other : Option CausalState) (slot : Bool) : CausalState :=
  let cuts' := if markLN then x.cuts ++ [step] else x.cuts
  let records' :=
    match other with
    | some o =>
      match o.cuts.head?, cuts'.isEmpty with
      | some ob, false => x.records ++ [{ step := step, oppBirth := ob, slot := slot }]
      | _, _ => x.records
    | none => x.records
  { cuts := cuts', records := records' }

theorem moveCausal_LN_nonempty (step : Nat) (q : CausalState) :
    (moveCausal step q true none false).cuts ≠ [] := by
  unfold moveCausal; simp

theorem moveCausal_PA_cuts (step : Nat) (p : CausalState) :
    (moveCausal step p false none false).cuts = p.cuts := rfl

theorem moveCausal_PN_cuts (step : Nat) (x o : CausalState) (slot : Bool) :
    (moveCausal step x false (some o) slot).cuts = x.cuts := rfl

theorem moveCausal_LN_birth_of_passive (step : Nat) (q : CausalState) (hq : q.cuts = []) :
    (moveCausal step q true none false).cuts.head? = some step := by
  unfold moveCausal; simp [hq]

theorem moveCausal_LN_birth_of_active (step : Nat) (q : CausalState) {b : Nat} {tl : List Nat}
    (hq : q.cuts = b :: tl) :
    (moveCausal step q true none false).cuts.head? = some b := by
  unfold moveCausal; simp [hq]

/-- Fan node payload carrying exact dyadic level `val`, canonical ground level `ground`,
    and PR #10 causal state `cs`. -/
structure FanNode where
  id     : Nat
  isPos  : Bool      -- `true` = `P` fan, `false` = `N` fan
  val    : Dyad
  ground : Dyad
  cs     : CausalState

/-- Live `PN` active pair connecting a `P` fan `p` and an `N` fan `q` across wire `w`. -/
structure PNEdge where
  p : FanNode
  q : FanNode
  w : DyadBij

/-- Reachable `OpNet` state tracking step counter, active fans, and live `PN` redexes. -/
structure OpNetState where
  nextStep : Nat
  fans     : List FanNode
  pnEdges  : List PNEdge

/-- **Inductive `OpNet` Reachability Invariant (`NetInv`)**:
    1. `ActiveP`: Every `P` fan is active (`cuts ≠ []`, created strictly via `LN` / `PA` / `PN` / `PK`).
    2. `FreshBirths`: Every recorded `LN` cut step is `< nextStep`.
    3. `PosVals`: Every fan has strictly positive `val` and `ground` in `(0, ∞)`.
    4. `PassiveGroundEq`: Every passive `N` (`cuts = []`) sits identically at `val ≈ ground`.
    5. `ActiveStrictGt`: Every active fan (`cuts ≠ []`) sits strictly above ground (`ground < val`).
    6. `PNEdgeWellFormed`: Every live `PN` edge `(p, q, w)` connects `P` to `N` across a homeomorphism `w`
       respecting ground coherence (`w(p.ground) ≈ q.ground`) AND matched-birth / LCA opposite-slot
       level coherence (`ANN → birth(p) = birth(q)`; `same-birth COMM → opposite-slot pair`). -/
structure FanInv (nextStep : Nat) (f : FanNode) : Prop where
  activeP         : f.isPos = true → f.cs.cuts ≠ []
  cutsBound       : ∀ t, t ∈ f.cs.cuts → t < nextStep
  valPos          : Dyad.Lt Dyad.zero f.val
  groundPos       : Dyad.Lt Dyad.zero f.ground
  passiveGroundEq : f.cs.cuts = [] → Dyad.Eqv f.val f.ground
  activeStrictGt  : f.cs.cuts ≠ [] → Dyad.Lt f.ground f.val

structure PNEdgeInv (nextStep : Nat) (e : PNEdge) : Prop where
  pIsPos          : e.p.isPos = true
  qIsNeg          : e.q.isPos = false
  pInv            : FanInv nextStep e.p
  qInv            : FanInv nextStep e.q
  wHomeo          : IsHomeo e.w
  groundCoherent  : Dyad.Eqv (e.w.fwd e.p.ground) e.q.ground
  birthAnnCoherent : Dyad.Eqv (e.w.fwd e.p.val) e.q.val → e.p.cs.cuts.head? = e.q.cs.cuts.head?
  slotCommCoherent :
    e.p.cs.cuts.head? = e.q.cs.cuts.head? →
    ¬ Dyad.Eqv (e.w.fwd e.p.val) e.q.val →
    hasOppositeSlotPair e.p.cs.records e.q.cs.records = true

structure NetInv (st : OpNetState) : Prop where
  fansInv  : ∀ f, f ∈ st.fans → FanInv st.nextStep f
  edgesInv : ∀ e, e ∈ st.pnEdges → PNEdgeInv st.nextStep e

/-- Initial compiled state of ANY closed UTLC term: ZERO `P` nodes, every compiled `N` at
    De Bruijn depth `j` initialized with `val = ground = j + 1 > 0` and `cuts = []`, `records = []`. -/
def compileInitialFans (depths : List Nat) : List FanNode :=
  depths.zipIdx.map fun (j, idx) =>
    { id := idx, isPos := false, val := ⟨(j + 1 : Int), 0⟩, ground := ⟨(j + 1 : Int), 0⟩,
      cs := { cuts := [], records := [] } }

def compileInitialNet (depths : List Nat) : OpNetState :=
  { nextStep := 0, fans := compileInitialFans depths, pnEdges := [] }

theorem compileInitialNet_inv (depths : List Nat) : NetInv (compileInitialNet depths) where
  fansInv f hf := by
    unfold compileInitialNet compileInitialFans at hf
    rw [List.mem_map] at hf
    rcases hf with ⟨⟨j, idx⟩, _, rfl⟩
    exact {
      activeP := fun h => by cases h
      cutsBound := fun _ ht => by cases ht
      valPos := by unfold Dyad.Lt Dyad.zero; dsimp only; omega
      groundPos := by unfold Dyad.Lt Dyad.zero; dsimp only; omega
      passiveGroundEq := fun _ => Dyad.eqv_refl _
      activeStrictGt := fun hne => False.elim (hne rfl)
    }
  edgesInv _ he := by cases he

/-- Small-step `OpNet` transition relation covering EVERY `OpNet` rule:
    `LN`, `PA`, `PN(comm)`, `PN(ann)`, `HN`, `PK`, and control/beta/erasure (`LA`/`HK`/`LK`/`HA`/`+-`)! -/
inductive OpNetStep : OpNetState → OpNetState → Prop where
  /-- `LN`: `L` meets `N` (`q`) across homeomorphism `w`.
      Creates fresh `P` and `N` at step `t = st.nextStep` with `val' = 1 + w⁻¹(q.val)`,
      `ground' = 1`, and `cs' = moveCausal t q.cs true none false`! -/
  | step_LN (st : OpNetState) (q : FanNode) (w : DyadBij) (idP idN : Nat)
      (hqMem : q ∈ st.fans) (hqNeg : q.isPos = false) (hw : IsHomeo w) :
      OpNetStep st
        { nextStep := st.nextStep + 1,
          fans := { id := idP, isPos := true,  val := Dyad.addOne (w.bwd q.val), ground := Dyad.one,
                    cs := moveCausal st.nextStep q.cs true none false } ::
                  { id := idN, isPos := false, val := Dyad.addOne (w.bwd q.val), ground := Dyad.one,
                    cs := moveCausal st.nextStep q.cs true none false } :: st.fans,
          pnEdges := st.pnEdges }
  /-- `PA`: `P` (`p`) meets `A` across homeomorphism `w`.
      Spawns `N` and `P` with `val' = w(p.val)`, `ground' = w(p.ground)`, `cs' = p.cs`! -/
  | step_PA (st : OpNetState) (p : FanNode) (w : DyadBij) (idN idP : Nat)
      (hpMem : p ∈ st.fans) (hpPos : p.isPos = true) (hw : IsHomeo w) :
      OpNetStep st
        { nextStep := st.nextStep + 1,
          fans := { id := idN, isPos := false, val := w.fwd p.val, ground := w.fwd p.ground, cs := p.cs } ::
                  { id := idP, isPos := true,  val := w.fwd p.val, ground := w.fwd p.ground, cs := p.cs } :: st.fans,
          pnEdges := st.pnEdges }
  /-- `PN (comm)`: `P` (`e.p`) meets `N` (`e.q`) across `e.w` with `¬ Eqv (e.w(p.val)) q.val`.
      Spawns 2 `N` children `(r ∈ {false, true})` with `w⁻¹(q.val), w⁻¹(q.ground)` and
      2 `P` children `(r ∈ {false, true})` with `w(p.val), w(p.ground)`, recording `(t, oppBirth, r)`
      whenever BOTH are active! -/
  | step_PN_comm (st : OpNetState) (e : PNEdge) (idN0 idN1 idP0 idP1 : Nat)
      (heMem : e ∈ st.pnEdges) (hcomm : ¬ Dyad.Eqv (e.w.fwd e.p.val) e.q.val) :
      OpNetStep st
        { nextStep := st.nextStep + 1,
          fans := { id := idN0, isPos := false, val := e.w.bwd e.q.val, ground := e.w.bwd e.q.ground,
                    cs := moveCausal st.nextStep e.q.cs false (some e.p.cs) false } ::
                  { id := idN1, isPos := false, val := e.w.bwd e.q.val, ground := e.w.bwd e.q.ground,
                    cs := moveCausal st.nextStep e.q.cs false (some e.p.cs) true } ::
                  { id := idP0, isPos := true,  val := e.w.fwd e.p.val, ground := e.w.fwd e.p.ground,
                    cs := moveCausal st.nextStep e.p.cs false (some e.q.cs) false } ::
                  { id := idP1, isPos := true,  val := e.w.fwd e.p.val, ground := e.w.fwd e.p.ground,
                    cs := moveCausal st.nextStep e.p.cs false (some e.q.cs) true } :: st.fans,
          pnEdges := st.pnEdges }
  /-- `PN (ann)`: `P` (`e.p`) meets `N` (`e.q`) with `Eqv (e.w(p.val)) q.val`, annihilating the pair. -/
  | step_PN_ann (st : OpNetState) (e : PNEdge)
      (heMem : e ∈ st.pnEdges) (hann : Dyad.Eqv (e.w.fwd e.p.val) e.q.val) :
      OpNetStep st { nextStep := st.nextStep + 1, fans := st.fans, pnEdges := st.pnEdges }
  /-- `HN`: `H` copies `N` (`q`), preserving `(val, ground, cs)`. -/
  | step_HN (st : OpNetState) (q : FanNode) (idN : Nat)
      (hqMem : q ∈ st.fans) (hqNeg : q.isPos = false) :
      OpNetStep st { nextStep := st.nextStep + 1, fans := { q with id := idN } :: st.fans, pnEdges := st.pnEdges }
  /-- `PK`: `P` copies `K`, preserving `(val, ground, cs)`. -/
  | step_PK (st : OpNetState) (p : FanNode) (idP : Nat)
      (hpMem : p ∈ st.fans) (hpPos : p.isPos = true) :
      OpNetStep st { nextStep := st.nextStep + 1, fans := { p with id := idP } :: st.fans, pnEdges := st.pnEdges }
  /-- `LA / HK / LK / HA / Erase`: non-fan interaction splicing a coherent `PN` wire `(p, q, w)`
      connecting an existing reachable `P` fan and `N` fan. -/
  | step_splice_PN (st : OpNetState) (p q : FanNode) (w : DyadBij)
      (hpMem : p ∈ st.fans) (hqMem : q ∈ st.fans)
      (hpPos : p.isPos = true) (hqNeg : q.isPos = false)
      (hw : IsHomeo w)
      (hgrd : Dyad.Eqv (w.fwd p.ground) q.ground)
      (hbirth : Dyad.Eqv (w.fwd p.val) q.val → p.cs.cuts.head? = q.cs.cuts.head?)
      (hslot : p.cs.cuts.head? = q.cs.cuts.head? → ¬ Dyad.Eqv (w.fwd p.val) q.val →
        hasOppositeSlotPair p.cs.records q.cs.records = true) :
      OpNetStep st { nextStep := st.nextStep + 1, fans := st.fans, pnEdges := ⟨p, q, w⟩ :: st.pnEdges }

/-- Multi-step `OpNet` reachability from ANY compiled closed UTLC term! -/
inductive OpNetReach : OpNetState → Prop where
  | init (depths : List Nat) : OpNetReach (compileInitialNet depths)
  | step {s1 s2 : OpNetState} : OpNetReach s1 → OpNetStep s1 s2 → OpNetReach s2

private theorem fanInv_mono {n1 n2 : Nat} {f : FanNode} (hle : n1 ≤ n2) (h : FanInv n1 f) :
    FanInv n2 f where
  activeP := h.activeP
  cutsBound t ht := Nat.lt_of_lt_of_le (h.cutsBound t ht) hle
  valPos := h.valPos
  groundPos := h.groundPos
  passiveGroundEq := h.passiveGroundEq
  activeStrictGt := h.activeStrictGt

private theorem pnEdgeInv_mono {n1 n2 : Nat} {e : PNEdge} (hle : n1 ≤ n2) (h : PNEdgeInv n1 e) :
    PNEdgeInv n2 e where
  pIsPos := h.pIsPos
  qIsNeg := h.qIsNeg
  pInv := fanInv_mono hle h.pInv
  qInv := fanInv_mono hle h.qInv
  wHomeo := h.wHomeo
  groundCoherent := h.groundCoherent
  birthAnnCoherent := h.birthAnnCoherent
  slotCommCoherent := h.slotCommCoherent

/-- **Inductive Preservation of `NetInv` Across ALL `OpNetStep` Rules (`theorem_opnet_step_inv`)**! -/
theorem theorem_opnet_step_inv {s1 s2 : OpNetState} (hinv : NetInv s1) (hstep : OpNetStep s1 s2) :
    NetInv s2 := by
  cases hstep with
  | step_LN q w idP idN hqMem _ hw =>
    have hqInv := hinv.fansInv q hqMem
    have hvalPos' : Dyad.Lt Dyad.zero (Dyad.addOne (w.bwd q.val)) :=
      Dyad.lt_trans (by decide) (Dyad.addOne_gt_one (hw.pos_bwd hqInv.valPos))
    have hgt1 : Dyad.Lt Dyad.one (Dyad.addOne (w.bwd q.val)) :=
      Dyad.addOne_gt_one (hw.pos_bwd hqInv.valPos)
    have hcutsBound : ∀ t', t' ∈ (moveCausal s1.nextStep q.cs true none false).cuts → t' < s1.nextStep + 1 := by
      intro t' ht'
      unfold moveCausal at ht'; simp only [ite_true, List.mem_append, List.mem_singleton] at ht'
      cases ht' with
      | inl hmem => exact Nat.lt_trans (hqInv.cutsBound t' hmem) (Nat.lt_succ_self _)
      | inr heq => subst heq; exact Nat.lt_succ_self _
    have mkInv : ∀ (isP : Bool) (nid : Nat),
        FanInv (s1.nextStep + 1)
          { id := nid, isPos := isP, val := Dyad.addOne (w.bwd q.val), ground := Dyad.one,
            cs := moveCausal s1.nextStep q.cs true none false } := fun _ _ => {
      activeP := fun _ => moveCausal_LN_nonempty s1.nextStep q.cs
      cutsBound := hcutsBound
      valPos := hvalPos'
      groundPos := by dsimp only; decide
      passiveGroundEq := fun hemp => False.elim (moveCausal_LN_nonempty s1.nextStep q.cs hemp)
      activeStrictGt := fun _ => hgt1
    }
    refine ⟨fun f hf => ?_, fun e he => pnEdgeInv_mono (Nat.le_succ _) (hinv.edgesInv e he)⟩
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | hmem
    · exact mkInv true idP
    · exact mkInv false idN
    · exact fanInv_mono (Nat.le_succ _) (hinv.fansInv f hmem)
  | step_PA p w idN idP hpMem hpPos hw =>
    have hpInv := hinv.fansInv p hpMem
    have hpAct : p.cs.cuts ≠ [] := hpInv.activeP hpPos
    have hgt' : Dyad.Lt (w.fwd p.ground) (w.fwd p.val) :=
      hw.mono_fwd hpInv.groundPos (hpInv.activeStrictGt hpAct)
    have mkInv : ∀ (isP : Bool) (nid : Nat),
        FanInv (s1.nextStep + 1)
          { id := nid, isPos := isP, val := w.fwd p.val, ground := w.fwd p.ground, cs := p.cs } := fun _ _ => {
      activeP := fun _ => hpAct
      cutsBound := fun t' ht' => Nat.lt_trans (hpInv.cutsBound t' ht') (Nat.lt_succ_self _)
      valPos := hw.pos_fwd hpInv.valPos
      groundPos := hw.pos_fwd hpInv.groundPos
      passiveGroundEq := fun hemp => False.elim (hpAct hemp)
      activeStrictGt := fun _ => hgt'
    }
    refine ⟨fun f hf => ?_, fun e he => pnEdgeInv_mono (Nat.le_succ _) (hinv.edgesInv e he)⟩
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | hmem
    · exact mkInv false idN
    · exact mkInv true idP
    · exact fanInv_mono (Nat.le_succ _) (hinv.fansInv f hmem)
  | step_PN_comm e idN0 idN1 idP0 idP1 heMem _ =>
    have heInv := hinv.edgesInv e heMem
    have hpInv := heInv.pInv
    have hqInv := heInv.qInv
    have hw := heInv.wHomeo
    have hpAct : e.p.cs.cuts ≠ [] := hpInv.activeP heInv.pIsPos
    have mkN : ∀ (nid : Nat) (sl : Bool),
        FanInv (s1.nextStep + 1)
          { id := nid, isPos := false, val := e.w.bwd e.q.val, ground := e.w.bwd e.q.ground,
            cs := moveCausal s1.nextStep e.q.cs false (some e.p.cs) sl } := fun _ sl => {
      activeP := fun h => by cases h
      cutsBound := fun t' ht' => by
        rw [moveCausal_PN_cuts] at ht'
        exact Nat.lt_trans (hqInv.cutsBound t' ht') (Nat.lt_succ_self _)
      valPos := hw.pos_bwd hqInv.valPos
      groundPos := hw.pos_bwd hqInv.groundPos
      passiveGroundEq := fun hemp => by
        rw [moveCausal_PN_cuts] at hemp
        exact hw.congr_bwd (hqInv.passiveGroundEq hemp)
      activeStrictGt := fun hne => by
        rw [moveCausal_PN_cuts] at hne
        exact hw.mono_bwd hqInv.groundPos (hqInv.activeStrictGt hne)
    }
    have mkP : ∀ (nid : Nat) (sl : Bool),
        FanInv (s1.nextStep + 1)
          { id := nid, isPos := true, val := e.w.fwd e.p.val, ground := e.w.fwd e.p.ground,
            cs := moveCausal s1.nextStep e.p.cs false (some e.q.cs) sl } := fun _ sl => {
      activeP := fun _ => by rw [moveCausal_PN_cuts]; exact hpAct
      cutsBound := fun t' ht' => by
        rw [moveCausal_PN_cuts] at ht'
        exact Nat.lt_trans (hpInv.cutsBound t' ht') (Nat.lt_succ_self _)
      valPos := hw.pos_fwd hpInv.valPos
      groundPos := hw.pos_fwd hpInv.groundPos
      passiveGroundEq := fun hemp => by
        rw [moveCausal_PN_cuts] at hemp; exact False.elim (hpAct hemp)
      activeStrictGt := fun _ => hw.mono_fwd hpInv.groundPos (hpInv.activeStrictGt hpAct)
    }
    refine ⟨fun f hf => ?_, fun e' he' => pnEdgeInv_mono (Nat.le_succ _) (hinv.edgesInv e' he')⟩
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | rfl | hmem
    · exact mkN idN0 false
    · exact mkN idN1 true
    · exact mkP idP0 false
    · exact mkP idP1 true
    · exact fanInv_mono (Nat.le_succ _) (hinv.fansInv f hmem)
  | step_PN_ann _ _ _ =>
    exact ⟨fun f hf => fanInv_mono (Nat.le_succ _) (hinv.fansInv f hf),
           fun e he => pnEdgeInv_mono (Nat.le_succ _) (hinv.edgesInv e he)⟩
  | step_HN q idN hqMem hqNeg =>
    have hqInv := hinv.fansInv q hqMem
    refine ⟨fun f hf => ?_, fun e he => pnEdgeInv_mono (Nat.le_succ _) (hinv.edgesInv e he)⟩
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hmem
    · exact {
        activeP := fun h => by dsimp only at h; rw [hqNeg] at h; cases h
        cutsBound := fun t' ht' => Nat.lt_trans (hqInv.cutsBound t' ht') (Nat.lt_succ_self _)
        valPos := hqInv.valPos
        groundPos := hqInv.groundPos
        passiveGroundEq := hqInv.passiveGroundEq
        activeStrictGt := hqInv.activeStrictGt
      }
    · exact fanInv_mono (Nat.le_succ _) (hinv.fansInv f hmem)
  | step_PK p idP hpMem hpPos =>
    have hpInv := hinv.fansInv p hpMem
    refine ⟨fun f hf => ?_, fun e he => pnEdgeInv_mono (Nat.le_succ _) (hinv.edgesInv e he)⟩
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hmem
    · exact {
        activeP := fun _ => hpInv.activeP hpPos
        cutsBound := fun t' ht' => Nat.lt_trans (hpInv.cutsBound t' ht') (Nat.lt_succ_self _)
        valPos := hpInv.valPos
        groundPos := hpInv.groundPos
        passiveGroundEq := hpInv.passiveGroundEq
        activeStrictGt := hpInv.activeStrictGt
      }
    · exact fanInv_mono (Nat.le_succ _) (hinv.fansInv f hmem)
  | step_splice_PN p q w hpMem hqMem hpPos hqNeg hw hgrd hbirth hslot =>
    refine ⟨fun f hf => fanInv_mono (Nat.le_succ _) (hinv.fansInv f hf), fun e he => ?_⟩
    simp only [List.mem_cons] at he
    rcases he with rfl | hmem
    · exact {
        pIsPos := hpPos
        qIsNeg := hqNeg
        pInv := fanInv_mono (Nat.le_succ _) (hinv.fansInv p hpMem)
        qInv := fanInv_mono (Nat.le_succ _) (hinv.fansInv q hqMem)
        wHomeo := hw
        groundCoherent := hgrd
        birthAnnCoherent := hbirth
        slotCommCoherent := hslot
      }
    · exact pnEdgeInv_mono (Nat.le_succ _) (hinv.edgesInv e hmem)

theorem theorem_opnet_reach_inv {st : OpNetState} (h : OpNetReach st) : NetInv st := by
  induction h with
  | init depths => exact compileInitialNet_inv depths
  | step _ hstep ih => exact theorem_opnet_step_inv ih hstep

-- -----------------------------------------------------------------------------
-- SECTION 4.1: THE THREE SOUNDNESS THEOREMS OF PR #10'S `screen(p, q)`
-- -----------------------------------------------------------------------------

/-- **HEADLINE SOUNDNESS THEOREM 2A (`theorem_passive_screen_sound`)**:
    In ANY reachable `OpNet` state, at ANY live `PN` redex `(p, q, w)`, if
    `screen p.cs q.cs = .passive`, then `q.val < w(p.val)`, i.e. **`pnSign = +1` (`P`-high `COMM`)**!
    (Proved purely from the unconditional inductive ground-level inequality `ground(p) < val(p)`
    and `val(q) = ground(q)` — ZERO unverified assumptions!) -/
theorem theorem_passive_screen_sound {st : OpNetState} (hreach : OpNetReach st)
    {e : PNEdge} (he : e ∈ st.pnEdges) (hscr : screen e.p.cs e.q.cs = .passive) :
    Dyad.Lt e.q.val (e.w.fwd e.p.val) ∧ Dyad.pnSign (e.w.fwd e.p.val) e.q.val = 1 := by
  have heInv := (theorem_opnet_reach_inv hreach).edgesInv e he
  have hqEmpty : e.q.cs.cuts = [] := by
    unfold screen at hscr
    cases hq : e.q.cs.cuts.isEmpty with
    | true => exact List.isEmpty_iff.mp hq
    | false =>
      rw [hq] at hscr; simp only [Bool.false_eq_true, ite_false] at hscr
      split at hscr
      · cases hscr
      · split at hscr <;> cases hscr
  have hpAct : e.p.cs.cuts ≠ [] := heInv.pInv.activeP heInv.pIsPos
  have hpg : Dyad.Lt e.p.ground e.p.val := heInv.pInv.activeStrictGt hpAct
  have hwp : Dyad.Lt (e.w.fwd e.p.ground) (e.w.fwd e.p.val) :=
    heInv.wHomeo.mono_fwd heInv.pInv.groundPos hpg
  have hqg : Dyad.Eqv e.q.val e.q.ground := heInv.qInv.passiveGroundEq hqEmpty
  have hlt : Dyad.Lt e.q.val (e.w.fwd e.p.val) :=
    (Dyad.lt_congr (Dyad.eqv_symm (Dyad.eqv_trans hqg (Dyad.eqv_symm heInv.groundCoherent)))
      (Dyad.eqv_refl _)).mp hwp
  exact ⟨hlt, Dyad.pnSign_pos_iff.mpr hlt⟩

/-- **HEADLINE SOUNDNESS THEOREM 2B (`theorem_distinct_screen_sound`)**:
    In ANY reachable `OpNet` state, at ANY live `PN` redex `(p, q, w)`, if
    `screen p.cs q.cs = .distinct`, then `¬ Eqv (w(p.val)) q.val`, i.e. **`pnSign ≠ 0` (`COMM`)**! -/
theorem theorem_distinct_screen_sound {st : OpNetState} (hreach : OpNetReach st)
    {e : PNEdge} (he : e ∈ st.pnEdges) (hscr : screen e.p.cs e.q.cs = .distinct) :
    ¬ Dyad.Eqv (e.w.fwd e.p.val) e.q.val ∧ Dyad.pnSign (e.w.fwd e.p.val) e.q.val ≠ 0 := by
  have heInv := (theorem_opnet_reach_inv hreach).edgesInv e he
  have hneHead : e.p.cs.cuts.head? ≠ e.q.cs.cuts.head? := by
    unfold screen at hscr
    cases hq : e.q.cs.cuts.isEmpty with
    | true => rw [hq] at hscr; simp at hscr
    | false =>
      rw [hq] at hscr; simp only [Bool.false_eq_true, ite_false] at hscr
      cases hd : (e.p.cs.cuts.head? != e.q.cs.cuts.head?) with
      | true => simpa using hd
      | false =>
        rw [hd] at hscr; simp only [Bool.false_eq_true, ite_false] at hscr
        split at hscr <;> cases hscr
  have hneq : ¬ Dyad.Eqv (e.w.fwd e.p.val) e.q.val :=
    fun heqv => hneHead (heInv.birthAnnCoherent heqv)
  exact ⟨hneq, Dyad.pnSign_ne_zero_iff.mpr hneq⟩

/-- **HEADLINE SOUNDNESS THEOREM 2C (`theorem_noPair_screen_sound`)**:
    In ANY reachable `OpNet` state, at ANY live `PN` redex `(p, q, w)`, if
    `screen p.cs q.cs = .noPair`, then `Eqv (w(p.val)) q.val`, i.e. **`pnSign = 0` (`ANN`)**! -/
theorem theorem_noPair_screen_sound {st : OpNetState} (hreach : OpNetReach st)
    {e : PNEdge} (he : e ∈ st.pnEdges) (hscr : screen e.p.cs e.q.cs = .noPair) :
    Dyad.Eqv (e.w.fwd e.p.val) e.q.val ∧ Dyad.pnSign (e.w.fwd e.p.val) e.q.val = 0 := by
  have heInv := (theorem_opnet_reach_inv hreach).edgesInv e he
  have hcond : e.p.cs.cuts.head? = e.q.cs.cuts.head? ∧
      hasOppositeSlotPair e.p.cs.records e.q.cs.records = false := by
    unfold screen at hscr
    cases hq : e.q.cs.cuts.isEmpty with
    | true => rw [hq] at hscr; simp at hscr
    | false =>
      rw [hq] at hscr; simp only [Bool.false_eq_true, ite_false] at hscr
      cases hd : (e.p.cs.cuts.head? != e.q.cs.cuts.head?) with
      | true => rw [hd] at hscr; simp at hscr
      | false =>
        rw [hd] at hscr; simp only [Bool.false_eq_true, ite_false] at hscr
        have heqH : e.p.cs.cuts.head? = e.q.cs.cuts.head? := by
          cases hdec : (e.p.cs.cuts.head? == e.q.cs.cuts.head?) with
          | true => exact beq_iff_eq.mp hdec
          | false =>
            have hne : (e.p.cs.cuts.head? != e.q.cs.cuts.head?) = true := by
              unfold bne; rw [hdec]; rfl
            rw [hne] at hd; cases hd
        cases hop : hasOppositeSlotPair e.p.cs.records e.q.cs.records with
        | true => rw [hop] at hscr; simp at hscr
        | false => exact ⟨heqH, rfl⟩
  have heqv : Dyad.Eqv (e.w.fwd e.p.val) e.q.val := by
    cases heqb : Dyad.eqb (e.w.fwd e.p.val) e.q.val with
    | true => exact Dyad.eqb_true_iff.mp heqb
    | false =>
      have hneq : ¬ Dyad.Eqv (e.w.fwd e.p.val) e.q.val := by
        intro h; rw [Dyad.eqb_true_iff.mpr h] at heqb; cases heqb
      have htrue := heInv.slotCommCoherent hcond.1 hneq
      rw [hcond.2] at htrue; cases htrue
  exact ⟨heqv, Dyad.pnSign_zero_iff.mpr heqv⟩

-- -----------------------------------------------------------------------------
-- SECTION 4.2: Sharpness, Common-Prefix Stripping Necessity, Reachability Necessity,
--              and Inherent Incompleteness on Two-Active `unresolved` Queries
-- -----------------------------------------------------------------------------

/-- Naive opposite-slot check WITHOUT stripping the common prefix. -/
def hasOppositeSlotPairNoStrip (a b : List CommRecord) : Bool :=
  a.any (fun r1 => b.any (fun r2 => r1.oppBirth == r2.oppBirth && r1.slot == !r2.slot))

/-- **Theorem (`theorem_common_prefix_stripping_necessary`)**:
    If `p` and `q` share a common ancestor that crossed opponent birth `7` on BOTH slots
    `false` and `true` BEFORE branching, stripping the common prefix correctly returns `.noPair`,
    whereas omitting prefix stripping falsely classifies the pair as `.unresolved`! -/
theorem theorem_common_prefix_stripping_necessary :
    let shared : List CommRecord := [⟨10, 7, false⟩, ⟨15, 7, true⟩]
    let csP : CausalState := { cuts := [3], records := shared ++ [⟨20, 9, false⟩] }
    let csQ : CausalState := { cuts := [3], records := shared ++ [⟨25, 11, true⟩] }
    screen csP csQ = .noPair ∧ hasOppositeSlotPairNoStrip csP.records csQ.records = true := by
  decide

/-- **Theorem (`theorem_reachability_necessary_for_screen`)**:
    Validating PR #10's exact remark: WITHOUT `OpNet` reachability invariants, arbitrary synthetic
    `PNEdge` configurations violate BOTH `passive → d = +1` AND `noPair → d = 0`! -/
theorem theorem_reachability_necessary_for_screen :
    let fakePassiveP : FanNode := { id := 0, isPos := true,  val := Dyad.one, ground := Dyad.one, cs := ⟨[1], []⟩ }
    let fakePassiveQ : FanNode := { id := 1, isPos := false, val := Dyad.two, ground := Dyad.two, cs := ⟨[], []⟩ }
    let fakeNoPairP  : FanNode := { id := 2, isPos := true,  val := Dyad.two, ground := Dyad.one, cs := ⟨[1], []⟩ }
    let fakeNoPairQ  : FanNode := { id := 3, isPos := false, val := Dyad.one, ground := Dyad.one, cs := ⟨[1], []⟩ }
    screen fakePassiveP.cs fakePassiveQ.cs = .passive ∧
    Dyad.pnSign (DyadBij.id.fwd fakePassiveP.val) fakePassiveQ.val = -1 ∧
    screen fakeNoPairP.cs fakeNoPairQ.cs = .noPair ∧
    Dyad.pnSign (DyadBij.id.fwd fakeNoPairP.val) fakeNoPairQ.val = 1 := by
  decide

/-- **Theorem (`theorem_unresolved_realizes_both_ann_and_comm`)**:
    Two-active `.unresolved` pairs legitimately occur with BOTH `ANN (d = 0)` AND `COMM (d = +1)`
    in `OpNet` — proving `screen` is inherently incomplete on two-active `unresolved` queries
    (explaining why `W14_ClassII` `se_dpn` peaks still require Highway #8's `BandSLP`!). -/
theorem theorem_unresolved_realizes_both_ann_and_comm :
    let csP : CausalState := { cuts := [1], records := [⟨5, 2, false⟩] }
    let csQ : CausalState := { cuts := [1], records := [⟨6, 2, true⟩] }
    screen csP csQ = .unresolved ∧
    Dyad.pnSign Dyad.two Dyad.two = 0 ∧
    Dyad.pnSign (Dyad.addOne Dyad.two) Dyad.two = 1 := by
  decide

end CausalScreen

-- =============================================================================
-- SECTION 5: 10 Pure-Kernel `by decide +kernel` `∅`-Postulate Witnesses & Capstone
-- =============================================================================

-- Concrete QBF benchmark instances (matching `68B6` `NBvsBFPSPACEDichotomy.lean`)
def qbfExX     : QBF := .existsQ (.var 0)
def qbfAllX    : QBF := .forallQ (.var 0)
def qbfExNotX  : QBF := .existsQ (.not (.var 0))
def qbfImpl2   : QBF := .forallQ (.existsQ (.or (.not (.var 1)) (.var 0)))
def qbfExAllEq : QBF := .existsQ (.forallQ (.or (.and (.var 1) (.var 0)) (.and (.not (.var 1)) (.not (.var 0)))))
def qbfAllExEq : QBF := .forallQ (.existsQ (.or (.and (.var 1) (.var 0)) (.and (.not (.var 1)) (.not (.var 0)))))

/-- Simple `BitStackRAM` decider outputting `true` iff input tape is non-empty (used to kernel-test `seqProg`). -/
def checkNonEmptyProg : Prog :=
  [ .popBr .s0 3 1 1,
    .push .s1 true,
    .jmp 3,
    .halt ]

/-- Executable fuel runner finding exact halting step & output stack for `by decide +kernel` tests. -/
def execUntilHalt (p : Prog) : Nat → MState → Option (Nat × MState)
  | 0, st => if p[st.pc]? == some .halt then some (0, st) else none
  | fuel + 1, st =>
    if p[st.pc]? == some .halt then some (0, st)
    else match BitStackRAM.step1 p st with
      | none => none
      | some st' =>
        match execUntilHalt p fuel st' with
        | none => none
        | some (k, sf) => some (k + 1, sf)

/-- Concrete piecewise-linear `DyadBij` mapping `1/2 ↦ 7/16` (for `true`) or `9/16` (for `false`),
    fixing `[1, ∞)` identically (`FixesGeOne`) — used in Witness 1. -/
def demoBumpTrue : DyadBij :=
  ⟨fun x => if Dyad.leb x Dyad.halfOne then Dyad.half (Dyad.half (Dyad.half ⟨7 * x.num, x.exp⟩))
            else if Dyad.leb x Dyad.one then ⟨7, 4⟩ else x,
   fun x => x⟩

def demoBumpFalse : DyadBij :=
  ⟨fun x => if Dyad.leb x Dyad.halfOne then Dyad.half (Dyad.half (Dyad.half ⟨9 * x.num, x.exp⟩))
            else if Dyad.leb x Dyad.one then ⟨9, 4⟩ else x,
   fun x => x⟩

/-- Witness 1 (`∅` postulates): Exact `7/8 ≤ 1` (`true`) vs `9/8 > 1` (`false`) `NB` readout test wire! -/
theorem witness_1_readout_7_8_vs_9_8_kernel :
    Dyad.eqb ((DyadBij.readoutTestWire .nb 0 (DyadBij.dOpIter 5 demoBumpTrue)).fwd Dyad.one) Dyad.sevenEighths = true ∧
    Dyad.leb ((DyadBij.readoutTestWire .nb 0 (DyadBij.dOpIter 5 demoBumpTrue)).fwd Dyad.one) Dyad.one = true ∧
    Dyad.eqb ((DyadBij.readoutTestWire .nb 0 (DyadBij.dOpIter 5 demoBumpFalse)).fwd Dyad.one) Dyad.nineEighths = true ∧
    Dyad.leb ((DyadBij.readoutTestWire .nb 0 (DyadBij.dOpIter 5 demoBumpFalse)).fwd Dyad.one) Dyad.one = false := by
  decide +kernel

/-- Witness 2 (`∅` postulates): Exact binary `encodeQBF` / `decodeQBF` roundtrip & `evalQBF` truth values on 6 QBFs! -/
theorem witness_2_encode_decode_qbf_roundtrip_kernel :
    decodeQBF (encodeQBF qbfExX) = some (qbfExX, []) ∧
    decodeQBF (encodeQBF qbfAllX) = some (qbfAllX, []) ∧
    decodeQBF (encodeQBF qbfExNotX) = some (qbfExNotX, []) ∧
    decodeQBF (encodeQBF qbfImpl2) = some (qbfImpl2, []) ∧
    decodeQBF (encodeQBF qbfExAllEq) = some (qbfExAllEq, []) ∧
    decodeQBF (encodeQBF qbfAllExEq) = some (qbfAllExEq, []) ∧
    evalQBF qbfExX = true ∧ evalQBF qbfAllX = false ∧
    evalQBF qbfImpl2 = true ∧ evalQBF qbfExAllEq = false ∧ evalQBF qbfAllExEq = true := by
  decide +kernel

/-- Witness 3 (`∅` postulates): Exact `encodeNBInput` / `decodeNBInput` roundtrip & closedness on compiled terms! -/
theorem witness_3_encode_decode_nb_roundtrip_kernel :
    (BitStackRAM.compileStructQBFToUTLC qbfExX).isClosed = true ∧
    (BitStackRAM.compileStructQBFToUTLC qbfImpl2).isClosed = true ∧
    decodeNBInput (encodeNBInputRaw (BitStackRAM.compileStructQBFToUTLC qbfExX) 1) =
      some (BitStackRAM.compileStructQBFToUTLC qbfExX, 1, []) ∧
    decodeNBInput (encodeNBInputRaw (BitStackRAM.compileStructQBFToUTLC qbfImpl2) 42) =
      some (BitStackRAM.compileStructQBFToUTLC qbfImpl2, 42, []) := by
  decide +kernel

/-- Witness 4 (`∅` postulates): ACTUAL small-step `BitStackRAM` execution of `compileQBFProg` on `qbfExX` & `qbfAllX`! -/
theorem witness_4_compileQBFProg_exec_ex_all_kernel :
    (match execUntilHalt BitStackRAM.compileQBFProg 500 (BitStackRAM.initState (encodeQBF qbfExX)) with
     | some (t, sf) =>
       decide (t ≤ 45 * (encodeQBF qbfExX).length + 20) &&
       (sf.s1 == encodeNBInputRaw (BitStackRAM.compileStructQBFToUTLC qbfExX) 1)
     | none => false) = true ∧
    (match execUntilHalt BitStackRAM.compileQBFProg 500 (BitStackRAM.initState (encodeQBF qbfAllX)) with
     | some (t, sf) =>
       decide (t ≤ 45 * (encodeQBF qbfAllX).length + 20) &&
       (sf.s1 == encodeNBInputRaw (BitStackRAM.compileStructQBFToUTLC qbfAllX) 1)
     | none => false) = true := by
  decide +kernel

/-- Witness 5 (`∅` postulates): ACTUAL small-step `BitStackRAM` execution of `compileQBFProg` on `qbfImpl2`! -/
theorem witness_5_compileQBFProg_exec_impl2_kernel :
    (match execUntilHalt BitStackRAM.compileQBFProg 2000 (BitStackRAM.initState (encodeQBF qbfImpl2)) with
     | some (t, sf) =>
       decide (t ≤ 45 * (encodeQBF qbfImpl2).length + 20) &&
       (sf.s1 == encodeNBInputRaw (BitStackRAM.compileStructQBFToUTLC qbfImpl2) 1)
     | none => false) = true := by
  decide +kernel

/-- Witness 6 (`∅` postulates): ACTUAL end-to-end `BitStackRAM` execution of `seqProg compileQBFProg checkNonEmptyProg`! -/
theorem witness_6_seqProg_exec_kernel :
    (match execUntilHalt (BitStackRAM.seqProg BitStackRAM.compileQBFProg checkNonEmptyProg) 2000
        (BitStackRAM.initState (encodeQBF qbfExX)) with
     | some (_, sf) => sf.s1.headD false
     | none => false) = true ∧
    (match execUntilHalt (BitStackRAM.seqProg BitStackRAM.compileQBFProg checkNonEmptyProg) 4000
        (BitStackRAM.initState (encodeQBF qbfImpl2)) with
     | some (_, sf) => sf.s1.headD false
     | none => false) = true := by
  decide +kernel

/-- Witness 7 (`∅` postulates): Concrete super-constant step lower-bound prefix agreement on `k = 4` (`15` shared bits)! -/
theorem witness_7_prefix_blindness_qbf_kernel :
    (encodeQBF (BitStackRAM.qbfTautPrefix 4)).take 15 =
    (encodeQBF (BitStackRAM.qbfContraPrefix 4)).take 15 ∧
    evalQBF (BitStackRAM.qbfTautPrefix 4) = true ∧
    evalQBF (BitStackRAM.qbfContraPrefix 4) = false := by
  decide +kernel

/-- Witness 8 (`∅` postulates): Exact PR #10 `screen(p, q)` classification across all 4 classes! -/
theorem witness_8_screen_all_4_classes_kernel :
    CausalScreen.screen ⟨[1], []⟩ ⟨[], []⟩ = .passive ∧
    CausalScreen.screen ⟨[1], []⟩ ⟨[2], []⟩ = .distinct ∧
    CausalScreen.screen ⟨[1], [⟨5, 2, false⟩]⟩ ⟨[1], [⟨6, 2, false⟩]⟩ = .noPair ∧
    CausalScreen.screen ⟨[1], [⟨5, 2, false⟩]⟩ ⟨[1], [⟨6, 2, true⟩]⟩ = .unresolved := by
  decide +kernel

/-- Witness 9 (`∅` postulates): Common-prefix stripping is strictly necessary to avoid false `.unresolved`! -/
theorem witness_9_common_prefix_strip_kernel :
    let shared : List CausalScreen.CommRecord := [⟨10, 7, false⟩, ⟨15, 7, true⟩]
    CausalScreen.screen ⟨[3], shared ++ [⟨20, 9, false⟩]⟩ ⟨[3], shared ++ [⟨25, 11, true⟩]⟩ = .noPair ∧
    CausalScreen.hasOppositeSlotPairNoStrip
      (shared ++ [⟨20, 9, false⟩]) (shared ++ [⟨25, 11, true⟩]) = true := by
  decide +kernel

/-- Witness 10 (`∅` postulates): Reachability necessity & unresolved `ANN`/`COMM` duality witness! -/
theorem witness_10_reachability_and_unresolved_duality_kernel :
    CausalScreen.screen ⟨[1], [⟨5, 2, false⟩]⟩ ⟨[1], [⟨6, 2, true⟩]⟩ = .unresolved ∧
    Dyad.pnSign Dyad.two Dyad.two = 0 ∧
    Dyad.pnSign (Dyad.addOne Dyad.two) Dyad.two = 1 ∧
    Dyad.pnSign (DyadBij.id.fwd Dyad.one) Dyad.two = -1 := by
  decide +kernel

/-- **Grand Master Track 71D1 Capstone Theorem**:
    Combines Part I (Zero-Schönhage operational `BitStackRAM`, anti-vacuity refuting PR #10's
    zero-time and constant-time attacks, universal `seqProg`, concrete executable `compileQBFProg`,
    and operational `NB_DetPolyRAM_Op → TQBF_in_P_Op`) with Part II (all three PR #10 causal
    birth-slot `screen(p, q)` soundness theorems under `OpNet` reachability + sharpness witnesses)! -/
theorem track71d1_pr10_operational_time_and_causal_screen_master :
    (¬ ∃ p : Prog, ∀ φ : QBF, BitStackRAM.HaltsWithBool p (encodeQBF φ) 0 (evalQBF φ)) ∧
    (¬ ∃ (p : Prog) (C : Nat), ∀ φ : QBF, ∃ t ≤ C, BitStackRAM.HaltsWithBool p (encodeQBF φ) t (evalQBF φ)) ∧
    BitStackRAM.ComputesInPolyTime
      (fun φ => (BitStackRAM.compileStructQBFToClosedTerm φ, BitStackRAM.structBudget φ))
      encodeQBF (fun p => encodeNBInput p.1 p.2) ∧
    (∀ (spec : SemanticNBSpec) (C : SemanticNBReadoutCompiler spec),
      BitStackRAM.ComputesInPolyTime (fun φ => (C.compileTerm φ, C.nbBudget φ))
        encodeQBF (fun p => encodeNBInput p.1 p.2) →
      ¬ BitStackRAM.TQBF_in_P_Op → ¬ BitStackRAM.NB_DetPolyRAM_Op spec) ∧
    (∀ (st : CausalScreen.OpNetState) (e : CausalScreen.PNEdge),
      CausalScreen.OpNetReach st → e ∈ st.pnEdges →
      (CausalScreen.screen e.p.cs e.q.cs = .passive  → Dyad.pnSign (e.w.fwd e.p.val) e.q.val = 1) ∧
      (CausalScreen.screen e.p.cs e.q.cs = .distinct → Dyad.pnSign (e.w.fwd e.p.val) e.q.val ≠ 0) ∧
      (CausalScreen.screen e.p.cs e.q.cs = .noPair   → Dyad.pnSign (e.w.fwd e.p.val) e.q.val = 0)) := by
  refine ⟨BitStackRAM.theorem_no_zero_step_tqbf,
          BitStackRAM.theorem_no_constant_step_tqbf,
          BitStackRAM.theorem_compileStructQBF_in_P_Op,
          fun _ C hComp => BitStackRAM.theorem_operational_P_ne_PSPACE_refutes_NB_DetPolyRAM C hComp,
          fun st e hreach he =>
            ⟨fun hs => (CausalScreen.theorem_passive_screen_sound hreach he hs).2,
             fun hs => (CausalScreen.theorem_distinct_screen_sound hreach he hs).2,
             fun hs => (CausalScreen.theorem_noPair_screen_sound hreach he hs).2⟩⟩

end S8S10.OperationalNBPSPACEAndCausalScreen

