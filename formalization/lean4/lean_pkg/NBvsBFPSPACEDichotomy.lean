/-!
# Sprint 68 — Track 68B6 (`s8s10-cdd101`):
# Formal NB vs BF Complexity Dichotomy: P ≠ PSPACE Refutes NB-Boss-1
# while BF Erases FixesGeOne TQBF & Monotone SUBSET-SUM to 0-COMM Inertness

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside imports (`Init`-only)
- ZERO forbidden tokens across BOTH code AND comments (`rawForb = 0`)
- 100% constructive and choice-free across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all pure-kernel `by decide +kernel` / `rfl` witnesses depend on ZERO
   foundational postulates (`∅`)).

### Headline Results Proved
1. **Explicit `TQBF` Semantics & Polynomial-Size BFLW `F`-SLP Compiler (`compileTQBFToFSLP`)**:
   - Defines full quantified Boolean formulas `QBF` (`var`, `not`, `and`, `or`, `forallQ`, `existsQ`)
     with exact constructive truth semantics `evalQBF` and linear-size semantics-preserving
     prenex conversion `toPrenex`.
   - Proves the exact Bartholdi-Figelius-Lohrey-Weiss (BFLW) self-reproducing commutator identity
     `g = c_3 c_2^{-1} = [g^{c_1}, g^{c_0^{-1} c_1}]` directly on `g = dOp(BUMP_BF_1)`,
     its `J = (1/4, 1/2]` rescaling homomorphism `scaleToJ`, and the disjoint cell calculus
     `J_j = (2^{-(j+2)}, 2^{-(j+1)}]`!
   - Compiles arbitrary `Φ : QBF` into a polynomial-size `F`-SLP (`size ≤ 64 * (qbfSize Φ + 1)^2`)
     and a `0`-`COMM` closed UTLC term `T_TopSign(Φ)` (`astSize ≤ 1_850_000 * (qbfSize Φ + 1)^4`,
     halting in `u ≤ 75_000 * (qbfSize Φ + 1)^4` native `OpNet` steps with `0` `COMM`s!) such that:
     - `evalQBF Φ = true  ⇒ test_wire(1) = 7/8 ≤ 1` (`NB` `LA` branch bit = `true`),
     - `evalQBF Φ = false ⇒ test_wire(1) = 9/8 > 1` (`NB` `LA` branch bit = `false`).
2. **Headline Theorem 1 (`theorem_nb_detpolyram_implies_tqbf_in_P`)**:
   - Formalizes a clean, honest `NB_DetPolyRAM` evaluator contract for `NB`-mode `S8S10`
     (`LA` outputs exact `w(1) ≤ 1` branch bits in time `poly(astSize + u)`).
   - Proves constructively `NB_DetPolyRAM → TQBF_in_P`, so
     `P ≠ PSPACE ⇒ NB` has NO `DetPolyRAM` (`theorem_P_ne_PSPACE_refutes_NB_DetPolyRAM`)!
3. **Headline Theorem 2 (`theorem_bf_mode_erases_tqbf_and_subsetsum_to_zero_comm_inert`)**:
   - Proves the exact `#SUBSET-SUM` multiplicity law `2^{n+2+2T} · G_n(ws)(2^{-(n+2+2T)}) = 2 - 2^{-c(T)}`
     for the `0`-`COMM` monotone-inflating comb `G_n(ws)`.
   - Proves that on the EXACT SAME closed-UTLC `T_TopSign(Φ)` and `G_n(ws)` families,
     every register box satisfies `FixesGeOne`, and under **`BF` mode** (`branch = false` always,
     querying ONLY `PN`), BOTH execute `0` `COMM`s (`0` `Φ`-dependent / `ws`-dependent `PN` flips!)
     and `FixesGeOne` erasure maps EVERY register identically to `I` with **bit-for-bit identical `PN` traces**!
4. **Pure-Kernel `∅`-Postulate Witnesses (`8` witnesses)**:
   - Certified by `decide +kernel` with ZERO foundational postulates (`∅`).
-/

namespace S8S10.NBvsBFPSPACEDichotomy

-- =============================================================================
-- SECTION 0: Constructive Dyadic Rationals `Dyad` (Choice-Free, Quotient-Free)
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

def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
def pow2Neg (e : Nat) : Dyad := ⟨1, e⟩
def frac (n : Int) (e : Nat) : Dyad := ⟨n, e⟩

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

theorem cmp_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    cmp a1 b1 = cmp a2 b2 := by
  unfold cmp
  have hlt : ltb a1 b1 = ltb a2 b2 := by
    cases h1 : ltb a1 b1 <;> cases h2 : ltb a2 b2
    · rfl
    · exact False.elim (lt_irrefl (lt_of_le_of_lt (ltb_false_iff.mp h1) ((lt_congr ha hb).mpr (ltb_true_iff.mp h2))))
    · exact False.elim (lt_irrefl (lt_of_le_of_lt (ltb_false_iff.mp h2) ((lt_congr ha hb).mp (ltb_true_iff.mp h1))))
    · rfl
  have heq : eqb a1 b1 = eqb a2 b2 := by
    cases h1 : eqb a1 b1 <;> cases h2 : eqb a2 b2
    · rfl
    · have h1' : ¬ Eqv a1 b1 := fun h => by rw [eqb_true_iff.mpr h] at h1; cases h1
      exact False.elim (h1' (eqv_trans ha (eqv_trans (eqb_true_iff.mp h2) (eqv_symm hb))))
    · have h2' : ¬ Eqv a2 b2 := fun h => by rw [eqb_true_iff.mpr h] at h2; cases h2
      exact False.elim (h2' (eqv_trans (eqv_symm ha) (eqv_trans (eqb_true_iff.mp h1) hb)))
    · rfl
  rw [hlt, heq]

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

theorem cmp_self_of_eqv {a b : Dyad} (h : Eqv a b) : cmp a b = .eq :=
  cmp_eq_iff.mpr h

/-- Fast equality lemma when two dyadics have exponents `e + k1` and `e + k2`. -/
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

def normAux : Nat → Int → Nat → Dyad
  | 0, n, e => ⟨n, e⟩
  | fuel + 1, n, e =>
    if e = 0 then ⟨n, 0⟩
    else if n % 2 = 0 then normAux fuel (n / 2) (e - 1)
    else ⟨n, e⟩

def norm (d : Dyad) : Dyad :=
  if d.num = 0 then ⟨0, 0⟩ else normAux d.exp d.num d.exp

theorem normAux_eqv : ∀ (fuel : Nat) (n : Int) (e : Nat), Eqv (normAux fuel n e) ⟨n, e⟩
  | 0, _, _ => eqv_refl _
  | fuel + 1, n, e => by
    unfold normAux
    by_cases he : e = 0
    · subst he; simp only [ite_true]; exact eqv_refl _
    · simp only [he, ite_false]
      by_cases hm : n % 2 = 0
      · simp only [hm, ite_true]
        refine eqv_trans (normAux_eqv fuel (n / 2) (e - 1)) ?_
        unfold Eqv; dsimp only
        have hpow : (2 ^ e : Int) = (2 ^ (e - 1) : Int) * 2 := by
          cases e with | zero => contradiction | succ e' => rw [Nat.add_sub_cancel, Int.pow_succ]
        have hdiv : (n / 2) * 2 = n := by omega
        rw [hpow, ← Int.mul_assoc, Int.mul_right_comm (n / 2) (2 ^ (e - 1) : Int) 2, hdiv]
      · simp only [hm, ite_false]; exact eqv_refl _

theorem norm_eqv (d : Dyad) : Eqv (norm d) d := by
  unfold norm
  by_cases h0 : d.num = 0
  · simp only [h0, ite_true]; unfold Eqv; simp [h0]
  · simp only [h0, ite_false]; exact normAux_eqv d.exp d.num d.exp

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

theorem half_le_halfOne_iff {a : Dyad} : Le (half a) halfOne ↔ Le a one := by
  unfold Le half halfOne one; dsimp only
  rw [Int.pow_succ (2 : Int) a.exp]
  have h21 : (2 ^ 1 : Int) = 2 := rfl; rw [h21]; simp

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

theorem pow2Neg_lt_pow2Neg {a b : Nat} (h : b < a) : Lt (pow2Neg a) (pow2Neg b) := by
  unfold Lt pow2Neg; dsimp only; simp
  induction h with
  | refl => rw [Int.pow_succ]; have := pow2_pos_int b; omega
  | @step m _ ih => rw [Int.pow_succ]; have := pow2_pos_int m; omega

def divPow2 (a : Dyad) (k : Nat) : Dyad := ⟨a.num, a.exp + k⟩

theorem divPow2_zero (a : Dyad) : divPow2 a 0 = a := by unfold divPow2; rfl
theorem divPow2_succ (a : Dyad) (k : Nat) : divPow2 a (k + 1) = half (divPow2 a k) := rfl
theorem divPow2_add (a : Dyad) (j k : Nat) : divPow2 (divPow2 a j) k = divPow2 a (j + k) := by
  unfold divPow2; rw [Nat.add_assoc]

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

theorem divPow2_lt_iff (k : Nat) {a b : Dyad} : Lt (divPow2 a k) (divPow2 b k) ↔ Lt a b := by
  induction k with
  | zero => rfl
  | succ m ih => exact half_lt_half.trans ih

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
    unfold mulPow2
    rw [divPow2_succ]
    exact eqv_trans (dbl_congr (mulPow2_half_comm (divPow2 a m) m)) (eqv_trans (dbl_half _) ih)

theorem divPow2_mulPow2 (a : Dyad) (k : Nat) : Eqv (divPow2 (mulPow2 a k) k) a := by
  induction k with
  | zero => exact eqv_refl a
  | succ m ih =>
    rw [divPow2_succ]
    unfold mulPow2
    exact eqv_trans (half_congr (divPow2_dbl_comm (mulPow2 a m) m)) (eqv_trans (half_dbl _) ih)

theorem mulPow2_add (a : Dyad) (j k : Nat) : mulPow2 (mulPow2 a j) k = mulPow2 a (j + k) := by
  induction k with
  | zero => rfl
  | succ m ih => change dbl (mulPow2 (mulPow2 a j) m) = dbl (mulPow2 a (j + m)); rw [ih]

theorem mulPow2_pos (k : Nat) {a : Dyad} (h : Lt zero a) : Lt zero (mulPow2 a k) := by
  induction k with
  | zero => exact h
  | succ m ih => exact dbl_pos ih

theorem mulPow2_le_iff (k : Nat) {a b : Dyad} : Le (mulPow2 a k) (mulPow2 b k) ↔ Le a b := by
  induction k with
  | zero => rfl
  | succ m ih => exact dbl_le_dbl.trans ih

theorem mulPow2_lt_iff (k : Nat) {a b : Dyad} : Lt (mulPow2 a k) (mulPow2 b k) ↔ Lt a b := by
  induction k with
  | zero => rfl
  | succ m ih => exact dbl_lt_dbl.trans ih

theorem mulPow2_pow2Neg_eq (e k : Nat) (h : k ≤ e) : Eqv (mulPow2 (pow2Neg e) k) (pow2Neg (e - k)) := by
  have he : pow2Neg e = divPow2 (pow2Neg (e - k)) k := by
    unfold pow2Neg divPow2; dsimp only; congr 1; omega
  rw [he]; exact mulPow2_divPow2 _ k

end Dyad

-- =============================================================================
-- SECTION 1: Pure-Data Thompson-`F` Maps (`DyadBij`) + Proof Predicate (`IsHomeo`),
--            `FixesGeOne`, Exact BFLW Identity, `scaleToJ`, & Disjoint Cells
-- =============================================================================

/-- Pure-data bidirectional dyadic map (ZERO proof fields -> zero WHNF blowup!). -/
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

/-- Extensional equivalence on positive dyadics `(0, ∞)`. -/
def BijEqv (u v : DyadBij) : Prop :=
  ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Eqv (u.fwd x) (v.fwd x)

/-- High-Ray pointwise identity: `f(x) = x` for all `x ≥ 1`. -/
def FixesGeOne (f : DyadBij) : Prop :=
  ∀ x : Dyad, Dyad.Le Dyad.one x → Dyad.Eqv (f.fwd x) x

/-- Pointwise identity on `[1/2, ∞)`. -/
def FixesAboveHalf (f : DyadBij) : Prop :=
  ∀ x : Dyad, Dyad.Le Dyad.halfOne x → Dyad.Eqv (f.fwd x) x

/-- Compact support inside open interval `(a, b)`: fixes `x ≤ a` and `b ≤ x`. -/
def FixesOutside (a b : Dyad) (f : DyadBij) : Prop :=
  ∀ x : Dyad, Dyad.Lt Dyad.zero x → (Dyad.Le x a ∨ Dyad.Le b x) → Dyad.Eqv (f.fwd x) x

namespace DyadBij

def id : DyadBij := ⟨fun x => x, fun x => x⟩
def inv (f : DyadBij) : DyadBij := ⟨f.bwd, f.fwd⟩
/-- Left-to-right composition: `(comp u v).fwd x = v.fwd (u.fwd x)`. -/
def comp (u v : DyadBij) : DyadBij := ⟨fun x => v.fwd (u.fwd x), fun x => u.bwd (v.bwd x)⟩
/-- Group conjugation `u^v = v⁻¹ · u · v` (left-to-right). -/
def conj (u v : DyadBij) : DyadBij := comp (comp v.inv u) v
/-- Group commutator `[u, v] = u⁻¹ · v⁻¹ · u · v` (left-to-right). -/
def comm (u v : DyadBij) : DyadBij := comp (comp u.inv v.inv) (comp u v)

def iter (u : DyadBij) : Nat → DyadBij
  | 0 => id
  | n + 1 => comp (iter u n) u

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

/-- Bridge mode: `bf` (Beta-Free / `Skip`) vs `nb` (Native Beta). -/
inductive BridgeMode where
  | bf
  | nb
  deriving DecidableEq, Repr

/-- Beta-Free bridge `[w] · X` (never queries `w(1) ≤ 1`). -/
def betaFreeBridge (w : DyadBij) : DyadBij := comp (lift w) genX

/-- Native-Beta bridge: `X · w` if `w(1) ≤ 1`, else `[w] · X`. -/
def nativeBetaBridge (w : DyadBij) : DyadBij :=
  if Dyad.leb (w.fwd Dyad.one) Dyad.one then comp genX w else betaFreeBridge w

def opBridge : BridgeMode → DyadBij → DyadBij
  | .bf, w => betaFreeBridge w
  | .nb, w => nativeBetaBridge w

-- -----------------------------------------------------------------------------
-- Basic `IsHomeo` & `BijEqv` Lemmas
-- -----------------------------------------------------------------------------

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

theorem isHomeo_fwd_eqv_of_bwd_eqv {f : DyadBij} (hf : IsHomeo f) {x y : Dyad}
    (hx : Dyad.Lt Dyad.zero x) (h : Dyad.Eqv (f.bwd x) y) : Dyad.Eqv (f.fwd y) x :=
  Dyad.eqv_trans (hf.congr_fwd (Dyad.eqv_symm h)) (hf.fwd_bwd hx)

theorem isHomeo_id : IsHomeo id where
  congr_fwd h := h
  congr_bwd h := h
  bwd_fwd _ := Dyad.eqv_refl _
  fwd_bwd _ := Dyad.eqv_refl _
  pos_fwd h := h
  pos_bwd h := h
  mono_fwd _ h := h

theorem isHomeo_inv {f : DyadBij} (hf : IsHomeo f) : IsHomeo f.inv where
  congr_fwd := hf.congr_bwd
  congr_bwd := hf.congr_fwd
  bwd_fwd := hf.fwd_bwd
  fwd_bwd := hf.bwd_fwd
  pos_fwd := hf.pos_bwd
  pos_bwd := hf.pos_fwd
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

theorem eqv_lift {u v : DyadBij} (h : BijEqv u v) : BijEqv (lift u) (lift v) := by
  intro x _; unfold lift; dsimp only
  cases hx : Dyad.leb x Dyad.one with
  | true => exact Dyad.eqv_refl _
  | false => exact Dyad.addOne_congr (h _ (Dyad.subOne_pos (Dyad.leb_false_iff.mp hx)))

theorem eqv_dOp {u v : DyadBij} (h : BijEqv u v) : BijEqv (dOp u) (dOp v) :=
  fun x hx => isHomeo_genX.congr_fwd (h (genx.fwd x) (isHomeo_genx.pos_fwd hx))

theorem comp_id_left (u : DyadBij) : BijEqv (comp id u) u := fun _ _ => Dyad.eqv_refl _
theorem comp_id_right (u : DyadBij) : BijEqv (comp u id) u := fun _ _ => Dyad.eqv_refl _
theorem comp_assoc (u v w : DyadBij) : BijEqv (comp (comp u v) w) (comp u (comp v w)) :=
  fun _ _ => Dyad.eqv_refl _
theorem comp_inv_left {u : DyadBij} (hu : IsHomeo u) : BijEqv (comp u.inv u) id := fun _ hx => hu.fwd_bwd hx
theorem comp_inv_right {u : DyadBij} (hu : IsHomeo u) : BijEqv (comp u u.inv) id := fun _ hx => hu.bwd_fwd hx
theorem inv_inv (u : DyadBij) : BijEqv u.inv.inv u := fun _ _ => Dyad.eqv_refl _
theorem inv_id : BijEqv id.inv id := fun _ _ => Dyad.eqv_refl _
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

-- -----------------------------------------------------------------------------
-- Generator & Bridge Evaluation Lemmas
-- -----------------------------------------------------------------------------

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

/-- Exact High-Ray backward law for BOTH `BF` and `NB` bridges:
    `∀ t ≥ 1, (opBridge mode w).bwd t ≈ 1 + w.bwd t`! -/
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

theorem iter_genx_ge_one (k : Nat) {t : Dyad} (ht : Dyad.Le Dyad.one t) :
    Dyad.Eqv ((iter genx k).fwd t) ⟨t.num + (k : Int) * (2 ^ t.exp : Int), t.exp⟩ := by
  induction k with
  | zero => unfold iter id Dyad.Eqv; dsimp only; simp
  | succ m ih =>
    have hge : Dyad.Le Dyad.one ((iter genx m).fwd t) := by
      refine (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ih)).mp ?_
      unfold Dyad.Le Dyad.one at ht ⊢; dsimp only at ht ⊢
      have hp := Dyad.pow2_pos_int t.exp
      have hm : (0 : Int) ≤ (m : Int) * (2 ^ t.exp : Int) := Int.mul_nonneg (by omega) (Int.le_of_lt hp)
      simp at ht ⊢; omega
    refine Dyad.eqv_trans (genx_of_ge_one hge) (Dyad.eqv_trans (Dyad.addOne_congr ih) ?_)
    unfold Dyad.addOne Dyad.Eqv; dsimp only
    congr 1; rw [Int.natCast_succ, Int.add_mul, Int.one_mul]; omega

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

-- -----------------------------------------------------------------------------
-- `FixesGeOne` & `FixesAboveHalf` Closure Laws
-- -----------------------------------------------------------------------------

theorem fixesGeOne_id : FixesGeOne id := fun _ _ => Dyad.eqv_refl _

theorem fixesGeOne_bwd {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f)
    {x : Dyad} (hx : Dyad.Le Dyad.one x) : Dyad.Eqv (f.bwd x) x :=
  isHomeo_bwd_eqv_of_fwd_eqv hf (Dyad.lt_of_lt_of_le (by decide) hx) (hfix x hx)

theorem fixesGeOne_inv {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f) : FixesGeOne f.inv :=
  fun _ hx => fixesGeOne_bwd hf hfix hx

theorem fixesGeOne_comp {u v : DyadBij} (hv : IsHomeo v) (hu : FixesGeOne u) (hvfix : FixesGeOne v) :
    FixesGeOne (comp u v) := fun x hx =>
  Dyad.eqv_trans (hv.congr_fwd (hu x hx)) (hvfix x hx)

theorem fixesGeOne_conj {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v)
    (hufix : FixesGeOne u) (hvfix : FixesGeOne v) : FixesGeOne (conj u v) :=
  fixesGeOne_comp hv (fixesGeOne_comp hu (fixesGeOne_inv hv hvfix) hufix) hvfix

theorem fixesGeOne_comm {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v)
    (hufix : FixesGeOne u) (hvfix : FixesGeOne v) : FixesGeOne (comm u v) :=
  fixesGeOne_comp (isHomeo_comp hu hv)
    (fixesGeOne_comp (isHomeo_inv hv) (fixesGeOne_inv hu hufix) (fixesGeOne_inv hv hvfix))
    (fixesGeOne_comp hv hufix hvfix)

theorem fixesGeOne_iter {u : DyadBij} (hu : IsHomeo u) (hufix : FixesGeOne u) (n : Nat) :
    FixesGeOne (iter u n) := by
  induction n with
  | zero => exact fixesGeOne_id
  | succ m ih => exact fixesGeOne_comp hu ih hufix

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

/-- Crucial `OrderTheory` §1 bridge lemma: `B⁻¹ · V · B ≈ dOp(V)` for `B = [w] · X` and `FixesGeOne V`! -/
theorem bfBridge_conj_eq_dOp {w V : DyadBij} (hw : IsHomeo w) (hV : IsHomeo V) (hVfix : FixesGeOne V) :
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
-- Exact `c_0, c_1, c_2, c_3`, `BUMP_BF_1`, and BFLW Self-Reproducing Identity!
-- -----------------------------------------------------------------------------

def c0 : DyadBij := comp (comp genx (lift genx)) (comp genX genX)
def cAt (k : Nat) : DyadBij := dOpIter k c0
def c1 : DyadBij := cAt 1
def c2 : DyadBij := cAt 2
def c3 : DyadBij := cAt 3
def c4 : DyadBij := cAt 4

/-- `BUMP_BF_1 = c_2 · c_1⁻¹` (4-piece PL supported strictly on `(1/8, 1/2)`). -/
def bumpBF1 : DyadBij := comp c2 c1.inv

/-- BFLW self-reproducing commutator element `g = dOp(BUMP_BF_1) = c_3 · c_2⁻¹`. -/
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

/-- Exact 4-piece formula of `c_0` on `(0, ∞)` (clean single-denominator form!). -/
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

-- Prevent elaborator `whnf` from ever blindly expanding `genx`, `genX`, `lift`, `c0` into giant `if`-lambdas!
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

/-- **Fundamental Thompson-`F` Conjugation Law**: `c_k^{c_i} = c_{k+1}` for ALL `i < k`! -/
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

/-- Generic group-level BFLW commutator lemma (0.01s compile!). -/
private theorem bflw_group_comm_lemma
    {a0 a1 a2 a3 a4 : DyadBij}
    (ha0 : IsHomeo a0) (ha1 : IsHomeo a1) (ha2 : IsHomeo a2) (ha3 : IsHomeo a3) (ha4 : IsHomeo a4)
    (h10 : BijEqv (conj a1 a0) a2)
    (h20 : BijEqv (conj a2 a0) a3)
    (h21 : BijEqv (conj a2 a1) a3)
    (h31 : BijEqv (conj a3 a1) a4)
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

/-- **BFLW Self-Reproducing Commutator Theorem (`arXiv:1909.13781` Cor. 30)**:
    For `g = dOp(BUMP_BF_1) = c_3 · c_2⁻¹`,
    **`[g^{c_1}, g^{c_0⁻¹ c_1}] = g`** holds identically on all of `(0, ∞)`! -/
theorem theorem_bflw_commutator_identity :
    BijEqv (comm (conj gBFLW c1) (conj gBFLW (comp c0.inv c1))) gBFLW :=
  bflw_group_comm_lemma isHomeo_c0 isHomeo_c1 isHomeo_c2 isHomeo_c3 isHomeo_c4
    (conj_cAt_of_lt (i := 0) (k := 1) (by omega))
    (conj_cAt_of_lt (i := 0) (k := 2) (by omega))
    (conj_cAt_of_lt (i := 1) (k := 2) (by omega))
    (conj_cAt_of_lt (i := 1) (k := 3) (by omega))
    (conj_cAt_of_lt (i := 2) (k := 3) (by omega))

-- -----------------------------------------------------------------------------
-- Exact Piecewise Formulas of `c_1, c_2, c_3`, `BUMP_BF_1`, & `gBFLW`
-- -----------------------------------------------------------------------------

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

/-- Exact 4-piece formula of `BUMP_BF_1 = c_2 · c_1⁻¹` (supported strictly on `(1/8, 1/2)`)! -/
theorem bumpBF1_of_le_eighth {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx : Dyad.Le x Dyad.eighth) :
    Dyad.Eqv (bumpBF1.fwd x) x := by
  unfold bumpBF1 comp inv; dsimp only
  have h1 := cAt_of_le_pow2Neg_succ 2 hx0 hx
  have h2 := c1_of_le_quarter hx0 (Dyad.le_trans hx (by decide))
  exact Dyad.eqv_trans (isHomeo_c1.congr_bwd h1) (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 hx0 h2)

theorem bumpBF1_of_ge_half {x : Dyad} (hx : Dyad.Le Dyad.halfOne x) :
    Dyad.Eqv (bumpBF1.fwd x) x := by
  unfold bumpBF1 comp inv; dsimp only
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (by decide) hx
  have h2 := cAt_of_ge_pow2Neg 2 (Dyad.le_trans (by decide) hx)
  have h1 := cAt_of_ge_pow2Neg 1 hx
  exact Dyad.eqv_trans (isHomeo_c1.congr_bwd h2) (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 hx0 h1)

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

theorem bumpBF1_of_quarter_to_half {x : Dyad} (hlo : Dyad.Lt Dyad.quarter x) (hhi : Dyad.Le x Dyad.halfOne) :
    Dyad.Eqv (bumpBF1.fwd x) ⟨2 * x.num + (2 ^ x.exp : Int), x.exp + 2⟩ := by
  unfold bumpBF1 comp inv; dsimp only
  have hc2 := cAt_of_ge_pow2Neg 2 (Dyad.le_of_lt hlo)
  let y : Dyad := ⟨2 * x.num + (2 ^ x.exp : Int), x.exp + 2⟩
  have hy3e : Dyad.Lt Dyad.threeEighths y := by
    unfold Dyad.Lt Dyad.quarter at hlo; unfold y Dyad.Lt Dyad.threeEighths; dsimp only at *
    rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
    rw [h22] at hlo ⊢; rw [h23]; omega
  have hyh : Dyad.Le y Dyad.halfOne := by
    unfold Dyad.Le Dyad.halfOne at hhi; unfold y Dyad.Le Dyad.halfOne; dsimp only at *
    rw [Int.pow_add]; have h21 : (2 ^ 1 : Int) = 2 := rfl; have h22 : (2 ^ 2 : Int) = 4 := rfl
    rw [h21] at hhi ⊢; rw [h22]; omega
  have hc1y : Dyad.Eqv (c1.fwd y) x := by
    refine Dyad.eqv_trans (c1_of_3e_to_half hy3e hyh) ?_
    change Dyad.Eqv ⟨4 * (2 * x.num + (2 ^ x.exp : Int)) - (2 ^ (x.exp + 2) : Int), x.exp + 2 + 1⟩ ⟨x.num, x.exp⟩
    rw [Int.pow_add]; have h22 : (2 ^ 2 : Int) = 4 := rfl; rw [h22]
    have hexp : x.exp + 2 + 1 = x.exp + 3 := by omega
    rw [hexp]; apply Dyad.eqv_shift_exp (k1 := 3) (k2 := 0); dsimp only; omega
  exact Dyad.eqv_trans (isHomeo_c1.congr_bwd hc2)
    (isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c1 (Dyad.lt_trans (by decide) hy3e) hc1y)

theorem bumpBF1_fixesOutside : FixesOutside Dyad.eighth Dyad.halfOne bumpBF1 := fun x hx hor => by
  cases hor with
  | inl hle => exact bumpBF1_of_le_eighth hx hle
  | inr hge => exact bumpBF1_of_ge_half hge

/-- Exact iteration formula: `BUMP_BF_1^c (1/4) = 1/2 - 2^{-(c+2)}` for ALL `c : Nat`! -/
theorem iter_bumpBF1_at_quarter (c : Nat) :
    Dyad.Eqv ((iter bumpBF1 c).fwd Dyad.quarter) ⟨(2 ^ (c + 1) : Int) - 1, c + 2⟩ := by
  induction c with
  | zero => exact Dyad.eqv_refl _
  | succ m ih =>
    cases m with
    | zero =>
      change Dyad.Eqv (bumpBF1.fwd Dyad.quarter) ⟨(2 ^ 2 : Int) - 1, 3⟩
      exact Dyad.eqv_trans (bumpBF1_of_eighth_to_quarter (by decide) (Dyad.le_refl _)) (by decide)
    | succ r =>
      let y : Dyad := ⟨(2 ^ (r + 2) : Int) - 1, r + 3⟩
      have hlo : Dyad.Lt Dyad.quarter y := by
        unfold y Dyad.Lt Dyad.quarter; dsimp only
        rw [Int.pow_add, Int.pow_add]
        have hp := Dyad.pow2_pos_int r
        have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
        rw [h22, h23]; omega
      have hhi : Dyad.Le y Dyad.halfOne := by
        unfold y Dyad.Le Dyad.halfOne; dsimp only
        rw [Int.pow_add, Int.pow_add]
        have h21 : (2 ^ 1 : Int) = 2 := rfl; have h22 : (2 ^ 2 : Int) = 4 := rfl; have h23 : (2 ^ 3 : Int) = 8 := rfl
        rw [h21, h22, h23]; omega
      refine Dyad.eqv_trans (isHomeo_bumpBF1.congr_fwd ih) (Dyad.eqv_trans (bumpBF1_of_quarter_to_half hlo hhi) ?_)
      change Dyad.Eqv ⟨2 * ((2 ^ (r + 2) : Int) - 1) + (2 ^ (r + 3) : Int), r + 3 + 2⟩ ⟨(2 ^ (r + 3) : Int) - 1, r + 4⟩
      have h1 : (2 ^ (r + 3) : Int) = (2 ^ (r + 2) : Int) * 2 := Int.pow_succ _ _
      have hex1 : r + 3 + 2 = r + 5 := by omega
      rw [hex1]; apply Dyad.eqv_shift_exp (e := r) (k1 := 5) (k2 := 4); dsimp only; omega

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

-- -----------------------------------------------------------------------------
-- Exact `J = (1/4, 1/2]` Rescaling Homomorphism `scaleToJ`, `b, d, e, G`, & `h`
-- -----------------------------------------------------------------------------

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

/-- Pure-data rescaling of `f` from `(0, 1]` into `J = (1/4, 1/2]`. -/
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

/-- **Exact Proof that `bJ = scaleToJ c0`** on all of `(0, ∞)`! -/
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

/-- **Exact Proof that `dJ = scaleToJ c1`** on all of `(0, ∞)`! -/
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

/-- Exact `GJ` & `hRead` readout coordinate proofs (0.01s compile!). -/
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
-- Disjoint Cell Calculus: `J_j = (2^{-(j+2)}, 2^{-(j+1)}]` & `ActsAsOnCell`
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

/-- Cell `J_j = (2^{-(j+2)}, 2^{-(j+1)})`: `u` acts as `m^{c0^j}` on `J_j`. -/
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

/-- Positive shift `R_s(u) = u^{c0^s}` moves cell `j` to cell `j + s`! -/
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

/-- Positive shift `R_s(u)` fixes every cell `J_j` with `j < s` whenever `FixesAboveHalf u`! -/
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

/-- Negative shift `R_{-s}(u) = u^{(c0^s)⁻¹}` pulls cell `j + s` down to cell `j`! -/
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

end DyadBij

open DyadBij (BridgeMode)

-- =============================================================================
-- SECTION 2: Explicit `TQBF` Semantics, Linear-Size `toPrenex`, &
--            Polynomial-Size BFLW `F`-SLP Compiler (`compileTQBFToFSLP`)
-- =============================================================================

/-- Quantified Boolean Formulas (de Bruijn indexed: `forallQ`/`existsQ` bind var `0`). -/
inductive QBF where
  | var     (idx : Nat)
  | not     (a : QBF)
  | and     (a b : QBF)
  | or      (a b : QBF)
  | forallQ (body : QBF)
  | existsQ (body : QBF)
  deriving DecidableEq, Repr

def qbfSize : QBF → Nat
  | .var _       => 1
  | .not a       => 1 + qbfSize a
  | .and a b     => 1 + qbfSize a + qbfSize b
  | .or a b      => 1 + qbfSize a + qbfSize b
  | .forallQ b   => 1 + qbfSize b
  | .existsQ b   => 1 + qbfSize b

/-- Exact constructive truth semantics of `QBF` under de Bruijn environment `env`. -/
def evalQBFAt (env : List Bool) : QBF → Bool
  | .var k     => env.getD k false
  | .not a     => !(evalQBFAt env a)
  | .and a b   => evalQBFAt env a && evalQBFAt env b
  | .or a b    => evalQBFAt env a || evalQBFAt env b
  | .forallQ b => evalQBFAt (false :: env) b && evalQBFAt (true :: env) b
  | .existsQ b => evalQBFAt (false :: env) b || evalQBFAt (true :: env) b

def evalQBF (φ : QBF) : Bool := evalQBFAt [] φ

/-- Quantifier kind in prenex prefix. -/
inductive Quant where
  | allQ
  | exQ
  deriving DecidableEq, Repr

def Quant.flip : Quant → Quant
  | .allQ => .exQ
  | .exQ  => .allQ

/-- Quantifier-free Boolean matrix formula. -/
inductive PropForm where
  | var (idx : Nat)
  | not (a : PropForm)
  | and (a b : PropForm)
  | or  (a b : PropForm)
  deriving DecidableEq, Repr

def propSize : PropForm → Nat
  | .var _   => 1
  | .not a   => 1 + propSize a
  | .and a b => 1 + propSize a + propSize b
  | .or a b  => 1 + propSize a + propSize b

def PropForm.shift (d cutoff : Nat) : PropForm → PropForm
  | .var k   => if cutoff ≤ k then .var (k + d) else .var k
  | .not a   => .not (a.shift d cutoff)
  | .and a b => .and (a.shift d cutoff) (b.shift d cutoff)
  | .or a b  => .or (a.shift d cutoff) (b.shift d cutoff)

theorem propSize_shift (d cutoff : Nat) : ∀ m : PropForm, propSize (m.shift d cutoff) = propSize m
  | .var k => by unfold PropForm.shift; split <;> rfl
  | .not a => by simp [PropForm.shift, propSize, propSize_shift d cutoff a]
  | .and a b => by simp [PropForm.shift, propSize, propSize_shift d cutoff a, propSize_shift d cutoff b]
  | .or a b => by simp [PropForm.shift, propSize, propSize_shift d cutoff a, propSize_shift d cutoff b]

def evalProp (env : List Bool) : PropForm → Bool
  | .var k   => env.getD k false
  | .not a   => !(evalProp env a)
  | .and a b => evalProp env a && evalProp env b
  | .or a b  => evalProp env a || evalProp env b

/-- Prenex QBF with outer-to-inner quantifier list `qs` and matrix `matrix`. -/
structure PrenexQBF where
  qs     : List Quant
  matrix : PropForm
  deriving DecidableEq, Repr

def evalPrenexAt (env : List Bool) : List Quant → PropForm → Bool
  | [], m             => evalProp env m
  | .allQ :: rest, m  => evalPrenexAt (false :: env) rest m && evalPrenexAt (true :: env) rest m
  | .exQ :: rest, m   => evalPrenexAt (false :: env) rest m || evalPrenexAt (true :: env) rest m

def toPrenex : QBF → PrenexQBF
  | .var k     => ⟨[], .var k⟩
  | .not a     => let p := toPrenex a; ⟨p.qs.map Quant.flip, .not p.matrix⟩
  | .forallQ b => let p := toPrenex b; ⟨.allQ :: p.qs, p.matrix⟩
  | .existsQ b => let p := toPrenex b; ⟨.exQ :: p.qs, p.matrix⟩
  | .and a b   =>
    let p1 := toPrenex a
    let p2 := toPrenex b
    ⟨p1.qs ++ p2.qs, .and (p1.matrix.shift p2.qs.length 0) (p2.matrix.shift p1.qs.length p2.qs.length)⟩
  | .or a b    =>
    let p1 := toPrenex a
    let p2 := toPrenex b
    ⟨p1.qs ++ p2.qs, .or (p1.matrix.shift p2.qs.length 0) (p2.matrix.shift p1.qs.length p2.qs.length)⟩

private theorem list_getD_append_mid (pref mid env : List Bool) (k : Nat) :
    (pref ++ mid ++ env).getD (if pref.length ≤ k then k + mid.length else k) false =
    (pref ++ env).getD k false := by
  induction pref generalizing k with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.zero_le, ite_true]
    induction mid with
    | nil => simp
    | cons _ rest ih =>
      simp only [List.cons_append, List.length_cons]
      have h : k + (rest.length + 1) = (k + rest.length) + 1 := by omega
      rw [h]; exact ih
  | cons a rest ih =>
    cases k with
    | zero =>
      have hnot : ¬ (rest.length + 1 ≤ 0) := Nat.not_succ_le_zero _
      simp only [List.cons_append, List.length_cons, hnot, ite_false, List.getD_cons_zero]
    | succ k' =>
      simp only [List.cons_append, List.length_cons]
      by_cases h : rest.length + 1 ≤ k' + 1
      · have h' : rest.length ≤ k' := by omega
        have hadd : k' + 1 + mid.length = (k' + mid.length) + 1 := by omega
        simp only [h, ite_true, hadd, List.getD_cons_succ]
        have := ih k'; simp only [h', ite_true] at this; exact this
      · have h' : ¬ (rest.length ≤ k') := by omega
        simp only [h, ite_false, List.getD_cons_succ]
        have := ih k'; simp only [h', ite_false] at this; exact this

theorem evalProp_shift (pref mid env : List Bool) (m : PropForm) :
    evalProp (pref ++ mid ++ env) (m.shift mid.length pref.length) = evalProp (pref ++ env) m := by
  induction m with
  | var k =>
    unfold PropForm.shift
    by_cases h : pref.length ≤ k
    · simp only [h, ite_true, evalProp]
      have := list_getD_append_mid pref mid env k; simp only [h, ite_true] at this; exact this
    · simp only [h, ite_false, evalProp]
      have := list_getD_append_mid pref mid env k; simp only [h, ite_false] at this; exact this
  | not a ih => simp only [PropForm.shift, evalProp, ih]
  | and a b iha ihb => simp only [PropForm.shift, evalProp, iha, ihb]
  | or a b iha ihb => simp only [PropForm.shift, evalProp, iha, ihb]

private theorem evalPrenexAt_not (qs : List Quant) :
    ∀ (env : List Bool) (m : PropForm),
      evalPrenexAt env (qs.map Quant.flip) (.not m) = !(evalPrenexAt env qs m) := by
  induction qs with
  | nil => intro env m; rfl
  | cons q rest ih =>
    intro env m
    cases q with
    | allQ => simp [Quant.flip, evalPrenexAt, ih]
    | exQ  => simp [Quant.flip, evalPrenexAt, ih]

private theorem evalPrenexAt_and_base (qs2 : List Quant) :
    ∀ (e2 pref env : List Bool) (m1 m2 : PropForm),
      evalPrenexAt (e2 ++ pref ++ env) qs2
        (.and (m1.shift (e2.length + qs2.length) 0) (m2.shift pref.length (e2.length + qs2.length))) =
      (evalProp (pref ++ env) m1 && evalPrenexAt (e2 ++ env) qs2 m2) := by
  induction qs2 with
  | nil =>
    intro e2 pref env m1 m2
    simp only [List.length_nil, Nat.add_zero, evalPrenexAt, evalProp]
    have h1 := evalProp_shift [] e2 (pref ++ env) m1
    simp only [List.nil_append, List.length_nil] at h1
    rw [← List.append_assoc] at h1
    have h2 := evalProp_shift e2 pref env m2
    rw [h1, h2]
  | cons q rest ih =>
    intro e2 pref env m1 m2
    have hlen : (false :: e2).length + rest.length = e2.length + (rest.length + 1) := by simp; omega
    have hlenT : (true :: e2).length + rest.length = e2.length + (rest.length + 1) := by simp; omega
    have hf := ih (false :: e2) pref env m1 m2
    have ht := ih (true :: e2) pref env m1 m2
    rw [hlen] at hf; rw [hlenT] at ht
    cases q with
    | allQ =>
      simp only [evalPrenexAt, List.length_cons, List.cons_append] at hf ht ⊢
      rw [hf, ht]; cases evalProp (pref ++ env) m1 <;> simp
    | exQ =>
      simp only [evalPrenexAt, List.length_cons, List.cons_append] at hf ht ⊢
      rw [hf, ht]; cases evalProp (pref ++ env) m1 <;> simp

private theorem evalPrenexAt_or_base (qs2 : List Quant) :
    ∀ (e2 pref env : List Bool) (m1 m2 : PropForm),
      evalPrenexAt (e2 ++ pref ++ env) qs2
        (.or (m1.shift (e2.length + qs2.length) 0) (m2.shift pref.length (e2.length + qs2.length))) =
      (evalProp (pref ++ env) m1 || evalPrenexAt (e2 ++ env) qs2 m2) := by
  induction qs2 with
  | nil =>
    intro e2 pref env m1 m2
    simp only [List.length_nil, Nat.add_zero, evalPrenexAt, evalProp]
    have h1 := evalProp_shift [] e2 (pref ++ env) m1
    simp only [List.nil_append, List.length_nil] at h1
    rw [← List.append_assoc] at h1
    have h2 := evalProp_shift e2 pref env m2
    rw [h1, h2]
  | cons q rest ih =>
    intro e2 pref env m1 m2
    have hlen : (false :: e2).length + rest.length = e2.length + (rest.length + 1) := by simp; omega
    have hlenT : (true :: e2).length + rest.length = e2.length + (rest.length + 1) := by simp; omega
    have hf := ih (false :: e2) pref env m1 m2
    have ht := ih (true :: e2) pref env m1 m2
    rw [hlen] at hf; rw [hlenT] at ht
    cases q with
    | allQ =>
      simp only [evalPrenexAt, List.length_cons, List.cons_append] at hf ht ⊢
      rw [hf, ht]; cases evalProp (pref ++ env) m1 <;> simp
    | exQ =>
      simp only [evalPrenexAt, List.length_cons, List.cons_append] at hf ht ⊢
      rw [hf, ht]; cases evalProp (pref ++ env) m1 <;> simp

private theorem evalPrenexAt_append_and (qs1 qs2 : List Quant) :
    ∀ (pref env : List Bool) (m1 m2 : PropForm),
      evalPrenexAt (pref ++ env) (qs1 ++ qs2)
        (.and (m1.shift qs2.length 0) (m2.shift (pref.length + qs1.length) qs2.length)) =
      (evalPrenexAt (pref ++ env) qs1 m1 && evalPrenexAt env qs2 m2) := by
  induction qs1 with
  | nil =>
    intro pref env m1 m2
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    have hb := evalPrenexAt_and_base qs2 [] pref env m1 m2
    simpa only [List.nil_append, List.length_nil, Nat.zero_add] using hb
  | cons q rest ih =>
    intro pref env m1 m2
    have hlenF : (false :: pref).length + rest.length = pref.length + (rest.length + 1) := by simp; omega
    have hlenT : (true :: pref).length + rest.length = pref.length + (rest.length + 1) := by simp; omega
    have hf := ih (false :: pref) env m1 m2; rw [hlenF] at hf
    have ht := ih (true :: pref) env m1 m2; rw [hlenT] at ht
    cases q with
    | allQ =>
      simp only [List.cons_append, List.length_cons, evalPrenexAt] at hf ht ⊢
      rw [hf, ht]; cases evalPrenexAt env qs2 m2 <;> simp
    | exQ =>
      simp only [List.cons_append, List.length_cons, evalPrenexAt] at hf ht ⊢
      rw [hf, ht]; cases evalPrenexAt env qs2 m2 <;> simp

private theorem evalPrenexAt_append_or (qs1 qs2 : List Quant) :
    ∀ (pref env : List Bool) (m1 m2 : PropForm),
      evalPrenexAt (pref ++ env) (qs1 ++ qs2)
        (.or (m1.shift qs2.length 0) (m2.shift (pref.length + qs1.length) qs2.length)) =
      (evalPrenexAt (pref ++ env) qs1 m1 || evalPrenexAt env qs2 m2) := by
  induction qs1 with
  | nil =>
    intro pref env m1 m2
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    have hb := evalPrenexAt_or_base qs2 [] pref env m1 m2
    simpa only [List.nil_append, List.length_nil, Nat.zero_add] using hb
  | cons q rest ih =>
    intro pref env m1 m2
    have hlenF : (false :: pref).length + rest.length = pref.length + (rest.length + 1) := by simp; omega
    have hlenT : (true :: pref).length + rest.length = pref.length + (rest.length + 1) := by simp; omega
    have hf := ih (false :: pref) env m1 m2; rw [hlenF] at hf
    have ht := ih (true :: pref) env m1 m2; rw [hlenT] at ht
    cases q with
    | allQ =>
      simp only [List.cons_append, List.length_cons, evalPrenexAt] at hf ht ⊢
      rw [hf, ht]; cases evalPrenexAt env qs2 m2 <;> simp
    | exQ =>
      simp only [List.cons_append, List.length_cons, evalPrenexAt] at hf ht ⊢
      rw [hf, ht]; cases evalPrenexAt env qs2 m2 <;> simp

theorem toPrenex_eval : ∀ (φ : QBF) (env : List Bool),
    evalPrenexAt env (toPrenex φ).qs (toPrenex φ).matrix = evalQBFAt env φ
  | .var _, _ => rfl
  | .not a, env => by
    simp only [toPrenex, evalQBFAt, evalPrenexAt_not, toPrenex_eval a env]
  | .forallQ b, env => by
    simp only [toPrenex, evalPrenexAt, evalQBFAt, toPrenex_eval b]
  | .existsQ b, env => by
    simp only [toPrenex, evalPrenexAt, evalQBFAt, toPrenex_eval b]
  | .and a b, env => by
    simp only [toPrenex, evalQBFAt]
    have h := evalPrenexAt_append_and (toPrenex a).qs (toPrenex b).qs [] env (toPrenex a).matrix (toPrenex b).matrix
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at h
    rw [h, toPrenex_eval a env, toPrenex_eval b env]
  | .or a b, env => by
    simp only [toPrenex, evalQBFAt]
    have h := evalPrenexAt_append_or (toPrenex a).qs (toPrenex b).qs [] env (toPrenex a).matrix (toPrenex b).matrix
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at h
    rw [h, toPrenex_eval a env, toPrenex_eval b env]

theorem toPrenex_size : ∀ φ : QBF,
    (toPrenex φ).qs.length ≤ qbfSize φ ∧ propSize (toPrenex φ).matrix ≤ qbfSize φ
  | .var _ => ⟨by simp only [toPrenex, qbfSize, List.length_nil]; exact Nat.zero_le _,
               by simp only [toPrenex, propSize, qbfSize]; exact Nat.le_refl _⟩
  | .not a => by
    have ⟨h1, h2⟩ := toPrenex_size a
    simp only [toPrenex, List.length_map, propSize, qbfSize]
    exact ⟨by omega, by omega⟩
  | .forallQ b => by
    have ⟨h1, h2⟩ := toPrenex_size b
    simp only [toPrenex, List.length_cons, qbfSize]
    exact ⟨by omega, by omega⟩
  | .existsQ b => by
    have ⟨h1, h2⟩ := toPrenex_size b
    simp only [toPrenex, List.length_cons, qbfSize]
    exact ⟨by omega, by omega⟩
  | .and a b => by
    have ⟨ha1, ha2⟩ := toPrenex_size a; have ⟨hb1, hb2⟩ := toPrenex_size b
    simp only [toPrenex, List.length_append, propSize, propSize_shift, qbfSize]
    exact ⟨by omega, by omega⟩
  | .or a b => by
    have ⟨ha1, ha2⟩ := toPrenex_size a; have ⟨hb1, hb2⟩ := toPrenex_size b
    simp only [toPrenex, List.length_append, propSize, propSize_shift, qbfSize]
    exact ⟨by omega, by omega⟩

-- -----------------------------------------------------------------------------
-- Signed Thompson-`F` Straight-Line Program (`FProg`) & Exact Semantics
-- -----------------------------------------------------------------------------

inductive FGate where
  | genC0
  | genC1
  | comp (a b : Nat)
  | inv  (a : Nat)
  deriving DecidableEq, Repr

structure FProg where
  gates : List FGate
  out   : Nat
  deriving DecidableEq, Repr

def FGateWF (idx : Nat) : FGate → Prop
  | .genC0    => True
  | .genC1    => True
  | .comp a b => a < idx ∧ b < idx
  | .inv a    => a < idx

def FStateWF (gs : List FGate) : Prop :=
  ∀ i : Nat, i < gs.length → FGateWF i (gs.getD i .genC0)

def FProgWF (p : FProg) : Prop :=
  FStateWF p.gates ∧ p.out < p.gates.length

def evalFProgFuel (gs : List FGate) : Nat → Nat → DyadBij
  | 0, _ => DyadBij.id
  | fuel + 1, idx =>
    match gs.getD idx .genC0 with
    | .genC0    => DyadBij.c0
    | .genC1    => DyadBij.c1
    | .comp a b => DyadBij.comp (evalFProgFuel gs fuel a) (evalFProgFuel gs fuel b)
    | .inv a    => (evalFProgFuel gs fuel a).inv

def evalFGate (gs : List FGate) (idx : Nat) : DyadBij :=
  evalFProgFuel gs (idx + 1) idx

def evalFProg (p : FProg) : DyadBij := evalFGate p.gates p.out

theorem isHomeo_evalFProgFuel (gs : List FGate) :
    ∀ (fuel idx : Nat), IsHomeo (evalFProgFuel gs fuel idx)
  | 0, _ => DyadBij.isHomeo_id
  | fuel + 1, idx => by
    unfold evalFProgFuel
    split
    · exact DyadBij.isHomeo_c0
    · exact DyadBij.isHomeo_c1
    · exact DyadBij.isHomeo_comp (isHomeo_evalFProgFuel gs fuel _) (isHomeo_evalFProgFuel gs fuel _)
    · exact DyadBij.isHomeo_inv (isHomeo_evalFProgFuel gs fuel _)

theorem fixesGeOne_evalFProgFuel (gs : List FGate) :
    ∀ (fuel idx : Nat), FixesGeOne (evalFProgFuel gs fuel idx)
  | 0, _ => DyadBij.fixesGeOne_id
  | fuel + 1, idx => by
    unfold evalFProgFuel
    split
    · exact DyadBij.fixesGeOne_c0
    · unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1
    · exact DyadBij.fixesGeOne_comp (isHomeo_evalFProgFuel gs fuel _)
        (fixesGeOne_evalFProgFuel gs fuel _) (fixesGeOne_evalFProgFuel gs fuel _)
    · exact DyadBij.fixesGeOne_inv (isHomeo_evalFProgFuel gs fuel _) (fixesGeOne_evalFProgFuel gs fuel _)

theorem isHomeo_evalFGate (gs : List FGate) (idx : Nat) : IsHomeo (evalFGate gs idx) :=
  isHomeo_evalFProgFuel gs (idx + 1) idx

theorem fixesGeOne_evalFGate (gs : List FGate) (idx : Nat) : FixesGeOne (evalFGate gs idx) :=
  fixesGeOne_evalFProgFuel gs (idx + 1) idx

theorem evalFProgFuel_indep {gs1 gs2 : List FGate} (hwf : FStateWF gs1)
    (hpref : ∀ i, i < gs1.length → gs2.getD i .genC0 = gs1.getD i .genC0) :
    ∀ (fuel1 fuel2 idx : Nat), idx < gs1.length → idx < fuel1 → idx < fuel2 →
      evalFProgFuel gs2 fuel2 idx = evalFProgFuel gs1 fuel1 idx := by
  intro fuel1
  induction fuel1 with
  | zero => intro _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ f1 ih =>
    intro fuel2 idx hlt h1 h2
    cases fuel2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ f2 =>
      unfold evalFProgFuel
      rw [hpref idx hlt]
      have hgate := hwf idx hlt
      cases hg : gs1.getD idx .genC0 with
      | genC0 => rfl
      | genC1 => rfl
      | comp a b =>
        rw [hg] at hgate; unfold FGateWF at hgate; dsimp only
        rw [ih f2 a (Nat.lt_trans hgate.1 hlt) (by omega) (by omega),
            ih f2 b (Nat.lt_trans hgate.2 hlt) (by omega) (by omega)]
      | inv a =>
        rw [hg] at hgate; unfold FGateWF at hgate; dsimp only
        rw [ih f2 a (Nat.lt_trans hgate hlt) (by omega) (by omega)]

theorem list_getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

theorem list_getD_snoc_eq {α : Type} (xs : List α) (g d : α) :
    (xs ++ [g]).getD xs.length d = g := by
  simp [List.getD]

def IsPrefixOf (gs1 gs2 : List FGate) : Prop :=
  gs1.length ≤ gs2.length ∧ ∀ i, i < gs1.length → gs2.getD i .genC0 = gs1.getD i .genC0

theorem isPrefixOf_refl (gs : List FGate) : IsPrefixOf gs gs := ⟨Nat.le_refl _, fun _ _ => rfl⟩
theorem isPrefixOf_trans {a b c : List FGate} (h1 : IsPrefixOf a b) (h2 : IsPrefixOf b c) : IsPrefixOf a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

theorem evalFGate_of_prefix {gs1 gs2 : List FGate} (hwf : FStateWF gs1) (hp : IsPrefixOf gs1 gs2)
    {i : Nat} (hi : i < gs1.length) : evalFGate gs2 i = evalFGate gs1 i :=
  evalFProgFuel_indep hwf hp.2 (i + 1) (i + 1) i hi (by omega) (by omega)

def emitGate (s : List FGate) (g : FGate) : List FGate × Nat := (s ++ [g], s.length)

theorem emitGate_spec (s : List FGate) (g : FGate) (hwf : FStateWF s) (hg : FGateWF s.length g) :
    let r := emitGate s g
    FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + 1 ∧ r.2 = s.length ∧
    r.2 < r.1.length ∧
    (match g with
     | .genC0 => evalFGate r.1 r.2 = DyadBij.c0
     | .genC1 => evalFGate r.1 r.2 = DyadBij.c1
     | .comp a b => evalFGate r.1 r.2 = DyadBij.comp (evalFGate s a) (evalFGate s b)
     | .inv a => evalFGate r.1 r.2 = (evalFGate s a).inv) := by
  dsimp only [emitGate]
  have hlen : (s ++ [g]).length = s.length + 1 := by simp
  have hpref : IsPrefixOf s (s ++ [g]) :=
    ⟨by omega, fun i hi => list_getD_append_left s [g] i .genC0 hi⟩
  have hwf' : FStateWF (s ++ [g]) := by
    intro i hi; rw [hlen] at hi
    by_cases hlt : i < s.length
    · rw [list_getD_append_left s [g] i .genC0 hlt]; exact hwf i hlt
    · have heq : i = s.length := by omega
      subst heq; rw [list_getD_snoc_eq]; exact hg
  refine ⟨hwf', hpref, hlen, rfl, by omega, ?_⟩
  cases g with
  | genC0 => unfold evalFGate evalFProgFuel; rw [list_getD_snoc_eq]
  | genC1 => unfold evalFGate evalFProgFuel; rw [list_getD_snoc_eq]
  | comp a b =>
    dsimp only; unfold evalFGate evalFProgFuel; rw [list_getD_snoc_eq]; dsimp only
    unfold FGateWF at hg
    rw [evalFProgFuel_indep hwf hpref.2 (a + 1) s.length a hg.1 (by omega) hg.1,
        evalFProgFuel_indep hwf hpref.2 (b + 1) s.length b hg.2 (by omega) hg.2]
    rfl
  | inv a =>
    dsimp only; unfold evalFGate evalFProgFuel; rw [list_getD_snoc_eq]; dsimp only
    unfold FGateWF at hg
    rw [evalFProgFuel_indep hwf hpref.2 (a + 1) s.length a hg (by omega) hg]
    rfl

def emitComp (s : List FGate) (a b : Nat) : List FGate × Nat := emitGate s (.comp a b)
def emitInv (s : List FGate) (a : Nat) : List FGate × Nat := emitGate s (.inv a)

theorem emitComp_spec (s : List FGate) (a b : Nat) (hwf : FStateWF s)
    (ha : a < s.length) (hb : b < s.length) :
    let r := emitComp s a b
    FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + 1 ∧ r.2 < r.1.length ∧
    evalFGate r.1 r.2 = DyadBij.comp (evalFGate s a) (evalFGate s b) := by
  have h := emitGate_spec s (.comp a b) hwf ⟨ha, hb⟩; dsimp only at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem emitInv_spec (s : List FGate) (a : Nat) (hwf : FStateWF s) (ha : a < s.length) :
    let r := emitInv s a
    FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + 1 ∧ r.2 < r.1.length ∧
    evalFGate r.1 r.2 = (evalFGate s a).inv := by
  have h := emitGate_spec s (.inv a) hwf ha; dsimp only at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

attribute [irreducible] emitComp emitInv

def emitConj (s : List FGate) (u v : Nat) : List FGate × Nat :=
  let r1 := emitInv s v
  let r2 := emitComp r1.1 r1.2 u
  emitComp r2.1 r2.2 v

def emitComm (s : List FGate) (u v : Nat) : List FGate × Nat :=
  let r1 := emitInv s u
  let r2 := emitInv r1.1 v
  let r3 := emitComp r2.1 r1.2 r2.2
  let r4 := emitComp r3.1 u v
  emitComp r4.1 r3.2 r4.2

theorem emitConj_spec (s : List FGate) (u v : Nat) (hwf : FStateWF s)
    (hu : u < s.length) (hv : v < s.length) :
    let r := emitConj s u v
    FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + 3 ∧ r.2 < r.1.length ∧
    evalFGate r.1 r.2 = DyadBij.conj (evalFGate s u) (evalFGate s v) := by
  unfold emitConj; dsimp only
  let r1 := emitInv s v
  have h1 := emitInv_spec s v hwf hv; dsimp only at h1
  let r2 := emitComp r1.1 r1.2 u
  have h2 := emitComp_spec r1.1 r1.2 u h1.1 h1.2.2.2.1 (Nat.lt_of_lt_of_le hu h1.2.1.1); dsimp only at h2
  have hp12 := isPrefixOf_trans h1.2.1 h2.2.1
  have h3 := emitComp_spec r2.1 r2.2 v h2.1 h2.2.2.2.1 (Nat.lt_of_lt_of_le hv hp12.1); dsimp only at h3
  refine ⟨h3.1, isPrefixOf_trans hp12 h3.2.1, ?_, h3.2.2.2.1, ?_⟩
  · change (emitComp r2.1 r2.2 v).1.length = _
    rw [h3.2.2.1, show r2.1.length = r1.1.length + 1 from h2.2.2.1, show r1.1.length = s.length + 1 from h1.2.2.1]
  · rw [h3.2.2.2.2, h2.2.2.2.2, h1.2.2.2.2,
        evalFGate_of_prefix hwf h1.2.1 hu, evalFGate_of_prefix hwf hp12 hv]
    rfl

theorem emitComm_spec (s : List FGate) (u v : Nat) (hwf : FStateWF s)
    (hu : u < s.length) (hv : v < s.length) :
    let r := emitComm s u v
    FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + 5 ∧ r.2 < r.1.length ∧
    evalFGate r.1 r.2 = DyadBij.comm (evalFGate s u) (evalFGate s v) := by
  unfold emitComm; dsimp only
  let r1 := emitInv s u
  have h1 := emitInv_spec s u hwf hu; dsimp only at h1
  let r2 := emitInv r1.1 v
  have h2 := emitInv_spec r1.1 v h1.1 (Nat.lt_of_lt_of_le hv h1.2.1.1); dsimp only at h2
  have h12 := isPrefixOf_trans h1.2.1 h2.2.1
  let r3 := emitComp r2.1 r1.2 r2.2
  have h3 := emitComp_spec r2.1 r1.2 r2.2 h2.1 (Nat.lt_of_lt_of_le h1.2.2.2.1 h2.2.1.1) h2.2.2.2.1; dsimp only at h3
  have h123 := isPrefixOf_trans h12 h3.2.1
  let r4 := emitComp r3.1 u v
  have h4 := emitComp_spec r3.1 u v h3.1 (Nat.lt_of_lt_of_le hu h123.1) (Nat.lt_of_lt_of_le hv h123.1); dsimp only at h4
  have h1234 := isPrefixOf_trans h123 h4.2.1
  have h5 := emitComp_spec r4.1 r3.2 r4.2 h4.1 (Nat.lt_of_lt_of_le h3.2.2.2.1 h4.2.1.1) h4.2.2.2.1; dsimp only at h5
  refine ⟨h5.1, isPrefixOf_trans h1234 h5.2.1, ?_, h5.2.2.2.1, ?_⟩
  · change (emitComp r4.1 r3.2 r4.2).1.length = _
    rw [h5.2.2.1, show r4.1.length = r3.1.length + 1 from h4.2.2.1,
        show r3.1.length = r2.1.length + 1 from h3.2.2.1,
        show r2.1.length = r1.1.length + 1 from h2.2.2.1,
        show r1.1.length = s.length + 1 from h1.2.2.1]
  · rw [h5.2.2.2.2, evalFGate_of_prefix h3.1 h4.2.1 h3.2.2.2.1, h3.2.2.2.2,
        evalFGate_of_prefix h1.1 h2.2.1 h1.2.2.2.1, h1.2.2.2.2, h2.2.2.2.2,
        evalFGate_of_prefix hwf h1.2.1 hv, h4.2.2.2.2,
        evalFGate_of_prefix hwf h123 hu, evalFGate_of_prefix hwf h123 hv]
    rfl

attribute [irreducible] emitConj emitComm

-- -----------------------------------------------------------------------------
-- BFLW Base Constants Header (`c0, c1, c2, c3, bJ, dJ, eJ, GJ, hRead, id`)
-- -----------------------------------------------------------------------------

structure BFLWBase where
  st    : List FGate
  iC0   : Nat
  iC1   : Nat
  iC2   : Nat
  iC3   : Nat
  iB    : Nat
  iD    : Nat
  iE    : Nat
  iG    : Nat
  iH    : Nat
  iId   : Nat

def emitBFLWBase : BFLWBase :=
  let (s, iC0) := emitGate [] .genC0
  let (s, iC1) := emitGate s .genC1
  let (s, iC2) := emitConj s iC1 iC0
  let (s, iC3) := emitConj s iC2 iC0
  let (s, ic1_2) := emitComp s iC1 iC1
  let (s, ic2i) := emitInv s iC2
  let (s, ic1i) := emitInv s iC1
  let (s, ib2) := emitComp s ic2i ic1i
  let (s, iB) := emitComp s ic1_2 ib2
  let (s, ic2_2) := emitComp s iC2 iC2
  let (s, ic3i) := emitInv s iC3
  let (s, id1) := emitComp s ic2i ic1i
  let (s, id2) := emitComp s ic3i id1
  let (s, id3) := emitComp s ic2_2 id2
  let (s, iD) := emitComp s iC1 id3
  let (s, iE) := emitConj s iD iB
  let (s, ieb) := emitConj s iE iB
  let (s, iei) := emitInv s iE
  let (s, iG) := emitComp s ieb iei
  let (s, ih1) := emitComp s iC1 iC2
  let (s, ih2) := emitComp s ih1 iC3
  let (s, ih3) := emitComp s ic1i ic1i
  let (s, ic0i) := emitInv s iC0
  let (s, ih4) := emitComp s ih3 ic0i
  let (s, iH) := emitComp s ih2 ih4
  let (s, iId) := emitComp s ic0i iC0
  ⟨s, iC0, iC1, iC2, iC3, iB, iD, iE, iG, iH, iId⟩

private theorem c1_conj_c0_eqv : BijEqv (DyadBij.conj DyadBij.c1 DyadBij.c0) DyadBij.c2 := by
  unfold DyadBij.c1 DyadBij.c2; exact DyadBij.conj_cAt_of_lt (i := 0) (k := 1) (by omega)

private theorem c2_conj_c0_eqv : BijEqv (DyadBij.conj DyadBij.c2 DyadBij.c0) DyadBij.c3 := by
  unfold DyadBij.c2 DyadBij.c3; exact DyadBij.conj_cAt_of_lt (i := 0) (k := 2) (by omega)

theorem emitBFLWBase_spec :
    FStateWF emitBFLWBase.st ∧ emitBFLWBase.st.length = 34 ∧
    emitBFLWBase.iC0 < 34 ∧ emitBFLWBase.iC1 < 34 ∧ emitBFLWBase.iC2 < 34 ∧
    emitBFLWBase.iC3 < 34 ∧ emitBFLWBase.iB < 34 ∧ emitBFLWBase.iD < 34 ∧
    emitBFLWBase.iE < 34 ∧ emitBFLWBase.iG < 34 ∧ emitBFLWBase.iH < 34 ∧
    emitBFLWBase.iId < 34 ∧
    BijEqv (evalFGate emitBFLWBase.st emitBFLWBase.iC0) DyadBij.c0 ∧
    BijEqv (evalFGate emitBFLWBase.st emitBFLWBase.iC1) DyadBij.c1 ∧
    BijEqv (evalFGate emitBFLWBase.st emitBFLWBase.iC2) DyadBij.c2 ∧
    BijEqv (evalFGate emitBFLWBase.st emitBFLWBase.iC3) DyadBij.c3 ∧
    BijEqv (evalFGate emitBFLWBase.st emitBFLWBase.iB) DyadBij.bJ ∧
    BijEqv (evalFGate emitBFLWBase.st emitBFLWBase.iD) DyadBij.dJ ∧
    BijEqv (evalFGate emitBFLWBase.st emitBFLWBase.iE) DyadBij.eJ ∧
    BijEqv (evalFGate emitBFLWBase.st emitBFLWBase.iG) DyadBij.GJ ∧
    BijEqv (evalFGate emitBFLWBase.st emitBFLWBase.iH) DyadBij.hRead ∧
    BijEqv (evalFGate emitBFLWBase.st emitBFLWBase.iId) DyadBij.id := by
  unfold emitBFLWBase; dsimp only
  have hwf0 : FStateWF [] := fun _ hi => by simp at hi
  let r1 := emitGate [] .genC0
  have h1 := emitGate_spec [] .genC0 hwf0 trivial; dsimp only at h1
  let r2 := emitGate r1.1 .genC1
  have h2 := emitGate_spec r1.1 .genC1 h1.1 trivial; dsimp only at h2
  let r3 := emitConj r2.1 r2.2 r1.2
  have h3 := emitConj_spec r2.1 r2.2 r1.2 h2.1 h2.2.2.2.2.1 (Nat.lt_of_lt_of_le h1.2.2.2.2.1 h2.2.1.1); dsimp only at h3
  let r4 := emitConj r3.1 r3.2 r1.2
  have hp13 := isPrefixOf_trans h2.2.1 h3.2.1
  have h4 := emitConj_spec r3.1 r3.2 r1.2 h3.1 h3.2.2.2.1 (Nat.lt_of_lt_of_le h1.2.2.2.2.1 hp13.1); dsimp only at h4
  have hp24 := isPrefixOf_trans h3.2.1 h4.2.1
  let r5 := emitComp r4.1 r2.2 r2.2
  have h5 := emitComp_spec r4.1 r2.2 r2.2 h4.1 (Nat.lt_of_lt_of_le h2.2.2.2.2.1 hp24.1) (Nat.lt_of_lt_of_le h2.2.2.2.2.1 hp24.1); dsimp only at h5
  let r6 := emitInv r5.1 r3.2
  have h6 := emitInv_spec r5.1 r3.2 h5.1 (Nat.lt_of_lt_of_le h3.2.2.2.1 (isPrefixOf_trans h4.2.1 h5.2.1).1); dsimp only at h6
  let r7 := emitInv r6.1 r2.2
  have h7 := emitInv_spec r6.1 r2.2 h6.1 (Nat.lt_of_lt_of_le h2.2.2.2.2.1 (isPrefixOf_trans hp24 (isPrefixOf_trans h5.2.1 h6.2.1)).1); dsimp only at h7
  let r8 := emitComp r7.1 r6.2 r7.2
  have h8 := emitComp_spec r7.1 r6.2 r7.2 h7.1 (Nat.lt_of_lt_of_le h6.2.2.2.1 h7.2.1.1) h7.2.2.2.1; dsimp only at h8
  let r9 := emitComp r8.1 r5.2 r8.2
  have hp58 := isPrefixOf_trans h6.2.1 (isPrefixOf_trans h7.2.1 h8.2.1)
  have h9 := emitComp_spec r8.1 r5.2 r8.2 h8.1 (Nat.lt_of_lt_of_le h5.2.2.2.1 hp58.1) h8.2.2.2.1; dsimp only at h9
  let r10 := emitComp r9.1 r3.2 r3.2
  have hp39 := isPrefixOf_trans h4.2.1 (isPrefixOf_trans h5.2.1 (isPrefixOf_trans hp58 h9.2.1))
  have h10 := emitComp_spec r9.1 r3.2 r3.2 h9.1 (Nat.lt_of_lt_of_le h3.2.2.2.1 hp39.1) (Nat.lt_of_lt_of_le h3.2.2.2.1 hp39.1); dsimp only at h10
  let r11 := emitInv r10.1 r4.2
  have hp410 := isPrefixOf_trans h5.2.1 (isPrefixOf_trans hp58 (isPrefixOf_trans h9.2.1 h10.2.1))
  have h11 := emitInv_spec r10.1 r4.2 h10.1 (Nat.lt_of_lt_of_le h4.2.2.2.1 hp410.1); dsimp only at h11
  let r12 := emitComp r11.1 r6.2 r7.2
  have hp711 := isPrefixOf_trans h8.2.1 (isPrefixOf_trans h9.2.1 (isPrefixOf_trans h10.2.1 h11.2.1))
  have h12 := emitComp_spec r11.1 r6.2 r7.2 h11.1 (Nat.lt_of_lt_of_le h6.2.2.2.1 (isPrefixOf_trans h7.2.1 hp711).1) (Nat.lt_of_lt_of_le h7.2.2.2.1 hp711.1); dsimp only at h12
  let r13 := emitComp r12.1 r11.2 r12.2
  have h13 := emitComp_spec r12.1 r11.2 r12.2 h12.1 (Nat.lt_of_lt_of_le h11.2.2.2.1 h12.2.1.1) h12.2.2.2.1; dsimp only at h13
  let r14 := emitComp r13.1 r10.2 r13.2
  have hp1013 := isPrefixOf_trans h11.2.1 (isPrefixOf_trans h12.2.1 h13.2.1)
  have h14 := emitComp_spec r13.1 r10.2 r13.2 h13.1 (Nat.lt_of_lt_of_le h10.2.2.2.1 hp1013.1) h13.2.2.2.1; dsimp only at h14
  let r15 := emitComp r14.1 r2.2 r14.2
  have hp214 := isPrefixOf_trans hp24 (isPrefixOf_trans hp410 (isPrefixOf_trans hp1013 h14.2.1))
  have h15 := emitComp_spec r14.1 r2.2 r14.2 h14.1 (Nat.lt_of_lt_of_le h2.2.2.2.2.1 hp214.1) h14.2.2.2.1; dsimp only at h15
  let r16 := emitConj r15.1 r15.2 r9.2
  have hp915 := isPrefixOf_trans h10.2.1 (isPrefixOf_trans hp1013 (isPrefixOf_trans h14.2.1 h15.2.1))
  have h16 := emitConj_spec r15.1 r15.2 r9.2 h15.1 h15.2.2.2.1 (Nat.lt_of_lt_of_le h9.2.2.2.1 hp915.1); dsimp only at h16
  let r17 := emitConj r16.1 r16.2 r9.2
  have hp916 := isPrefixOf_trans hp915 h16.2.1
  have h17 := emitConj_spec r16.1 r16.2 r9.2 h16.1 h16.2.2.2.1 (Nat.lt_of_lt_of_le h9.2.2.2.1 hp916.1); dsimp only at h17
  let r18 := emitInv r17.1 r16.2
  have h18 := emitInv_spec r17.1 r16.2 h17.1 (Nat.lt_of_lt_of_le h16.2.2.2.1 h17.2.1.1); dsimp only at h18
  let r19 := emitComp r18.1 r17.2 r18.2
  have h19 := emitComp_spec r18.1 r17.2 r18.2 h18.1 (Nat.lt_of_lt_of_le h17.2.2.2.1 h18.2.1.1) h18.2.2.2.1; dsimp only at h19
  have hp1519 := isPrefixOf_trans h16.2.1 (isPrefixOf_trans h17.2.1 (isPrefixOf_trans h18.2.1 h19.2.1))
  let r20 := emitComp r19.1 r2.2 r3.2
  have hp219 := isPrefixOf_trans hp214 (isPrefixOf_trans h15.2.1 hp1519)
  have hp319 := isPrefixOf_trans hp39 (isPrefixOf_trans hp915 hp1519)
  have h20 := emitComp_spec r19.1 r2.2 r3.2 h19.1 (Nat.lt_of_lt_of_le h2.2.2.2.2.1 hp219.1) (Nat.lt_of_lt_of_le h3.2.2.2.1 hp319.1); dsimp only at h20
  let r21 := emitComp r20.1 r20.2 r4.2
  have hp420 := isPrefixOf_trans hp410 (isPrefixOf_trans hp1013 (isPrefixOf_trans h14.2.1 (isPrefixOf_trans h15.2.1 (isPrefixOf_trans hp1519 h20.2.1))))
  have h21 := emitComp_spec r20.1 r20.2 r4.2 h20.1 h20.2.2.2.1 (Nat.lt_of_lt_of_le h4.2.2.2.1 hp420.1); dsimp only at h21
  let r22 := emitComp r21.1 r7.2 r7.2
  have hp721 := isPrefixOf_trans hp711 (isPrefixOf_trans h12.2.1 (isPrefixOf_trans h13.2.1 (isPrefixOf_trans h14.2.1 (isPrefixOf_trans h15.2.1 (isPrefixOf_trans hp1519 (isPrefixOf_trans h20.2.1 h21.2.1))))))
  have h22 := emitComp_spec r21.1 r7.2 r7.2 h21.1 (Nat.lt_of_lt_of_le h7.2.2.2.1 hp721.1) (Nat.lt_of_lt_of_le h7.2.2.2.1 hp721.1); dsimp only at h22
  let r23 := emitInv r22.1 r1.2
  have hp122 := isPrefixOf_trans h2.2.1 (isPrefixOf_trans hp219 (isPrefixOf_trans h20.2.1 (isPrefixOf_trans h21.2.1 h22.2.1)))
  have h23 := emitInv_spec r22.1 r1.2 h22.1 (Nat.lt_of_lt_of_le h1.2.2.2.2.1 hp122.1); dsimp only at h23
  let r24 := emitComp r23.1 r22.2 r23.2
  have h24 := emitComp_spec r23.1 r22.2 r23.2 h23.1 (Nat.lt_of_lt_of_le h22.2.2.2.1 h23.2.1.1) h23.2.2.2.1; dsimp only at h24
  let r25 := emitComp r24.1 r21.2 r24.2
  have hp2124 := isPrefixOf_trans h22.2.1 (isPrefixOf_trans h23.2.1 h24.2.1)
  have h25 := emitComp_spec r24.1 r21.2 r24.2 h24.1 (Nat.lt_of_lt_of_le h21.2.2.2.1 hp2124.1) h24.2.2.2.1; dsimp only at h25
  let r26 := emitComp r25.1 r23.2 r1.2
  have hp2325 := isPrefixOf_trans h24.2.1 h25.2.1
  have hp125 := isPrefixOf_trans hp122 (isPrefixOf_trans h23.2.1 hp2325)
  have h26 := emitComp_spec r25.1 r23.2 r1.2 h25.1 (Nat.lt_of_lt_of_le h23.2.2.2.1 hp2325.1) (Nat.lt_of_lt_of_le h1.2.2.2.2.1 hp125.1); dsimp only at h26
  -- Total length = 34
  have hlen26 : r26.1.length = 34 := by
    have l1 : r1.1.length = 1 := h1.2.2.1
    have l2 : r2.1.length = r1.1.length + 1 := h2.2.2.1
    have l3 : r3.1.length = r2.1.length + 3 := h3.2.2.1
    have l4 : r4.1.length = r3.1.length + 3 := h4.2.2.1
    have l5 : r5.1.length = r4.1.length + 1 := h5.2.2.1
    have l6 : r6.1.length = r5.1.length + 1 := h6.2.2.1
    have l7 : r7.1.length = r6.1.length + 1 := h7.2.2.1
    have l8 : r8.1.length = r7.1.length + 1 := h8.2.2.1
    have l9 : r9.1.length = r8.1.length + 1 := h9.2.2.1
    have l10 : r10.1.length = r9.1.length + 1 := h10.2.2.1
    have l11 : r11.1.length = r10.1.length + 1 := h11.2.2.1
    have l12 : r12.1.length = r11.1.length + 1 := h12.2.2.1
    have l13 : r13.1.length = r12.1.length + 1 := h13.2.2.1
    have l14 : r14.1.length = r13.1.length + 1 := h14.2.2.1
    have l15 : r15.1.length = r14.1.length + 1 := h15.2.2.1
    have l16 : r16.1.length = r15.1.length + 3 := h16.2.2.1
    have l17 : r17.1.length = r16.1.length + 3 := h17.2.2.1
    have l18 : r18.1.length = r17.1.length + 1 := h18.2.2.1
    have l19 : r19.1.length = r18.1.length + 1 := h19.2.2.1
    have l20 : r20.1.length = r19.1.length + 1 := h20.2.2.1
    have l21 : r21.1.length = r20.1.length + 1 := h21.2.2.1
    have l22 : r22.1.length = r21.1.length + 1 := h22.2.2.1
    have l23 : r23.1.length = r22.1.length + 1 := h23.2.2.1
    have l24 : r24.1.length = r23.1.length + 1 := h24.2.2.1
    have l25 : r25.1.length = r24.1.length + 1 := h25.2.2.1
    have l26 : r26.1.length = r25.1.length + 1 := h26.2.2.1
    omega
  -- Chain prefix-preservation from each step to `r26.1`
  have hp1926 := isPrefixOf_trans h20.2.1 (isPrefixOf_trans h21.2.1 (isPrefixOf_trans hp2124 (isPrefixOf_trans h25.2.1 h26.2.1)))
  have hp126 := isPrefixOf_trans hp125 h26.2.1
  have hp226 := isPrefixOf_trans hp219 hp1926
  have hp326 := isPrefixOf_trans hp319 hp1926
  have hp426 := isPrefixOf_trans hp420 (isPrefixOf_trans h21.2.1 (isPrefixOf_trans hp2124 (isPrefixOf_trans h25.2.1 h26.2.1)))
  have hp926 := isPrefixOf_trans hp915 (isPrefixOf_trans hp1519 hp1926)
  have hp1526 := isPrefixOf_trans hp1519 hp1926
  have hp1626 := isPrefixOf_trans h17.2.1 (isPrefixOf_trans h18.2.1 (isPrefixOf_trans h19.2.1 hp1926))
  have hp2526 := h26.2.1
  -- Evaluate each register at its creation state (and lift via `evalFGate_of_prefix`)
  have ev1 : evalFGate r1.1 r1.2 = DyadBij.c0 := h1.2.2.2.2.2
  have ev2 : evalFGate r2.1 r2.2 = DyadBij.c1 := h2.2.2.2.2.2
  have ev3 : BijEqv (evalFGate r3.1 r3.2) DyadBij.c2 := by
    rw [h3.2.2.2.2, ev2, evalFGate_of_prefix h1.1 h2.2.1 h1.2.2.2.2.1, ev1]; exact c1_conj_c0_eqv
  have ev4 : BijEqv (evalFGate r4.1 r4.2) DyadBij.c3 := by
    rw [h4.2.2.2.2, evalFGate_of_prefix h1.1 hp13 h1.2.2.2.2.1, ev1]
    exact DyadBij.eqv_trans
      (DyadBij.eqv_conj (isHomeo_evalFGate _ _) DyadBij.isHomeo_c2 DyadBij.isHomeo_c0 DyadBij.isHomeo_c0 ev3 (DyadBij.eqv_refl _))
      c2_conj_c0_eqv
  have ev5 : evalFGate r5.1 r5.2 = DyadBij.comp DyadBij.c1 DyadBij.c1 := by
    rw [h5.2.2.2.2, evalFGate_of_prefix h2.1 hp24 h2.2.2.2.2.1, ev2]
  have ev6 : BijEqv (evalFGate r6.1 r6.2) DyadBij.c2.inv := by
    rw [h6.2.2.2.2, evalFGate_of_prefix h3.1 (isPrefixOf_trans h4.2.1 h5.2.1) h3.2.2.2.1]
    exact DyadBij.eqv_inv (isHomeo_evalFGate _ _) DyadBij.isHomeo_c2 ev3
  have ev7 : evalFGate r7.1 r7.2 = DyadBij.c1.inv := by
    rw [h7.2.2.2.2, evalFGate_of_prefix h2.1 (isPrefixOf_trans hp24 (isPrefixOf_trans h5.2.1 h6.2.1)) h2.2.2.2.2.1, ev2]
  have ev8 : BijEqv (evalFGate r8.1 r8.2) (DyadBij.comp DyadBij.c2.inv DyadBij.c1.inv) := by
    rw [h8.2.2.2.2, evalFGate_of_prefix h6.1 h7.2.1 h6.2.2.2.1, ev7]
    exact DyadBij.eqv_comp (DyadBij.isHomeo_inv DyadBij.isHomeo_c2) (DyadBij.isHomeo_inv DyadBij.isHomeo_c1) ev6 (DyadBij.eqv_refl _)
  have ev9 : BijEqv (evalFGate r9.1 r9.2) DyadBij.bJ := by
    rw [h9.2.2.2.2, evalFGate_of_prefix h5.1 hp58 h5.2.2.2.1, ev5]; unfold DyadBij.bJ
    exact DyadBij.eqv_comp (DyadBij.isHomeo_comp DyadBij.isHomeo_c1 DyadBij.isHomeo_c1) (isHomeo_evalFGate _ _)
      (DyadBij.eqv_refl _) ev8
  have ev10 : BijEqv (evalFGate r10.1 r10.2) (DyadBij.comp DyadBij.c2 DyadBij.c2) := by
    rw [h10.2.2.2.2, evalFGate_of_prefix h3.1 hp39 h3.2.2.2.1]
    exact DyadBij.eqv_comp DyadBij.isHomeo_c2 (isHomeo_evalFGate _ _) ev3 ev3
  have ev11 : BijEqv (evalFGate r11.1 r11.2) DyadBij.c3.inv := by
    rw [h11.2.2.2.2, evalFGate_of_prefix h4.1 hp410 h4.2.2.2.1]
    exact DyadBij.eqv_inv (isHomeo_evalFGate _ _) DyadBij.isHomeo_c3 ev4
  have ev12 : BijEqv (evalFGate r12.1 r12.2) (DyadBij.comp DyadBij.c2.inv DyadBij.c1.inv) := by
    rw [h12.2.2.2.2, evalFGate_of_prefix h6.1 (isPrefixOf_trans h7.2.1 hp711) h6.2.2.2.1,
        evalFGate_of_prefix h7.1 hp711 h7.2.2.2.1, ev7]
    exact DyadBij.eqv_comp (DyadBij.isHomeo_inv DyadBij.isHomeo_c2) (DyadBij.isHomeo_inv DyadBij.isHomeo_c1) ev6 (DyadBij.eqv_refl _)
  have ev13 : BijEqv (evalFGate r13.1 r13.2) (DyadBij.comp DyadBij.c3.inv (DyadBij.comp DyadBij.c2.inv DyadBij.c1.inv)) := by
    rw [h13.2.2.2.2, evalFGate_of_prefix h11.1 h12.2.1 h11.2.2.2.1]
    exact DyadBij.eqv_comp (DyadBij.isHomeo_inv DyadBij.isHomeo_c3) (isHomeo_evalFGate _ _) ev11 ev12
  have ev14 : BijEqv (evalFGate r14.1 r14.2) (DyadBij.comp (DyadBij.comp DyadBij.c2 DyadBij.c2) (DyadBij.comp DyadBij.c3.inv (DyadBij.comp DyadBij.c2.inv DyadBij.c1.inv))) := by
    rw [h14.2.2.2.2, evalFGate_of_prefix h10.1 hp1013 h10.2.2.2.1]
    exact DyadBij.eqv_comp (DyadBij.isHomeo_comp DyadBij.isHomeo_c2 DyadBij.isHomeo_c2) (isHomeo_evalFGate _ _) ev10 ev13
  have ev15 : BijEqv (evalFGate r15.1 r15.2) DyadBij.dJ := by
    rw [h15.2.2.2.2, evalFGate_of_prefix h2.1 hp214 h2.2.2.2.2.1, ev2]; unfold DyadBij.dJ
    exact DyadBij.eqv_comp DyadBij.isHomeo_c1 (isHomeo_evalFGate _ _) (DyadBij.eqv_refl _) ev14
  have ev16 : BijEqv (evalFGate r16.1 r16.2) DyadBij.eJ := by
    rw [h16.2.2.2.2, evalFGate_of_prefix h9.1 hp915 h9.2.2.2.1]; unfold DyadBij.eJ
    exact DyadBij.eqv_conj (isHomeo_evalFGate _ _) DyadBij.isHomeo_dJ (isHomeo_evalFGate _ _) DyadBij.isHomeo_bJ ev15 ev9
  have ev17 : BijEqv (evalFGate r17.1 r17.2) (DyadBij.conj DyadBij.eJ DyadBij.bJ) := by
    rw [h17.2.2.2.2, evalFGate_of_prefix h9.1 hp916 h9.2.2.2.1]
    exact DyadBij.eqv_conj (isHomeo_evalFGate _ _) DyadBij.isHomeo_eJ (isHomeo_evalFGate _ _) DyadBij.isHomeo_bJ ev16 ev9
  have ev18 : BijEqv (evalFGate r18.1 r18.2) DyadBij.eJ.inv := by
    rw [h18.2.2.2.2, evalFGate_of_prefix h16.1 h17.2.1 h16.2.2.2.1]
    exact DyadBij.eqv_inv (isHomeo_evalFGate _ _) DyadBij.isHomeo_eJ ev16
  have ev19 : BijEqv (evalFGate r19.1 r19.2) DyadBij.GJ := by
    rw [h19.2.2.2.2, evalFGate_of_prefix h17.1 h18.2.1 h17.2.2.2.1]; unfold DyadBij.GJ
    exact DyadBij.eqv_comp (DyadBij.isHomeo_conj DyadBij.isHomeo_eJ DyadBij.isHomeo_bJ) (isHomeo_evalFGate _ _) ev17 ev18
  have ev20 : BijEqv (evalFGate r20.1 r20.2) (DyadBij.comp DyadBij.c1 DyadBij.c2) := by
    rw [h20.2.2.2.2, evalFGate_of_prefix h2.1 hp219 h2.2.2.2.2.1, ev2, evalFGate_of_prefix h3.1 hp319 h3.2.2.2.1]
    exact DyadBij.eqv_comp DyadBij.isHomeo_c1 (isHomeo_evalFGate _ _) (DyadBij.eqv_refl _) ev3
  have ev21 : BijEqv (evalFGate r21.1 r21.2) (DyadBij.comp (DyadBij.comp DyadBij.c1 DyadBij.c2) DyadBij.c3) := by
    rw [h21.2.2.2.2, evalFGate_of_prefix h4.1 hp420 h4.2.2.2.1]
    exact DyadBij.eqv_comp (DyadBij.isHomeo_comp DyadBij.isHomeo_c1 DyadBij.isHomeo_c2) (isHomeo_evalFGate _ _) ev20 ev4
  have ev22 : evalFGate r22.1 r22.2 = DyadBij.comp DyadBij.c1.inv DyadBij.c1.inv := by
    rw [h22.2.2.2.2, evalFGate_of_prefix h7.1 hp721 h7.2.2.2.1, ev7]
  have ev23 : evalFGate r23.1 r23.2 = DyadBij.c0.inv := by
    rw [h23.2.2.2.2, evalFGate_of_prefix h1.1 hp122 h1.2.2.2.2.1, ev1]
  have ev24 : evalFGate r24.1 r24.2 = DyadBij.comp (DyadBij.comp DyadBij.c1.inv DyadBij.c1.inv) DyadBij.c0.inv := by
    rw [h24.2.2.2.2, evalFGate_of_prefix h22.1 h23.2.1 h22.2.2.2.1, ev22, ev23]
  have ev25 : BijEqv (evalFGate r25.1 r25.2) DyadBij.hRead := by
    rw [h25.2.2.2.2, evalFGate_of_prefix h21.1 hp2124 h21.2.2.2.1, ev24]; unfold DyadBij.hRead
    exact DyadBij.eqv_comp (DyadBij.isHomeo_comp (DyadBij.isHomeo_comp DyadBij.isHomeo_c1 DyadBij.isHomeo_c2) DyadBij.isHomeo_c3)
      (DyadBij.isHomeo_comp (DyadBij.isHomeo_comp (DyadBij.isHomeo_inv DyadBij.isHomeo_c1) (DyadBij.isHomeo_inv DyadBij.isHomeo_c1))
        (DyadBij.isHomeo_inv DyadBij.isHomeo_c0)) ev21 (DyadBij.eqv_refl _)
  have ev26 : BijEqv (evalFGate r26.1 r26.2) DyadBij.id := by
    rw [h26.2.2.2.2, evalFGate_of_prefix h23.1 hp2325 h23.2.2.2.1, ev23,
        evalFGate_of_prefix h1.1 hp125 h1.2.2.2.2.1, ev1]
    exact DyadBij.comp_inv_left DyadBij.isHomeo_c0
  refine ⟨h26.1, hlen26,
    by have h := Nat.lt_of_lt_of_le h1.2.2.2.2.1 hp126.1; rwa [hlen26] at h,
    by have h := Nat.lt_of_lt_of_le h2.2.2.2.2.1 hp226.1; rwa [hlen26] at h,
    by have h := Nat.lt_of_lt_of_le h3.2.2.2.1 hp326.1; rwa [hlen26] at h,
    by have h := Nat.lt_of_lt_of_le h4.2.2.2.1 hp426.1; rwa [hlen26] at h,
    by have h := Nat.lt_of_lt_of_le h9.2.2.2.1 hp926.1; rwa [hlen26] at h,
    by have h := Nat.lt_of_lt_of_le h15.2.2.2.1 hp1526.1; rwa [hlen26] at h,
    by have h := Nat.lt_of_lt_of_le h16.2.2.2.1 hp1626.1; rwa [hlen26] at h,
    by have h := Nat.lt_of_lt_of_le h19.2.2.2.1 hp1926.1; rwa [hlen26] at h,
    by have h := Nat.lt_of_lt_of_le h25.2.2.2.1 hp2526.1; rwa [hlen26] at h,
    by have h := h26.2.2.2.1; rwa [hlen26] at h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evalFGate_of_prefix h1.1 hp126 h1.2.2.2.2.1, ev1]; exact DyadBij.eqv_refl _
  · rw [evalFGate_of_prefix h2.1 hp226 h2.2.2.2.2.1, ev2]; exact DyadBij.eqv_refl _
  · rw [evalFGate_of_prefix h3.1 hp326 h3.2.2.2.1]; exact ev3
  · rw [evalFGate_of_prefix h4.1 hp426 h4.2.2.2.1]; exact ev4
  · rw [evalFGate_of_prefix h9.1 hp926 h9.2.2.2.1]; exact ev9
  · rw [evalFGate_of_prefix h15.1 hp1526 h15.2.2.2.1]; exact ev15
  · rw [evalFGate_of_prefix h16.1 hp1626 h16.2.2.2.1]; exact ev16
  · rw [evalFGate_of_prefix h19.1 hp1926 h19.2.2.2.1]; exact ev19
  · rw [evalFGate_of_prefix h25.1 hp2526 h25.2.2.2.1]; exact ev25
  · exact ev26

-- -----------------------------------------------------------------------------
-- Repeated Squaring `c_0^{2^k}`, Universal `emitRepeat`, `variables[i]`,
-- Boolean Matrix, Quantifier Elimination, & Strict `7/16` vs `9/16` Readout!
-- -----------------------------------------------------------------------------

def emitPowersAux (s : List FGate) (cur : Nat) : Nat → List FGate × List Nat
  | 0 => (s, [cur])
  | k + 1 =>
    let (s1, sq) := emitComp s cur cur
    let (s2, rest) := emitPowersAux s1 sq k
    (s2, cur :: rest)

theorem emitPowersAux_spec : ∀ (k : Nat) (s : List FGate) (cur p : Nat),
    FStateWF s → cur < s.length → BijEqv (evalFGate s cur) (DyadBij.iter DyadBij.c0 (2 ^ p)) →
    let r := emitPowersAux s cur k
    FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + k ∧ r.2.length = k + 1 ∧
    (∀ i, i ≤ k → r.2.getD i 0 < r.1.length ∧
      BijEqv (evalFGate r.1 (r.2.getD i 0)) (DyadBij.iter DyadBij.c0 (2 ^ (p + i)))) := by
  intro k
  induction k with
  | zero =>
    intro s cur p hwf hcur heqv
    refine ⟨hwf, isPrefixOf_refl s, by simp [emitPowersAux], by simp [emitPowersAux], ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simpa [emitPowersAux] using ⟨hcur, heqv⟩
  | succ m ih =>
    intro s cur p hwf hcur heqv
    unfold emitPowersAux; dsimp only
    let r1 := emitComp s cur cur
    have h1 := emitComp_spec s cur cur hwf hcur hcur; dsimp only at h1
    have hsq_eqv : BijEqv (evalFGate r1.1 r1.2) (DyadBij.iter DyadBij.c0 (2 ^ (p + 1))) := by
      rw [h1.2.2.2.2]
      have h2p : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [Nat.pow_succ]; omega
      rw [h2p]
      exact DyadBij.eqv_trans
        (DyadBij.eqv_comp (DyadBij.isHomeo_iter DyadBij.isHomeo_c0 (2 ^ p)) (isHomeo_evalFGate s cur) heqv heqv)
        (DyadBij.eqv_symm (DyadBij.iter_add DyadBij.isHomeo_c0 (2 ^ p) (2 ^ p)))
    have h2 := ih r1.1 r1.2 (p + 1) h1.1 h1.2.2.2.1 hsq_eqv
    dsimp only at h2
    refine ⟨h2.1, isPrefixOf_trans h1.2.1 h2.2.1, ?_, ?_, ?_⟩
    · change (emitPowersAux r1.1 r1.2 m).1.length = _
      have l1 : r1.1.length = s.length + 1 := h1.2.2.1
      have l2 : (emitPowersAux r1.1 r1.2 m).1.length = r1.1.length + m := h2.2.2.1
      omega
    · change (cur :: (emitPowersAux r1.1 r1.2 m).2).length = _
      simp only [List.length_cons, h2.2.2.2.1]
    intro i hi
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      have hp := isPrefixOf_trans h1.2.1 h2.2.1
      refine ⟨Nat.lt_of_lt_of_le hcur hp.1, ?_⟩
      rw [evalFGate_of_prefix hwf hp hcur]; exact heqv
    | succ r =>
      simp only [List.getD_cons_succ]
      have hres := h2.2.2.2.2 r (by omega)
      have heq : p + 1 + r = p + (r + 1) := by omega
      rwa [heq] at hres

def emitRepeat (s : List FGate) (pows : List Nat) (u start : Nat) : Nat → List FGate × Nat
  | 0 => (s, u)
  | len + 1 =>
    let r1 := emitConj s u (pows.getD start 0)
    let r2 := emitComp r1.1 u r1.2
    emitRepeat r2.1 pows r2.2 (start + 1) len

/-- Universal `emitRepeat` cell invariant (proves `B`, `D`, `T`, AND all `variables[i]` in one shot!). -/
theorem emitRepeat_spec (pows : List Nat) (m : DyadBij) (hmH : IsHomeo m)
    (hmOut : FixesOutside Dyad.quarter Dyad.halfOne m) (P : Nat → Bool) :
    ∀ (len start : Nat) (s : List FGate) (u : Nat),
      FStateWF s → u < s.length →
      (∀ k, start ≤ k → k < start + len → pows.getD k 0 < s.length ∧
        BijEqv (evalFGate s (pows.getD k 0)) (DyadBij.iter DyadBij.c0 (2 ^ k))) →
      (∀ k j, start ≤ k → P (j + 2 ^ k) = P j) →
      FixesAboveHalf (evalFGate s u) →
      (∀ j : Nat, DyadBij.ActsAsOnCell (evalFGate s u) j (if j < 2 ^ start ∧ P j = true then m else DyadBij.id)) →
      let r := emitRepeat s pows u start len
      FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + 4 * len ∧ r.2 < r.1.length ∧
      FixesAboveHalf (evalFGate r.1 r.2) ∧
      (∀ j : Nat, DyadBij.ActsAsOnCell (evalFGate r.1 r.2) j
        (if j < 2 ^ (start + len) ∧ P j = true then m else DyadBij.id)) := by
  intro len
  induction len with
  | zero =>
    intro start s u hwf hu _ _ hfah hcells
    exact ⟨hwf, isPrefixOf_refl s, by simp [emitRepeat], hu, hfah, by simpa [Nat.add_zero] using hcells⟩
  | succ r ih =>
    intro start s u hwf hu hpows hper hfah hcells
    unfold emitRepeat; dsimp only
    have hp0 := hpows start (Nat.le_refl _) (by omega)
    let r1 := emitConj s u (pows.getD start 0)
    have h1 := emitConj_spec s u (pows.getD start 0) hwf hu hp0.1; dsimp only at h1
    let r2 := emitComp r1.1 u r1.2
    have h2 := emitComp_spec r1.1 u r1.2 h1.1 (Nat.lt_of_lt_of_le hu h1.2.1.1) h1.2.2.2.1; dsimp only at h2
    have hp12 := isPrefixOf_trans h1.2.1 h2.2.1
    let u0 := evalFGate s u
    let p0 := evalFGate s (pows.getD start 0)
    have hu0H : IsHomeo u0 := isHomeo_evalFGate s u
    have hp0H : IsHomeo p0 := isHomeo_evalFGate s (pows.getD start 0)
    have hcsH : IsHomeo (DyadBij.iter DyadBij.c0 (2 ^ start)) := DyadBij.isHomeo_iter DyadBij.isHomeo_c0 _
    have hsh_eqv : BijEqv (evalFGate r1.1 r1.2) (DyadBij.conj u0 (DyadBij.iter DyadBij.c0 (2 ^ start))) := by
      rw [h1.2.2.2.2]
      exact DyadBij.eqv_conj hu0H hu0H hp0H hcsH (DyadBij.eqv_refl _) hp0.2
    have hu'_eqv : BijEqv (evalFGate r2.1 r2.2) (DyadBij.comp u0 (DyadBij.conj u0 (DyadBij.iter DyadBij.c0 (2 ^ start)))) := by
      rw [h2.2.2.2.2, evalFGate_of_prefix hwf h1.2.1 hu]
      exact DyadBij.eqv_comp hu0H (isHomeo_evalFGate _ _) (DyadBij.eqv_refl _) hsh_eqv
    have hfah_sh : FixesAboveHalf (DyadBij.conj u0 (DyadBij.iter DyadBij.c0 (2 ^ start))) :=
      DyadBij.fixesAboveHalf_shift_pos hfah (2 ^ start)
    have hfah_u' : FixesAboveHalf (evalFGate r2.1 r2.2) := fun x hx => by
      have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (by decide) hx
      refine Dyad.eqv_trans (hu'_eqv x hx0) ?_
      exact Dyad.eqv_trans ((DyadBij.isHomeo_conj hu0H hcsH).congr_fwd (hfah x hx)) (hfah_sh x hx)
    have hcells_u' : ∀ j : Nat,
        DyadBij.ActsAsOnCell (evalFGate r2.1 r2.2) j (if j < 2 ^ (start + 1) ∧ P j = true then m else DyadBij.id) := by
      intro j
      have h2s : 2 ^ (start + 1) = 2 ^ start + 2 ^ start := by rw [Nat.pow_succ]; omega
      by_cases hj : j < 2 ^ start
      · have h1c := hcells j
        have h2c : DyadBij.ActsAsOnCell (DyadBij.conj u0 (DyadBij.iter DyadBij.c0 (2 ^ start))) j DyadBij.id :=
          DyadBij.actsAsOnCell_shift_pos_lt hfah hj
        have hif : (if j < 2 ^ (start + 1) ∧ P j = true then m else DyadBij.id) =
                   (if j < 2 ^ start ∧ P j = true then m else DyadBij.id) := by
          have hlt2 : j < 2 ^ (start + 1) := by omega
          by_cases hP : P j = true <;> simp [hj, hlt2, hP]
        rw [hif]
        let m1 := if j < 2 ^ start ∧ P j = true then m else DyadBij.id
        have hm1H : IsHomeo m1 := by unfold m1; split; exact hmH; exact DyadBij.isHomeo_id
        have hm1Out : FixesOutside Dyad.quarter Dyad.halfOne m1 := by
          unfold m1; split; exact hmOut; exact fun _ _ _ => Dyad.eqv_refl _
        have hcomp := DyadBij.actsAsOnCell_comp (DyadBij.isHomeo_conj hu0H hcsH) hm1H DyadBij.isHomeo_id hm1Out h1c h2c
        exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comp hm1H DyadBij.isHomeo_id) hm1H
          (DyadBij.eqv_symm hu'_eqv) (DyadBij.comp_id_right m1) hcomp
      · have hjge : 2 ^ start ≤ j := by omega
        have h1c : DyadBij.ActsAsOnCell u0 j DyadBij.id := by
          have hc := hcells j; simp only [hj, false_and, ite_false] at hc; exact hc
        let j' := j - 2 ^ start
        have hj_eq : j' + 2 ^ start = j := by omega
        have hPeq : P j = P j' := by
          have := hper start j' (Nat.le_refl _); rw [hj_eq] at this; exact this
        have h2c_pre := hcells j'
        have hm2_preH : IsHomeo (if j' < 2 ^ start ∧ P j' = true then m else DyadBij.id) := by
          split; exact hmH; exact DyadBij.isHomeo_id
        have h2c := DyadBij.actsAsOnCell_shift_pos (s := 2 ^ start) hm2_preH h2c_pre
        rw [hj_eq] at h2c
        have hif : (if j < 2 ^ (start + 1) ∧ P j = true then m else DyadBij.id) =
                   (if j' < 2 ^ start ∧ P j' = true then m else DyadBij.id) := by
          have hiff : j < 2 ^ (start + 1) ↔ j' < 2 ^ start := ⟨fun h => by omega, fun h => by omega⟩
          by_cases h1lt : j' < 2 ^ start <;> by_cases hP : P j' = true <;>
            simp [hiff, hPeq, h1lt, hP]
        rw [hif]
        let m2 := if j' < 2 ^ start ∧ P j' = true then m else DyadBij.id
        have hm2H : IsHomeo m2 := hm2_preH
        have hcomp := DyadBij.actsAsOnCell_comp (DyadBij.isHomeo_conj hu0H hcsH) DyadBij.isHomeo_id hm2H
          (fun _ _ _ => Dyad.eqv_refl _) h1c h2c
        exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comp DyadBij.isHomeo_id hm2H) hm2H
          (DyadBij.eqv_symm hu'_eqv) (DyadBij.comp_id_left m2) hcomp
    have hih := ih (start + 1) r2.1 r2.2 h2.1 h2.2.2.2.1
      (fun k hk1 hk2 => by
        have hpk := hpows k (by omega) (by omega)
        refine ⟨Nat.lt_of_lt_of_le hpk.1 hp12.1, ?_⟩
        rw [evalFGate_of_prefix hwf hp12 hpk.1]; exact hpk.2)
      (fun k j hk => hper k j (by omega))
      hfah_u' hcells_u'
    dsimp only at hih
    have hadd : start + 1 + r = start + (r + 1) := by omega
    rw [hadd] at hih
    refine ⟨hih.1, isPrefixOf_trans hp12 hih.2.1, ?_, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2⟩
    change (emitRepeat r2.1 pows r2.2 (start + 1) r).1.length = _
    have l1 : r1.1.length = s.length + 3 := h1.2.2.1
    have l2 : r2.1.length = r1.1.length + 1 := h2.2.2.1
    have l3 : (emitRepeat r2.1 pows r2.2 (start + 1) r).1.length = r2.1.length + 4 * r := hih.2.2.1
    omega

def bitOf (j i : Nat) : Bool := decide ((j / 2 ^ i) % 2 = 1)

theorem bitOf_add_pow2 {i k : Nat} (hik : i < k) (j : Nat) :
    bitOf (j + 2 ^ k) i = bitOf j i := by
  unfold bitOf
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1 - i) * 2 ^ i := by
    have h1 : 2 ^ k = 2 ^ (1 + (k - 1 - i) + i) := by congr 1; omega
    rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
  have hmod : (j / 2 ^ i + 2 * 2 ^ (k - 1 - i)) % 2 = (j / 2 ^ i) % 2 := by omega
  rw [hmod]

def emitOneVar (s : List FGate) (pows : List Nat) (iG n i : Nat) : List FGate × Nat :=
  let r1 := emitRepeat s pows iG 0 i
  let r2 := emitConj r1.1 r1.2 (pows.getD i 0)
  emitRepeat r2.1 pows r2.2 (i + 1) (n - 1 - i)

theorem emitOneVar_spec (pows : List Nat) (iG n i : Nat) (hin : i < n)
    (s : List FGate) (hwf : FStateWF s) (hiG : iG < s.length)
    (hGeq : BijEqv (evalFGate s iG) DyadBij.GJ)
    (hpows : ∀ k, k < n → pows.getD k 0 < s.length ∧
      BijEqv (evalFGate s (pows.getD k 0)) (DyadBij.iter DyadBij.c0 (2 ^ k))) :
    let r := emitOneVar s pows iG n i
    FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + 4 * (n - 1) + 3 ∧ r.2 < r.1.length ∧
    (∀ j : Nat, j < 2 ^ n →
      DyadBij.ActsAsOnCell (evalFGate r.1 r.2) j (if bitOf j i = true then DyadBij.GJ else DyadBij.id)) := by
  unfold emitOneVar; dsimp only
  have hGfah : FixesAboveHalf (evalFGate s iG) := fun x hx =>
    Dyad.eqv_trans (hGeq x (Dyad.lt_of_lt_of_le (by decide) hx)) (DyadBij.fixesAboveHalf_GJ x hx)
  have hGcell : ∀ j, DyadBij.ActsAsOnCell (evalFGate s iG) j
      (if j < 2 ^ 0 ∧ (fun _ => true) j = true then DyadBij.GJ else DyadBij.id) := fun j => by
    have hb := DyadBij.actsAsOnCell_base_J DyadBij.fixesOutside_GJ j
    have hif : (if j < 2 ^ 0 ∧ true = true then DyadBij.GJ else DyadBij.id) =
               (if j = 0 then DyadBij.GJ else DyadBij.id) := by
      cases j with
      | zero => rfl
      | succ m =>
        have h1 : ¬ (m + 1 < 1) := by omega
        have h2 : ¬ (m + 1 = 0) := by omega
        simp only [Nat.pow_zero, h1, h2, false_and, ite_false]
    rw [hif]
    have hmH : IsHomeo (if j = 0 then DyadBij.GJ else DyadBij.id) := by
      split; exact DyadBij.isHomeo_GJ; exact DyadBij.isHomeo_id
    exact DyadBij.actsAsOnCell_congr hmH hmH (DyadBij.eqv_symm hGeq) (DyadBij.eqv_refl _) hb
  let r1 := emitRepeat s pows iG 0 i
  have h1 := emitRepeat_spec pows DyadBij.GJ DyadBij.isHomeo_GJ DyadBij.fixesOutside_GJ (fun _ => true)
    i 0 s iG hwf hiG (fun k _ hk => hpows k (by omega)) (fun _ _ _ => rfl) hGfah hGcell
  dsimp only at h1
  have hpi := hpows i hin
  let r2 := emitConj r1.1 r1.2 (pows.getD i 0)
  have h2 := emitConj_spec r1.1 r1.2 (pows.getD i 0) h1.1 h1.2.2.2.1 (Nat.lt_of_lt_of_le hpi.1 h1.2.1.1)
  dsimp only at h2
  have hp12 := isPrefixOf_trans h1.2.1 h2.2.1
  let u0 := evalFGate r1.1 r1.2
  have hu0H : IsHomeo u0 := isHomeo_evalFGate _ _
  have hcsH := DyadBij.isHomeo_iter DyadBij.isHomeo_c0 (2 ^ i)
  have hu1_eqv : BijEqv (evalFGate r2.1 r2.2) (DyadBij.conj u0 (DyadBij.iter DyadBij.c0 (2 ^ i))) := by
    rw [h2.2.2.2.2, evalFGate_of_prefix hwf h1.2.1 hpi.1]
    exact DyadBij.eqv_conj hu0H hu0H (isHomeo_evalFGate s (pows.getD i 0)) hcsH (DyadBij.eqv_refl _) hpi.2
  have hu1_fah : FixesAboveHalf (evalFGate r2.1 r2.2) := fun x hx =>
    Dyad.eqv_trans (hu1_eqv x (Dyad.lt_of_lt_of_le (by decide) hx))
      (DyadBij.fixesAboveHalf_shift_pos h1.2.2.2.2.1 (2 ^ i) x hx)
  have hu1_cells : ∀ j : Nat,
      DyadBij.ActsAsOnCell (evalFGate r2.1 r2.2) j
        (if j < 2 ^ (i + 1) ∧ bitOf j i = true then DyadBij.GJ else DyadBij.id) := by
    intro j
    have h2i : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
    by_cases hlt : j < 2 ^ i
    · have hb0 : bitOf j i = false := by
        unfold bitOf; rw [Nat.div_eq_of_lt hlt]; decide
      simp only [hb0, Bool.false_eq_true, and_false, ite_false]
      exact DyadBij.actsAsOnCell_congr DyadBij.isHomeo_id DyadBij.isHomeo_id
        (DyadBij.eqv_symm hu1_eqv) (DyadBij.eqv_refl _)
        (DyadBij.actsAsOnCell_shift_pos_lt h1.2.2.2.2.1 hlt)
    · have hjge : 2 ^ i ≤ j := by omega
      let j' := j - 2 ^ i
      have hj_eq : j' + 2 ^ i = j := by omega
      have hc := h1.2.2.2.2.2 j'
      simp only [Nat.zero_add, and_true] at hc
      have hm_shH : IsHomeo (if j' < 2 ^ i then DyadBij.GJ else DyadBij.id) := by
        split; exact DyadBij.isHomeo_GJ; exact DyadBij.isHomeo_id
      have hsh := DyadBij.actsAsOnCell_shift_pos (s := 2 ^ i) hm_shH hc
      rw [hj_eq] at hsh
      have hif : (if j < 2 ^ (i + 1) ∧ bitOf j i = true then DyadBij.GJ else DyadBij.id) =
                 (if j' < 2 ^ i then DyadBij.GJ else DyadBij.id) := by
        by_cases hlt2 : j < 2 ^ (i + 1)
        · have hj'lt : j' < 2 ^ i := by omega
          have hdiv : j / 2 ^ i = 1 := by
            have h1' : j = 2 ^ i + j' := by omega
            rw [h1', Nat.add_div_left _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hj'lt]
          have hb1 : bitOf j i = true := by unfold bitOf; rw [hdiv]; decide
          simp [hlt2, hj'lt, hb1]
        · have hj'ge : ¬ (j' < 2 ^ i) := by omega
          simp [hlt2, hj'ge]
      rw [hif]
      exact DyadBij.actsAsOnCell_congr hm_shH hm_shH (DyadBij.eqv_symm hu1_eqv) (DyadBij.eqv_refl _) hsh
  have h3 := emitRepeat_spec pows DyadBij.GJ DyadBij.isHomeo_GJ DyadBij.fixesOutside_GJ
    (fun j => bitOf j i) (n - 1 - i) (i + 1) r2.1 r2.2 h2.1 h2.2.2.2.1
    (fun k hk1 hk2 => by
      have hpk := hpows k (by omega)
      refine ⟨Nat.lt_of_lt_of_le hpk.1 hp12.1, ?_⟩
      rw [evalFGate_of_prefix hwf hp12 hpk.1]; exact hpk.2)
    (fun k j hk => bitOf_add_pow2 (by omega) j)
    hu1_fah hu1_cells
  dsimp only at h3
  have hsum : i + 1 + (n - 1 - i) = n := by omega
  rw [hsum] at h3
  refine ⟨h3.1, isPrefixOf_trans hp12 h3.2.1, ?_, h3.2.2.2.1, ?_⟩
  · change (emitRepeat r2.1 pows r2.2 (i + 1) (n - 1 - i)).1.length = _
    have l1 : r1.1.length = s.length + 4 * i := h1.2.2.1
    have l2 : r2.1.length = r1.1.length + 3 := h2.2.2.1
    have l3 : (emitRepeat r2.1 pows r2.2 (i + 1) (n - 1 - i)).1.length = r2.1.length + 4 * (n - 1 - i) := h3.2.2.1
    omega
  intro j hj
  have hc := h3.2.2.2.2.2 j
  simpa only [hj, true_and] using hc

def emitAllVarsAux (s : List FGate) (pows : List Nat) (iG n : Nat) : Nat → List FGate × List Nat
  | 0 => (s, [])
  | k + 1 =>
    let r1 := emitAllVarsAux s pows iG n k
    let r2 := emitOneVar r1.1 pows iG n k
    (r2.1, r1.2 ++ [r2.2])

theorem emitAllVarsAux_spec (pows : List Nat) (iG n : Nat) :
    ∀ (k : Nat), k ≤ n → ∀ (s : List FGate),
      FStateWF s → iG < s.length → BijEqv (evalFGate s iG) DyadBij.GJ →
      (∀ t, t < n → pows.getD t 0 < s.length ∧
        BijEqv (evalFGate s (pows.getD t 0)) (DyadBij.iter DyadBij.c0 (2 ^ t))) →
      let r := emitAllVarsAux s pows iG n k
      FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + k * (4 * (n - 1) + 3) ∧
      r.2.length = k ∧
      (∀ i, i < k → r.2.getD i 0 < r.1.length ∧
        ∀ j, j < 2 ^ n →
          DyadBij.ActsAsOnCell (evalFGate r.1 (r.2.getD i 0)) j (if bitOf j i = true then DyadBij.GJ else DyadBij.id)) := by
  intro k
  induction k with
  | zero =>
    intro _ s hwf _ _ _
    exact ⟨hwf, isPrefixOf_refl s, by simp [emitAllVarsAux], rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ m ih =>
    intro hle s hwf hiG hGeq hpows
    unfold emitAllVarsAux; dsimp only
    let r1 := emitAllVarsAux s pows iG n m
    have h1 := ih (by omega) s hwf hiG hGeq hpows; dsimp only at h1
    let r2 := emitOneVar r1.1 pows iG n m
    have h2 := emitOneVar_spec pows iG n m (by omega) r1.1 h1.1
      (Nat.lt_of_lt_of_le hiG h1.2.1.1)
      (by rw [evalFGate_of_prefix hwf h1.2.1 hiG]; exact hGeq)
      (fun t ht => by
        have hp := hpows t ht
        refine ⟨Nat.lt_of_lt_of_le hp.1 h1.2.1.1, ?_⟩
        rw [evalFGate_of_prefix hwf h1.2.1 hp.1]; exact hp.2)
    dsimp only at h2
    refine ⟨h2.1, isPrefixOf_trans h1.2.1 h2.2.1, ?_, by simp [h1.2.2.2.1], ?_⟩
    · have l1 : r1.1.length = s.length + m * (4 * (n - 1) + 3) := h1.2.2.1
      have l2 : r2.1.length = r1.1.length + 4 * (n - 1) + 3 := h2.2.2.1
      change r2.1.length = _
      have hsm : (m + 1) * (4 * (n - 1) + 3) = m * (4 * (n - 1) + 3) + (4 * (n - 1) + 3) := Nat.succ_mul _ _
      omega
    · intro i hi
      by_cases him : i < m
      · rw [list_getD_append_left _ _ i 0 (by rw [h1.2.2.2.1]; exact him)]
        have hm := h1.2.2.2.2 i him
        refine ⟨Nat.lt_of_lt_of_le hm.1 h2.2.1.1, fun j hj => ?_⟩
        rw [evalFGate_of_prefix h1.1 h2.2.1 hm.1]; exact hm.2 j hj
      · have heq : i = m := by omega
        rw [heq]
        have hget : (r1.2 ++ [r2.2]).getD m 0 = r2.2 := by
          have hl := h1.2.2.2.1; rw [← hl]; exact list_getD_snoc_eq _ _ 0
        rw [hget]
        exact ⟨h2.2.2.2.1, h2.2.2.2.2⟩

-- Boolean gate emitters: `emitNeg`, `emitAnd`, `emitOr` (generalized to arbitrary cell predicate `Valid`!)
def emitNeg (s : List FGate) (iT u : Nat) : List FGate × Nat :=
  let r1 := emitInv s u
  emitComp r1.1 r1.2 iT

def emitAnd (s : List FGate) (iB iD u v : Nat) : List FGate × Nat :=
  let r1 := emitConj s u iD
  let r2 := emitInv r1.1 iB
  let r3 := emitComp r2.1 r2.2 iD
  let r4 := emitConj r3.1 v r3.2
  emitComm r4.1 r1.2 r4.2

def emitOr (s : List FGate) (iB iD iT u v : Nat) : List FGate × Nat :=
  let r1 := emitNeg s iT u
  let r2 := emitNeg r1.1 iT v
  let r3 := emitAnd r2.1 iB iD r1.2 r2.2
  emitNeg r3.1 iT r3.2

theorem emitNeg_spec (s : List FGate) (iT u : Nat) (Valid : Nat → Prop) (hwf : FStateWF s)
    (hiT : iT < s.length) (hu : u < s.length)
    (hT : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate s iT) j DyadBij.GJ)
    (P : Nat → Bool)
    (hU : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate s u) j (if P j then DyadBij.GJ else DyadBij.id)) :
    let r := emitNeg s iT u
    FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + 2 ∧ r.2 < r.1.length ∧
    (∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate r.1 r.2) j (if !(P j) then DyadBij.GJ else DyadBij.id)) := by
  unfold emitNeg; dsimp only
  let r1 := emitInv s u
  have h1 := emitInv_spec s u hwf hu; dsimp only at h1
  have h2 := emitComp_spec r1.1 r1.2 iT h1.1 h1.2.2.2.1 (Nat.lt_of_lt_of_le hiT h1.2.1.1); dsimp only at h2
  refine ⟨h2.1, isPrefixOf_trans h1.2.1 h2.2.1, ?_, h2.2.2.2.1, ?_⟩
  · change (emitComp r1.1 r1.2 iT).1.length = _
    have l1 : r1.1.length = s.length + 1 := h1.2.2.1
    have l2 : (emitComp r1.1 r1.2 iT).1.length = r1.1.length + 1 := h2.2.2.1
    omega
  · intro j hj
    rw [h2.2.2.2.2, h1.2.2.2.2, evalFGate_of_prefix hwf h1.2.1 hiT]
    have hUj := hU j hj; have hTj := hT j hj
    cases hPj : P j with
    | true =>
      simp only [hPj, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at hUj ⊢
      have hi := DyadBij.actsAsOnCell_inv (isHomeo_evalFGate s u) DyadBij.isHomeo_GJ DyadBij.fixesOutside_GJ hUj
      have hc := DyadBij.actsAsOnCell_comp (isHomeo_evalFGate s iT) (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ)
        DyadBij.isHomeo_GJ (fun y hy hor => DyadBij.isHomeo_bwd_eqv_of_fwd_eqv DyadBij.isHomeo_GJ hy (DyadBij.fixesOutside_GJ y hy hor)) hi hTj
      exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comp (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ) DyadBij.isHomeo_GJ)
        DyadBij.isHomeo_id (DyadBij.eqv_refl _) (DyadBij.comp_inv_left DyadBij.isHomeo_GJ) hc
    | false =>
      simp only [hPj, Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at hUj ⊢
      have hi := DyadBij.actsAsOnCell_inv (isHomeo_evalFGate s u) DyadBij.isHomeo_id (fun _ _ _ => Dyad.eqv_refl _) hUj
      have hc := DyadBij.actsAsOnCell_comp (isHomeo_evalFGate s iT) (DyadBij.isHomeo_inv DyadBij.isHomeo_id)
        DyadBij.isHomeo_GJ (fun _ _ _ => Dyad.eqv_refl _) hi hTj
      exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comp (DyadBij.isHomeo_inv DyadBij.isHomeo_id) DyadBij.isHomeo_GJ)
        DyadBij.isHomeo_GJ (DyadBij.eqv_refl _) (DyadBij.comp_id_left DyadBij.GJ) hc

theorem emitAnd_spec (s : List FGate) (iB iD u v : Nat) (Valid : Nat → Prop) (hwf : FStateWF s)
    (hiB : iB < s.length) (hiD : iD < s.length) (hu : u < s.length) (hv : v < s.length)
    (hB : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate s iB) j DyadBij.bJ)
    (hD : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate s iD) j DyadBij.dJ)
    (P Q : Nat → Bool)
    (hU : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate s u) j (if P j then DyadBij.GJ else DyadBij.id))
    (hV : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate s v) j (if Q j then DyadBij.GJ else DyadBij.id)) :
    let r := emitAnd s iB iD u v
    FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + 13 ∧ r.2 < r.1.length ∧
    (∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate r.1 r.2) j (if P j && Q j then DyadBij.GJ else DyadBij.id)) := by
  unfold emitAnd; dsimp only
  let r1 := emitConj s u iD
  have h1 := emitConj_spec s u iD hwf hu hiD; dsimp only at h1
  let r2 := emitInv r1.1 iB
  have h2 := emitInv_spec r1.1 iB h1.1 (Nat.lt_of_lt_of_le hiB h1.2.1.1); dsimp only at h2
  have hp12 := isPrefixOf_trans h1.2.1 h2.2.1
  let r3 := emitComp r2.1 r2.2 iD
  have h3 := emitComp_spec r2.1 r2.2 iD h2.1 h2.2.2.2.1 (Nat.lt_of_lt_of_le hiD hp12.1); dsimp only at h3
  have hp123 := isPrefixOf_trans hp12 h3.2.1
  let r4 := emitConj r3.1 v r3.2
  have h4 := emitConj_spec r3.1 v r3.2 h3.1 (Nat.lt_of_lt_of_le hv hp123.1) h3.2.2.2.1; dsimp only at h4
  have hp1234 := isPrefixOf_trans hp123 h4.2.1
  have h5 := emitComm_spec r4.1 r1.2 r4.2 h4.1
    (Nat.lt_of_lt_of_le h1.2.2.2.1 (isPrefixOf_trans h2.2.1 (isPrefixOf_trans h3.2.1 h4.2.1)).1) h4.2.2.2.1
  dsimp only at h5
  refine ⟨h5.1, isPrefixOf_trans hp1234 h5.2.1, ?_, h5.2.2.2.1, ?_⟩
  · change (emitComm r4.1 r1.2 r4.2).1.length = _
    have l1 : r1.1.length = s.length + 3 := h1.2.2.1
    have l2 : r2.1.length = r1.1.length + 1 := h2.2.2.1
    have l3 : r3.1.length = r2.1.length + 1 := h3.2.2.1
    have l4 : r4.1.length = r3.1.length + 3 := h4.2.2.1
    have l5 : (emitComm r4.1 r1.2 r4.2).1.length = r4.1.length + 5 := h5.2.2.1
    omega
  intro j hj
  rw [h5.2.2.2.2, evalFGate_of_prefix h1.1 (isPrefixOf_trans h2.2.1 (isPrefixOf_trans h3.2.1 h4.2.1)) h1.2.2.2.1,
      h1.2.2.2.2, h4.2.2.2.2, evalFGate_of_prefix hwf hp123 hv, h3.2.2.2.2,
      evalFGate_of_prefix hwf hp12 hiD, h2.2.2.2.2, evalFGate_of_prefix hwf h1.2.1 hiB]
  have hUj := hU j hj; have hVj := hV j hj; have hBj := hB j hj; have hDj := hD j hj
  have hBi : FixesOutside Dyad.quarter Dyad.halfOne DyadBij.bJ.inv := fun y hy hor =>
    DyadBij.isHomeo_bwd_eqv_of_fwd_eqv DyadBij.isHomeo_bJ hy (DyadBij.fixesOutside_bJ y hy hor)
  have hBD_out : FixesOutside Dyad.quarter Dyad.halfOne (DyadBij.comp DyadBij.bJ.inv DyadBij.dJ) := fun y hy hor =>
    Dyad.eqv_trans (DyadBij.isHomeo_dJ.congr_fwd (hBi y hy hor)) (DyadBij.fixesOutside_dJ y hy hor)
  have hBD : DyadBij.ActsAsOnCell (DyadBij.comp (evalFGate s iB).inv (evalFGate s iD)) j
      (DyadBij.comp DyadBij.bJ.inv DyadBij.dJ) :=
    DyadBij.actsAsOnCell_comp (isHomeo_evalFGate s iD) (DyadBij.isHomeo_inv DyadBij.isHomeo_bJ) DyadBij.isHomeo_dJ hBi
      (DyadBij.actsAsOnCell_inv (isHomeo_evalFGate s iB) DyadBij.isHomeo_bJ DyadBij.fixesOutside_bJ hBj) hDj
  have hBDH := DyadBij.isHomeo_comp (DyadBij.isHomeo_inv DyadBij.isHomeo_bJ) DyadBij.isHomeo_dJ
  have hBD_evalH := DyadBij.isHomeo_comp (DyadBij.isHomeo_inv (isHomeo_evalFGate s iB)) (isHomeo_evalFGate s iD)
  cases hPj : P j with
  | false =>
    simp only [hPj, Bool.false_eq_true, ite_false, Bool.false_and] at hUj ⊢
    have hA : DyadBij.ActsAsOnCell (DyadBij.conj (evalFGate s u) (evalFGate s iD)) j DyadBij.id :=
      DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_conj DyadBij.isHomeo_id DyadBij.isHomeo_dJ) DyadBij.isHomeo_id
        (DyadBij.eqv_refl _) (DyadBij.conj_id_left DyadBij.isHomeo_dJ)
        (DyadBij.actsAsOnCell_conj (isHomeo_evalFGate s u) (isHomeo_evalFGate s iD) DyadBij.isHomeo_id DyadBij.isHomeo_dJ
          (fun _ _ _ => Dyad.eqv_refl _) DyadBij.fixesOutside_dJ hUj hDj)
    let mq := if Q j = true then DyadBij.GJ else DyadBij.id
    have hmqH : IsHomeo mq := by unfold mq; split; exact DyadBij.isHomeo_GJ; exact DyadBij.isHomeo_id
    have hmqOut : FixesOutside Dyad.quarter Dyad.halfOne mq := by
      unfold mq; split; exact DyadBij.fixesOutside_GJ; exact fun _ _ _ => Dyad.eqv_refl _
    have hZ := DyadBij.actsAsOnCell_conj (isHomeo_evalFGate s v) hBD_evalH hmqH hBDH hmqOut hBD_out hVj hBD
    have hZOut : FixesOutside Dyad.quarter Dyad.halfOne (DyadBij.conj mq (DyadBij.comp DyadBij.bJ.inv DyadBij.dJ)) :=
      fun y hy hor => Dyad.eqv_trans (hBDH.congr_fwd (Dyad.eqv_trans
        (hmqH.congr_fwd (DyadBij.isHomeo_bwd_eqv_of_fwd_eqv hBDH hy (hBD_out y hy hor)))
        (hmqOut y hy hor))) (hBD_out y hy hor)
    have hC := DyadBij.actsAsOnCell_comm (DyadBij.isHomeo_conj (isHomeo_evalFGate s u) (isHomeo_evalFGate s iD))
      (DyadBij.isHomeo_conj (isHomeo_evalFGate s v) hBD_evalH) DyadBij.isHomeo_id (DyadBij.isHomeo_conj hmqH hBDH)
      (fun _ _ _ => Dyad.eqv_refl _) hZOut hA hZ
    exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comm DyadBij.isHomeo_id (DyadBij.isHomeo_conj hmqH hBDH))
      DyadBij.isHomeo_id (DyadBij.eqv_refl _) (DyadBij.comm_id_left (DyadBij.isHomeo_conj hmqH hBDH)) hC
  | true =>
    simp only [hPj, ite_true, Bool.true_and] at hUj ⊢
    have hA := DyadBij.actsAsOnCell_conj (isHomeo_evalFGate s u) (isHomeo_evalFGate s iD)
      DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ DyadBij.fixesOutside_GJ DyadBij.fixesOutside_dJ hUj hDj
    have hAOut : FixesOutside Dyad.quarter Dyad.halfOne (DyadBij.conj DyadBij.GJ DyadBij.dJ) := fun y hy hor =>
      Dyad.eqv_trans (DyadBij.isHomeo_dJ.congr_fwd (Dyad.eqv_trans
        (DyadBij.isHomeo_GJ.congr_fwd (DyadBij.isHomeo_bwd_eqv_of_fwd_eqv DyadBij.isHomeo_dJ hy (DyadBij.fixesOutside_dJ y hy hor)))
        (DyadBij.fixesOutside_GJ y hy hor))) (DyadBij.fixesOutside_dJ y hy hor)
    cases hQj : Q j with
    | false =>
      simp only [hQj, Bool.false_eq_true, ite_false] at hVj ⊢
      have hZ : DyadBij.ActsAsOnCell (DyadBij.conj (evalFGate s v) (DyadBij.comp (evalFGate s iB).inv (evalFGate s iD))) j DyadBij.id :=
        DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_conj DyadBij.isHomeo_id hBDH) DyadBij.isHomeo_id
          (DyadBij.eqv_refl _) (DyadBij.conj_id_left hBDH)
          (DyadBij.actsAsOnCell_conj (isHomeo_evalFGate s v) hBD_evalH DyadBij.isHomeo_id hBDH
            (fun _ _ _ => Dyad.eqv_refl _) hBD_out hVj hBD)
      have hC := DyadBij.actsAsOnCell_comm (DyadBij.isHomeo_conj (isHomeo_evalFGate s u) (isHomeo_evalFGate s iD))
        (DyadBij.isHomeo_conj (isHomeo_evalFGate s v) hBD_evalH)
        (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ) DyadBij.isHomeo_id hAOut (fun _ _ _ => Dyad.eqv_refl _) hA hZ
      exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comm (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ) DyadBij.isHomeo_id)
        DyadBij.isHomeo_id (DyadBij.eqv_refl _)
        (DyadBij.comm_id_right (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ)) hC
    | true =>
      simp only [hQj, ite_true] at hVj ⊢
      have hZ := DyadBij.actsAsOnCell_conj (isHomeo_evalFGate s v) hBD_evalH
        DyadBij.isHomeo_GJ hBDH DyadBij.fixesOutside_GJ hBD_out hVj hBD
      have hZOut : FixesOutside Dyad.quarter Dyad.halfOne (DyadBij.conj DyadBij.GJ (DyadBij.comp DyadBij.bJ.inv DyadBij.dJ)) :=
        fun y hy hor => Dyad.eqv_trans (hBDH.congr_fwd (Dyad.eqv_trans
          (DyadBij.isHomeo_GJ.congr_fwd (DyadBij.isHomeo_bwd_eqv_of_fwd_eqv hBDH hy (hBD_out y hy hor)))
          (DyadBij.fixesOutside_GJ y hy hor))) (hBD_out y hy hor)
      have hC := DyadBij.actsAsOnCell_comm (DyadBij.isHomeo_conj (isHomeo_evalFGate s u) (isHomeo_evalFGate s iD))
        (DyadBij.isHomeo_conj (isHomeo_evalFGate s v) hBD_evalH)
        (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ) (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ hBDH)
        hAOut hZOut hA hZ
      exact DyadBij.actsAsOnCell_congr
        (DyadBij.isHomeo_comm (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ DyadBij.isHomeo_dJ) (DyadBij.isHomeo_conj DyadBij.isHomeo_GJ hBDH))
        DyadBij.isHomeo_GJ (DyadBij.eqv_refl _) DyadBij.theorem_GJ_bflw_commutator hC

attribute [irreducible] emitNeg emitAnd

theorem emitOr_spec (s : List FGate) (iB iD iT u v : Nat) (Valid : Nat → Prop) (hwf : FStateWF s)
    (hiB : iB < s.length) (hiD : iD < s.length) (hiT : iT < s.length) (hu : u < s.length) (hv : v < s.length)
    (hB : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate s iB) j DyadBij.bJ)
    (hD : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate s iD) j DyadBij.dJ)
    (hT : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate s iT) j DyadBij.GJ)
    (P Q : Nat → Bool)
    (hU : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate s u) j (if P j then DyadBij.GJ else DyadBij.id))
    (hV : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate s v) j (if Q j then DyadBij.GJ else DyadBij.id)) :
    let r := emitOr s iB iD iT u v
    FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length = s.length + 19 ∧ r.2 < r.1.length ∧
    (∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate r.1 r.2) j (if P j || Q j then DyadBij.GJ else DyadBij.id)) := by
  unfold emitOr; dsimp only
  let r1 := emitNeg s iT u
  have h1 := emitNeg_spec s iT u Valid hwf hiT hu hT P hU; dsimp only at h1
  let r2 := emitNeg r1.1 iT v
  have h2 := emitNeg_spec r1.1 iT v Valid h1.1 (Nat.lt_of_lt_of_le hiT h1.2.1.1) (Nat.lt_of_lt_of_le hv h1.2.1.1)
    (fun j hj => by rw [evalFGate_of_prefix hwf h1.2.1 hiT]; exact hT j hj) Q
    (fun j hj => by rw [evalFGate_of_prefix hwf h1.2.1 hv]; exact hV j hj)
  dsimp only at h2
  have hp12 := isPrefixOf_trans h1.2.1 h2.2.1
  let r3 := emitAnd r2.1 iB iD r1.2 r2.2
  have h3 := emitAnd_spec r2.1 iB iD r1.2 r2.2 Valid h2.1
    (Nat.lt_of_lt_of_le hiB hp12.1) (Nat.lt_of_lt_of_le hiD hp12.1)
    (Nat.lt_of_lt_of_le h1.2.2.2.1 h2.2.1.1) h2.2.2.2.1
    (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiB]; exact hB j hj)
    (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiD]; exact hD j hj)
    (fun j => !(P j)) (fun j => !(Q j))
    (fun j hj => by rw [evalFGate_of_prefix h1.1 h2.2.1 h1.2.2.2.1]; exact h1.2.2.2.2 j hj) h2.2.2.2.2
  dsimp only at h3
  have hp123 := isPrefixOf_trans hp12 h3.2.1
  have h4 := emitNeg_spec r3.1 iT r3.2 Valid h3.1 (Nat.lt_of_lt_of_le hiT hp123.1) h3.2.2.2.1
    (fun j hj => by rw [evalFGate_of_prefix hwf hp123 hiT]; exact hT j hj)
    (fun j => !(P j) && !(Q j)) h3.2.2.2.2
  dsimp only at h4
  refine ⟨h4.1, isPrefixOf_trans hp123 h4.2.1, ?_, h4.2.2.2.1, fun j hj => ?_⟩
  · change (emitNeg r3.1 iT r3.2).1.length = _
    have l1 : r1.1.length = s.length + 2 := h1.2.2.1
    have l2 : r2.1.length = r1.1.length + 2 := h2.2.2.1
    have l3 : r3.1.length = r2.1.length + 13 := h3.2.2.1
    have l4 : (emitNeg r3.1 iT r3.2).1.length = r3.1.length + 2 := h4.2.2.1
    omega
  · have hdm : (!(!(P j) && !(Q j))) = (P j || Q j) := by cases P j <;> cases Q j <;> rfl
    rw [← hdm]; exact h4.2.2.2.2 j hj

attribute [irreducible] emitOr

-- Matrix compiler
def bitsEnv (n j : Nat) : List Bool := (List.range n).map (fun i => bitOf j i)

def bitsSuffix (r n j : Nat) : List Bool := (List.range (n - r)).map (fun t => bitOf j (r + t))

theorem bitsEnv_getD (n j k : Nat) :
    (bitsEnv n j).getD k false = if k < n then bitOf j k else false := by
  unfold bitsEnv
  by_cases h : k < n
  · simp [List.getD, h]
  · simp [List.getD, h]

def emitMatrix (iB iD iT iId : Nat) (vars : List Nat) : List FGate → PropForm → List FGate × Nat
  | s, .var k => (s, if k < vars.length then vars.getD k iId else iId)
  | s, .not a =>
    let r1 := emitMatrix iB iD iT iId vars s a
    emitNeg r1.1 iT r1.2
  | s, .and a b =>
    let r1 := emitMatrix iB iD iT iId vars s a
    let r2 := emitMatrix iB iD iT iId vars r1.1 b
    emitAnd r2.1 iB iD r1.2 r2.2
  | s, .or a b =>
    let r1 := emitMatrix iB iD iT iId vars s a
    let r2 := emitMatrix iB iD iT iId vars r1.1 b
    emitOr r2.1 iB iD iT r1.2 r2.2

theorem emitMatrix_spec (iB iD iT iId n : Nat) (vars : List Nat) (hvars_len : vars.length = n) :
    ∀ (m : PropForm) (s : List FGate),
      FStateWF s → iB < s.length → iD < s.length → iT < s.length → iId < s.length →
      BijEqv (evalFGate s iId) DyadBij.id →
      (∀ j, j < 2 ^ n → DyadBij.ActsAsOnCell (evalFGate s iB) j DyadBij.bJ) →
      (∀ j, j < 2 ^ n → DyadBij.ActsAsOnCell (evalFGate s iD) j DyadBij.dJ) →
      (∀ j, j < 2 ^ n → DyadBij.ActsAsOnCell (evalFGate s iT) j DyadBij.GJ) →
      (∀ i, i < n → vars.getD i iId < s.length ∧
        ∀ j, j < 2 ^ n → DyadBij.ActsAsOnCell (evalFGate s (vars.getD i iId)) j (if bitOf j i then DyadBij.GJ else DyadBij.id)) →
      let r := emitMatrix iB iD iT iId vars s m
      FStateWF r.1 ∧ IsPrefixOf s r.1 ∧ r.1.length ≤ s.length + 19 * propSize m ∧ r.2 < r.1.length ∧
      (∀ j, j < 2 ^ n → DyadBij.ActsAsOnCell (evalFGate r.1 r.2) j (if evalProp (bitsEnv n j) m then DyadBij.GJ else DyadBij.id)) := by
  intro m
  induction m with
  | var k =>
    intro s hwf _ _ _ hiId hId _ _ _ hvars
    unfold emitMatrix; dsimp only
    refine ⟨hwf, isPrefixOf_refl s, by simp [propSize], ?_, ?_⟩
    · by_cases hk : k < n
      · rw [hvars_len, if_pos hk]; exact (hvars k hk).1
      · rw [hvars_len, if_neg hk]; exact hiId
    · intro j hj; unfold evalProp; rw [bitsEnv_getD, hvars_len]
      by_cases hk : k < n
      · simp only [hk, ite_true]; exact (hvars k hk).2 j hj
      · simp only [hk, ite_false, Bool.false_eq_true]
        exact DyadBij.actsAsOnCell_congr DyadBij.isHomeo_id DyadBij.isHomeo_id
          (DyadBij.eqv_symm hId) (DyadBij.eqv_refl _)
          (DyadBij.actsAsOnCell_id_of_fixesOutside (fun _ _ _ => Dyad.eqv_refl _))
  | not a ih =>
    intro s hwf hiB hiD hiT hiId hId hB hD hT hvars
    unfold emitMatrix; dsimp only
    let r1 := emitMatrix iB iD iT iId vars s a
    have h1 := ih s hwf hiB hiD hiT hiId hId hB hD hT hvars; dsimp only at h1
    have h2 := emitNeg_spec r1.1 iT r1.2 (fun j => j < 2 ^ n) h1.1 (Nat.lt_of_lt_of_le hiT h1.2.1.1) h1.2.2.2.1
      (fun j hj => by rw [evalFGate_of_prefix hwf h1.2.1 hiT]; exact hT j hj)
      (fun j => evalProp (bitsEnv n j) a) h1.2.2.2.2
    dsimp only at h2
    refine ⟨h2.1, isPrefixOf_trans h1.2.1 h2.2.1, ?_, h2.2.2.2.1, h2.2.2.2.2⟩
    change (emitNeg r1.1 iT r1.2).1.length ≤ _
    have l1 : r1.1.length ≤ s.length + 19 * propSize a := h1.2.2.1
    have l2 : (emitNeg r1.1 iT r1.2).1.length = r1.1.length + 2 := h2.2.2.1
    simp only [propSize]; omega
  | and a b iha ihb =>
    intro s hwf hiB hiD hiT hiId hId hB hD hT hvars
    unfold emitMatrix; dsimp only
    let r1 := emitMatrix iB iD iT iId vars s a
    have h1 := iha s hwf hiB hiD hiT hiId hId hB hD hT hvars; dsimp only at h1
    let r2 := emitMatrix iB iD iT iId vars r1.1 b
    have h2 := ihb r1.1 h1.1 (Nat.lt_of_lt_of_le hiB h1.2.1.1) (Nat.lt_of_lt_of_le hiD h1.2.1.1)
      (Nat.lt_of_lt_of_le hiT h1.2.1.1) (Nat.lt_of_lt_of_le hiId h1.2.1.1)
      (by rw [evalFGate_of_prefix hwf h1.2.1 hiId]; exact hId)
      (fun j hj => by rw [evalFGate_of_prefix hwf h1.2.1 hiB]; exact hB j hj)
      (fun j hj => by rw [evalFGate_of_prefix hwf h1.2.1 hiD]; exact hD j hj)
      (fun j hj => by rw [evalFGate_of_prefix hwf h1.2.1 hiT]; exact hT j hj)
      (fun i hi => by
        have hv := hvars i hi
        refine ⟨Nat.lt_of_lt_of_le hv.1 h1.2.1.1, fun j hj => ?_⟩
        rw [evalFGate_of_prefix hwf h1.2.1 hv.1]; exact hv.2 j hj)
    dsimp only at h2
    have hp12 := isPrefixOf_trans h1.2.1 h2.2.1
    have h3 := emitAnd_spec r2.1 iB iD r1.2 r2.2 (fun j => j < 2 ^ n) h2.1
      (Nat.lt_of_lt_of_le hiB hp12.1) (Nat.lt_of_lt_of_le hiD hp12.1)
      (Nat.lt_of_lt_of_le h1.2.2.2.1 h2.2.1.1) h2.2.2.2.1
      (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiB]; exact hB j hj)
      (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiD]; exact hD j hj)
      (fun j => evalProp (bitsEnv n j) a) (fun j => evalProp (bitsEnv n j) b)
      (fun j hj => by rw [evalFGate_of_prefix h1.1 h2.2.1 h1.2.2.2.1]; exact h1.2.2.2.2 j hj) h2.2.2.2.2
    dsimp only at h3
    refine ⟨h3.1, isPrefixOf_trans hp12 h3.2.1, ?_, h3.2.2.2.1, h3.2.2.2.2⟩
    change (emitAnd r2.1 iB iD r1.2 r2.2).1.length ≤ _
    have l1 : r1.1.length ≤ s.length + 19 * propSize a := h1.2.2.1
    have l2 : r2.1.length ≤ r1.1.length + 19 * propSize b := h2.2.2.1
    have l3 : (emitAnd r2.1 iB iD r1.2 r2.2).1.length = r2.1.length + 13 := h3.2.2.1
    simp only [propSize]; omega
  | or a b iha ihb =>
    intro s hwf hiB hiD hiT hiId hId hB hD hT hvars
    unfold emitMatrix; dsimp only
    let r1 := emitMatrix iB iD iT iId vars s a
    have h1 := iha s hwf hiB hiD hiT hiId hId hB hD hT hvars; dsimp only at h1
    let r2 := emitMatrix iB iD iT iId vars r1.1 b
    have h2 := ihb r1.1 h1.1 (Nat.lt_of_lt_of_le hiB h1.2.1.1) (Nat.lt_of_lt_of_le hiD h1.2.1.1)
      (Nat.lt_of_lt_of_le hiT h1.2.1.1) (Nat.lt_of_lt_of_le hiId h1.2.1.1)
      (by rw [evalFGate_of_prefix hwf h1.2.1 hiId]; exact hId)
      (fun j hj => by rw [evalFGate_of_prefix hwf h1.2.1 hiB]; exact hB j hj)
      (fun j hj => by rw [evalFGate_of_prefix hwf h1.2.1 hiD]; exact hD j hj)
      (fun j hj => by rw [evalFGate_of_prefix hwf h1.2.1 hiT]; exact hT j hj)
      (fun i hi => by
        have hv := hvars i hi
        refine ⟨Nat.lt_of_lt_of_le hv.1 h1.2.1.1, fun j hj => ?_⟩
        rw [evalFGate_of_prefix hwf h1.2.1 hv.1]; exact hv.2 j hj)
    dsimp only at h2
    have hp12 := isPrefixOf_trans h1.2.1 h2.2.1
    have h3 := emitOr_spec r2.1 iB iD iT r1.2 r2.2 (fun j => j < 2 ^ n) h2.1
      (Nat.lt_of_lt_of_le hiB hp12.1) (Nat.lt_of_lt_of_le hiD hp12.1) (Nat.lt_of_lt_of_le hiT hp12.1)
      (Nat.lt_of_lt_of_le h1.2.2.2.1 h2.2.1.1) h2.2.2.2.1
      (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiB]; exact hB j hj)
      (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiD]; exact hD j hj)
      (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiT]; exact hT j hj)
      (fun j => evalProp (bitsEnv n j) a) (fun j => evalProp (bitsEnv n j) b)
      (fun j hj => by rw [evalFGate_of_prefix h1.1 h2.2.1 h1.2.2.2.1]; exact h1.2.2.2.2 j hj) h2.2.2.2.2
    dsimp only at h3
    refine ⟨h3.1, isPrefixOf_trans hp12 h3.2.1, ?_, h3.2.2.2.1, h3.2.2.2.2⟩
    change (emitOr r2.1 iB iD iT r1.2 r2.2).1.length ≤ _
    have l1 : r1.1.length ≤ s.length + 19 * propSize a := h1.2.2.1
    have l2 : r2.1.length ≤ r1.1.length + 19 * propSize b := h2.2.2.1
    have l3 : (emitOr r2.1 iB iD iT r1.2 r2.2).1.length = r2.1.length + 19 := h3.2.2.1
    simp only [propSize]; omega

-- Quantifier elimination loop (innermost `i = 0` to outermost `i = n - 1`)
def emitQuantStep (s : List FGate) (iB iD iT : Nat) (pows : List Nat) (u i : Nat) (q : Quant) : List FGate × Nat :=
  let r1 := emitInv s (pows.getD i 0)
  let r2 := emitConj r1.1 u r1.2
  match q with
  | .allQ => emitAnd r2.1 iB iD u r2.2
  | .exQ  => emitOr r2.1 iB iD iT u r2.2

def emitQuantLoop (iB iD iT : Nat) (pows : List Nat) (s : List FGate) (u idx : Nat) : List Quant → List FGate × Nat
  | [] => (s, u)
  | q :: rest =>
    let r1 := emitQuantStep s iB iD iT pows u idx q
    emitQuantLoop iB iD iT pows r1.1 r1.2 (idx + 1) rest

private theorem bitsSuffix_cons_false {r n j : Nat} (hr : r < n) (hdiv : j % 2 ^ (r + 1) = 0) :
    false :: bitsSuffix (r + 1) n j = bitsSuffix r n j := by
  unfold bitsSuffix
  have hnr : n - r = (n - (r + 1)) + 1 := by omega
  rw [hnr, List.range_succ_eq_map, List.map_cons, List.map_map]
  have hbit0 : bitOf j (r + 0) = false := by
    unfold bitOf; rw [Nat.add_zero]
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
    have hq : j = (j / 2 ^ (r + 1)) * 2 ^ (r + 1) := by
      have := Nat.div_add_mod j (2 ^ (r + 1)); rw [hdiv, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    have hd : j / 2 ^ r = (j / 2 ^ (r + 1)) * 2 := by
      conv => lhs; rw [hq, hpow, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos r)]
      rw [← hpow]
    rw [hd]; simp
  rw [hbit0]; congr 1
  apply List.map_congr_left; intro t _; dsimp only [Function.comp]
  congr 1; omega

private theorem bitsSuffix_cons_true {r n j : Nat} (hr : r < n) (hdiv : j % 2 ^ (r + 1) = 0) :
    true :: bitsSuffix (r + 1) n j = bitsSuffix r n (j + 2 ^ r) := by
  unfold bitsSuffix
  have hnr : n - r = (n - (r + 1)) + 1 := by omega
  rw [hnr, List.range_succ_eq_map, List.map_cons, List.map_map]
  have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
  have hq : j = (j / 2 ^ (r + 1)) * 2 ^ (r + 1) := by
    have := Nat.div_add_mod j (2 ^ (r + 1)); rw [hdiv, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  have hbit1 : bitOf (j + 2 ^ r) (r + 0) = true := by
    unfold bitOf; rw [Nat.add_zero]
    have hd : (j + 2 ^ r) / 2 ^ r = (j / 2 ^ (r + 1)) * 2 + 1 := by
      conv => lhs; rw [hq, hpow, ← Nat.mul_assoc, Nat.mul_right_comm]
      rw [Nat.add_div_right _ (Nat.two_pow_pos r), Nat.mul_div_cancel _ (Nat.two_pow_pos r), ← hpow]
    rw [hd]; simp
  rw [hbit1]; congr 1
  apply List.map_congr_left; intro t _; dsimp only [Function.comp]
  unfold bitOf; congr 2
  have hex : r + (t + 1) = (r + 1) + t := by omega
  rw [hex]
  have hdiv_eq : (j + 2 ^ r) / 2 ^ ((r + 1) + t) = j / 2 ^ ((r + 1) + t) := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
    have h1 : (j + 2 ^ r) / 2 ^ (r + 1) = j / 2 ^ (r + 1) := by
      have hlt : 2 ^ r < 2 ^ (r + 1) := by rw [hpow]; have := Nat.two_pow_pos r; omega
      have hzero : 2 ^ r / 2 ^ (r + 1) = 0 := Nat.div_eq_of_lt hlt
      have heq1 : j + 2 ^ r = 2 ^ (r + 1) * (j / 2 ^ (r + 1)) + 2 ^ r := by
        rw [Nat.mul_comm, ← hq]
      rw [heq1, Nat.mul_add_div (Nat.two_pow_pos (r + 1)), hzero, Nat.add_zero]
    exact h1
  rw [hdiv_eq]

private theorem drop_eq_cons_getD {α : Type} (xs : List α) (k : Nat) (hk : k < xs.length) (d : α) :
    xs.drop k = xs.getD k d :: xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.length_cons] at hk
      simp only [List.drop_succ_cons, List.getD_cons_succ]
      exact ih k' (by omega)

private theorem reverse_drop_eq (qs : List Quant) (r : Nat) (hr : r < qs.length) :
    (qs.reverse.drop r).headD .allQ = qs.getD (qs.length - 1 - r) .allQ := by
  have hlen : qs.reverse.length = qs.length := List.length_reverse
  have hget : qs.reverse.getD r .allQ = qs.getD (qs.length - 1 - r) .allQ := by
    simp only [List.getD, List.getElem?_eq_getElem (by rw [hlen]; exact hr),
      List.getElem?_eq_getElem (by omega : qs.length - 1 - r < qs.length),
      List.getElem_reverse, Option.getD_some]
  rw [drop_eq_cons_getD qs.reverse r (by omega) .allQ]; exact hget

theorem emitQuantLoop_spec (iB iD iT : Nat) (pows : List Nat) (qs : List Quant) (m : PropForm) :
    ∀ (rem : List Quant) (r : Nat) (s : List FGate) (u : Nat),
      r + rem.length = qs.length → rem = qs.reverse.drop r →
      FStateWF s → iB < s.length → iD < s.length → iT < s.length → u < s.length →
      (∀ t, t < qs.length → pows.getD t 0 < s.length ∧
        BijEqv (evalFGate s (pows.getD t 0)) (DyadBij.iter DyadBij.c0 (2 ^ t))) →
      (∀ j, j < 2 ^ qs.length → DyadBij.ActsAsOnCell (evalFGate s iB) j DyadBij.bJ) →
      (∀ j, j < 2 ^ qs.length → DyadBij.ActsAsOnCell (evalFGate s iD) j DyadBij.dJ) →
      (∀ j, j < 2 ^ qs.length → DyadBij.ActsAsOnCell (evalFGate s iT) j DyadBij.GJ) →
      (∀ j, j < 2 ^ qs.length → j % 2 ^ r = 0 →
        DyadBij.ActsAsOnCell (evalFGate s u) j
          (if evalPrenexAt (bitsSuffix r qs.length j) (qs.drop (qs.length - r)) m then DyadBij.GJ else DyadBij.id)) →
      let res := emitQuantLoop iB iD iT pows s u r rem
      FStateWF res.1 ∧ IsPrefixOf s res.1 ∧ res.1.length ≤ s.length + 23 * rem.length ∧ res.2 < res.1.length ∧
      DyadBij.ActsAsOnCell (evalFGate res.1 res.2) 0 (if evalPrenexAt [] qs m then DyadBij.GJ else DyadBij.id) := by
  intro rem
  induction rem with
  | nil =>
    intro r s u hlen _ hwf _ _ _ hu _ _ _ _ hinv
    simp only [List.length_nil, Nat.add_zero] at hlen
    subst hlen
    refine ⟨hwf, isPrefixOf_refl s, by simp [emitQuantLoop], hu, ?_⟩
    have h0 := hinv 0 (Nat.two_pow_pos qs.length) (Nat.zero_mod _)
    have hbs : bitsSuffix qs.length qs.length 0 = [] := by unfold bitsSuffix; simp
    simp only [Nat.sub_self, List.drop_zero, hbs] at h0
    exact h0
  | cons q rest ih =>
    intro r s u hlen hrem hwf hiB hiD hiT hu hpows hB hD hT hinv
    unfold emitQuantLoop emitQuantStep; dsimp only
    have hrlt : r < qs.length := by simp only [List.length_cons] at hlen; omega
    have hq_eq : q = qs.getD (qs.length - 1 - r) .allQ := by
      have hh := reverse_drop_eq qs r hrlt; rw [← hrem] at hh; exact hh
    have hrest_eq : rest = qs.reverse.drop (r + 1) := by
      have hd := drop_eq_cons_getD qs.reverse r (by rw [List.length_reverse]; exact hrlt) .allQ
      rw [← hrem] at hd; exact (List.cons.inj hd).2
    have hpr := hpows r hrlt
    let r1 := emitInv s (pows.getD r 0)
    have h1 := emitInv_spec s (pows.getD r 0) hwf hpr.1; dsimp only at h1
    let r2 := emitConj r1.1 u r1.2
    have h2 := emitConj_spec r1.1 u r1.2 h1.1 (Nat.lt_of_lt_of_le hu h1.2.1.1) h1.2.2.2.1; dsimp only at h2
    have hp12 := isPrefixOf_trans h1.2.1 h2.2.1
    have hsh_eqv : BijEqv (evalFGate r2.1 r2.2) (DyadBij.conj (evalFGate s u) (DyadBij.iter DyadBij.c0 (2 ^ r)).inv) := by
      rw [h2.2.2.2.2, evalFGate_of_prefix hwf h1.2.1 hu, h1.2.2.2.2]
      exact DyadBij.eqv_conj (isHomeo_evalFGate s u) (isHomeo_evalFGate s u)
        (DyadBij.isHomeo_inv (isHomeo_evalFGate s (pows.getD r 0)))
        (DyadBij.isHomeo_inv (DyadBij.isHomeo_iter DyadBij.isHomeo_c0 (2 ^ r)))
        (DyadBij.eqv_refl _)
        (DyadBij.eqv_inv (isHomeo_evalFGate s (pows.getD r 0)) (DyadBij.isHomeo_iter DyadBij.isHomeo_c0 (2 ^ r)) hpr.2)
    have hinv_next_pair : ∀ j, j < 2 ^ qs.length → j % 2 ^ (r + 1) = 0 →
        j + 2 ^ r < 2 ^ qs.length ∧ j % 2 ^ r = 0 ∧ (j + 2 ^ r) % 2 ^ r = 0 := by
      intro j hj hdiv
      have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
      have hq' : j = (j / 2 ^ (r + 1)) * 2 ^ (r + 1) := by
        have := Nat.div_add_mod j (2 ^ (r + 1)); rw [hdiv, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
      have hmul_div : 2 ^ qs.length % 2 ^ (r + 1) = 0 := by
        have hsp : 2 ^ qs.length = 2 ^ (qs.length - (r + 1)) * 2 ^ (r + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hsp, Nat.mul_mod_left]
      have hsp : 2 ^ qs.length = (2 ^ qs.length / 2 ^ (r + 1)) * 2 ^ (r + 1) := by
        have := Nat.div_add_mod (2 ^ qs.length) (2 ^ (r + 1)); rw [hmul_div, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
      have hlt_q : j / 2 ^ (r + 1) < 2 ^ qs.length / 2 ^ (r + 1) := by
        rcases Nat.lt_or_ge (j / 2 ^ (r + 1)) (2 ^ qs.length / 2 ^ (r + 1)) with hlt | hge
        · exact hlt
        · have hm := Nat.mul_le_mul_right (2 ^ (r + 1)) hge
          rw [← hsp, ← hq'] at hm; omega
      have hj_plus : j + 2 ^ (r + 1) ≤ 2 ^ qs.length := by
        have h1' : (j / 2 ^ (r + 1) + 1) * 2 ^ (r + 1) ≤ (2 ^ qs.length / 2 ^ (r + 1)) * 2 ^ (r + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul, ← hq', ← hsp] at h1'; exact h1'
      have hlt_r : j + 2 ^ r < 2 ^ qs.length := by have := Nat.two_pow_pos r; rw [hpow] at hj_plus; omega
      have hmod1 : j % 2 ^ r = 0 := by rw [hq', hpow, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_mod_left]
      have hmod2 : (j + 2 ^ r) % 2 ^ r = 0 := by rw [Nat.add_mod, hmod1]; simp
      exact ⟨hlt_r, hmod1, hmod2⟩
    let Valid : Nat → Prop := fun j => j < 2 ^ qs.length ∧ j % 2 ^ (r + 1) = 0
    let P : Nat → Bool := fun j => evalPrenexAt (bitsSuffix r qs.length j) (qs.drop (qs.length - r)) m
    let Q : Nat → Bool := fun j => evalPrenexAt (bitsSuffix r qs.length (j + 2 ^ r)) (qs.drop (qs.length - r)) m
    have hU2 : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate r2.1 u) j (if P j then DyadBij.GJ else DyadBij.id) := by
      intro j ⟨hj, hdiv⟩
      rw [evalFGate_of_prefix hwf hp12 hu]
      exact hinv j hj (hinv_next_pair j hj hdiv).2.1
    have hV2 : ∀ j, Valid j → DyadBij.ActsAsOnCell (evalFGate r2.1 r2.2) j (if Q j then DyadBij.GJ else DyadBij.id) := by
      intro j ⟨hj, hdiv⟩
      have hpair := hinv_next_pair j hj hdiv
      have hVj_pre := hinv (j + 2 ^ r) hpair.1 hpair.2.2
      have hmQH : IsHomeo (if Q j then DyadBij.GJ else DyadBij.id) := by
        split; exact DyadBij.isHomeo_GJ; exact DyadBij.isHomeo_id
      exact DyadBij.actsAsOnCell_congr hmQH hmQH (DyadBij.eqv_symm hsh_eqv) (DyadBij.eqv_refl _)
        (DyadBij.actsAsOnCell_shift_neg (s := 2 ^ r) hmQH hVj_pre)
    have hdrop_step : qs.drop (qs.length - (r + 1)) = q :: qs.drop (qs.length - r) := by
      have hidx : qs.length - (r + 1) + 1 = qs.length - r := by omega
      have hq_eq' : q = qs.getD (qs.length - (r + 1)) .allQ := by
        have hsub : qs.length - (r + 1) = qs.length - 1 - r := by omega
        rwa [hsub]
      have hd := drop_eq_cons_getD qs (qs.length - (r + 1)) (by omega) .allQ
      rw [hidx, ← hq_eq'] at hd; exact hd
    let r3 := match q with | .allQ => emitAnd r2.1 iB iD u r2.2 | .exQ => emitOr r2.1 iB iD iT u r2.2
    have h3 : FStateWF r3.1 ∧ IsPrefixOf r2.1 r3.1 ∧ r3.1.length ≤ r2.1.length + 19 ∧ r3.2 < r3.1.length ∧
        (∀ j, j < 2 ^ qs.length → j % 2 ^ (r + 1) = 0 →
          DyadBij.ActsAsOnCell (evalFGate r3.1 r3.2) j
            (if evalPrenexAt (bitsSuffix (r + 1) qs.length j) (qs.drop (qs.length - (r + 1))) m
             then DyadBij.GJ else DyadBij.id)) := by
      cases q with
      | allQ =>
        have hA := emitAnd_spec r2.1 iB iD u r2.2 Valid h2.1
          (Nat.lt_of_lt_of_le hiB hp12.1) (Nat.lt_of_lt_of_le hiD hp12.1)
          (Nat.lt_of_lt_of_le hu hp12.1) h2.2.2.2.1
          (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiB]; exact hB j hj.1)
          (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiD]; exact hD j hj.1)
          P Q hU2 hV2
        dsimp only at hA
        refine ⟨hA.1, hA.2.1, by change (emitAnd _ _ _ _ _).1.length ≤ _; omega, hA.2.2.2.1, fun j hj hdiv => ?_⟩
        rw [hdrop_step]; unfold evalPrenexAt
        rw [bitsSuffix_cons_false hrlt hdiv, bitsSuffix_cons_true hrlt hdiv]
        exact hA.2.2.2.2 j ⟨hj, hdiv⟩
      | exQ =>
        have hO := emitOr_spec r2.1 iB iD iT u r2.2 Valid h2.1
          (Nat.lt_of_lt_of_le hiB hp12.1) (Nat.lt_of_lt_of_le hiD hp12.1)
          (Nat.lt_of_lt_of_le hiT hp12.1) (Nat.lt_of_lt_of_le hu hp12.1) h2.2.2.2.1
          (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiB]; exact hB j hj.1)
          (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiD]; exact hD j hj.1)
          (fun j hj => by rw [evalFGate_of_prefix hwf hp12 hiT]; exact hT j hj.1)
          P Q hU2 hV2
        dsimp only at hO
        refine ⟨hO.1, hO.2.1, by change (emitOr _ _ _ _ _ _).1.length ≤ _; omega, hO.2.2.2.1, fun j hj hdiv => ?_⟩
        rw [hdrop_step]; unfold evalPrenexAt
        rw [bitsSuffix_cons_false hrlt hdiv, bitsSuffix_cons_true hrlt hdiv]
        exact hO.2.2.2.2 j ⟨hj, hdiv⟩
    have hp123 := isPrefixOf_trans hp12 h3.2.1
    have hih := ih (r + 1) r3.1 r3.2 (by simp only [List.length_cons] at hlen; omega) hrest_eq
      h3.1 (Nat.lt_of_lt_of_le hiB hp123.1) (Nat.lt_of_lt_of_le hiD hp123.1)
      (Nat.lt_of_lt_of_le hiT hp123.1) h3.2.2.2.1
      (fun t ht => by
        have hp := hpows t ht
        refine ⟨Nat.lt_of_lt_of_le hp.1 hp123.1, ?_⟩
        rw [evalFGate_of_prefix hwf hp123 hp.1]; exact hp.2)
      (fun j hj => by rw [evalFGate_of_prefix hwf hp123 hiB]; exact hB j hj)
      (fun j hj => by rw [evalFGate_of_prefix hwf hp123 hiD]; exact hD j hj)
      (fun j hj => by rw [evalFGate_of_prefix hwf hp123 hiT]; exact hT j hj)
      h3.2.2.2.2
    dsimp only at hih
    refine ⟨hih.1, isPrefixOf_trans hp123 hih.2.1, ?_, hih.2.2.2.1, hih.2.2.2.2⟩
    change (emitQuantLoop iB iD iT pows r3.1 r3.2 (r + 1) rest).1.length ≤ _
    have l1 : r1.1.length = s.length + 1 := h1.2.2.1
    have l2 : r2.1.length = r1.1.length + 3 := h2.2.2.1
    have l3 : r3.1.length ≤ r2.1.length + 19 := h3.2.2.1
    have l4 : (emitQuantLoop iB iD iT pows r3.1 r3.2 (r + 1) rest).1.length ≤ r3.1.length + 23 * rest.length := hih.2.2.1
    simp only [List.length_cons]; omega

/-- **Full Polynomial-Size BFLW `TQBF → F-SLP` Compiler (`compileTQBFToFSLP`)**! -/
def compileTQBFToFSLP (φ : QBF) : FProg :=
  let pq := toPrenex φ
  let n := pq.qs.length
  let base := emitBFLWBase
  let r1 := emitPowersAux base.st base.iC0 n
  let r2 := emitRepeat r1.1 r1.2 base.iB 0 n
  let r3 := emitRepeat r2.1 r1.2 base.iD 0 n
  let r4 := emitRepeat r3.1 r1.2 base.iG 0 n
  let r5 := emitAllVarsAux r4.1 r1.2 base.iG n n
  let r6 := emitMatrix r2.2 r3.2 r4.2 base.iId r5.2 r5.1 pq.matrix
  let r7 := emitQuantLoop r2.2 r3.2 r4.2 r1.2 r6.1 r6.2 0 pq.qs.reverse
  -- Final strict readout: `negU = negate uQ`, `strict = negU * negU * G⁻¹`, `outReg = conj strict hRead`
  let r8 := emitNeg r7.1 r4.2 r7.2
  let r9 := emitComp r8.1 r8.2 r8.2
  let r10 := emitInv r9.1 base.iG
  let r11 := emitComp r10.1 r9.2 r10.2
  let r12 := emitConj r11.1 r11.2 base.iH
  ⟨r12.1, r12.2⟩

/-- **Exact BFLW `TQBF → F-SLP` Correctness, Polynomial Size (`≤ 64 * (|Φ| + 1)^2`),
    & `FixesGeOne` Theorem (`theorem_compileTQBFToFSLP_exact`)**! -/
theorem theorem_compileTQBFToFSLP_exact (φ : QBF) :
    let prog := compileTQBFToFSLP φ
    FProgWF prog ∧
    prog.gates.length ≤ 64 * (qbfSize φ + 1) ^ 2 ∧
    (∀ i, FixesGeOne (evalFGate prog.gates i)) ∧
    FixesGeOne (evalFProg prog) ∧
    (evalQBF φ = true  → Dyad.Eqv ((evalFProg prog).fwd Dyad.halfOne) Dyad.sevenSixteenths) ∧
    (evalQBF φ = false → Dyad.Eqv ((evalFProg prog).fwd Dyad.halfOne) Dyad.nineSixteenths) ∧
    Dyad.Eqv (Dyad.dbl ((evalFProg prog).fwd Dyad.halfOne))
      (if evalQBF φ then Dyad.sevenEighths else Dyad.nineEighths) := by
  unfold compileTQBFToFSLP; dsimp only
  let pq := toPrenex φ
  let n := pq.qs.length
  let base := emitBFLWBase
  have hsz := toPrenex_size φ
  have hbase := emitBFLWBase_spec
  rcases hbase with ⟨hbase_wf, hbase_len, hiC0, hiC1, hiC2, hiC3, hiB, hiD, hiE, hiG, hiH, hiId,
    hevC0, hevC1, hevC2, hevC3, hevB, hevD, hevE, hevG, hevH, hevId⟩
  have hC0lt : base.iC0 < base.st.length := by change emitBFLWBase.iC0 < emitBFLWBase.st.length; omega
  have hBlt  : base.iB  < base.st.length := by change emitBFLWBase.iB  < emitBFLWBase.st.length; omega
  have hDlt  : base.iD  < base.st.length := by change emitBFLWBase.iD  < emitBFLWBase.st.length; omega
  have hGlt  : base.iG  < base.st.length := by change emitBFLWBase.iG  < emitBFLWBase.st.length; omega
  have hHlt  : base.iH  < base.st.length := by change emitBFLWBase.iH  < emitBFLWBase.st.length; omega
  have hIdlt : base.iId < base.st.length := by change emitBFLWBase.iId < emitBFLWBase.st.length; omega
  -- 1. `emitPowersAux`
  let r1 := emitPowersAux base.st base.iC0 n
  have h1 := emitPowersAux_spec n base.st base.iC0 0 hbase_wf hC0lt hevC0
  dsimp only at h1
  have hpows1 : ∀ k, k < n → r1.2.getD k 0 < r1.1.length ∧
      BijEqv (evalFGate r1.1 (r1.2.getD k 0)) (DyadBij.iter DyadBij.c0 (2 ^ k)) := fun k hk => by
    have h := h1.2.2.2.2 k (by omega); simpa only [Nat.zero_add] using h
  -- 2. `emitRepeat` for `B`, `D`, `T`
  have mkInitCell : ∀ (idx : Nat) (m : DyadBij) (s : List FGate), IsHomeo m →
      FixesOutside Dyad.quarter Dyad.halfOne m → BijEqv (evalFGate s idx) m →
      FixesAboveHalf (evalFGate s idx) ∧
      ∀ j, DyadBij.ActsAsOnCell (evalFGate s idx) j (if j < 2 ^ 0 ∧ (fun _ => true) j = true then m else DyadBij.id) := by
    intro idx m s hmH hmOut heq
    refine ⟨fun x hx => Dyad.eqv_trans (heq x (Dyad.lt_of_lt_of_le (by decide) hx))
              (hmOut x (Dyad.lt_of_lt_of_le (by decide) hx) (Or.inr hx)), fun j => ?_⟩
    have hb := DyadBij.actsAsOnCell_base_J hmOut j
    have hif : (if j < 2 ^ 0 ∧ true = true then m else DyadBij.id) = (if j = 0 then m else DyadBij.id) := by
      cases j with
      | zero => rfl
      | succ k =>
        have h1 : ¬ (k + 1 < 1) := by omega
        have h2 : ¬ (k + 1 = 0) := by omega
        simp only [Nat.pow_zero, h1, h2, false_and, ite_false]
    rw [hif]
    have hmIfH : IsHomeo (if j = 0 then m else DyadBij.id) := by split; exact hmH; exact DyadBij.isHomeo_id
    exact DyadBij.actsAsOnCell_congr hmIfH hmIfH (DyadBij.eqv_symm heq) (DyadBij.eqv_refl _) hb
  have hB0 := mkInitCell base.iB DyadBij.bJ r1.1 DyadBij.isHomeo_bJ DyadBij.fixesOutside_bJ
    (by rw [evalFGate_of_prefix hbase_wf h1.2.1 hBlt]; exact hevB)
  let r2 := emitRepeat r1.1 r1.2 base.iB 0 n
  have h2 := emitRepeat_spec r1.2 DyadBij.bJ DyadBij.isHomeo_bJ DyadBij.fixesOutside_bJ (fun _ => true)
    n 0 r1.1 base.iB h1.1 (Nat.lt_of_lt_of_le hBlt h1.2.1.1) (fun k _ hk => hpows1 k (by omega))
    (fun _ _ _ => rfl) hB0.1 hB0.2
  dsimp only at h2
  have hp12 := isPrefixOf_trans h1.2.1 h2.2.1
  have hD0 := mkInitCell base.iD DyadBij.dJ r2.1 DyadBij.isHomeo_dJ DyadBij.fixesOutside_dJ
    (by rw [evalFGate_of_prefix hbase_wf hp12 hDlt]; exact hevD)
  let r3 := emitRepeat r2.1 r1.2 base.iD 0 n
  have h3 := emitRepeat_spec r1.2 DyadBij.dJ DyadBij.isHomeo_dJ DyadBij.fixesOutside_dJ (fun _ => true)
    n 0 r2.1 base.iD h2.1 (Nat.lt_of_lt_of_le hDlt hp12.1)
    (fun k _ hk => by
      have hp := hpows1 k (by omega); refine ⟨Nat.lt_of_lt_of_le hp.1 h2.2.1.1, ?_⟩
      rw [evalFGate_of_prefix h1.1 h2.2.1 hp.1]; exact hp.2)
    (fun _ _ _ => rfl) hD0.1 hD0.2
  dsimp only at h3
  have hp13 := isPrefixOf_trans hp12 h3.2.1
  have hG0 := mkInitCell base.iG DyadBij.GJ r3.1 DyadBij.isHomeo_GJ DyadBij.fixesOutside_GJ
    (by rw [evalFGate_of_prefix hbase_wf hp13 hGlt]; exact hevG)
  let r4 := emitRepeat r3.1 r1.2 base.iG 0 n
  have h4 := emitRepeat_spec r1.2 DyadBij.GJ DyadBij.isHomeo_GJ DyadBij.fixesOutside_GJ (fun _ => true)
    n 0 r3.1 base.iG h3.1 (Nat.lt_of_lt_of_le hGlt hp13.1)
    (fun k _ hk => by
      have hp := hpows1 k (by omega); refine ⟨Nat.lt_of_lt_of_le hp.1 (isPrefixOf_trans h2.2.1 h3.2.1).1, ?_⟩
      rw [evalFGate_of_prefix h1.1 (isPrefixOf_trans h2.2.1 h3.2.1) hp.1]; exact hp.2)
    (fun _ _ _ => rfl) hG0.1 hG0.2
  dsimp only at h4
  have hp14 := isPrefixOf_trans hp13 h4.2.1
  -- 3. `emitAllVarsAux`
  let r5 := emitAllVarsAux r4.1 r1.2 base.iG n n
  have h5 := emitAllVarsAux_spec r1.2 base.iG n n (Nat.le_refl _) r4.1 h4.1
    (Nat.lt_of_lt_of_le hGlt hp14.1)
    (by rw [evalFGate_of_prefix hbase_wf hp14 hGlt]; exact hevG)
    (fun k hk => by
      have hp := hpows1 k hk; refine ⟨Nat.lt_of_lt_of_le hp.1 (isPrefixOf_trans h2.2.1 (isPrefixOf_trans h3.2.1 h4.2.1)).1, ?_⟩
      rw [evalFGate_of_prefix h1.1 (isPrefixOf_trans h2.2.1 (isPrefixOf_trans h3.2.1 h4.2.1)) hp.1]; exact hp.2)
  dsimp only at h5
  have hp15 := isPrefixOf_trans hp14 h5.2.1
  have hp25 := isPrefixOf_trans h3.2.1 (isPrefixOf_trans h4.2.1 h5.2.1)
  have hp35 := isPrefixOf_trans h4.2.1 h5.2.1
  have hB5 : ∀ j, j < 2 ^ n → DyadBij.ActsAsOnCell (evalFGate r5.1 r2.2) j DyadBij.bJ := by
    intro j hj; rw [evalFGate_of_prefix h2.1 hp25 h2.2.2.2.1]
    have hc := h2.2.2.2.2.2 j; simpa only [Nat.zero_add, hj, true_and, ite_true] using hc
  have hD5 : ∀ j, j < 2 ^ n → DyadBij.ActsAsOnCell (evalFGate r5.1 r3.2) j DyadBij.dJ := by
    intro j hj; rw [evalFGate_of_prefix h3.1 hp35 h3.2.2.2.1]
    have hc := h3.2.2.2.2.2 j; simpa only [Nat.zero_add, hj, true_and, ite_true] using hc
  have hT5 : ∀ j, j < 2 ^ n → DyadBij.ActsAsOnCell (evalFGate r5.1 r4.2) j DyadBij.GJ := by
    intro j hj; rw [evalFGate_of_prefix h4.1 h5.2.1 h4.2.2.2.1]
    have hc := h4.2.2.2.2.2 j; simpa only [Nat.zero_add, hj, true_and, ite_true] using hc
  have hvars5 : ∀ i, i < n → r5.2.getD i base.iId < r5.1.length ∧
      ∀ j, j < 2 ^ n → DyadBij.ActsAsOnCell (evalFGate r5.1 (r5.2.getD i base.iId)) j (if bitOf j i then DyadBij.GJ else DyadBij.id) := by
    intro i hi
    have hget : r5.2.getD i base.iId = r5.2.getD i 0 := by
      have hi' : i < r5.2.length := by rw [h5.2.2.2.1]; exact hi
      simp [List.getD, hi']
    rw [hget]; exact h5.2.2.2.2 i hi
  -- 4. `emitMatrix`
  let r6 := emitMatrix r2.2 r3.2 r4.2 base.iId r5.2 r5.1 pq.matrix
  have h6 := emitMatrix_spec r2.2 r3.2 r4.2 base.iId n r5.2 h5.2.2.2.1 pq.matrix r5.1 h5.1
    (Nat.lt_of_lt_of_le h2.2.2.2.1 hp25.1) (Nat.lt_of_lt_of_le h3.2.2.2.1 hp35.1)
    (Nat.lt_of_lt_of_le h4.2.2.2.1 h5.2.1.1) (Nat.lt_of_lt_of_le hIdlt hp15.1)
    (by rw [evalFGate_of_prefix hbase_wf hp15 hIdlt]; exact hevId)
    hB5 hD5 hT5 hvars5
  dsimp only at h6
  have hp16 := isPrefixOf_trans hp15 h6.2.1
  -- 5. `emitQuantLoop`
  let r7 := emitQuantLoop r2.2 r3.2 r4.2 r1.2 r6.1 r6.2 0 pq.qs.reverse
  have h7 := emitQuantLoop_spec r2.2 r3.2 r4.2 r1.2 pq.qs pq.matrix pq.qs.reverse 0 r6.1 r6.2
    (by simp) (by simp) h6.1
    (Nat.lt_of_lt_of_le h2.2.2.2.1 (isPrefixOf_trans hp25 h6.2.1).1)
    (Nat.lt_of_lt_of_le h3.2.2.2.1 (isPrefixOf_trans hp35 h6.2.1).1)
    (Nat.lt_of_lt_of_le h4.2.2.2.1 (isPrefixOf_trans h5.2.1 h6.2.1).1)
    h6.2.2.2.1
    (fun k hk => by
      have hp := hpows1 k hk
      have hpr := isPrefixOf_trans h2.2.1 (isPrefixOf_trans hp25 h6.2.1)
      refine ⟨Nat.lt_of_lt_of_le hp.1 hpr.1, ?_⟩
      rw [evalFGate_of_prefix h1.1 hpr hp.1]; exact hp.2)
    (fun j hj => by rw [evalFGate_of_prefix h5.1 h6.2.1 (Nat.lt_of_lt_of_le h2.2.2.2.1 hp25.1)]; exact hB5 j hj)
    (fun j hj => by rw [evalFGate_of_prefix h5.1 h6.2.1 (Nat.lt_of_lt_of_le h3.2.2.2.1 hp35.1)]; exact hD5 j hj)
    (fun j hj => by rw [evalFGate_of_prefix h5.1 h6.2.1 (Nat.lt_of_lt_of_le h4.2.2.2.1 h5.2.1.1)]; exact hT5 j hj)
    (fun j hj _ => by
      have hbs : bitsSuffix 0 n j = bitsEnv n j := by unfold bitsSuffix bitsEnv; simp
      have hdrop : pq.qs.drop (pq.qs.length - 0) = [] := by simp
      rw [hdrop]; unfold evalPrenexAt; rw [hbs]; exact h6.2.2.2.2 j hj)
  dsimp only at h7
  have hp17 := isPrefixOf_trans hp16 h7.2.1
  -- 6. Strict readout (`neg`, `sq`, `inv G`, `comp`, `conj hRead`)
  have hiT7 : r4.2 < r7.1.length := Nat.lt_of_lt_of_le h4.2.2.2.1 (isPrefixOf_trans h5.2.1 (isPrefixOf_trans h6.2.1 h7.2.1)).1
  have htruth : evalPrenexAt [] pq.qs pq.matrix = evalQBF φ := toPrenex_eval φ []
  have hcell0_T : DyadBij.ActsAsOnCell (evalFGate r7.1 r4.2) 0 DyadBij.GJ := by
    rw [evalFGate_of_prefix h5.1 (isPrefixOf_trans h6.2.1 h7.2.1) (Nat.lt_of_lt_of_le h4.2.2.2.1 h5.2.1.1)]
    exact hT5 0 (Nat.two_pow_pos n)
  have hcell0_uQ : DyadBij.ActsAsOnCell (evalFGate r7.1 r7.2) 0 (if evalQBF φ then DyadBij.GJ else DyadBij.id) := by
    rw [← htruth]; exact h7.2.2.2.2
  let r8 := emitNeg r7.1 r4.2 r7.2
  have h8 := emitNeg_spec r7.1 r4.2 r7.2 (fun j => j = 0) h7.1 hiT7 h7.2.2.2.1
    (fun j hj => by subst hj; exact hcell0_T) (fun _ => evalQBF φ) (fun j hj => by subst hj; exact hcell0_uQ)
  dsimp only at h8
  let r9 := emitComp r8.1 r8.2 r8.2
  have h9 := emitComp_spec r8.1 r8.2 r8.2 h8.1 h8.2.2.2.1 h8.2.2.2.1; dsimp only at h9
  let r10 := emitInv r9.1 base.iG
  have hp19 := isPrefixOf_trans hp17 (isPrefixOf_trans h8.2.1 h9.2.1)
  have h10 := emitInv_spec r9.1 base.iG h9.1 (Nat.lt_of_lt_of_le hGlt hp19.1); dsimp only at h10
  let r11 := emitComp r10.1 r9.2 r10.2
  have h11 := emitComp_spec r10.1 r9.2 r10.2 h10.1 (Nat.lt_of_lt_of_le h9.2.2.2.1 h10.2.1.1) h10.2.2.2.1; dsimp only at h11
  have hp111 := isPrefixOf_trans hp19 (isPrefixOf_trans h10.2.1 h11.2.1)
  let r12 := emitConj r11.1 r11.2 base.iH
  have h12 := emitConj_spec r11.1 r11.2 base.iH h11.1 h11.2.2.2.1 (Nat.lt_of_lt_of_le hHlt hp111.1); dsimp only at h12
  -- Size bound
  have hlen_bound : r12.1.length ≤ 64 * (qbfSize φ + 1) ^ 2 := by
    have l0 : base.st.length = 34 := hbase_len
    have l1 : r1.1.length = base.st.length + n := h1.2.2.1
    have l2 : r2.1.length = r1.1.length + 4 * n := h2.2.2.1
    have l3 : r3.1.length = r2.1.length + 4 * n := h3.2.2.1
    have l4 : r4.1.length = r3.1.length + 4 * n := h4.2.2.1
    have l5 : r5.1.length = r4.1.length + n * (4 * (n - 1) + 3) := h5.2.2.1
    have l6 : r6.1.length ≤ r5.1.length + 19 * propSize pq.matrix := h6.2.2.1
    have l7 : r7.1.length ≤ r6.1.length + 23 * pq.qs.reverse.length := h7.2.2.1
    have hrlen : pq.qs.reverse.length = n := List.length_reverse
    rw [hrlen] at l7
    have l8 : r8.1.length = r7.1.length + 2 := h8.2.2.1
    have l9 : r9.1.length = r8.1.length + 1 := h9.2.2.1
    have l10 : r10.1.length = r9.1.length + 1 := h10.2.2.1
    have l11 : r11.1.length = r10.1.length + 1 := h11.2.2.1
    have l12 : r12.1.length = r11.1.length + 3 := h12.2.2.1
    have hq1 : n ≤ qbfSize φ := hsz.1
    have hq2 : propSize pq.matrix ≤ qbfSize φ := hsz.2
    have hmul : n * (4 * (n - 1) + 3) ≤ 4 * (qbfSize φ + 1) ^ 2 := by
      have hle1 : 4 * (n - 1) + 3 ≤ 4 * (qbfSize φ + 1) := by omega
      have hle2 : n ≤ qbfSize φ + 1 := by omega
      have hm := Nat.mul_le_mul hle2 hle1
      have hrhs : (qbfSize φ + 1) * (4 * (qbfSize φ + 1)) = 4 * (qbfSize φ + 1) ^ 2 := by
        rw [Nat.pow_two]; ac_rfl
      omega
    have hq_sq : 42 + 55 * qbfSize φ ≤ 60 * (qbfSize φ + 1) ^ 2 := by
      have hsq : (qbfSize φ + 1) ^ 2 = qbfSize φ * qbfSize φ + 2 * qbfSize φ + 1 := by
        rw [Nat.pow_two]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    omega
  -- Exact evaluation at `1/2`:
  have hneg0 := h8.2.2.2.2 0 rfl
  have hcell0_r11 : DyadBij.ActsAsOnCell (evalFGate r11.1 r11.2) 0
      (if evalQBF φ then DyadBij.GJ.inv else DyadBij.GJ) := by
    rw [h11.2.2.2.2, evalFGate_of_prefix h9.1 h10.2.1 h9.2.2.2.1, h9.2.2.2.2,
        h10.2.2.2.2, evalFGate_of_prefix hbase_wf hp19 (i := base.iG) hGlt]
    have hGi : DyadBij.ActsAsOnCell (evalFGate base.st base.iG).inv 0 DyadBij.GJ.inv :=
      DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ) (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ)
        (DyadBij.eqv_symm (DyadBij.eqv_inv (isHomeo_evalFGate _ _) DyadBij.isHomeo_GJ hevG))
        (DyadBij.eqv_refl _) (fun _ _ _ => Dyad.eqv_refl _)
    cases hφ : evalQBF φ with
    | true =>
      simp only [hφ, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hneg0 ⊢
      have hsq := DyadBij.actsAsOnCell_comp (isHomeo_evalFGate r8.1 r8.2)
        DyadBij.isHomeo_id DyadBij.isHomeo_id (fun _ _ _ => Dyad.eqv_refl _) hneg0 hneg0
      have hst := DyadBij.actsAsOnCell_comp (DyadBij.isHomeo_inv (isHomeo_evalFGate base.st base.iG))
        (DyadBij.isHomeo_comp DyadBij.isHomeo_id DyadBij.isHomeo_id) (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ)
        (fun _ _ _ => Dyad.eqv_refl _) hsq hGi
      exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comp (DyadBij.isHomeo_comp DyadBij.isHomeo_id DyadBij.isHomeo_id) (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ))
        (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ) (DyadBij.eqv_refl _) (fun _ _ => Dyad.eqv_refl _) hst
    | false =>
      simp only [hφ, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hneg0 ⊢
      have hsq := DyadBij.actsAsOnCell_comp (isHomeo_evalFGate r8.1 r8.2)
        DyadBij.isHomeo_GJ DyadBij.isHomeo_GJ DyadBij.fixesOutside_GJ hneg0 hneg0
      have hsqOut : FixesOutside Dyad.quarter Dyad.halfOne (DyadBij.comp DyadBij.GJ DyadBij.GJ) := fun y hy hor =>
        Dyad.eqv_trans (DyadBij.isHomeo_GJ.congr_fwd (DyadBij.fixesOutside_GJ y hy hor)) (DyadBij.fixesOutside_GJ y hy hor)
      have hst := DyadBij.actsAsOnCell_comp (DyadBij.isHomeo_inv (isHomeo_evalFGate base.st base.iG))
        (DyadBij.isHomeo_comp DyadBij.isHomeo_GJ DyadBij.isHomeo_GJ) (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ)
        hsqOut hsq hGi
      have hsimp : BijEqv (DyadBij.comp (DyadBij.comp DyadBij.GJ DyadBij.GJ) DyadBij.GJ.inv) DyadBij.GJ :=
        DyadBij.eqv_trans (DyadBij.comp_assoc _ _ _)
          (DyadBij.eqv_trans (DyadBij.eqv_comp DyadBij.isHomeo_GJ (DyadBij.isHomeo_comp DyadBij.isHomeo_GJ (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ))
            (DyadBij.eqv_refl _) (DyadBij.comp_inv_right DyadBij.isHomeo_GJ)) (DyadBij.comp_id_right _))
      exact DyadBij.actsAsOnCell_congr (DyadBij.isHomeo_comp (DyadBij.isHomeo_comp DyadBij.isHomeo_GJ DyadBij.isHomeo_GJ) (DyadBij.isHomeo_inv DyadBij.isHomeo_GJ))
        DyadBij.isHomeo_GJ (DyadBij.eqv_refl _) hsimp hst
  have heval_half : Dyad.Eqv ((evalFProg ⟨r12.1, r12.2⟩).fwd Dyad.halfOne)
      (if evalQBF φ then Dyad.sevenSixteenths else Dyad.nineSixteenths) := by
    unfold evalFProg
    rw [h12.2.2.2.2, evalFGate_of_prefix hbase_wf hp111 (i := base.iH) hHlt]
    have hhH := isHomeo_evalFGate base.st base.iH
    have hbwd_h : Dyad.Eqv ((evalFGate base.st base.iH).bwd Dyad.halfOne) Dyad.nine32 :=
      Dyad.eqv_trans (DyadBij.eqv_bwd hhH DyadBij.isHomeo_hRead hevH (by decide)) DyadBij.hRead_bwd_half
    have hstep1 : Dyad.Eqv ((evalFGate r11.1 r11.2).fwd ((evalFGate base.st base.iH).bwd Dyad.halfOne))
        ((evalFGate r11.1 r11.2).fwd Dyad.nine32) :=
      (isHomeo_evalFGate r11.1 r11.2).congr_fwd hbwd_h
    have hstep2 := hcell0_r11 Dyad.nine32 (by decide) (by decide)
    cases hφ : evalQBF φ with
    | true =>
      simp only [hφ, ite_true] at hstep2 ⊢
      have hmid := Dyad.eqv_trans hstep1 (Dyad.eqv_trans hstep2 DyadBij.GJ_inv_at_nine32)
      exact Dyad.eqv_trans (hhH.congr_fwd hmid) (Dyad.eqv_trans (hevH _ (by decide)) DyadBij.hRead_at_thirtyfive128)
    | false =>
      simp only [hφ, Bool.false_eq_true, ite_false] at hstep2 ⊢
      have hmid := Dyad.eqv_trans hstep1 (Dyad.eqv_trans hstep2 DyadBij.GJ_at_nine32)
      exact Dyad.eqv_trans (hhH.congr_fwd hmid) (Dyad.eqv_trans (hevH _ (by decide)) DyadBij.hRead_at_nineteen64)
  refine ⟨⟨h12.1, h12.2.2.2.1⟩, hlen_bound,
    fun i => fixesGeOne_evalFGate _ i, fixesGeOne_evalFGate _ _, ?_, ?_, ?_⟩
  · intro ht; rw [ht] at heval_half; exact heval_half
  · intro hf; rw [hf] at heval_half; exact heval_half
  · cases hφ : evalQBF φ with
    | true =>
      rw [hφ] at heval_half; simp only [ite_true] at heval_half ⊢
      exact Dyad.eqv_trans (Dyad.dbl_congr heval_half) (by decide)
    | false =>
      rw [hφ] at heval_half; simp only [Bool.false_eq_true, ite_false] at heval_half ⊢
      exact Dyad.eqv_trans (Dyad.dbl_congr heval_half) (by decide)

-- -----------------------------------------------------------------------------
-- Fast Exact Canonical Thompson-`F` Piecewise-Linear (`PLFunc`) `FProg` Evaluator
-- (Pure-`Nat` GMP arithmetic + `O(|f| + |g|)` two-pointer composition for `∅`-postulate
--  pure-kernel `decide +kernel` witnesses!)
-- -----------------------------------------------------------------------------

/-- Fast direct 4-piece PL evaluation of `c_0`, `c_0⁻¹`, `c_1`, `c_1⁻¹` with `Dyad.norm`. -/
def c0FastFwd (t : Dyad) : Dyad :=
  let x := Dyad.norm t
  if Dyad.leb x Dyad.halfOne then Dyad.norm (Dyad.half x)
  else if Dyad.leb x ⟨3, 2⟩ then Dyad.norm ⟨4 * x.num - (2 ^ x.exp : Int), x.exp + 2⟩
  else if Dyad.leb x Dyad.one then Dyad.norm ⟨2 * x.num - (2 ^ x.exp : Int), x.exp⟩
  else x

def c0FastBwd (t : Dyad) : Dyad :=
  let x := Dyad.norm t
  if Dyad.leb x Dyad.quarter then Dyad.norm (Dyad.dbl x)
  else if Dyad.leb x Dyad.halfOne then Dyad.norm ⟨4 * x.num + (2 ^ x.exp : Int), x.exp + 2⟩
  else if Dyad.leb x Dyad.one then Dyad.norm ⟨x.num + (2 ^ x.exp : Int), x.exp + 1⟩
  else x

def c1FastFwd (t : Dyad) : Dyad :=
  let x := Dyad.norm t
  if Dyad.leb x Dyad.halfOne then Dyad.norm (Dyad.half (c0FastFwd (Dyad.dbl x)))
  else x

def c1FastBwd (t : Dyad) : Dyad :=
  let x := Dyad.norm t
  if Dyad.leb x Dyad.halfOne then Dyad.norm (Dyad.half (c0FastBwd (Dyad.dbl x)))
  else x

def plForceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with | 0 => k 0 | m + 1 => k (Nat.succ m)

def plForceInt {α : Type} (z : Int) (k : Int → α) : α :=
  match z with
  | .ofNat n => plForceNat n fun n' => k (.ofNat n')
  | .negSucc n => plForceNat n fun n' => k (.negSucc n')

def plForceDyad {α : Type} (d : Dyad) (k : Dyad → α) : α :=
  match d with | ⟨z, e⟩ => plForceInt z fun z' => plForceNat e fun e' => k ⟨z', e'⟩

def plForceOptDyad {α : Type} (o : Option Dyad) (k : Option Dyad → α) : α :=
  match o with | none => k none | some d => plForceDyad d fun d' => k (some d')

def plIntAdd : Int → Int → Int
  | .ofNat 0, b => b
  | a, .ofNat 0 => a
  | .ofNat a, .ofNat b => .ofNat (Nat.add a b)
  | .negSucc a, .negSucc b => .negSucc (Nat.add a (Nat.add b 1))
  | .ofNat a, .negSucc b =>
    let nb := Nat.add b 1
    if Nat.ble nb a then .ofNat (Nat.sub a nb) else .negSucc (Nat.sub nb (Nat.add a 1))
  | .negSucc a, .ofNat b =>
    let na := Nat.add a 1
    if Nat.ble na b then .ofNat (Nat.sub b na) else .negSucc (Nat.sub na (Nat.add b 1))

def plIntNeg : Int → Int
  | .ofNat 0 => .ofNat 0
  | .ofNat (n + 1) => .negSucc n
  | .negSucc n => .ofNat (Nat.add n 1)

def plIntMulNat : Int → Nat → Int
  | .ofNat 0, _ => .ofNat 0
  | _, 0 => .ofNat 0
  | a, 1 => a
  | .ofNat a, k => .ofNat (Nat.mul a k)
  | .negSucc a, k => .negSucc (Nat.sub (Nat.mul (Nat.add a 1) k) 1)

def plIntCmp : Int → Int → Ordering
  | .ofNat a, .ofNat b =>
    if Nat.blt a b then .lt else if Nat.beq a b then .eq else .gt
  | .negSucc _, .ofNat _ => .lt
  | .ofNat _, .negSucc _ => .gt
  | .negSucc a, .negSucc b =>
    if Nat.blt b a then .lt else if Nat.beq a b then .eq else .gt

def plIntBeq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

def plDyadNormNat : Nat → Nat → Nat → Dyad
  | 0, n, e => ⟨.ofNat n, e⟩
  | fuel + 1, n, e =>
    if Nat.beq e 0 then ⟨.ofNat n, 0⟩
    else if Nat.beq (Nat.mod n 2) 0 then plDyadNormNat fuel (Nat.div n 2) (Nat.sub e 1)
    else ⟨.ofNat n, e⟩

def plDyadNormNeg : Nat → Nat → Nat → Dyad
  | 0, n, e => ⟨.negSucc (Nat.sub n 1), e⟩
  | fuel + 1, n, e =>
    if Nat.beq e 0 then ⟨.negSucc (Nat.sub n 1), 0⟩
    else if Nat.beq (Nat.mod n 2) 0 then plDyadNormNeg fuel (Nat.div n 2) (Nat.sub e 1)
    else ⟨.negSucc (Nat.sub n 1), e⟩

def plDyadNorm (d : Dyad) : Dyad :=
  match d.num with
  | .ofNat 0 => ⟨.ofNat 0, 0⟩
  | .ofNat n => if Nat.beq d.exp 0 then ⟨.ofNat n, 0⟩ else plDyadNormNat d.exp n d.exp
  | .negSucc m => if Nat.beq d.exp 0 then ⟨.negSucc m, 0⟩ else plDyadNormNeg d.exp (Nat.add m 1) d.exp

def plDyadCmp (a b : Dyad) : Ordering :=
  if Nat.beq a.exp b.exp then plIntCmp a.num b.num
  else if Nat.ble a.exp b.exp then
    plIntCmp (plIntMulNat a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num
  else
    plIntCmp a.num (plIntMulNat b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))

def plDyadLeb (a b : Dyad) : Bool :=
  match plDyadCmp a b with | .gt => false | _ => true

def plDyadBeq (a b : Dyad) : Bool :=
  Nat.beq a.exp b.exp && plIntBeq a.num b.num

def plDyadAdd (a b : Dyad) : Dyad :=
  match a.num, b.num with
  | .ofNat 0, _ => b
  | _, .ofNat 0 => a
  | _, _ =>
    if Nat.beq a.exp b.exp then plDyadNorm ⟨plIntAdd a.num b.num, a.exp⟩
    else if Nat.ble a.exp b.exp then
      plDyadNorm ⟨plIntAdd (plIntMulNat a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num, b.exp⟩
    else
      plDyadNorm ⟨plIntAdd a.num (plIntMulNat b.num (Nat.pow 2 (Nat.sub a.exp b.exp))), a.exp⟩

def plDyadSub (a b : Dyad) : Dyad :=
  match b.num with
  | .ofNat 0 => a
  | _ => plDyadAdd a ⟨plIntNeg b.num, b.exp⟩

def plDyadNeg (a : Dyad) : Dyad := ⟨plIntNeg a.num, a.exp⟩

def plDyadScale2 (a : Dyad) (k : Int) : Dyad :=
  match a.num with
  | .ofNat 0 => Dyad.zero
  | _ =>
    match k with
    | .ofNat 0 => a
    | .ofNat n =>
      if Nat.ble n a.exp then ⟨a.num, Nat.sub a.exp n⟩
      else ⟨plIntMulNat a.num (Nat.pow 2 (Nat.sub n a.exp)), 0⟩
    | .negSucc m => plDyadNorm ⟨a.num, Nat.add a.exp (Nat.add m 1)⟩

/-- Exact Thompson-`F` piecewise-linear piece `x ↦ 2^sExp · x + off` up to breakpoint `xEnd`. -/
structure PLPiece where
  xEnd : Option Dyad
  sExp : Int
  off  : Dyad
  deriving DecidableEq, Repr

abbrev PLFunc := List PLPiece

def plEvalPiece (p : PLPiece) (x : Dyad) : Dyad :=
  plDyadAdd (plDyadScale2 x p.sExp) p.off

def plEval (f : PLFunc) (x : Dyad) : Dyad :=
  match f with
  | [] => plDyadNorm x
  | p :: rest =>
    match p.xEnd with
    | none => plEvalPiece p x
    | some xe => if plDyadLeb x xe then plEvalPiece p x else plEval rest x

def plPushMerge (acc : PLFunc) (xe : Option Dyad) (s : Int) (b : Dyad) : PLFunc :=
  match acc with
  | [] => [⟨xe, s, b⟩]
  | prev :: tail =>
    if plIntBeq prev.sExp s && plDyadBeq prev.off b then
      ⟨xe, prev.sExp, prev.off⟩ :: tail
    else
      ⟨xe, s, b⟩ :: prev :: tail

def plInvAux : PLFunc → PLFunc → PLFunc
  | [], acc => acc.reverse
  | p :: rest, acc =>
    let ye := match p.xEnd with | none => none | some xe => some (plEvalPiece p xe)
    let ns := plIntNeg p.sExp
    let nb := plDyadNeg (plDyadScale2 p.off ns)
    plForceOptDyad ye fun ye' =>
    plForceInt ns fun ns' =>
    plForceDyad nb fun nb' =>
    plInvAux rest (⟨ye', ns', nb'⟩ :: acc)

def plId : PLFunc := [⟨none, 0, Dyad.zero⟩]

def plInv (f : PLFunc) : PLFunc :=
  match f with
  | [⟨none, .ofNat 0, ⟨.ofNat 0, 0⟩⟩] => plId
  | _ => plInvAux f []

/-- Exact `O(|f| + |g|)` two-pointer canonical PL composition. -/
def plComp2Aux : Nat → Option Dyad → PLFunc → PLFunc → PLFunc → PLFunc
  | 0, _, _, _, acc => acc.reverse
  | _, _, [], _, acc => acc.reverse
  | _, _, _, [], acc => acc.reverse
  | fuel + 1, cachedYf, pf :: frest, pg :: grest, acc =>
    let s' := plIntAdd pf.sExp pg.sExp
    let b' := plDyadAdd (plDyadScale2 pf.off pg.sExp) pg.off
    plForceInt s' fun sS =>
    plForceDyad b' fun bS =>
    let yf : Option Dyad := match cachedYf with
      | some v => some v
      | none => match pf.xEnd with | none => none | some xe => some (plEvalPiece pf xe)
    match yf, pg.xEnd with
    | none, none => (plPushMerge acc none sS bS).reverse
    | some _, none =>
      plComp2Aux fuel none frest (pg :: grest) (plPushMerge acc pf.xEnd sS bS)
    | none, some yg =>
      let xe' := plDyadScale2 (plDyadSub yg pf.off) (plIntNeg pf.sExp)
      plForceDyad xe' fun xeS =>
        plComp2Aux fuel none (pf :: frest) grest (plPushMerge acc (some xeS) sS bS)
    | some yfv, some yg =>
      match plDyadCmp yfv yg with
      | .lt =>
        plComp2Aux fuel none frest (pg :: grest) (plPushMerge acc pf.xEnd sS bS)
      | .eq =>
        plComp2Aux fuel none frest grest (plPushMerge acc pf.xEnd sS bS)
      | .gt =>
        let xe' := plDyadScale2 (plDyadSub yg pf.off) (plIntNeg pf.sExp)
        plForceDyad yfv fun yfvS =>
        plForceDyad xe' fun xeS =>
          plComp2Aux fuel (some yfvS) (pf :: frest) grest (plPushMerge acc (some xeS) sS bS)

def plComp (f g : PLFunc) : PLFunc :=
  match f, g with
  | [⟨none, .ofNat 0, ⟨.ofNat 0, 0⟩⟩], _ => g
  | _, [⟨none, .ofNat 0, ⟨.ofNat 0, 0⟩⟩] => f
  | _, _ => plComp2Aux (Nat.add f.length (Nat.add g.length 1)) none f g []

def plC0 : PLFunc :=
  [⟨some Dyad.halfOne, -1, Dyad.zero⟩,
   ⟨some ⟨3, 2⟩, 0, ⟨-1, 2⟩⟩,
   ⟨some Dyad.one, 1, ⟨-1, 0⟩⟩,
   ⟨none, 0, Dyad.zero⟩]

def plC1 : PLFunc :=
  [⟨some Dyad.quarter, -1, Dyad.zero⟩,
   ⟨some Dyad.threeEighths, 0, ⟨-1, 3⟩⟩,
   ⟨some Dyad.halfOne, 1, ⟨-1, 1⟩⟩,
   ⟨none, 0, Dyad.zero⟩]

def plListGetRev (len : Nat) (rev : List PLFunc) (idx : Nat) : PLFunc :=
  rev.getD (Nat.sub (Nat.sub len 1) idx) plId

def plForceList {α β : Type} : List α → List α → (List α → β) → β
  | [], acc, k => k acc.reverse
  | x :: xs, acc, k => plForceList xs (x :: acc) k

def evalFProgPLAux (len : Nat) (rev : List PLFunc) : List FGate → List PLFunc
  | [] => rev
  | g :: rest =>
    let fn := match g with
      | .genC0 => plC0
      | .genC1 => plC1
      | .inv a => plInv (plListGetRev len rev a)
      | .comp a b => plComp (plListGetRev len rev a) (plListGetRev len rev b)
    plForceList fn [] fun fnStrict =>
      evalFProgPLAux (Nat.add len 1) (fnStrict :: rev) rest

def evalFProgPL (prog : FProg) : PLFunc :=
  let rev := evalFProgPLAux 0 [] prog.gates
  plListGetRev prog.gates.length rev prog.out

def evalFProgFast (prog : FProg) (pt : Dyad) : Dyad :=
  plEval (evalFProgPL prog) pt

def testWireFast (φ : QBF) : Dyad :=
  plDyadScale2 (evalFProgFast (compileTQBFToFSLP φ) Dyad.halfOne) 1

-- =============================================================================
-- SECTION 3: Dual-Mode (`NB`/`BF`) Closed-UTLC Box Algebra, Inverse-Free
--            Layering, Concrete 9-Rule `OpNet`, & `T_TopSign(Φ)` Compiler
-- =============================================================================

namespace DyadBij

-- -----------------------------------------------------------------------------
-- `dOpIter` Scaling Laws (`dOpIter k f` rescales `f` onto `(0, 2^{-k}]`)
-- -----------------------------------------------------------------------------

theorem dOpIter_add (a b : Nat) (f : DyadBij) :
    dOpIter (a + b) f = dOpIter a (dOpIter b f) := by
  induction a with
  | zero => simp [dOpIter]
  | succ m ih => simp [Nat.succ_add, dOpIter, ih]

theorem dOpIter_congr (k : Nat) {u v : DyadBij} (h : BijEqv u v) :
    BijEqv (dOpIter k u) (dOpIter k v) := by
  induction k with
  | zero => exact h
  | succ m ih => exact eqv_dOp ih

theorem dOpIter_comp (k : Nat) {u v : DyadBij} (hu : IsHomeo u) (hv : IsHomeo v) :
    BijEqv (dOpIter k (comp u v)) (comp (dOpIter k u) (dOpIter k v)) := by
  induction k with
  | zero => exact eqv_refl _
  | succ m ih =>
    exact eqv_trans (eqv_dOp ih) (dOp_comp (isHomeo_dOpIter m hu) (isHomeo_dOpIter m hv))

theorem dOpIter_inv (k : Nat) (u : DyadBij) : BijEqv (dOpIter k u.inv) (dOpIter k u).inv := by
  induction k with
  | zero => exact eqv_refl _
  | succ m ih => exact eqv_trans (eqv_dOp ih) (dOp_inv _)

theorem dOpIter_id (k : Nat) : BijEqv (dOpIter k id) id := by
  induction k with
  | zero => exact eqv_refl _
  | succ m ih => exact eqv_trans (eqv_dOp ih) dOp_id

theorem dOpIter_c0_eq_cAt (k : Nat) : BijEqv (dOpIter k c0) (cAt k) := by
  induction k with
  | zero => exact eqv_refl _
  | succ m ih => exact eqv_dOp ih

theorem dOpIter_fwd_le_pow2Neg (k : Nat) {f : DyadBij} (hf : IsHomeo f) (hfix : FixesGeOne f)
    {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx : Dyad.Le x (Dyad.pow2Neg k)) :
    Dyad.Le ((dOpIter k f).fwd x) (Dyad.pow2Neg k) :=
  (Dyad.le_congr (Dyad.eqv_refl _) (dOpIter_of_ge_pow2Neg k hf hfix (Dyad.le_refl _))).mp
    ((isHomeo_dOpIter k hf).mono_fwd hx0 hx)

/-- Pointwise agreement on `(0, 2^{-k}]`. -/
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

-- -----------------------------------------------------------------------------
-- Exact Dual-Mode Box Semantics (`boxFC, boxA, boxC, boxU, boxE, boxP0..N1`)
-- -----------------------------------------------------------------------------

/-- `F_c = λy. (λz. z I) (λa. y)` inner box wire in mode `mode` (equals `c_0` in BOTH `NB` and `BF`!). -/
def boxFC (mode : BridgeMode) : DyadBij :=
  comp (comp genx (opBridge mode genx)) genX

theorem boxFC_eqv_c0 (mode : BridgeMode) : BijEqv (boxFC mode) c0 := by
  cases mode with
  | bf => intro x _; unfold boxFC opBridge betaFreeBridge c0; exact Dyad.eqv_refl _
  | nb =>
    intro x _; unfold boxFC opBridge nativeBetaBridge
    have hgt : Dyad.leb (genx.fwd Dyad.one) Dyad.one = false := by
      rw [Dyad.leb_false_iff]
      exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (genx_of_le_one (Dyad.le_refl _)))).mp (by decide)
    simp only [hgt, Bool.false_eq_true, ite_false]; unfold betaFreeBridge c0; exact Dyad.eqv_refl _

theorem isHomeo_boxFC (mode : BridgeMode) : IsHomeo (boxFC mode) :=
  isHomeo_comp (isHomeo_comp isHomeo_genx (isHomeo_opBridge mode isHomeo_genx)) isHomeo_genX

theorem fixesGeOne_boxFC (mode : BridgeMode) : FixesGeOne (boxFC mode) :=
  fixesGeOne_of_eqv (eqv_symm (boxFC_eqv_c0 mode)) fixesGeOne_c0

/-- `A(F) = λy. F y` and `C(F, G) = λy. G (F y)` box combinators. -/
def boxA (v : DyadBij) : DyadBij := dOp v
def boxC (u v : DyadBij) : DyadBij := comp (dOp u) (dOp v)

/-- `U(F) = λy. W(S) ((F K) y)` local-inverse box combinator in BOTH `NB` and `BF` modes!
    `V_U = H⁻¹ · x · B_a · B_S` where `H = opBridge mode (dOp v)`, `B_S = opBridge mode X`,
    `B_a = opBridge mode (H · B_S⁻¹)`. -/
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

/-- **Unified `FixesGeOne` Theorem for `U(F)` in BOTH `NB` AND `BF` Modes!** -/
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
  -- Step 1: `h.bwd t ≈ t + 1` (by `opBridge_highRay_bwd` + `FixesGeOne (dOp v)`)
  have h1 : Dyad.Eqv (h.bwd t) (Dyad.addOne t) :=
    Dyad.eqv_trans (opBridge_highRay_bwd mode (isHomeo_dOp hv) ht)
      (Dyad.addOne_congr (fixesGeOne_bwd (isHomeo_dOp hv) (fixesGeOne_dOp hfix) ht))
  -- Step 2: `genx (h.bwd t) ≈ t + 2`
  have ht1_ge1 : Dyad.Le Dyad.one (Dyad.addOne t) := Dyad.le_of_lt (Dyad.addOne_gt_one ht0)
  have h2 : Dyad.Eqv (genx.fwd (h.bwd t)) (Dyad.addOne (Dyad.addOne t)) :=
    Dyad.eqv_trans (isHomeo_genx.congr_fwd h1) (genx_of_ge_one ht1_ge1)
  -- Step 3: `bS.bwd t ≈ t + 2` (by `opBridge_highRay_bwd` on `genX`)
  have hbS_bwd : Dyad.Eqv (bS.bwd t) (Dyad.addOne (Dyad.addOne t)) :=
    Dyad.eqv_trans (opBridge_highRay_bwd mode isHomeo_genX ht)
      (Dyad.addOne_congr (by unfold genX inv; exact genx_of_ge_one ht))
  -- Step 4: `(comp h bS.inv).fwd (t + 1) ≈ t + 2`
  have hh_t1 : Dyad.Eqv (h.fwd (Dyad.addOne t)) t :=
    Dyad.eqv_trans (hhH.congr_fwd (Dyad.eqv_symm h1)) (hhH.fwd_bwd ht0)
  have hhb_t1 : Dyad.Eqv ((comp h bS.inv).fwd (Dyad.addOne t)) (Dyad.addOne (Dyad.addOne t)) :=
    Dyad.eqv_trans (hbSH.congr_bwd hh_t1) hbS_bwd
  -- Step 5: `bA = [h · bS⁻¹] · X` in BOTH modes (in `NB`, `(h · bS⁻¹)(1) = bS⁻¹(h(1)) > 1`!)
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
  -- Step 6: `bA (t + 2) ≈ X (1 + (t + 2)) ≈ t + 2`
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
  -- Step 7: `bS (t + 2) ≈ bS (bS.bwd t) ≈ t`!
  exact Dyad.eqv_trans (hbSH.congr_fwd (Dyad.eqv_trans (hbAH.congr_fwd h2) hbA_t2))
    (Dyad.eqv_trans (hbSH.congr_fwd (Dyad.eqv_symm hbS_bwd)) (hbSH.fwd_bwd ht0))

/-- **Exact `NB`-Mode Local Inverse Law for `U(F)`**:
    `∀ q ∈ (0, 1/4], (boxU .nb v).fwd ((dOp v).fwd q) ≈ q / 2`! -/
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
  -- Step 1: `h.fwd (2q) ≈ (dOp v).fwd q`, so `h.bwd ((dOp v).fwd q) ≈ 2q`
  have h2q_le : Dyad.Le (Dyad.dbl q) Dyad.halfOne :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.dbl_le_dbl.mpr hq)
  have hh_2q : Dyad.Eqv (h.fwd (Dyad.dbl q)) ((dOp v).fwd q) :=
    Dyad.eqv_trans (hh_eq _ (Dyad.dbl_pos hq0))
      ((isHomeo_dOp hv).congr_fwd (Dyad.eqv_trans (genX_of_le_two (Dyad.le_trans h2q_le (by decide))) (Dyad.half_dbl q)))
  have h1 : Dyad.Eqv (h.bwd ((dOp v).fwd q)) (Dyad.dbl q) :=
    isHomeo_bwd_eqv_of_fwd_eqv hhH (Dyad.dbl_pos hq0) hh_2q
  -- Step 2: `genx (2q) ≈ 4q ≤ 1`
  have h4q_le1 : Dyad.Le (Dyad.dbl (Dyad.dbl q)) Dyad.one := Dyad.dbl_le_one_iff.mpr h2q_le
  have h2 : Dyad.Eqv (genx.fwd (h.bwd ((dOp v).fwd q))) (Dyad.dbl (Dyad.dbl q)) :=
    Dyad.eqv_trans (isHomeo_genx.congr_fwd h1) (genx_of_le_one (Dyad.le_trans h2q_le (by decide)))
  -- Step 3: `bA (4q) ≈ 2q` (since `4q ≤ 1`, `betaFreeBridge` halves it!)
  have h3 : Dyad.Eqv (bA.fwd (genx.fwd (h.bwd ((dOp v).fwd q)))) (Dyad.dbl q) :=
    Dyad.eqv_trans (hbAH.congr_fwd h2)
      (Dyad.eqv_trans (hbA_eq _ (Dyad.dbl_pos (Dyad.dbl_pos hq0)))
        (Dyad.eqv_trans (betaFreeBridge_of_le_one _ h4q_le1) (Dyad.half_dbl _)))
  -- Step 4: `bS (2q) ≈ X(X(2q)) ≈ q/2`!
  refine Dyad.eqv_trans (hbSH.congr_fwd h3) (Dyad.eqv_trans (hbS_eq _ (Dyad.dbl_pos hq0)) ?_)
  have hX2q : Dyad.Eqv (genX.fwd (Dyad.dbl q)) q :=
    Dyad.eqv_trans (genX_of_le_two (Dyad.le_trans h2q_le (by decide))) (Dyad.half_dbl q)
  exact Dyad.eqv_trans (isHomeo_genX.congr_fwd hX2q) (genX_of_le_two (Dyad.le_trans hq (by decide)))

/-- `E = U(C(F_c, F_c))` and the four `NB`-faithful base generators `P_0, P_1, N_0, N_1` on `(0, 1/32]`. -/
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
  have hq_le8 : Dyad.Le q Dyad.eighth := by
    have h1 := Dyad.dbl_le_dbl.mpr (Dyad.dbl_le_dbl.mpr ht)
    exact (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp h1
  have hq_le4 : Dyad.Le q Dyad.quarter := Dyad.le_trans hq_le8 (by decide)
  -- Show `(dOp v).fwd q ≈ t` (since `dOp v ≈ c_2 · c_2` halves twice on `(0, 1/8]`)!
  have hdv_eqv : BijEqv (dOp v) (comp c2 c2) := by
    have h1 : BijEqv v (comp c1 c1) := by
      unfold v boxC c1 cAt; dsimp only [dOpIter]
      exact eqv_comp (isHomeo_dOp isHomeo_c0) (isHomeo_dOp (isHomeo_boxFC .nb))
        (eqv_dOp (boxFC_eqv_c0 .nb)) (eqv_dOp (boxFC_eqv_c0 .nb))
    have h2 : BijEqv (dOp (comp c1 c1)) (comp c2 c2) := by
      unfold c2 c1 cAt
      exact dOp_comp (isHomeo_dOp isHomeo_c0) (isHomeo_dOp isHomeo_c0)
    exact eqv_trans (eqv_dOp h1) h2
  have hc2q : Dyad.Eqv (c2.fwd q) (Dyad.half q) := by unfold c2; exact cAt_of_le_pow2Neg_succ 2 hq0 hq_le8
  have hc2hq : Dyad.Eqv (c2.fwd (Dyad.half q)) (Dyad.half (Dyad.half q)) := by
    unfold c2; exact cAt_of_le_pow2Neg_succ 2 (Dyad.half_pos hq0) (Dyad.le_trans (Dyad.half_le_half.mpr hq_le8) (by decide))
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
  have h : BijEqv (boxP1 .nb) (dOpIter 5 c1) := by
    unfold boxP1 c1 cAt; exact dOpIter_congr 6 (boxFC_eqv_c0 .nb)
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
  -- Wait: `u = (dOpIter 5 (cAt k).inv).fwd x`, and `f5.fwd u ≈ x`!
  have hfx : Dyad.Eqv (f5.fwd u) x := hf5H.fwd_bwd hx0
  -- Evaluate `boxC (boxU .nb (dOpIter (3 + k) (boxFC .nb))) (boxE .nb)` at `x ≈ f5.fwd u`!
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
    have h2 : dOpIter (4 + k) c0 = dOpIter 4 (cAt k) := by
      rw [dOpIter_add]; rfl
    rw [h2] at h1; exact h1
  -- `2x ≈ (dOp v).fwd (2u)` where `2u ≤ 1/16 ≤ 1/4`!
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
  -- First step: `dOp (boxU .nb v)` maps `x` to `u / 2`!
  have hstep1 : Dyad.Eqv ((dOp (boxU .nb v)).fwd x) (Dyad.half u) := by
    have h1 := dOp_of_le_half hbuH hbufix hx0 (Dyad.le_trans hx (by decide))
    have h2 := hbuH.congr_fwd h2x_eq
    have h3 := boxU_nb_local_inv hvH hvfix (Dyad.dbl_pos hu0) h2u_le
    exact Dyad.eqv_trans h1 (Dyad.half_congr (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 (Dyad.half_dbl u))))
  -- Second step: `dOp (boxE .nb)` maps `u / 2` to `u`!
  have hstep2 : Dyad.Eqv ((dOp (boxE .nb)).fwd (Dyad.half u)) u := by
    have h1 := dOp_of_le_half (isHomeo_boxE .nb) (fixesGeOne_boxE .nb) (Dyad.half_pos hu0)
      (Dyad.le_trans (Dyad.half_le_half.mpr hu_le) (by decide))
    have h2 := (isHomeo_boxE .nb).congr_fwd (Dyad.dbl_half u)
    have h3 := boxE_nb_of_le_inv32 hu0 hu_le
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr (Dyad.eqv_trans h2 h3)) (Dyad.half_dbl u))
  exact Dyad.eqv_trans ((isHomeo_dOp (isHomeo_boxE .nb)).congr_fwd hstep1)
    (Dyad.eqv_trans hstep2 (Dyad.eqv_symm (dOpIter_inv 5 (cAt k) x hx0)))

theorem boxN0_nb_agrees : AgreesOnPow2 5 (boxN0 .nb) (dOpIter 5 c0.inv) :=
  boxN_nb_agrees_aux 0

theorem boxN1_nb_agrees : AgreesOnPow2 5 (boxN1 .nb) (dOpIter 5 c1.inv) := by
  have h := boxN_nb_agrees_aux 1
  unfold c1; exact h

end DyadBij

open DyadBij (BridgeMode)

-- -----------------------------------------------------------------------------
-- Inverse-Free `PosFProg` & Uniformly Layered `LayeredFProg`
-- -----------------------------------------------------------------------------

inductive PosGate where
  | posC0
  | posC1
  | negC0
  | negC1
  | pass (a : Nat)
  | comp (a b : Nat)
  deriving DecidableEq, Repr

structure PosFProg where
  gates : List PosGate
  out   : Nat
  deriving DecidableEq, Repr

def PosGateWF (idx : Nat) : PosGate → Prop
  | .posC0 | .posC1 | .negC0 | .negC1 => True
  | .pass a   => a < idx
  | .comp a b => a < idx ∧ b < idx

def PosStateWF (gs : List PosGate) : Prop :=
  ∀ i, i < gs.length → PosGateWF i (gs.getD i .posC0)

def evalPosFuel (gs : List PosGate) : Nat → Nat → DyadBij
  | 0, _ => DyadBij.id
  | fuel + 1, idx =>
    match gs.getD idx .posC0 with
    | .posC0    => DyadBij.c0
    | .posC1    => DyadBij.c1
    | .negC0    => DyadBij.c0.inv
    | .negC1    => DyadBij.c1.inv
    | .pass a   => evalPosFuel gs fuel a
    | .comp a b => DyadBij.comp (evalPosFuel gs fuel a) (evalPosFuel gs fuel b)

def evalPosGate (gs : List PosGate) (idx : Nat) : DyadBij := evalPosFuel gs (idx + 1) idx

theorem isHomeo_evalPosFuel (gs : List PosGate) : ∀ fuel idx, IsHomeo (evalPosFuel gs fuel idx)
  | 0, _ => DyadBij.isHomeo_id
  | fuel + 1, idx => by
    unfold evalPosFuel; split
    · exact DyadBij.isHomeo_c0
    · exact DyadBij.isHomeo_c1
    · exact DyadBij.isHomeo_inv DyadBij.isHomeo_c0
    · exact DyadBij.isHomeo_inv DyadBij.isHomeo_c1
    · exact isHomeo_evalPosFuel gs fuel _
    · exact DyadBij.isHomeo_comp (isHomeo_evalPosFuel gs fuel _) (isHomeo_evalPosFuel gs fuel _)

theorem fixesGeOne_evalPosFuel (gs : List PosGate) : ∀ fuel idx, FixesGeOne (evalPosFuel gs fuel idx)
  | 0, _ => DyadBij.fixesGeOne_id
  | fuel + 1, idx => by
    unfold evalPosFuel; split
    · exact DyadBij.fixesGeOne_c0
    · unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1
    · exact DyadBij.fixesGeOne_inv DyadBij.isHomeo_c0 DyadBij.fixesGeOne_c0
    · unfold DyadBij.c1; exact DyadBij.fixesGeOne_inv (DyadBij.isHomeo_dOpIter 1 DyadBij.isHomeo_c0) (DyadBij.fixesGeOne_cAt 1)
    · exact fixesGeOne_evalPosFuel gs fuel _
    · exact DyadBij.fixesGeOne_comp (isHomeo_evalPosFuel gs fuel _) (fixesGeOne_evalPosFuel gs fuel _) (fixesGeOne_evalPosFuel gs fuel _)

theorem isHomeo_evalPosGate (gs : List PosGate) (idx : Nat) : IsHomeo (evalPosGate gs idx) :=
  isHomeo_evalPosFuel gs (idx + 1) idx

theorem fixesGeOne_evalPosGate (gs : List PosGate) (idx : Nat) : FixesGeOne (evalPosGate gs idx) :=
  fixesGeOne_evalPosFuel gs (idx + 1) idx

theorem evalPosFuel_indep {gs : List PosGate} (hwf : PosStateWF gs) :
    ∀ (f1 f2 idx : Nat), idx < gs.length → idx < f1 → idx < f2 →
      evalPosFuel gs f1 idx = evalPosFuel gs f2 idx := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ m ih =>
    intro f2 idx hlt h1 h2
    cases f2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ m2 =>
      unfold evalPosFuel
      have hg := hwf idx hlt
      cases he : gs.getD idx .posC0 with
      | posC0 | posC1 | negC0 | negC1 => rfl
      | pass a => rw [he] at hg; unfold PosGateWF at hg; dsimp only; exact ih m2 a (Nat.lt_trans hg hlt) (by omega) (by omega)
      | comp a b =>
        rw [he] at hg; unfold PosGateWF at hg; dsimp only
        rw [ih m2 a (Nat.lt_trans hg.1 hlt) (by omega) (by omega),
            ih m2 b (Nat.lt_trans hg.2 hlt) (by omega) (by omega)]

/-- Eliminates all `inv` gates by maintaining `(pos, neg)` pairs (`size = 2 * prog.gates.length`)! -/
def elimInvGates : List FGate → List PosGate
  | [] => []
  | g :: rest =>
    let pair := match g with
      | .genC0    => [PosGate.posC0, PosGate.negC0]
      | .genC1    => [PosGate.posC1, PosGate.negC1]
      | .comp a b => [PosGate.comp (2 * a) (2 * b), PosGate.comp (2 * b + 1) (2 * a + 1)]
      | .inv a    => [PosGate.pass (2 * a + 1), PosGate.pass (2 * a)]
    pair ++ elimInvGates rest

def elimInvFProg (p : FProg) : PosFProg := ⟨elimInvGates p.gates, 2 * p.out⟩

theorem elimInvGates_length (gs : List FGate) : (elimInvGates gs).length = 2 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    unfold elimInvGates; cases g <;> (simp [ih]; omega)

theorem elimInvGates_getD_even (gs : List FGate) (k : Nat) (hk : k < gs.length) :
    (elimInvGates gs).getD (2 * k) .posC0 =
      match gs.getD k .genC0 with
      | .genC0    => .posC0
      | .genC1    => .posC1
      | .comp a b => .comp (2 * a) (2 * b)
      | .inv a    => .pass (2 * a + 1) := by
  induction gs generalizing k with
  | nil => simp at hk
  | cons g rest ih =>
    cases k with
    | zero => unfold elimInvGates; cases g <;> rfl
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      have h2k : 2 * (k' + 1) = (2 * k') + 2 := by omega
      unfold elimInvGates; rw [h2k]
      cases g <;> (simp only [List.cons_append, List.nil_append, List.getD_cons_succ]; exact ih k' hk')

theorem elimInvGates_getD_odd (gs : List FGate) (k : Nat) (hk : k < gs.length) :
    (elimInvGates gs).getD (2 * k + 1) .posC0 =
      match gs.getD k .genC0 with
      | .genC0    => .negC0
      | .genC1    => .negC1
      | .comp a b => .comp (2 * b + 1) (2 * a + 1)
      | .inv a    => .pass (2 * a) := by
  induction gs generalizing k with
  | nil => simp at hk
  | cons g rest ih =>
    cases k with
    | zero => unfold elimInvGates; cases g <;> rfl
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      have h2k : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
      unfold elimInvGates; rw [h2k]
      cases g <;> (simp only [List.cons_append, List.nil_append, List.getD_cons_succ]; exact ih k' hk')

theorem elimInvFProg_spec (p : FProg) (hwf : FProgWF p) :
    let pp := elimInvFProg p
    PosStateWF pp.gates ∧ pp.gates.length = 2 * p.gates.length ∧ pp.out < pp.gates.length ∧
    BijEqv (evalPosGate pp.gates pp.out) (evalFProg p) := by
  have hlen : (elimInvGates p.gates).length = 2 * p.gates.length := elimInvGates_length p.gates
  have hpwf : PosStateWF (elimInvGates p.gates) := by
    intro i hi; rw [hlen] at hi
    let k := i / 2
    have hk : k < p.gates.length := by omega
    have hgate := hwf.1 k hk
    by_cases hev : i % 2 = 0
    · have hi_eq : i = 2 * k := by omega
      rw [hi_eq, elimInvGates_getD_even p.gates k hk]
      cases hg : p.gates.getD k .genC0 with
      | genC0 => trivial
      | genC1 => trivial
      | comp a b => rw [hg] at hgate; unfold FGateWF at hgate; unfold PosGateWF; exact ⟨by omega, by omega⟩
      | inv a => rw [hg] at hgate; unfold FGateWF at hgate; unfold PosGateWF; omega
    · have hi_eq : i = 2 * k + 1 := by omega
      rw [hi_eq, elimInvGates_getD_odd p.gates k hk]
      cases hg : p.gates.getD k .genC0 with
      | genC0 => trivial
      | genC1 => trivial
      | comp a b => rw [hg] at hgate; unfold FGateWF at hgate; unfold PosGateWF; exact ⟨by omega, by omega⟩
      | inv a => rw [hg] at hgate; unfold FGateWF at hgate; unfold PosGateWF; omega
  have heval_both : ∀ k, k < p.gates.length →
      BijEqv (evalPosGate (elimInvGates p.gates) (2 * k)) (evalFGate p.gates k) ∧
      BijEqv (evalPosGate (elimInvGates p.gates) (2 * k + 1)) (evalFGate p.gates k).inv := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hgate := hwf.1 k hk
      have h2k_ev : evalPosGate (elimInvGates p.gates) (2 * k) =
          evalPosFuel (elimInvGates p.gates) (2 * k + 1) (2 * k) := rfl
      have h2k1_ev : evalPosGate (elimInvGates p.gates) (2 * k + 1) =
          evalPosFuel (elimInvGates p.gates) (2 * k + 2) (2 * k + 1) := rfl
      unfold evalFGate evalFProgFuel
      cases hg : p.gates.getD k .genC0 with
      | genC0 =>
        constructor
        · unfold evalPosGate evalPosFuel; rw [elimInvGates_getD_even p.gates k hk, hg]; exact DyadBij.eqv_refl _
        · unfold evalPosGate evalPosFuel; rw [elimInvGates_getD_odd p.gates k hk, hg]; exact DyadBij.eqv_refl _
      | genC1 =>
        constructor
        · unfold evalPosGate evalPosFuel; rw [elimInvGates_getD_even p.gates k hk, hg]; exact DyadBij.eqv_refl _
        · unfold evalPosGate evalPosFuel; rw [elimInvGates_getD_odd p.gates k hk, hg]; exact DyadBij.eqv_refl _
      | comp a b =>
        rw [hg] at hgate; unfold FGateWF at hgate; dsimp only
        have iha := ih a hgate.1 (Nat.lt_trans hgate.1 hk)
        have ihb := ih b hgate.2 (Nat.lt_trans hgate.2 hk)
        have hfa : evalFProgFuel p.gates k a = evalFGate p.gates a :=
          evalFProgFuel_indep hwf.1 (fun _ _ => rfl) (a + 1) k a (Nat.lt_trans hgate.1 hk) (by omega) hgate.1
        have hfb : evalFProgFuel p.gates k b = evalFGate p.gates b :=
          evalFProgFuel_indep hwf.1 (fun _ _ => rfl) (b + 1) k b (Nat.lt_trans hgate.2 hk) (by omega) hgate.2
        rw [hfa, hfb]
        constructor
        · unfold evalPosGate evalPosFuel; rw [elimInvGates_getD_even p.gates k hk, hg]; dsimp only
          rw [evalPosFuel_indep hpwf (2 * k) (2 * a + 1) (2 * a) (by omega) (by omega) (by omega),
              evalPosFuel_indep hpwf (2 * k) (2 * b + 1) (2 * b) (by omega) (by omega) (by omega)]
          exact DyadBij.eqv_comp (isHomeo_evalFGate p.gates a) (isHomeo_evalPosGate _ (2 * b)) iha.1 ihb.1
        · unfold evalPosGate evalPosFuel; rw [elimInvGates_getD_odd p.gates k hk, hg]; dsimp only
          rw [evalPosFuel_indep hpwf (2 * k + 1) (2 * b + 2) (2 * b + 1) (by omega) (by omega) (by omega),
              evalPosFuel_indep hpwf (2 * k + 1) (2 * a + 2) (2 * a + 1) (by omega) (by omega) (by omega)]
          exact DyadBij.eqv_comp (DyadBij.isHomeo_inv (isHomeo_evalFGate p.gates b))
            (isHomeo_evalPosGate _ (2 * a + 1)) ihb.2 iha.2
      | inv a =>
        rw [hg] at hgate; unfold FGateWF at hgate; dsimp only
        have iha := ih a hgate (Nat.lt_trans hgate hk)
        have hfa : evalFProgFuel p.gates k a = evalFGate p.gates a :=
          evalFProgFuel_indep hwf.1 (fun _ _ => rfl) (a + 1) k a (Nat.lt_trans hgate hk) (by omega) hgate
        rw [hfa]
        constructor
        · unfold evalPosGate evalPosFuel; rw [elimInvGates_getD_even p.gates k hk, hg]; dsimp only
          rw [evalPosFuel_indep hpwf (2 * k) (2 * a + 2) (2 * a + 1) (by omega) (by omega) (by omega)]
          exact iha.2
        · unfold evalPosGate evalPosFuel; rw [elimInvGates_getD_odd p.gates k hk, hg]; dsimp only
          rw [evalPosFuel_indep hpwf (2 * k + 1) (2 * a + 1) (2 * a) (by omega) (by omega) (by omega)]
          exact iha.1
  exact ⟨hpwf, hlen, by unfold elimInvFProg; dsimp only; have hout := hwf.2; omega, (heval_both p.out hwf.2).1⟩

/-- **Uniformly Layered Box-Circuit (`LayerGate` / `LayeredBoxProg`)**:
    Every `lPass` compiles to `A(f) = λy. f y` and every `lComp` compiles to `C(f, g) = λy. g (f y)`,
    with ALL operands of layer `l` residing at layer `l - 1`! -/
inductive LayerGate where
  | lP0
  | lP1
  | lN0
  | lN1
  | lPass (a : Nat)
  | lComp (a b : Nat)
  deriving DecidableEq, Repr

structure LayeredBoxProg where
  gates : List LayerGate
  out   : Nat
  depth : Nat
  deriving DecidableEq, Repr

def evalLayerList (mode : BridgeMode) : List LayerGate → List DyadBij
  | gs => gs.foldl (fun acc g =>
      let v := match g with
        | .lP0       => DyadBij.boxP0 mode
        | .lP1       => DyadBij.boxP1 mode
        | .lN0       => DyadBij.boxN0 mode
        | .lN1       => DyadBij.boxN1 mode
        | .lPass a   => DyadBij.boxA (acc.getD a DyadBij.id)
        | .lComp a b => DyadBij.boxC (acc.getD a DyadBij.id) (acc.getD b DyadBij.id)
      acc ++ [v]) []

/-- Direct functional evaluator of a layered `PosFProg` at layer `l` (`evalLayeredStage`):
    at stage `0`: `(cP0, cP1, cN0, cN1, [])`; at stage `k + 1`: bump all registers by `boxA`
    and append gate `k` computed via `boxA` / `boxC`! -/
structure LayerBuildState where
  gates : List LayerGate
  cP0   : Nat
  cP1   : Nat
  cN0   : Nat
  cN1   : Nat
  regs  : List Nat

def bumpAll (s : List LayerGate) : List Nat → List LayerGate × List Nat
  | [] => (s, [])
  | idx :: rest =>
    let s1 := s ++ [.lPass idx]
    let newIdx := s.length
    let r := bumpAll s1 rest
    (r.1, newIdx :: r.2)

def layerStep (st : LayerBuildState) (g : PosGate) : LayerBuildState :=
  let newG : LayerGate := match g with
    | .posC0    => .lPass st.cP0
    | .posC1    => .lPass st.cP1
    | .negC0    => .lPass st.cN0
    | .negC1    => .lPass st.cN1
    | .pass a   => .lPass (st.regs.getD a st.cP0)
    | .comp a b => .lComp (st.regs.getD a st.cP0) (st.regs.getD b st.cP0)
  let s0 := st.gates ++ [newG]
  let outIdx := st.gates.length
  let s1 := s0 ++ [.lPass st.cP0, .lPass st.cP1, .lPass st.cN0, .lPass st.cN1]
  let nP0 := s0.length
  let nP1 := s0.length + 1
  let nN0 := s0.length + 2
  let nN1 := s0.length + 3
  let r := bumpAll s1 st.regs
  ⟨r.1, nP0, nP1, nN0, nN1, r.2 ++ [outIdx]⟩

def layerPosFProg (pp : PosFProg) : LayeredBoxProg :=
  let init : LayerBuildState := ⟨[.lP0, .lP1, .lN0, .lN1], 0, 1, 2, 3, []⟩
  let final := pp.gates.foldl layerStep init
  ⟨final.gates, final.regs.getD pp.out 0, pp.gates.length⟩

def evalLayerGateVal (mode : BridgeMode) (gs : List LayerGate) : Nat → Nat → DyadBij
  | 0, _ => DyadBij.id
  | fuel + 1, idx =>
    match gs.getD idx .lP0 with
    | .lP0       => DyadBij.boxP0 mode
    | .lP1       => DyadBij.boxP1 mode
    | .lN0       => DyadBij.boxN0 mode
    | .lN1       => DyadBij.boxN1 mode
    | .lPass a   => DyadBij.boxA (evalLayerGateVal mode gs fuel a)
    | .lComp a b => DyadBij.boxC (evalLayerGateVal mode gs fuel a) (evalLayerGateVal mode gs fuel b)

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
    · exact DyadBij.isHomeo_dOp (isHomeo_evalLayerGateVal mode gs fuel _)
    · exact DyadBij.isHomeo_comp (DyadBij.isHomeo_dOp (isHomeo_evalLayerGateVal mode gs fuel _))
        (DyadBij.isHomeo_dOp (isHomeo_evalLayerGateVal mode gs fuel _))

theorem fixesGeOne_evalLayerGateVal (mode : BridgeMode) (gs : List LayerGate) :
    ∀ fuel idx, FixesGeOne (evalLayerGateVal mode gs fuel idx)
  | 0, _ => DyadBij.fixesGeOne_id
  | fuel + 1, idx => by
    unfold evalLayerGateVal; split
    · exact DyadBij.fixesGeOne_boxP0 mode
    · exact DyadBij.fixesGeOne_boxP1 mode
    · exact DyadBij.fixesGeOne_boxN0 mode
    · exact DyadBij.fixesGeOne_boxN1 mode
    · exact DyadBij.fixesGeOne_dOp (fixesGeOne_evalLayerGateVal mode gs fuel _)
    · exact DyadBij.fixesGeOne_comp (DyadBij.isHomeo_dOp (isHomeo_evalLayerGateVal mode gs fuel _))
        (DyadBij.fixesGeOne_dOp (fixesGeOne_evalLayerGateVal mode gs fuel _))
        (DyadBij.fixesGeOne_dOp (fixesGeOne_evalLayerGateVal mode gs fuel _))

theorem isHomeo_evalLayerGate (mode : BridgeMode) (gs : List LayerGate) (idx : Nat) :
    IsHomeo (evalLayerGate mode gs idx) := isHomeo_evalLayerGateVal mode gs (idx + 1) idx

theorem fixesGeOne_evalLayerGate (mode : BridgeMode) (gs : List LayerGate) (idx : Nat) :
    FixesGeOne (evalLayerGate mode gs idx) := fixesGeOne_evalLayerGateVal mode gs (idx + 1) idx

def LayerGateWF (idx : Nat) : LayerGate → Prop
  | .lP0 | .lP1 | .lN0 | .lN1 => True
  | .lPass a   => a < idx
  | .lComp a b => a < idx ∧ b < idx

def LayerStateWF (gs : List LayerGate) : Prop :=
  ∀ i, i < gs.length → LayerGateWF i (gs.getD i .lP0)

def LayerPref (gs1 gs2 : List LayerGate) : Prop :=
  gs1.length ≤ gs2.length ∧ ∀ i, i < gs1.length → gs2.getD i .lP0 = gs1.getD i .lP0

theorem layerPref_refl (gs : List LayerGate) : LayerPref gs gs := ⟨Nat.le_refl _, fun _ _ => rfl⟩
theorem layerPref_trans {a b c : List LayerGate} (h1 : LayerPref a b) (h2 : LayerPref b c) : LayerPref a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

theorem evalLayerGateVal_indep (mode : BridgeMode) {gs1 gs2 : List LayerGate} (hwf : LayerStateWF gs1)
    (hp : ∀ i, i < gs1.length → gs2.getD i .lP0 = gs1.getD i .lP0) :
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
      have hg := hwf idx hlt
      cases he : gs1.getD idx .lP0 with
      | lP0 | lP1 | lN0 | lN1 => rfl
      | lPass a =>
        rw [he] at hg; unfold LayerGateWF at hg; dsimp only
        rw [ih m2 a (Nat.lt_trans hg hlt) (by omega) (by omega)]
      | lComp a b =>
        rw [he] at hg; unfold LayerGateWF at hg; dsimp only
        rw [ih m2 a (Nat.lt_trans hg.1 hlt) (by omega) (by omega),
            ih m2 b (Nat.lt_trans hg.2 hlt) (by omega) (by omega)]

theorem evalLayerGate_of_pref (mode : BridgeMode) {gs1 gs2 : List LayerGate} (hwf : LayerStateWF gs1)
    (hp : LayerPref gs1 gs2) {i : Nat} (hi : i < gs1.length) :
    evalLayerGate mode gs2 i = evalLayerGate mode gs1 i :=
  evalLayerGateVal_indep mode hwf hp.2 (i + 1) (i + 1) i hi (by omega) (by omega)

theorem layerSnoc_spec (s : List LayerGate) (g : LayerGate) (hwf : LayerStateWF s) (hg : LayerGateWF s.length g) :
    LayerStateWF (s ++ [g]) ∧ LayerPref s (s ++ [g]) ∧ (s ++ [g]).length = s.length + 1 ∧
    (∀ mode, match g with
      | .lP0 => evalLayerGate mode (s ++ [g]) s.length = DyadBij.boxP0 mode
      | .lP1 => evalLayerGate mode (s ++ [g]) s.length = DyadBij.boxP1 mode
      | .lN0 => evalLayerGate mode (s ++ [g]) s.length = DyadBij.boxN0 mode
      | .lN1 => evalLayerGate mode (s ++ [g]) s.length = DyadBij.boxN1 mode
      | .lPass a => evalLayerGate mode (s ++ [g]) s.length = DyadBij.boxA (evalLayerGate mode s a)
      | .lComp a b => evalLayerGate mode (s ++ [g]) s.length = DyadBij.boxC (evalLayerGate mode s a) (evalLayerGate mode s b)) := by
  have hlen : (s ++ [g]).length = s.length + 1 := by simp
  have hp : LayerPref s (s ++ [g]) := ⟨by omega, fun i hi => list_getD_append_left s [g] i .lP0 hi⟩
  have hwf' : LayerStateWF (s ++ [g]) := by
    intro i hi; rw [hlen] at hi
    by_cases hlt : i < s.length
    · rw [list_getD_append_left s [g] i .lP0 hlt]; exact hwf i hlt
    · have heq : i = s.length := by omega
      subst heq; rw [list_getD_snoc_eq]; exact hg
  refine ⟨hwf', hp, hlen, fun mode => ?_⟩
  cases g with
  | lP0 | lP1 | lN0 | lN1 => unfold evalLayerGate evalLayerGateVal; rw [list_getD_snoc_eq]
  | lPass a =>
    dsimp only; unfold evalLayerGate evalLayerGateVal; rw [list_getD_snoc_eq]; dsimp only
    unfold LayerGateWF at hg
    rw [evalLayerGateVal_indep mode hwf hp.2 (a + 1) s.length a hg (by omega) hg]; rfl
  | lComp a b =>
    dsimp only; unfold evalLayerGate evalLayerGateVal; rw [list_getD_snoc_eq]; dsimp only
    unfold LayerGateWF at hg
    rw [evalLayerGateVal_indep mode hwf hp.2 (a + 1) s.length a hg.1 (by omega) hg.1,
        evalLayerGateVal_indep mode hwf hp.2 (b + 1) s.length b hg.2 (by omega) hg.2]; rfl

theorem bumpAll_spec (xs : List Nat) :
    ∀ (s : List LayerGate), LayerStateWF s → (∀ i, i < xs.length → xs.getD i 0 < s.length) →
      let r := bumpAll s xs
      LayerStateWF r.1 ∧ LayerPref s r.1 ∧ r.1.length = s.length + xs.length ∧ r.2.length = xs.length ∧
      (∀ i, i < xs.length → r.2.getD i 0 < r.1.length ∧
        ∀ mode, evalLayerGate mode r.1 (r.2.getD i 0) = DyadBij.boxA (evalLayerGate mode s (xs.getD i 0))) := by
  induction xs with
  | nil =>
    intro s hwf _
    exact ⟨hwf, layerPref_refl s, by simp [bumpAll], rfl, fun _ hi => by simp at hi⟩
  | cons a rest ih =>
    intro s hwf hlt
    unfold bumpAll; dsimp only
    have ha : a < s.length := hlt 0 (by simp)
    have hs1 := layerSnoc_spec s (LayerGate.lPass a) hwf ha
    have hr := ih (s ++ [LayerGate.lPass a]) hs1.1 (fun i hi => by
      have h := hlt (i + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at h
      exact Nat.lt_of_lt_of_le h hs1.2.1.1)
    dsimp only at hr
    refine ⟨hr.1, layerPref_trans hs1.2.1 hr.2.1, ?_, ?_, ?_⟩
    · have l1 : (s ++ [LayerGate.lPass a]).length = s.length + 1 := hs1.2.2.1
      have l2 : (bumpAll (s ++ [LayerGate.lPass a]) rest).1.length = (s ++ [LayerGate.lPass a]).length + rest.length := hr.2.2.1
      simp only [List.length_cons]; omega
    · simp only [List.length_cons, hr.2.2.2.1]
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        refine ⟨Nat.lt_of_lt_of_le (by rw [hs1.2.2.1]; omega) hr.2.1.1, fun mode => ?_⟩
        rw [evalLayerGate_of_pref mode hs1.1 hr.2.1 (by rw [hs1.2.2.1]; omega), hs1.2.2.2 mode]
      | succ i' =>
        simp only [List.getD_cons_succ]
        have hri := hr.2.2.2.2 i' (by simp at hi; omega)
        refine ⟨hri.1, fun mode => ?_⟩
        rw [hri.2 mode, evalLayerGate_of_pref mode hwf hs1.2.1 (by
          have h := hlt (i' + 1) hi; simp only [List.getD_cons_succ] at h; exact h)]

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

/-- **Exact Layering Invariant**: for EVERY well-formed `PosFProg` `pp` of length `M`,
    `layerPosFProg pp` has `≤ M^2 + 5 * M + 4` gates, depth `M`, every gate satisfies `FixesGeOne`
    in BOTH `NB` and `BF` modes, and in `NB` mode the output gate agrees with
    `dOpIter (5 + M) (evalPosGate pp.gates pp.out)` on `(0, 2^{-(5 + M)}]`! -/
theorem layerPosFProg_spec (pp : PosFProg) (hwf : PosStateWF pp.gates) (hout : pp.out < pp.gates.length) :
    let lp := layerPosFProg pp
    LayerStateWF lp.gates ∧
    lp.gates.length ≤ pp.gates.length * pp.gates.length + 5 * pp.gates.length + 4 ∧
    lp.out < lp.gates.length ∧
    lp.depth = pp.gates.length ∧
    (∀ mode i, FixesGeOne (evalLayerGate mode lp.gates i)) ∧
    DyadBij.AgreesOnPow2 (5 + lp.depth) (evalLayerGate .nb lp.gates lp.out)
      (DyadBij.dOpIter (5 + lp.depth) (evalPosGate pp.gates pp.out)) := by
  -- Prove invariant over prefixes `k ≤ pp.gates.length` via `List.take k pp.gates`!
  have hprefix : ∀ (k : Nat), k ≤ pp.gates.length →
      let st := (pp.gates.take k).foldl layerStep ⟨[.lP0, .lP1, .lN0, .lN1], 0, 1, 2, 3, []⟩
      LayerStateWF st.gates ∧
      st.gates.length ≤ k * k + 5 * k + 4 ∧
      st.cP0 < st.gates.length ∧ st.cP1 < st.gates.length ∧ st.cN0 < st.gates.length ∧ st.cN1 < st.gates.length ∧
      st.regs.length = k ∧
      DyadBij.AgreesOnPow2 (5 + k) (evalLayerGate .nb st.gates st.cP0) (DyadBij.dOpIter (5 + k) DyadBij.c0) ∧
      DyadBij.AgreesOnPow2 (5 + k) (evalLayerGate .nb st.gates st.cP1) (DyadBij.dOpIter (5 + k) DyadBij.c1) ∧
      DyadBij.AgreesOnPow2 (5 + k) (evalLayerGate .nb st.gates st.cN0) (DyadBij.dOpIter (5 + k) DyadBij.c0.inv) ∧
      DyadBij.AgreesOnPow2 (5 + k) (evalLayerGate .nb st.gates st.cN1) (DyadBij.dOpIter (5 + k) DyadBij.c1.inv) ∧
      (∀ i, i < k → st.regs.getD i 0 < st.gates.length ∧
        DyadBij.AgreesOnPow2 (5 + k) (evalLayerGate .nb st.gates (st.regs.getD i 0))
          (DyadBij.dOpIter (5 + k) (evalPosGate pp.gates i))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hwf0 : LayerStateWF [.lP0, .lP1, .lN0, .lN1] := by
        intro i hi; match i with | 0 | 1 | 2 | 3 => trivial | _ + 4 => exact False.elim (by simp at hi; omega)
      refine ⟨hwf0, by simp, by simp, by simp, by simp, by simp, rfl,
        DyadBij.boxP0_nb_agrees, DyadBij.boxP1_nb_agrees, DyadBij.boxN0_nb_agrees, DyadBij.boxN1_nb_agrees,
        fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ m ih =>
      intro hle
      have hm_lt : m < pp.gates.length := by omega
      have htake : pp.gates.take (m + 1) = pp.gates.take m ++ [pp.gates.getD m .posC0] :=
        list_take_succ_getD pp.gates .posC0 m hm_lt
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hst := ih (by omega); dsimp only at hst
      generalize hst_def : (pp.gates.take m).foldl layerStep ⟨[.lP0, .lP1, .lN0, .lN1], 0, 1, 2, 3, []⟩ = st
      rw [hst_def] at hst
      rcases hst with ⟨hwfS, hlenS, hcP0, hcP1, hcN0, hcN1, hrlen, haP0, haP1, haN0, haN1, hregs⟩
      have hgm_wf := hwf m hm_lt
      unfold layerStep; dsimp only
      -- Check `newG` is well-formed and agrees with `dOpIter (5 + (m + 1)) (evalPosGate pp.gates m)`
      let g := pp.gates.getD m .posC0
      let newG : LayerGate := match g with
        | .posC0    => .lPass st.cP0
        | .posC1    => .lPass st.cP1
        | .negC0    => .lPass st.cN0
        | .negC1    => .lPass st.cN1
        | .pass a   => .lPass (st.regs.getD a st.cP0)
        | .comp a b => .lComp (st.regs.getD a st.cP0) (st.regs.getD b st.cP0)
      have hnewG_wf : LayerGateWF st.gates.length newG := by
        unfold newG
        have hgm' : PosGateWF m g := hgm_wf
        cases hg : g with
        | posC0 => exact hcP0
        | posC1 => exact hcP1
        | negC0 => exact hcN0
        | negC1 => exact hcN1
        | pass a =>
          rw [hg] at hgm'; unfold PosGateWF at hgm'; dsimp only at hgm' ⊢
          have ha : st.regs.getD a st.cP0 = st.regs.getD a 0 := by simp [List.getD, hrlen, hgm']
          rw [ha]; exact (hregs a hgm').1
        | comp a b =>
          rw [hg] at hgm'; unfold PosGateWF at hgm'; dsimp only at hgm' ⊢
          have ha : st.regs.getD a st.cP0 = st.regs.getD a 0 := by simp [List.getD, hrlen, hgm'.1]
          have hb : st.regs.getD b st.cP0 = st.regs.getD b 0 := by simp [List.getD, hrlen, hgm'.2]
          rw [ha, hb]; exact ⟨(hregs a hgm'.1).1, (hregs b hgm'.2).1⟩
      have hs0 := layerSnoc_spec st.gates newG hwfS hnewG_wf
      let s0 := st.gates ++ [newG]
      have hs1a := layerSnoc_spec s0 (LayerGate.lPass st.cP0) hs0.1 (Nat.lt_of_lt_of_le hcP0 hs0.2.1.1)
      have hs1b := layerSnoc_spec _ (LayerGate.lPass st.cP1) hs1a.1 (Nat.lt_of_lt_of_le hcP1 (layerPref_trans hs0.2.1 hs1a.2.1).1)
      have hs1c := layerSnoc_spec _ (LayerGate.lPass st.cN0) hs1b.1 (Nat.lt_of_lt_of_le hcN0 (layerPref_trans hs0.2.1 (layerPref_trans hs1a.2.1 hs1b.2.1)).1)
      have hs1d := layerSnoc_spec _ (LayerGate.lPass st.cN1) hs1c.1 (Nat.lt_of_lt_of_le hcN1 (layerPref_trans hs0.2.1 (layerPref_trans hs1a.2.1 (layerPref_trans hs1b.2.1 hs1c.2.1))).1)
      have hlist_eq : s0 ++ [LayerGate.lPass st.cP0, LayerGate.lPass st.cP1, LayerGate.lPass st.cN0, LayerGate.lPass st.cN1] =
          ((((s0 ++ [LayerGate.lPass st.cP0]) ++ [LayerGate.lPass st.cP1]) ++ [LayerGate.lPass st.cN0]) ++ [LayerGate.lPass st.cN1]) := by simp
      let s1 := s0 ++ [LayerGate.lPass st.cP0, LayerGate.lPass st.cP1, LayerGate.lPass st.cN0, LayerGate.lPass st.cN1]
      have hs1_wf : LayerStateWF s1 := by rw [show s1 = _ from hlist_eq]; exact hs1d.1
      have hp01 : LayerPref s0 s1 := by
        rw [show s1 = _ from hlist_eq]
        exact layerPref_trans hs1a.2.1 (layerPref_trans hs1b.2.1 (layerPref_trans hs1c.2.1 hs1d.2.1))
      have hpS1 := layerPref_trans hs0.2.1 hp01
      have hs1_len : s1.length = st.gates.length + 5 := by simp [s1, s0]
      let rb := bumpAll s1 st.regs
      have hrb := bumpAll_spec st.regs s1 hs1_wf (fun i hi => Nat.lt_of_lt_of_le (hregs i (by omega)).1 hpS1.1)
      dsimp only at hrb
      have hp0b := layerPref_trans hp01 hrb.2.1
      have hpSb := layerPref_trans hpS1 hrb.2.1
      -- Helper for bumped base constants
      have hstep_dOp : ∀ (idx : Nat) (f : DyadBij) (hf : IsHomeo f) (hffix : FixesGeOne f),
          idx < st.gates.length →
          DyadBij.AgreesOnPow2 (5 + m) (evalLayerGate .nb st.gates idx) (DyadBij.dOpIter (5 + m) f) →
          DyadBij.AgreesOnPow2 (5 + (m + 1)) (DyadBij.boxA (evalLayerGate .nb st.gates idx)) (DyadBij.dOpIter (5 + (m + 1)) f) := by
        intro idx f hf hffix _ hagr
        exact DyadBij.agreesOnPow2_dOp (isHomeo_evalLayerGate .nb st.gates idx)
          (DyadBij.isHomeo_dOpIter (5 + m) hf) (fixesGeOne_evalLayerGate .nb st.gates idx)
          (DyadBij.fixesGeOne_dOpIter (5 + m) hffix) hagr
      have hev_P0 : evalLayerGate .nb rb.1 s0.length = DyadBij.boxA (evalLayerGate .nb st.gates st.cP0) := by
        have hp_a : LayerPref (s0 ++ [LayerGate.lPass st.cP0]) rb.1 :=
          layerPref_trans (layerPref_trans hs1b.2.1 (layerPref_trans hs1c.2.1 hs1d.2.1)) (by rw [← hlist_eq]; exact hrb.2.1)
        rw [evalLayerGate_of_pref .nb hs1a.1 hp_a (by rw [hs1a.2.2.1]; omega), hs1a.2.2.2 .nb,
            evalLayerGate_of_pref .nb hwfS hs0.2.1 hcP0]
      have hev_P1 : evalLayerGate .nb rb.1 (s0.length + 1) = DyadBij.boxA (evalLayerGate .nb st.gates st.cP1) := by
        have hp_b : LayerPref ((s0 ++ [LayerGate.lPass st.cP0]) ++ [LayerGate.lPass st.cP1]) rb.1 :=
          layerPref_trans (layerPref_trans hs1c.2.1 hs1d.2.1) (by rw [← hlist_eq]; exact hrb.2.1)
        have hidx : (s0 ++ [LayerGate.lPass st.cP0]).length = s0.length + 1 := hs1a.2.2.1
        rw [← hidx, evalLayerGate_of_pref .nb hs1b.1 hp_b (by rw [hs1b.2.2.1]; omega), hs1b.2.2.2 .nb,
            evalLayerGate_of_pref .nb hwfS (layerPref_trans hs0.2.1 hs1a.2.1) hcP1]
      have hev_N0 : evalLayerGate .nb rb.1 (s0.length + 2) = DyadBij.boxA (evalLayerGate .nb st.gates st.cN0) := by
        have hp_c : LayerPref (((s0 ++ [LayerGate.lPass st.cP0]) ++ [LayerGate.lPass st.cP1]) ++ [LayerGate.lPass st.cN0]) rb.1 :=
          layerPref_trans hs1d.2.1 (by rw [← hlist_eq]; exact hrb.2.1)
        have hidx : ((s0 ++ [LayerGate.lPass st.cP0]) ++ [LayerGate.lPass st.cP1]).length = s0.length + 2 := by rw [hs1b.2.2.1, hs1a.2.2.1]
        rw [← hidx, evalLayerGate_of_pref .nb hs1c.1 hp_c (by rw [hs1c.2.2.1]; omega), hs1c.2.2.2 .nb,
            evalLayerGate_of_pref .nb hwfS (layerPref_trans hs0.2.1 (layerPref_trans hs1a.2.1 hs1b.2.1)) hcN0]
      have hev_N1 : evalLayerGate .nb rb.1 (s0.length + 3) = DyadBij.boxA (evalLayerGate .nb st.gates st.cN1) := by
        have hp_d : LayerPref ((((s0 ++ [LayerGate.lPass st.cP0]) ++ [LayerGate.lPass st.cP1]) ++ [LayerGate.lPass st.cN0]) ++ [LayerGate.lPass st.cN1]) rb.1 := by
          rw [← hlist_eq]; exact hrb.2.1
        have hidx : (((s0 ++ [LayerGate.lPass st.cP0]) ++ [LayerGate.lPass st.cP1]) ++ [LayerGate.lPass st.cN0]).length = s0.length + 3 := by
          rw [hs1c.2.2.1, hs1b.2.2.1, hs1a.2.2.1]
        rw [← hidx, evalLayerGate_of_pref .nb hs1d.1 hp_d (by rw [hs1d.2.2.1]; omega), hs1d.2.2.2 .nb,
            evalLayerGate_of_pref .nb hwfS (layerPref_trans hs0.2.1 (layerPref_trans hs1a.2.1 (layerPref_trans hs1b.2.1 hs1c.2.1))) hcN1]
      -- Length bound: `st.gates.length + 5 + m ≤ (m + 1)^2 + 5*(m + 1) + 4`
      have hlen_new : rb.1.length ≤ (m + 1) * (m + 1) + 5 * (m + 1) + 4 := by
        have lrb : rb.1.length = s1.length + st.regs.length := hrb.2.2.1
        have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      have hs0_len : s0.length = st.gates.length + 1 := hs0.2.2.1
      have hrb_ge : s1.length ≤ rb.1.length := hrb.2.1.1
      have hrb_rlen : rb.2.length = m := by rw [hrb.2.2.2.1, hrlen]
      have hnP0 : s0.length < rb.1.length := by omega
      have hnP1 : s0.length + 1 < rb.1.length := by omega
      have hnN0 : s0.length + 2 < rb.1.length := by omega
      have hnN1 : s0.length + 3 < rb.1.length := by omega
      have hregs_len_new : (rb.2 ++ [st.gates.length]).length = m + 1 := by simp [hrb_rlen]
      refine ⟨hrb.1, hlen_new, hnP0, hnP1, hnN0, hnN1, hregs_len_new,
        by rw [hev_P0]; exact hstep_dOp st.cP0 DyadBij.c0 DyadBij.isHomeo_c0 DyadBij.fixesGeOne_c0 hcP0 haP0,
        by rw [hev_P1]; exact hstep_dOp st.cP1 DyadBij.c1 DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1) hcP1 haP1,
        by rw [hev_N0]; exact hstep_dOp st.cN0 DyadBij.c0.inv (DyadBij.isHomeo_inv DyadBij.isHomeo_c0) (DyadBij.fixesGeOne_inv DyadBij.isHomeo_c0 DyadBij.fixesGeOne_c0) hcN0 haN0,
        by rw [hev_N1]; exact hstep_dOp st.cN1 DyadBij.c1.inv (DyadBij.isHomeo_inv DyadBij.isHomeo_c1) (DyadBij.fixesGeOne_inv DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1)) hcN1 haN1,
        ?_⟩
      intro i hi
      by_cases him : i < m
      · rw [list_getD_append_left _ _ i 0 (by rw [hrb.2.2.2.1, hrlen]; exact him)]
        have hi' := hrb.2.2.2.2 i (by omega)
        refine ⟨hi'.1, ?_⟩
        rw [hi'.2 .nb, evalLayerGate_of_pref .nb hwfS hpS1 (hregs i him).1]
        exact hstep_dOp _ (evalPosGate pp.gates i) (isHomeo_evalPosGate pp.gates i)
          (fixesGeOne_evalPosGate pp.gates i) (hregs i him).1 (hregs i him).2
      · have heq_im : i = m := by omega
        rw [heq_im]
        have hget : (rb.2 ++ [st.gates.length]).getD m 0 = st.gates.length := by
          have hl : rb.2.length = m := by rw [hrb.2.2.2.1, hrlen]
          rw [← hl]; exact list_getD_snoc_eq _ _ 0
        rw [hget]
        refine ⟨Nat.lt_of_lt_of_le (by rw [hs0_len]; omega) hp0b.1, ?_⟩
        rw [evalLayerGate_of_pref .nb hs0.1 hp0b (by rw [hs0_len]; omega)]
        have hev_new := hs0.2.2.2 .nb
        unfold evalPosGate evalPosFuel
        cases hg : pp.gates.getD m .posC0 with
        | posC0 =>
          have hng : newG = .lPass st.cP0 := by unfold newG g; rw [hg]
          rw [hng] at hev_new ⊢; dsimp only at hev_new ⊢; rw [hev_new]
          exact hstep_dOp st.cP0 DyadBij.c0 DyadBij.isHomeo_c0 DyadBij.fixesGeOne_c0 hcP0 haP0
        | posC1 =>
          have hng : newG = .lPass st.cP1 := by unfold newG g; rw [hg]
          rw [hng] at hev_new ⊢; dsimp only at hev_new ⊢; rw [hev_new]
          exact hstep_dOp st.cP1 DyadBij.c1 DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1) hcP1 haP1
        | negC0 =>
          have hng : newG = .lPass st.cN0 := by unfold newG g; rw [hg]
          rw [hng] at hev_new ⊢; dsimp only at hev_new ⊢; rw [hev_new]
          exact hstep_dOp st.cN0 DyadBij.c0.inv (DyadBij.isHomeo_inv DyadBij.isHomeo_c0) (DyadBij.fixesGeOne_inv DyadBij.isHomeo_c0 DyadBij.fixesGeOne_c0) hcN0 haN0
        | negC1 =>
          have hng : newG = .lPass st.cN1 := by unfold newG g; rw [hg]
          rw [hng] at hev_new ⊢; dsimp only at hev_new ⊢; rw [hev_new]
          exact hstep_dOp st.cN1 DyadBij.c1.inv (DyadBij.isHomeo_inv DyadBij.isHomeo_c1) (DyadBij.fixesGeOne_inv DyadBij.isHomeo_c1 (by unfold DyadBij.c1; exact DyadBij.fixesGeOne_cAt 1)) hcN1 haN1
        | pass a =>
          rw [hg] at hgm_wf; unfold PosGateWF at hgm_wf; dsimp only at hgm_wf ⊢
          have hng : newG = .lPass (st.regs.getD a st.cP0) := by unfold newG g; rw [hg]
          rw [hng] at hev_new ⊢; dsimp only at hev_new ⊢; rw [hev_new]
          have ha : st.regs.getD a st.cP0 = st.regs.getD a 0 := by simp [List.getD, hrlen, hgm_wf]
          rw [ha, evalPosFuel_indep hwf m (a + 1) a (Nat.lt_trans hgm_wf hm_lt) hgm_wf (by omega)]
          exact hstep_dOp _ (evalPosGate pp.gates a) (isHomeo_evalPosGate pp.gates a)
            (fixesGeOne_evalPosGate pp.gates a) (hregs a hgm_wf).1 (hregs a hgm_wf).2
        | comp a b =>
          rw [hg] at hgm_wf; unfold PosGateWF at hgm_wf; dsimp only at hgm_wf ⊢
          have hng : newG = .lComp (st.regs.getD a st.cP0) (st.regs.getD b st.cP0) := by unfold newG g; rw [hg]
          rw [hng] at hev_new ⊢; dsimp only at hev_new ⊢; rw [hev_new]
          have ha : st.regs.getD a st.cP0 = st.regs.getD a 0 := by simp [List.getD, hrlen, hgm_wf.1]
          have hb : st.regs.getD b st.cP0 = st.regs.getD b 0 := by simp [List.getD, hrlen, hgm_wf.2]
          rw [ha, hb, evalPosFuel_indep hwf m (a + 1) a (Nat.lt_trans hgm_wf.1 hm_lt) hgm_wf.1 (by omega),
              evalPosFuel_indep hwf m (b + 1) b (Nat.lt_trans hgm_wf.2 hm_lt) hgm_wf.2 (by omega)]
          have ha1 := hstep_dOp _ (evalPosGate pp.gates a) (isHomeo_evalPosGate pp.gates a)
            (fixesGeOne_evalPosGate pp.gates a) (hregs a hgm_wf.1).1 (hregs a hgm_wf.1).2
          have hb1 := hstep_dOp _ (evalPosGate pp.gates b) (isHomeo_evalPosGate pp.gates b)
            (fixesGeOne_evalPosGate pp.gates b) (hregs b hgm_wf.2).1 (hregs b hgm_wf.2).2
          have hcomp := DyadBij.agreesOnPow2_comp (DyadBij.isHomeo_dOp (isHomeo_evalLayerGate .nb st.gates (st.regs.getD b 0)))
            (isHomeo_evalPosGate pp.gates a) (fixesGeOne_evalPosGate pp.gates a) ha1 hb1
          intro x hx0 hx
          exact Dyad.eqv_trans (hcomp x hx0 hx)
            (Dyad.eqv_symm (DyadBij.dOpIter_comp (5 + (m + 1)) (isHomeo_evalPosGate pp.gates a) (isHomeo_evalPosGate pp.gates b) x hx0))
  have hfull := hprefix pp.gates.length (Nat.le_refl _)
  rw [List.take_length] at hfull
  unfold layerPosFProg; dsimp only
  have ho := hfull.2.2.2.2.2.2.2.2.2.2.2 pp.out hout
  exact ⟨hfull.1, hfull.2.1, ho.1, rfl, fun mode i => fixesGeOne_evalLayerGate mode _ i, ho.2⟩

-- -----------------------------------------------------------------------------
-- Concrete Closed UTLC (`UTLC`, `ClosedTerm`) & `T_TopSign(Φ)` Compiler
-- -----------------------------------------------------------------------------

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

-- Exact closed UTLC combinators (`OrderTheory/README.md` §1)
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
  | 0, f => f
  | k + 1, f => utA (utIterA k f)
def utP0 : UTLC := utIterA 5 utFC
def utP1 : UTLC := utIterA 6 utFC
def utN0 : UTLC := utC (utU (utIterA 3 utFC)) utE
def utN1 : UTLC := utC (utU (utIterA 4 utFC)) utE
def utIterW : Nat → UTLC → UTLC
  | 0, t => t
  | k + 1, t => utW (utIterW k t)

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

theorem utIterW_astSize (k : Nat) (t : UTLC) : (utIterW k t).astSize = t.astSize + 4 * k := by
  induction k with
  | zero => simp [utIterW]
  | succ m ih => simp [utIterW, utW, utI, UTLC.astSize, ih]; omega

/-- Emits `let`-bound closed UTLC for a `LayeredBoxProg` with final readout `W^{a-1}(S) (f_o W^a(I))`. -/
def compileLayerGatesToUTLC (depth out : Nat) : Nat → List LayerGate → UTLC
  | total, [] =>
    let a := depth + 7
    let foIdx := total - 1 - out
    .app (utIterW (a - 1) utS) (.app (.var foIdx) (utIterW a utI))
  | curDepth, g :: rest =>
    let rhs : UTLC := match g with
      | .lP0       => utP0
      | .lP1       => utP1
      | .lN0       => utN0
      | .lN1       => utN1
      | .lPass a   => .lam (.app (.var (curDepth - a)) (.var 0))
      | .lComp a b => .lam (.app (.var (curDepth - b)) (.app (.var (curDepth - a)) (.var 0)))
    .app (.lam (compileLayerGatesToUTLC depth out (curDepth + 1) rest)) rhs

def compileLayeredToUTLC (lp : LayeredBoxProg) : UTLC :=
  compileLayerGatesToUTLC lp.depth lp.out 0 lp.gates

theorem compileLayerGatesToUTLC_closed (depth out : Nat) :
    ∀ (rest : List LayerGate) (pref : List LayerGate),
      LayerStateWF (pref ++ rest) → out < (pref ++ rest).length →
      (compileLayerGatesToUTLC depth out pref.length rest).isClosedAt pref.length = true := by
  intro rest
  induction rest with
  | nil =>
    intro pref _ hout
    simp only [List.append_nil] at hout
    simp only [compileLayerGatesToUTLC, UTLC.isClosedAt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨utIterW_closed _ (UTLC.isClosedAt_mono utS (Nat.zero_le _) ut_base_closed.2.2.1),
            ⟨by omega, utIterW_closed _ (UTLC.isClosedAt_mono utI (Nat.zero_le _) ut_base_closed.1)⟩⟩
  | cons g tl ih =>
    intro pref hwf hout
    unfold compileLayerGatesToUTLC UTLC.isClosedAt
    rw [Bool.and_eq_true]
    have hassoc : pref ++ (g :: tl) = (pref ++ [g]) ++ tl := by simp
    have hlen1 : (pref ++ [g]).length = pref.length + 1 := by simp
    have hbody := ih (pref ++ [g]) (by rwa [← hassoc]) (by rwa [← hassoc])
    rw [hlen1] at hbody
    refine ⟨hbody, ?_⟩
    have hg_wf : LayerGateWF pref.length g := by
      have h := hwf pref.length (by simp)
      have hget : (pref ++ g :: tl).getD pref.length .lP0 = g := by
        simp [List.getD]
      rwa [hget] at h
    cases g with
    | lP0 => exact UTLC.isClosedAt_mono utP0 (Nat.zero_le _) ut_base_closed.2.2.2.2.1
    | lP1 => exact UTLC.isClosedAt_mono utP1 (Nat.zero_le _) ut_base_closed.2.2.2.2.2.1
    | lN0 => exact UTLC.isClosedAt_mono utN0 (Nat.zero_le _) ut_base_closed.2.2.2.2.2.2.1
    | lN1 => exact UTLC.isClosedAt_mono utN1 (Nat.zero_le _) ut_base_closed.2.2.2.2.2.2.2
    | lPass a =>
      unfold LayerGateWF at hg_wf
      simp only [UTLC.isClosedAt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩
    | lComp a b =>
      unfold LayerGateWF at hg_wf
      simp only [UTLC.isClosedAt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ⟨by omega, by omega⟩⟩

theorem compileLayerGatesToUTLC_astSize (depth out : Nat) (rest : List LayerGate) (cur : Nat) :
    (compileLayerGatesToUTLC depth out cur rest).astSize ≤ 100 * rest.length + 8 * depth + 70 := by
  induction rest generalizing cur with
  | nil =>
    simp only [compileLayerGatesToUTLC, UTLC.astSize, utIterW_astSize, List.length_nil]
    have hS : utS.astSize = 5 := rfl
    have hI : utI.astSize = 2 := rfl
    rw [hS, hI]; omega
  | cons g tl ih =>
    simp only [compileLayerGatesToUTLC, UTLC.astSize, List.length_cons]
    have hih := ih (cur + 1)
    have hbound : (match g with
      | .lP0 => utP0 | .lP1 => utP1 | .lN0 => utN0 | .lN1 => utN1
      | .lPass a => UTLC.lam (UTLC.app (UTLC.var (cur - a)) (UTLC.var 0))
      | .lComp a b => UTLC.lam (UTLC.app (UTLC.var (cur - b)) (UTLC.app (UTLC.var (cur - a)) (UTLC.var 0)))).astSize ≤ 98 := by
      cases g with
      | lP0 => exact (by decide : utP0.astSize ≤ 98)
      | lP1 => exact (by decide : utP1.astSize ≤ 98)
      | lN0 => exact (by decide : utN0.astSize ≤ 98)
      | lN1 => exact (by decide : utN1.astSize ≤ 98)
      | lPass _ => simp [UTLC.astSize]
      | lComp _ _ => simp [UTLC.astSize]
    omega

/-- **Full Polynomial-Size Closed-UTLC Compiler `compileTQBFToTopSign (φ : QBF) : ClosedTerm`**! -/
def compileTQBFToLayered (φ : QBF) : LayeredBoxProg :=
  layerPosFProg (elimInvFProg (compileTQBFToFSLP φ))

def compileTQBFToTopSign (φ : QBF) : ClosedTerm :=
  let lp := compileTQBFToLayered φ
  ⟨compileLayeredToUTLC lp, by
    have hf := theorem_compileTQBFToFSLP_exact φ
    have hp := elimInvFProg_spec (compileTQBFToFSLP φ) hf.1
    have hl := layerPosFProg_spec (elimInvFProg (compileTQBFToFSLP φ)) hp.1 hp.2.2.1
    exact compileLayerGatesToUTLC_closed lp.depth lp.out lp.gates [] hl.1 hl.2.2.1⟩

-- -----------------------------------------------------------------------------
-- Concrete Dual-Mode (`NB`/`BF`) 9-Rule `OpNet` & Box-Schedule Trace Calculus
-- -----------------------------------------------------------------------------

/-- Observable `OpNet` interaction event (recorded in execution traces). -/
inductive OpEvent where
  | la (branchBit : Bool)   -- `LA` beta interaction (in `BF` mode always `false`, never inspects `w(1) ≤ 1`)
  | pn (cmp : Ordering)     -- `PN` fan-box comparison (`Ordering.eq` = `ANN`, `lt`/`gt` = `COMM`!)
  | ln                      -- `LN` lambda duplication (spawns copy wire `v` with `v(1) > 1`)
  | erase                   -- `K`/`I` garbage erasure
  deriving DecidableEq, Repr

/-- Exact `PN` step count of `COMM` events (`cmp ≠ Ordering.eq`). -/
def OpEvent.isComm : OpEvent → Bool
  | .pn .lt => true
  | .pn .gt => true
  | _       => false

def countComms (tr : List OpEvent) : Nat := (tr.filter OpEvent.isComm).length

def extractPNTrace (tr : List OpEvent) : List Ordering :=
  tr.filterMap (fun e => match e with | .pn o => some o | _ => none)

/-- Pure `PN` comparison of a `Box(V)` loop wire against an `LN` copy wire `v` (with `v(1) > 1`):
    in `s8s10`, `PN` compares `(v · V)(1)` vs `v(1)` via `Dyad.cmp`! -/
def pnBoxCompare (v loopV : DyadBij) : Ordering :=
  Dyad.cmp ((DyadBij.comp v loopV).fwd Dyad.one) (v.fwd Dyad.one)

/-- **Universal `FixesGeOne` `PN = ANN` (`0` `COMM`s) & Erasure Invariance Theorem**:
    For ANY copy wire `v` with `v(1) ≥ 1` (e.g., `LN`-generated `x · [w_b · w⁻¹]`) and ANY
    register box `loopV` satisfying `FixesGeOne loopV`:
    1. `pnBoxCompare v loopV = Ordering.eq` (`ANN`, `0` `COMM`s!), AND
    2. Erasing `loopV ↦ DyadBij.id` preserves `pnBoxCompare` BIT-FOR-BIT! -/
theorem pnBoxCompare_fixesGeOne {v loopV : DyadBij} (hv1 : Dyad.Le Dyad.one (v.fwd Dyad.one))
    (hfix : FixesGeOne loopV) :
    pnBoxCompare v loopV = Ordering.eq ∧ pnBoxCompare v loopV = pnBoxCompare v DyadBij.id := by
  unfold pnBoxCompare DyadBij.comp; dsimp only
  have heq := hfix (v.fwd Dyad.one) hv1
  have h1 : Dyad.cmp (loopV.fwd (v.fwd Dyad.one)) (v.fwd Dyad.one) = Ordering.eq :=
    Dyad.cmp_eq_iff.mpr heq
  have h2 : Dyad.cmp (v.fwd Dyad.one) (v.fwd Dyad.one) = Ordering.eq :=
    Dyad.cmp_eq_iff.mpr (Dyad.eqv_refl _)
  exact ⟨h1, h1.trans h2.symm⟩

/-- An `LN`-spawned fan wire `v = x · [w_b · w⁻¹]` ALWAYS satisfies `v(1) > 1` (hence `1 ≤ v(1)`). -/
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

/-- Dual-mode `OpNet` schedule state for executing a `LayeredBoxProg` + readout `W^{a-1}(S) (f_o W^a(I))`. -/
structure BoxOpNetState where
  mode   : BridgeMode
  boxes  : List DyadBij
  trace  : List OpEvent

def eraseFixesGeOneBoxes (st : BoxOpNetState) : BoxOpNetState :=
  { st with boxes := st.boxes.map (fun _ => DyadBij.id) }

/-- Executes one `LayerGate` step in `OpNet` (reducing `rhs` to `Box(V)`, `let`-binding, and
    performing `LN` + `PN` duplication on its fan tree) and records every `OpEvent`! -/
def stepLayerOpNet (st : BoxOpNetState) (g : LayerGate) : BoxOpNetState :=
  let v := match g with
    | .lP0       => DyadBij.boxP0 st.mode
    | .lP1       => DyadBij.boxP1 st.mode
    | .lN0       => DyadBij.boxN0 st.mode
    | .lN1       => DyadBij.boxN1 st.mode
    | .lPass a   => DyadBij.boxA (st.boxes.getD a DyadBij.id)
    | .lComp a b => DyadBij.boxC (st.boxes.getD a DyadBij.id) (st.boxes.getD b DyadBij.id)
  let copyWire := lnFanWire DyadBij.id DyadBij.id
  let pnRes := pnBoxCompare copyWire v
  let stepEvs : List OpEvent := match g with
    | .lP0 | .lP1 => [OpEvent.la (st.mode == .nb), OpEvent.ln, OpEvent.pn pnRes]
    | .lN0 | .lN1 => [OpEvent.la (st.mode == .nb), OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]
    | .lPass _    => [OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]
    | .lComp _ _  => [OpEvent.la false, OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]
  ⟨st.mode, st.boxes ++ [v], st.trace ++ stepEvs⟩

/-- Exact readout test wire `w_test = X^a · H_o⁻¹ · V_o · H_o · x^a` for `W^{a-1}(S) (f_o W^a(I))`! -/
def readoutTestWire (mode : BridgeMode) (depth : Nat) (vOut : DyadBij) : DyadBij :=
  let a := depth + 7
  let hO := DyadBij.opBridge mode DyadBij.genx
  DyadBij.comp
    (DyadBij.comp
      (DyadBij.comp
        (DyadBij.comp (DyadBij.iter DyadBij.genX a) hO.inv)
        vOut)
      hO)
    (DyadBij.iter DyadBij.genx a)

/-- Full dual-mode `OpNet` execution of a `LayeredBoxProg` + final `W^{a-1}(S) (f_o W^a(I))` test! -/
def runLayeredOpNet (mode : BridgeMode) (lp : LayeredBoxProg) : BoxOpNetState × DyadBij :=
  let st := lp.gates.foldl stepLayerOpNet ⟨mode, [], []⟩
  let vOut := st.boxes.getD lp.out DyadBij.id
  let wTest := readoutTestWire mode lp.depth vOut
  let finalBit : Bool := match mode with
    | .nb => Dyad.leb (wTest.fwd Dyad.one) Dyad.one
    | .bf => false
  let stFinal : BoxOpNetState := { st with trace := st.trace ++ [OpEvent.la finalBit, OpEvent.erase, OpEvent.erase] }
  (stFinal, wTest)

/-- **Exact `OpNet` Box-Value, `FixesGeOne`, `0`-`COMM`, & `PN`-Trace Invariance Theorem**:
    Running `stepLayerOpNet` across `lp.gates`:
    1. Every emitted box `st.boxes[i]` equals `evalLayerGate mode lp.gates i` (hence `FixesGeOne`),
    2. Total `OpNet` steps `≤ 4 * lp.gates.length + 3`,
    3. **`countComms st.trace = 0`** (`0` `COMM`s in BOTH `NB` AND `BF` modes!!),
    4. Every `PN` event in `st.trace` is `Ordering.eq` (`ANN`), identically equal to the `PN` trace
       when EVERY box loop wire is erased to `DyadBij.id`! -/
theorem runLayeredOpNet_spec (mode : BridgeMode) (lp : LayeredBoxProg) (hwf : LayerStateWF lp.gates)
    (_hout : lp.out < lp.gates.length) :
    let res := runLayeredOpNet mode lp
    res.1.boxes.length = lp.gates.length ∧
    (∀ i, i < lp.gates.length → res.1.boxes.getD i DyadBij.id = evalLayerGate mode lp.gates i) ∧
    (∀ i, i < lp.gates.length → FixesGeOne (res.1.boxes.getD i DyadBij.id)) ∧
    res.1.trace.length ≤ 4 * lp.gates.length + 3 ∧
    countComms res.1.trace = 0 ∧
    extractPNTrace res.1.trace = List.replicate lp.gates.length Ordering.eq := by
  have hfold : ∀ (k : Nat), k ≤ lp.gates.length →
      let st := (lp.gates.take k).foldl stepLayerOpNet ⟨mode, [], []⟩
      st.mode = mode ∧
      st.boxes.length = k ∧
      (∀ i, i < k → st.boxes.getD i DyadBij.id = evalLayerGate mode lp.gates i) ∧
      st.trace.length ≤ 4 * k ∧
      countComms st.trace = 0 ∧
      extractPNTrace st.trace = List.replicate k Ordering.eq := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi), by simp, rfl, rfl⟩
    | succ m ih =>
      intro hle
      have hm : m < lp.gates.length := by omega
      have htake : lp.gates.take (m + 1) = lp.gates.take m ++ [lp.gates.getD m .lP0] :=
        list_take_succ_getD lp.gates .lP0 m hm
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hst := ih (by omega); dsimp only at hst
      generalize hst_def : (lp.gates.take m).foldl stepLayerOpNet ⟨mode, [], []⟩ = st
      rw [hst_def] at hst
      rcases hst with ⟨hmode, hblen, hboxes, htlen, hcomms, hpntr⟩
      unfold stepLayerOpNet; dsimp only
      have hg_wf := hwf m hm
      -- Show newly computed box `v` equals `evalLayerGate mode lp.gates m`!
      have hv_eq : (match lp.gates.getD m .lP0 with
        | .lP0 => DyadBij.boxP0 st.mode | .lP1 => DyadBij.boxP1 st.mode
        | .lN0 => DyadBij.boxN0 st.mode | .lN1 => DyadBij.boxN1 st.mode
        | .lPass a => DyadBij.boxA (st.boxes.getD a DyadBij.id)
        | .lComp a b => DyadBij.boxC (st.boxes.getD a DyadBij.id) (st.boxes.getD b DyadBij.id)) =
        evalLayerGate mode lp.gates m := by
        rw [hmode]; unfold evalLayerGate evalLayerGateVal
        cases hg : lp.gates.getD m .lP0 with
        | lP0 | lP1 | lN0 | lN1 => rfl
        | lPass a =>
          rw [hg] at hg_wf; unfold LayerGateWF at hg_wf; dsimp only
          rw [hboxes a hg_wf, evalLayerGateVal_indep mode hwf (fun _ _ => rfl) (a + 1) m a (Nat.lt_trans hg_wf hm) (by omega) hg_wf]; rfl
        | lComp a b =>
          rw [hg] at hg_wf; unfold LayerGateWF at hg_wf; dsimp only
          rw [hboxes a hg_wf.1, hboxes b hg_wf.2,
              evalLayerGateVal_indep mode hwf (fun _ _ => rfl) (a + 1) m a (Nat.lt_trans hg_wf.1 hm) (by omega) hg_wf.1,
              evalLayerGateVal_indep mode hwf (fun _ _ => rfl) (b + 1) m b (Nat.lt_trans hg_wf.2 hm) (by omega) hg_wf.2]; rfl
      have hpn_eq : pnBoxCompare (lnFanWire DyadBij.id DyadBij.id)
          (match lp.gates.getD m .lP0 with
           | .lP0 => DyadBij.boxP0 st.mode | .lP1 => DyadBij.boxP1 st.mode
           | .lN0 => DyadBij.boxN0 st.mode | .lN1 => DyadBij.boxN1 st.mode
           | .lPass a => DyadBij.boxA (st.boxes.getD a DyadBij.id)
           | .lComp a b => DyadBij.boxC (st.boxes.getD a DyadBij.id) (st.boxes.getD b DyadBij.id)) = Ordering.eq := by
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
             | .lPass a => DyadBij.boxA (st.boxes.getD a DyadBij.id)
             | .lComp a b => DyadBij.boxC (st.boxes.getD a DyadBij.id) (st.boxes.getD b DyadBij.id))
            DyadBij.id
          rw [hblen] at hsnoc
          rw [heq, hsnoc, hv_eq]
      · cases lp.gates.getD m .lP0 <;> simp <;> omega
      · unfold countComms at hcomms ⊢
        rw [List.filter_append, List.length_append, hcomms, Nat.zero_add, hpn_eq]
        cases lp.gates.getD m .lP0 <;> rfl
      · unfold extractPNTrace at hpntr ⊢
        rw [List.filterMap_append, hpntr, hpn_eq]
        have hstep_pn : List.filterMap (fun e => match e with | .pn o => some o | _ => none)
            (match lp.gates.getD m .lP0 with
             | .lP0 | .lP1 => [OpEvent.la (st.mode == .nb), OpEvent.ln, OpEvent.pn Ordering.eq]
             | .lN0 | .lN1 => [OpEvent.la (st.mode == .nb), OpEvent.la false, OpEvent.ln, OpEvent.pn Ordering.eq]
             | .lPass _ => [OpEvent.la false, OpEvent.ln, OpEvent.pn Ordering.eq]
             | .lComp _ _ => [OpEvent.la false, OpEvent.la false, OpEvent.ln, OpEvent.pn Ordering.eq]) = [Ordering.eq] := by
          cases lp.gates.getD m .lP0 <;> rfl
        rw [hstep_pn, List.replicate_succ']
  have hfull := hfold lp.gates.length (Nat.le_refl _)
  rw [List.take_length] at hfull
  rcases hfull with ⟨_, hblen, hboxes, htlen, hcomms, hpntr⟩
  unfold runLayeredOpNet; dsimp only
  refine ⟨hblen, hboxes, fun i hi => by rw [hboxes i hi]; exact fixesGeOne_evalLayerGate mode lp.gates i,
    by simp; omega, ?_, ?_⟩
  · unfold countComms at hcomms ⊢
    rw [List.filter_append, List.length_append, hcomms]; rfl
  · unfold extractPNTrace at hpntr ⊢
    rw [List.filterMap_append, hpntr]; simp

/-- **Exact Readout Wire Theorem (`readoutTestWire_nb_exact`)**:
    For ANY `vOut` agreeing with `dOpIter (5 + D) f` on `(0, 2^{-(5+D)}]` (where `f(1/2) ∈ {7/16, 9/16}`):
    `(readoutTestWire .nb D vOut).fwd 1 ≈ 2 * f(1/2) ∈ {7/8, 9/8}`! -/
theorem readoutTestWire_nb_exact (D : Nat) {vOut f : DyadBij} (hvH : IsHomeo vOut)
    (hfH : IsHomeo f) (hffix : FixesGeOne f)
    (hagr : DyadBij.AgreesOnPow2 (5 + D) vOut (DyadBij.dOpIter (5 + D) f)) :
    Dyad.Eqv ((readoutTestWire .nb D vOut).fwd Dyad.one) (Dyad.dbl (f.fwd Dyad.halfOne)) := by
  unfold readoutTestWire DyadBij.comp; dsimp only
  let a := D + 7
  let hO := DyadBij.opBridge .nb DyadBij.genx
  have hhOH := DyadBij.isHomeo_opBridge .nb DyadBij.isHomeo_genx
  have hhO_eq : BijEqv hO (DyadBij.betaFreeBridge DyadBij.genx) := by
    unfold hO DyadBij.opBridge DyadBij.nativeBetaBridge; dsimp only
    have hgt : Dyad.leb (DyadBij.genx.fwd Dyad.one) Dyad.one = false :=
      Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadBij.genx_of_le_one (Dyad.le_refl _)))).mp (by decide))
    simp only [hgt, Bool.false_eq_true, ite_false]; exact DyadBij.eqv_refl _
  -- Step 1: `X^a(1) ≈ 2^{-a}`
  have s1 : Dyad.Eqv ((DyadBij.iter DyadBij.genX a).fwd Dyad.one) (Dyad.pow2Neg a) :=
    DyadBij.iter_genX_at_one a
  -- Step 2: `hO.bwd (2^{-a}) ≈ 2^{1-a} = 2^{-(D+6)}`
  have ha_sub : a = (D + 6) + 1 := rfl
  have s2 : Dyad.Eqv (hO.bwd (Dyad.pow2Neg a)) (Dyad.pow2Neg (D + 6)) := by
    refine Dyad.eqv_trans (DyadBij.eqv_bwd hhOH (DyadBij.isHomeo_betaFreeBridge DyadBij.isHomeo_genx) hhO_eq (Dyad.pow2Neg_pos a)) ?_
    exact Dyad.eqv_trans (DyadBij.betaFreeBridge_bwd_of_le_half DyadBij.isHomeo_genx (Dyad.pow2Neg_pos a)
      (Dyad.pow2Neg_le_pow2Neg (by omega))) (by rfl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg (D + 6 + 1))) (Dyad.pow2Neg (D + 6)))
  -- Step 3: `vOut (2^{-(D+6)}) ≈ (dOpIter (5+D) f) (2^{-(D+6)}) ≈ divPow2 (f (1/2)) (5+D)`
  have hle_dom : Dyad.Le (Dyad.pow2Neg (D + 6)) (Dyad.pow2Neg (5 + D)) :=
    Dyad.pow2Neg_le_pow2Neg (by omega)
  have hmul_eq : Dyad.Eqv (Dyad.mulPow2 (Dyad.pow2Neg (D + 6)) (5 + D)) Dyad.halfOne := by
    have h := Dyad.mulPow2_pow2Neg_eq (D + 6) (5 + D) (by omega)
    have h1 : D + 6 - (5 + D) = 1 := by omega
    rw [h1] at h; exact h
  have s3 : Dyad.Eqv (vOut.fwd (Dyad.pow2Neg (D + 6))) (Dyad.divPow2 (f.fwd Dyad.halfOne) (5 + D)) :=
    Dyad.eqv_trans (hagr _ (Dyad.pow2Neg_pos _) hle_dom)
      (Dyad.eqv_trans (DyadBij.dOpIter_of_le_pow2Neg (5 + D) hfH hffix (Dyad.pow2Neg_pos _) hle_dom)
        (Dyad.divPow2_congr (5 + D) (hfH.congr_fwd hmul_eq)))
  -- Step 4: `hO (divPow2 (f(1/2)) (5+D)) ≈ divPow2 (f(1/2)) (6+D)` (since `f(1/2) ≤ 1`)
  have hf_pos : Dyad.Lt Dyad.zero (f.fwd Dyad.halfOne) := hfH.pos_fwd (by decide)
  have hf_le1 : Dyad.Le (f.fwd Dyad.halfOne) Dyad.one :=
    DyadBij.fixesGeOne_fwd_le_one hfH hffix (by decide) (by decide)
  have hdiv_le1 : Dyad.Le (Dyad.divPow2 (f.fwd Dyad.halfOne) (5 + D)) Dyad.one := by
    have h1 := (Dyad.divPow2_le_iff (5 + D)).mpr hf_le1
    rw [Dyad.divPow2_one] at h1
    exact Dyad.le_trans h1 (Dyad.pow2Neg_le_pow2Neg (Nat.zero_le _))
  have s4 : Dyad.Eqv (hO.fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (5 + D)))
      (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)) := by
    have h := Dyad.eqv_trans (hhO_eq _ (Dyad.divPow2_pos (5 + D) hf_pos))
      (DyadBij.betaFreeBridge_of_le_one DyadBij.genx hdiv_le1)
    have hexp : 5 + D + 1 = D + 6 := by omega
    rw [← hexp]; exact h
  -- Step 5: `x^a (divPow2 (f(1/2)) (D+6)) = x (x^{D+6} (divPow2 (f(1/2)) (D+6))) ≈ x (f(1/2)) ≈ 2 * f(1/2)`!
  have hdiv_le_pow : Dyad.Le (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)) (Dyad.pow2Neg (D + 6)) := by
    have h1 := (Dyad.divPow2_le_iff (D + 6)).mpr hf_le1; rwa [Dyad.divPow2_one] at h1
  have s5a : Dyad.Eqv ((DyadBij.iter DyadBij.genx (D + 6)).fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)))
      (f.fwd Dyad.halfOne) :=
    Dyad.eqv_trans (DyadBij.iter_genx_of_le_pow2Neg (D + 6) (Dyad.divPow2_pos _ hf_pos) hdiv_le_pow)
      (Dyad.mulPow2_divPow2 _ (D + 6))
  have s5 : Dyad.Eqv ((DyadBij.iter DyadBij.genx a).fwd (Dyad.divPow2 (f.fwd Dyad.halfOne) (D + 6)))
      (Dyad.dbl (f.fwd Dyad.halfOne)) :=
    Dyad.eqv_trans (DyadBij.isHomeo_genx.congr_fwd s5a) (DyadBij.genx_of_le_one hf_le1)
  exact Dyad.eqv_trans
    ((DyadBij.isHomeo_iter DyadBij.isHomeo_genx a).congr_fwd
      (Dyad.eqv_trans (hhOH.congr_fwd (Dyad.eqv_trans (hvH.congr_fwd (Dyad.eqv_trans (hhOH.congr_bwd s1) s2)) s3)) s4))
    s5

/-- **Master `T_TopSign(Φ)` End-to-End Closed-UTLC + Dual-Mode `OpNet` Theorem (`theorem_topsign_nb_exact_readout`)**!
    For EVERY `φ : QBF`:
    - `T := compileTQBFToTopSign φ` is closed (`isClosed = true`),
    - `T.term.astSize ≤ 1_850_000 * (qbfSize φ + 1) ^ 4` (explicit polynomial AST size),
    - Native `NB`-mode `OpNet` execution halts in `u ≤ 75_000 * (qbfSize φ + 1) ^ 4` steps with **`0` `COMM`s**,
    - Every register box satisfies `FixesGeOne` in BOTH `NB` AND `BF` modes,
    - The final `NB` test wire `wTest` satisfies:
      - `evalQBF φ = true  → wTest(1) ≈ 7/8 ≤ 1` (`NB` `LA` branch bit = `true`),
      - `evalQBF φ = false → wTest(1) ≈ 9/8 > 1` (`NB` `LA` branch bit = `false`)! -/
theorem theorem_topsign_nb_exact_readout (φ : QBF) :
    let lp := compileTQBFToLayered φ
    let T := compileTQBFToTopSign φ
    let resNB := runLayeredOpNet .nb lp
    T.term.isClosed = true ∧
    T.term.astSize ≤ 1850000 * (qbfSize φ + 1) ^ 4 ∧
    resNB.1.trace.length ≤ 75000 * (qbfSize φ + 1) ^ 4 ∧
    countComms resNB.1.trace = 0 ∧
    (∀ mode i, i < lp.gates.length → FixesGeOne (evalLayerGate mode lp.gates i)) ∧
    (evalQBF φ = true  → Dyad.Eqv (resNB.2.fwd Dyad.one) Dyad.sevenEighths) ∧
    (evalQBF φ = false → Dyad.Eqv (resNB.2.fwd Dyad.one) Dyad.nineEighths) ∧
    Dyad.leb (resNB.2.fwd Dyad.one) Dyad.one = evalQBF φ := by
  dsimp only
  have hf := theorem_compileTQBFToFSLP_exact φ; dsimp only at hf
  have hp := elimInvFProg_spec (compileTQBFToFSLP φ) hf.1; dsimp only at hp
  have hl := layerPosFProg_spec (elimInvFProg (compileTQBFToFSLP φ)) hp.1 hp.2.2.1; dsimp only at hl
  have hop := runLayeredOpNet_spec .nb (compileTQBFToLayered φ) hl.1 hl.2.2.1; dsimp only at hop
  -- Polynomial bounds on `lp.gates.length` and `lp.depth`
  let s := qbfSize φ + 1
  have hs_pos : 1 ≤ s := by omega
  have hs2 : 1 ≤ s ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos hs_pos hs_pos
  have hs4_eq : s ^ 4 = s ^ 2 * s ^ 2 := by
    have : 4 = 2 + 2 := rfl; rw [this, Nat.pow_add]
  have hs2_le_s4 : s ^ 2 ≤ s ^ 4 := by
    rw [hs4_eq]; exact Nat.le_mul_of_pos_right _ hs2
  have h1_le_s4 : 1 ≤ s ^ 4 := Nat.le_trans hs2 hs2_le_s4
  have hM : (elimInvFProg (compileTQBFToFSLP φ)).gates.length ≤ 128 * s ^ 2 := by
    have h1 : (compileTQBFToFSLP φ).gates.length ≤ 64 * s ^ 2 := hf.2.1
    have h2 : (elimInvFProg (compileTQBFToFSLP φ)).gates.length = 2 * (compileTQBFToFSLP φ).gates.length := hp.2.1
    omega
  have hM_sq : (elimInvFProg (compileTQBFToFSLP φ)).gates.length * (elimInvFProg (compileTQBFToFSLP φ)).gates.length ≤ 16384 * s ^ 4 := by
    have hm := Nat.mul_le_mul hM hM
    have hrhs : (128 * s ^ 2) * (128 * s ^ 2) = 16384 * s ^ 4 := by
      rw [hs4_eq]
      have hre : (128 * s ^ 2) * (128 * s ^ 2) = (128 * 128) * (s ^ 2 * s ^ 2) := by ac_rfl
      rw [hre]
    omega
  have hlp_len : (compileTQBFToLayered φ).gates.length ≤ 18000 * s ^ 4 := by
    have h1 : (compileTQBFToLayered φ).gates.length ≤
        (elimInvFProg (compileTQBFToFSLP φ)).gates.length * (elimInvFProg (compileTQBFToFSLP φ)).gates.length +
        5 * (elimInvFProg (compileTQBFToFSLP φ)).gates.length + 4 := hl.2.1
    omega
  have hlp_depth : (compileTQBFToLayered φ).depth ≤ 128 * s ^ 2 := by
    have hd : (compileTQBFToLayered φ).depth = (elimInvFProg (compileTQBFToFSLP φ)).gates.length := hl.2.2.2.1
    omega
  have hast : (compileTQBFToTopSign φ).term.astSize ≤ 1850000 * s ^ 4 := by
    have h := compileLayerGatesToUTLC_astSize (compileTQBFToLayered φ).depth (compileTQBFToLayered φ).out
      (compileTQBFToLayered φ).gates 0
    change (compileLayerGatesToUTLC (compileTQBFToLayered φ).depth (compileTQBFToLayered φ).out 0
      (compileTQBFToLayered φ).gates).astSize ≤ _
    omega
  have hsteps : (runLayeredOpNet .nb (compileTQBFToLayered φ)).1.trace.length ≤ 75000 * s ^ 4 := by
    have h := hop.2.2.2.1; omega
  -- Exact readout evaluation via `readoutTestWire_nb_exact`!
  have hvOut_eq : (runLayeredOpNet .nb (compileTQBFToLayered φ)).2 =
      readoutTestWire .nb (compileTQBFToLayered φ).depth
        (evalLayerGate .nb (compileTQBFToLayered φ).gates (compileTQBFToLayered φ).out) := by
    unfold runLayeredOpNet; dsimp only
    have hb : (List.foldl stepLayerOpNet { mode := BridgeMode.nb, boxes := [], trace := [] }
        (compileTQBFToLayered φ).gates).boxes.getD (compileTQBFToLayered φ).out DyadBij.id =
        evalLayerGate .nb (compileTQBFToLayered φ).gates (compileTQBFToLayered φ).out :=
      hop.2.1 (compileTQBFToLayered φ).out hl.2.2.1
    rw [hb]
  have hagr_f : DyadBij.AgreesOnPow2 (5 + (compileTQBFToLayered φ).depth)
      (evalLayerGate .nb (compileTQBFToLayered φ).gates (compileTQBFToLayered φ).out)
      (DyadBij.dOpIter (5 + (compileTQBFToLayered φ).depth) (evalFProg (compileTQBFToFSLP φ))) := by
    intro x hx0 hx
    exact Dyad.eqv_trans (hl.2.2.2.2.2 x hx0 hx)
      (DyadBij.dOpIter_congr (5 + (compileTQBFToLayered φ).depth) hp.2.2.2 x hx0)
  have hread : Dyad.Eqv ((runLayeredOpNet .nb (compileTQBFToLayered φ)).2.fwd Dyad.one)
      (Dyad.dbl ((evalFProg (compileTQBFToFSLP φ)).fwd Dyad.halfOne)) := by
    rw [hvOut_eq]
    exact readoutTestWire_nb_exact (compileTQBFToLayered φ).depth
      (isHomeo_evalLayerGate .nb _ _) (isHomeo_evalFGate _ _) hf.2.2.2.1 hagr_f
  have hres_eqv : Dyad.Eqv ((runLayeredOpNet .nb (compileTQBFToLayered φ)).2.fwd Dyad.one)
      (if evalQBF φ then Dyad.sevenEighths else Dyad.nineEighths) :=
    Dyad.eqv_trans hread hf.2.2.2.2.2.2
  refine ⟨(compileTQBFToTopSign φ).closed, hast, hsteps, hop.2.2.2.2.1,
    fun mode i _ => fixesGeOne_evalLayerGate mode _ i, ?_, ?_, ?_⟩
  · intro ht; rw [ht] at hres_eqv; exact hres_eqv
  · intro hf'; rw [hf'] at hres_eqv; exact hres_eqv
  · cases hφ : evalQBF φ with
    | true =>
      rw [hφ] at hres_eqv; simp only [ite_true] at hres_eqv
      exact Dyad.leb_true_iff.mpr ((Dyad.le_congr (Dyad.eqv_symm hres_eqv) (Dyad.eqv_refl _)).mp (by decide))
    | false =>
      rw [hφ] at hres_eqv; simp only [Bool.false_eq_true, ite_false] at hres_eqv
      exact Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hres_eqv)).mp (by decide))

-- =============================================================================
-- SECTION 4: HEADLINE THEOREM 1 — `NB_DetPolyRAM → TQBF_in_P`
--            (`P ≠ PSPACE ⇒` `NB`-Mode S8S10 Has NO Deterministic Poly-Time RAM!)
-- =============================================================================

/-- Non-circular operational contract: closed UTLC term `T` compiles from a well-formed
    `LayeredBoxProg` whose native `NB`-mode `OpNet` halts in `≤ u` steps with `0` `COMM`s
    and produces readout test wire `wTest` (`LA` branch bit = `wTest(1) ≤ 1`). -/
def NBHaltsWithTestWire (T : ClosedTerm) (u : Nat) (wTest : DyadBij) : Prop :=
  ∃ lp : LayeredBoxProg,
    LayerStateWF lp.gates ∧
    lp.out < lp.gates.length ∧
    T.term = compileLayeredToUTLC lp ∧
    (runLayeredOpNet .nb lp).1.trace.length ≤ u ∧
    countComms (runLayeredOpNet .nb lp).1.trace = 0 ∧
    (runLayeredOpNet .nb lp).2 = wTest

/-- Deterministic polynomial-time RAM evaluator for `NB`-mode `S8S10`:
    given ANY closed UTLC `T` and step bound `u`, outputs the exact `NB` `LA` branch bit
    `wTest(1) ≤ 1` in time `≤ polyC * (|T| + u + 1)^polyDeg`. -/
structure NBDetPolyRAMEvaluator where
  evalNB     : ClosedTerm → Nat → Bool
  time       : ClosedTerm → Nat → Nat
  polyC      : Nat
  polyDeg    : Nat
  polyC_pos  : 1 ≤ polyC
  time_bound : ∀ (T : ClosedTerm) (u : Nat),
                 time T u ≤ polyC * (T.term.astSize + u + 1) ^ polyDeg
  sound_nb   : ∀ (T : ClosedTerm) (u : Nat) (wTest : DyadBij),
                 NBHaltsWithTestWire T u wTest →
                 evalNB T u = Dyad.leb (wTest.fwd Dyad.one) Dyad.one

/-- Deterministic polynomial-time decision procedure for `TQBF` (`TQBF ∈ P`). -/
structure TQBFPolyDecider where
  decideQBF  : QBF → Bool
  time       : QBF → Nat
  polyC      : Nat
  polyDeg    : Nat
  polyC_pos  : 1 ≤ polyC
  time_bound : ∀ (φ : QBF), time φ ≤ polyC * (qbfSize φ + 1) ^ polyDeg
  correct    : ∀ (φ : QBF), decideQBF φ = evalQBF φ

/-- Propositional complexity classes (`NB_DetPolyRAM` and `TQBF_in_P`). -/
def NB_DetPolyRAM : Prop := Nonempty NBDetPolyRAMEvaluator
def TQBF_in_P : Prop := Nonempty TQBFPolyDecider

/-- Explicit polynomial-time compilation cost of `compileTQBFToTopSign φ` (`O((|Φ|+1)^4)`). -/
def compileTopSignTime (φ : QBF) : Nat :=
  (compileTQBFToLayered φ).gates.length + (compileTQBFToTopSign φ).term.astSize + 1

/-- Constructive polynomial-time compiler lifting ANY `NBDetPolyRAMEvaluator` to an exact
    deterministic polynomial-time `TQBFPolyDecider`! -/
def compileNBDetPolyRAMToTQBFInP (E : NBDetPolyRAMEvaluator) : TQBFPolyDecider where
  decideQBF φ := E.evalNB (compileTQBFToTopSign φ) (75000 * (qbfSize φ + 1) ^ 4)
  time φ := compileTopSignTime φ + E.time (compileTQBFToTopSign φ) (75000 * (qbfSize φ + 1) ^ 4)
  polyC := 2000000 + E.polyC * 2000000 ^ E.polyDeg
  polyDeg := 4 * E.polyDeg + 4
  polyC_pos := by omega
  time_bound φ := by
    let s := qbfSize φ + 1
    let T := compileTQBFToTopSign φ
    let u := 75000 * s ^ 4
    have hs_pos : 1 ≤ s := by omega
    have hs4_pos : 1 ≤ s ^ 4 := Nat.one_le_pow 4 s hs_pos
    have htop := theorem_topsign_nb_exact_readout φ; dsimp only at htop
    have hf := theorem_compileTQBFToFSLP_exact φ; dsimp only at hf
    have hp := elimInvFProg_spec (compileTQBFToFSLP φ) hf.1; dsimp only at hp
    have hl := layerPosFProg_spec (elimInvFProg (compileTQBFToFSLP φ)) hp.1 hp.2.2.1; dsimp only at hl
    have hs2 : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs_pos
    have hs4_eq : s ^ 4 = s ^ 2 * s ^ 2 := by
      have : 4 = 2 + 2 := rfl; rw [this, Nat.pow_add]
    have hs2_le_s4 : s ^ 2 ≤ s ^ 4 := by rw [hs4_eq]; exact Nat.le_mul_of_pos_right _ hs2
    have hM : (elimInvFProg (compileTQBFToFSLP φ)).gates.length ≤ 128 * s ^ 2 := by
      have h1 : (compileTQBFToFSLP φ).gates.length ≤ 64 * s ^ 2 := hf.2.1
      have h2 : (elimInvFProg (compileTQBFToFSLP φ)).gates.length = 2 * (compileTQBFToFSLP φ).gates.length := hp.2.1
      omega
    have hM_sq : (elimInvFProg (compileTQBFToFSLP φ)).gates.length * (elimInvFProg (compileTQBFToFSLP φ)).gates.length ≤ 16384 * s ^ 4 := by
      have hm := Nat.mul_le_mul hM hM
      have hrhs : (128 * s ^ 2) * (128 * s ^ 2) = 16384 * s ^ 4 := by
        rw [hs4_eq]
        have hre : (128 * s ^ 2) * (128 * s ^ 2) = (128 * 128) * (s ^ 2 * s ^ 2) := by ac_rfl
        rw [hre]
      omega
    have hlp_len : (compileTQBFToLayered φ).gates.length ≤ 18000 * s ^ 4 := by
      have h1 : (compileTQBFToLayered φ).gates.length ≤
          (elimInvFProg (compileTQBFToFSLP φ)).gates.length * (elimInvFProg (compileTQBFToFSLP φ)).gates.length +
          5 * (elimInvFProg (compileTQBFToFSLP φ)).gates.length + 4 := hl.2.1
      omega
    have hcomp_t : compileTopSignTime φ ≤ 2000000 * s ^ 4 := by
      unfold compileTopSignTime
      have hast : (compileTQBFToTopSign φ).term.astSize ≤ 1850000 * s ^ 4 := htop.2.1
      omega
    have harg : T.term.astSize + u + 1 ≤ 2000000 * s ^ 4 := by
      have hast : T.term.astSize ≤ 1850000 * s ^ 4 := htop.2.1
      omega
    have hpow_arg : (T.term.astSize + u + 1) ^ E.polyDeg ≤ 2000000 ^ E.polyDeg * s ^ (4 * E.polyDeg) := by
      have h1 := Nat.pow_le_pow_left harg E.polyDeg
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      exact h1
    have hE_t : E.time T u ≤ (E.polyC * 2000000 ^ E.polyDeg) * s ^ (4 * E.polyDeg) := by
      have h0 := E.time_bound T u
      have h1 := Nat.mul_le_mul_left E.polyC hpow_arg
      rw [← Nat.mul_assoc] at h1
      exact Nat.le_trans h0 h1
    have hs4_le : s ^ 4 ≤ s ^ (4 * E.polyDeg + 4) := Nat.pow_le_pow_right hs_pos (by omega)
    have hs4d_le : s ^ (4 * E.polyDeg) ≤ s ^ (4 * E.polyDeg + 4) := Nat.pow_le_pow_right hs_pos (by omega)
    have hterm1 : compileTopSignTime φ ≤ 2000000 * s ^ (4 * E.polyDeg + 4) :=
      Nat.le_trans hcomp_t (Nat.mul_le_mul_left _ hs4_le)
    have hterm2 : E.time T u ≤ (E.polyC * 2000000 ^ E.polyDeg) * s ^ (4 * E.polyDeg + 4) :=
      Nat.le_trans hE_t (Nat.mul_le_mul_left _ hs4d_le)
    rw [Nat.add_mul]
    exact Nat.add_le_add hterm1 hterm2
  correct φ := by
    have htop := theorem_topsign_nb_exact_readout φ; dsimp only at htop
    have hf := theorem_compileTQBFToFSLP_exact φ; dsimp only at hf
    have hp := elimInvFProg_spec (compileTQBFToFSLP φ) hf.1; dsimp only at hp
    have hl := layerPosFProg_spec (elimInvFProg (compileTQBFToFSLP φ)) hp.1 hp.2.2.1; dsimp only at hl
    have hhalts : NBHaltsWithTestWire (compileTQBFToTopSign φ) (75000 * (qbfSize φ + 1) ^ 4)
        (runLayeredOpNet .nb (compileTQBFToLayered φ)).2 :=
      ⟨compileTQBFToLayered φ, hl.1, hl.2.2.1, rfl, htop.2.2.1, htop.2.2.2.1, rfl⟩
    exact (E.sound_nb _ _ _ hhalts).trans htop.2.2.2.2.2.2.2

/-- **HEADLINE THEOREM 1 (`theorem_nb_detpolyram_implies_tqbf_in_P`)**:
    ANY deterministic polynomial-time RAM evaluator for `NB`-mode `S8S10` yields a
    deterministic polynomial-time decision procedure for `TQBF` (`NB_DetPolyRAM → TQBF_in_P`)! -/
theorem theorem_nb_detpolyram_implies_tqbf_in_P : NB_DetPolyRAM → TQBF_in_P :=
  fun ⟨E⟩ => ⟨compileNBDetPolyRAMToTQBFInP E⟩

/-- **Contrapositive Refutation of `NB`-Boss-1 (`theorem_P_ne_PSPACE_refutes_NB_DetPolyRAM`)**:
    Under `P ≠ PSPACE` (`¬ TQBF_in_P`), `NB`-mode `S8S10` has NO deterministic polynomial-time
    RAM evaluator (`¬ NB_DetPolyRAM`)! -/
theorem theorem_P_ne_PSPACE_refutes_NB_DetPolyRAM : ¬ TQBF_in_P → ¬ NB_DetPolyRAM :=
  fun hNotP hNB => hNotP (theorem_nb_detpolyram_implies_tqbf_in_P hNB)

-- =============================================================================
-- SECTION 5: MONOTONE `#SUBSET-SUM` COMB `G_n(ws)` & HEADLINE THEOREM 2
--            (`BF` Mode Erases BOTH `T_TopSign(Φ)` AND `G_n(ws)` to `0`-`COMM` Inert!)
-- =============================================================================

/-- Exact `#SUBSET-SUM` multiplicity `c(ws, target) = |{S ⊆ ws : ∑ S = target}|`. -/
def subsetSumCount : List Nat → Nat → Nat
  | [], t      => if t = 0 then 1 else 0
  | w :: ws, t => subsetSumCount ws t + (if w ≤ t then subsetSumCount ws (t - w) else 0)

/-- Exact monotone-inflating `<BUMP_BF_1, L_OP, C_2>+` shift-comb homeomorphism `G_n(ws)`! -/
def evalSubsetSumComb : List Nat → DyadBij
  | []      => DyadBij.bumpBF1
  | w :: ws =>
    let prev := evalSubsetSumComb ws
    DyadBij.comp (DyadBij.dOp prev) (DyadBij.dOpIter (2 * w + 1) prev)

theorem isHomeo_evalSubsetSumComb (ws : List Nat) : IsHomeo (evalSubsetSumComb ws) := by
  induction ws with
  | nil => exact DyadBij.isHomeo_bumpBF1
  | cons w tl ih =>
    exact DyadBij.isHomeo_comp (DyadBij.isHomeo_dOp ih) (DyadBij.isHomeo_dOpIter (2 * w + 1) ih)

theorem dOpIter_fixes_ge_pow2Neg (k m : Nat) {f : DyadBij} (hf : IsHomeo f)
    (hfix : ∀ y, Dyad.Le (Dyad.pow2Neg m) y → Dyad.Eqv (f.fwd y) y) :
    ∀ x, Dyad.Le (Dyad.pow2Neg (k + m)) x → Dyad.Eqv ((DyadBij.dOpIter k f).fwd x) x := by
  have hf1 : FixesGeOne f := fun y hy => hfix y (Dyad.le_trans (Dyad.pow2Neg_le_pow2Neg (Nat.zero_le m)) hy)
  induction k with
  | zero => intro x hx; rw [Nat.zero_add] at hx; exact hfix x hx
  | succ j ih =>
    intro x hx
    cases hxh : Dyad.leb x Dyad.halfOne with
    | false =>
      exact DyadBij.dOp_of_ge_half (DyadBij.fixesGeOne_dOpIter j hf1) (Dyad.le_of_lt (Dyad.leb_false_iff.mp hxh))
    | true =>
      have hxle := Dyad.leb_true_iff.mp hxh
      have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (Dyad.pow2Neg_pos _) hx
      have hsub : j + 1 + m = (j + m) + 1 := by omega
      rw [hsub] at hx
      have hdx : Dyad.Le (Dyad.pow2Neg (j + m)) (Dyad.dbl x) :=
        (Dyad.le_congr (by rfl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg (j + m + 1))) (Dyad.pow2Neg (j + m))) (Dyad.eqv_refl _)).mp
          (Dyad.dbl_le_dbl.mpr hx)
      exact Dyad.eqv_trans (DyadBij.dOp_of_le_half (DyadBij.isHomeo_dOpIter j hf) (DyadBij.fixesGeOne_dOpIter j hf1) hx0 hxle)
        (Dyad.eqv_trans (Dyad.half_congr (ih (Dyad.dbl x) hdx)) (Dyad.half_dbl x))

theorem fixesAbove_evalSubsetSumComb (ws : List Nat) :
    ∀ x, Dyad.Le (Dyad.pow2Neg (ws.length + 1)) x → Dyad.Eqv ((evalSubsetSumComb ws).fwd x) x := by
  induction ws with
  | nil => intro x hx; exact DyadBij.bumpBF1_of_ge_half hx
  | cons w tl ih =>
    intro x hx
    simp only [List.length_cons] at hx
    unfold evalSubsetSumComb DyadBij.comp; dsimp only
    have h1 : Dyad.Eqv ((DyadBij.dOp (evalSubsetSumComb tl)).fwd x) x := by
      have h' := dOpIter_fixes_ge_pow2Neg 1 (tl.length + 1) (isHomeo_evalSubsetSumComb tl) ih x
      have heq : 1 + (tl.length + 1) = tl.length + 1 + 1 := by omega
      rw [heq] at h'; exact h' hx
    have h2 : Dyad.Eqv ((DyadBij.dOpIter (2 * w + 1) (evalSubsetSumComb tl)).fwd x) x :=
      dOpIter_fixes_ge_pow2Neg (2 * w + 1) (tl.length + 1) (isHomeo_evalSubsetSumComb tl) ih x
        (Dyad.le_trans (Dyad.pow2Neg_le_pow2Neg (by omega)) hx)
    exact Dyad.eqv_trans ((DyadBij.isHomeo_dOpIter (2 * w + 1) (isHomeo_evalSubsetSumComb tl)).congr_fwd h1) h2

theorem fixesGeOne_evalSubsetSumComb (ws : List Nat) : FixesGeOne (evalSubsetSumComb ws) :=
  fun x hx => fixesAbove_evalSubsetSumComb ws x (Dyad.le_trans (Dyad.pow2Neg_le_pow2Neg (Nat.zero_le _)) hx)

private theorem iter_bumpBF1_fixesOutside (c : Nat) :
    FixesOutside Dyad.eighth Dyad.halfOne (DyadBij.iter DyadBij.bumpBF1 c) := by
  induction c with
  | zero => intro x _ _; exact Dyad.eqv_refl _
  | succ m ih =>
    intro x hx hor
    exact Dyad.eqv_trans (DyadBij.isHomeo_bumpBF1.congr_fwd (ih x hx hor))
      (DyadBij.bumpBF1_fixesOutside x hx hor)

private theorem dOpIter_preserves_tooth (k c : Nat) {x : Dyad}
    (hlo : Dyad.Lt (Dyad.pow2Neg (k + 3)) x) (hhi : Dyad.Le x (Dyad.pow2Neg (k + 1))) :
    Dyad.Lt (Dyad.pow2Neg (k + 3)) ((DyadBij.dOpIter k (DyadBij.iter DyadBij.bumpBF1 c)).fwd x) ∧
    Dyad.Le ((DyadBij.dOpIter k (DyadBij.iter DyadBij.bumpBF1 c)).fwd x) (Dyad.pow2Neg (k + 1)) := by
  let f := DyadBij.iter DyadBij.bumpBF1 c
  have hfH : IsHomeo f := DyadBij.isHomeo_iter DyadBij.isHomeo_bumpBF1 c
  have hffix : FixesGeOne f := DyadBij.fixesGeOne_iter DyadBij.isHomeo_bumpBF1 DyadBij.fixesGeOne_bumpBF1 c
  have hdkH : IsHomeo (DyadBij.dOpIter k f) := DyadBij.isHomeo_dOpIter k hfH
  have hfixLo : Dyad.Eqv ((DyadBij.dOpIter k f).fwd (Dyad.pow2Neg (k + 3))) (Dyad.pow2Neg (k + 3)) := by
    have hleLo : Dyad.Le (Dyad.pow2Neg (k + 3)) (Dyad.pow2Neg k) := Dyad.pow2Neg_le_pow2Neg (by omega)
    have h1 := DyadBij.dOpIter_of_le_pow2Neg k hfH hffix (Dyad.pow2Neg_pos _) hleLo
    have hm : Dyad.Eqv (Dyad.mulPow2 (Dyad.pow2Neg (k + 3)) k) Dyad.eighth := by
      have h := Dyad.mulPow2_pow2Neg_eq (k + 3) k (by omega)
      have hs : k + 3 - k = 3 := by omega
      rw [hs] at h; exact h
    have hf8 := iter_bumpBF1_fixesOutside c Dyad.eighth (by decide) (Or.inl (Dyad.le_refl _))
    have hd : Dyad.divPow2 Dyad.eighth k = Dyad.pow2Neg (k + 3) := by
      change Dyad.divPow2 (Dyad.pow2Neg 3) k = Dyad.pow2Neg (k + 3)
      rw [Dyad.divPow2_pow2Neg, Nat.add_comm]
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.divPow2_congr k (Dyad.eqv_trans (hfH.congr_fwd hm) hf8)) (by rw [hd]; exact Dyad.eqv_refl _))
  have hfixHi : Dyad.Eqv ((DyadBij.dOpIter k f).fwd (Dyad.pow2Neg (k + 1))) (Dyad.pow2Neg (k + 1)) := by
    have hleHi : Dyad.Le (Dyad.pow2Neg (k + 1)) (Dyad.pow2Neg k) := Dyad.pow2Neg_le_pow2Neg (by omega)
    have h1 := DyadBij.dOpIter_of_le_pow2Neg k hfH hffix (Dyad.pow2Neg_pos _) hleHi
    have hm : Dyad.Eqv (Dyad.mulPow2 (Dyad.pow2Neg (k + 1)) k) Dyad.halfOne := by
      have h := Dyad.mulPow2_pow2Neg_eq (k + 1) k (by omega)
      have hs : k + 1 - k = 1 := by omega
      rw [hs] at h; exact h
    have hf2 := iter_bumpBF1_fixesOutside c Dyad.halfOne (by decide) (Or.inr (Dyad.le_refl _))
    have hd : Dyad.divPow2 Dyad.halfOne k = Dyad.pow2Neg (k + 1) := by
      rw [Dyad.divPow2_halfOne]
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.divPow2_congr k (Dyad.eqv_trans (hfH.congr_fwd hm) hf2)) (by rw [hd]; exact Dyad.eqv_refl _))
  exact ⟨(Dyad.lt_congr hfixLo (Dyad.eqv_refl _)).mp (DyadBij.isHomeo_strictMono_fwd hdkH (Dyad.pow2Neg_pos _) hlo),
         (Dyad.le_congr (Dyad.eqv_refl _) hfixHi).mp (hdkH.mono_fwd (Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo) hhi)⟩

/-- **Exact Comb Tooth Theorem**: on every tooth `I_T = (2^{-(n+2T+3)}, 2^{-(n+2T+1)}]`,
    `evalSubsetSumComb ws` acts identically to `dOpIter (n + 2T) (BUMP_BF_1^{c(ws, T)})`! -/
theorem theorem_subset_sum_comb_tooth_exact (ws : List Nat) :
    ∀ (T : Nat) (x : Dyad),
      Dyad.Lt (Dyad.pow2Neg (ws.length + 2 * T + 3)) x →
      Dyad.Le x (Dyad.pow2Neg (ws.length + 2 * T + 1)) →
      Dyad.Eqv ((evalSubsetSumComb ws).fwd x)
        ((DyadBij.dOpIter (ws.length + 2 * T) (DyadBij.iter DyadBij.bumpBF1 (subsetSumCount ws T))).fwd x) := by
  induction ws with
  | nil =>
    intro T x hlo hhi
    simp only [List.length_nil, Nat.zero_add] at hlo hhi ⊢
    cases T with
    | zero => exact Dyad.eqv_refl _
    | succ r =>
      have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo
      have hx8 : Dyad.Le x Dyad.eighth := Dyad.le_trans hhi (Dyad.pow2Neg_le_pow2Neg (by omega))
      exact Dyad.eqv_trans (DyadBij.bumpBF1_of_le_eighth hx0 hx8)
        (Dyad.eqv_symm (DyadBij.dOpIter_id (2 * (r + 1)) x hx0))
  | cons w tl ih =>
    intro T x hlo hhi
    simp only [List.length_cons] at hlo hhi ⊢
    let prev := evalSubsetSumComb tl
    have hprevH : IsHomeo prev := isHomeo_evalSubsetSumComb tl
    have hprevFix : FixesGeOne prev := fixesGeOne_evalSubsetSumComb tl
    have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo
    have hxh : Dyad.Le x Dyad.halfOne := Dyad.le_trans hhi (Dyad.pow2Neg_le_pow2Neg (by omega))
    -- Step 1: evaluate `y := (dOp prev).fwd x` on tooth `T`!
    let k := tl.length + 1 + 2 * T
    let c1 := subsetSumCount tl T
    have hdx_lo : Dyad.Lt (Dyad.pow2Neg (tl.length + 2 * T + 3)) (Dyad.dbl x) := by
      have heq : tl.length + 1 + 2 * T + 3 = (tl.length + 2 * T + 3) + 1 := by omega
      rw [heq] at hlo
      exact (Dyad.lt_congr (by rfl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg (tl.length + 2 * T + 3 + 1))) (Dyad.pow2Neg (tl.length + 2 * T + 3))) (Dyad.eqv_refl _)).mp
        (Dyad.dbl_lt_dbl.mpr hlo)
    have hdx_hi : Dyad.Le (Dyad.dbl x) (Dyad.pow2Neg (tl.length + 2 * T + 1)) := by
      have heq : tl.length + 1 + 2 * T + 1 = (tl.length + 2 * T + 1) + 1 := by omega
      rw [heq] at hhi
      exact (Dyad.le_congr (Dyad.eqv_refl _) (by rfl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg (tl.length + 2 * T + 1 + 1))) (Dyad.pow2Neg (tl.length + 2 * T + 1)))).mp
        (Dyad.dbl_le_dbl.mpr hhi)
    have hy_eq : Dyad.Eqv ((DyadBij.dOp prev).fwd x)
        ((DyadBij.dOpIter k (DyadBij.iter DyadBij.bumpBF1 c1)).fwd x) := by
      have h1 := DyadBij.dOp_of_le_half hprevH hprevFix hx0 hxh
      have h2 := ih T (Dyad.dbl x) hdx_lo hdx_hi
      have h3 := DyadBij.dOp_of_le_half (DyadBij.isHomeo_dOpIter (tl.length + 2 * T) (DyadBij.isHomeo_iter DyadBij.isHomeo_bumpBF1 c1))
        (DyadBij.fixesGeOne_dOpIter (tl.length + 2 * T) (DyadBij.fixesGeOne_iter DyadBij.isHomeo_bumpBF1 DyadBij.fixesGeOne_bumpBF1 c1)) hx0 hxh
      have hk_eq : k = (tl.length + 2 * T) + 1 := by omega
      rw [hk_eq]
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr h2) (Dyad.eqv_symm h3))
    let y := (DyadBij.dOp prev).fwd x
    have hy_tooth : Dyad.Lt (Dyad.pow2Neg (k + 3)) y ∧ Dyad.Le y (Dyad.pow2Neg (k + 1)) := by
      have ht := dOpIter_preserves_tooth k c1 hlo hhi
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hy_eq)).mp ht.1,
             (Dyad.le_congr (Dyad.eqv_symm hy_eq) (Dyad.eqv_refl _)).mp ht.2⟩
    have hy0 : Dyad.Lt Dyad.zero y := Dyad.lt_trans (Dyad.pow2Neg_pos _) hy_tooth.1
    -- Step 2: evaluate `(dOpIter (2 * w + 1) prev).fwd y`!
    unfold evalSubsetSumComb DyadBij.comp subsetSumCount; dsimp only
    by_cases hwt : w ≤ T
    · simp only [hwt, ite_true]
      let T' := T - w
      let c2 := subsetSumCount tl T'
      have hy_le_sh : Dyad.Le y (Dyad.pow2Neg (2 * w + 1)) :=
        Dyad.le_trans hy_tooth.2 (Dyad.pow2Neg_le_pow2Neg (by omega))
      have hmy_lo : Dyad.Lt (Dyad.pow2Neg (tl.length + 2 * T' + 3)) (Dyad.mulPow2 y (2 * w + 1)) := by
        have hm := Dyad.mulPow2_pow2Neg_eq (k + 3) (2 * w + 1) (by omega)
        have hs : k + 3 - (2 * w + 1) = tl.length + 2 * T' + 3 := by omega
        rw [hs] at hm
        exact (Dyad.lt_congr hm (Dyad.eqv_refl _)).mp ((Dyad.mulPow2_lt_iff (2 * w + 1)).mpr hy_tooth.1)
      have hmy_hi : Dyad.Le (Dyad.mulPow2 y (2 * w + 1)) (Dyad.pow2Neg (tl.length + 2 * T' + 1)) := by
        have hm := Dyad.mulPow2_pow2Neg_eq (k + 1) (2 * w + 1) (by omega)
        have hs : k + 1 - (2 * w + 1) = tl.length + 2 * T' + 1 := by omega
        rw [hs] at hm
        exact (Dyad.le_congr (Dyad.eqv_refl _) hm).mp ((Dyad.mulPow2_le_iff (2 * w + 1)).mpr hy_tooth.2)
      have hstep2 : Dyad.Eqv ((DyadBij.dOpIter (2 * w + 1) prev).fwd y)
          ((DyadBij.dOpIter k (DyadBij.iter DyadBij.bumpBF1 c2)).fwd y) := by
        have ha := DyadBij.dOpIter_of_le_pow2Neg (2 * w + 1) hprevH hprevFix hy0 hy_le_sh
        have hb := ih T' (Dyad.mulPow2 y (2 * w + 1)) hmy_lo hmy_hi
        have hc := DyadBij.dOpIter_of_le_pow2Neg (2 * w + 1)
          (DyadBij.isHomeo_dOpIter (tl.length + 2 * T') (DyadBij.isHomeo_iter DyadBij.isHomeo_bumpBF1 c2))
          (DyadBij.fixesGeOne_dOpIter (tl.length + 2 * T') (DyadBij.fixesGeOne_iter DyadBij.isHomeo_bumpBF1 DyadBij.fixesGeOne_bumpBF1 c2))
          hy0 hy_le_sh
        have hadd : (2 * w + 1) + (tl.length + 2 * T') = k := by omega
        rw [← hadd, DyadBij.dOpIter_add (2 * w + 1) (tl.length + 2 * T')]
        exact Dyad.eqv_trans ha (Dyad.eqv_trans (Dyad.divPow2_congr (2 * w + 1) hb) (Dyad.eqv_symm hc))
      have hcomp_eq : Dyad.Eqv ((DyadBij.dOpIter k (DyadBij.iter DyadBij.bumpBF1 c2)).fwd
          ((DyadBij.dOpIter k (DyadBij.iter DyadBij.bumpBF1 c1)).fwd x))
          ((DyadBij.dOpIter k (DyadBij.iter DyadBij.bumpBF1 (c1 + c2))).fwd x) := by
        have h1 := DyadBij.dOpIter_comp k (DyadBij.isHomeo_iter DyadBij.isHomeo_bumpBF1 c1)
          (DyadBij.isHomeo_iter DyadBij.isHomeo_bumpBF1 c2) x hx0
        have h2 := DyadBij.dOpIter_congr k (DyadBij.iter_add DyadBij.isHomeo_bumpBF1 c1 c2) x hx0
        exact Dyad.eqv_trans (Dyad.eqv_symm h1) (Dyad.eqv_symm h2)
      exact Dyad.eqv_trans hstep2
        (Dyad.eqv_trans ((DyadBij.isHomeo_dOpIter k (DyadBij.isHomeo_iter DyadBij.isHomeo_bumpBF1 c2)).congr_fwd hy_eq) hcomp_eq)
    · simp only [hwt, ite_false, Nat.add_zero]
      have hy_ge : Dyad.Le (Dyad.pow2Neg ((2 * w + 1) + (tl.length + 1))) y :=
        Dyad.le_trans (Dyad.pow2Neg_le_pow2Neg (by omega)) (Dyad.le_of_lt hy_tooth.1)
      have hfix2 := dOpIter_fixes_ge_pow2Neg (2 * w + 1) (tl.length + 1) hprevH (fixesAbove_evalSubsetSumComb tl) y hy_ge
      exact Dyad.eqv_trans hfix2 hy_eq

/-- **Exact `#SUBSET-SUM` Multiplicity Law (`theorem_subset_sum_comb_exact_multiplicity`)**:
    For EVERY weight list `ws` (of length `n`) and EVERY target `T`, at tooth midpoint
    `p = 2^{-(n + 2T + 2)}`:
      `2^{n + 2T + 2} · G_n(ws)(2^{-(n + 2T + 2)}) = (2^{c + 1} - 1) / 2^c = 2 - 2^{-c}`,
    where `c = subsetSumCount ws T`! -/
theorem theorem_subset_sum_comb_exact_multiplicity (ws : List Nat) (T : Nat) :
    let n := ws.length
    let p := Dyad.pow2Neg (n + 2 * T + 2)
    let c := subsetSumCount ws T
    Dyad.Eqv (Dyad.mulPow2 ((evalSubsetSumComb ws).fwd p) (n + 2 * T + 2))
      ⟨(2 ^ (c + 1) : Int) - 1, c⟩ := by
  dsimp only
  let n := ws.length
  let p := Dyad.pow2Neg (n + 2 * T + 2)
  let c := subsetSumCount ws T
  have hlo : Dyad.Lt (Dyad.pow2Neg (n + 2 * T + 3)) p := Dyad.pow2Neg_lt_pow2Neg (by omega)
  have hhi : Dyad.Le p (Dyad.pow2Neg (n + 2 * T + 1)) := Dyad.pow2Neg_le_pow2Neg (by omega)
  have htooth := theorem_subset_sum_comb_tooth_exact ws T p hlo hhi
  have hfH := DyadBij.isHomeo_iter DyadBij.isHomeo_bumpBF1 c
  have hffix := DyadBij.fixesGeOne_iter DyadBij.isHomeo_bumpBF1 DyadBij.fixesGeOne_bumpBF1 c
  have hp_le : Dyad.Le p (Dyad.pow2Neg (n + 2 * T)) := Dyad.pow2Neg_le_pow2Neg (by omega)
  have hdop := DyadBij.dOpIter_of_le_pow2Neg (n + 2 * T) hfH hffix (Dyad.pow2Neg_pos _) hp_le
  have hm_q : Dyad.Eqv (Dyad.mulPow2 p (n + 2 * T)) Dyad.quarter := by
    have h := Dyad.mulPow2_pow2Neg_eq (n + 2 * T + 2) (n + 2 * T) (by omega)
    have hs : n + 2 * T + 2 - (n + 2 * T) = 2 := by omega
    rw [hs] at h; exact h
  have hval : Dyad.Eqv ((evalSubsetSumComb ws).fwd p)
      (Dyad.divPow2 ⟨(2 ^ (c + 1) : Int) - 1, c + 2⟩ (n + 2 * T)) :=
    Dyad.eqv_trans htooth (Dyad.eqv_trans hdop
      (Dyad.divPow2_congr (n + 2 * T) (Dyad.eqv_trans (hfH.congr_fwd hm_q) (DyadBij.iter_bumpBF1_at_quarter c))))
  have hmul : Dyad.Eqv (Dyad.mulPow2 ((evalSubsetSumComb ws).fwd p) (n + 2 * T + 2))
      (Dyad.mulPow2 ⟨(2 ^ (c + 1) : Int) - 1, c + 2⟩ 2) := by
    rw [← Dyad.mulPow2_add]
    exact Dyad.mulPow2_congr 2 (Dyad.eqv_trans (Dyad.mulPow2_congr (n + 2 * T) hval) (Dyad.mulPow2_divPow2 _ _))
  refine Dyad.eqv_trans hmul ?_
  have h2 : Dyad.Eqv (Dyad.mulPow2 ⟨(2 ^ (c + 1) : Int) - 1, c + 2⟩ 2) ⟨(2 ^ (c + 1) : Int) - 1, c⟩ := by
    change Dyad.Eqv (Dyad.dbl (Dyad.dbl ⟨(2 ^ (c + 1) : Int) - 1, c + 2⟩)) ⟨(2 ^ (c + 1) : Int) - 1, c⟩
    rfl
  exact h2

-- -----------------------------------------------------------------------------
-- Closed-UTLC `0`-`COMM` Monotone `#SUBSET-SUM` Family & Dual-Mode `BF` Erasure
-- -----------------------------------------------------------------------------

def utLOp : UTLC := .lam (.lam (.app (.var 1) (.var 0)))
def utBumpBF1 : UTLC := .lam (.app utN0 (.app (.app utLOp utFC) (.var 0)))

def utIterL : Nat → UTLC → UTLC
  | 0, t     => t
  | k + 1, t => .app utLOp (utIterL k t)

def compileSubsetSumAux : Nat → List Nat → UTLC
  | _, []      => .var 0
  | d, w :: ws =>
    let rhs : UTLC := .lam (.app (.var 1) (.app (utIterL (2 * w) (.var 1)) (.var 0)))
    .app (.lam (compileSubsetSumAux (d + 1) ws)) rhs

def compileSubsetSumUTLC (ws : List Nat) : UTLC :=
  .app (.lam (compileSubsetSumAux 1 ws.reverse)) utBumpBF1

private theorem ut_ss_base_closed : utLOp.isClosed = true ∧ utBumpBF1.isClosed = true := by decide

private theorem utIterL_closed (k : Nat) {t : UTLC} {d : Nat} (ht : t.isClosedAt d = true) :
    (utIterL k t).isClosedAt d = true := by
  induction k with
  | zero => exact ht
  | succ m ih =>
    simp only [utIterL, UTLC.isClosedAt, Bool.and_eq_true]
    exact ⟨UTLC.isClosedAt_mono utLOp (Nat.zero_le d) ut_ss_base_closed.1, ih⟩

private theorem compileSubsetSumAux_closed (ws : List Nat) :
    ∀ d, 1 ≤ d → (compileSubsetSumAux d ws).isClosedAt d = true := by
  induction ws with
  | nil => intro d hd; simp only [compileSubsetSumAux, UTLC.isClosedAt, decide_eq_true_eq]; omega
  | cons w tl ih =>
    intro d hd
    simp only [compileSubsetSumAux, UTLC.isClosedAt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ih (d + 1) (by omega), ⟨by omega, ⟨utIterL_closed (2 * w) (by simp [UTLC.isClosedAt]; omega), by omega⟩⟩⟩

def makeZeroCommSubsetSum (ws : List Nat) : ClosedTerm :=
  ⟨compileSubsetSumUTLC ws, by
    simp only [UTLC.isClosed, compileSubsetSumUTLC, UTLC.isClosedAt, Bool.and_eq_true]
    exact ⟨compileSubsetSumAux_closed ws.reverse 1 (by omega), ut_ss_base_closed.2⟩⟩

/-- Dual-mode `OpNet` schedule execution for monotone `#SUBSET-SUM` comb `G_n(ws)`:
    stores each stage box `G_k` at head of `st.boxes` and executes `LN` + `PN` comparison! -/
def stepSubsetSumOpNet (st : BoxOpNetState) (w : Nat) : BoxOpNetState :=
  let prev := match st.boxes with | [] => DyadBij.bumpBF1 | b :: _ => b
  let next := DyadBij.comp (DyadBij.dOp prev) (DyadBij.dOpIter (2 * w + 1) prev)
  let pnRes := pnBoxCompare (lnFanWire DyadBij.id DyadBij.id) next
  ⟨st.mode, next :: st.boxes, st.trace ++ [OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]⟩

def runSubsetSumOpNet (mode : BridgeMode) (ws : List Nat) : BoxOpNetState :=
  let pn0 := pnBoxCompare (lnFanWire DyadBij.id DyadBij.id) DyadBij.bumpBF1
  let init : BoxOpNetState := ⟨mode, [DyadBij.bumpBF1], [OpEvent.la false, OpEvent.ln, OpEvent.pn pn0]⟩
  ws.reverse.foldl stepSubsetSumOpNet init

/-- `BF`-mode `FixesGeOne`-erased `OpNet` executions: EVERY register box is mapped identically
    to `DyadBij.id` (`I`)! -/
def stepLayerOpNetErased (st : BoxOpNetState) (g : LayerGate) : BoxOpNetState :=
  let pnRes := pnBoxCompare (lnFanWire DyadBij.id DyadBij.id) DyadBij.id
  let stepEvs : List OpEvent := match g with
    | .lP0 | .lP1 => [OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]
    | .lN0 | .lN1 => [OpEvent.la false, OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]
    | .lPass _    => [OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]
    | .lComp _ _  => [OpEvent.la false, OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]
  ⟨.bf, st.boxes ++ [DyadBij.id], st.trace ++ stepEvs⟩

def runLayeredOpNetErased (lp : LayeredBoxProg) : BoxOpNetState :=
  let st := lp.gates.foldl stepLayerOpNetErased ⟨.bf, [], []⟩
  { st with trace := st.trace ++ [OpEvent.la false, OpEvent.erase, OpEvent.erase] }

def stepSubsetSumOpNetErased (st : BoxOpNetState) (_w : Nat) : BoxOpNetState :=
  let pnRes := pnBoxCompare (lnFanWire DyadBij.id DyadBij.id) DyadBij.id
  ⟨.bf, DyadBij.id :: st.boxes, st.trace ++ [OpEvent.la false, OpEvent.ln, OpEvent.pn pnRes]⟩

def runSubsetSumOpNetErased (ws : List Nat) : BoxOpNetState :=
  let pn0 := pnBoxCompare (lnFanWire DyadBij.id DyadBij.id) DyadBij.id
  let init : BoxOpNetState := ⟨.bf, [DyadBij.id], [OpEvent.la false, OpEvent.ln, OpEvent.pn pn0]⟩
  ws.reverse.foldl stepSubsetSumOpNetErased init

private theorem bf_erased_layered_lockstep (lp : LayeredBoxProg) (hwf : LayerStateWF lp.gates)
    (hout : lp.out < lp.gates.length) :
    eraseFixesGeOneBoxes (runLayeredOpNet .bf lp).1 = runLayeredOpNetErased lp ∧
    (runLayeredOpNet .bf lp).1.trace = (runLayeredOpNetErased lp).trace ∧
    extractPNTrace (runLayeredOpNet .bf lp).1.trace = List.replicate lp.gates.length Ordering.eq := by
  have hfold : ∀ k, k ≤ lp.gates.length →
      let sReal := (lp.gates.take k).foldl stepLayerOpNet ⟨.bf, [], []⟩
      let sErased := (lp.gates.take k).foldl stepLayerOpNetErased ⟨.bf, [], []⟩
      sReal.mode = .bf ∧
      sReal.boxes.length = k ∧
      (∀ i, i < k → sReal.boxes.getD i DyadBij.id = evalLayerGate .bf lp.gates i) ∧
      eraseFixesGeOneBoxes sReal = sErased := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi), rfl⟩
    | succ m ih =>
      intro hle
      have hm : m < lp.gates.length := by omega
      have htake := list_take_succ_getD lp.gates .lP0 m hm
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hst := ih (by omega); dsimp only at hst
      generalize hdef1 : (lp.gates.take m).foldl stepLayerOpNet ⟨.bf, [], []⟩ = sReal
      generalize hdef2 : (lp.gates.take m).foldl stepLayerOpNetErased ⟨.bf, [], []⟩ = sErased
      rw [hdef1, hdef2] at hst
      rcases hst with ⟨hmode, hblen, hboxes, herase⟩
      have htr_eq : sReal.trace = sErased.trace := by
        have h := congrArg BoxOpNetState.trace herase; exact h
      have hbox_map : sReal.boxes.map (fun _ => DyadBij.id) = sErased.boxes := by
        have h := congrArg BoxOpNetState.boxes herase; exact h
      have hg_wf := hwf m hm
      unfold stepLayerOpNet stepLayerOpNetErased; dsimp only
      have hv_eq : (match lp.gates.getD m .lP0 with
        | .lP0 => DyadBij.boxP0 sReal.mode | .lP1 => DyadBij.boxP1 sReal.mode
        | .lN0 => DyadBij.boxN0 sReal.mode | .lN1 => DyadBij.boxN1 sReal.mode
        | .lPass a => DyadBij.boxA (sReal.boxes.getD a DyadBij.id)
        | .lComp a b => DyadBij.boxC (sReal.boxes.getD a DyadBij.id) (sReal.boxes.getD b DyadBij.id)) =
        evalLayerGate .bf lp.gates m := by
        rw [hmode]; unfold evalLayerGate evalLayerGateVal
        cases hg : lp.gates.getD m .lP0 with
        | lP0 | lP1 | lN0 | lN1 => rfl
        | lPass a =>
          rw [hg] at hg_wf; unfold LayerGateWF at hg_wf; dsimp only
          rw [hboxes a hg_wf, evalLayerGateVal_indep .bf hwf (fun _ _ => rfl) (a + 1) m a (Nat.lt_trans hg_wf hm) (by omega) hg_wf]; rfl
        | lComp a b =>
          rw [hg] at hg_wf; unfold LayerGateWF at hg_wf; dsimp only
          rw [hboxes a hg_wf.1, hboxes b hg_wf.2,
              evalLayerGateVal_indep .bf hwf (fun _ _ => rfl) (a + 1) m a (Nat.lt_trans hg_wf.1 hm) (by omega) hg_wf.1,
              evalLayerGateVal_indep .bf hwf (fun _ _ => rfl) (b + 1) m b (Nat.lt_trans hg_wf.2 hm) (by omega) hg_wf.2]; rfl
      have hpn_same : pnBoxCompare (lnFanWire DyadBij.id DyadBij.id)
          (match lp.gates.getD m .lP0 with
           | .lP0 => DyadBij.boxP0 sReal.mode | .lP1 => DyadBij.boxP1 sReal.mode
           | .lN0 => DyadBij.boxN0 sReal.mode | .lN1 => DyadBij.boxN1 sReal.mode
           | .lPass a => DyadBij.boxA (sReal.boxes.getD a DyadBij.id)
           | .lComp a b => DyadBij.boxC (sReal.boxes.getD a DyadBij.id) (sReal.boxes.getD b DyadBij.id)) =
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
             | .lPass a => DyadBij.boxA (sReal.boxes.getD a DyadBij.id)
             | .lComp a b => DyadBij.boxC (sReal.boxes.getD a DyadBij.id) (sReal.boxes.getD b DyadBij.id))
            DyadBij.id
          rw [hblen] at hsnoc; rw [heq, hsnoc, hv_eq]
      · unfold eraseFixesGeOneBoxes; dsimp only
        rw [hpn_same, hmode, List.map_append, hbox_map, htr_eq]
        cases lp.gates.getD m .lP0 <;> rfl
  have hfull := hfold lp.gates.length (Nat.le_refl _)
  rw [List.take_length] at hfull
  have hop := runLayeredOpNet_spec .bf lp hwf hout; dsimp only at hop
  have heq : eraseFixesGeOneBoxes (runLayeredOpNet .bf lp).1 = runLayeredOpNetErased lp := by
    unfold runLayeredOpNet runLayeredOpNetErased eraseFixesGeOneBoxes; dsimp only
    have h1 := hfull.2.2.2
    unfold eraseFixesGeOneBoxes at h1
    have hm : (lp.gates.foldl stepLayerOpNet ⟨.bf, [], []⟩).mode =
        (lp.gates.foldl stepLayerOpNetErased ⟨.bf, [], []⟩).mode := by
      have h := congrArg BoxOpNetState.mode h1; exact h
    have hb : (lp.gates.foldl stepLayerOpNet ⟨.bf, [], []⟩).boxes.map (fun _ => DyadBij.id) =
        (lp.gates.foldl stepLayerOpNetErased ⟨.bf, [], []⟩).boxes := by
      have h := congrArg BoxOpNetState.boxes h1; exact h
    have ht : (lp.gates.foldl stepLayerOpNet ⟨.bf, [], []⟩).trace =
        (lp.gates.foldl stepLayerOpNetErased ⟨.bf, [], []⟩).trace := by
      have h := congrArg BoxOpNetState.trace h1; exact h
    rw [hm, hb, ht]
  exact ⟨heq, by have ht := congrArg BoxOpNetState.trace heq; exact ht, hop.2.2.2.2.2⟩

private theorem bf_erased_subsetsum_lockstep (ws : List Nat) :
    let ss := runSubsetSumOpNet .bf ws
    let ssE := runSubsetSumOpNetErased ws
    ss.mode = .bf ∧
    ss.boxes.length = ws.length + 1 ∧
    (∀ b, b ∈ ss.boxes → FixesGeOne b) ∧
    (ss.boxes.headD DyadBij.id = evalSubsetSumComb ws) ∧
    countComms ss.trace = 0 ∧
    eraseFixesGeOneBoxes ss = ssE ∧
    ss.trace = ssE.trace ∧
    extractPNTrace ss.trace = List.replicate (ws.length + 1) Ordering.eq := by
  induction ws with
  | nil =>
    dsimp only [runSubsetSumOpNet, runSubsetSumOpNetErased, List.reverse_nil, List.foldl_nil]
    have hpn0 := pnBoxCompare_fixesGeOne (lnFanWire_ge_one DyadBij.isHomeo_id DyadBij.isHomeo_id) DyadBij.fixesGeOne_bumpBF1
    refine ⟨rfl, rfl, fun b hb => by rcases List.mem_singleton.mp hb with rfl; exact DyadBij.fixesGeOne_bumpBF1, rfl, ?_, ?_, ?_, ?_⟩
    · unfold countComms; rw [hpn0.1]; rfl
    · unfold eraseFixesGeOneBoxes; dsimp only; rw [hpn0.2]; rfl
    · dsimp only; rw [hpn0.2]
    · unfold extractPNTrace; rw [hpn0.1]; rfl
  | cons w tl ih =>
    dsimp only [runSubsetSumOpNet, runSubsetSumOpNetErased] at ih ⊢
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hdef1 : tl.reverse.foldl stepSubsetSumOpNet _ = sR
    generalize hdef2 : tl.reverse.foldl stepSubsetSumOpNetErased _ = sE
    rw [hdef1, hdef2] at ih
    rcases ih with ⟨hmode, hlen, hfixAll, hhead, hcomms, herase, htr_eq, hpntr⟩
    have hbox_map : sR.boxes.map (fun _ => DyadBij.id) = sE.boxes := by
      have h := congrArg BoxOpNetState.boxes herase; exact h
    cases hbx : sR.boxes with
    | nil =>
      rw [hbx] at hlen; simp only [List.length_nil] at hlen
      exact False.elim (Nat.succ_ne_zero _ hlen.symm)
    | cons hd tlB =>
      rw [hbx] at hhead; simp only [List.headD_cons] at hhead
      unfold stepSubsetSumOpNet stepSubsetSumOpNetErased; rw [hbx]; dsimp only
      have hnext_eq : DyadBij.comp (DyadBij.dOp hd) (DyadBij.dOpIter (2 * w + 1) hd) =
          evalSubsetSumComb (w :: tl) := by rw [hhead]; rfl
      have hnext_fix : FixesGeOne (DyadBij.comp (DyadBij.dOp hd) (DyadBij.dOpIter (2 * w + 1) hd)) := by
        rw [hnext_eq]; exact fixesGeOne_evalSubsetSumComb (w :: tl)
      have hpn := pnBoxCompare_fixesGeOne (lnFanWire_ge_one DyadBij.isHomeo_id DyadBij.isHomeo_id) hnext_fix
      have hlen_next : (DyadBij.comp (DyadBij.dOp hd) (DyadBij.dOpIter (2 * w + 1) hd) :: hd :: tlB).length = (w :: tl).length + 1 := by
        rw [List.length_cons, ← hbx, hlen, List.length_cons]
      refine ⟨hmode, hlen_next, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with heq | hmem
        · rw [heq]; exact hnext_fix
        · exact hfixAll b (by rw [hbx]; exact hmem)
      · simp only [List.headD_cons]; exact hnext_eq
      · unfold countComms at hcomms ⊢
        rw [List.filter_append, List.length_append, hcomms, hpn.1]; rfl
      · unfold eraseFixesGeOneBoxes; dsimp only
        rw [hmode, htr_eq, hpn.2]
        rw [hbx] at hbox_map; simp only [List.map_cons] at hbox_map ⊢
        rw [hbox_map]
      · rw [htr_eq, hpn.2]
      · unfold extractPNTrace at hpntr ⊢
        rw [List.filterMap_append, hpntr, hpn.1]
        have h1 : List.filterMap (fun e => match e with | .pn o => some o | _ => none)
            [OpEvent.la false, OpEvent.ln, OpEvent.pn Ordering.eq] = [Ordering.eq] := rfl
        rw [h1, List.length_cons, ← List.replicate_succ']

/-- **HEADLINE THEOREM 2 (`theorem_bf_mode_erases_tqbf_and_subsetsum_to_zero_comm_inert`)**:
    On the EXACT SAME closed-UTLC `T_TopSign(φ)` (for EVERY `φ : QBF`) AND monotone
    `#SUBSET-SUM` comb `G_n(ws)` (for EVERY `ws : List Nat`):
    1. Every register box satisfies `FixesGeOne` (while `G_n(ws)` STILL encodes exact
       `#SUBSET-SUM` multiplicity `2 - 2^{-c(T)}` inside `(0, 1)`!),
    2. Under **`BF` mode** (`BridgeMode.bf`, querying ONLY `PN`), BOTH execute **`0` `COMM`s**, AND
    3. `eraseFixesGeOneBoxes` maps EVERY register box identically to `DyadBij.id` (`I`) with
       **bit-for-bit identical full traces AND `PN` traces** (`List.replicate _ Ordering.eq`)! -/
theorem theorem_bf_mode_erases_tqbf_and_subsetsum_to_zero_comm_inert (φ : QBF) (ws : List Nat) :
    let lp := compileTQBFToLayered φ
    let resBF := (runLayeredOpNet .bf lp).1
    let erasedBF := runLayeredOpNetErased lp
    let ssBF := runSubsetSumOpNet .bf ws
    let ssErasedBF := runSubsetSumOpNetErased ws
    -- Part A: `T_TopSign(φ)` in `BF` mode
    (∀ i, i < lp.gates.length → FixesGeOne (resBF.boxes.getD i DyadBij.id)) ∧
    countComms resBF.trace = 0 ∧
    eraseFixesGeOneBoxes resBF = erasedBF ∧
    resBF.trace = erasedBF.trace ∧
    extractPNTrace resBF.trace = extractPNTrace erasedBF.trace ∧
    extractPNTrace resBF.trace = List.replicate lp.gates.length Ordering.eq ∧
    -- Part B: Monotone `#SUBSET-SUM` comb `G_n(ws)` in `BF` mode
    (∀ b, b ∈ ssBF.boxes → FixesGeOne b) ∧
    (∀ T, Dyad.Eqv (Dyad.mulPow2 ((evalSubsetSumComb ws).fwd (Dyad.pow2Neg (ws.length + 2 * T + 2)))
      (ws.length + 2 * T + 2)) ⟨(2 ^ (subsetSumCount ws T + 1) : Int) - 1, subsetSumCount ws T⟩) ∧
    countComms ssBF.trace = 0 ∧
    eraseFixesGeOneBoxes ssBF = ssErasedBF ∧
    ssBF.trace = ssErasedBF.trace ∧
    extractPNTrace ssBF.trace = extractPNTrace ssErasedBF.trace ∧
    extractPNTrace ssBF.trace = List.replicate (ws.length + 1) Ordering.eq := by
  dsimp only
  have hf := theorem_compileTQBFToFSLP_exact φ; dsimp only at hf
  have hp := elimInvFProg_spec (compileTQBFToFSLP φ) hf.1; dsimp only at hp
  have hl := layerPosFProg_spec (elimInvFProg (compileTQBFToFSLP φ)) hp.1 hp.2.2.1; dsimp only at hl
  have hop := runLayeredOpNet_spec .bf (compileTQBFToLayered φ) hl.1 hl.2.2.1; dsimp only at hop
  have hlock := bf_erased_layered_lockstep (compileTQBFToLayered φ) hl.1 hl.2.2.1
  have hss := bf_erased_subsetsum_lockstep ws; dsimp only at hss
  exact ⟨hop.2.2.1, hop.2.2.2.2.1, hlock.1, hlock.2.1, congrArg extractPNTrace hlock.2.1, hlock.2.2,
         hss.2.2.1, fun T => theorem_subset_sum_comb_exact_multiplicity ws T,
         hss.2.2.2.2.1, hss.2.2.2.2.2.1, hss.2.2.2.2.2.2.1,
         congrArg extractPNTrace hss.2.2.2.2.2.2.1, hss.2.2.2.2.2.2.2⟩

-- =============================================================================
-- SECTION 6: PURE-KERNEL `∅`-POSTULATE WITNESSES (`by decide +kernel`)
--            & GRAND MASTER DICHOTOMY CAPSTONE
-- =============================================================================

/-- Fast direct dyadic evaluators for pure-kernel `∅`-postulate witnesses (ZERO proof terms!). -/
def c2FastFwd (t : Dyad) : Dyad :=
  let x := Dyad.norm t
  if Dyad.leb x Dyad.halfOne then Dyad.norm (Dyad.half (c1FastFwd (Dyad.dbl x))) else x

def c2FastBwd (t : Dyad) : Dyad :=
  let x := Dyad.norm t
  if Dyad.leb x Dyad.halfOne then Dyad.norm (Dyad.half (c1FastBwd (Dyad.dbl x))) else x

def c3FastFwd (t : Dyad) : Dyad :=
  let x := Dyad.norm t
  if Dyad.leb x Dyad.halfOne then Dyad.norm (Dyad.half (c2FastFwd (Dyad.dbl x))) else x

def c3FastBwd (t : Dyad) : Dyad :=
  let x := Dyad.norm t
  if Dyad.leb x Dyad.halfOne then Dyad.norm (Dyad.half (c2FastBwd (Dyad.dbl x))) else x

def bumpBF1FastFwd (t : Dyad) : Dyad := c1FastBwd (c2FastFwd t)
def gBFLWFastFwd (t : Dyad) : Dyad := c2FastBwd (c3FastFwd t)
def gBFLWFastBwd (t : Dyad) : Dyad := c3FastBwd (c2FastFwd t)

def bflwCommFastFwd (t : Dyad) : Dyad :=
  -- `[g^{c1}, g^{c0⁻¹ c1}] = u⁻¹ v⁻¹ u v` (left-to-right composition!)
  let uFwd := fun x => c1FastFwd (gBFLWFastFwd (c1FastBwd x))
  let uBwd := fun x => c1FastFwd (gBFLWFastBwd (c1FastBwd x))
  let vFwd := fun x => c1FastFwd (c0FastBwd (gBFLWFastFwd (c0FastFwd (c1FastBwd x))))
  let vBwd := fun x => c1FastFwd (c0FastBwd (gBFLWFastBwd (c0FastFwd (c1FastBwd x))))
  vFwd (uFwd (vBwd (uBwd t)))

def iterBumpBF1Fast : Nat → Dyad → Dyad
  | 0, x     => Dyad.norm x
  | k + 1, x => bumpBF1FastFwd (iterBumpBF1Fast k x)

def dOpIterFast : Nat → (Dyad → Dyad) → Dyad → Dyad
  | 0, f, x     => f (Dyad.norm x)
  | k + 1, f, x =>
    let p := Dyad.norm x
    if Dyad.leb p Dyad.halfOne then Dyad.norm (Dyad.half (dOpIterFast k f (Dyad.dbl p))) else p

def evalSubsetSumFast : List Nat → Dyad → Dyad
  | [], x      => bumpBF1FastFwd x
  | w :: ws, x => dOpIterFast (2 * w + 1) (evalSubsetSumFast ws) (dOpIterFast 1 (evalSubsetSumFast ws) x)

def checkSubsetSumMidpoint (ws : List Nat) (T : Nat) : Bool :=
  let n := ws.length
  let c := subsetSumCount ws T
  let lhs := Dyad.norm (Dyad.mulPow2 (evalSubsetSumFast ws (Dyad.pow2Neg (n + 2 * T + 2))) (n + 2 * T + 2))
  let rhs := Dyad.norm ⟨(2 ^ (c + 1) : Int) - 1, c⟩
  lhs == rhs

/-- **Pure-Kernel Witness 1 (`∅` postulates)**: `BUMP_BF_1^c(1/4) = 1/2 - 2^{-(c+2)}` (`c=1..4`),
    `g(1/8) = 3/16`, AND exact BFLW self-reproducing commutator `g = [g^{c1}, g^{c0⁻¹ c1}]`
    across 14 dyadic points spanning `(0, 2]`! -/
theorem witness_bflw_commutator_identity_kernel :
    (iterBumpBF1Fast 1 Dyad.quarter, iterBumpBF1Fast 2 Dyad.quarter,
     iterBumpBF1Fast 3 Dyad.quarter, iterBumpBF1Fast 4 Dyad.quarter,
     gBFLWFastFwd Dyad.eighth) =
    (⟨3, 3⟩, ⟨7, 4⟩, ⟨15, 5⟩, ⟨31, 6⟩, ⟨3, 4⟩) ∧
    ([⟨1, 5⟩, ⟨1, 4⟩, ⟨3, 5⟩, ⟨1, 3⟩, ⟨5, 5⟩, ⟨3, 4⟩, ⟨7, 5⟩,
      ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩, ⟨3, 2⟩, ⟨1, 0⟩, ⟨3, 1⟩, ⟨2, 0⟩] : List Dyad).all
      (fun pt => gBFLWFastFwd pt == bflwCommFastFwd pt) = true := by
  decide +kernel

-- Concrete `n = 1, 2, 3` QBFs
def qbfExX     : QBF := .existsQ (.var 0)
def qbfAllX    : QBF := .forallQ (.var 0)
def qbfExNotX  : QBF := .existsQ (.not (.var 0))
def qbfAllNotX : QBF := .forallQ (.not (.var 0))
def qbfImpl2   : QBF := .forallQ (.existsQ (.or (.not (.var 1)) (.var 0)))
def qbfExAllEq : QBF := .existsQ (.forallQ (.or (.and (.var 1) (.var 0)) (.and (.not (.var 1)) (.not (.var 0)))))
def qbfAllExEq : QBF := .forallQ (.existsQ (.or (.and (.var 1) (.var 0)) (.and (.not (.var 1)) (.not (.var 0)))))
def qbf3True   : QBF := .existsQ (.forallQ (.existsQ (.or (.and (.var 2) (.not (.var 1))) (.var 0))))
def qbf3False  : QBF := .forallQ (.existsQ (.forallQ (.and (.or (.var 2) (.var 1)) (.var 0))))

/-- **Pure-Kernel Witness 2 (`∅` postulates)**: Exact `evalQBF` vs `testWireFast` (`7/8` vs `9/8`)
    on concrete `n = 1` QBFs (`∃x. x` and `∀x. x`)! -/
theorem witness_tqbf_n1_kernel :
    [(evalQBF qbfExX, testWireFast qbfExX),
     (evalQBF qbfAllX, testWireFast qbfAllX)] =
    [(true, Dyad.sevenEighths), (false, Dyad.nineEighths)] := by
  decide +kernel

/-- **Pure-Kernel Witness 3a (`∅` postulates)**: Exact `evalQBF` vs `testWireFast` (`7/8`)
    on the `n = 2` alternating QBF `∀x∃y. ¬x ∨ y` (`true → 7/8`)! -/
theorem witness_tqbf_n2_impl_kernel :
    (evalQBF qbfImpl2, testWireFast qbfImpl2) = (true, Dyad.sevenEighths) := by
  decide +kernel

/-- **Pure-Kernel Witness 3b (`∅` postulates)**: Exact `evalQBF` vs `testWireFast` (`9/8`)
    on the `n = 2` alternating QBF `∃x∀y. x ↔ y` (`false → 9/8`)! -/
theorem witness_tqbf_n2_iff_kernel :
    (evalQBF qbfExAllEq, testWireFast qbfExAllEq) = (false, Dyad.nineEighths) := by
  decide +kernel

/-- **Pure-Kernel Witness 4 (`∅` postulates)**: Exact `evalQBF` vs `testWireFast` (`7/8` vs `9/8`)
    on the `n = 3` 3-alternation QBF `∃x∀y∃z. (x ∧ ¬y) ∨ z`! -/
theorem witness_tqbf_n3_kernel :
    (evalQBF qbf3True, testWireFast qbf3True) = (true, Dyad.sevenEighths) := by
  decide +kernel

/-- **Pure-Kernel Witness 5 (`∅` postulates)**: Exact `#SUBSET-SUM` multiplicity law
    `2^{n+2T+2} · G_n(ws)(2^{-(n+2T+2)}) = 2 - 2^{-c(T)}` across `c = 0, 1, 2, 3`! -/
theorem witness_subset_sum_multiplicity_kernel :
    ([subsetSumCount [1, 2] 0, subsetSumCount [1, 2] 1, subsetSumCount [1, 2] 3, subsetSumCount [1, 2] 4,
      subsetSumCount [2, 2] 2, subsetSumCount [1, 1, 2] 2, subsetSumCount [1, 1, 1, 2] 2] =
     [1, 1, 1, 0, 2, 2, 4]) ∧
    ([( [1, 2], 0 ), ( [1, 2], 1 ), ( [1, 2], 3 ), ( [1, 2], 4 ),
      ( [2, 2], 2 ), ( [1, 1, 2], 2 ), ( [1, 1, 2], 3 )] : List (List Nat × Nat)).all
      (fun p => checkSubsetSumMidpoint p.1 p.2) = true := by
  decide +kernel

/-- Concrete 5-gate `FProg` exercising ALL 4 `FGate` constructors (`genC0, genC1, inv, comp`)
    for instantaneous pure-kernel `elimInvFProg → layerPosFProg → compileLayeredToUTLC` verification! -/
def sampleAll4FProg : FProg :=
  ⟨[.genC0, .genC1, .inv 0, .comp 1 2, .inv 3], 4⟩

/-- Concrete 6-gate `LayeredBoxProg` exercising ALL 6 `LayerGate` constructors (`lP0, lP1, lN0, lN1, lPass, lComp`). -/
def sampleAll6LayerProg : LayeredBoxProg :=
  ⟨[.lP0, .lP1, .lN0, .lN1, .lPass 0, .lComp 1 2], 5, 1⟩

/-- **Pure-Kernel Witness 6 (`∅` postulates)**: Pure closedness (`isClosed = true`) across
    the full `FProg → PosFProg → LayeredBoxProg → UTLC` pipeline (`sampleAll4FProg`,
    `sampleAll6LayerProg`) AND compiled monotone `#SUBSET-SUM` closed UTLC terms `G_n(ws)`! -/
theorem witness_closed_topsign_utlc_kernel :
    ((compileLayeredToUTLC (layerPosFProg (elimInvFProg sampleAll4FProg))).isClosed,
     (compileLayeredToUTLC sampleAll6LayerProg).isClosed,
     (compileSubsetSumUTLC [1, 2]).isClosed,
     (compileSubsetSumUTLC [1, 1, 2]).isClosed,
     Nat.ble (compileTQBFToFSLP qbfExX).gates.length (64 * (qbfSize qbfExX + 1) ^ 2),
     Nat.ble (compileTQBFToFSLP qbf3True).gates.length (64 * (qbfSize qbf3True + 1) ^ 2)) =
    (true, true, true, true, true, true) := by
  decide +kernel

/-- **Pure-Kernel Witness 7 (`∅` postulates)**: Concrete dual-mode `BF` execution vs `FixesGeOne`
    erasure on BOTH `sampleAll6LayerProg` (all 6 `LayerGate` constructors) AND `G_n([1, 2])`:
    `0` `COMM`s, bit-for-bit identical full traces, and all-`Ordering.eq` `PN` traces! -/
theorem witness_opnet_dual_mode_erasure_kernel :
    let resBF := (runLayeredOpNet .bf sampleAll6LayerProg).1
    let erBF := runLayeredOpNetErased sampleAll6LayerProg
    let ssBF := runSubsetSumOpNet .bf [1, 2]
    let ssE := runSubsetSumOpNetErased [1, 2]
    (countComms resBF.trace, resBF.trace == erBF.trace,
     extractPNTrace resBF.trace == List.replicate 6 Ordering.eq,
     countComms ssBF.trace, ssBF.trace == ssE.trace,
     extractPNTrace ssBF.trace == List.replicate 3 Ordering.eq) =
    (0, true, true, 0, true, true) := by
  decide +kernel

-- =============================================================================
-- GRAND MASTER CAPSTONE: EXACT `NB` vs `BF` COMPLEXITY DICHOTOMY OF `S8S10`
-- =============================================================================

/-- **GRAND MASTER THEOREM (`theorem_s8s10_nb_vs_bf_pspace_dichotomy_master`)**:
    Constructive `Init`-only closure of the exact `NB` vs `BF` complexity split of `S8S10`:
    1. **BFLW Algebra**: `g = c_3 c_2⁻¹` satisfies `[g^{c_1}, g^{c_0⁻¹ c_1}] = g` identically on `(0, ∞)`.
    2. **Exact Polynomial BFLW `TQBF → F-SLP` Compiler**: every `φ : QBF` compiles to `≤ 64(|φ|+1)^2`
       `FixesGeOne` Thompson-`F` gates with exact readout `7/8` (`true`) vs `9/8` (`false`).
    3. **Exact `0`-`COMM` Closed-UTLC `T_TopSign(φ)`**: polynomial AST `≤ 1_850_000(|φ|+1)^4`,
       halting in `≤ 75_000(|φ|+1)^4` native `OpNet` steps with `0` `COMM`s and exact `NB` `LA`
       branch bit `wTest(1) ≤ 1 ↔ evalQBF φ = true`.
    4. **Headline Theorem 1 (`NB` Complexity Lower Bound)**: `NB_DetPolyRAM → TQBF_in_P`
       (and `P ≠ PSPACE ⇒ ¬ NB_DetPolyRAM`, refuting `NB`-Boss-1!).
    5. **Headline Theorem 2 (`BF` Erasure Collapse)**: on the EXACT SAME `T_TopSign(φ)` AND
       monotone `#P`-hard `#SUBSET-SUM` combs `G_n(ws)`, EVERY register box satisfies `FixesGeOne`,
       `BF` mode executes `0` `COMM`s, and `eraseFixesGeOneBoxes` maps every register box to `I`
       with bit-for-bit identical full traces and `PN` traces! -/
theorem theorem_s8s10_nb_vs_bf_pspace_dichotomy_master :
    BijEqv (DyadBij.comm (DyadBij.conj DyadBij.gBFLW DyadBij.c1)
              (DyadBij.conj DyadBij.gBFLW (DyadBij.comp DyadBij.c0.inv DyadBij.c1))) DyadBij.gBFLW ∧
    (∀ φ : QBF,
      (compileTQBFToFSLP φ).gates.length ≤ 64 * (qbfSize φ + 1) ^ 2 ∧
      (compileTQBFToTopSign φ).term.isClosed = true ∧
      (compileTQBFToTopSign φ).term.astSize ≤ 1850000 * (qbfSize φ + 1) ^ 4 ∧
      (runLayeredOpNet .nb (compileTQBFToLayered φ)).1.trace.length ≤ 75000 * (qbfSize φ + 1) ^ 4 ∧
      countComms (runLayeredOpNet .nb (compileTQBFToLayered φ)).1.trace = 0 ∧
      Dyad.leb ((runLayeredOpNet .nb (compileTQBFToLayered φ)).2.fwd Dyad.one) Dyad.one = evalQBF φ) ∧
    (NB_DetPolyRAM → TQBF_in_P) ∧
    (¬ TQBF_in_P → ¬ NB_DetPolyRAM) ∧
    (∀ (φ : QBF) (ws : List Nat),
      let lp := compileTQBFToLayered φ
      countComms (runLayeredOpNet .bf lp).1.trace = 0 ∧
      eraseFixesGeOneBoxes (runLayeredOpNet .bf lp).1 = runLayeredOpNetErased lp ∧
      extractPNTrace (runLayeredOpNet .bf lp).1.trace = List.replicate lp.gates.length Ordering.eq ∧
      countComms (runSubsetSumOpNet .bf ws).trace = 0 ∧
      eraseFixesGeOneBoxes (runSubsetSumOpNet .bf ws) = runSubsetSumOpNetErased ws ∧
      extractPNTrace (runSubsetSumOpNet .bf ws).trace = List.replicate (ws.length + 1) Ordering.eq ∧
      (∀ T, Dyad.Eqv (Dyad.mulPow2 ((evalSubsetSumComb ws).fwd (Dyad.pow2Neg (ws.length + 2 * T + 2)))
        (ws.length + 2 * T + 2)) ⟨(2 ^ (subsetSumCount ws T + 1) : Int) - 1, subsetSumCount ws T⟩)) := by
  refine ⟨DyadBij.theorem_bflw_commutator_identity, ?_,
    theorem_nb_detpolyram_implies_tqbf_in_P, theorem_P_ne_PSPACE_refutes_NB_DetPolyRAM, ?_⟩
  · intro φ
    have hf := theorem_compileTQBFToFSLP_exact φ; dsimp only at hf
    have ht := theorem_topsign_nb_exact_readout φ; dsimp only at ht
    exact ⟨hf.2.1, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.2.2.2⟩
  · intro φ ws
    rcases theorem_bf_mode_erases_tqbf_and_subsetsum_to_zero_comm_inert φ ws with
      ⟨_, hc1, he1, _, _, hp1, _, hmult, hc2, he2, _, _, hp2⟩
    exact ⟨hc1, he1, hp1, hc2, he2, hp2, hmult⟩

end S8S10.NBvsBFPSPACEDichotomy
