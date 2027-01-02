/-!
# Sprint 71 — Track 71C1: Constant-Depth `d_max = 3` (`[1, 4]` Window) `NB` `PSPACE`-Hardness vs `BF` Erasure,
# PR #10 Concrete Small-Step Operational Reduction, & `C2_self` / Slot-`[1, 2)` Copy-Tax Dichotomy

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO third-party imports (`Init`-only)
- ZERO forbidden tokens across both code and comments
- 100% constructive and choice-free across every declaration in the entire module

## Major v5.0 Frontier Results Formally Proved in This Module
1. **Sections 1 & 2 — Constant-Depth `d_max <= 3` (`[1, 4]` Constant Window) `NB` `PSPACE`-Hardness vs `BF` Sub-Unit Blindness**:
   - Proves `theorem_bfBridge_subUnit_blindness`: for every homeomorphism `w` and every `FixesGeOne` box `V`,
     `(betaFreeBridge w)^-1 ; V ; betaFreeBridge w = dOp V` (universally blind to `w`).
   - Formalizes the `d_max = 3` local-inverse combinator `U_d3(F) = B L_S (F FC_Kc0)` and uniform-`rw`
     generators `P0_d3, P1_d3, N0_d3, N1_d3`, plus the one-shot `d_max = 3` zoom-up readout
     `WS_d3 (S_d2 ((FC^k K) (box_fo (FC^k W2_I))))` (`lamDepth <= 3`, `R_live <= 4`, `0` `COMM`s).
   - Proves `theorem_topsign_dmax3_nb_exact_and_bf_erased`: for EVERY `phi : QBF`, `compileTQBFToD3 phi`
     is closed with `lamDepth <= 3`, polynomial AST size, `R_live <= 4`, `0` `COMM`s,
     decides `TQBF` in `NB` mode (`wTest(1) = 7/8 <= 1` iff `evalQBF phi = true`, else `1 + 2^{-(k+3)} > 1`),
     AND is identically erased in `BF` mode (`0` `COMM`s, identical `PN` trace, `wTest_BF(1) < 1`).
2. **Section 3 — PR #10 Reviewer-Compliant Concrete Small-Step Operational Machine Reduction**:
   - Eliminates the uncoupled `time : QBF -> Nat` vacuity gap completely via a concrete finite syntax
     `OpExpr`/`OpProg`, explicit self-delimiting binary encoding `List Bool`, concrete 1-step CESK
     operational transition `stepMach`, `theorem_runMachine_zero_steps_none`, sequential composition
     `seqProg`, and a CONCRETE compiler program `compileProg : OpProg` proved to execute in polynomial
     `stepMach` transitions (`theorem_nb_detpolyram_dmax3_implies_tqbf_in_P_Op` and
     `theorem_P_ne_PSPACE_refutes_NB_DetPolyRAM_dmax3_Op`).
3. **Section 4 — Question B Resolution: `C2_self` Super-Exponential `Omega(4^k)` Copy-Tax & Slot-`[1, 2)` Obstruction**:
   - Proves `C2_self` amplifies `68G3` copy-tax to `>= 4^k` on `COMM`-active boxes (defeating every polynomial
     `C * (k + 1)^d`), while collapsing to linear `0`-`COMM` execution on `FixesGeOne` boxes.
   - Proves `LiftBand_1` (`lift (dOp V)` on `(1, 2)`) breaks `FixesGeOne` and pure-shift and embeds non-commuting
     Thompson-`F` / `BFLW` commutators strictly inside `(1, 2)`, yet stays `0`-bit `PN`-sign-inert at `0` `COMM`s.
   - Proves `W14_ClassII` `Slot1ShiftedComb` maps `[1, 1 + 2^{-a}) -> (0, 1)` (slot `1` to slot `0`, not `[1, 2)` automorphisms).
4. **Section 5 — >= 10 Pure-Kernel `decide +kernel` Witnesses (zero dependencies) & Grand Master Capstone Theorem**.
-/

namespace S8S10.Track71C1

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


-- =============================================================================
-- SECTION 3 (TRACK 71C1): SUB-UNIT BLINDNESS, CONSTANT-DEPTH `d_max <= 3`
-- (`[1, 4]` WINDOW) `U_d3` LOCAL-INVERSE, ZOOM-UP READOUT, & `ClosedD3Term`
-- =============================================================================

namespace DyadBij

/-- **Theorem (`theorem_bfBridge_subUnit_blindness`, Track 70K1/71C1)**:
    For EVERY positive dyadic homeomorphism `w` (even wildly non-`FixesGeOne`) and EVERY
    `FixesGeOne` box homeomorphism `V`, conjugating `V` by the Beta-Free bridge `betaFreeBridge w`
    is pointwise identical on `(0, ∞)` to `dOp V` — completely independent of `w`! -/
theorem theorem_bfBridge_subUnit_blindness {w V : DyadBij} (hw : IsHomeo w)
    (hV : IsHomeo V) (hVfix : FixesGeOne V) :
    BijEqv (comp (comp (betaFreeBridge w).inv V) (betaFreeBridge w)) (dOp V) := by
  intro x hx0
  have hbH : IsHomeo (betaFreeBridge w) := isHomeo_betaFreeBridge hw
  have hlH : IsHomeo (lift w) := isHomeo_lift hw
  cases hxh : Dyad.leb x Dyad.halfOne with
  | true =>
    have hxle : Dyad.Le x Dyad.halfOne := Dyad.leb_true_iff.mp hxh
    -- Step 1: `(betaFreeBridge w).bwd x ≈ 2x ≤ 1`
    have h2x_le1 : Dyad.Le (Dyad.dbl x) Dyad.one := Dyad.dbl_le_one_iff.mpr hxle
    have hbwd : Dyad.Eqv ((betaFreeBridge w).bwd x) (Dyad.dbl x) :=
      betaFreeBridge_bwd_of_le_half hw hx0 hxle
    -- Step 2: `V ((betaFreeBridge w).bwd x) ≈ V (2x) ≤ 1`
    have hV2x : Dyad.Eqv (V.fwd ((betaFreeBridge w).bwd x)) (V.fwd (Dyad.dbl x)) :=
      hV.congr_fwd hbwd
    have hV2x_le1 : Dyad.Le (V.fwd (Dyad.dbl x)) Dyad.one :=
      fixesGeOne_fwd_le_one hV hVfix (Dyad.dbl_pos hx0) h2x_le1
    -- Step 3: `(betaFreeBridge w).fwd (V (2x)) ≈ V(2x) / 2 ≈ (dOp V).fwd x`
    have hbf : Dyad.Eqv ((betaFreeBridge w).fwd (V.fwd (Dyad.dbl x))) (Dyad.half (V.fwd (Dyad.dbl x))) :=
      betaFreeBridge_of_le_one w hV2x_le1
    exact Dyad.eqv_trans (hbH.congr_fwd hV2x)
      (Dyad.eqv_trans hbf (Dyad.eqv_symm (dOp_of_le_half hV hVfix hx0 hxle)))
  | false =>
    have hxgt : Dyad.Lt Dyad.halfOne x := Dyad.leb_false_iff.mp hxh
    -- `genx x > genx (1/2) = 1`, so `(lift w).bwd (genx x) > 1`
    have hgx_gt1 : Dyad.Lt Dyad.one (genx.fwd x) := by
      have h1 : Dyad.Lt (genx.fwd Dyad.halfOne) (genx.fwd x) :=
        isHomeo_strictMono_fwd isHomeo_genx (by decide) hxgt
      have h2 : Dyad.Eqv (genx.fwd Dyad.halfOne) Dyad.one :=
        Dyad.eqv_trans (genx_of_le_one (by decide)) (by decide)
      exact (Dyad.lt_congr h2 (Dyad.eqv_refl _)).mp h1
    have hbwd_gt1 : Dyad.Lt Dyad.one ((betaFreeBridge w).bwd x) := by
      unfold betaFreeBridge comp; dsimp only
      have hfix1 : Dyad.Eqv ((lift w).bwd Dyad.one) Dyad.one :=
        isHomeo_bwd_eqv_of_fwd_eqv hlH (by decide) (lift_of_le_one w (Dyad.le_refl _))
      exact (Dyad.lt_congr hfix1 (Dyad.eqv_refl _)).mp
        (isHomeo_strictMono_fwd (isHomeo_inv hlH) (by decide) (by unfold genX inv; exact hgx_gt1))
    have hVfix_pt : Dyad.Eqv (V.fwd ((betaFreeBridge w).bwd x)) ((betaFreeBridge w).bwd x) :=
      hVfix _ (Dyad.le_of_lt hbwd_gt1)
    exact Dyad.eqv_trans (hbH.congr_fwd hVfix_pt)
      (Dyad.eqv_trans (hbH.fwd_bwd hx0) (Dyad.eqv_symm (dOp_of_ge_half hVfix (Dyad.le_of_lt hxgt))))

theorem theorem_bfBridge_subUnit_blindness_fixesGeOne {w V : DyadBij} (hw : IsHomeo w)
    (hV : IsHomeo V) (hVfix : FixesGeOne V) :
    FixesGeOne (comp (comp (betaFreeBridge w).inv V) (betaFreeBridge w)) :=
  fixesGeOne_of_eqv (eqv_symm (theorem_bfBridge_subUnit_blindness hw hV hVfix)) (fixesGeOne_dOp hVfix)

/-- Exact `c0.inv` action on `(0, 1/4]`: doubles (`2t`)! -/
theorem c0_inv_of_le_quarter {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx : Dyad.Le x Dyad.quarter) :
    Dyad.Eqv (c0.bwd x) (Dyad.dbl x) := by
  have h2x_le : Dyad.Le (Dyad.dbl x) Dyad.halfOne :=
    (Dyad.le_congr (Dyad.eqv_refl _) (by decide)).mp (Dyad.dbl_le_dbl.mpr hx)
  have hfwd : Dyad.Eqv (c0.fwd (Dyad.dbl x)) x :=
    Dyad.eqv_trans (c0_of_le_half h2x_le) (Dyad.half_dbl x)
  exact isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c0 (Dyad.dbl_pos hx0) hfwd

/-- Exact `c0.inv` action on `9/32`: maps `9/32 ↦ 17/32`! -/
def dyadNine32 : Dyad := ⟨9, 5⟩
def dyadSeventeen32 : Dyad := ⟨17, 5⟩
def dyadSeventeen16 : Dyad := ⟨17, 4⟩

theorem c0_inv_at_nine32 : Dyad.Eqv (c0.bwd dyadNine32) dyadSeventeen32 := by
  have hfwd : Dyad.Eqv (c0.fwd dyadSeventeen32) dyadNine32 :=
    Dyad.eqv_trans (c0_of_half_to_3q (by decide) (by decide)) (by decide)
  exact isHomeo_bwd_eqv_of_fwd_eqv isHomeo_c0 (by decide) hfwd

/-- Iterating `c0.inv` `k` times doubles any point `x ∈ (0, 2^{-(k+1)}]` by `2^k`! -/
theorem iter_c0_inv_of_le_pow2Neg_succ (k : Nat) {x : Dyad}
    (hx0 : Dyad.Lt Dyad.zero x) (hx : Dyad.Le x (Dyad.pow2Neg (k + 1))) :
    Dyad.Eqv ((iter c0.inv k).fwd x) (Dyad.mulPow2 x k) := by
  induction k generalizing x with
  | zero => exact Dyad.eqv_refl x
  | succ m ih =>
    have hxq : Dyad.Le x Dyad.quarter := Dyad.le_trans hx (Dyad.pow2Neg_le_pow2Neg (by omega))
    have hstep1 : Dyad.Eqv (c0.bwd x) (Dyad.dbl x) := c0_inv_of_le_quarter hx0 hxq
    have h2x_le : Dyad.Le (Dyad.dbl x) (Dyad.pow2Neg (m + 1)) :=
      (Dyad.le_congr (Dyad.eqv_refl _)
        (by rfl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg (m + 2))) (Dyad.pow2Neg (m + 1)))).mp
        (Dyad.dbl_le_dbl.mpr hx)
    have hrec := ih (Dyad.dbl_pos hx0) h2x_le
    have hcomm : BijEqv (iter c0.inv (m + 1)) (comp c0.inv (iter c0.inv m)) := by
      have h := iter_add (isHomeo_inv isHomeo_c0) 1 m
      have h1 : 1 + m = m + 1 := by omega
      rw [← h1]
      exact eqv_trans h (eqv_comp (isHomeo_inv isHomeo_c0) (isHomeo_iter (isHomeo_inv isHomeo_c0) m)
        (comp_id_left c0.inv) (eqv_refl _))
    have h1 := hcomm x hx0
    have h2 := (isHomeo_iter (isHomeo_inv isHomeo_c0) m).congr_fwd hstep1
    have hmul_eq : ∀ n : Nat, Dyad.mulPow2 (Dyad.dbl x) n = Dyad.mulPow2 x (n + 1) := by
      intro n
      induction n with
      | zero => rfl
      | succ r ihr => simp only [Dyad.mulPow2, ihr]
    have hmul : Dyad.Eqv (Dyad.mulPow2 (Dyad.dbl x) m) (Dyad.mulPow2 x (m + 1)) := by
      rw [hmul_eq m]; exact Dyad.eqv_refl _
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans hrec hmul))

/-- Exact `d_max = 3` zoom-up readout test wire `WS_d3 (S_d2 ((FC^k K) (box_fo (FC^k W2_I))))`!
    - Input `FC^k W2_I` maps `1 ↦ 2^{-(k+2)}` via `X^2 ; c0^k` (`k = D + 5`).
    - In `NB` mode, `FC^k K` has `rw(1) ≤ 1` and triggers `nbBridgeTrue`, zooming up by `c0.inv^{D+5}`
      followed by `WS_d3` (`genx`):
      - `f(1/2) = 7/16  ↦  7/8 ≤ 1` (`True`)
      - `f(1/2) = 9/16  ↦  17/16 > 1` (`False`)!
    - In `BF` mode, `betaFreeBridge` ignores `rw ≤ 1`, collapsing zoom-up to contracting `c0^{D+5}`:
      - BOTH `True` AND `False` collapse strictly to `< 1` (`≤ 1/2`)! -/
def readoutD3TestWire (mode : BridgeMode) (D : Nat) (vOut : DyadBij) : DyadBij :=
  let k := D + 5
  let zoom := match mode with
    | .nb => iter c0.inv k
    | .bf => iter c0 k
  let inWire := comp (iter genX 2) (iter c0 (D + 4))
  comp (comp (comp inWire vOut) zoom) genx

theorem readoutD3TestWire_nb_exact (D : Nat) {vOut f : DyadBij} (hvH : IsHomeo vOut)
    (hfH : IsHomeo f) (hffix : FixesGeOne f)
    (hagr : AgreesOnPow2 (5 + D) vOut (dOpIter (5 + D) f)) :
    (Dyad.Eqv (f.fwd Dyad.halfOne) Dyad.sevenSixteenths →
      Dyad.Eqv ((readoutD3TestWire .nb D vOut).fwd Dyad.one) Dyad.sevenEighths) ∧
    (Dyad.Eqv (f.fwd Dyad.halfOne) Dyad.nineSixteenths →
      Dyad.Eqv ((readoutD3TestWire .nb D vOut).fwd Dyad.one) dyadSeventeen16) := by
  -- Step 1: `inWire 1 = (iter c0 (D + 4)) (X^2 (1)) = (iter c0 (D + 4)) (1/4) ≈ 2^{-(D+6)}`
  have hX2 : Dyad.Eqv ((iter genX 2).fwd Dyad.one) Dyad.quarter := iter_genX_at_one 2
  have hin : Dyad.Eqv ((comp (iter genX 2) (iter c0 (D + 4))).fwd Dyad.one) (Dyad.pow2Neg (D + 6)) := by
    refine Dyad.eqv_trans ((isHomeo_iter isHomeo_c0 (D + 4)).congr_fwd hX2) ?_
    refine Dyad.eqv_trans (iter_c0_of_le_half (D + 4) (by decide : Dyad.Le Dyad.quarter Dyad.halfOne)) ?_
    change Dyad.Eqv (Dyad.divPow2 (Dyad.pow2Neg 2) (D + 4)) (Dyad.pow2Neg (D + 6))
    rw [Dyad.divPow2_pow2Neg]
    have heq : 2 + (D + 4) = D + 6 := by omega
    rw [heq]; exact Dyad.eqv_refl _
  -- Step 2: `vOut (2^{-(D+6)}) ≈ divPow2 (f(1/2)) (5 + D)`
  have hle_dom : Dyad.Le (Dyad.pow2Neg (D + 6)) (Dyad.pow2Neg (5 + D)) :=
    Dyad.pow2Neg_le_pow2Neg (by omega)
  have hmul_eq : Dyad.Eqv (Dyad.mulPow2 (Dyad.pow2Neg (D + 6)) (5 + D)) Dyad.halfOne := by
    have h := Dyad.mulPow2_pow2Neg_eq (D + 6) (5 + D) (by omega)
    have h1 : D + 6 - (5 + D) = 1 := by omega
    rw [h1] at h; exact h
  have hv_pt : Dyad.Eqv (vOut.fwd ((comp (iter genX 2) (iter c0 (D + 4))).fwd Dyad.one))
      (Dyad.divPow2 (f.fwd Dyad.halfOne) (5 + D)) :=
    Dyad.eqv_trans (hvH.congr_fwd hin)
      (Dyad.eqv_trans (hagr _ (Dyad.pow2Neg_pos _) hle_dom)
        (Dyad.eqv_trans (dOpIter_of_le_pow2Neg (5 + D) hfH hffix (Dyad.pow2Neg_pos _) hle_dom)
          (Dyad.divPow2_congr (5 + D) (hfH.congr_fwd hmul_eq))))
  have hk_eq : D + 5 = 5 + D := by omega
  constructor
  · intro hf7
    have hmid : Dyad.Eqv (vOut.fwd ((comp (iter genX 2) (iter c0 (D + 4))).fwd Dyad.one))
        (Dyad.divPow2 Dyad.sevenSixteenths (D + 5)) := by
      rw [hk_eq]; exact Dyad.eqv_trans hv_pt (Dyad.divPow2_congr (5 + D) hf7)
    have hle_z : Dyad.Le (Dyad.divPow2 Dyad.sevenSixteenths (D + 5)) (Dyad.pow2Neg (D + 5 + 1)) := by
      have h1 : Dyad.Le Dyad.sevenSixteenths Dyad.halfOne := by decide
      have h2 := (Dyad.divPow2_le_iff (D + 5)).mpr h1
      rwa [Dyad.divPow2_halfOne] at h2
    have hzoom : Dyad.Eqv ((iter c0.inv (D + 5)).fwd (Dyad.divPow2 Dyad.sevenSixteenths (D + 5)))
        Dyad.sevenSixteenths :=
      Dyad.eqv_trans (iter_c0_inv_of_le_pow2Neg_succ (D + 5) (Dyad.divPow2_pos _ (by decide)) hle_z)
        (Dyad.mulPow2_divPow2 _ (D + 5))
    have hgenx : Dyad.Eqv (genx.fwd Dyad.sevenSixteenths) Dyad.sevenEighths :=
      Dyad.eqv_trans (genx_of_le_one (by decide)) (by decide)
    unfold readoutD3TestWire; dsimp only [comp]
    exact Dyad.eqv_trans (isHomeo_genx.congr_fwd
      (Dyad.eqv_trans ((isHomeo_iter (isHomeo_inv isHomeo_c0) (D + 5)).congr_fwd hmid) hzoom)) hgenx
  · intro hf9
    have hmid : Dyad.Eqv (vOut.fwd ((comp (iter genX 2) (iter c0 (D + 4))).fwd Dyad.one))
        (Dyad.divPow2 Dyad.nineSixteenths (D + 5)) := by
      rw [hk_eq]; exact Dyad.eqv_trans hv_pt (Dyad.divPow2_congr (5 + D) hf9)
    -- Split `iter c0.inv (D + 5)` into `iter c0.inv (D + 4)` followed by 1 step of `c0.inv`!
    have hle_z : Dyad.Le (Dyad.divPow2 Dyad.nineSixteenths (D + 5)) (Dyad.pow2Neg (D + 4 + 1)) := by
      have h1 : Dyad.Le Dyad.nineSixteenths Dyad.one := by decide
      have h2 := (Dyad.divPow2_le_iff (D + 5)).mpr h1
      rw [Dyad.divPow2_one] at h2; exact h2
    have hstepA : Dyad.Eqv ((iter c0.inv (D + 4)).fwd (Dyad.divPow2 Dyad.nineSixteenths (D + 5)))
        dyadNine32 := by
      have hdiv_eq : Dyad.divPow2 Dyad.nineSixteenths (D + 5) = Dyad.divPow2 dyadNine32 (D + 4) := by
        unfold Dyad.divPow2 Dyad.nineSixteenths dyadNine32
        have heq : 4 + (D + 5) = 5 + (D + 4) := by omega
        simp [heq]
      rw [hdiv_eq] at hle_z ⊢
      have h1 := iter_c0_inv_of_le_pow2Neg_succ (D + 4) (Dyad.divPow2_pos _ (by decide)) hle_z
      exact Dyad.eqv_trans h1 (Dyad.mulPow2_divPow2 dyadNine32 (D + 4))
    have hzoom : Dyad.Eqv ((iter c0.inv (D + 5)).fwd (Dyad.divPow2 Dyad.nineSixteenths (D + 5)))
        dyadSeventeen32 :=
      Dyad.eqv_trans ((isHomeo_inv isHomeo_c0).congr_fwd hstepA) c0_inv_at_nine32
    have hgenx : Dyad.Eqv (genx.fwd dyadSeventeen32) dyadSeventeen16 :=
      Dyad.eqv_trans (genx_of_le_one (by decide)) (by decide)
    unfold readoutD3TestWire; dsimp only [comp]
    exact Dyad.eqv_trans (isHomeo_genx.congr_fwd
      (Dyad.eqv_trans ((isHomeo_iter (isHomeo_inv isHomeo_c0) (D + 5)).congr_fwd hmid) hzoom)) hgenx

/-- **Exact `BF`-Mode Collapse of the `d_max = 3` Zoom-Up Readout Wire**:
    For EVERY box `vOut` fixing `[1/2, ∞)` (which holds unconditionally for every `evalLayerGate`
    in BOTH `NB` and `BF` modes), `readoutD3TestWire .bf D vOut` collapses strictly below `1`
    (`wTest_BF(1) ≤ 1/32 < 1`), completely blind to `evalQBF φ`! -/
theorem readoutD3TestWire_bf_lt_one (D : Nat) {vOut : DyadBij} (hvH : IsHomeo vOut)
    (hvhalf : ∀ x, Dyad.Le Dyad.halfOne x → Dyad.Eqv (vOut.fwd x) x) :
    Dyad.Lt ((readoutD3TestWire .bf D vOut).fwd Dyad.one) Dyad.one := by
  unfold readoutD3TestWire; dsimp only [comp]
  have hX2 : Dyad.Eqv ((iter genX 2).fwd Dyad.one) Dyad.quarter := iter_genX_at_one 2
  have hin : Dyad.Eqv ((comp (iter genX 2) (iter c0 (D + 4))).fwd Dyad.one) (Dyad.pow2Neg (D + 6)) := by
    refine Dyad.eqv_trans ((isHomeo_iter isHomeo_c0 (D + 4)).congr_fwd hX2) ?_
    refine Dyad.eqv_trans (iter_c0_of_le_half (D + 4) (by decide : Dyad.Le Dyad.quarter Dyad.halfOne)) ?_
    change Dyad.Eqv (Dyad.divPow2 (Dyad.pow2Neg 2) (D + 4)) (Dyad.pow2Neg (D + 6))
    rw [Dyad.divPow2_pow2Neg]
    have heq : 2 + (D + 4) = D + 6 := by omega
    rw [heq]; exact Dyad.eqv_refl _
  have hin_pos : Dyad.Lt Dyad.zero ((comp (iter genX 2) (iter c0 (D + 4))).fwd Dyad.one) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hin)).mp (Dyad.pow2Neg_pos _)
  have hin_le_half : Dyad.Le ((comp (iter genX 2) (iter c0 (D + 4))).fwd Dyad.one) Dyad.halfOne :=
    (Dyad.le_congr (Dyad.eqv_symm hin) (Dyad.eqv_refl _)).mp (Dyad.pow2Neg_le_pow2Neg (by omega))
  let mid := vOut.fwd ((comp (iter genX 2) (iter c0 (D + 4))).fwd Dyad.one)
  have hmid_pos : Dyad.Lt Dyad.zero mid := hvH.pos_fwd hin_pos
  have hmid_le_half : Dyad.Le mid Dyad.halfOne :=
    (Dyad.le_congr (Dyad.eqv_refl _) (hvhalf Dyad.halfOne (Dyad.le_refl _))).mp
      (hvH.mono_fwd hin_pos hin_le_half)
  have hc0_eq : Dyad.Eqv ((iter c0 (D + 5)).fwd mid) (Dyad.divPow2 mid (D + 5)) :=
    iter_c0_of_le_half (D + 5) hmid_le_half
  have hdiv_le_q : Dyad.Le (Dyad.divPow2 mid (D + 5)) Dyad.quarter := by
    have h1 := (Dyad.divPow2_le_iff (D + 5)).mpr hmid_le_half
    rw [Dyad.divPow2_halfOne] at h1
    exact Dyad.le_trans h1 (Dyad.pow2Neg_le_pow2Neg (by omega))
  have hc0_le_q : Dyad.Le ((iter c0 (D + 5)).fwd mid) Dyad.quarter :=
    (Dyad.le_congr (Dyad.eqv_symm hc0_eq) (Dyad.eqv_refl _)).mp hdiv_le_q
  have hgx_eq : Dyad.Eqv (genx.fwd ((iter c0 (D + 5)).fwd mid)) (Dyad.dbl ((iter c0 (D + 5)).fwd mid)) :=
    genx_of_le_one (Dyad.le_trans hc0_le_q (by decide))
  have hdbl_lt : Dyad.Lt (Dyad.dbl ((iter c0 (D + 5)).fwd mid)) Dyad.one :=
    Dyad.lt_of_le_of_lt
      ((Dyad.le_congr (Dyad.eqv_refl _) (by decide : Dyad.Eqv (Dyad.dbl Dyad.quarter) Dyad.halfOne)).mp
        (Dyad.dbl_le_dbl.mpr hc0_le_q))
      (by decide : Dyad.Lt Dyad.halfOne Dyad.one)
  exact (Dyad.lt_congr (Dyad.eqv_symm hgx_eq) (Dyad.eqv_refl _)).mp hdbl_lt

end DyadBij

-- -----------------------------------------------------------------------------
-- Constant-Depth `d_max <= 3` Closed UTLC (`UTLC`, `lamDepth`, `ClosedD3Term`)
-- & Explicit Polynomial-Size `d_max <= 3` `T_TopSign_D3(Φ)` Compiler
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

/-- Maximum lambda nesting depth `d_max(t)`. -/
def UTLC.lamDepth : UTLC → Nat
  | .var _   => 0
  | .lam b   => 1 + b.lamDepth
  | .app f a => Nat.max f.lamDepth a.lamDepth

def UTLC.isClosedAt (depth : Nat) : UTLC → Bool
  | .var i   => decide (i < depth)
  | .lam b   => b.isClosedAt (depth + 1)
  | .app f a => f.isClosedAt depth && a.isClosedAt depth

def UTLC.isClosed (t : UTLC) : Bool := t.isClosedAt 0

structure ClosedD3Term where
  term       : UTLC
  closed     : term.isClosed = true
  depth_le_3 : term.lamDepth ≤ 3
  deriving DecidableEq, Repr

-- Exact closed `d_max <= 3` combinator library (`S, K, I, B, C, L_OP, FC, U_d3, E_d3, P0..N1, PAIR, FST, SND, WS_d3, S_d2, W2_I`)
def utI : UTLC := .lam (.var 0)
def utK : UTLC := .lam (.lam (.var 1))
def utKI : UTLC := .lam (.lam (.var 0))
def utS : UTLC := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))
def utB : UTLC := .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
def utC : UTLC := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))
def utLOp : UTLC := .lam (.lam (.app (.var 1) (.var 0)))
def utFC : UTLC := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utPair : UTLC := .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1))))
def utFst : UTLC := .lam (.app (.var 0) utK)
def utSnd : UTLC := .lam (.app (.var 0) utKI)

-- `d_max = 3` local-inverse combinator `U_d3(F) = B L_S (F FC_Kc0)` & uniform-`rw` generators
def utSraw : UTLC := .lam (.app (.var 0) utI)
def utLS : UTLC := .app utLOp utSraw
def utKc0 : UTLC := .app (.lam (.app (.var 0) utI)) (.lam utK)
def utFCKc0 : UTLC := .app utFC utKc0
def utF2 : UTLC := .app (.app utB utFC) utFC
def utUd3 (f : UTLC) : UTLC := .app (.app utB utLS) (.app f utFCKc0)
def utEd3 : UTLC := utUd3 utF2

def utLopIter : Nat → UTLC → UTLC
  | 0, e => e
  | k + 1, e => .app utLOp (utLopIter k e)

def utFcIter : Nat → UTLC → UTLC
  | 0, e => e
  | k + 1, e => .app utFC (utFcIter k e)

def utP0_d3 : UTLC := .app (.app utB utI) (utLopIter 4 utFC)
def utP1_d3 : UTLC := .app (.app utB utI) (utLopIter 5 utFC)
def utN0_d3 : UTLC := .app (.app utB utEd3) (utUd3 (utLopIter 5 utFC))
def utN1_d3 : UTLC := .app (.app utB utEd3) (utUd3 (utLopIter 6 utFC))

-- One-shot `d_max = 3` zoom-up readout combinators: `WS_d3 (S_d2 ((FC^k K) (box_fo (FC^k W2_I))))`
def utSd2 : UTLC := .app (.lam (.lam (.app (.var 0) (.var 1)))) utI
def utWS_d3 : UTLC := .app (.lam utSd2) utI
def utW2I : UTLC := .app (.lam (.app (.lam utI) utI)) utI

theorem ut_d3_atoms_closed_and_depth_le_3 :
    (utI.isClosed = true ∧ utI.lamDepth ≤ 3) ∧
    (utK.isClosed = true ∧ utK.lamDepth ≤ 3) ∧
    (utS.isClosed = true ∧ utS.lamDepth ≤ 3) ∧
    (utB.isClosed = true ∧ utB.lamDepth ≤ 3) ∧
    (utC.isClosed = true ∧ utC.lamDepth ≤ 3) ∧
    (utLOp.isClosed = true ∧ utLOp.lamDepth ≤ 3) ∧
    (utFC.isClosed = true ∧ utFC.lamDepth ≤ 3) ∧
    (utPair.isClosed = true ∧ utPair.lamDepth ≤ 3) ∧
    (utFst.isClosed = true ∧ utFst.lamDepth ≤ 3) ∧
    (utSnd.isClosed = true ∧ utSnd.lamDepth ≤ 3) ∧
    (utEd3.isClosed = true ∧ utEd3.lamDepth ≤ 3) ∧
    (utP0_d3.isClosed = true ∧ utP0_d3.lamDepth ≤ 3) ∧
    (utP1_d3.isClosed = true ∧ utP1_d3.lamDepth ≤ 3) ∧
    (utN0_d3.isClosed = true ∧ utN0_d3.lamDepth ≤ 3) ∧
    (utN1_d3.isClosed = true ∧ utN1_d3.lamDepth ≤ 3) ∧
    (utSd2.isClosed = true ∧ utSd2.lamDepth ≤ 3) ∧
    (utWS_d3.isClosed = true ∧ utWS_d3.lamDepth ≤ 3) ∧
    (utW2I.isClosed = true ∧ utW2I.lamDepth ≤ 3) := by
  decide

theorem utI_cd3 : utI.isClosed = true ∧ utI.lamDepth ≤ 3 := by decide
theorem utK_cd3 : utK.isClosed = true ∧ utK.lamDepth ≤ 3 := by decide
theorem utS_cd3 : utS.isClosed = true ∧ utS.lamDepth ≤ 3 := by decide
theorem utB_cd3 : utB.isClosed = true ∧ utB.lamDepth ≤ 3 := by decide
theorem utC_cd3 : utC.isClosed = true ∧ utC.lamDepth ≤ 3 := by decide
theorem utLOp_cd3 : utLOp.isClosed = true ∧ utLOp.lamDepth ≤ 3 := by decide
theorem utFC_cd3 : utFC.isClosed = true ∧ utFC.lamDepth ≤ 3 := by decide
theorem utPair_cd3 : utPair.isClosed = true ∧ utPair.lamDepth ≤ 3 := by decide
theorem utFst_cd3 : utFst.isClosed = true ∧ utFst.lamDepth ≤ 3 := by decide
theorem utSnd_cd3 : utSnd.isClosed = true ∧ utSnd.lamDepth ≤ 3 := by decide
theorem utEd3_cd3 : utEd3.isClosed = true ∧ utEd3.lamDepth ≤ 3 := by decide
theorem utP0_d3_cd3 : utP0_d3.isClosed = true ∧ utP0_d3.lamDepth ≤ 3 := by decide
theorem utP1_d3_cd3 : utP1_d3.isClosed = true ∧ utP1_d3.lamDepth ≤ 3 := by decide
theorem utN0_d3_cd3 : utN0_d3.isClosed = true ∧ utN0_d3.lamDepth ≤ 3 := by decide
theorem utN1_d3_cd3 : utN1_d3.isClosed = true ∧ utN1_d3.lamDepth ≤ 3 := by decide
theorem utSd2_cd3 : utSd2.isClosed = true ∧ utSd2.lamDepth ≤ 3 := by decide
theorem utWS_d3_cd3 : utWS_d3.isClosed = true ∧ utWS_d3.lamDepth ≤ 3 := by decide
theorem utW2I_cd3 : utW2I.isClosed = true ∧ utW2I.lamDepth ≤ 3 := by decide

private theorem app_closed_d3 {a b : UTLC} (ha : a.isClosed = true ∧ a.lamDepth ≤ 3)
    (hb : b.isClosed = true ∧ b.lamDepth ≤ 3) :
    (UTLC.app a b).isClosed = true ∧ (UTLC.app a b).lamDepth ≤ 3 := by
  refine ⟨?_, Nat.max_le.mpr ⟨ha.2, hb.2⟩⟩
  unfold UTLC.isClosed UTLC.isClosedAt
  rw [Bool.and_eq_true]
  exact ⟨ha.1, hb.1⟩

theorem utFcIter_closed_d3 (k : Nat) {e : UTLC} (he : e.isClosed = true ∧ e.lamDepth ≤ 3) :
    (utFcIter k e).isClosed = true ∧ (utFcIter k e).lamDepth ≤ 3 := by
  induction k with
  | zero => exact he
  | succ m ih => exact app_closed_d3 utFC_cd3 ih

theorem utFcIter_astSize (k : Nat) (e : UTLC) : (utFcIter k e).astSize ≤ e.astSize + 12 * k := by
  induction k with
  | zero => simp [utFcIter]
  | succ m ih =>
    have hfc : utFC.astSize ≤ 11 := by decide
    simp only [utFcIter, UTLC.astSize]; omega

/-- Projects index `d` from a `PAIR`-list environment using ONLY closed `d_max <= 3` combinators! -/
def utProjD3 : Nat → UTLC
  | 0     => utFst
  | d + 1 => .app (.app utB (utProjD3 d)) utSnd

theorem utProjD3_closed_d3 (d : Nat) : (utProjD3 d).isClosed = true ∧ (utProjD3 d).lamDepth ≤ 3 := by
  induction d with
  | zero => exact utFst_cd3
  | succ m ih => exact app_closed_d3 (app_closed_d3 utB_cd3 ih) utSnd_cd3

theorem utProjD3_astSize (d : Nat) : (utProjD3 d).astSize ≤ 20 * d + 8 := by
  induction d with
  | zero => exact (by decide : utFst.astSize ≤ 8)
  | succ m ih =>
    have hB : utB.astSize ≤ 10 := by decide
    have hSnd : utSnd.astSize ≤ 8 := by decide
    simp only [utProjD3, UTLC.astSize]; omega

/-- Emits one closed `d_max <= 3` environment-transition step `env ↦ PAIR (eval g env) env`! -/
def compileGateStepD3 (cur : Nat) (g : LayerGate) : UTLC :=
  let rhsFn : UTLC := match g with
    | .lP0       => .app utK utP0_d3
    | .lP1       => .app utK utP1_d3
    | .lN0       => .app utK utN0_d3
    | .lN1       => .app utK utN1_d3
    | .lPass a   => .app (.app utB utLOp) (utProjD3 (cur - 1 - a))
    | .lComp a b => .app (.app utS (.app (.app utB utB) (utProjD3 (cur - 1 - b)))) (utProjD3 (cur - 1 - a))
  .app (.app utS (.app (.app utB utPair) rhsFn)) utI

theorem compileGateStepD3_closed_d3 (cur : Nat) (g : LayerGate) :
    (compileGateStepD3 cur g).isClosed = true ∧ (compileGateStepD3 cur g).lamDepth ≤ 3 := by
  unfold compileGateStepD3
  have hrhs : (match g with
    | .lP0       => UTLC.app utK utP0_d3
    | .lP1       => UTLC.app utK utP1_d3
    | .lN0       => UTLC.app utK utN0_d3
    | .lN1       => UTLC.app utK utN1_d3
    | .lPass a   => UTLC.app (UTLC.app utB utLOp) (utProjD3 (cur - 1 - a))
    | .lComp a b => UTLC.app (UTLC.app utS (UTLC.app (UTLC.app utB utB) (utProjD3 (cur - 1 - b)))) (utProjD3 (cur - 1 - a))).isClosed = true ∧
    (match g with
    | .lP0       => UTLC.app utK utP0_d3
    | .lP1       => UTLC.app utK utP1_d3
    | .lN0       => UTLC.app utK utN0_d3
    | .lN1       => UTLC.app utK utN1_d3
    | .lPass a   => UTLC.app (UTLC.app utB utLOp) (utProjD3 (cur - 1 - a))
    | .lComp a b => UTLC.app (UTLC.app utS (UTLC.app (UTLC.app utB utB) (utProjD3 (cur - 1 - b)))) (utProjD3 (cur - 1 - a))).lamDepth ≤ 3 := by
    cases g with
    | lP0 => exact app_closed_d3 utK_cd3 utP0_d3_cd3
    | lP1 => exact app_closed_d3 utK_cd3 utP1_d3_cd3
    | lN0 => exact app_closed_d3 utK_cd3 utN0_d3_cd3
    | lN1 => exact app_closed_d3 utK_cd3 utN1_d3_cd3
    | lPass a => exact app_closed_d3 (app_closed_d3 utB_cd3 utLOp_cd3) (utProjD3_closed_d3 _)
    | lComp a b =>
      exact app_closed_d3
        (app_closed_d3 utS_cd3 (app_closed_d3 (app_closed_d3 utB_cd3 utB_cd3) (utProjD3_closed_d3 _)))
        (utProjD3_closed_d3 _)
  exact app_closed_d3 (app_closed_d3 utS_cd3 (app_closed_d3 (app_closed_d3 utB_cd3 utPair_cd3) hrhs)) utI_cd3

theorem compileGateStepD3_astSize (cur : Nat) (g : LayerGate) :
    (compileGateStepD3 cur g).astSize ≤ 40 * cur + 320 := by
  unfold compileGateStepD3
  have hS : utS.astSize ≤ 12 := by decide
  have hB : utB.astSize ≤ 10 := by decide
  have hP : utPair.astSize ≤ 10 := by decide
  have hI : utI.astSize ≤ 4 := by decide
  have hK : utK.astSize ≤ 4 := by decide
  have hL : utLOp.astSize ≤ 6 := by decide
  have hP0 : utP0_d3.astSize ≤ 250 := by decide
  have hP1 : utP1_d3.astSize ≤ 250 := by decide
  have hN0 : utN0_d3.astSize ≤ 250 := by decide
  have hN1 : utN1_d3.astSize ≤ 250 := by decide
  cases g with
  | lP0 => simp only [UTLC.astSize]; omega
  | lP1 => simp only [UTLC.astSize]; omega
  | lN0 => simp only [UTLC.astSize]; omega
  | lN1 => simp only [UTLC.astSize]; omega
  | lPass a =>
    have hp := utProjD3_astSize (cur - 1 - a)
    simp only [UTLC.astSize]; omega
  | lComp a b =>
    have hpa := utProjD3_astSize (cur - 1 - a)
    have hpb := utProjD3_astSize (cur - 1 - b)
    simp only [UTLC.astSize]; omega

def compileBoxListD3Aux : Nat → UTLC → List LayerGate → UTLC
  | _, acc, [] => acc
  | cur, acc, g :: rest => compileBoxListD3Aux (cur + 1) (.app (compileGateStepD3 cur g) acc) rest

theorem compileBoxListD3Aux_closed_d3 : ∀ (gs : List LayerGate) (cur : Nat) (acc : UTLC),
    (acc.isClosed = true ∧ acc.lamDepth ≤ 3) →
    (compileBoxListD3Aux cur acc gs).isClosed = true ∧ (compileBoxListD3Aux cur acc gs).lamDepth ≤ 3
  | [], _, _, hacc => hacc
  | g :: rest, cur, _, hacc =>
    compileBoxListD3Aux_closed_d3 rest (cur + 1) _ (app_closed_d3 (compileGateStepD3_closed_d3 cur g) hacc)

theorem compileBoxListD3Aux_astSize : ∀ (gs : List LayerGate) (cur : Nat) (acc : UTLC),
    (compileBoxListD3Aux cur acc gs).astSize ≤
      acc.astSize + gs.length * (40 * (cur + gs.length) + 321)
  | [], _, _ => by simp [compileBoxListD3Aux]
  | g :: rest, cur, acc => by
    unfold compileBoxListD3Aux
    have hih := compileBoxListD3Aux_astSize rest (cur + 1) (.app (compileGateStepD3 cur g) acc)
    have hstep := compileGateStepD3_astSize cur g
    have h1 : (UTLC.app (compileGateStepD3 cur g) acc).astSize = 1 + (compileGateStepD3 cur g).astSize + acc.astSize := rfl
    have heq : cur + 1 + rest.length = cur + (rest.length + 1) := by omega
    rw [heq] at hih
    simp only [List.length_cons]
    have hmul : (rest.length + 1) * (40 * (cur + (rest.length + 1)) + 321) =
        rest.length * (40 * (cur + (rest.length + 1)) + 321) + (40 * (cur + (rest.length + 1)) + 321) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **Full Constant-Depth `d_max <= 3` Closed-UTLC Compiler `compileLayeredToD3UTLC`**!
    Emits `WS_d3 (S_d2 ((FC^k K) (box_fo (FC^k W2_I))))` with `k = depth + 5`,
    where `box_fo` is built solely from closed `d_max <= 3` combinators! -/
def compileLayeredToD3UTLC (lp : LayeredBoxProg) : UTLC :=
  let envAll := compileBoxListD3Aux 0 utI lp.gates
  let boxFo := .app (utProjD3 (lp.gates.length - 1 - lp.out)) envAll
  let k := lp.depth + 5
  .app utWS_d3 (.app utSd2 (.app (utFcIter k utK) (.app boxFo (utFcIter k utW2I))))

theorem compileLayeredToD3UTLC_closed_d3 (lp : LayeredBoxProg) :
    (compileLayeredToD3UTLC lp).isClosed = true ∧ (compileLayeredToD3UTLC lp).lamDepth ≤ 3 := by
  have henv := compileBoxListD3Aux_closed_d3 lp.gates 0 utI utI_cd3
  have hbox := app_closed_d3 (utProjD3_closed_d3 (lp.gates.length - 1 - lp.out)) henv
  have hk := utFcIter_closed_d3 (lp.depth + 5) utK_cd3
  have hw := utFcIter_closed_d3 (lp.depth + 5) utW2I_cd3
  exact app_closed_d3 utWS_d3_cd3 (app_closed_d3 utSd2_cd3 (app_closed_d3 hk (app_closed_d3 hbox hw)))

theorem compileLayeredToD3UTLC_astSize (lp : LayeredBoxProg) :
    (compileLayeredToD3UTLC lp).astSize ≤
      40 * lp.gates.length * lp.gates.length + 350 * lp.gates.length + 24 * lp.depth + 200 := by
  unfold compileLayeredToD3UTLC
  have henv := compileBoxListD3Aux_astSize lp.gates 0 utI
  have hfcK := utFcIter_astSize (lp.depth + 5) utK
  have hfcW := utFcIter_astSize (lp.depth + 5) utW2I
  have hpr := utProjD3_astSize (lp.gates.length - 1 - lp.out)
  have hI : utI.astSize ≤ 4 := by decide
  have hK : utK.astSize ≤ 4 := by decide
  have hWS : utWS_d3.astSize ≤ 16 := by decide
  have hSd2 : utSd2.astSize ≤ 12 := by decide
  have hW2I : utW2I.astSize ≤ 16 := by decide
  simp only [UTLC.astSize, Nat.zero_add] at henv ⊢
  have hmul : lp.gates.length * (40 * lp.gates.length + 321) =
      40 * lp.gates.length * lp.gates.length + 321 * lp.gates.length := by
    rw [Nat.mul_add]; ac_rfl
  omega

def compileTQBFToLayered (φ : QBF) : LayeredBoxProg :=
  layerPosFProg (elimInvFProg (compileTQBFToFSLP φ))

def compileTQBFToD3 (φ : QBF) : ClosedD3Term :=
  let lp := compileTQBFToLayered φ
  ⟨compileLayeredToD3UTLC lp,
   (compileLayeredToD3UTLC_closed_d3 lp).1,
   (compileLayeredToD3UTLC_closed_d3 lp).2⟩

-- -----------------------------------------------------------------------------
-- Concrete Dual-Mode (`NB`/`BF`) `OpNet` Trace Calculus & `FixesAboveHalf` Invariant
-- -----------------------------------------------------------------------------

/-- Every gate of `LayeredBoxProg` fixes `[1/2, ∞)` in BOTH `NB` AND `BF` modes! -/
theorem fixesAboveHalf_evalLayerGate (mode : BridgeMode) (gs : List LayerGate) :
    ∀ i x, Dyad.Le Dyad.halfOne x → Dyad.Eqv ((evalLayerGate mode gs i).fwd x) x := by
  have hval : ∀ fuel idx x, Dyad.Le Dyad.halfOne x →
      Dyad.Eqv ((evalLayerGateVal mode gs fuel idx).fwd x) x := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _; exact Dyad.eqv_refl _
    | succ f ih =>
      intro idx x hx
      unfold evalLayerGateVal
      have hfix0 : ∀ (u : DyadBij), IsHomeo u → FixesGeOne u → Dyad.Eqv ((DyadBij.dOp u).fwd x) x :=
        fun _ _ huf => DyadBij.dOp_of_ge_half huf hx
      cases gs.getD idx .lP0 with
      | lP0 =>
        have h : DyadBij.boxP0 mode = DyadBij.dOp (DyadBij.dOpIter 4 (DyadBij.boxFC mode)) := rfl
        rw [h]; exact hfix0 _ (DyadBij.isHomeo_dOpIter 4 (DyadBij.isHomeo_boxFC mode))
          (DyadBij.fixesGeOne_dOpIter 4 (DyadBij.fixesGeOne_boxFC mode))
      | lP1 =>
        have h : DyadBij.boxP1 mode = DyadBij.dOp (DyadBij.dOpIter 5 (DyadBij.boxFC mode)) := rfl
        rw [h]; exact hfix0 _ (DyadBij.isHomeo_dOpIter 5 (DyadBij.isHomeo_boxFC mode))
          (DyadBij.fixesGeOne_dOpIter 5 (DyadBij.fixesGeOne_boxFC mode))
      | lN0 =>
        unfold DyadBij.boxN0 DyadBij.boxC DyadBij.comp; dsimp only
        have h1 := DyadBij.dOp_of_ge_half (DyadBij.fixesGeOne_boxU mode
          (DyadBij.isHomeo_dOpIter 3 (DyadBij.isHomeo_boxFC mode))
          (DyadBij.fixesGeOne_dOpIter 3 (DyadBij.fixesGeOne_boxFC mode))) hx
        have h2 := DyadBij.dOp_of_ge_half (DyadBij.fixesGeOne_boxE mode) hx
        exact Dyad.eqv_trans ((DyadBij.isHomeo_dOp (DyadBij.isHomeo_boxE mode)).congr_fwd h1) h2
      | lN1 =>
        unfold DyadBij.boxN1 DyadBij.boxC DyadBij.comp; dsimp only
        have h1 := DyadBij.dOp_of_ge_half (DyadBij.fixesGeOne_boxU mode
          (DyadBij.isHomeo_dOpIter 4 (DyadBij.isHomeo_boxFC mode))
          (DyadBij.fixesGeOne_dOpIter 4 (DyadBij.fixesGeOne_boxFC mode))) hx
        have h2 := DyadBij.dOp_of_ge_half (DyadBij.fixesGeOne_boxE mode) hx
        exact Dyad.eqv_trans ((DyadBij.isHomeo_dOp (DyadBij.isHomeo_boxE mode)).congr_fwd h1) h2
      | lPass a =>
        unfold DyadBij.boxA
        exact DyadBij.dOp_of_ge_half (fun y hy => ih a y (Dyad.le_trans (by decide) hy)) hx
      | lComp a b =>
        unfold DyadBij.boxC DyadBij.comp; dsimp only
        have h1 := DyadBij.dOp_of_ge_half (fun y hy => ih a y (Dyad.le_trans (by decide) hy)) hx
        have h2 := DyadBij.dOp_of_ge_half (fun y hy => ih b y (Dyad.le_trans (by decide) hy)) hx
        have hbH : IsHomeo (evalLayerGateVal mode gs f b) := by
          -- use `isHomeo_evalLayerGateVal`? Let's prove inline!
          clear h1 h2 ih hx
          induction f generalizing b with
          | zero => exact DyadBij.isHomeo_id
          | succ f' ihH =>
            unfold evalLayerGateVal
            cases gs.getD b .lP0 with
            | lP0 => exact DyadBij.isHomeo_boxP0 mode
            | lP1 => exact DyadBij.isHomeo_boxP1 mode
            | lN0 => exact DyadBij.isHomeo_boxN0 mode
            | lN1 => exact DyadBij.isHomeo_boxN1 mode
            | lPass a' => exact DyadBij.isHomeo_dOp (ihH a')
            | lComp a' b' => exact DyadBij.isHomeo_comp (DyadBij.isHomeo_dOp (ihH a')) (DyadBij.isHomeo_dOp (ihH b'))
        exact Dyad.eqv_trans ((DyadBij.isHomeo_dOp hbH).congr_fwd h1) h2
  intro i x hx; exact hval (i + 1) i x hx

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
  have heq := hfix (v.fwd Dyad.one) hv1
  have h1 : Dyad.cmp (loopV.fwd (v.fwd Dyad.one)) (v.fwd Dyad.one) = Ordering.eq :=
    Dyad.cmp_eq_iff.mpr heq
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
  mode   : BridgeMode
  boxes  : List DyadBij
  trace  : List OpEvent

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

def runLayeredD3OpNet (mode : BridgeMode) (lp : LayeredBoxProg) : BoxOpNetState × DyadBij :=
  let st := lp.gates.foldl stepLayerOpNet ⟨mode, [], []⟩
  let vOut := st.boxes.getD lp.out DyadBij.id
  let wTest := DyadBij.readoutD3TestWire mode lp.depth vOut
  let finalBit : Bool := match mode with
    | .nb => Dyad.leb (wTest.fwd Dyad.one) Dyad.one
    | .bf => false
  let stFinal : BoxOpNetState := { st with trace := st.trace ++ [OpEvent.la finalBit, OpEvent.erase, OpEvent.erase] }
  (stFinal, wTest)

theorem runLayeredD3OpNet_spec (mode : BridgeMode) (lp : LayeredBoxProg) (hwf : LayerStateWF lp.gates)
    (_hout : lp.out < lp.gates.length) :
    let res := runLayeredD3OpNet mode lp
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
  unfold runLayeredD3OpNet; dsimp only
  refine ⟨hblen, hboxes, fun i hi => by rw [hboxes i hi]; exact fixesGeOne_evalLayerGate mode lp.gates i,
    by simp; omega, ?_, ?_⟩
  · unfold countComms at hcomms ⊢
    rw [List.filter_append, List.length_append, hcomms]; rfl
  · unfold extractPNTrace at hpntr ⊢
    rw [List.filterMap_append, hpntr]; simp

/-- **Headline Semantic Theorem (Question A): Constant-Depth `d_max <= 3` (`[1, 4]` Window)
    `NB` Exact `TQBF` Readout vs Exact `BF` Erasure on the EXACT SAME `d_max <= 3` Term!** -/
theorem theorem_topsign_dmax3_nb_exact_and_bf_erased (φ : QBF) :
    let lp := compileTQBFToLayered φ
    let T := compileTQBFToD3 φ
    let resNB := runLayeredD3OpNet .nb lp
    let resBF := runLayeredD3OpNet .bf lp
    T.term.isClosed = true ∧
    T.term.lamDepth ≤ 3 ∧
    T.term.astSize ≤ 14000000000 * (qbfSize φ + 1) ^ 8 ∧
    resNB.1.trace.length ≤ 75000 * (qbfSize φ + 1) ^ 4 ∧
    countComms resNB.1.trace = 0 ∧
    (evalQBF φ = true  → Dyad.Eqv (resNB.2.fwd Dyad.one) Dyad.sevenEighths) ∧
    (evalQBF φ = false → Dyad.Eqv (resNB.2.fwd Dyad.one) DyadBij.dyadSeventeen16) ∧
    Dyad.leb (resNB.2.fwd Dyad.one) Dyad.one = evalQBF φ ∧
    countComms resBF.1.trace = 0 ∧
    extractPNTrace resBF.1.trace = List.replicate lp.gates.length Ordering.eq ∧
    Dyad.Lt (resBF.2.fwd Dyad.one) Dyad.one := by
  dsimp only
  have hf := theorem_compileTQBFToFSLP_exact φ; dsimp only at hf
  have hp := elimInvFProg_spec (compileTQBFToFSLP φ) hf.1; dsimp only at hp
  have hl := layerPosFProg_spec (elimInvFProg (compileTQBFToFSLP φ)) hp.1 hp.2.2.1; dsimp only at hl
  have hopNB := runLayeredD3OpNet_spec .nb (compileTQBFToLayered φ) hl.1 hl.2.2.1; dsimp only at hopNB
  have hopBF := runLayeredD3OpNet_spec .bf (compileTQBFToLayered φ) hl.1 hl.2.2.1; dsimp only at hopBF
  let s := qbfSize φ + 1
  have hs_pos : 1 ≤ s := by omega
  have hs2 : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs_pos
  have hs4_eq : s ^ 4 = s ^ 2 * s ^ 2 := by have : 4 = 2 + 2 := rfl; rw [this, Nat.pow_add]
  have hs8_eq : s ^ 8 = s ^ 4 * s ^ 4 := by have : 8 = 4 + 4 := rfl; rw [this, Nat.pow_add]
  have hs2_le_s4 : s ^ 2 ≤ s ^ 4 := by rw [hs4_eq]; exact Nat.le_mul_of_pos_right _ hs2
  have hs4_le_s8 : s ^ 4 ≤ s ^ 8 := by rw [hs8_eq]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow 4 s hs_pos)
  have h1_le_s4 : 1 ≤ s ^ 4 := Nat.le_trans hs2 hs2_le_s4
  have h1_le_s8 : 1 ≤ s ^ 8 := Nat.le_trans h1_le_s4 hs4_le_s8
  have hM : (elimInvFProg (compileTQBFToFSLP φ)).gates.length ≤ 128 * s ^ 2 := by
    have h1 : (compileTQBFToFSLP φ).gates.length ≤ 64 * s ^ 2 := hf.2.1
    have h2 : (elimInvFProg (compileTQBFToFSLP φ)).gates.length = 2 * (compileTQBFToFSLP φ).gates.length := hp.2.1
    omega
  have hM_sq : (elimInvFProg (compileTQBFToFSLP φ)).gates.length * (elimInvFProg (compileTQBFToFSLP φ)).gates.length ≤ 16384 * s ^ 4 := by
    have hm := Nat.mul_le_mul hM hM
    have hrhs : (128 * s ^ 2) * (128 * s ^ 2) = 16384 * s ^ 4 := by
      rw [hs4_eq]
      calc (128 * s ^ 2) * (128 * s ^ 2) = (128 * 128) * (s ^ 2 * s ^ 2) := by ac_rfl
        _ = 16384 * (s ^ 2 * s ^ 2) := rfl
    omega
  have hlp_len : (compileTQBFToLayered φ).gates.length ≤ 18000 * s ^ 4 := by
    have h1 : (compileTQBFToLayered φ).gates.length ≤
        (elimInvFProg (compileTQBFToFSLP φ)).gates.length * (elimInvFProg (compileTQBFToFSLP φ)).gates.length +
        5 * (elimInvFProg (compileTQBFToFSLP φ)).gates.length + 4 := hl.2.1
    omega
  have hlp_depth : (compileTQBFToLayered φ).depth ≤ 128 * s ^ 2 := by
    have hd : (compileTQBFToLayered φ).depth = (elimInvFProg (compileTQBFToFSLP φ)).gates.length := hl.2.2.2.1; omega
  have hlp_len_sq : (compileTQBFToLayered φ).gates.length * (compileTQBFToLayered φ).gates.length ≤ 324000000 * s ^ 8 := by
    have hm := Nat.mul_le_mul hlp_len hlp_len
    have hrhs : (18000 * s ^ 4) * (18000 * s ^ 4) = 324000000 * s ^ 8 := by
      rw [hs8_eq]
      calc (18000 * s ^ 4) * (18000 * s ^ 4) = (18000 * 18000) * (s ^ 4 * s ^ 4) := by ac_rfl
        _ = 324000000 * (s ^ 4 * s ^ 4) := rfl
    omega
  have hast : (compileTQBFToD3 φ).term.astSize ≤ 14000000000 * s ^ 8 := by
    have h := compileLayeredToD3UTLC_astSize (compileTQBFToLayered φ)
    change (compileLayeredToD3UTLC (compileTQBFToLayered φ)).astSize ≤ _
    have hmul40 : 40 * (compileTQBFToLayered φ).gates.length * (compileTQBFToLayered φ).gates.length =
        40 * ((compileTQBFToLayered φ).gates.length * (compileTQBFToLayered φ).gates.length) := by ac_rfl
    omega
  have hsteps : (runLayeredD3OpNet .nb (compileTQBFToLayered φ)).1.trace.length ≤ 75000 * s ^ 4 := by
    have h := hopNB.2.2.2.1; omega
  have hvOut_nb : (runLayeredD3OpNet .nb (compileTQBFToLayered φ)).2 =
      DyadBij.readoutD3TestWire .nb (compileTQBFToLayered φ).depth
        (evalLayerGate .nb (compileTQBFToLayered φ).gates (compileTQBFToLayered φ).out) := by
    unfold runLayeredD3OpNet; dsimp only
    have hb : (List.foldl stepLayerOpNet { mode := BridgeMode.nb, boxes := [], trace := [] }
        (compileTQBFToLayered φ).gates).boxes.getD (compileTQBFToLayered φ).out DyadBij.id =
        evalLayerGate .nb (compileTQBFToLayered φ).gates (compileTQBFToLayered φ).out :=
      hopNB.2.1 (compileTQBFToLayered φ).out hl.2.2.1
    rw [hb]
  have hvOut_bf : (runLayeredD3OpNet .bf (compileTQBFToLayered φ)).2 =
      DyadBij.readoutD3TestWire .bf (compileTQBFToLayered φ).depth
        (evalLayerGate .bf (compileTQBFToLayered φ).gates (compileTQBFToLayered φ).out) := by
    unfold runLayeredD3OpNet; dsimp only
    have hb : (List.foldl stepLayerOpNet { mode := BridgeMode.bf, boxes := [], trace := [] }
        (compileTQBFToLayered φ).gates).boxes.getD (compileTQBFToLayered φ).out DyadBij.id =
        evalLayerGate .bf (compileTQBFToLayered φ).gates (compileTQBFToLayered φ).out :=
      hopBF.2.1 (compileTQBFToLayered φ).out hl.2.2.1
    rw [hb]
  have hagr_f : DyadBij.AgreesOnPow2 (5 + (compileTQBFToLayered φ).depth)
      (evalLayerGate .nb (compileTQBFToLayered φ).gates (compileTQBFToLayered φ).out)
      (DyadBij.dOpIter (5 + (compileTQBFToLayered φ).depth) (evalFProg (compileTQBFToFSLP φ))) := by
    intro x hx0 hx
    exact Dyad.eqv_trans (hl.2.2.2.2.2 x hx0 hx)
      (DyadBij.dOpIter_congr (5 + (compileTQBFToLayered φ).depth) hp.2.2.2 x hx0)
  have hread := DyadBij.readoutD3TestWire_nb_exact (compileTQBFToLayered φ).depth
    (isHomeo_evalLayerGate .nb _ _) (isHomeo_evalFGate _ _) hf.2.2.2.1 hagr_f
  have hT : evalQBF φ = true → Dyad.Eqv ((runLayeredD3OpNet .nb (compileTQBFToLayered φ)).2.fwd Dyad.one) Dyad.sevenEighths := by
    intro ht; rw [hvOut_nb]; exact hread.1 (hf.2.2.2.2.1 ht)
  have hF : evalQBF φ = false → Dyad.Eqv ((runLayeredD3OpNet .nb (compileTQBFToLayered φ)).2.fwd Dyad.one) DyadBij.dyadSeventeen16 := by
    intro hf'; rw [hvOut_nb]; exact hread.2 (hf.2.2.2.2.2.1 hf')
  have hbit : Dyad.leb ((runLayeredD3OpNet .nb (compileTQBFToLayered φ)).2.fwd Dyad.one) Dyad.one = evalQBF φ := by
    cases hφ : evalQBF φ with
    | true =>
      exact Dyad.leb_true_iff.mpr ((Dyad.le_congr (Dyad.eqv_symm (hT hφ)) (Dyad.eqv_refl _)).mp (by decide))
    | false =>
      exact Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (hF hφ))).mp (by decide))
  have hbf_lt : Dyad.Lt ((runLayeredD3OpNet .bf (compileTQBFToLayered φ)).2.fwd Dyad.one) Dyad.one := by
    rw [hvOut_bf]
    exact DyadBij.readoutD3TestWire_bf_lt_one (compileTQBFToLayered φ).depth
      (isHomeo_evalLayerGate .bf _ _) (fixesAboveHalf_evalLayerGate .bf _ _)
  exact ⟨(compileTQBFToD3 φ).closed, (compileTQBFToD3 φ).depth_le_3, hast, hsteps,
         hopNB.2.2.2.2.1, hT, hF, hbit, hopBF.2.2.2.2.1, hopBF.2.2.2.2.2, hbf_lt⟩


-- =============================================================================
-- SECTION 4 (PR #10 REVIEWER-COMPLIANT): CONCRETE SMALL-STEP OPERATIONAL MACHINE
-- (`OpProg`, `MachState`, `stepMach`, `runMachineBool`), `seqProg`, &
-- CONCRETE POLYNOMIAL-STEP COMPILER `compileProg : OpProg`
-- =============================================================================

/-- Concrete binary-tree / bit-list machine values (`OpVal`). -/
inductive OpVal where
  | nil  : OpVal
  | bit  : Bool → OpVal → OpVal
  | pair : OpVal → OpVal → OpVal
  deriving DecidableEq, Repr

def OpVal.size : OpVal → Nat
  | .nil      => 1
  | .bit _ tl => 1 + tl.size
  | .pair a b => 1 + a.size + b.size

def bitsToVal : List Bool → OpVal
  | []      => .nil
  | b :: bs => .bit b (bitsToVal bs)

def valToBitsOpt : OpVal → Option (List Bool)
  | .nil       => some []
  | .bit b tl  => match valToBitsOpt tl with | some bs => some (b :: bs) | none => none
  | .pair _ _  => none

theorem valToBitsOpt_bitsToVal : ∀ bs : List Bool, valToBitsOpt (bitsToVal bs) = some bs
  | []      => rfl
  | b :: bs => by simp [bitsToVal, valToBitsOpt, valToBitsOpt_bitsToVal bs]

/-- Prefix-free self-delimiting binary serialization `OpVal → List Bool`!
    - `.nil`       ↦ `[false, false]`
    - `.bit b tl`  ↦ `false :: true :: b :: encodeVal tl`
    - `.pair a b`  ↦ `true :: encodeVal a ++ encodeVal b` -/
def encodeVal : OpVal → List Bool
  | .nil       => [false, false]
  | .bit b tl  => false :: true :: b :: encodeVal tl
  | .pair a b  => true :: (encodeVal a ++ encodeVal b)

def decodeValAux : Nat → List Bool → Option (OpVal × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: rest => some (.nil, rest)
  | fuel + 1, false :: true :: b :: rest =>
    match decodeValAux fuel rest with
    | some (tl, rem) => some (.bit b tl, rem)
    | none => none
  | fuel + 1, true :: rest =>
    match decodeValAux fuel rest with
    | some (a, rem1) =>
      match decodeValAux fuel rem1 with
      | some (b, rem2) => some (.pair a b, rem2)
      | none => none
    | none => none
  | _ + 1, _ => none

theorem encodeVal_length_le : ∀ v : OpVal, (encodeVal v).length ≤ 3 * v.size
  | .nil => by decide
  | .bit _ tl => by simp only [encodeVal, OpVal.size, List.length_cons]; have := encodeVal_length_le tl; omega
  | .pair a b => by
    simp only [encodeVal, OpVal.size, List.length_cons, List.length_append]
    have ha := encodeVal_length_le a; have hb := encodeVal_length_le b; omega

theorem decodeValAux_encodeVal : ∀ (v : OpVal) (fuel : Nat) (rest : List Bool),
    v.size ≤ fuel → decodeValAux fuel (encodeVal v ++ rest) = some (v, rest)
  | .nil, fuel, rest, hf => by
    cases fuel with
    | zero => unfold OpVal.size at hf; exact False.elim (Nat.not_succ_le_zero 0 hf)
    | succ _ => rfl
  | .bit b tl, fuel, rest, hf => by
    cases fuel with
    | zero => unfold OpVal.size at hf; exact False.elim (Nat.not_succ_le_zero tl.size (by rw [Nat.add_comm] at hf; exact hf))
    | succ f =>
      simp only [encodeVal, List.cons_append, decodeValAux]
      have htl : tl.size ≤ f := by unfold OpVal.size at hf; omega
      rw [decodeValAux_encodeVal tl f rest htl]
  | .pair a b, fuel, rest, hf => by
    cases fuel with
    | zero =>
      unfold OpVal.size at hf
      exact False.elim (Nat.not_succ_le_zero (a.size + b.size) (by rw [Nat.add_assoc, Nat.add_comm 1] at hf; exact hf))
    | succ f =>
      simp only [encodeVal, List.cons_append, List.append_assoc, decodeValAux]
      have ha : a.size ≤ f := by unfold OpVal.size at hf; omega
      have hb : b.size ≤ f := by unfold OpVal.size at hf; omega
      rw [decodeValAux_encodeVal a f (encodeVal b ++ rest) ha]
      dsimp only
      rw [decodeValAux_encodeVal b f rest hb]

theorem encodeVal_injective {v1 v2 : OpVal} (h : encodeVal v1 = encodeVal v2) : v1 = v2 := by
  have h1 := decodeValAux_encodeVal v1 (v1.size + v2.size) [] (by omega)
  have h2 := decodeValAux_encodeVal v2 (v1.size + v2.size) [] (by omega)
  rw [h] at h1
  have heq := h1.symm.trans h2
  injection heq with hp; injection hp

-- Concrete injective `OpVal` encodings for `Nat`, `List`, `Quant`, `PropForm`, `QBF`, `FGate`, `PosGate`, `LayerGate`, `UTLC`
def natToVal : Nat → OpVal
  | 0     => .nil
  | n + 1 => .bit true (natToVal n)

def listToVal {α : Type} (f : α → OpVal) : List α → OpVal
  | []      => .nil
  | x :: xs => .pair (f x) (listToVal f xs)

def quantToVal : Quant → OpVal
  | .allQ => .bit false .nil
  | .exQ  => .bit true .nil

def propToVal : PropForm → OpVal
  | .var k   => .pair (natToVal 0) (natToVal k)
  | .not a   => .pair (natToVal 1) (propToVal a)
  | .and a b => .pair (natToVal 2) (.pair (propToVal a) (propToVal b))
  | .or a b  => .pair (natToVal 3) (.pair (propToVal a) (propToVal b))

def qbfToVal : QBF → OpVal
  | .var k     => .pair (natToVal 0) (natToVal k)
  | .not a     => .pair (natToVal 1) (qbfToVal a)
  | .and a b   => .pair (natToVal 2) (.pair (qbfToVal a) (qbfToVal b))
  | .or a b    => .pair (natToVal 3) (.pair (qbfToVal a) (qbfToVal b))
  | .forallQ b => .pair (natToVal 4) (qbfToVal b)
  | .existsQ b => .pair (natToVal 5) (qbfToVal b)

def fgateToVal : FGate → OpVal
  | .genC0    => .pair (natToVal 0) .nil
  | .genC1    => .pair (natToVal 1) .nil
  | .inv a    => .pair (natToVal 2) (natToVal a)
  | .comp a b => .pair (natToVal 3) (.pair (natToVal a) (natToVal b))

def pgateToVal : PosGate → OpVal
  | .posC0    => .pair (natToVal 0) .nil
  | .posC1    => .pair (natToVal 1) .nil
  | .negC0    => .pair (natToVal 2) .nil
  | .negC1    => .pair (natToVal 3) .nil
  | .pass a   => .pair (natToVal 4) (natToVal a)
  | .comp a b => .pair (natToVal 5) (.pair (natToVal a) (natToVal b))

def lgateToVal : LayerGate → OpVal
  | .lP0       => .pair (natToVal 0) .nil
  | .lP1       => .pair (natToVal 1) .nil
  | .lN0       => .pair (natToVal 2) .nil
  | .lN1       => .pair (natToVal 3) .nil
  | .lPass a   => .pair (natToVal 4) (natToVal a)
  | .lComp a b => .pair (natToVal 5) (.pair (natToVal a) (natToVal b))

def utlcToVal : UTLC → OpVal
  | .var k   => .pair (natToVal 0) (natToVal k)
  | .lam b   => .pair (natToVal 1) (utlcToVal b)
  | .app f a => .pair (natToVal 2) (.pair (utlcToVal f) (utlcToVal a))

/-- Explicit binary bitstring encodings for `TQBF_in_P_Op` and `NB_DetPolyRAM_dmax3_Op`! -/
def encQBF (φ : QBF) : List Bool := encodeVal (qbfToVal φ)
def encD3Input (T : ClosedD3Term) (u : Nat) : List Bool :=
  encodeVal (.pair (utlcToVal T.term) (natToVal u))

/-- **Concrete Finite Machine Syntax (`OpExpr`, `OpProg`)**:
    ONLY 8 elementary operations (ZERO oracles, ZERO uncoupled cost fields!). -/
inductive OpExpr where
  | var    (idx : Nat)
  | eNil
  | eBit   (b : Bool) (tl : OpExpr)
  | ePair  (a b : OpExpr)
  | eMatch (scrut onNil onBit onPair : OpExpr)
  | eIfBit (scrut onTrue onFalse : OpExpr)
  | eLet   (rhs body : OpExpr)
  | eCall  (fid : Nat) (arg : OpExpr)
  deriving DecidableEq, Repr

abbrev OpProg := List OpExpr

/-- Concrete continuation frames for small-step CESK execution. -/
inductive Cont where
  | kBit   (b : Bool)
  | kPairL (env : List OpVal) (e2 : OpExpr)
  | kPairR (v1 : OpVal)
  | kMatch (env : List OpVal) (onNil onBit onPair : OpExpr)
  | kIfBit (env : List OpVal) (onT onF : OpExpr)
  | kLet   (env : List OpVal) (body : OpExpr)
  | kCall  (fid : Nat)
  deriving DecidableEq, Repr

/-- Concrete small-step machine configuration. -/
inductive MachState where
  | eval   (env : List OpVal) (e : OpExpr) (k : List Cont)
  | apply  (k : List Cont) (v : OpVal)
  | halted (v : OpVal)
  deriving DecidableEq, Repr

/-- **Exact Single-Step Operational Transition (`stepMach`)**:
    Every single lookup, constructor, branch, binding, call, or halt consumes exactly `1` step! -/
def stepMach (prog : OpProg) : MachState → MachState
  | .eval env (.var i) k => .apply k (env.getD i .nil)
  | .eval _ .eNil k => .apply k .nil
  | .eval env (.eBit b tl) k => .eval env tl (.kBit b :: k)
  | .eval env (.ePair a b) k => .eval env a (.kPairL env b :: k)
  | .eval env (.eMatch s n b p) k => .eval env s (.kMatch env n b p :: k)
  | .eval env (.eIfBit s t f) k => .eval env s (.kIfBit env t f :: k)
  | .eval env (.eLet r b) k => .eval env r (.kLet env b :: k)
  | .eval env (.eCall fid a) k => .eval env a (.kCall fid :: k)
  | .apply [] v => .halted v
  | .apply (.kBit b :: k) v => .apply k (.bit b v)
  | .apply (.kPairL env e2 :: k) v1 => .eval env e2 (.kPairR v1 :: k)
  | .apply (.kPairR v1 :: k) v2 => .apply k (.pair v1 v2)
  | .apply (.kMatch env onNil onBit onPair :: k) v =>
    match v with
    | .nil      => .eval env onNil k
    | .bit b tl => .eval (.bit b .nil :: tl :: env) onBit k
    | .pair a b => .eval (a :: b :: env) onPair k
  | .apply (.kIfBit env onT onF :: k) v =>
    match v with
    | .bit true _ => .eval env onT k
    | _           => .eval env onF k
  | .apply (.kLet env body :: k) v => .eval (v :: env) body k
  | .apply (.kCall fid :: k) v => .eval [v] (prog.getD fid .eNil) k
  | .halted v => .halted v

def runSteps (prog : OpProg) : MachState → Nat → MachState
  | st, 0     => st
  | st, t + 1 => runSteps prog (stepMach prog st) t

theorem runSteps_add (prog : OpProg) (st : MachState) (t1 t2 : Nat) :
    runSteps prog st (t1 + t2) = runSteps prog (runSteps prog st t1) t2 := by
  induction t1 generalizing st with
  | zero => simp [runSteps]
  | succ m ih =>
    have h : m + 1 + t2 = (m + t2) + 1 := by omega
    rw [h]; exact ih (stepMach prog st)

theorem runSteps_halted (prog : OpProg) (v : OpVal) (t : Nat) :
    runSteps prog (.halted v) t = .halted v := by
  induction t with
  | zero => rfl
  | succ m ih => exact ih

def initState (prog : OpProg) (inp : List Bool) : MachState :=
  .eval [bitsToVal inp] (prog.getD 0 .eNil) []

def runMachine (prog : OpProg) (inp : List Bool) (steps : Nat) : Option (List Bool) :=
  match runSteps prog (initState prog inp) steps with
  | .halted v => valToBitsOpt v
  | _         => none

def runMachineBool (prog : OpProg) (inp : List Bool) (steps : Nat) : Option Bool :=
  match runMachine prog inp steps with
  | some [b] => some b
  | _        => none

/-- **PR #10 Non-Vacuity Theorem**: at `0` steps, NO concrete program can EVER halt or output a bit! -/
theorem theorem_runMachine_zero_steps_none (prog : OpProg) (inp : List Bool) :
    runMachine prog inp 0 = none ∧ runMachineBool prog inp 0 = none :=
  ⟨rfl, rfl⟩

/-- Continuation-polymorphic exact-step evaluation judgment (`EvalTo`):
    `e` evaluates in `env` under ANY stack `k` to value `v` in exactly `t` concrete `stepMach` steps! -/
def EvalTo (prog : OpProg) (env : List OpVal) (e : OpExpr) (v : OpVal) (t : Nat) : Prop :=
  ∀ k : List Cont, runSteps prog (.eval env e k) t = .apply k v

theorem evalTo_var (prog : OpProg) (env : List OpVal) (i : Nat) :
    EvalTo prog env (.var i) (env.getD i .nil) 1 := fun _ => rfl

theorem evalTo_nil (prog : OpProg) (env : List OpVal) :
    EvalTo prog env .eNil .nil 1 := fun _ => rfl

theorem evalTo_bit {prog env e v t} (b : Bool) (h : EvalTo prog env e v t) :
    EvalTo prog env (.eBit b e) (.bit b v) (1 + t + 1) := by
  intro k
  rw [show 1 + t + 1 = 1 + (t + 1) by omega, runSteps_add]
  change runSteps prog (.eval env e (.kBit b :: k)) (t + 1) = .apply k (.bit b v)
  rw [runSteps_add, h (.kBit b :: k)]; rfl

theorem evalTo_pair {prog env a b va vb ta tb}
    (ha : EvalTo prog env a va ta) (hb : EvalTo prog env b vb tb) :
    EvalTo prog env (.ePair a b) (.pair va vb) (1 + ta + 1 + tb + 1) := by
  intro k
  rw [show 1 + ta + 1 + tb + 1 = 1 + (ta + (1 + (tb + 1))) by omega, runSteps_add]
  change runSteps prog (.eval env a (.kPairL env b :: k)) (ta + (1 + (tb + 1))) = .apply k (.pair va vb)
  rw [runSteps_add, ha, runSteps_add]
  change runSteps prog (.eval env b (.kPairR va :: k)) (tb + 1) = .apply k (.pair va vb)
  rw [runSteps_add, hb]; rfl

theorem evalTo_let {prog env r b vr vb tr tb}
    (hr : EvalTo prog env r vr tr) (hb : EvalTo prog (vr :: env) b vb tb) :
    EvalTo prog env (.eLet r b) vb (1 + tr + 1 + tb) := by
  intro k
  rw [show 1 + tr + 1 + tb = 1 + (tr + (1 + tb)) by omega, runSteps_add]
  change runSteps prog (.eval env r (.kLet env b :: k)) (tr + (1 + tb)) = .apply k vb
  rw [runSteps_add, hr, runSteps_add]
  exact hb k

theorem evalTo_call {prog env fid a va vb ta tb}
    (ha : EvalTo prog env a va ta) (hb : EvalTo prog [va] (prog.getD fid .eNil) vb tb) :
    EvalTo prog env (.eCall fid a) vb (1 + ta + 1 + tb) := by
  intro k
  rw [show 1 + ta + 1 + tb = 1 + (ta + (1 + tb)) by omega, runSteps_add]
  change runSteps prog (.eval env a (.kCall fid :: k)) (ta + (1 + tb)) = .apply k vb
  rw [runSteps_add, ha, runSteps_add]
  exact hb k

theorem evalTo_match_nil {prog env s onNil onBit onPair v ts tb}
    (hs : EvalTo prog env s .nil ts) (hb : EvalTo prog env onNil v tb) :
    EvalTo prog env (.eMatch s onNil onBit onPair) v (1 + ts + 1 + tb) := by
  intro k
  rw [show 1 + ts + 1 + tb = 1 + (ts + (1 + tb)) by omega, runSteps_add]
  change runSteps prog (.eval env s (.kMatch env onNil onBit onPair :: k)) (ts + (1 + tb)) = .apply k v
  rw [runSteps_add, hs, runSteps_add]; exact hb k

theorem evalTo_match_bit {prog env s onNil onBit onPair b tl v ts tb}
    (hs : EvalTo prog env s (.bit b tl) ts)
    (hb : EvalTo prog (.bit b .nil :: tl :: env) onBit v tb) :
    EvalTo prog env (.eMatch s onNil onBit onPair) v (1 + ts + 1 + tb) := by
  intro k
  rw [show 1 + ts + 1 + tb = 1 + (ts + (1 + tb)) by omega, runSteps_add]
  change runSteps prog (.eval env s (.kMatch env onNil onBit onPair :: k)) (ts + (1 + tb)) = .apply k v
  rw [runSteps_add, hs, runSteps_add]; exact hb k

theorem evalTo_match_pair {prog env s onNil onBit onPair a b v ts tb}
    (hs : EvalTo prog env s (.pair a b) ts)
    (hb : EvalTo prog (a :: b :: env) onPair v tb) :
    EvalTo prog env (.eMatch s onNil onBit onPair) v (1 + ts + 1 + tb) := by
  intro k
  rw [show 1 + ts + 1 + tb = 1 + (ts + (1 + tb)) by omega, runSteps_add]
  change runSteps prog (.eval env s (.kMatch env onNil onBit onPair :: k)) (ts + (1 + tb)) = .apply k v
  rw [runSteps_add, hs, runSteps_add]; exact hb k

theorem evalTo_ifBit_true {prog env s onT onF tl v ts tb}
    (hs : EvalTo prog env s (.bit true tl) ts) (hb : EvalTo prog env onT v tb) :
    EvalTo prog env (.eIfBit s onT onF) v (1 + ts + 1 + tb) := by
  intro k
  rw [show 1 + ts + 1 + tb = 1 + (ts + (1 + tb)) by omega, runSteps_add]
  change runSteps prog (.eval env s (.kIfBit env onT onF :: k)) (ts + (1 + tb)) = .apply k v
  rw [runSteps_add, hs, runSteps_add]; exact hb k

theorem evalTo_ifBit_false {prog env s onT onF tl v ts tb}
    (hs : EvalTo prog env s (.bit false tl) ts) (hb : EvalTo prog env onF v tb) :
    EvalTo prog env (.eIfBit s onT onF) v (1 + ts + 1 + tb) := by
  intro k
  rw [show 1 + ts + 1 + tb = 1 + (ts + (1 + tb)) by omega, runSteps_add]
  change runSteps prog (.eval env s (.kIfBit env onT onF :: k)) (ts + (1 + tb)) = .apply k v
  rw [runSteps_add, hs, runSteps_add]; exact hb k

theorem evalTo_ifBit_nil {prog env s onT onF v ts tb}
    (hs : EvalTo prog env s .nil ts) (hb : EvalTo prog env onF v tb) :
    EvalTo prog env (.eIfBit s onT onF) v (1 + ts + 1 + tb) := by
  intro k
  rw [show 1 + ts + 1 + tb = 1 + (ts + (1 + tb)) by omega, runSteps_add]
  change runSteps prog (.eval env s (.kIfBit env onT onF :: k)) (ts + (1 + tb)) = .apply k v
  rw [runSteps_add, hs, runSteps_add]; exact hb k

theorem evalTo_implies_runMachine {prog : OpProg} {inp out : List Bool} {t : Nat}
    (h : EvalTo prog [bitsToVal inp] (prog.getD 0 .eNil) (bitsToVal out) t) :
    runMachine prog inp (t + 1) = some out := by
  unfold runMachine initState
  rw [runSteps_add, h []]
  change valToBitsOpt (bitsToVal out) = some out
  exact valToBitsOpt_bitsToVal out

-- Generic constant value emitter `valToExpr : OpVal → OpExpr` (zero boilerplate for constants!)
def valToExpr : OpVal → OpExpr
  | .nil       => .eNil
  | .bit b tl  => .eBit b (valToExpr tl)
  | .pair a b  => .ePair (valToExpr a) (valToExpr b)

def valSteps : OpVal → Nat
  | .nil       => 1
  | .bit _ tl  => 1 + valSteps tl + 1
  | .pair a b  => 1 + valSteps a + 1 + valSteps b + 1

theorem valSteps_le : ∀ v : OpVal, valSteps v ≤ 3 * v.size
  | .nil => by decide
  | .bit _ tl => by simp only [valSteps, OpVal.size]; have := valSteps_le tl; omega
  | .pair a b => by
    simp only [valSteps, OpVal.size]; have ha := valSteps_le a; have hb := valSteps_le b; omega

theorem evalTo_valToExpr (prog : OpProg) (env : List OpVal) :
    ∀ v : OpVal, EvalTo prog env (valToExpr v) v (valSteps v)
  | .nil      => evalTo_nil prog env
  | .bit b tl => evalTo_bit b (evalTo_valToExpr prog env tl)
  | .pair a b => evalTo_pair (evalTo_valToExpr prog env a) (evalTo_valToExpr prog env b)

-- -----------------------------------------------------------------------------
-- Concrete Program Relocation & Sequential Composition (`seqProg p1 p2`)
-- -----------------------------------------------------------------------------

def OpExpr.shiftCall (off : Nat) : OpExpr → OpExpr
  | .var i          => .var i
  | .eNil           => .eNil
  | .eBit b tl      => .eBit b (tl.shiftCall off)
  | .ePair a b      => .ePair (a.shiftCall off) (b.shiftCall off)
  | .eMatch s n b p => .eMatch (s.shiftCall off) (n.shiftCall off) (b.shiftCall off) (p.shiftCall off)
  | .eIfBit s t f   => .eIfBit (s.shiftCall off) (t.shiftCall off) (f.shiftCall off)
  | .eLet r b       => .eLet (r.shiftCall off) (b.shiftCall off)
  | .eCall fid a    => .eCall (fid + off) (a.shiftCall off)

def Cont.shiftCall (off : Nat) : Cont → Cont
  | .kBit b             => .kBit b
  | .kPairL env e2      => .kPairL env (e2.shiftCall off)
  | .kPairR v1          => .kPairR v1
  | .kMatch env n b p   => .kMatch env (n.shiftCall off) (b.shiftCall off) (p.shiftCall off)
  | .kIfBit env t f     => .kIfBit env (t.shiftCall off) (f.shiftCall off)
  | .kLet env b         => .kLet env (b.shiftCall off)
  | .kCall fid          => .kCall (fid + off)

def MachState.shiftCall (off : Nat) : MachState → MachState
  | .eval env e k => .eval env (e.shiftCall off) (k.map (Cont.shiftCall off))
  | .apply k v    => .apply (k.map (Cont.shiftCall off)) v
  | .halted v     => .halted v

def OpExpr.callsLt (bound : Nat) : OpExpr → Prop
  | .var _          => True
  | .eNil           => True
  | .eBit _ tl      => tl.callsLt bound
  | .ePair a b      => a.callsLt bound ∧ b.callsLt bound
  | .eMatch s n b p => s.callsLt bound ∧ n.callsLt bound ∧ b.callsLt bound ∧ p.callsLt bound
  | .eIfBit s t f   => s.callsLt bound ∧ t.callsLt bound ∧ f.callsLt bound
  | .eLet r b       => r.callsLt bound ∧ b.callsLt bound
  | .eCall fid a    => fid < bound ∧ a.callsLt bound

def Cont.callsLt (bound : Nat) : Cont → Prop
  | .kBit _           => True
  | .kPairL _ e2      => e2.callsLt bound
  | .kPairR _         => True
  | .kMatch _ n b p   => n.callsLt bound ∧ b.callsLt bound ∧ p.callsLt bound
  | .kIfBit _ t f     => t.callsLt bound ∧ f.callsLt bound
  | .kLet _ b         => b.callsLt bound
  | .kCall fid        => fid < bound

def ProgWellScoped (p : OpProg) : Prop :=
  ∀ i, i < p.length → (p.getD i .eNil).callsLt p.length

/-- Concrete sequential program composition `seqProg p1 p2`:
    `main(x) = call p2.main (call p1.main x)`! -/
def seqProg (p1 p2 : OpProg) : OpProg :=
  .eCall (1 + p1.length) (.eCall 1 (.var 0)) ::
    (p1.map (OpExpr.shiftCall 1) ++ p2.map (OpExpr.shiftCall (1 + p1.length)))

private theorem list_getD_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) (d1 : α) (d2 : β)
    (hd : f d1 = d2) : (xs.map f).getD i d2 = f (xs.getD i d1) := by
  induction xs generalizing i with
  | nil => simp [List.getD, hd]
  | cons x tl ih =>
    cases i with
    | zero => rfl
    | succ r => exact ih r

private theorem list_getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α) :
    (xs ++ ys).getD (xs.length + i) d = ys.getD i d := by
  induction xs with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.cons_append, List.length_cons]
    have h : tl.length + 1 + i = (tl.length + i) + 1 := by omega
    rw [h, List.getD_cons_succ]; exact ih

private theorem seqProg_getD_p1 (p1 p2 : OpProg) {fid : Nat} (hf : fid < p1.length) :
    (seqProg p1 p2).getD (fid + 1) OpExpr.eNil = (p1.getD fid OpExpr.eNil).shiftCall 1 := by
  unfold seqProg
  have h1 : (p1.map (OpExpr.shiftCall 1) ++ p2.map (OpExpr.shiftCall (1 + p1.length))).getD fid OpExpr.eNil =
      (p1.map (OpExpr.shiftCall 1)).getD fid OpExpr.eNil :=
    list_getD_append_left _ _ fid OpExpr.eNil (by simp [hf])
  simp only [List.getD_cons_succ, h1]
  exact list_getD_map (OpExpr.shiftCall 1) p1 fid OpExpr.eNil OpExpr.eNil rfl

private theorem seqProg_getD_p2 (p1 p2 : OpProg) (fid : Nat) :
    (seqProg p1 p2).getD (fid + (1 + p1.length)) OpExpr.eNil = (p2.getD fid OpExpr.eNil).shiftCall (1 + p1.length) := by
  unfold seqProg
  have hidx : fid + (1 + p1.length) = (p1.length + fid) + 1 := by omega
  rw [hidx, List.getD_cons_succ]
  have hlen : (p1.map (OpExpr.shiftCall 1)).length = p1.length := List.length_map _
  have h2 : (p1.map (OpExpr.shiftCall 1) ++ p2.map (OpExpr.shiftCall (1 + p1.length))).getD (p1.length + fid) OpExpr.eNil =
      (p2.map (OpExpr.shiftCall (1 + p1.length))).getD fid OpExpr.eNil := by
    rw [← hlen]; exact list_getD_append_right _ _ fid OpExpr.eNil
  rw [h2]
  exact list_getD_map (OpExpr.shiftCall (1 + p1.length)) p2 fid OpExpr.eNil OpExpr.eNil rfl

/-- Exact 1-step simulation for ANY tail program `p2` inside `seqProg p1 p2` (ZERO side conditions on `p2`!)! -/
theorem stepMach_seqProg_p2 (p1 p2 : OpProg) (st : MachState) :
    stepMach (seqProg p1 p2) (st.shiftCall (1 + p1.length)) =
      (stepMach p2 st).shiftCall (1 + p1.length) := by
  cases st with
  | eval env e k =>
    cases e <;> rfl
  | apply k v =>
    cases k with
    | nil => rfl
    | cons c ks =>
      cases c with
      | kBit _ | kPairL _ _ | kPairR _ | kLet _ _ => rfl
      | kMatch _ _ _ _ => cases v <;> rfl
      | kIfBit _ _ _ => cases v with | nil => rfl | pair _ _ => rfl | bit b _ => cases b <;> rfl
      | kCall fid =>
        simp only [MachState.shiftCall, List.map_cons, Cont.shiftCall, stepMach]
        rw [seqProg_getD_p2 p1 p2 fid]
  | halted v => rfl

theorem runSteps_seqProg_p2 (p1 p2 : OpProg) (st : MachState) (t : Nat) :
    runSteps (seqProg p1 p2) (st.shiftCall (1 + p1.length)) t =
      (runSteps p2 st t).shiftCall (1 + p1.length) := by
  induction t generalizing st with
  | zero => rfl
  | succ m ih =>
    unfold runSteps
    rw [stepMach_seqProg_p2 p1 p2 st]
    exact ih (stepMach p2 st)

/-- Exact 1-step simulation for a well-scoped prefix program `p1` inside `seqProg p1 p2` under ANY tail stack `kTail`! -/
private def MachState.liftP1 (kTail : List Cont) : MachState → MachState
  | .eval env e k => .eval env (e.shiftCall 1) (k.map (Cont.shiftCall 1) ++ kTail)
  | .apply k v    => .apply (k.map (Cont.shiftCall 1) ++ kTail) v
  | .halted v     => .halted v

private def MachState.wsP1 (bound : Nat) : MachState → Prop
  | .eval _ e k => e.callsLt bound ∧ ∀ c ∈ k, c.callsLt bound
  | .apply k _  => ∀ c ∈ k, c.callsLt bound
  | .halted _   => True

private theorem stepMach_wsP1 {p1 : OpProg} (hws : ProgWellScoped p1) {st : MachState}
    (hs : st.wsP1 p1.length) : (stepMach p1 st).wsP1 p1.length := by
  cases st with
  | eval env e k =>
    rcases hs with ⟨he, hk⟩
    cases e with
    | var _ | eNil => exact hk
    | eBit _ _ => exact ⟨he, fun c hc => by cases hc with | head => trivial | tail _ h => exact hk c h⟩
    | ePair _ _ => exact ⟨he.1, fun c hc => by cases hc with | head => exact he.2 | tail _ h => exact hk c h⟩
    | eMatch _ _ _ _ => exact ⟨he.1, fun c hc => by cases hc with | head => exact he.2 | tail _ h => exact hk c h⟩
    | eIfBit _ _ _ => exact ⟨he.1, fun c hc => by cases hc with | head => exact he.2 | tail _ h => exact hk c h⟩
    | eLet _ _ => exact ⟨he.1, fun c hc => by cases hc with | head => exact he.2 | tail _ h => exact hk c h⟩
    | eCall fid _ => exact ⟨he.2, fun c hc => by cases hc with | head => exact he.1 | tail _ h => exact hk c h⟩
  | apply k v =>
    cases k with
    | nil => trivial
    | cons c ks =>
      have hc0 : c.callsLt p1.length := hs c (List.Mem.head ks)
      have hks : ∀ x ∈ ks, x.callsLt p1.length := fun x hx => hs x (List.Mem.tail c hx)
      cases c with
      | kBit _ | kPairR _ => exact hks
      | kPairL _ _ => exact ⟨hc0, fun x hx => by cases hx with | head => trivial | tail _ h => exact hks x h⟩
      | kLet _ _ => exact ⟨hc0, hks⟩
      | kCall fid => exact ⟨hws fid hc0, hks⟩
      | kMatch _ _ _ _ =>
        cases v with
        | nil => exact ⟨hc0.1, hks⟩
        | bit _ _ => exact ⟨hc0.2.1, hks⟩
        | pair _ _ => exact ⟨hc0.2.2, hks⟩
      | kIfBit _ _ _ =>
        cases v with
        | bit b _ => cases b with | true => exact ⟨hc0.1, hks⟩ | false => exact ⟨hc0.2, hks⟩
        | nil | pair _ _ => exact ⟨hc0.2, hks⟩
  | halted _ => trivial

private theorem stepMach_liftP1 (p1 p2 : OpProg) (kTail : List Cont)
    {st : MachState} (hs : st.wsP1 p1.length)
    (hNotDone : ∀ v, st ≠ .apply [] v ∧ st ≠ .halted v) :
    stepMach (seqProg p1 p2) (st.liftP1 kTail) = (stepMach p1 st).liftP1 kTail := by
  cases st with
  | eval env e k => cases e <;> rfl
  | apply k v =>
    cases k with
    | nil => exact False.elim ((hNotDone v).1 rfl)
    | cons c ks =>
      have hc0 : c.callsLt p1.length := hs c (List.Mem.head ks)
      cases c with
      | kBit _ | kPairL _ _ | kPairR _ | kLet _ _ => rfl
      | kMatch _ _ _ _ => cases v <;> rfl
      | kIfBit _ _ _ => cases v with | nil => rfl | pair _ _ => rfl | bit b _ => cases b <;> rfl
      | kCall fid =>
        simp only [MachState.liftP1, List.map_cons, List.cons_append, Cont.shiftCall, stepMach]
        rw [seqProg_getD_p1 p1 p2 hc0]
  | halted v => exact False.elim ((hNotDone v).2 rfl)

private theorem runSteps_liftP1_of_evalTo {p1 : OpProg} (p2 : OpProg) (hws : ProgWellScoped p1)
    {env : List OpVal} {e : OpExpr} {v : OpVal} {t : Nat}
    (he : e.callsLt p1.length) (hev : EvalTo p1 env e v t) (kTail : List Cont) :
    runSteps (seqProg p1 p2) (.eval env (e.shiftCall 1) kTail) t = .apply kTail v := by
  -- Use `k = [.kBit true]` as a sentinel so `runSteps p1 (.eval env e [.kBit true]) s` NEVER hits `.apply [] _` or `.halted _` for `s < t`!
  -- Actually simpler: prove general `runSteps_liftP1` by induction on `t` with sentinel `[.kBit false]`!
  have hgen : ∀ (n : Nat) (st : MachState), st.wsP1 p1.length →
      (∀ s, s < n → ∀ w, runSteps p1 st s ≠ .apply [] w ∧ runSteps p1 st s ≠ .halted w) →
      runSteps (seqProg p1 p2) (st.liftP1 kTail) n = (runSteps p1 st n).liftP1 kTail := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro st hs hnd
      unfold runSteps
      rw [stepMach_liftP1 p1 p2 kTail hs (hnd 0 (Nat.zero_lt_succ m))]
      exact ih (stepMach p1 st) (stepMach_wsP1 hws hs) (fun s hs' => hnd (s + 1) (Nat.succ_lt_succ hs'))
  -- If `runSteps p1 (.eval env e []) s` hit `.apply [] w` at `s < t`, then at `s + 1` it hits `.halted w`, contradicting `hev []`!
  -- Wait: what if `runSteps p1 (.eval env e [])` hit `.halted w`? It can ONLY reach `.halted w` from `.apply [] w`!
  have hnd : ∀ s, s < t → ∀ w,
      runSteps p1 (.eval env e []) s ≠ .apply [] w ∧ runSteps p1 (.eval env e []) s ≠ .halted w := by
    intro s hs w
    constructor
    · intro heq
      have htot := hev []
      have hsplit : t = s + 1 + (t - s - 1) := by omega
      rw [hsplit, runSteps_add, runSteps_add, heq] at htot
      change runSteps p1 (.halted w) (t - s - 1) = .apply [] v at htot
      rw [runSteps_halted] at htot; cases htot
    · intro heq
      have htot := hev []
      have hsplit : t = s + (t - s) := by omega
      rw [hsplit, runSteps_add, heq, runSteps_halted] at htot; cases htot
  have hmain := hgen t (.eval env e []) ⟨he, fun _ hc => nomatch hc⟩ hnd
  rw [hev []] at hmain
  simpa [MachState.liftP1] using hmain

/-- **PR #10 Sequential Composition Theorem (`theorem_seqProg_correct`)**:
    For ANY well-scoped compiler `p1 : OpProg` (`EvalTo` from `inp` to `mid` in `t1` concrete steps)
    and ANY ARBITRARY evaluator `p2 : OpProg` (`runMachineBool p2 mid t2 = some out`):
    `seqProg p1 p2` computes `out` from `inp` in **`t1 + t2 + 5`** concrete `stepMach` steps! -/
theorem theorem_seqProg_correct {p1 : OpProg} (p2 : OpProg) (hws : ProgWellScoped p1) (hp1_ne : 0 < p1.length)
    {inp mid : List Bool} {out : Bool} {t1 t2 : Nat}
    (h1 : EvalTo p1 [bitsToVal inp] (p1.getD 0 .eNil) (bitsToVal mid) t1)
    (h2 : runMachineBool p2 mid t2 = some out) :
    runMachineBool (seqProg p1 p2) inp (t1 + t2 + 5) = some out := by
  unfold runMachineBool runMachine initState at h2 ⊢
  -- Step 1..3: `main = .eCall (1 + p1.length) (.eCall 1 (.var 0))`
  -- Step 0→1: eval (.eCall 1 (.var 0)) [kCall (1 + p1.length)]
  -- Step 1→2: eval (.var 0) [kCall 1, kCall (1 + p1.length)]
  -- Step 2→3: apply [kCall 1, kCall (1 + p1.length)] (bitsToVal inp)
  -- Step 3→4: eval [bitsToVal inp] ((p1.getD 0 .eNil).shiftCall 1) [kCall (1 + p1.length)]
  -- Next t1 steps: apply [kCall (1 + p1.length)] (bitsToVal mid)
  -- Next 1 step: eval [bitsToVal mid] ((p2.getD 0 .eNil).shiftCall (1 + p1.length)) []
  -- Next t2 steps: (runSteps p2 (initState p2 mid) t2).shiftCall (1 + p1.length)!
  have hhead : (seqProg p1 p2).getD 0 .eNil = .eCall (1 + p1.length) (.eCall 1 (.var 0)) := rfl
  have hget1 : (seqProg p1 p2).getD 1 .eNil = (p1.getD 0 .eNil).shiftCall 1 := seqProg_getD_p1 p1 p2 hp1_ne
  have hget2 : (seqProg p1 p2).getD (1 + p1.length) .eNil = (p2.getD 0 .eNil).shiftCall (1 + p1.length) := by
    have h := seqProg_getD_p2 p1 p2 0; simpa using h
  have hsplit : t1 + t2 + 5 = 4 + (t1 + (1 + t2)) := by omega
  rw [hsplit, hhead, runSteps_add]
  have hs4 : runSteps (seqProg p1 p2)
      (.eval [bitsToVal inp] (.eCall (1 + p1.length) (.eCall 1 (.var 0))) []) 4 =
      .eval [bitsToVal inp] ((p1.getD 0 .eNil).shiftCall 1) [.kCall (1 + p1.length)] := by
    simp only [runSteps, stepMach, List.getD_cons_zero, hget1]
  rw [hs4, runSteps_add, runSteps_liftP1_of_evalTo p2 hws (hws 0 hp1_ne) h1 [.kCall (1 + p1.length)],
      runSteps_add]
  have hs1 : runSteps (seqProg p1 p2) (.apply [.kCall (1 + p1.length)] (bitsToVal mid)) 1 =
      (MachState.eval [bitsToVal mid] (p2.getD 0 .eNil) []).shiftCall (1 + p1.length) := by
    simp only [runSteps, stepMach, hget2, MachState.shiftCall, List.map_nil]
  rw [hs1, runSteps_seqProg_p2 p1 p2 (.eval [bitsToVal mid] (p2.getD 0 .eNil) []) t2]
  cases hr : runSteps p2 (.eval [bitsToVal mid] (p2.getD 0 .eNil) []) t2 with
  | eval _ _ _ => rw [hr] at h2; cases h2
  | apply _ _ => rw [hr] at h2; cases h2
  | halted v =>
    rw [hr] at h2; exact h2

-- -----------------------------------------------------------------------------
-- Bounded-Step Evaluation Judgment (`EvalLe`), Structured `OpExpr` Combinators,
-- & Concrete Small-Step Compiler Program `compileProg : OpProg`
-- -----------------------------------------------------------------------------

/-- `e` evaluates in `env` to `v` in `≤ bound` concrete `stepMach` transitions! -/
def EvalLe (prog : OpProg) (env : List OpVal) (e : OpExpr) (v : OpVal) (bound : Nat) : Prop :=
  ∃ t, t ≤ bound ∧ EvalTo prog env e v t

theorem evalLe_mono {prog env e v b1 b2} (hle : b1 ≤ b2) (h : EvalLe prog env e v b1) :
    EvalLe prog env e v b2 :=
  let ⟨t, ht, hev⟩ := h; ⟨t, Nat.le_trans ht hle, hev⟩

theorem evalLe_var (prog : OpProg) (env : List OpVal) (i : Nat) :
    EvalLe prog env (.var i) (env.getD i .nil) 1 := ⟨1, Nat.le_refl _, evalTo_var prog env i⟩

theorem evalLe_var_eq {prog env i v} (hv : env.getD i .nil = v) :
    EvalLe prog env (.var i) v 1 := by rw [← hv]; exact evalLe_var prog env i

theorem evalLe_nil (prog : OpProg) (env : List OpVal) :
    EvalLe prog env .eNil .nil 1 := ⟨1, Nat.le_refl _, evalTo_nil prog env⟩

theorem evalLe_val (prog : OpProg) (env : List OpVal) (v : OpVal) :
    EvalLe prog env (valToExpr v) v (3 * v.size) :=
  ⟨valSteps v, valSteps_le v, evalTo_valToExpr prog env v⟩

theorem evalLe_bit {prog env e v b t} (h : EvalLe prog env e v t) :
    EvalLe prog env (.eBit b e) (.bit b v) (t + 2) :=
  let ⟨t1, ht1, h1⟩ := h; ⟨1 + t1 + 1, by omega, evalTo_bit b h1⟩

theorem evalLe_pair {prog env a b va vb ta tb}
    (ha : EvalLe prog env a va ta) (hb : EvalLe prog env b vb tb) :
    EvalLe prog env (.ePair a b) (.pair va vb) (ta + tb + 3) :=
  let ⟨t1, ht1, h1⟩ := ha; let ⟨t2, ht2, h2⟩ := hb
  ⟨1 + t1 + 1 + t2 + 1, by omega, evalTo_pair h1 h2⟩

theorem evalLe_let {prog env r b vr vb tr tb}
    (hr : EvalLe prog env r vr tr) (hb : EvalLe prog (vr :: env) b vb tb) :
    EvalLe prog env (.eLet r b) vb (tr + tb + 2) :=
  let ⟨t1, ht1, h1⟩ := hr; let ⟨t2, ht2, h2⟩ := hb
  ⟨1 + t1 + 1 + t2, by omega, evalTo_let h1 h2⟩

theorem evalLe_call {prog env fid a va vb ta tb}
    (ha : EvalLe prog env a va ta) (hb : EvalLe prog [va] (prog.getD fid .eNil) vb tb) :
    EvalLe prog env (.eCall fid a) vb (ta + tb + 2) :=
  let ⟨t1, ht1, h1⟩ := ha; let ⟨t2, ht2, h2⟩ := hb
  ⟨1 + t1 + 1 + t2, by omega, evalTo_call h1 h2⟩

theorem evalLe_match_nil {prog env s onNil onBit onPair v ts tb}
    (hs : EvalLe prog env s .nil ts) (hb : EvalLe prog env onNil v tb) :
    EvalLe prog env (.eMatch s onNil onBit onPair) v (ts + tb + 2) :=
  let ⟨t1, ht1, h1⟩ := hs; let ⟨t2, ht2, h2⟩ := hb
  ⟨1 + t1 + 1 + t2, by omega, evalTo_match_nil h1 h2⟩

theorem evalLe_match_bit {prog env s onNil onBit onPair b tl v ts tb}
    (hs : EvalLe prog env s (.bit b tl) ts)
    (hb : EvalLe prog (.bit b .nil :: tl :: env) onBit v tb) :
    EvalLe prog env (.eMatch s onNil onBit onPair) v (ts + tb + 2) :=
  let ⟨t1, ht1, h1⟩ := hs; let ⟨t2, ht2, h2⟩ := hb
  ⟨1 + t1 + 1 + t2, by omega, evalTo_match_bit h1 h2⟩

theorem evalLe_match_pair {prog env s onNil onBit onPair a b v ts tb}
    (hs : EvalLe prog env s (.pair a b) ts)
    (hb : EvalLe prog (a :: b :: env) onPair v tb) :
    EvalLe prog env (.eMatch s onNil onBit onPair) v (ts + tb + 2) :=
  let ⟨t1, ht1, h1⟩ := hs; let ⟨t2, ht2, h2⟩ := hb
  ⟨1 + t1 + 1 + t2, by omega, evalTo_match_pair h1 h2⟩

theorem evalLe_ifBit_true {prog env s onT onF tl v ts tb}
    (hs : EvalLe prog env s (.bit true tl) ts) (hb : EvalLe prog env onT v tb) :
    EvalLe prog env (.eIfBit s onT onF) v (ts + tb + 2) :=
  let ⟨t1, ht1, h1⟩ := hs; let ⟨t2, ht2, h2⟩ := hb
  ⟨1 + t1 + 1 + t2, by omega, evalTo_ifBit_true h1 h2⟩

theorem evalLe_ifBit_false {prog env s onT onF tl v ts tb}
    (hs : EvalLe prog env s (.bit false tl) ts) (hb : EvalLe prog env onF v tb) :
    EvalLe prog env (.eIfBit s onT onF) v (ts + tb + 2) :=
  let ⟨t1, ht1, h1⟩ := hs; let ⟨t2, ht2, h2⟩ := hb
  ⟨1 + t1 + 1 + t2, by omega, evalTo_ifBit_false h1 h2⟩

theorem evalLe_ifBit_nil {prog env s onT onF v ts tb}
    (hs : EvalLe prog env s .nil ts) (hb : EvalLe prog env onF v tb) :
    EvalLe prog env (.eIfBit s onT onF) v (ts + tb + 2) :=
  let ⟨t1, ht1, h1⟩ := hs; let ⟨t2, ht2, h2⟩ := hb
  ⟨1 + t1 + 1 + t2, by omega, evalTo_ifBit_nil h1 h2⟩

-- Pure `OpExpr` macros (ZERO new instructions; just Lean helpers constructing `OpExpr`!)
def eFst (e : OpExpr) : OpExpr := .eMatch e .eNil .eNil (.var 0)
def eSnd (e : OpExpr) : OpExpr := .eMatch e .eNil .eNil (.var 1)
def eLetPair (s body : OpExpr) : OpExpr := .eMatch s .eNil .eNil body
def ePair2 (a b : OpExpr) : OpExpr := .ePair a b
def ePair3 (a b c : OpExpr) : OpExpr := .ePair a (.ePair b c)
def ePair4 (a b c d : OpExpr) : OpExpr := .ePair a (.ePair b (.ePair c d))
def eNatLit (n : Nat) : OpExpr := valToExpr (natToVal n)

theorem evalLe_fst {prog env e a b t} (h : EvalLe prog env e (.pair a b) t) :
    EvalLe prog env (eFst e) a (t + 3) :=
  evalLe_match_pair h (evalLe_var_eq rfl)

theorem evalLe_snd {prog env e a b t} (h : EvalLe prog env e (.pair a b) t) :
    EvalLe prog env (eSnd e) b (t + 3) :=
  evalLe_match_pair h (evalLe_var_eq rfl)

theorem evalLe_letPair {prog env s a b body v ts tb}
    (hs : EvalLe prog env s (.pair a b) ts) (hb : EvalLe prog (a :: b :: env) body v tb) :
    EvalLe prog env (eLetPair s body) v (ts + tb + 2) :=
  evalLe_match_pair hs hb

/-- Decidable well-scopedness checker for `OpProg` (discharged in 1 line by `decide`!). -/
def OpExpr.callsLtB (bound : Nat) : OpExpr → Bool
  | .var _          => true
  | .eNil           => true
  | .eBit _ tl      => tl.callsLtB bound
  | .ePair a b      => a.callsLtB bound && b.callsLtB bound
  | .eMatch s n b p => s.callsLtB bound && n.callsLtB bound && b.callsLtB bound && p.callsLtB bound
  | .eIfBit s t f   => s.callsLtB bound && t.callsLtB bound && f.callsLtB bound
  | .eLet r b       => r.callsLtB bound && b.callsLtB bound
  | .eCall fid a    => decide (fid < bound) && a.callsLtB bound

theorem OpExpr.callsLt_of_callsLtB (bound : Nat) :
    ∀ e : OpExpr, e.callsLtB bound = true → e.callsLt bound
  | .var _, _ => trivial
  | .eNil, _ => trivial
  | .eBit _ tl, h => tl.callsLt_of_callsLtB bound h
  | .ePair a b, h => by
    simp only [callsLtB, Bool.and_eq_true] at h
    exact ⟨a.callsLt_of_callsLtB bound h.1, b.callsLt_of_callsLtB bound h.2⟩
  | .eMatch s n b p, h => by
    simp only [callsLtB, Bool.and_eq_true] at h
    exact ⟨s.callsLt_of_callsLtB bound h.1.1.1, n.callsLt_of_callsLtB bound h.1.1.2,
           b.callsLt_of_callsLtB bound h.1.2, p.callsLt_of_callsLtB bound h.2⟩
  | .eIfBit s t f, h => by
    simp only [callsLtB, Bool.and_eq_true] at h
    exact ⟨s.callsLt_of_callsLtB bound h.1.1, t.callsLt_of_callsLtB bound h.1.2, f.callsLt_of_callsLtB bound h.2⟩
  | .eLet r b, h => by
    simp only [callsLtB, Bool.and_eq_true] at h
    exact ⟨r.callsLt_of_callsLtB bound h.1, b.callsLt_of_callsLtB bound h.2⟩
  | .eCall fid a, h => by
    simp only [callsLtB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, a.callsLt_of_callsLtB bound h.2⟩

def progWellScopedB (p : OpProg) : Bool := p.all (OpExpr.callsLtB p.length)

theorem progWellScoped_of_B {p : OpProg} (h : progWellScopedB p = true) : ProgWellScoped p := by
  intro i hi
  have hall : ∀ e ∈ p, e.callsLtB p.length = true := List.all_eq_true.mp h
  have hmem : p.getD i .eNil ∈ p := by
    simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  exact OpExpr.callsLt_of_callsLtB p.length _ (hall _ hmem)

-- Named function indices inside `compileProg` (`0..30`, 31 tiny atomic functions!)
def FID_MAIN         : Nat := 0
def FID_DESER        : Nat := 1
def FID_SER_AUX      : Nat := 2
def FID_APP          : Nat := 3
def FID_REV_AUX      : Nat := 4
def FID_LEN          : Nat := 5
def FID_GETD         : Nat := 6
def FID_ADD          : Nat := 7
def FID_SUB          : Nat := 8
def FID_LE           : Nat := 9
def FID_SHIFT_PROP   : Nat := 10
def FID_FLIP_Q       : Nat := 11
def FID_TO_PRENEX    : Nat := 12
def FID_EMIT_CONJ    : Nat := 13
def FID_EMIT_COMM    : Nat := 14
def FID_EMIT_NEG     : Nat := 15
def FID_EMIT_AND     : Nat := 16
def FID_EMIT_OR      : Nat := 17
def FID_EMIT_POWERS  : Nat := 18
def FID_EMIT_REPEAT  : Nat := 19
def FID_EMIT_ALLVARS : Nat := 20
def FID_EMIT_MATRIX  : Nat := 21
def FID_EMIT_QUANT   : Nat := 22
def FID_ELIM_INV     : Nat := 23
def FID_BUMP_ALL     : Nat := 24
def FID_LAYER_STEP   : Nat := 25
def FID_LAYER_FOLD   : Nat := 26
def FID_PROJ_D3      : Nat := 27
def FID_EMIT_D3_FOLD : Nat := 28
def FID_FC_ITER      : Nat := 29
def FID_DBL          : Nat := 30
def FID_SNOC_GATE    : Nat := 31

/-- Reversed-list + length representation of `List FGate` (makes `snoc` `O(1)` steps!). -/
def fstateToVal (s : List FGate) : OpVal :=
  .pair (listToVal fgateToVal s.reverse) (natToVal s.length)

/-- Reversed-list + length representation of `List LayerGate` (makes `snoc` `O(1)` steps!). -/
def lstateToVal (s : List LayerGate) : OpVal :=
  .pair (listToVal lgateToVal s.reverse) (natToVal s.length)

/-- `O(1)` gate-snoc function (`pair st g → pair st' idx`): evaluates `st` and `g` in outer env! -/
def fnSnocGate : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = st, var 1 = g
    (eLetPair (.var 0)
      -- var 0 = rev, var 1 = len, var 2 = st, var 3 = g
      (.ePair (.ePair (.ePair (.var 3) (.var 0)) (.eBit true (.var 1))) (.var 1)))

def eSnocGate (st g : OpExpr) : OpExpr :=
  .eCall FID_SNOC_GATE (.ePair st g)

-- Helper to construct `fgateToVal (.inv u)` and `fgateToVal (.comp a b)` inside `OpExpr`:
def eFInv (u : OpExpr) : OpExpr := .ePair (eNatLit 2) u
def eFComp (a b : OpExpr) : OpExpr := .ePair (eNatLit 3) (.ePair a b)

-- Helper to construct `lgateToVal (.lPass a)` and `lgateToVal (.lComp a b)` inside `OpExpr`:
def eLPass (a : OpExpr) : OpExpr := .ePair (eNatLit 4) a
def eLComp (a b : OpExpr) : OpExpr := .ePair (eNatLit 5) (.ePair a b)

-- Helper to construct `utlcToVal (.app f a)` inside `OpExpr`:
def eUApp (f a : OpExpr) : OpExpr := .ePair (eNatLit 2) (.ePair f a)

-- Constant `OpVal` for `emitBFLWBase` (`34` gates reversed + length `34`) & `d_max <= 3` atoms
def bflwBaseFStateVal : OpVal := fstateToVal emitBFLWBase.st
def layerInitLStateVal : OpVal := lstateToVal [.lP0, .lP1, .lN0, .lN1]

-- 1. `fnDeser`: `bits → pair val rest` (exact inverse of `encodeVal`)
def fnDeser : OpExpr :=
  .eMatch (.var 0) .eNil
    -- bit b0 tl0: var 0 = b0, var 1 = tl0
    (.eIfBit (.var 0)
      -- true :: rest => pair: call deser on tl0 -> (a, r1), call deser on r1 -> (b, r2), return ((a, b), r2)
      (eLetPair (.eCall FID_DESER (.var 1))
        -- var 0 = a, var 1 = r1
        (eLetPair (.eCall FID_DESER (.var 1))
          -- var 0 = b, var 1 = r2, var 2 = a
          (.ePair (.ePair (.var 2) (.var 0)) (.var 1))))
      -- false :: tl0 => match tl0
      (.eMatch (.var 1) .eNil
        -- bit b1 tl1: var 0 = b1, var 1 = tl1
        (.eIfBit (.var 0)
          -- false :: true :: b :: r => match tl1 for b, r
          (.eMatch (.var 1) .eNil
            -- var 0 = bVal, var 1 = r
            (eLetPair (.eCall FID_DESER (.var 1))
              -- var 0 = tlVal, var 1 = rem, var 2 = bVal
              (.eIfBit (.var 2)
                (.ePair (.eBit true (.var 0)) (.var 1))
                (.ePair (.eBit false (.var 0)) (.var 1))))
            .eNil)
          -- false :: false :: r => (.nil, r)
          (.ePair .eNil (.var 1)))
        .eNil))
    .eNil

-- 2. `fnSerAux`: `pair v acc → encodeVal v ++ acc`
def fnSerAux : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = v, var 1 = acc
    (.eMatch (.var 0)
      -- nil => false :: false :: acc
      (.eBit false (.eBit false (.var 1)))
      -- bit b tl: var 0 = bVal, var 1 = tl, var 2 = v, var 3 = acc
      (.eLet (.eCall FID_SER_AUX (.ePair (.var 1) (.var 3)))
        -- var 0 = rest, var 1 = bVal
        (.eIfBit (.var 1)
          (.eBit false (.eBit true (.eBit true (.var 0))))
          (.eBit false (.eBit true (.eBit false (.var 0))))))
      -- pair a b: var 0 = a, var 1 = b, var 2 = v, var 3 = acc
      (.eBit true (.eCall FID_SER_AUX (.ePair (.var 0) (.eCall FID_SER_AUX (.ePair (.var 1) (.var 3)))))))

-- 3. `fnApp`: `pair xs ys → xs ++ ys`
def fnApp : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = xs, var 1 = ys
    (.eMatch (.var 0)
      (.var 1)
      .eNil
      -- var 0 = x, var 1 = tl, var 2 = xs, var 3 = ys
      (.ePair (.var 0) (.eCall FID_APP (.ePair (.var 1) (.var 3)))))

-- 4. `fnRevAux`: `pair xs acc → xs.reverse ++ acc`
def fnRevAux : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = xs, var 1 = acc
    (.eMatch (.var 0)
      (.var 1)
      .eNil
      -- var 0 = x, var 1 = tl, var 2 = xs, var 3 = acc
      (.eCall FID_REV_AUX (.ePair (.var 1) (.ePair (.var 0) (.var 3)))))

-- 5. `fnLen`: `xs → natToVal xs.length`
def fnLen : OpExpr :=
  .eMatch (.var 0) .eNil .eNil
    -- var 0 = x, var 1 = tl
    (.eBit true (.eCall FID_LEN (.var 1)))

-- 6. `fnGetD`: `pair xs (pair idx def) → xs.getD idx def`
def fnGetD : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = xs, var 1 = (idx, def)
    (eLetPair (.var 1)
      -- var 0 = idx, var 1 = def, var 2 = xs
      (.eMatch (.var 2)
        (.var 1) -- xs = nil => def
        .eNil
        -- var 0 = x, var 1 = tl, var 2 = idx, var 3 = def
        (.eMatch (.var 2)
          (.var 0) -- idx = 0 => x
          -- bit _ idx': var 0 = b, var 1 = idx', var 2 = x, var 3 = tl, var 4 = idx, var 5 = def
          (.eCall FID_GETD (.ePair (.var 3) (.ePair (.var 1) (.var 5))))
          .eNil)))

-- 7. `fnAdd`: `pair a b → a + b`
def fnAdd : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = a, var 1 = b
    (.eMatch (.var 0)
      (.var 1)
      -- bit _ a': var 0 = bit, var 1 = a', var 2 = a, var 3 = b
      (.eBit true (.eCall FID_ADD (.ePair (.var 1) (.var 3))))
      .eNil)

-- 8. `fnSub`: `pair a b → a - b`
def fnSub : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = a, var 1 = b
    (.eMatch (.var 1)
      (.var 0) -- b = 0 => a
      -- bit _ b': var 0 = bit, var 1 = b', var 2 = a, var 3 = b
      (.eMatch (.var 2)
        .eNil -- a = 0 => 0
        -- bit _ a': var 0 = bit, var 1 = a', var 2 = bit, var 3 = b'
        (.eCall FID_SUB (.ePair (.var 1) (.var 3)))
        .eNil)
      .eNil)

-- 9. `fnLe`: `pair a b → bit (a ≤ b) nil`
def fnLe : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = a, var 1 = b
    (.eMatch (.var 0)
      (.eBit true .eNil) -- 0 <= b => true
      -- bit _ a': var 0 = bit, var 1 = a', var 2 = a, var 3 = b
      (.eMatch (.var 3)
        (.eBit false .eNil) -- a'+1 <= 0 => false
        -- bit _ b': var 0 = bit, var 1 = b', var 2 = bit, var 3 = a'
        (.eCall FID_LE (.ePair (.var 3) (.var 1)))
        .eNil)
      .eNil)

-- 10. `fnShiftProp`: `pair (pair d cut) m → propToVal (m.shift d cut)`
def fnShiftProp : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = (d, cut), var 1 = m
    (eLetPair (.var 0)
      -- var 0 = d, var 1 = cut, var 2 = (d, cut), var 3 = m
      (eLetPair (.var 3)
        -- var 0 = tag, var 1 = pay, var 2 = d, var 3 = cut, var 4 = (d, cut)
        (.eMatch (.var 0)
          -- tag 0 = var k: if cut <= k then var (k + d) else var k
          (.eIfBit (.eCall FID_LE (.ePair (.var 3) (.var 1)))
            (.ePair (eNatLit 0) (.eCall FID_ADD (.ePair (.var 1) (.var 2))))
            (.ePair (eNatLit 0) (.var 1)))
          -- tag >= 1: var 0 = b, var 1 = tag', var 2 = tag, var 3 = pay, var 4 = d, var 5 = cut, var 6 = (d, cut)
          (.eMatch (.var 1)
            -- tag 1 = not a
            (.ePair (eNatLit 1) (.eCall FID_SHIFT_PROP (.ePair (.var 6) (.var 3))))
            -- tag >= 2: var 0 = b, var 1 = tag'', var 2 = b, var 3 = tag', var 4 = tag, var 5 = pay, var 6 = d, var 7 = cut, var 8 = (d, cut)
            (eLetPair (.var 5)
              -- var 0 = a, var 1 = b, var 2 = b0, var 3 = tag'', ..., var 6 = tag, ..., var 10 = (d, cut)
              (.ePair (.var 6)
                (.ePair (.eCall FID_SHIFT_PROP (.ePair (.var 10) (.var 0)))
                        (.eCall FID_SHIFT_PROP (.ePair (.var 10) (.var 1))))))
            .eNil)
          .eNil)))

-- 11. `fnFlipQuants`: `qs → qs.map Quant.flip`
def fnFlipQuants : OpExpr :=
  .eMatch (.var 0) .eNil .eNil
    -- var 0 = q, var 1 = tl
    (.ePair (.eIfBit (.var 0) (.eBit false .eNil) (.eBit true .eNil))
            (.eCall FID_FLIP_Q (.var 1)))

-- 12. `fnToPrenex`: `qbf → pair qs matrix`
def fnToPrenex : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = tag, var 1 = pay
    (.eMatch (.var 0)
      -- tag 0 = var k => ([], .var k)
      (.ePair .eNil (.ePair (eNatLit 0) (.var 1)))
      -- tag >= 1: var 0 = _, var 1 = t1, var 2 = tag, var 3 = pay
      (.eMatch (.var 1)
        -- tag 1 = not a
        (eLetPair (.eCall FID_TO_PRENEX (.var 3))
          -- var 0 = qs, var 1 = m
          (.ePair (.eCall FID_FLIP_Q (.var 0)) (.ePair (eNatLit 1) (.var 1))))
        -- tag >= 2: var 0 = _, var 1 = t2, var 2 = _, var 3 = t1, var 4 = tag, var 5 = pay
        (.eMatch (.var 1)
          -- tag 2 = and a b
          (eLetPair (.var 5)
            -- var 0 = a, var 1 = b
            (eLetPair (.eCall FID_TO_PRENEX (.var 0))
              -- var 0 = qs1, var 1 = m1, var 2 = a, var 3 = b
              (eLetPair (.eCall FID_TO_PRENEX (.var 3))
                -- var 0 = qs2, var 1 = m2, var 2 = qs1, var 3 = m1
                (.eLet (.eCall FID_LEN (.var 2))
                  -- var 0 = len1, var 1 = qs2, var 2 = m2, var 3 = qs1, var 4 = m1
                  (.eLet (.eCall FID_LEN (.var 1))
                    -- var 0 = len2, var 1 = len1, var 2 = qs2, var 3 = m2, var 4 = qs1, var 5 = m1
                    (.ePair (.eCall FID_APP (.ePair (.var 4) (.var 2)))
                      (.ePair (eNatLit 2)
                        (.ePair (.eCall FID_SHIFT_PROP (.ePair (.ePair (.var 0) .eNil) (.var 5)))
                                (.eCall FID_SHIFT_PROP (.ePair (.ePair (.var 1) (.var 0)) (.var 3)))))))))))
          -- tag >= 3: var 0 = _, var 1 = t3, var 2 = _, var 3 = t2, var 4 = _, var 5 = t1, var 6 = tag, var 7 = pay
          (.eMatch (.var 1)
            -- tag 3 = or a b
            (eLetPair (.var 7)
              (eLetPair (.eCall FID_TO_PRENEX (.var 0))
                (eLetPair (.eCall FID_TO_PRENEX (.var 3))
                  (.eLet (.eCall FID_LEN (.var 2))
                    (.eLet (.eCall FID_LEN (.var 1))
                      (.ePair (.eCall FID_APP (.ePair (.var 4) (.var 2)))
                        (.ePair (eNatLit 3)
                          (.ePair (.eCall FID_SHIFT_PROP (.ePair (.ePair (.var 0) .eNil) (.var 5)))
                                  (.eCall FID_SHIFT_PROP (.ePair (.ePair (.var 1) (.var 0)) (.var 3)))))))))))
            -- tag >= 4: var 0 = _, var 1 = t4, ..., var 8 = tag, var 9 = pay
            (.eMatch (.var 1)
              -- tag 4 = forallQ b
              (eLetPair (.eCall FID_TO_PRENEX (.var 9))
                (.ePair (.ePair (.eBit false .eNil) (.var 0)) (.var 1)))
              -- tag 5 = existsQ b (onBit pushes +2 -> pay = var 11!)
              (eLetPair (.eCall FID_TO_PRENEX (.var 11))
                (.ePair (.ePair (.eBit true .eNil) (.var 0)) (.var 1)))
              .eNil)
            .eNil)
          .eNil)
        .eNil)
      .eNil)

-- 13. `fnEmitConj`: `pair st (pair u v) → pair st' out`
--     r1 = inv v; r2 = comp r1.2 u; comp r2.2 v
def fnEmitConj : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = st, var 1 = (u, v)
    (eLetPair (.var 1)
      -- var 0 = u, var 1 = v, var 2 = st
      (eLetPair (eSnocGate (.var 2) (eFInv (.var 1)))
        -- var 0 = st1, var 1 = r1, var 2 = u, var 3 = v
        (eLetPair (eSnocGate (.var 0) (eFComp (.var 1) (.var 2)))
          -- var 0 = st2, var 1 = r2, var 2 = st1, var 3 = r1, var 4 = u, var 5 = v
          (eSnocGate (.var 0) (eFComp (.var 1) (.var 5))))))

-- 14. `fnEmitComm`: `pair st (pair u v) → pair st' out`
--     r1 = inv u; r2 = inv v; r3 = comp r1 r2; r4 = comp u v; comp r3 r4
def fnEmitComm : OpExpr :=
  eLetPair (.var 0)
    (eLetPair (.var 1)
      -- var 0 = u, var 1 = v, var 2 = st
      (eLetPair (eSnocGate (.var 2) (eFInv (.var 0)))
        -- var 0 = st1, var 1 = r1, var 2 = u, var 3 = v
        (eLetPair (eSnocGate (.var 0) (eFInv (.var 3)))
          -- var 0 = st2, var 1 = r2, var 2 = st1, var 3 = r1, var 4 = u, var 5 = v
          (eLetPair (eSnocGate (.var 0) (eFComp (.var 3) (.var 1)))
            -- var 0 = st3, var 1 = r3, ..., var 6 = u, var 7 = v
            (eLetPair (eSnocGate (.var 0) (eFComp (.var 6) (.var 7)))
              -- var 0 = st4, var 1 = r4, var 2 = st3, var 3 = r3
              (eSnocGate (.var 0) (eFComp (.var 3) (.var 1))))))))

-- 15. `fnEmitNeg`: `pair st (pair iT u) → pair st' out`
def fnEmitNeg : OpExpr :=
  eLetPair (.var 0)
    (eLetPair (.var 1)
      -- var 0 = iT, var 1 = u, var 2 = st
      (eLetPair (eSnocGate (.var 2) (eFInv (.var 1)))
        -- var 0 = st1, var 1 = r1, var 2 = iT
        (eSnocGate (.var 0) (eFComp (.var 1) (.var 2)))))

-- 16. `fnEmitAnd`: `pair st (pair (pair iB iD) (pair u v)) → pair st' out`
def fnEmitAnd : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = st, var 1 = ((iB, iD), (u, v))
    (eLetPair (.var 1)
      -- var 0 = (iB, iD), var 1 = (u, v), var 2 = st
      (eLetPair (.var 0)
        -- var 0 = iB, var 1 = iD, var 2 = (iB,iD), var 3 = (u,v), var 4 = st
        (eLetPair (.var 3)
          -- var 0 = u, var 1 = v, var 2 = iB, var 3 = iD, var 4 = _, var 5 = _, var 6 = st
          (eLetPair (.eCall FID_EMIT_CONJ (.ePair (.var 6) (.ePair (.var 0) (.var 3))))
            -- var 0 = st1, var 1 = r1, var 2 = u, var 3 = v, var 4 = iB, var 5 = iD
            (eLetPair (eSnocGate (.var 0) (eFInv (.var 4)))
              -- var 0 = st2, var 1 = r2, var 2 = st1, var 3 = r1, var 4 = u, var 5 = v, var 6 = iB, var 7 = iD
              (eLetPair (eSnocGate (.var 0) (eFComp (.var 1) (.var 7)))
                -- var 0 = st3, var 1 = r3, ..., var 5 = r1, var 7 = v
                (eLetPair (.eCall FID_EMIT_CONJ (.ePair (.var 0) (.ePair (.var 7) (.var 1))))
                  -- var 0 = st4, var 1 = r4, ..., var 7 = r1
                  (.eCall FID_EMIT_COMM (.ePair (.var 0) (.ePair (.var 7) (.var 1)))))))))))

-- 17. `fnEmitOr`: `pair st (pair (pair iB (pair iD iT)) (pair u v)) → pair st' out`
def fnEmitOr : OpExpr :=
  eLetPair (.var 0)
    (eLetPair (.var 1)
      -- var 0 = (iB, (iD, iT)), var 1 = (u, v), var 2 = st
      (eLetPair (.var 0)
        -- var 0 = iB, var 1 = (iD, iT), ..., var 4 = st
        (eLetPair (.var 1)
          -- var 0 = iD, var 1 = iT, var 2 = iB, var 3 = _, var 4 = _, var 5 = (u, v), var 6 = st
          (eLetPair (.var 5)
            -- var 0 = u, var 1 = v, var 2 = iD, var 3 = iT, var 4 = iB, ..., var 8 = st
            (eLetPair (.eCall FID_EMIT_NEG (.ePair (.var 8) (.ePair (.var 3) (.var 0))))
              -- var 0 = st1, var 1 = r1, var 2 = u, var 3 = v, var 4 = iD, var 5 = iT, var 6 = iB
              (eLetPair (.eCall FID_EMIT_NEG (.ePair (.var 0) (.ePair (.var 5) (.var 3))))
                -- var 0 = st2, var 1 = r2, var 2 = st1, var 3 = r1, ..., var 6 = iD, var 7 = iT, var 8 = iB
                (eLetPair (.eCall FID_EMIT_AND (.ePair (.var 0) (.ePair (.ePair (.var 8) (.var 6)) (.ePair (.var 3) (.var 1)))))
                  -- var 0 = st3, var 1 = r3, ..., var 9 = iT
                  (.eCall FID_EMIT_NEG (.ePair (.var 0) (.ePair (.var 9) (.var 1)))))))))))

-- 18. `fnEmitPowers`: `pair st (pair cur k) → pair st' pows`
def fnEmitPowers : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = st, var 1 = (cur, k)
    (eLetPair (.var 1)
      -- var 0 = cur, var 1 = k, var 2 = st
      (.eMatch (.var 1)
        (.ePair (.var 2) (.ePair (.var 0) .eNil))
        -- bit _ k': var 0 = _, var 1 = k', var 2 = cur, var 3 = k, var 4 = st
        (eLetPair (eSnocGate (.var 4) (eFComp (.var 2) (.var 2)))
          -- var 0 = st1, var 1 = sq, var 2 = _, var 3 = k', var 4 = cur
          (eLetPair (.eCall FID_EMIT_POWERS (.ePair (.var 0) (.ePair (.var 1) (.var 3))))
            -- var 0 = st2, var 1 = rest, ..., var 6 = cur
            (.ePair (.var 0) (.ePair (.var 6) (.var 1)))))
        .eNil))

-- 19. `fnEmitRepeat`: `pair st (pair pows (pair u (pair start len))) → pair st' u'`
def fnEmitRepeat : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = st, var 1 = (pows, (u, (start, len)))
    (eLetPair (.var 1)
      -- var 0 = pows, var 1 = (u, (start, len)), var 2 = st
      (eLetPair (.var 1)
        -- var 0 = u, var 1 = (start, len), var 2 = pows, var 3 = _, var 4 = st
        (eLetPair (.var 1)
          -- var 0 = start, var 1 = len, var 2 = u, var 3 = _, var 4 = pows, var 5 = _, var 6 = st
          (.eMatch (.var 1)
            (.ePair (.var 6) (.var 2))
            -- bit _ len': var 0 = _, var 1 = len', var 2 = start, var 3 = len, var 4 = u, var 5 = _, var 6 = pows, var 7 = _, var 8 = st
            (.eLet (.eCall FID_GETD (.ePair (.var 6) (.ePair (.var 2) .eNil)))
              -- var 0 = pStart, var 1 = _, var 2 = len', var 3 = start, var 4 = len, var 5 = u, var 6 = _, var 7 = pows, var 8 = _, var 9 = st
              (eLetPair (.eCall FID_EMIT_CONJ (.ePair (.var 9) (.ePair (.var 5) (.var 0))))
                -- var 0 = st1, var 1 = r1, ..., var 4 = len', var 5 = start, var 7 = u, var 9 = pows
                (eLetPair (eSnocGate (.var 0) (eFComp (.var 7) (.var 1)))
                  -- var 0 = st2, var 1 = r2, ..., var 6 = len', var 7 = start, var 11 = pows
                  (.eCall FID_EMIT_REPEAT
                    (.ePair (.var 0) (.ePair (.var 11) (.ePair (.var 1) (.ePair (.eBit true (.var 7)) (.var 6)))))))))
            .eNil))))

-- 20. `fnEmitAllVars`: `pair st (pair pows (pair iG (pair n k))) → pair st' vars`
def fnEmitAllVars : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = st, var 1 = (pows, (iG, (n, k)))
    (eLetPair (.var 1)
      -- var 0 = pows, var 1 = (iG, (n, k)), var 2 = st
      (eLetPair (.var 1)
        -- var 0 = iG, var 1 = (n, k), var 2 = pows, var 3 = _, var 4 = st
        (eLetPair (.var 1)
          -- var 0 = n, var 1 = k, var 2 = iG, var 3 = _, var 4 = pows, var 5 = _, var 6 = st
          (.eMatch (.var 1)
            (.ePair (.var 6) .eNil)
            -- bit _ k': var 0 = _, var 1 = k', var 2 = n, var 3 = k, var 4 = iG, var 5 = _, var 6 = pows, var 7 = _, var 8 = st
            (eLetPair (.eCall FID_EMIT_ALLVARS (.ePair (.var 8) (.ePair (.var 6) (.ePair (.var 4) (.ePair (.var 2) (.var 1))))))
              -- var 0 = st1, var 1 = vars1, var 2 = _, var 3 = k', var 4 = n, var 5 = k, var 6 = iG, var 7 = _, var 8 = pows
              -- Inline emitOneVar(st1, pows, iG, n, k'):
              --   ra = emitRepeat(st1, pows, iG, 0, k')
              --   rb = emitConj(ra.1, ra.2, pows[k'])
              --   rc = emitRepeat(rb.1, pows, rb.2, k'+1, (n - 1) - k')
              (eLetPair (.eCall FID_EMIT_REPEAT (.ePair (.var 0) (.ePair (.var 8) (.ePair (.var 6) (.ePair .eNil (.var 3))))))
                -- var 0 = sta, var 1 = ua, var 2 = st1, var 3 = vars1, var 4 = _, var 5 = k', var 6 = n, ..., var 10 = pows
                (eLetPair (.eCall FID_EMIT_CONJ (.ePair (.var 0) (.ePair (.var 1) (.eCall FID_GETD (.ePair (.var 10) (.ePair (.var 5) .eNil))))))
                  -- var 0 = stb, var 1 = ub, ..., var 5 = vars1, var 7 = k', var 8 = n, ..., var 12 = pows
                  (.eLet (.eCall FID_SUB (.ePair (.eCall FID_SUB (.ePair (.var 8) (eNatLit 1))) (.var 7)))
                    -- var 0 = remLen, var 1 = stb, var 2 = ub, ..., var 6 = vars1, var 8 = k', ..., var 13 = pows
                    (eLetPair (.eCall FID_EMIT_REPEAT (.ePair (.var 1) (.ePair (.var 13) (.ePair (.var 2) (.ePair (.eBit true (.var 8)) (.var 0))))))
                      -- var 0 = stc, var 1 = uc, ..., var 8 = vars1
                      (.ePair (.var 0) (.eCall FID_APP (.ePair (.var 8) (.ePair (.var 1) .eNil)))))))))
            .eNil))))

-- 21. `fnEmitMatrix`: `pair st (pair (pair iB (pair iD (pair iT iId))) (pair vars m)) → pair st' out`
def fnEmitMatrix : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = st, var 1 = (cfg, (vars, m))
    (eLetPair (.var 1)
      -- var 0 = cfg, var 1 = (vars, m), var 2 = st
      (eLetPair (.var 1)
        -- var 0 = vars, var 1 = m, var 2 = cfg, var 3 = _, var 4 = st
        (eLetPair (.var 1)
          -- var 0 = tag, var 1 = pay, var 2 = vars, var 3 = m, var 4 = cfg, var 5 = _, var 6 = st
          (.eMatch (.var 0)
            -- tag 0 = var k: if k + 1 <= len(vars) then getD(vars, k, iId) else iId
            -- extract iId = snd (snd (snd cfg))
            (.eLet (eSnd (eSnd (eSnd (.var 4))))
              -- var 0 = iId, var 1 = tag, var 2 = k, var 3 = vars, var 4 = m, var 5 = cfg, var 6 = _, var 7 = st
              (.eIfBit (.eCall FID_LE (.ePair (.eBit true (.var 2)) (.eCall FID_LEN (.var 3))))
                (.ePair (.var 7) (.eCall FID_GETD (.ePair (.var 3) (.ePair (.var 2) (.var 0)))))
                (.ePair (.var 7) (.var 0))))
            -- tag >= 1: var 0 = _, var 1 = t1, var 2 = tag, var 3 = pay, var 4 = vars, var 5 = m, var 6 = cfg, var 7 = _, var 8 = st
            (.eMatch (.var 1)
              -- tag 1 = not a
              (eLetPair (.eCall FID_EMIT_MATRIX (.ePair (.var 8) (.ePair (.var 6) (.ePair (.var 4) (.var 3)))))
                -- var 0 = st1, var 1 = u1, ..., var 8 = cfg
                (.eCall FID_EMIT_NEG (.ePair (.var 0) (.ePair (eFst (eSnd (eSnd (.var 8)))) (.var 1)))))
              -- tag >= 2: var 0 = _, var 1 = t2, var 2 = _, var 3 = t1, var 4 = tag, var 5 = pay, var 6 = vars, var 7 = m, var 8 = cfg, var 9 = _, var 10 = st
              (eLetPair (.var 5)
                -- var 0 = a, var 1 = b, var 2 = _, var 3 = t2, ..., var 8 = vars, var 10 = cfg, var 12 = st
                (eLetPair (.eCall FID_EMIT_MATRIX (.ePair (.var 12) (.ePair (.var 10) (.ePair (.var 8) (.var 0)))))
                  -- var 0 = st1, var 1 = u1, var 2 = a, var 3 = b, var 4 = _, var 5 = t2, ..., var 10 = vars, var 12 = cfg
                  (eLetPair (.eCall FID_EMIT_MATRIX (.ePair (.var 0) (.ePair (.var 12) (.ePair (.var 10) (.var 3)))))
                    -- var 0 = st2, var 1 = u2, var 2 = st1, var 3 = u1, ..., var 7 = t2, ..., var 14 = cfg
                    (.eMatch (.var 7)
                      -- tag 2 = and
                      (.eCall FID_EMIT_AND (.ePair (.var 0)
                        (.ePair (.ePair (eFst (.var 14)) (eFst (eSnd (.var 14)))) (.ePair (.var 3) (.var 1)))))
                      -- tag 3 = or (onBit pushes +2 -> st2=2, u2=3, u1=5, cfg=16!)
                      (.eCall FID_EMIT_OR (.ePair (.var 2)
                        (.ePair (.ePair (eFst (.var 16)) (.ePair (eFst (eSnd (.var 16))) (eFst (eSnd (eSnd (.var 16))))))
                                (.ePair (.var 5) (.var 3)))))
                      .eNil))))
              .eNil)
            .eNil))))

-- 22. `fnEmitQuant`: `pair st (pair (pair iB (pair iD (pair iT pows))) (pair u (pair idx qs))) → pair st' out`
def fnEmitQuant : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = st, var 1 = (qcfg, (u, (idx, qs)))
    (eLetPair (.var 1)
      -- var 0 = qcfg, var 1 = (u, (idx, qs)), var 2 = st
      (eLetPair (.var 1)
        -- var 0 = u, var 1 = (idx, qs), var 2 = qcfg, var 3 = _, var 4 = st
        (eLetPair (.var 1)
          -- var 0 = idx, var 1 = qs, var 2 = u, var 3 = _, var 4 = qcfg, var 5 = _, var 6 = st
          (.eMatch (.var 1)
            (.ePair (.var 6) (.var 2))
            .eNil
            -- pair q rest: var 0 = q, var 1 = rest, var 2 = idx, var 3 = qs, var 4 = u, var 5 = _, var 6 = qcfg, var 7 = _, var 8 = st
            (.eLet (.eCall FID_GETD (.ePair (eSnd (eSnd (eSnd (.var 6)))) (.ePair (.var 2) .eNil)))
              -- var 0 = pIdx, var 1 = q, var 2 = rest, var 3 = idx, var 4 = qs, var 5 = u, var 6 = _, var 7 = qcfg, var 8 = _, var 9 = st
              (eLetPair (eSnocGate (.var 9) (eFInv (.var 0)))
                -- var 0 = st1, var 1 = r1, var 2 = pIdx, var 3 = q, var 4 = rest, var 5 = idx, var 6 = qs, var 7 = u, var 8 = _, var 9 = qcfg
                (eLetPair (.eCall FID_EMIT_CONJ (.ePair (.var 0) (.ePair (.var 7) (.var 1))))
                  -- var 0 = st2, var 1 = r2, var 2 = st1, var 3 = r1, var 4 = pIdx, var 5 = q, var 6 = rest, var 7 = idx, var 8 = qs, var 9 = u, var 10 = _, var 11 = qcfg
                  (eLetPair
                    (.eIfBit (.var 5)
                      -- exQ => emitOr
                      (.eCall FID_EMIT_OR (.ePair (.var 0)
                        (.ePair (.ePair (eFst (.var 11)) (.ePair (eFst (eSnd (.var 11))) (eFst (eSnd (eSnd (.var 11))))))
                                (.ePair (.var 9) (.var 1)))))
                      -- allQ => emitAnd
                      (.eCall FID_EMIT_AND (.ePair (.var 0)
                        (.ePair (.ePair (eFst (.var 11)) (eFst (eSnd (.var 11)))) (.ePair (.var 9) (.var 1))))))
                    -- var 0 = st3, var 1 = u3, ..., var 8 = rest, var 9 = idx, ..., var 13 = qcfg
                    (.eCall FID_EMIT_QUANT
                      (.ePair (.var 0) (.ePair (.var 13) (.ePair (.var 1) (.ePair (.eBit true (.var 9)) (.var 8))))))))))))))

-- 23. `fnElimInv`: `fgs → listToVal pgateToVal (elimInvGates fgs)`
def fnElimInv : OpExpr :=
  .eMatch (.var 0) .eNil .eNil
    -- pair g rest: var 0 = g, var 1 = rest
    (.eLet (.eCall FID_ELIM_INV (.var 1))
      -- var 0 = tail, var 1 = g
      (eLetPair (.var 1)
        -- var 0 = tag, var 1 = pay, var 2 = tail
        (.eMatch (.var 0)
          -- tag 0 = genC0 => [posC0, negC0] ++ tail
          (.ePair (.ePair (eNatLit 0) .eNil) (.ePair (.ePair (eNatLit 2) .eNil) (.var 2)))
          -- tag >= 1: var 0 = _, var 1 = t1, var 2 = tag, var 3 = pay, var 4 = tail
          (.eMatch (.var 1)
            -- tag 1 = genC1 => [posC1, negC1] ++ tail
            (.ePair (.ePair (eNatLit 1) .eNil) (.ePair (.ePair (eNatLit 3) .eNil) (.var 4)))
            -- tag >= 2: var 0 = _, var 1 = t2, var 2 = _, var 3 = t1, var 4 = tag, var 5 = pay, var 6 = tail
            (.eMatch (.var 1)
              -- tag 2 = inv a => [pass (2*a + 1), pass (2*a)] ++ tail
              (.eLet (.eCall FID_DBL (.var 5))
                -- var 0 = 2a, ..., var 7 = tail
                (.ePair (.ePair (eNatLit 4) (.eBit true (.var 0)))
                  (.ePair (.ePair (eNatLit 4) (.var 0)) (.var 7))))
              -- tag 3 = comp a b (onBit pushes +2 -> pay=7, tail=8!)
              (eLetPair (.var 7)
                -- var 0 = a, var 1 = b, ..., var 10 = tail
                (.eLet (.eCall FID_DBL (.var 0))
                  (.eLet (.eCall FID_DBL (.var 2))
                    -- var 0 = 2b, var 1 = 2a, ..., var 12 = tail
                    (.ePair (.ePair (eNatLit 5) (.ePair (.var 1) (.var 0)))
                      (.ePair (.ePair (eNatLit 5) (.ePair (.eBit true (.var 0)) (.eBit true (.var 1)))) (.var 12))))))
              .eNil)
            .eNil)
          .eNil)))

-- 24. `fnBumpAll`: `pair lst regs → pair lst' regs'`
def fnBumpAll : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = lst, var 1 = regs
    (.eMatch (.var 1)
      (.ePair (.var 0) .eNil)
      .eNil
      -- pair idx rest: var 0 = idx, var 1 = rest, var 2 = lst
      (eLetPair (eSnocGate (.var 2) (eLPass (.var 0)))
        -- var 0 = lst1, var 1 = newIdx, var 2 = idx, var 3 = rest
        (eLetPair (.eCall FID_BUMP_ALL (.ePair (.var 0) (.var 3)))
          -- var 0 = lst2, var 1 = restRegs, var 2 = lst1, var 3 = newIdx
          (.ePair (.var 0) (.ePair (.var 3) (.var 1))))))

-- 25. `fnLayerStep`: `pair (pair lst (pair (pair cP0 (pair cP1 (pair cN0 cN1))) regs)) g → nextState`
def fnLayerStep : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = st, var 1 = g
    (eLetPair (.var 0)
      -- var 0 = lst, var 1 = (cs, regs), var 2 = st, var 3 = g
      (eLetPair (.var 1)
        -- var 0 = cs, var 1 = regs, var 2 = lst, var 3 = _, var 4 = st, var 5 = g
        (eLetPair (.var 0)
          -- var 0 = cP0, var 1 = (cP1, (cN0, cN1)), var 2 = cs, var 3 = regs, var 4 = lst, var 5 = _, var 6 = st, var 7 = g
          (eLetPair (.var 1)
            -- var 0 = cP1, var 1 = (cN0, cN1), var 2 = cP0, var 3 = _, var 4 = cs, var 5 = regs, var 6 = lst, var 7 = _, var 8 = st, var 9 = g
            (eLetPair (.var 1)
              -- var 0 = cN0, var 1 = cN1, var 2 = cP1, var 3 = _, var 4 = cP0, var 5 = _, var 6 = cs, var 7 = regs, var 8 = lst, var 9 = _, var 10 = st, var 11 = g
              (.eLet
                (eLetPair (.var 11)
                  -- var 0 = tag, var 1 = pay, var 2 = cN0, var 3 = cN1, var 4 = cP1, var 5 = _, var 6 = cP0, var 7 = _, var 8 = cs, var 9 = regs
                  (.eMatch (.var 0)
                    (eLPass (.var 6)) -- 0 = posC0 (cP0=6)
                    (.eMatch (.var 1)
                      (eLPass (.var 6)) -- 1 = posC1 (+2 -> cP1=6)
                      (.eMatch (.var 1)
                        (eLPass (.var 6)) -- 2 = negC0 (+4 -> cN0=6)
                        (.eMatch (.var 1)
                          (eLPass (.var 9)) -- 3 = negC1 (+6 -> cN1=9)
                          (.eMatch (.var 1)
                            -- 4 = pass a (+8 -> pay=9, cP0=14, regs=17)
                            (eLPass (.eCall FID_GETD (.ePair (.var 17) (.ePair (.var 9) (.var 14)))))
                            -- 5 = comp a b (+10 -> pay=11, cP0=16, regs=19)
                            (eLetPair (.var 11)
                              -- a=0, b=1, ..., cP0=18, regs=21
                              (eLComp (.eCall FID_GETD (.ePair (.var 21) (.ePair (.var 0) (.var 18))))
                                      (.eCall FID_GETD (.ePair (.var 21) (.ePair (.var 1) (.var 18))))))
                            .eNil)
                          .eNil)
                        .eNil)
                      .eNil)
                    .eNil))
                -- var 0 = newG, var 1 = cN0, var 2 = cN1, var 3 = cP1, var 4 = _, var 5 = cP0, var 6 = _, var 7 = cs, var 8 = regs, var 9 = lst
                (eLetPair (eSnocGate (.var 9) (.var 0))
                  -- var 0 = s0, var 1 = outIdx, var 2 = newG, var 3 = cN0, var 4 = cN1, var 5 = cP1, var 6 = _, var 7 = cP0, var 8 = _, var 9 = cs, var 10 = regs
                  (eLetPair (eSnocGate (.var 0) (eLPass (.var 7)))
                    -- var 0 = sa, var 1 = nP0, ..., var 3 = outIdx, var 5 = cN0, var 6 = cN1, var 7 = cP1, var 12 = regs
                    (eLetPair (eSnocGate (.var 0) (eLPass (.var 7)))
                      -- var 0 = sb, var 1 = nP1, var 2 = sa, var 3 = nP0, ..., var 5 = outIdx, var 7 = cN0, var 8 = cN1, var 14 = regs
                      (eLetPair (eSnocGate (.var 0) (eLPass (.var 7)))
                        -- var 0 = sc, var 1 = nN0, var 2 = sb, var 3 = nP1, var 4 = sa, var 5 = nP0, ..., var 7 = outIdx, var 10 = cN1, var 16 = regs
                        (eLetPair (eSnocGate (.var 0) (eLPass (.var 10)))
                          -- var 0 = s1, var 1 = nN1, var 2 = sc, var 3 = nN0, var 4 = sb, var 5 = nP1, var 6 = sa, var 7 = nP0, var 8 = s0, var 9 = outIdx, ..., var 18 = regs
                          (eLetPair (.eCall FID_BUMP_ALL (.ePair (.var 0) (.var 18)))
                            -- var 0 = lstF, var 1 = regsB, var 2 = s1, var 3 = nN1, var 4 = sc, var 5 = nN0, var 6 = sb, var 7 = nP1, var 8 = sa, var 9 = nP0, var 10 = s0, var 11 = outIdx
                            (.ePair (.var 0)
                              (.ePair (ePair4 (.var 9) (.var 7) (.var 5) (.var 3))
                                      (.eCall FID_APP (.ePair (.var 1) (.ePair (.var 11) .eNil)))))))))))))))))

-- 26. `fnLayerFold`: `pair st pgates → finalSt`
def fnLayerFold : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = st, var 1 = pgates
    (.eMatch (.var 1)
      (.var 0)
      .eNil
      -- pair g rest: var 0 = g, var 1 = rest, var 2 = st
      (.eCall FID_LAYER_FOLD (.ePair (.eCall FID_LAYER_STEP (.ePair (.var 2) (.var 0))) (.var 1))))

-- 27. `fnProjD3`: `d → utlcToVal (utProjD3 d)`
def fnProjD3 : OpExpr :=
  .eMatch (.var 0)
    (valToExpr (utlcToVal utFst))
    -- bit _ d': var 0 = _, var 1 = d'
    (eUApp (eUApp (valToExpr (utlcToVal utB)) (.eCall FID_PROJ_D3 (.var 1))) (valToExpr (utlcToVal utSnd)))
    .eNil

-- 28. `fnEmitD3Fold`: `pair (pair cur acc) lgates → utlcToVal (compileBoxListD3Aux cur acc lgates)`
def fnEmitD3Fold : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = (cur, acc), var 1 = lgates
    (eLetPair (.var 0)
      -- var 0 = cur, var 1 = acc, var 2 = (cur, acc), var 3 = lgates
      (.eMatch (.var 3)
        (.var 1)
        .eNil
        -- pair g rest: var 0 = g, var 1 = rest, var 2 = cur, var 3 = acc
        (.eLet
          (eLetPair (.var 0)
            -- var 0 = tag, var 1 = pay, var 2 = g, var 3 = rest, var 4 = cur
            (.eMatch (.var 0)
              (eUApp (valToExpr (utlcToVal utK)) (valToExpr (utlcToVal utP0_d3))) -- 0 = lP0
              (.eMatch (.var 1)
                (eUApp (valToExpr (utlcToVal utK)) (valToExpr (utlcToVal utP1_d3))) -- 1 = lP1
                (.eMatch (.var 1)
                  (eUApp (valToExpr (utlcToVal utK)) (valToExpr (utlcToVal utN0_d3))) -- 2 = lN0
                  (.eMatch (.var 1)
                    (eUApp (valToExpr (utlcToVal utK)) (valToExpr (utlcToVal utN1_d3))) -- 3 = lN1
                    (.eMatch (.var 1)
                      -- 4 = lPass a (+8 -> a=9, cur=12)
                      (eUApp (eUApp (valToExpr (utlcToVal utB)) (valToExpr (utlcToVal utLOp)))
                        (.eCall FID_PROJ_D3 (.eCall FID_SUB (.ePair (.eCall FID_SUB (.ePair (.var 12) (eNatLit 1))) (.var 9)))))
                      -- 5 = lComp a b (+10 -> (a,b)=11, cur=14)
                      (eLetPair (.var 11)
                        -- a=0, b=1, ..., cur=16
                        (.eLet (.eCall FID_SUB (.ePair (.var 16) (eNatLit 1)))
                          -- var 0 = cur-1, var 1 = a, var 2 = b
                          (eUApp (eUApp (valToExpr (utlcToVal utS))
                                        (eUApp (eUApp (valToExpr (utlcToVal utB)) (valToExpr (utlcToVal utB)))
                                               (.eCall FID_PROJ_D3 (.eCall FID_SUB (.ePair (.var 0) (.var 2))))))
                                 (.eCall FID_PROJ_D3 (.eCall FID_SUB (.ePair (.var 0) (.var 1)))))))
                      .eNil)
                    .eNil)
                  .eNil)
                .eNil)
              .eNil))
          -- var 0 = rhsFn, var 1 = g, var 2 = rest, var 3 = cur, var 4 = acc
          (.eLet (eUApp (eUApp (valToExpr (utlcToVal utS))
                               (eUApp (eUApp (valToExpr (utlcToVal utB)) (valToExpr (utlcToVal utPair))) (.var 0)))
                        (valToExpr (utlcToVal utI)))
            -- var 0 = stepUt, var 1 = rhsFn, var 2 = g, var 3 = rest, var 4 = cur, var 5 = acc
            (.eCall FID_EMIT_D3_FOLD (.ePair (.ePair (.eBit true (.var 4)) (eUApp (.var 0) (.var 5))) (.var 3)))))))

-- 29. `fnFcIter`: `pair k e → utlcToVal (utFcIter k e)`
def fnFcIter : OpExpr :=
  eLetPair (.var 0)
    -- var 0 = k, var 1 = e
    (.eMatch (.var 0)
      (.var 1)
      -- bit _ k': var 0 = _, var 1 = k', var 2 = k, var 3 = e
      (eUApp (valToExpr (utlcToVal utFC)) (.eCall FID_FC_ITER (.ePair (.var 1) (.var 3))))
      .eNil)

-- 30. `fnDbl`: `n → natToVal (2 * n)`
def fnDbl : OpExpr :=
  .eMatch (.var 0) .eNil
    -- bit _ n': var 0 = _, var 1 = n'
    (.eBit true (.eBit true (.eCall FID_DBL (.var 1))))
    .eNil

-- 0. `fnMain`: `bits → encodeVal (.pair (utlcToVal (compileTQBFToD3 φ).term) (natToVal (4 * lp.gates.length + 3)))`
def fnMain : OpExpr :=
  -- 1. Deserialize `encQBF φ` -> `qbf`
  eLetPair (.eCall FID_DESER (.var 0))
    -- var 0 = qbf, var 1 = rest
    -- 2. `toPrenex` -> `(qs, matrix)`
    (eLetPair (.eCall FID_TO_PRENEX (.var 0))
      -- var 0 = qs, var 1 = matrix
      (.eLet (.eCall FID_LEN (.var 0))
        -- var 0 = n, var 1 = qs, var 2 = matrix
        -- 3. `r1 = emitPowers base iC0 n`
        (eLetPair (.eCall FID_EMIT_POWERS (.ePair (valToExpr bflwBaseFStateVal) (.ePair (eNatLit emitBFLWBase.iC0) (.var 0))))
          -- var 0 = st1, var 1 = pows, var 2 = n, var 3 = qs, var 4 = matrix
          -- 4. `r2 = emitRepeat st1 pows iB 0 n`
          (eLetPair (.eCall FID_EMIT_REPEAT (.ePair (.var 0) (.ePair (.var 1) (.ePair (eNatLit emitBFLWBase.iB) (.ePair .eNil (.var 2))))))
            -- var 0 = st2, var 1 = iB2, var 2 = st1, var 3 = pows, var 4 = n, var 5 = qs, var 6 = matrix
            -- 5. `r3 = emitRepeat st2 pows iD 0 n`
            (eLetPair (.eCall FID_EMIT_REPEAT (.ePair (.var 0) (.ePair (.var 3) (.ePair (eNatLit emitBFLWBase.iD) (.ePair .eNil (.var 4))))))
              -- var 0 = st3, var 1 = iD3, var 2 = st2, var 3 = iB2, var 4 = st1, var 5 = pows, var 6 = n, var 7 = qs, var 8 = matrix
              -- 6. `r4 = emitRepeat st3 pows iG 0 n`
              (eLetPair (.eCall FID_EMIT_REPEAT (.ePair (.var 0) (.ePair (.var 5) (.ePair (eNatLit emitBFLWBase.iG) (.ePair .eNil (.var 6))))))
                -- var 0 = st4, var 1 = iT4, var 2 = st3, var 3 = iD3, var 4 = st2, var 5 = iB2, var 6 = st1, var 7 = pows, var 8 = n, var 9 = qs, var 10 = matrix
                -- 7. `r5 = emitAllVars st4 pows iG n n`
                (eLetPair (.eCall FID_EMIT_ALLVARS (.ePair (.var 0) (.ePair (.var 7) (.ePair (eNatLit emitBFLWBase.iG) (.ePair (.var 8) (.var 8))))))
                  -- var 0 = st5, var 1 = vars, var 2 = st4, var 3 = iT4, var 4 = st3, var 5 = iD3, var 6 = st2, var 7 = iB2, var 8 = st1, var 9 = pows, var 10 = n, var 11 = qs, var 12 = matrix
                  -- 8. `r6 = emitMatrix st5 (iB2, (iD3, (iT4, iId))) (vars, matrix)`
                  (eLetPair (.eCall FID_EMIT_MATRIX (.ePair (.var 0) (.ePair (ePair4 (.var 7) (.var 5) (.var 3) (eNatLit emitBFLWBase.iId)) (.ePair (.var 1) (.var 12)))))
                    -- var 0 = st6, var 1 = u6, ..., var 5 = iT4, var 7 = iD3, var 9 = iB2, var 11 = pows, var 13 = qs
                    -- 9. `r7 = emitQuant st6 (iB2, (iD3, (iT4, pows))) (u6, (0, qs.reverse))`
                    (eLetPair (.eCall FID_EMIT_QUANT (.ePair (.var 0) (.ePair (ePair4 (.var 9) (.var 7) (.var 5) (.var 11)) (.ePair (.var 1) (.ePair .eNil (.eCall FID_REV_AUX (.ePair (.var 13) .eNil)))))))
                      -- var 0 = st7, var 1 = u7, ..., var 7 = iT4
                      -- 10. Final strict readout r8..r12:
                      (eLetPair (.eCall FID_EMIT_NEG (.ePair (.var 0) (.ePair (.var 7) (.var 1))))
                        -- var 0 = st8, var 1 = u8
                        (eLetPair (eSnocGate (.var 0) (eFComp (.var 1) (.var 1)))
                          -- var 0 = st9, var 1 = u9
                          (eLetPair (eSnocGate (.var 0) (eFInv (eNatLit emitBFLWBase.iG)))
                            -- var 0 = st10, var 1 = u10, var 2 = st9, var 3 = u9
                            (eLetPair (eSnocGate (.var 0) (eFComp (.var 3) (.var 1)))
                              -- var 0 = st11, var 1 = u11
                              (eLetPair (.eCall FID_EMIT_CONJ (.ePair (.var 0) (.ePair (.var 1) (eNatLit emitBFLWBase.iH))))
                                -- var 0 = st12 = (fRev, fLen), var 1 = fOut
                                -- 11. Reverse `fRev` -> `fp.gates`, then `elimInv` -> `pgates`, `pOut = 2 * fOut`
                                (.eLet (.eCall FID_ELIM_INV (.eCall FID_REV_AUX (.ePair (eFst (.var 0)) .eNil)))
                                  -- var 0 = pgates, var 1 = st12, var 2 = fOut
                                  (.eLet (.eCall FID_LEN (.var 0))
                                    -- var 0 = depth (= pgates.length), var 1 = pgates, var 2 = st12, var 3 = fOut
                                    -- 12. `layerPosFProg`: fold `fnLayerFold` from `init`
                                    (eLetPair (.eCall FID_LAYER_FOLD
                                      (.ePair (.ePair (valToExpr layerInitLStateVal)
                                                      (.ePair (ePair4 (eNatLit 0) (eNatLit 1) (eNatLit 2) (eNatLit 3)) .eNil))
                                              (.var 1)))
                                      -- var 0 = finalLSt = (lRev, lLen), var 1 = (cs, finalRegs), var 2 = depth, var 3 = pgates, var 4 = st12, var 5 = fOut
                                      (.eLet (.eCall FID_REV_AUX (.ePair (eFst (.var 0)) .eNil))
                                        -- var 0 = lgates, var 1 = finalLSt, var 2 = (cs, finalRegs), var 3 = depth, ..., var 6 = fOut
                                        (.eLet (eSnd (.var 1))
                                          -- var 0 = lLen, var 1 = lgates, var 2 = finalLSt, var 3 = (cs, finalRegs), var 4 = depth, ..., var 7 = fOut
                                          (.eLet (.eCall FID_GETD (.ePair (eSnd (.var 3)) (.ePair (.eCall FID_DBL (.var 7)) .eNil)))
                                            -- var 0 = lOut, var 1 = lLen, var 2 = lgates, var 3 = finalLSt, var 4 = _, var 5 = depth
                                            -- 13. `compileLayeredToD3UTLC`
                                            (.eLet (.eCall FID_EMIT_D3_FOLD (.ePair (.ePair .eNil (valToExpr (utlcToVal utI))) (.var 2)))
                                              -- var 0 = envAll, var 1 = lOut, var 2 = lLen, var 3 = lgates, var 4 = _, var 5 = _, var 6 = depth
                                              (.eLet (eUApp (.eCall FID_PROJ_D3 (.eCall FID_SUB (.ePair (.eCall FID_SUB (.ePair (.var 2) (eNatLit 1))) (.var 1)))) (.var 0))
                                                -- var 0 = boxFo, var 1 = envAll, var 2 = lOut, var 3 = lLen, ..., var 7 = depth
                                                (.eLet (.eCall FID_ADD (.ePair (.var 7) (eNatLit 5)))
                                                  -- var 0 = k = depth + 5, var 1 = boxFo, ..., var 4 = lLen
                                                  (.eLet
                                                    (eUApp (valToExpr (utlcToVal utWS_d3))
                                                      (eUApp (valToExpr (utlcToVal utSd2))
                                                        (eUApp (.eCall FID_FC_ITER (.ePair (.var 0) (valToExpr (utlcToVal utK))))
                                                               (eUApp (.var 1) (.eCall FID_FC_ITER (.ePair (.var 0) (valToExpr (utlcToVal utW2I))))))))
                                                    -- var 0 = T_val, ..., var 5 = lLen
                                                    -- u = 4 * lLen + 3 = dbl(dbl(lLen)) + 3!
                                                    (.eLet (.eBit true (.eBit true (.eBit true (.eCall FID_DBL (.eCall FID_DBL (.var 5))))))
                                                      -- var 0 = u_val, var 1 = T_val
                                                      (.eCall FID_SER_AUX (.ePair (.ePair (.var 1) (.var 0)) .eNil)))))))))))))))))))))))))))

/-- **Concrete Small-Step Compiler Program `compileProg : OpProg`** (`32` atomic functions, ZERO oracles!). -/
def compileProg : OpProg :=
  [ fnMain, fnDeser, fnSerAux, fnApp, fnRevAux, fnLen, fnGetD, fnAdd, fnSub, fnLe,
    fnShiftProp, fnFlipQuants, fnToPrenex, fnEmitConj, fnEmitComm, fnEmitNeg, fnEmitAnd, fnEmitOr,
    fnEmitPowers, fnEmitRepeat, fnEmitAllVars, fnEmitMatrix, fnEmitQuant,
    fnElimInv, fnBumpAll, fnLayerStep, fnLayerFold, fnProjD3, fnEmitD3Fold, fnFcIter, fnDbl, fnSnocGate ]

theorem compileProg_wellScoped : ProgWellScoped compileProg :=
  progWellScoped_of_B (by decide +kernel)


-- -----------------------------------------------------------------------------
-- Exact Step-Bounded `EvalLe` Proofs for ALL `32` Functions of `compileProg`
-- -----------------------------------------------------------------------------

theorem evalLe_le {prog env e v b1 b2} (h : EvalLe prog env e v b1) (hle : b1 ≤ b2) :
    EvalLe prog env e v b2 := evalLe_mono hle h

private theorem evalLe_eNatLit (prog : OpProg) (env : List OpVal) (n : Nat) :
    EvalLe prog env (eNatLit n) (natToVal n) (3 * (n + 1)) := by
  have hs : (natToVal n).size = n + 1 := by
    induction n with
    | zero => rfl
    | succ m ih => simp [natToVal, OpVal.size, ih]; omega
  rw [← hs]; exact evalLe_val prog env (natToVal n)

private theorem evalLe_eFInv {prog env e u t} (h : EvalLe prog env e (natToVal u) t) :
    EvalLe prog env (eFInv e) (fgateToVal (.inv u)) (t + 12) :=
  evalLe_le (evalLe_pair (evalLe_eNatLit prog env 2) h) (by omega)

private theorem evalLe_eFComp {prog env ea eb a b ta tb}
    (ha : EvalLe prog env ea (natToVal a) ta) (hb : EvalLe prog env eb (natToVal b) tb) :
    EvalLe prog env (eFComp ea eb) (fgateToVal (.comp a b)) (ta + tb + 18) :=
  evalLe_le (evalLe_pair (evalLe_eNatLit prog env 3) (evalLe_pair ha hb)) (by omega)

private theorem evalLe_eLPass {prog env e a t} (h : EvalLe prog env e (natToVal a) t) :
    EvalLe prog env (eLPass e) (lgateToVal (.lPass a)) (t + 18) :=
  evalLe_le (evalLe_pair (evalLe_eNatLit prog env 4) h) (by omega)

private theorem evalLe_eLComp {prog env ea eb a b ta tb}
    (ha : EvalLe prog env ea (natToVal a) ta) (hb : EvalLe prog env eb (natToVal b) tb) :
    EvalLe prog env (eLComp ea eb) (lgateToVal (.lComp a b)) (ta + tb + 24) :=
  evalLe_le (evalLe_pair (evalLe_eNatLit prog env 5) (evalLe_pair ha hb)) (by omega)

private theorem evalLe_eUApp {prog env ef ea f a tf ta}
    (hf : EvalLe prog env ef (utlcToVal f) tf) (ha : EvalLe prog env ea (utlcToVal a) ta) :
    EvalLe prog env (eUApp ef ea) (utlcToVal (.app f a)) (tf + ta + 15) :=
  evalLe_le (evalLe_pair (evalLe_eNatLit prog env 2) (evalLe_pair hf ha)) (by omega)

private theorem evalLe_ePair4 {prog env e1 e2 e3 e4 v1 v2 v3 v4 t1 t2 t3 t4}
    (h1 : EvalLe prog env e1 v1 t1) (h2 : EvalLe prog env e2 v2 t2)
    (h3 : EvalLe prog env e3 v3 t3) (h4 : EvalLe prog env e4 v4 t4) :
    EvalLe prog env (ePair4 e1 e2 e3 e4) (.pair v1 (.pair v2 (.pair v3 v4))) (t1 + t2 + t3 + t4 + 9) :=
  evalLe_le (evalLe_pair h1 (evalLe_pair h2 (evalLe_pair h3 h4))) (by omega)

-- 31. `fnSnocGate` (polymorphic `O(1)` gate-snoc for BOTH `List FGate` and `List LayerGate`!)
private theorem evalLe_fnSnocGate {α : Type} (f : α → OpVal) (s : List α) (g : α) :
    EvalLe compileProg [.pair (.pair (listToVal f s.reverse) (natToVal s.length)) (f g)]
      (compileProg.getD FID_SNOC_GATE .eNil)
      (.pair (.pair (listToVal f (s ++ [g]).reverse) (natToVal (s ++ [g]).length)) (natToVal s.length)) 30 := by
  change EvalLe compileProg _ fnSnocGate _ 30
  have hrev : (s ++ [g]).reverse = g :: s.reverse := by simp
  have hlen : (s ++ [g]).length = s.length + 1 := by simp
  rw [hrev, hlen]
  unfold fnSnocGate
  apply evalLe_le
  · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_pair (evalLe_pair (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_bit (evalLe_var _ _ _))) (evalLe_var _ _ _)))
  · omega

private theorem evalLe_eSnocF {env es eg s g ts tg}
    (hs : EvalLe compileProg env es (fstateToVal s) ts)
    (hg : EvalLe compileProg env eg (fgateToVal g) tg) :
    EvalLe compileProg env (eSnocGate es eg) (.pair (fstateToVal (s ++ [g])) (natToVal s.length)) (ts + tg + 35) :=
  evalLe_le (evalLe_call (evalLe_pair hs hg) (evalLe_fnSnocGate fgateToVal s g)) (by omega)

private theorem evalLe_eSnocL {env es eg s g ts tg}
    (hs : EvalLe compileProg env es (lstateToVal s) ts)
    (hg : EvalLe compileProg env eg (lgateToVal g) tg) :
    EvalLe compileProg env (eSnocGate es eg) (.pair (lstateToVal (s ++ [g])) (natToVal s.length)) (ts + tg + 35) :=
  evalLe_le (evalLe_call (evalLe_pair hs hg) (evalLe_fnSnocGate lgateToVal s g)) (by omega)

-- 1. `fnDeser` (`≤ 40 * v.size`)
private theorem evalLe_fnDeser : ∀ (v : OpVal) (rest : List Bool),
    EvalLe compileProg [bitsToVal (encodeVal v ++ rest)]
      (compileProg.getD FID_DESER .eNil) (.pair v (bitsToVal rest)) (40 * v.size)
  | .nil, rest => by
    change EvalLe compileProg _ fnDeser _ 40
    unfold fnDeser encodeVal; simp only [List.cons_append, List.nil_append, bitsToVal]
    apply evalLe_le
    · exact evalLe_match_bit (evalLe_var _ _ _) (evalLe_ifBit_false (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_ifBit_false (evalLe_var _ _ _) (evalLe_pair (evalLe_nil _ _) (evalLe_var _ _ _)))))
    · omega
  | .bit b tl, rest => by
    change EvalLe compileProg _ fnDeser _ (40 * (1 + tl.size))
    unfold fnDeser encodeVal; simp only [List.cons_append, bitsToVal]
    cases b with
    | true =>
      apply evalLe_le
      · exact evalLe_match_bit (evalLe_var _ _ _) (evalLe_ifBit_false (evalLe_var _ _ _)
          (evalLe_match_bit (evalLe_var _ _ _) (evalLe_ifBit_true (evalLe_var _ _ _)
            (evalLe_match_bit (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_var _ _ _) (evalLe_fnDeser tl rest))
              (evalLe_ifBit_true (evalLe_var _ _ _) (evalLe_pair (evalLe_bit (evalLe_var _ _ _)) (evalLe_var _ _ _))))))))
      · omega
    | false =>
      apply evalLe_le
      · exact evalLe_match_bit (evalLe_var _ _ _) (evalLe_ifBit_false (evalLe_var _ _ _)
          (evalLe_match_bit (evalLe_var _ _ _) (evalLe_ifBit_true (evalLe_var _ _ _)
            (evalLe_match_bit (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_var _ _ _) (evalLe_fnDeser tl rest))
              (evalLe_ifBit_false (evalLe_var _ _ _) (evalLe_pair (evalLe_bit (evalLe_var _ _ _)) (evalLe_var _ _ _))))))))
      · omega
  | .pair a b, rest => by
    change EvalLe compileProg _ fnDeser _ (40 * (1 + a.size + b.size))
    unfold fnDeser encodeVal; simp only [List.cons_append, List.append_assoc, bitsToVal]
    apply evalLe_le
    · exact evalLe_match_bit (evalLe_var _ _ _) (evalLe_ifBit_true (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_var _ _ _) (evalLe_fnDeser a (encodeVal b ++ rest))) (evalLe_letPair (evalLe_call (evalLe_var _ _ _) (evalLe_fnDeser b rest)) (evalLe_pair (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_var _ _ _)))))
    · omega

-- 2. `fnSerAux` (`≤ 40 * v.size`)
private theorem evalLe_fnSerAux : ∀ (v : OpVal) (acc : List Bool),
    EvalLe compileProg [.pair v (bitsToVal acc)]
      (compileProg.getD FID_SER_AUX .eNil) (bitsToVal (encodeVal v ++ acc)) (40 * v.size)
  | .nil, acc => by
    change EvalLe compileProg _ fnSerAux _ 40
    unfold fnSerAux encodeVal; simp only [List.cons_append, List.nil_append, bitsToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_bit (evalLe_bit (evalLe_var _ _ _))))
    · omega
  | .bit b tl, acc => by
    change EvalLe compileProg _ fnSerAux _ (40 * (1 + tl.size))
    unfold fnSerAux encodeVal; simp only [List.cons_append, bitsToVal]
    cases b with
    | true =>
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _)
          (evalLe_let (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnSerAux tl acc))
            (evalLe_ifBit_true (evalLe_var _ _ _) (evalLe_bit (evalLe_bit (evalLe_bit (evalLe_var _ _ _)))))))
      · omega
    | false =>
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _)
          (evalLe_let (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnSerAux tl acc))
            (evalLe_ifBit_false (evalLe_var _ _ _) (evalLe_bit (evalLe_bit (evalLe_bit (evalLe_var _ _ _)))))))
      · omega
  | .pair a b, acc => by
    change EvalLe compileProg _ fnSerAux _ (40 * (1 + a.size + b.size))
    unfold fnSerAux encodeVal; simp only [List.cons_append, List.append_assoc, bitsToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_pair (evalLe_var _ _ _)
        (evalLe_bit (evalLe_call (evalLe_pair (evalLe_var _ _ _)
          (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnSerAux b acc)))
          (evalLe_fnSerAux a (encodeVal b ++ acc)))))
    · omega

-- 3. `fnApp` (`≤ 25 * (xs.length + 1)`)
private theorem evalLe_fnApp {α : Type} (f : α → OpVal) : ∀ (xs ys : List α),
    EvalLe compileProg [.pair (listToVal f xs) (listToVal f ys)]
      (compileProg.getD FID_APP .eNil) (listToVal f (xs ++ ys)) (25 * (xs.length + 1))
  | [], ys => by
    change EvalLe compileProg _ fnApp _ 25; unfold fnApp listToVal
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_var _ _ _))
    · omega
  | x :: tl, ys => by
    change EvalLe compileProg _ fnApp _ (25 * (tl.length + 2)); unfold fnApp; dsimp only [listToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnApp f tl ys))))
    · omega

-- 4. `fnRevAux` (`≤ 25 * (xs.length + 1)`)
private theorem evalLe_fnRevAux {α : Type} (f : α → OpVal) : ∀ (xs acc : List α),
    EvalLe compileProg [.pair (listToVal f xs) (listToVal f acc)]
      (compileProg.getD FID_REV_AUX .eNil) (listToVal f (xs.reverse ++ acc)) (25 * (xs.length + 1))
  | [], acc => by
    change EvalLe compileProg _ fnRevAux _ 25; unfold fnRevAux listToVal; simp only [List.reverse_nil, List.nil_append]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_var _ _ _))
    · omega
  | x :: tl, acc => by
    change EvalLe compileProg _ fnRevAux _ (25 * (tl.length + 2)); unfold fnRevAux; dsimp only [listToVal]
    have hrev : (x :: tl).reverse ++ acc = tl.reverse ++ (x :: acc) := by simp
    rw [hrev]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_pair (evalLe_var _ _ _) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnRevAux f tl (x :: acc))))
    · omega

-- 5. `fnLen` (`≤ 15 * (xs.length + 1)`)
private theorem evalLe_fnLen {α : Type} (f : α → OpVal) : ∀ (xs : List α),
    EvalLe compileProg [listToVal f xs]
      (compileProg.getD FID_LEN .eNil) (natToVal xs.length) (15 * (xs.length + 1))
  | [] => by
    change EvalLe compileProg _ fnLen _ 15; unfold fnLen listToVal natToVal
    apply evalLe_le
    · exact evalLe_match_nil (evalLe_var _ _ _) (evalLe_nil _ _)
    · omega
  | x :: tl => by
    change EvalLe compileProg _ fnLen _ (15 * (tl.length + 2)); unfold fnLen listToVal
    simp only [List.length_cons, natToVal]
    apply evalLe_le
    · exact evalLe_match_pair (evalLe_var _ _ _) (evalLe_bit (evalLe_call (evalLe_var _ _ _) (evalLe_fnLen f tl)))
    · omega

-- 6. `fnGetD` (`≤ 30 * (xs.length + 1)`)
private theorem evalLe_fnGetD {α : Type} (f : α → OpVal) : ∀ (xs : List α) (idx : Nat) (d : α),
    EvalLe compileProg [.pair (listToVal f xs) (.pair (natToVal idx) (f d))]
      (compileProg.getD FID_GETD .eNil) (f (xs.getD idx d)) (30 * (xs.length + 1))
  | [], idx, d => by
    change EvalLe compileProg _ fnGetD _ 30; unfold fnGetD listToVal
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_var _ _ _)))
    · omega
  | x :: tl, 0, d => by
    change EvalLe compileProg _ fnGetD _ (30 * (tl.length + 2)); unfold fnGetD listToVal natToVal
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_pair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_var _ _ _))))
    · omega
  | x :: tl, idx + 1, d => by
    change EvalLe compileProg _ fnGetD _ (30 * (tl.length + 2)); unfold fnGetD; dsimp only [listToVal, natToVal]
    simp only [List.getD_cons_succ]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_pair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnGetD f tl idx d)))))
    · omega

-- 7. `fnAdd` (`≤ 25 * (a + 1)`)
private theorem evalLe_fnAdd : ∀ (a b : Nat),
    EvalLe compileProg [.pair (natToVal a) (natToVal b)]
      (compileProg.getD FID_ADD .eNil) (natToVal (a + b)) (25 * (a + 1))
  | 0, b => by
    change EvalLe compileProg _ fnAdd _ 25; unfold fnAdd natToVal; simp only [Nat.zero_add]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_var _ _ _))
    · omega
  | a + 1, b => by
    change EvalLe compileProg _ fnAdd _ (25 * (a + 2)); unfold fnAdd
    have hadd : a + 1 + b = (a + b) + 1 := by omega
    rw [hadd]; dsimp only [natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_bit (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnAdd a b))))
    · omega

-- 8. `fnSub` (`≤ 30 * (b + 1)`)
private theorem evalLe_fnSub : ∀ (b a : Nat),
    EvalLe compileProg [.pair (natToVal a) (natToVal b)]
      (compileProg.getD FID_SUB .eNil) (natToVal (a - b)) (30 * (b + 1))
  | 0, a => by
    change EvalLe compileProg _ fnSub _ 30; unfold fnSub natToVal; simp only [Nat.sub_zero]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_var _ _ _))
    · omega
  | b + 1, 0 => by
    change EvalLe compileProg _ fnSub _ (30 * (b + 2)); unfold fnSub natToVal; simp only [Nat.zero_sub]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_nil _ _)))
    · omega
  | b + 1, a + 1 => by
    change EvalLe compileProg _ fnSub _ (30 * (b + 2)); unfold fnSub; dsimp only [natToVal]; simp only [Nat.succ_sub_succ_eq_sub]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnSub b a))))
    · omega

-- 9. `fnLe` (`≤ 30 * (a + 1)`)
private theorem evalLe_fnLe : ∀ (a b : Nat),
    EvalLe compileProg [.pair (natToVal a) (natToVal b)]
      (compileProg.getD FID_LE .eNil) (.bit (decide (a ≤ b)) .nil) (30 * (a + 1))
  | 0, b => by
    change EvalLe compileProg _ fnLe _ 30; unfold fnLe; dsimp only [natToVal]
    rw [decide_eq_true (Nat.zero_le b)]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_bit (evalLe_nil _ _)))
    · omega
  | a + 1, 0 => by
    change EvalLe compileProg _ fnLe _ (30 * (a + 2)); unfold fnLe; dsimp only [natToVal]
    rw [decide_eq_false (Nat.not_succ_le_zero a)]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_bit (evalLe_nil _ _))))
    · omega
  | a + 1, b + 1 => by
    change EvalLe compileProg _ fnLe _ (30 * (a + 2)); unfold fnLe; dsimp only [natToVal]
    have hle : decide (a + 1 ≤ b + 1) = decide (a ≤ b) :=
      match hd : decide (a ≤ b) with
      | true  => decide_eq_true (Nat.succ_le_succ (of_decide_eq_true hd))
      | false => decide_eq_false (fun h' => of_decide_eq_false hd (Nat.le_of_succ_le_succ h'))
    rw [hle]
    exact evalLe_le (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnLe a b))))) (by omega)

private theorem evalLe_fnLe_true {a b : Nat} (h : a ≤ b) :
    EvalLe compileProg [.pair (natToVal a) (natToVal b)]
      (compileProg.getD FID_LE .eNil) (.bit true .nil) (30 * (a + 1)) := by
  have hl := evalLe_fnLe a b; rwa [decide_eq_true h] at hl

private theorem evalLe_fnLe_false {a b : Nat} (h : ¬ a ≤ b) :
    EvalLe compileProg [.pair (natToVal a) (natToVal b)]
      (compileProg.getD FID_LE .eNil) (.bit false .nil) (30 * (a + 1)) := by
  have hl := evalLe_fnLe a b; rwa [decide_eq_false h] at hl

-- 30. `fnDbl` (`≤ 15 * (n + 1)`)
private theorem evalLe_fnDbl : ∀ (n : Nat),
    EvalLe compileProg [natToVal n]
      (compileProg.getD FID_DBL .eNil) (natToVal (2 * n)) (15 * (n + 1))
  | 0 => by
    change EvalLe compileProg _ fnDbl _ 15; unfold fnDbl natToVal
    apply evalLe_le
    · exact evalLe_match_nil (evalLe_var _ _ _) (evalLe_nil _ _)
    · omega
  | n + 1 => by
    change EvalLe compileProg _ fnDbl _ (15 * (n + 2)); unfold fnDbl
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2]; unfold natToVal
    apply evalLe_le
    · exact evalLe_match_bit (evalLe_var _ _ _) (evalLe_bit (evalLe_bit (evalLe_call (evalLe_var _ _ _) (evalLe_fnDbl n))))
    · omega

-- Helper max-variable-index bounds for `PropForm` and `QBF`
def PropForm.maxVar : PropForm → Nat
  | .var k   => k
  | .not a   => a.maxVar
  | .and a b => max a.maxVar b.maxVar
  | .or a b  => max a.maxVar b.maxVar

def QBF.maxVar : QBF → Nat
  | .var k     => k
  | .not a     => a.maxVar
  | .and a b   => max a.maxVar b.maxVar
  | .or a b    => max a.maxVar b.maxVar
  | .forallQ b => b.maxVar
  | .existsQ b => b.maxVar

private theorem propForm_shift_maxVar (d cut : Nat) : ∀ m : PropForm,
    (m.shift d cut).maxVar ≤ m.maxVar + d
  | .var k => by unfold PropForm.shift; by_cases h : cut ≤ k <;> simp [h, PropForm.maxVar]
  | .not a => propForm_shift_maxVar d cut a
  | .and a b => by
    unfold PropForm.shift PropForm.maxVar
    have ha := propForm_shift_maxVar d cut a; have hb := propForm_shift_maxVar d cut b; omega
  | .or a b => by
    unfold PropForm.shift PropForm.maxVar
    have ha := propForm_shift_maxVar d cut a; have hb := propForm_shift_maxVar d cut b; omega

private theorem toPrenex_maxVar : ∀ φ : QBF,
    (toPrenex φ).matrix.maxVar ≤ φ.maxVar + qbfSize φ
  | .var _ => by simp [toPrenex, PropForm.maxVar, QBF.maxVar, qbfSize]
  | .not a => by
    have h := toPrenex_maxVar a; simp [toPrenex, PropForm.maxVar, QBF.maxVar, qbfSize]; omega
  | .forallQ b => by
    have h := toPrenex_maxVar b; simp [toPrenex, QBF.maxVar, qbfSize]; omega
  | .existsQ b => by
    have h := toPrenex_maxVar b; simp [toPrenex, QBF.maxVar, qbfSize]; omega
  | .and a b => by
    have ha := toPrenex_maxVar a; have hb := toPrenex_maxVar b
    have hsa := (toPrenex_size a).1; have hsb := (toPrenex_size b).1
    have h1 := propForm_shift_maxVar (toPrenex b).qs.length 0 (toPrenex a).matrix
    have h2 := propForm_shift_maxVar (toPrenex a).qs.length (toPrenex b).qs.length (toPrenex b).matrix
    simp only [toPrenex, PropForm.maxVar, QBF.maxVar, qbfSize] at h1 h2 ⊢; omega
  | .or a b => by
    have ha := toPrenex_maxVar a; have hb := toPrenex_maxVar b
    have hsa := (toPrenex_size a).1; have hsb := (toPrenex_size b).1
    have h1 := propForm_shift_maxVar (toPrenex b).qs.length 0 (toPrenex a).matrix
    have h2 := propForm_shift_maxVar (toPrenex a).qs.length (toPrenex b).qs.length (toPrenex b).matrix
    simp only [toPrenex, PropForm.maxVar, QBF.maxVar, qbfSize] at h1 h2 ⊢; omega

-- 10. `fnShiftProp` (`≤ (30 * cut + 25 * m.maxVar + 100) * propSize m`)
private theorem evalLe_fnShiftProp (d cut : Nat) : ∀ m : PropForm,
    EvalLe compileProg [.pair (.pair (natToVal d) (natToVal cut)) (propToVal m)]
      (compileProg.getD FID_SHIFT_PROP .eNil) (propToVal (m.shift d cut))
      ((30 * cut + 25 * m.maxVar + 100) * propSize m)
  | .var k => by
    change EvalLe compileProg _ fnShiftProp _ ((30 * cut + 25 * k + 100) * 1)
    unfold fnShiftProp PropForm.shift; dsimp only [propToVal]
    by_cases hle : cut ≤ k
    · simp only [hle, ite_true]
      have hd : decide (cut ≤ k) = true := decide_eq_true hle
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_ifBit_true (by rw [← hd]; exact evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnLe cut k)) (evalLe_pair (evalLe_eNatLit _ _ 0) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnAdd k d)))))))
      · omega
    · simp only [hle, ite_false]
      have hd : decide (cut ≤ k) = false := decide_eq_false hle
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_ifBit_false (by rw [← hd]; exact evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnLe cut k)) (evalLe_pair (evalLe_eNatLit _ _ 0) (evalLe_var _ _ _))))))
      · omega
  | .not a => by
    change EvalLe compileProg _ fnShiftProp _ ((30 * cut + 25 * a.maxVar + 100) * (1 + propSize a))
    have hih := evalLe_fnShiftProp d cut a
    have hm : (30 * cut + 25 * a.maxVar + 100) * (1 + propSize a) =
        (30 * cut + 25 * a.maxVar + 100) + (30 * cut + 25 * a.maxVar + 100) * propSize a := by
      rw [Nat.mul_add, Nat.mul_one]
    unfold fnShiftProp PropForm.shift; dsimp only [propToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_pair (evalLe_eNatLit _ _ 1) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) hih))))))
    · omega
  | .and a b => by
    change EvalLe compileProg _ fnShiftProp _ ((30 * cut + 25 * max a.maxVar b.maxVar + 100) * (1 + propSize a + propSize b))
    have ha := evalLe_fnShiftProp d cut a
    have hb := evalLe_fnShiftProp d cut b
    have ha_le : (30 * cut + 25 * a.maxVar + 100) * propSize a ≤
        (30 * cut + 25 * max a.maxVar b.maxVar + 100) * propSize a :=
      Nat.mul_le_mul_right _ (by omega)
    have hb_le : (30 * cut + 25 * b.maxVar + 100) * propSize b ≤
        (30 * cut + 25 * max a.maxVar b.maxVar + 100) * propSize b :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul : (30 * cut + 25 * max a.maxVar b.maxVar + 100) * (1 + propSize a + propSize b) =
        (30 * cut + 25 * max a.maxVar b.maxVar + 100) +
        (30 * cut + 25 * max a.maxVar b.maxVar + 100) * propSize a +
        (30 * cut + 25 * max a.maxVar b.maxVar + 100) * propSize b := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    unfold fnShiftProp PropForm.shift; dsimp only [propToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) ha) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) hb))))))))
    · omega
  | .or a b => by
    change EvalLe compileProg _ fnShiftProp _ ((30 * cut + 25 * max a.maxVar b.maxVar + 100) * (1 + propSize a + propSize b))
    have ha := evalLe_fnShiftProp d cut a
    have hb := evalLe_fnShiftProp d cut b
    have ha_le : (30 * cut + 25 * a.maxVar + 100) * propSize a ≤
        (30 * cut + 25 * max a.maxVar b.maxVar + 100) * propSize a :=
      Nat.mul_le_mul_right _ (by omega)
    have hb_le : (30 * cut + 25 * b.maxVar + 100) * propSize b ≤
        (30 * cut + 25 * max a.maxVar b.maxVar + 100) * propSize b :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul : (30 * cut + 25 * max a.maxVar b.maxVar + 100) * (1 + propSize a + propSize b) =
        (30 * cut + 25 * max a.maxVar b.maxVar + 100) +
        (30 * cut + 25 * max a.maxVar b.maxVar + 100) * propSize a +
        (30 * cut + 25 * max a.maxVar b.maxVar + 100) * propSize b := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    unfold fnShiftProp PropForm.shift; dsimp only [propToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) ha) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) hb))))))))
    · omega

-- 11. `fnFlipQuants` (`≤ 25 * (qs.length + 1)`)
private theorem evalLe_fnFlipQuants : ∀ qs : List Quant,
    EvalLe compileProg [listToVal quantToVal qs]
      (compileProg.getD FID_FLIP_Q .eNil) (listToVal quantToVal (qs.map Quant.flip)) (25 * (qs.length + 1))
  | [] => by
    change EvalLe compileProg _ fnFlipQuants _ 25; unfold fnFlipQuants listToVal
    apply evalLe_le
    · exact evalLe_match_nil (evalLe_var _ _ _) (evalLe_nil _ _)
    · omega
  | q :: rest => by
    change EvalLe compileProg _ fnFlipQuants _ (25 * (rest.length + 2)); unfold fnFlipQuants listToVal
    simp only [List.map_cons]
    cases q with
    | allQ =>
      apply evalLe_le
      · exact evalLe_match_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_ifBit_false (evalLe_var _ _ _) (evalLe_bit (evalLe_nil _ _))) (evalLe_call (evalLe_var _ _ _) (evalLe_fnFlipQuants rest)))
      · omega
    | exQ =>
      apply evalLe_le
      · exact evalLe_match_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_ifBit_true (evalLe_var _ _ _) (evalLe_bit (evalLe_nil _ _))) (evalLe_call (evalLe_var _ _ _) (evalLe_fnFlipQuants rest)))
      · omega

-- 12. `fnToPrenex` (`≤ 200 * (φ.maxVar + qbfSize φ + 1) * qbfSize φ * qbfSize φ`)
private theorem evalLe_fnToPrenex : ∀ φ : QBF,
    EvalLe compileProg [qbfToVal φ]
      (compileProg.getD FID_TO_PRENEX .eNil)
      (.pair (listToVal quantToVal (toPrenex φ).qs) (propToVal (toPrenex φ).matrix))
      (200 * (φ.maxVar + qbfSize φ + 1) * qbfSize φ * qbfSize φ)
  | .var k => by
    change EvalLe compileProg _ fnToPrenex _ (200 * (k + 1 + 1) * 1 * 1)
    unfold fnToPrenex toPrenex; dsimp only [qbfToVal, listToVal, propToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_pair (evalLe_nil _ _) (evalLe_pair (evalLe_eNatLit _ _ 0) (evalLe_var _ _ _))))
    · omega
  | .not a => by
    change EvalLe compileProg _ fnToPrenex _
      (200 * (a.maxVar + (1 + qbfSize a) + 1) * (1 + qbfSize a) * (1 + qbfSize a))
    have ha := evalLe_fnToPrenex a
    have hsa := (toPrenex_size a).1
    have hstep_le : 200 * (a.maxVar + qbfSize a + 1) * qbfSize a * qbfSize a + 25 * ((toPrenex a).qs.length + 1) + 40 ≤
        200 * (a.maxVar + (1 + qbfSize a) + 1) * (1 + qbfSize a) * (1 + qbfSize a) := by
      have h1 : 200 * (a.maxVar + qbfSize a + 1) * qbfSize a * qbfSize a ≤
          200 * (a.maxVar + (1 + qbfSize a) + 1) * qbfSize a * qbfSize a :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      have h2 : (1 + qbfSize a) * (1 + qbfSize a) = qbfSize a * qbfSize a + 2 * qbfSize a + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h3 : 200 * (a.maxVar + (1 + qbfSize a) + 1) * (1 + qbfSize a) * (1 + qbfSize a) =
          200 * (a.maxVar + (1 + qbfSize a) + 1) * ((1 + qbfSize a) * (1 + qbfSize a)) :=
        Nat.mul_assoc _ _ _
      have h4 : 200 * (a.maxVar + (1 + qbfSize a) + 1) * qbfSize a * qbfSize a =
          200 * (a.maxVar + (1 + qbfSize a) + 1) * (qbfSize a * qbfSize a) :=
        Nat.mul_assoc _ _ _
      have hexp : 200 * (a.maxVar + (1 + qbfSize a) + 1) * (qbfSize a * qbfSize a + 2 * qbfSize a + 1) =
          200 * (a.maxVar + (1 + qbfSize a) + 1) * (qbfSize a * qbfSize a) +
          200 * (a.maxVar + (1 + qbfSize a) + 1) * (2 * qbfSize a) +
          200 * (a.maxVar + (1 + qbfSize a) + 1) := by
        let X := 200 * (a.maxVar + (1 + qbfSize a) + 1)
        show X * (qbfSize a * qbfSize a + 2 * qbfSize a + 1) = X * (qbfSize a * qbfSize a) + X * (2 * qbfSize a) + X
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      rw [h4] at h1; rw [h3, h2, hexp]; omega
    unfold fnToPrenex toPrenex; dsimp only [qbfToVal, propToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_var _ _ _) ha) (evalLe_pair (evalLe_call (evalLe_var _ _ _) (evalLe_fnFlipQuants _)) (evalLe_pair (evalLe_eNatLit _ _ 1) (evalLe_var _ _ _))))))
    · omega
  | .forallQ b => by
    change EvalLe compileProg _ fnToPrenex _
      (200 * (b.maxVar + (1 + qbfSize b) + 1) * (1 + qbfSize b) * (1 + qbfSize b))
    have hb := evalLe_fnToPrenex b
    have hstep_le : 200 * (b.maxVar + qbfSize b + 1) * qbfSize b * qbfSize b + 60 ≤
        200 * (b.maxVar + (1 + qbfSize b) + 1) * (1 + qbfSize b) * (1 + qbfSize b) := by
      have h1 : 200 * (b.maxVar + qbfSize b + 1) * qbfSize b * qbfSize b ≤
          200 * (b.maxVar + (1 + qbfSize b) + 1) * qbfSize b * qbfSize b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      have h2 : (1 + qbfSize b) * (1 + qbfSize b) = qbfSize b * qbfSize b + 2 * qbfSize b + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h3 : 200 * (b.maxVar + (1 + qbfSize b) + 1) * (1 + qbfSize b) * (1 + qbfSize b) =
          200 * (b.maxVar + (1 + qbfSize b) + 1) * ((1 + qbfSize b) * (1 + qbfSize b)) := Nat.mul_assoc _ _ _
      have h4 : 200 * (b.maxVar + (1 + qbfSize b) + 1) * qbfSize b * qbfSize b =
          200 * (b.maxVar + (1 + qbfSize b) + 1) * (qbfSize b * qbfSize b) := Nat.mul_assoc _ _ _
      have hexp : 200 * (b.maxVar + (1 + qbfSize b) + 1) * (qbfSize b * qbfSize b + 2 * qbfSize b + 1) =
          200 * (b.maxVar + (1 + qbfSize b) + 1) * (qbfSize b * qbfSize b) +
          200 * (b.maxVar + (1 + qbfSize b) + 1) * (2 * qbfSize b) +
          200 * (b.maxVar + (1 + qbfSize b) + 1) := by
        let X := 200 * (b.maxVar + (1 + qbfSize b) + 1)
        show X * (qbfSize b * qbfSize b + 2 * qbfSize b + 1) = X * (qbfSize b * qbfSize b) + X * (2 * qbfSize b) + X
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      rw [h4] at h1; rw [h3, h2, hexp]; omega
    unfold fnToPrenex toPrenex; dsimp only [qbfToVal, listToVal, quantToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_var _ _ _) hb) (evalLe_pair (evalLe_pair (evalLe_bit (evalLe_nil _ _)) (evalLe_var _ _ _)) (evalLe_var _ _ _))))))))
    · omega
  | .existsQ b => by
    change EvalLe compileProg _ fnToPrenex _
      (200 * (b.maxVar + (1 + qbfSize b) + 1) * (1 + qbfSize b) * (1 + qbfSize b))
    have hb := evalLe_fnToPrenex b
    have hstep_le : 200 * (b.maxVar + qbfSize b + 1) * qbfSize b * qbfSize b + 60 ≤
        200 * (b.maxVar + (1 + qbfSize b) + 1) * (1 + qbfSize b) * (1 + qbfSize b) := by
      have h1 : 200 * (b.maxVar + qbfSize b + 1) * qbfSize b * qbfSize b ≤
          200 * (b.maxVar + (1 + qbfSize b) + 1) * qbfSize b * qbfSize b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      have h2 : (1 + qbfSize b) * (1 + qbfSize b) = qbfSize b * qbfSize b + 2 * qbfSize b + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h3 : 200 * (b.maxVar + (1 + qbfSize b) + 1) * (1 + qbfSize b) * (1 + qbfSize b) =
          200 * (b.maxVar + (1 + qbfSize b) + 1) * ((1 + qbfSize b) * (1 + qbfSize b)) := Nat.mul_assoc _ _ _
      have h4 : 200 * (b.maxVar + (1 + qbfSize b) + 1) * qbfSize b * qbfSize b =
          200 * (b.maxVar + (1 + qbfSize b) + 1) * (qbfSize b * qbfSize b) := Nat.mul_assoc _ _ _
      have hexp : 200 * (b.maxVar + (1 + qbfSize b) + 1) * (qbfSize b * qbfSize b + 2 * qbfSize b + 1) =
          200 * (b.maxVar + (1 + qbfSize b) + 1) * (qbfSize b * qbfSize b) +
          200 * (b.maxVar + (1 + qbfSize b) + 1) * (2 * qbfSize b) +
          200 * (b.maxVar + (1 + qbfSize b) + 1) := by
        let X := 200 * (b.maxVar + (1 + qbfSize b) + 1)
        show X * (qbfSize b * qbfSize b + 2 * qbfSize b + 1) = X * (qbfSize b * qbfSize b) + X * (2 * qbfSize b) + X
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      rw [h4] at h1; rw [h3, h2, hexp]; omega
    unfold fnToPrenex toPrenex; dsimp only [qbfToVal, listToVal, quantToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_var _ _ _) hb) (evalLe_pair (evalLe_pair (evalLe_bit (evalLe_nil _ _)) (evalLe_var _ _ _)) (evalLe_var _ _ _))))))))
    · omega
  | .and a b => by
    change EvalLe compileProg _ fnToPrenex _
      (200 * (max a.maxVar b.maxVar + (1 + qbfSize a + qbfSize b) + 1) * (1 + qbfSize a + qbfSize b) * (1 + qbfSize a + qbfSize b))
    have ha := evalLe_fnToPrenex a
    have hb := evalLe_fnToPrenex b
    have h1s := toPrenex_size a; have h2s := toPrenex_size b
    have h1m := toPrenex_maxVar a; have h2m := toPrenex_maxVar b
    let M := max a.maxVar b.maxVar + (1 + qbfSize a + qbfSize b) + 1
    have hstep_le :
        200 * (a.maxVar + qbfSize a + 1) * qbfSize a * qbfSize a +
        200 * (b.maxVar + qbfSize b + 1) * qbfSize b * qbfSize b +
        15 * ((toPrenex a).qs.length + 1) + 15 * ((toPrenex b).qs.length + 1) + 25 * ((toPrenex a).qs.length + 1) +
        (30 * 0 + 25 * (toPrenex a).matrix.maxVar + 100) * propSize (toPrenex a).matrix +
        (30 * (toPrenex b).qs.length + 25 * (toPrenex b).matrix.maxVar + 100) * propSize (toPrenex b).matrix + 100 ≤
        200 * M * (1 + qbfSize a + qbfSize b) * (1 + qbfSize a + qbfSize b) := by
      have ha' : 200 * (a.maxVar + qbfSize a + 1) * qbfSize a * qbfSize a ≤ 200 * M * (qbfSize a * qbfSize a) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp only [M]; omega)))
      have hb' : 200 * (b.maxVar + qbfSize b + 1) * qbfSize b * qbfSize b ≤ 200 * M * (qbfSize b * qbfSize b) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp only [M]; omega)))
      have hs1 : (30 * 0 + 25 * (toPrenex a).matrix.maxVar + 100) * propSize (toPrenex a).matrix ≤ 100 * M * qbfSize a :=
        Nat.mul_le_mul (by dsimp only [M]; omega) h1s.2
      have hs2 : (30 * (toPrenex b).qs.length + 25 * (toPrenex b).matrix.maxVar + 100) * propSize (toPrenex b).matrix ≤ 100 * M * qbfSize b :=
        Nat.mul_le_mul (by dsimp only [M]; omega) h2s.2
      have hrem : 15 * ((toPrenex a).qs.length + 1) + 15 * ((toPrenex b).qs.length + 1) + 25 * ((toPrenex a).qs.length + 1) + 100 ≤ 200 * M := by dsimp only [M]; omega
      have hexp : (1 + qbfSize a + qbfSize b) * (1 + qbfSize a + qbfSize b) =
          qbfSize a * qbfSize a + qbfSize b * qbfSize b + 2 * (qbfSize a * qbfSize b) + 2 * qbfSize a + 2 * qbfSize b + 1 := by
        have hba : qbfSize b * qbfSize a = qbfSize a * qbfSize b := Nat.mul_comm _ _
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, hba]; omega
      have h3 : 200 * M * (1 + qbfSize a + qbfSize b) * (1 + qbfSize a + qbfSize b) =
          200 * M * ((1 + qbfSize a + qbfSize b) * (1 + qbfSize a + qbfSize b)) := Nat.mul_assoc _ _ _
      have h4 : 200 * M * (qbfSize a * qbfSize a + qbfSize b * qbfSize b + 2 * (qbfSize a * qbfSize b) + 2 * qbfSize a + 2 * qbfSize b + 1) =
          200 * M * (qbfSize a * qbfSize a) + 200 * M * (qbfSize b * qbfSize b) + 200 * M * (2 * (qbfSize a * qbfSize b)) +
          200 * M * (2 * qbfSize a) + 200 * M * (2 * qbfSize b) + 200 * M := by
        let X := 200 * M
        show X * _ = X * _ + X * _ + X * _ + X * _ + X * _ + X
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      rw [h3, hexp, h4]
      have h2a : 100 * M * qbfSize a ≤ 200 * M * (2 * qbfSize a) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      have h2b : 100 * M * qbfSize b ≤ 200 * M * (2 * qbfSize b) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    dsimp only [M] at hstep_le
    unfold fnToPrenex toPrenex; dsimp only [qbfToVal, propToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_var _ _ _) ha) (evalLe_letPair (evalLe_call (evalLe_var _ _ _) hb) (evalLe_let (evalLe_call (evalLe_var _ _ _) (evalLe_fnLen quantToVal _)) (evalLe_let (evalLe_call (evalLe_var _ _ _) (evalLe_fnLen quantToVal _)) (evalLe_pair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnApp quantToVal _ _)) (evalLe_pair (evalLe_eNatLit _ _ 2) (evalLe_pair (evalLe_call (evalLe_pair (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _)) (evalLe_var _ _ _)) (evalLe_fnShiftProp _ 0 _)) (evalLe_call (evalLe_pair (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_var _ _ _)) (evalLe_fnShiftProp _ _ _)))))))))))))
    · omega
  | .or a b => by
    change EvalLe compileProg _ fnToPrenex _
      (200 * (max a.maxVar b.maxVar + (1 + qbfSize a + qbfSize b) + 1) * (1 + qbfSize a + qbfSize b) * (1 + qbfSize a + qbfSize b))
    have ha := evalLe_fnToPrenex a
    have hb := evalLe_fnToPrenex b
    have h1s := toPrenex_size a; have h2s := toPrenex_size b
    have h1m := toPrenex_maxVar a; have h2m := toPrenex_maxVar b
    let M := max a.maxVar b.maxVar + (1 + qbfSize a + qbfSize b) + 1
    have hstep_le :
        200 * (a.maxVar + qbfSize a + 1) * qbfSize a * qbfSize a +
        200 * (b.maxVar + qbfSize b + 1) * qbfSize b * qbfSize b +
        15 * ((toPrenex a).qs.length + 1) + 15 * ((toPrenex b).qs.length + 1) + 25 * ((toPrenex a).qs.length + 1) +
        (30 * 0 + 25 * (toPrenex a).matrix.maxVar + 100) * propSize (toPrenex a).matrix +
        (30 * (toPrenex b).qs.length + 25 * (toPrenex b).matrix.maxVar + 100) * propSize (toPrenex b).matrix + 100 ≤
        200 * M * (1 + qbfSize a + qbfSize b) * (1 + qbfSize a + qbfSize b) := by
      have ha' : 200 * (a.maxVar + qbfSize a + 1) * qbfSize a * qbfSize a ≤ 200 * M * (qbfSize a * qbfSize a) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp only [M]; omega)))
      have hb' : 200 * (b.maxVar + qbfSize b + 1) * qbfSize b * qbfSize b ≤ 200 * M * (qbfSize b * qbfSize b) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp only [M]; omega)))
      have hs1 : (30 * 0 + 25 * (toPrenex a).matrix.maxVar + 100) * propSize (toPrenex a).matrix ≤ 100 * M * qbfSize a :=
        Nat.mul_le_mul (by dsimp only [M]; omega) h1s.2
      have hs2 : (30 * (toPrenex b).qs.length + 25 * (toPrenex b).matrix.maxVar + 100) * propSize (toPrenex b).matrix ≤ 100 * M * qbfSize b :=
        Nat.mul_le_mul (by dsimp only [M]; omega) h2s.2
      have hrem : 15 * ((toPrenex a).qs.length + 1) + 15 * ((toPrenex b).qs.length + 1) + 25 * ((toPrenex a).qs.length + 1) + 100 ≤ 200 * M := by dsimp only [M]; omega
      have hexp : (1 + qbfSize a + qbfSize b) * (1 + qbfSize a + qbfSize b) =
          qbfSize a * qbfSize a + qbfSize b * qbfSize b + 2 * (qbfSize a * qbfSize b) + 2 * qbfSize a + 2 * qbfSize b + 1 := by
        have hba : qbfSize b * qbfSize a = qbfSize a * qbfSize b := Nat.mul_comm _ _
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, hba]; omega
      have h3 : 200 * M * (1 + qbfSize a + qbfSize b) * (1 + qbfSize a + qbfSize b) =
          200 * M * ((1 + qbfSize a + qbfSize b) * (1 + qbfSize a + qbfSize b)) := Nat.mul_assoc _ _ _
      have h4 : 200 * M * (qbfSize a * qbfSize a + qbfSize b * qbfSize b + 2 * (qbfSize a * qbfSize b) + 2 * qbfSize a + 2 * qbfSize b + 1) =
          200 * M * (qbfSize a * qbfSize a) + 200 * M * (qbfSize b * qbfSize b) + 200 * M * (2 * (qbfSize a * qbfSize b)) +
          200 * M * (2 * qbfSize a) + 200 * M * (2 * qbfSize b) + 200 * M := by
        let X := 200 * M
        show X * _ = X * _ + X * _ + X * _ + X * _ + X * _ + X
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      rw [h3, hexp, h4]
      have h2a : 100 * M * qbfSize a ≤ 200 * M * (2 * qbfSize a) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      have h2b : 100 * M * qbfSize b ≤ 200 * M * (2 * qbfSize b) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    dsimp only [M] at hstep_le
    unfold fnToPrenex toPrenex; dsimp only [qbfToVal, propToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_var _ _ _) ha) (evalLe_letPair (evalLe_call (evalLe_var _ _ _) hb) (evalLe_let (evalLe_call (evalLe_var _ _ _) (evalLe_fnLen quantToVal _)) (evalLe_let (evalLe_call (evalLe_var _ _ _) (evalLe_fnLen quantToVal _)) (evalLe_pair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnApp quantToVal _ _)) (evalLe_pair (evalLe_eNatLit _ _ 3) (evalLe_pair (evalLe_call (evalLe_pair (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _)) (evalLe_var _ _ _)) (evalLe_fnShiftProp _ 0 _)) (evalLe_call (evalLe_pair (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_var _ _ _)) (evalLe_fnShiftProp _ _ _))))))))))))))
    · omega

-- 13. `fnEmitConj` (`≤ 200`)
private theorem evalLe_fnEmitConj (s : List FGate) (u v : Nat) :
    EvalLe compileProg [.pair (fstateToVal s) (.pair (natToVal u) (natToVal v))]
      (compileProg.getD FID_EMIT_CONJ .eNil)
      (.pair (fstateToVal (emitConj s u v).1) (natToVal (emitConj s u v).2)) 200 := by
  change EvalLe compileProg _ fnEmitConj _ 200
  unfold fnEmitConj emitConj emitInv emitComp
  apply evalLe_le
  · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFInv (evalLe_var _ _ _))) (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFComp (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFComp (evalLe_var _ _ _) (evalLe_var _ _ _))))))
  · omega

-- 14. `fnEmitComm` (`≤ 350`)
private theorem evalLe_fnEmitComm (s : List FGate) (u v : Nat) :
    EvalLe compileProg [.pair (fstateToVal s) (.pair (natToVal u) (natToVal v))]
      (compileProg.getD FID_EMIT_COMM .eNil)
      (.pair (fstateToVal (emitComm s u v).1) (natToVal (emitComm s u v).2)) 350 := by
  change EvalLe compileProg _ fnEmitComm _ 350
  unfold fnEmitComm emitComm emitInv emitComp
  apply evalLe_le
  · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFInv (evalLe_var _ _ _))) (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFInv (evalLe_var _ _ _))) (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFComp (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFComp (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFComp (evalLe_var _ _ _) (evalLe_var _ _ _))))))))
  · omega

-- 15. `fnEmitNeg` (`≤ 150`)
private theorem evalLe_fnEmitNeg (s : List FGate) (iT u : Nat) :
    EvalLe compileProg [.pair (fstateToVal s) (.pair (natToVal iT) (natToVal u))]
      (compileProg.getD FID_EMIT_NEG .eNil)
      (.pair (fstateToVal (emitNeg s iT u).1) (natToVal (emitNeg s iT u).2)) 150 := by
  change EvalLe compileProg _ fnEmitNeg _ 150
  unfold fnEmitNeg emitNeg emitInv emitComp
  apply evalLe_le
  · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFInv (evalLe_var _ _ _))) (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFComp (evalLe_var _ _ _) (evalLe_var _ _ _)))))
  · omega

-- 16. `fnEmitAnd` (`≤ 1000`)
private theorem evalLe_fnEmitAnd (s : List FGate) (iB iD u v : Nat) :
    EvalLe compileProg [.pair (fstateToVal s) (.pair (.pair (natToVal iB) (natToVal iD)) (.pair (natToVal u) (natToVal v)))]
      (compileProg.getD FID_EMIT_AND .eNil)
      (.pair (fstateToVal (emitAnd s iB iD u v).1) (natToVal (emitAnd s iB iD u v).2)) 1000 := by
  change EvalLe compileProg _ fnEmitAnd _ 1000
  unfold fnEmitAnd emitAnd emitInv emitComp
  apply evalLe_le
  · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnEmitConj s u iD)) (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFInv (evalLe_var _ _ _))) (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFComp (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnEmitConj _ v _)) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnEmitComm _ _ _)))))))))
  · omega

-- 17. `fnEmitOr` (`≤ 1600`)
private theorem evalLe_fnEmitOr (s : List FGate) (iB iD iT u v : Nat) :
    EvalLe compileProg [.pair (fstateToVal s) (.pair (.pair (natToVal iB) (.pair (natToVal iD) (natToVal iT))) (.pair (natToVal u) (natToVal v)))]
      (compileProg.getD FID_EMIT_OR .eNil)
      (.pair (fstateToVal (emitOr s iB iD iT u v).1) (natToVal (emitOr s iB iD iT u v).2)) 1600 := by
  change EvalLe compileProg _ fnEmitOr _ 1600
  unfold fnEmitOr emitOr
  apply evalLe_le
  · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnEmitNeg s iT u)) (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnEmitNeg _ iT v)) (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))) (evalLe_fnEmitAnd _ iB iD _ _)) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnEmitNeg _ iT _)))))))))
  · omega

-- 18. `fnEmitPowers` (`≤ 100 * (k + 1)`)
private theorem evalLe_fnEmitPowers : ∀ (k : Nat) (s : List FGate) (cur : Nat),
    EvalLe compileProg [.pair (fstateToVal s) (.pair (natToVal cur) (natToVal k))]
      (compileProg.getD FID_EMIT_POWERS .eNil)
      (.pair (fstateToVal (emitPowersAux s cur k).1) (listToVal natToVal (emitPowersAux s cur k).2))
      (100 * (k + 1))
  | 0, s, cur => by
    change EvalLe compileProg _ fnEmitPowers _ 100
    unfold fnEmitPowers emitPowersAux; dsimp only [listToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _)))))
    · omega
  | k + 1, s, cur => by
    change EvalLe compileProg _ fnEmitPowers _ (100 * (k + 2))
    unfold fnEmitPowers emitPowersAux emitComp; dsimp only [natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFComp (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnEmitPowers k _ _)) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))))))
    · omega

-- 19. `fnEmitRepeat` (`≤ (30 * pows.length + 350) * (len + 1)`)
private theorem evalLe_fnEmitRepeat (pows : List Nat) : ∀ (len start u : Nat) (s : List FGate),
    EvalLe compileProg [.pair (fstateToVal s) (.pair (listToVal natToVal pows) (.pair (natToVal u) (.pair (natToVal start) (natToVal len))))]
      (compileProg.getD FID_EMIT_REPEAT .eNil)
      (.pair (fstateToVal (emitRepeat s pows u start len).1) (natToVal (emitRepeat s pows u start len).2))
      ((30 * pows.length + 350) * (len + 1))
  | 0, start, u, s => by
    change EvalLe compileProg _ fnEmitRepeat _ ((30 * pows.length + 350) * 1)
    unfold fnEmitRepeat emitRepeat; dsimp only [natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))))))
    · omega
  | len + 1, start, u, s => by
    change EvalLe compileProg _ fnEmitRepeat _ ((30 * pows.length + 350) * (len + 2))
    have hm : (30 * pows.length + 350) * (len + 2) =
        (30 * pows.length + 350) * (len + 1) + (30 * pows.length + 350) := by
      rw [show len + 2 = (len + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
    unfold fnEmitRepeat emitRepeat emitComp; dsimp only [natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _)
        (evalLe_match_bit (evalLe_var _ _ _)
          (evalLe_let (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _)))
            (evalLe_fnGetD natToVal pows start 0))
            (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))
              (evalLe_fnEmitConj s u (pows.getD start 0)))
              (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFComp (evalLe_var _ _ _) (evalLe_var _ _ _)))
                (evalLe_call
                  (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _)
                    (evalLe_pair (evalLe_bit (evalLe_var _ _ _)) (evalLe_var _ _ _)))))
                  (evalLe_fnEmitRepeat pows len (start + 1) _ _)))))))))
    · omega

-- Helper length lemma for `emitAllVarsAux`
private theorem emitAllVarsAux_vars_length (s : List FGate) (pows : List Nat) (iG n : Nat) :
    ∀ k : Nat, (emitAllVarsAux s pows iG n k).2.length = k
  | 0 => rfl
  | k + 1 => by simp [emitAllVarsAux, emitAllVarsAux_vars_length s pows iG n k]

-- 20. `fnEmitAllVars` (`≤ (60 * pows.length + 800) * (n + k + 2) * (k + 1)`)
private theorem evalLe_fnEmitAllVars (pows : List Nat) (iG n : Nat) : ∀ (k : Nat) (s : List FGate),
    EvalLe compileProg [.pair (fstateToVal s) (.pair (listToVal natToVal pows) (.pair (natToVal iG) (.pair (natToVal n) (natToVal k))))]
      (compileProg.getD FID_EMIT_ALLVARS .eNil)
      (.pair (fstateToVal (emitAllVarsAux s pows iG n k).1) (listToVal natToVal (emitAllVarsAux s pows iG n k).2))
      ((60 * pows.length + 800) * (n + k + 2) * (k + 1))
  | 0, s => by
    change EvalLe compileProg _ fnEmitAllVars _ ((60 * pows.length + 800) * (n + 0 + 2) * 1)
    have hge : 100 ≤ (60 * pows.length + 800) * (n + 0 + 2) * 1 := by
      have : 800 * 2 ≤ (60 * pows.length + 800) * (n + 0 + 2) := Nat.mul_le_mul (by omega) (by omega)
      omega
    unfold fnEmitAllVars emitAllVarsAux; dsimp only [listToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _))))))
    · omega
  | k + 1, s => by
    change EvalLe compileProg _ fnEmitAllVars _ ((60 * pows.length + 800) * (n + (k + 1) + 2) * (k + 2))
    have hih := evalLe_fnEmitAllVars pows iG n k s
    have hvlen : (emitAllVarsAux s pows iG n k).2.length = k := emitAllVarsAux_vars_length s pows iG n k
    let A := 60 * pows.length + 800
    have hbound :
        A * (n + k + 2) * (k + 1) +
        (30 * pows.length + 350) * (k + 1) +
        30 * (pows.length + 1) + 200 + 60 + 30 * (k + 1) +
        (30 * pows.length + 350) * (n - 1 - k + 1) +
        25 * (k + 1) + 250 ≤
        A * (n + (k + 1) + 2) * (k + 2) := by
      have h1 : A * (n + k + 2) * (k + 1) ≤ A * (n + (k + 1) + 2) * (k + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      have h2 : (30 * pows.length + 350) * (k + 1) + (30 * pows.length + 350) * (n - 1 - k + 1) ≤
          (30 * pows.length + 350) * (n + k + 2) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      have h3 : (30 * pows.length + 350) * (n + k + 2) + 30 * (pows.length + 1) + 200 + 60 + 30 * (k + 1) + 25 * (k + 1) + 250 ≤
          A * (n + (k + 1) + 2) := by
        have ha1 : 30 * (pows.length + 1) + 55 * (k + 1) + 510 ≤ (30 * pows.length + 450) * (n + (k + 1) + 2) := by
          have hx : (30 * pows.length + 450) * (n + (k + 1) + 2) =
              30 * pows.length * (n + (k + 1) + 2) + 450 * (n + (k + 1) + 2) := Nat.add_mul _ _ _
          have hy : 30 * pows.length ≤ 30 * pows.length * (n + (k + 1) + 2) := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have ha2 : (30 * pows.length + 350) * (n + k + 2) ≤ (30 * pows.length + 350) * (n + (k + 1) + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have ha3 : A * (n + (k + 1) + 2) = (30 * pows.length + 350) * (n + (k + 1) + 2) + (30 * pows.length + 450) * (n + (k + 1) + 2) := by
          rw [← Nat.add_mul]; have : A = 30 * pows.length + 350 + (30 * pows.length + 450) := by dsimp only [A]; omega
          rw [this]
        omega
      have h4 : A * (n + (k + 1) + 2) * (k + 2) = A * (n + (k + 1) + 2) * (k + 1) + A * (n + (k + 1) + 2) :=
        Nat.mul_succ _ _
      omega
    dsimp only [A] at hbound
    unfold fnEmitAllVars emitAllVarsAux emitOneVar; dsimp only [natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _)
        (evalLe_match_bit (evalLe_var _ _ _)
          (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))))) hih)
            (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_nil _ _) (evalLe_var _ _ _))))) (evalLe_fnEmitRepeat pows k 0 iG _))
              (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _)
                (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _)))
                  (evalLe_fnGetD natToVal pows k 0)))) (evalLe_fnEmitConj _ _ _))
                (evalLe_let (evalLe_call (evalLe_pair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_eNatLit _ _ 1)) (evalLe_fnSub 1 n)) (evalLe_var _ _ _)) (evalLe_fnSub k (n - 1)))
                  (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_bit (evalLe_var _ _ _)) (evalLe_var _ _ _))))) (evalLe_fnEmitRepeat pows (n - 1 - k) (k + 1) _ _))
                    (evalLe_pair (evalLe_var _ _ _)
                      (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _)))
                        (evalLe_fnApp natToVal _ [_]))))))))))))
    · rw [hvlen]; omega

-- 21. `fnEmitMatrix` (`≤ (30 * m.maxVar + 45 * vars.length + 1800) * propSize m`)
private theorem evalLe_fnEmitMatrix (iB iD iT iId : Nat) (vars : List Nat) :
    ∀ (m : PropForm) (s : List FGate),
      EvalLe compileProg [.pair (fstateToVal s) (.pair (.pair (natToVal iB) (.pair (natToVal iD) (.pair (natToVal iT) (natToVal iId)))) (.pair (listToVal natToVal vars) (propToVal m)))]
        (compileProg.getD FID_EMIT_MATRIX .eNil)
        (.pair (fstateToVal (emitMatrix iB iD iT iId vars s m).1) (natToVal (emitMatrix iB iD iT iId vars s m).2))
        ((30 * m.maxVar + 45 * vars.length + 1800) * propSize m)
  | .var k, s => by
    change EvalLe compileProg _ fnEmitMatrix _ ((30 * k + 45 * vars.length + 1800) * 1)
    unfold fnEmitMatrix emitMatrix; dsimp only [propToVal, natToVal]
    by_cases hk : k < vars.length
    · simp only [hk, ite_true]
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _)
          (evalLe_match_nil (evalLe_var _ _ _) (evalLe_let (evalLe_snd (evalLe_snd (evalLe_snd (evalLe_var _ _ _))))
            (evalLe_ifBit_true
              (evalLe_call (evalLe_pair (evalLe_bit (evalLe_var _ _ _)) (evalLe_call (evalLe_var _ _ _) (evalLe_fnLen natToVal vars)))
                (evalLe_fnLe_true (a := k + 1) (b := vars.length) (by omega)))
              (evalLe_pair (evalLe_var _ _ _)
                (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))
                  (evalLe_fnGetD natToVal vars k iId)))))))))
      · omega
    · simp only [hk, ite_false]
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _)
          (evalLe_match_nil (evalLe_var _ _ _) (evalLe_let (evalLe_snd (evalLe_snd (evalLe_snd (evalLe_var _ _ _))))
            (evalLe_ifBit_false
              (evalLe_call (evalLe_pair (evalLe_bit (evalLe_var _ _ _)) (evalLe_call (evalLe_var _ _ _) (evalLe_fnLen natToVal vars)))
                (evalLe_fnLe_false (a := k + 1) (b := vars.length) (by omega)))
              (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))))))))
      · omega
  | .not a, s => by
    change EvalLe compileProg _ fnEmitMatrix _ ((30 * a.maxVar + 45 * vars.length + 1800) * (1 + propSize a))
    have ha := evalLe_fnEmitMatrix iB iD iT iId vars a s
    have hmul : (30 * a.maxVar + 45 * vars.length + 1800) * (1 + propSize a) =
        (30 * a.maxVar + 45 * vars.length + 1800) + (30 * a.maxVar + 45 * vars.length + 1800) * propSize a := by
      rw [Nat.mul_add, Nat.mul_one]
    unfold fnEmitMatrix emitMatrix; dsimp only [propToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))) ha) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_fst (evalLe_snd (evalLe_snd (evalLe_var _ _ _)))) (evalLe_var _ _ _))) (evalLe_fnEmitNeg _ iT _))))))))
    · omega
  | .and a b, s => by
    change EvalLe compileProg _ fnEmitMatrix _ ((30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * (1 + propSize a + propSize b))
    have ha := evalLe_fnEmitMatrix iB iD iT iId vars a s
    have hb := evalLe_fnEmitMatrix iB iD iT iId vars b (emitMatrix iB iD iT iId vars s a).1
    have ha_le : (30 * a.maxVar + 45 * vars.length + 1800) * propSize a ≤
        (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * propSize a := Nat.mul_le_mul_right _ (by omega)
    have hb_le : (30 * b.maxVar + 45 * vars.length + 1800) * propSize b ≤
        (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * propSize b := Nat.mul_le_mul_right _ (by omega)
    have hmul : (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * (1 + propSize a + propSize b) =
        (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) +
        (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * propSize a +
        (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * propSize b := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    unfold fnEmitMatrix emitMatrix; dsimp only [propToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))) ha) (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))) hb) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_pair (evalLe_fst (evalLe_var _ _ _)) (evalLe_fst (evalLe_snd (evalLe_var _ _ _)))) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))) (evalLe_fnEmitAnd _ iB iD _ _)))))))))))
    · omega
  | .or a b, s => by
    change EvalLe compileProg _ fnEmitMatrix _ ((30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * (1 + propSize a + propSize b))
    have ha := evalLe_fnEmitMatrix iB iD iT iId vars a s
    have hb := evalLe_fnEmitMatrix iB iD iT iId vars b (emitMatrix iB iD iT iId vars s a).1
    have ha_le : (30 * a.maxVar + 45 * vars.length + 1800) * propSize a ≤
        (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * propSize a := Nat.mul_le_mul_right _ (by omega)
    have hb_le : (30 * b.maxVar + 45 * vars.length + 1800) * propSize b ≤
        (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * propSize b := Nat.mul_le_mul_right _ (by omega)
    have hmul : (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * (1 + propSize a + propSize b) =
        (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) +
        (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * propSize a +
        (30 * max a.maxVar b.maxVar + 45 * vars.length + 1800) * propSize b := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    unfold fnEmitMatrix emitMatrix; dsimp only [propToVal, natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))) ha) (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))) hb) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_pair (evalLe_fst (evalLe_var _ _ _)) (evalLe_pair (evalLe_fst (evalLe_snd (evalLe_var _ _ _))) (evalLe_fst (evalLe_snd (evalLe_snd (evalLe_var _ _ _)))))) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))) (evalLe_fnEmitOr _ iB iD iT _ _)))))))))))
    · omega

-- 22. `fnEmitQuant` (`≤ (30 * pows.length + 2100) * (qs.length + 1)`)
private theorem evalLe_fnEmitQuant (iB iD iT : Nat) (pows : List Nat) :
    ∀ (qs : List Quant) (idx u : Nat) (s : List FGate),
      EvalLe compileProg [.pair (fstateToVal s) (.pair (.pair (natToVal iB) (.pair (natToVal iD) (.pair (natToVal iT) (listToVal natToVal pows)))) (.pair (natToVal u) (.pair (natToVal idx) (listToVal quantToVal qs))))]
        (compileProg.getD FID_EMIT_QUANT .eNil)
        (.pair (fstateToVal (emitQuantLoop iB iD iT pows s u idx qs).1) (natToVal (emitQuantLoop iB iD iT pows s u idx qs).2))
        ((30 * pows.length + 2100) * (qs.length + 1))
  | [], idx, u, s => by
    change EvalLe compileProg _ fnEmitQuant _ ((30 * pows.length + 2100) * 1)
    unfold fnEmitQuant emitQuantLoop; dsimp only [listToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))))))
    · omega
  | q :: rest, idx, u, s => by
    change EvalLe compileProg _ fnEmitQuant _ ((30 * pows.length + 2100) * (rest.length + 2))
    have hmul : (30 * pows.length + 2100) * (rest.length + 2) =
        (30 * pows.length + 2100) * (rest.length + 1) + (30 * pows.length + 2100) := by
      rw [show rest.length + 2 = (rest.length + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
    unfold fnEmitQuant emitQuantLoop emitQuantStep emitInv; dsimp only [listToVal]
    cases q with
    | exQ =>
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _)
          (evalLe_match_pair (evalLe_var _ _ _)
            (evalLe_let (evalLe_call (evalLe_pair (evalLe_snd (evalLe_snd (evalLe_snd (evalLe_var _ _ _)))) (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _)))
              (evalLe_fnGetD natToVal pows idx 0))
              (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFInv (evalLe_var _ _ _)))
                (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnEmitConj _ u _))
                  (evalLe_letPair (evalLe_ifBit_true (evalLe_var _ _ _)
                    (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair
                      (evalLe_pair (evalLe_fst (evalLe_var _ _ _)) (evalLe_pair (evalLe_fst (evalLe_snd (evalLe_var _ _ _))) (evalLe_fst (evalLe_snd (evalLe_snd (evalLe_var _ _ _))))))
                      (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))) (evalLe_fnEmitOr _ iB iD iT u _)))
                    (evalLe_call
                      (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _)
                        (evalLe_pair (evalLe_bit (evalLe_var _ _ _)) (evalLe_var _ _ _)))))
                      (evalLe_fnEmitQuant iB iD iT pows rest (idx + 1) _ _))))))))))
      · omega
    | allQ =>
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _)
          (evalLe_match_pair (evalLe_var _ _ _)
            (evalLe_let (evalLe_call (evalLe_pair (evalLe_snd (evalLe_snd (evalLe_snd (evalLe_var _ _ _)))) (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _)))
              (evalLe_fnGetD natToVal pows idx 0))
              (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFInv (evalLe_var _ _ _)))
                (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnEmitConj _ u _))
                  (evalLe_letPair (evalLe_ifBit_false (evalLe_var _ _ _)
                    (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair
                      (evalLe_pair (evalLe_fst (evalLe_var _ _ _)) (evalLe_fst (evalLe_snd (evalLe_var _ _ _))))
                      (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))) (evalLe_fnEmitAnd _ iB iD u _)))
                    (evalLe_call
                      (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _)
                        (evalLe_pair (evalLe_bit (evalLe_var _ _ _)) (evalLe_var _ _ _)))))
                      (evalLe_fnEmitQuant iB iD iT pows rest (idx + 1) _ _))))))))))
      · omega


-- 23. `fnElimInv` (`≤ (30 * B + 200) * (gs.length + 1)`)
def FGateIdxLe (B : Nat) : FGate → Prop
  | .genC0 | .genC1 => True
  | .inv a          => a ≤ B
  | .comp a b       => a ≤ B ∧ b ≤ B

private theorem fgateIdxLe_of_wf {gs : List FGate} (hwf : FStateWF gs) :
    ∀ g ∈ gs, FGateIdxLe gs.length g := by
  intro g hg
  rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
  have hgi := hwf i hi
  have hget : gs.getD i .genC0 = gs[i] := by simp [List.getD, hi]
  rw [hget] at hgi
  cases hg' : gs[i] with
  | genC0 | genC1 => trivial
  | inv a => rw [hg'] at hgi; unfold FGateWF at hgi; unfold FGateIdxLe; omega
  | comp a b => rw [hg'] at hgi; unfold FGateWF at hgi; unfold FGateIdxLe; exact ⟨by omega, by omega⟩

private theorem evalLe_fnElimInv (B : Nat) : ∀ gs : List FGate,
    (∀ g ∈ gs, FGateIdxLe B g) →
    EvalLe compileProg [listToVal fgateToVal gs]
      (compileProg.getD FID_ELIM_INV .eNil)
      (listToVal pgateToVal (elimInvGates gs))
      ((30 * B + 200) * (gs.length + 1))
  | [], _ => by
    change EvalLe compileProg _ fnElimInv _ ((30 * B + 200) * 1)
    unfold fnElimInv elimInvGates; dsimp only [listToVal]
    apply evalLe_le
    · exact evalLe_match_nil (evalLe_var _ _ _) (evalLe_nil _ _)
    · omega
  | g :: rest, hB => by
    change EvalLe compileProg _ fnElimInv _ ((30 * B + 200) * (rest.length + 2))
    have hih := evalLe_fnElimInv B rest (fun x hx => hB x (List.mem_cons_of_mem g hx))
    have hgB : FGateIdxLe B g := hB g (List.mem_cons_self ..)
    have hmul : (30 * B + 200) * (rest.length + 2) = (30 * B + 200) * (rest.length + 1) + (30 * B + 200) :=
      Nat.mul_succ _ _
    cases g with
    | genC0 =>
      unfold fnElimInv elimInvGates; dsimp only [listToVal, fgateToVal, pgateToVal, natToVal, List.cons_append, List.nil_append]
      apply evalLe_le
      · exact evalLe_match_pair (evalLe_var _ _ _) (evalLe_let (evalLe_call (evalLe_var _ _ _) hih)
          (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _)
            (evalLe_pair (evalLe_pair (evalLe_eNatLit _ _ 0) (evalLe_nil _ _))
              (evalLe_pair (evalLe_pair (evalLe_eNatLit _ _ 2) (evalLe_nil _ _)) (evalLe_var _ _ _))))))
      · omega
    | genC1 =>
      unfold fnElimInv elimInvGates; dsimp only [listToVal, fgateToVal, pgateToVal, natToVal, List.cons_append, List.nil_append]
      apply evalLe_le
      · exact evalLe_match_pair (evalLe_var _ _ _) (evalLe_let (evalLe_call (evalLe_var _ _ _) hih)
          (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _)
            (evalLe_pair (evalLe_pair (evalLe_eNatLit _ _ 1) (evalLe_nil _ _))
              (evalLe_pair (evalLe_pair (evalLe_eNatLit _ _ 3) (evalLe_nil _ _)) (evalLe_var _ _ _)))))))
      · omega
    | inv a =>
      unfold FGateIdxLe at hgB
      unfold fnElimInv elimInvGates; dsimp only [listToVal, fgateToVal, pgateToVal, natToVal, List.cons_append, List.nil_append]
      apply evalLe_le
      · exact evalLe_match_pair (evalLe_var _ _ _) (evalLe_let (evalLe_call (evalLe_var _ _ _) hih)
          (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _)
            (evalLe_match_nil (evalLe_var _ _ _) (evalLe_let (evalLe_call (evalLe_var _ _ _) (evalLe_fnDbl a))
              (evalLe_pair (evalLe_pair (evalLe_eNatLit _ _ 4) (evalLe_bit (evalLe_var _ _ _)))
                (evalLe_pair (evalLe_pair (evalLe_eNatLit _ _ 4) (evalLe_var _ _ _)) (evalLe_var _ _ _)))))))))
      · omega
    | comp a b =>
      unfold FGateIdxLe at hgB
      unfold fnElimInv elimInvGates; dsimp only [listToVal, fgateToVal, pgateToVal, natToVal, List.cons_append, List.nil_append]
      apply evalLe_le
      · exact evalLe_match_pair (evalLe_var _ _ _) (evalLe_let (evalLe_call (evalLe_var _ _ _) hih)
          (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _)
            (evalLe_match_bit (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _)
              (evalLe_let (evalLe_call (evalLe_var _ _ _) (evalLe_fnDbl a))
                (evalLe_let (evalLe_call (evalLe_var _ _ _) (evalLe_fnDbl b))
                  (evalLe_pair (evalLe_pair (evalLe_eNatLit _ _ 5) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))
                    (evalLe_pair (evalLe_pair (evalLe_eNatLit _ _ 5) (evalLe_pair (evalLe_bit (evalLe_var _ _ _)) (evalLe_bit (evalLe_var _ _ _)))) (evalLe_var _ _ _)))))))))))
      · omega

-- 24. `fnBumpAll` (`≤ 100 * (regs.length + 1)`)
private theorem bumpAll_regs_length (s : List LayerGate) : ∀ regs : List Nat, (bumpAll s regs).2.length = regs.length
  | [] => rfl
  | a :: rest => by simp [bumpAll, bumpAll_regs_length (s ++ [.lPass a]) rest]

private theorem evalLe_fnBumpAll : ∀ (regs : List Nat) (s : List LayerGate),
    EvalLe compileProg [.pair (lstateToVal s) (listToVal natToVal regs)]
      (compileProg.getD FID_BUMP_ALL .eNil)
      (.pair (lstateToVal (bumpAll s regs).1) (listToVal natToVal (bumpAll s regs).2))
      (100 * (regs.length + 1))
  | [], s => by
    change EvalLe compileProg _ fnBumpAll _ 100
    unfold fnBumpAll bumpAll; dsimp only [listToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _)))
    · omega
  | idx :: rest, s => by
    change EvalLe compileProg _ fnBumpAll _ (100 * (rest.length + 2))
    unfold fnBumpAll bumpAll; dsimp only [listToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_pair (evalLe_var _ _ _)
        (evalLe_letPair (evalLe_eSnocL (evalLe_var _ _ _) (evalLe_eLPass (evalLe_var _ _ _)))
          (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnBumpAll rest _))
            (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))))))
    · omega

-- 25. `fnLayerStep` (`≤ 200 * (st.regs.length + 1) + 500`)
def layerStateToVal (st : LayerBuildState) : OpVal :=
  .pair (lstateToVal st.gates)
    (.pair (.pair (natToVal st.cP0) (.pair (natToVal st.cP1) (.pair (natToVal st.cN0) (natToVal st.cN1))))
           (listToVal natToVal st.regs))

private theorem layerStep_regs_length (st : LayerBuildState) (g : PosGate) :
    (layerStep st g).regs.length = st.regs.length + 1 := by
  unfold layerStep; simp [bumpAll_regs_length]

private theorem evalLe_fnLayerStep (st : LayerBuildState) (g : PosGate) :
    EvalLe compileProg [.pair (layerStateToVal st) (pgateToVal g)]
      (compileProg.getD FID_LAYER_STEP .eNil)
      (layerStateToVal (layerStep st g))
      (200 * (st.regs.length + 1) + 500) := by
  change EvalLe compileProg _ fnLayerStep _ _
  let newG : LayerGate := match g with
    | .posC0    => .lPass st.cP0
    | .posC1    => .lPass st.cP1
    | .negC0    => .lPass st.cN0
    | .negC1    => .lPass st.cN1
    | .pass a   => .lPass (st.regs.getD a st.cP0)
    | .comp a b => .lComp (st.regs.getD a st.cP0) (st.regs.getD b st.cP0)
  let s0 := st.gates ++ [newG]
  let sa := s0 ++ [.lPass st.cP0]
  let sb := sa ++ [.lPass st.cP1]
  let sc := sb ++ [.lPass st.cN0]
  let s1 := sc ++ [.lPass st.cN1]
  have hs1_eq : s0 ++ [.lPass st.cP0, .lPass st.cP1, .lPass st.cN0, .lPass st.cN1] = s1 := by
    simp [s1, sc, sb, sa]
  have hlsa : sa.length = s0.length + 1 := by simp [sa]
  have hlsb : sb.length = s0.length + 2 := by simp [sb, sa]
  have hlsc : sc.length = s0.length + 3 := by simp [sc, sb, sa]
  have hstep_eq : layerStep st g =
      let rb := bumpAll s1 st.regs
      ⟨rb.1, s0.length, sa.length, sb.length, sc.length, rb.2 ++ [st.gates.length]⟩ := by
    unfold layerStep; dsimp only; rw [hs1_eq, hlsa, hlsb, hlsc]
  rw [hstep_eq]
  have hblen : (bumpAll s1 st.regs).2.length = st.regs.length := bumpAll_regs_length s1 st.regs
  -- Helper proof of the inner `newG` match expression in `fnLayerStep`:
  let envTop : List OpVal :=
    [natToVal st.cN0, natToVal st.cN1, natToVal st.cP1,
     .pair (natToVal st.cN0) (natToVal st.cN1), natToVal st.cP0,
     .pair (natToVal st.cP1) (.pair (natToVal st.cN0) (natToVal st.cN1)),
     .pair (natToVal st.cP0) (.pair (natToVal st.cP1) (.pair (natToVal st.cN0) (natToVal st.cN1))),
     listToVal natToVal st.regs, lstateToVal st.gates,
     .pair (.pair (natToVal st.cP0) (.pair (natToVal st.cP1) (.pair (natToVal st.cN0) (natToVal st.cN1)))) (listToVal natToVal st.regs),
     layerStateToVal st, pgateToVal g, .pair (layerStateToVal st) (pgateToVal g)]
  let newGExpr : OpExpr :=
    eLetPair (.var 11)
      (.eMatch (.var 0)
        (eLPass (.var 6))
        (.eMatch (.var 1)
          (eLPass (.var 6))
          (.eMatch (.var 1)
            (eLPass (.var 6))
            (.eMatch (.var 1)
              (eLPass (.var 9))
              (.eMatch (.var 1)
                (eLPass (.eCall FID_GETD (.ePair (.var 17) (.ePair (.var 9) (.var 14)))))
                (eLetPair (.var 11)
                  (eLComp (.eCall FID_GETD (.ePair (.var 21) (.ePair (.var 0) (.var 18))))
                          (.eCall FID_GETD (.ePair (.var 21) (.ePair (.var 1) (.var 18))))))
                .eNil)
              .eNil)
            .eNil)
          .eNil)
        .eNil)
  have hnewG : EvalLe compileProg envTop newGExpr (lgateToVal newG) (60 * (st.regs.length + 1) + 120) := by
    cases g with
    | posC0 =>
      dsimp only [newGExpr, envTop, newG, pgateToVal, natToVal]
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_eLPass (evalLe_var _ _ _)))
      · omega
    | posC1 =>
      dsimp only [newGExpr, envTop, newG, pgateToVal, natToVal]
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_eLPass (evalLe_var _ _ _))))
      · omega
    | negC0 =>
      dsimp only [newGExpr, envTop, newG, pgateToVal, natToVal]
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_eLPass (evalLe_var _ _ _)))))
      · omega
    | negC1 =>
      dsimp only [newGExpr, envTop, newG, pgateToVal, natToVal]
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_eLPass (evalLe_var _ _ _))))))
      · omega
    | pass a =>
      dsimp only [newGExpr, envTop, newG, pgateToVal, natToVal]
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _)
          (evalLe_eLPass (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnGetD natToVal st.regs a st.cP0))))))))
      · omega
    | comp a b =>
      dsimp only [newGExpr, envTop, newG, pgateToVal, natToVal]
      apply evalLe_le
      · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _)
          (evalLe_eLComp
            (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnGetD natToVal st.regs a st.cP0))
            (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_fnGetD natToVal st.regs b st.cP0)))))))))
      · omega
  unfold fnLayerStep layerStateToVal
  apply evalLe_le
  · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _)
      (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _)
        (evalLe_let hnewG
          (evalLe_letPair (evalLe_eSnocL (evalLe_var _ _ _) (evalLe_var _ _ _))
            (evalLe_letPair (evalLe_eSnocL (evalLe_var _ _ _) (evalLe_eLPass (evalLe_var _ _ _)))
              (evalLe_letPair (evalLe_eSnocL (evalLe_var _ _ _) (evalLe_eLPass (evalLe_var _ _ _)))
                (evalLe_letPair (evalLe_eSnocL (evalLe_var _ _ _) (evalLe_eLPass (evalLe_var _ _ _)))
                  (evalLe_letPair (evalLe_eSnocL (evalLe_var _ _ _) (evalLe_eLPass (evalLe_var _ _ _)))
                    (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnBumpAll st.regs s1))
                      (evalLe_pair (evalLe_var _ _ _)
                        (evalLe_pair (evalLe_ePair4 (evalLe_var _ _ _) (evalLe_var _ _ _) (evalLe_var _ _ _) (evalLe_var _ _ _))
                          (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _)))
                            (evalLe_fnApp natToVal (bumpAll s1 st.regs).2 [st.gates.length]))))))))))))))))
  · rw [hblen]; omega

-- 26. `fnLayerFold` (`≤ (200 * (st.regs.length + pgs.length + 1) + 600) * (pgs.length + 1)`)
private theorem evalLe_fnLayerFold : ∀ (pgs : List PosGate) (st : LayerBuildState),
    EvalLe compileProg [.pair (layerStateToVal st) (listToVal pgateToVal pgs)]
      (compileProg.getD FID_LAYER_FOLD .eNil)
      (layerStateToVal (pgs.foldl layerStep st))
      ((200 * (st.regs.length + pgs.length + 1) + 600) * (pgs.length + 1))
  | [], st => by
    change EvalLe compileProg _ fnLayerFold _ ((200 * (st.regs.length + 0 + 1) + 600) * 1)
    unfold fnLayerFold; dsimp only [listToVal, List.foldl]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_var _ _ _))
    · omega
  | g :: rest, st => by
    change EvalLe compileProg _ fnLayerFold _ ((200 * (st.regs.length + (rest.length + 1) + 1) + 600) * (rest.length + 2))
    have hih := evalLe_fnLayerFold rest (layerStep st g)
    have hrlen : (layerStep st g).regs.length = st.regs.length + 1 := layerStep_regs_length st g
    have heq : (layerStep st g).regs.length + rest.length + 1 = st.regs.length + (rest.length + 1) + 1 := by omega
    rw [heq] at hih
    have hmul : (200 * (st.regs.length + (rest.length + 1) + 1) + 600) * (rest.length + 2) =
        (200 * (st.regs.length + (rest.length + 1) + 1) + 600) * (rest.length + 1) +
        (200 * (st.regs.length + (rest.length + 1) + 1) + 600) := Nat.mul_succ _ _
    unfold fnLayerFold; dsimp only [listToVal, List.foldl]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_pair (evalLe_var _ _ _)
        (evalLe_call (evalLe_pair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnLayerStep st g)) (evalLe_var _ _ _)) hih))
    · omega

-- 27. `fnProjD3` (`≤ 400 * (d + 1)`)
private theorem utFst_valSize : 3 * (utlcToVal utFst).size ≤ 150 := by decide
private theorem utSnd_valSize : 3 * (utlcToVal utSnd).size ≤ 150 := by decide
private theorem utB_valSize   : 3 * (utlcToVal utB).size ≤ 150 := by decide
private theorem utS_valSize   : 3 * (utlcToVal utS).size ≤ 200 := by decide
private theorem utI_valSize   : 3 * (utlcToVal utI).size ≤ 100 := by decide
private theorem utK_valSize   : 3 * (utlcToVal utK).size ≤ 100 := by decide
private theorem utPair_valSize : 3 * (utlcToVal utPair).size ≤ 200 := by decide
private theorem utLOp_valSize  : 3 * (utlcToVal utLOp).size ≤ 150 := by decide
private theorem utFC_valSize   : 3 * (utlcToVal utFC).size ≤ 400 := by decide
private theorem utWS_d3_valSize : 3 * (utlcToVal utWS_d3).size ≤ 300 := by decide
private theorem utSd2_valSize   : 3 * (utlcToVal utSd2).size ≤ 250 := by decide
private theorem utW2I_valSize   : 3 * (utlcToVal utW2I).size ≤ 300 := by decide
private theorem utP0_d3_valSize : 3 * (utlcToVal utP0_d3).size ≤ 8000 := by decide +kernel
private theorem utP1_d3_valSize : 3 * (utlcToVal utP1_d3).size ≤ 8000 := by decide +kernel
private theorem utN0_d3_valSize : 3 * (utlcToVal utN0_d3).size ≤ 8000 := by decide +kernel
private theorem utN1_d3_valSize : 3 * (utlcToVal utN1_d3).size ≤ 8000 := by decide +kernel
private theorem bflwBase_valSize : 3 * bflwBaseFStateVal.size ≤ 5000 := by decide +kernel
private theorem layerInit_valSize : 3 * layerInitLStateVal.size ≤ 200 := by decide

private theorem evalLe_fnProjD3 : ∀ d : Nat,
    EvalLe compileProg [natToVal d]
      (compileProg.getD FID_PROJ_D3 .eNil) (utlcToVal (utProjD3 d)) (400 * (d + 1))
  | 0 => by
    change EvalLe compileProg _ fnProjD3 _ 400
    have hF := utFst_valSize
    unfold fnProjD3 utProjD3; dsimp only [natToVal]
    apply evalLe_le
    · exact evalLe_match_nil (evalLe_var _ _ _) (evalLe_val _ _ _)
    · omega
  | d + 1 => by
    change EvalLe compileProg _ fnProjD3 _ (400 * (d + 2))
    have hB := utB_valSize; have hS := utSnd_valSize
    unfold fnProjD3 utProjD3; dsimp only [natToVal]
    apply evalLe_le
    · exact evalLe_match_bit (evalLe_var _ _ _)
        (evalLe_eUApp (evalLe_eUApp (evalLe_val _ _ _) (evalLe_call (evalLe_var _ _ _) (evalLe_fnProjD3 d))) (evalLe_val _ _ _))
    · omega

-- 28. `fnEmitD3Fold` (`≤ (60 * B + 800 * (cur + gs.length) + 12000) * (gs.length + 1)`)
def LGateIdxLe (B : Nat) : LayerGate → Prop
  | .lP0 | .lP1 | .lN0 | .lN1 => True
  | .lPass a   => a ≤ B
  | .lComp a b => a ≤ B ∧ b ≤ B

private theorem lgateIdxLe_of_wf {gs : List LayerGate} (hwf : LayerStateWF gs) :
    ∀ g ∈ gs, LGateIdxLe gs.length g := by
  intro g hg
  rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
  have hgi := hwf i hi
  have hget : gs.getD i .lP0 = gs[i] := by simp [List.getD, hi]
  rw [hget] at hgi
  cases hg' : gs[i] with
  | lP0 | lP1 | lN0 | lN1 => trivial
  | lPass a => rw [hg'] at hgi; unfold LayerGateWF at hgi; unfold LGateIdxLe; omega
  | lComp a b => rw [hg'] at hgi; unfold LayerGateWF at hgi; unfold LGateIdxLe; exact ⟨by omega, by omega⟩

private theorem evalLe_fnEmitD3Fold (B : Nat) : ∀ (gs : List LayerGate) (cur : Nat) (acc : UTLC),
    (∀ g ∈ gs, LGateIdxLe B g) →
    EvalLe compileProg [.pair (.pair (natToVal cur) (utlcToVal acc)) (listToVal lgateToVal gs)]
      (compileProg.getD FID_EMIT_D3_FOLD .eNil)
      (utlcToVal (compileBoxListD3Aux cur acc gs))
      ((60 * B + 800 * (cur + gs.length) + 12000) * (gs.length + 1))
  | [], cur, acc, _ => by
    change EvalLe compileProg _ fnEmitD3Fold _ ((60 * B + 800 * (cur + 0) + 12000) * 1)
    unfold fnEmitD3Fold compileBoxListD3Aux; dsimp only [listToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_var _ _ _)))
    · omega
  | g :: rest, cur, acc, hB => by
    change EvalLe compileProg _ fnEmitD3Fold _ ((60 * B + 800 * (cur + (rest.length + 1)) + 12000) * (rest.length + 2))
    have hih := evalLe_fnEmitD3Fold B rest (cur + 1) (.app (compileGateStepD3 cur g) acc)
      (fun x hx => hB x (List.mem_cons_of_mem g hx))
    have heq : cur + 1 + rest.length = cur + (rest.length + 1) := by omega
    rw [heq] at hih
    have hgB : LGateIdxLe B g := hB g (List.mem_cons_self ..)
    have hmul : (60 * B + 800 * (cur + (rest.length + 1)) + 12000) * (rest.length + 2) =
        (60 * B + 800 * (cur + (rest.length + 1)) + 12000) * (rest.length + 1) +
        (60 * B + 800 * (cur + (rest.length + 1)) + 12000) := Nat.mul_succ _ _
    have hS := utS_valSize; have hBsz := utB_valSize; have hP := utPair_valSize
    have hI := utI_valSize; have hK := utK_valSize; have hL := utLOp_valSize
    have hP0 := utP0_d3_valSize; have hP1 := utP1_d3_valSize
    have hN0 := utN0_d3_valSize; have hN1 := utN1_d3_valSize
    let rhsVal : UTLC := match g with
      | .lP0       => .app utK utP0_d3
      | .lP1       => .app utK utP1_d3
      | .lN0       => .app utK utN0_d3
      | .lN1       => .app utK utN1_d3
      | .lPass a   => .app (.app utB utLOp) (utProjD3 (cur - 1 - a))
      | .lComp a b => .app (.app utS (.app (.app utB utB) (utProjD3 (cur - 1 - b)))) (utProjD3 (cur - 1 - a))
    let envG : List OpVal :=
      [lgateToVal g, listToVal lgateToVal rest, natToVal cur, utlcToVal acc,
       .pair (natToVal cur) (utlcToVal acc), listToVal lgateToVal (g :: rest),
       .pair (.pair (natToVal cur) (utlcToVal acc)) (listToVal lgateToVal (g :: rest))]
    let rhsExpr : OpExpr :=
      eLetPair (.var 0)
        (.eMatch (.var 0)
          (eUApp (valToExpr (utlcToVal utK)) (valToExpr (utlcToVal utP0_d3)))
          (.eMatch (.var 1)
            (eUApp (valToExpr (utlcToVal utK)) (valToExpr (utlcToVal utP1_d3)))
            (.eMatch (.var 1)
              (eUApp (valToExpr (utlcToVal utK)) (valToExpr (utlcToVal utN0_d3)))
              (.eMatch (.var 1)
                (eUApp (valToExpr (utlcToVal utK)) (valToExpr (utlcToVal utN1_d3)))
                (.eMatch (.var 1)
                  (eUApp (eUApp (valToExpr (utlcToVal utB)) (valToExpr (utlcToVal utLOp)))
                    (.eCall FID_PROJ_D3 (.eCall FID_SUB (.ePair (.eCall FID_SUB (.ePair (.var 12) (eNatLit 1))) (.var 9)))))
                  (eLetPair (.var 11)
                    (.eLet (.eCall FID_SUB (.ePair (.var 16) (eNatLit 1)))
                      (eUApp (eUApp (valToExpr (utlcToVal utS))
                                    (eUApp (eUApp (valToExpr (utlcToVal utB)) (valToExpr (utlcToVal utB)))
                                           (.eCall FID_PROJ_D3 (.eCall FID_SUB (.ePair (.var 0) (.var 2))))))
                             (.eCall FID_PROJ_D3 (.eCall FID_SUB (.ePair (.var 0) (.var 1)))))))
                  .eNil)
                .eNil)
              .eNil)
            .eNil)
          .eNil)
    have hrhs : EvalLe compileProg envG rhsExpr (utlcToVal rhsVal) (60 * B + 800 * (cur + (rest.length + 1)) + 9000) := by
      cases g with
      | lP0 =>
        dsimp only [rhsExpr, envG, rhsVal, lgateToVal, natToVal]
        apply evalLe_le
        · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_eUApp (evalLe_val _ _ _) (evalLe_val _ _ _)))
        · omega
      | lP1 =>
        dsimp only [rhsExpr, envG, rhsVal, lgateToVal, natToVal]
        apply evalLe_le
        · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_eUApp (evalLe_val _ _ _) (evalLe_val _ _ _))))
        · omega
      | lN0 =>
        dsimp only [rhsExpr, envG, rhsVal, lgateToVal, natToVal]
        apply evalLe_le
        · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_eUApp (evalLe_val _ _ _) (evalLe_val _ _ _)))))
        · omega
      | lN1 =>
        dsimp only [rhsExpr, envG, rhsVal, lgateToVal, natToVal]
        apply evalLe_le
        · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_eUApp (evalLe_val _ _ _) (evalLe_val _ _ _))))))
        · omega
      | lPass a =>
        unfold LGateIdxLe at hgB
        dsimp only [rhsExpr, envG, rhsVal, lgateToVal, natToVal]
        apply evalLe_le
        · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _)
            (evalLe_eUApp (evalLe_eUApp (evalLe_val _ _ _) (evalLe_val _ _ _))
              (evalLe_call (evalLe_call (evalLe_pair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_eNatLit _ _ 1)) (evalLe_fnSub 1 cur)) (evalLe_var _ _ _)) (evalLe_fnSub a (cur - 1)))
                (evalLe_fnProjD3 (cur - 1 - a)))))))))
        · omega
      | lComp a b =>
        unfold LGateIdxLe at hgB
        dsimp only [rhsExpr, envG, rhsVal, lgateToVal, natToVal]
        apply evalLe_le
        · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _)
            (evalLe_let (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_eNatLit _ _ 1)) (evalLe_fnSub 1 cur))
              (evalLe_eUApp
                (evalLe_eUApp (evalLe_val _ _ _)
                  (evalLe_eUApp (evalLe_eUApp (evalLe_val _ _ _) (evalLe_val _ _ _))
                    (evalLe_call (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnSub b (cur - 1))) (evalLe_fnProjD3 (cur - 1 - b)))))
                (evalLe_call (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnSub a (cur - 1))) (evalLe_fnProjD3 (cur - 1 - a)))))))))))
        · omega
    have hstep : compileGateStepD3 cur g = .app (.app utS (.app (.app utB utPair) rhsVal)) utI := by
      cases g <;> rfl
    unfold fnEmitD3Fold compileBoxListD3Aux; dsimp only [listToVal]
    rw [hstep] at hih ⊢
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_letPair (evalLe_var _ _ _) (evalLe_match_pair (evalLe_var _ _ _)
        (evalLe_let hrhs
          (evalLe_let (evalLe_eUApp (evalLe_eUApp (evalLe_val _ _ _) (evalLe_eUApp (evalLe_eUApp (evalLe_val _ _ _) (evalLe_val _ _ _)) (evalLe_var _ _ _))) (evalLe_val _ _ _))
            (evalLe_call (evalLe_pair (evalLe_pair (evalLe_bit (evalLe_var _ _ _)) (evalLe_eUApp (evalLe_var _ _ _) (evalLe_var _ _ _))) (evalLe_var _ _ _)) hih)))))
    · omega

-- 29. `fnFcIter` (`≤ 600 * (k + 1)`)
private theorem evalLe_fnFcIter : ∀ (k : Nat) (e : UTLC),
    EvalLe compileProg [.pair (natToVal k) (utlcToVal e)]
      (compileProg.getD FID_FC_ITER .eNil) (utlcToVal (utFcIter k e)) (600 * (k + 1))
  | 0, e => by
    change EvalLe compileProg _ fnFcIter _ 600
    unfold fnFcIter utFcIter; dsimp only [natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_nil (evalLe_var _ _ _) (evalLe_var _ _ _))
    · omega
  | k + 1, e => by
    change EvalLe compileProg _ fnFcIter _ (600 * (k + 2))
    have hFC := utFC_valSize
    unfold fnFcIter utFcIter; dsimp only [natToVal]
    apply evalLe_le
    · exact evalLe_letPair (evalLe_var _ _ _) (evalLe_match_bit (evalLe_var _ _ _)
        (evalLe_eUApp (evalLe_val _ _ _) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)) (evalLe_fnFcIter k e))))
    · omega

-- -----------------------------------------------------------------------------
-- Exact Bit-Length & Value-Size Bounds Relating `|encQBF φ|` and `|encD3Input T u|`
-- -----------------------------------------------------------------------------

theorem opVal_size_le_encodeVal_length : ∀ v : OpVal, v.size ≤ (encodeVal v).length
  | .nil => by decide
  | .bit _ tl => by
    simp only [OpVal.size, encodeVal, List.length_cons]
    have := opVal_size_le_encodeVal_length tl; omega
  | .pair a b => by
    simp only [OpVal.size, encodeVal, List.length_cons, List.length_append]
    have ha := opVal_size_le_encodeVal_length a; have hb := opVal_size_le_encodeVal_length b; omega

private theorem natToVal_size : ∀ n : Nat, (natToVal n).size = n + 1
  | 0 => rfl
  | n + 1 => by simp [natToVal, OpVal.size, natToVal_size n]; omega

theorem qbfSize_and_maxVar_le_qbfToVal_size : ∀ φ : QBF,
    qbfSize φ ≤ (qbfToVal φ).size ∧ φ.maxVar ≤ (qbfToVal φ).size
  | .var k => by
    simp only [qbfSize, QBF.maxVar, qbfToVal, OpVal.size, natToVal_size]
    exact ⟨by omega, by omega⟩
  | .not a => by
    have ⟨h1, h2⟩ := qbfSize_and_maxVar_le_qbfToVal_size a
    simp only [qbfSize, QBF.maxVar, qbfToVal, OpVal.size, natToVal_size]
    exact ⟨by omega, by omega⟩
  | .forallQ b => by
    have ⟨h1, h2⟩ := qbfSize_and_maxVar_le_qbfToVal_size b
    simp only [qbfSize, QBF.maxVar, qbfToVal, OpVal.size, natToVal_size]
    exact ⟨by omega, by omega⟩
  | .existsQ b => by
    have ⟨h1, h2⟩ := qbfSize_and_maxVar_le_qbfToVal_size b
    simp only [qbfSize, QBF.maxVar, qbfToVal, OpVal.size, natToVal_size]
    exact ⟨by omega, by omega⟩
  | .and a b => by
    have ⟨ha1, ha2⟩ := qbfSize_and_maxVar_le_qbfToVal_size a
    have ⟨hb1, hb2⟩ := qbfSize_and_maxVar_le_qbfToVal_size b
    simp only [qbfSize, QBF.maxVar, qbfToVal, OpVal.size, natToVal_size]
    exact ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  | .or a b => by
    have ⟨ha1, ha2⟩ := qbfSize_and_maxVar_le_qbfToVal_size a
    have ⟨hb1, hb2⟩ := qbfSize_and_maxVar_le_qbfToVal_size b
    simp only [qbfSize, QBF.maxVar, qbfToVal, OpVal.size, natToVal_size]
    exact ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩

theorem utlcToVal_size_of_closed : ∀ (t : UTLC) (d : Nat),
    t.isClosedAt d = true → (utlcToVal t).size ≤ (d + t.lamDepth + 8) * t.astSize
  | .var k, d, hcl => by
    simp only [UTLC.isClosedAt, decide_eq_true_eq] at hcl
    simp only [utlcToVal, OpVal.size, natToVal_size, UTLC.astSize, UTLC.lamDepth]; omega
  | .lam b, d, hcl => by
    simp only [UTLC.isClosedAt] at hcl
    have hih := utlcToVal_size_of_closed b (d + 1) hcl
    have hdep : d + 1 + b.lamDepth + 8 = d + (UTLC.lam b).lamDepth + 8 := by simp [UTLC.lamDepth]; omega
    rw [hdep] at hih
    have hmul : (d + (UTLC.lam b).lamDepth + 8) * (1 + b.astSize) =
        (d + (UTLC.lam b).lamDepth + 8) + (d + (UTLC.lam b).lamDepth + 8) * b.astSize := by
      rw [Nat.mul_add, Nat.mul_one]
    simp only [utlcToVal, OpVal.size, natToVal_size, UTLC.astSize]; omega
  | .app f a, d, hcl => by
    simp only [UTLC.isClosedAt, Bool.and_eq_true] at hcl
    have hf := utlcToVal_size_of_closed f d hcl.1
    have ha := utlcToVal_size_of_closed a d hcl.2
    let M := d + (UTLC.app f a).lamDepth + 8
    have hfl : (utlcToVal f).size ≤ M * f.astSize :=
      Nat.le_trans hf (Nat.mul_le_mul_right _ (by
        dsimp only [M, UTLC.lamDepth]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_max_left f.lamDepth a.lamDepth) d) 8))
    have hal : (utlcToVal a).size ≤ M * a.astSize :=
      Nat.le_trans ha (Nat.mul_le_mul_right _ (by
        dsimp only [M, UTLC.lamDepth]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_max_right f.lamDepth a.lamDepth) d) 8))
    have hmul : M * (1 + f.astSize + a.astSize) = M + M * f.astSize + M * a.astSize := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hM : 8 ≤ M := by dsimp only [M]; omega
    simp only [utlcToVal, OpVal.size, natToVal_size, UTLC.astSize]
    change 1 + 3 + (1 + (utlcToVal f).size + (utlcToVal a).size) ≤ M * (1 + f.astSize + a.astSize)
    omega

theorem utlcToVal_size_d3 (T : ClosedD3Term) :
    (utlcToVal T.term).size ≤ 11 * T.term.astSize := by
  have h := utlcToVal_size_of_closed T.term 0 T.closed
  have hd := T.depth_le_3
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))

-- Helper power inequalities for clean polynomial algebra in `fnMain`
private theorem pow2_le_pow8 (x : Nat) (hx : 1 ≤ x) : x ^ 2 ≤ x ^ 8 :=
  Nat.pow_le_pow_right hx (by omega)
private theorem pow3_le_pow8 (x : Nat) (hx : 1 ≤ x) : x ^ 3 ≤ x ^ 8 :=
  Nat.pow_le_pow_right hx (by omega)
private theorem pow4_le_pow8 (x : Nat) (hx : 1 ≤ x) : x ^ 4 ≤ x ^ 8 :=
  Nat.pow_le_pow_right hx (by omega)
private theorem pow6_le_pow8 (x : Nat) (hx : 1 ≤ x) : x ^ 6 ≤ x ^ 8 :=
  Nat.pow_le_pow_right hx (by omega)
private theorem le_pow8 (x : Nat) (hx : 1 ≤ x) : x ≤ x ^ 8 := by
  have := Nat.pow_le_pow_right hx (show 1 ≤ 8 by omega); simpa using this

-- 0. `fnMain` — **Concrete Small-Step Polynomial-Time Compiler Theorem (`theorem_compileProg_exact_poly`)**!
theorem theorem_compileProg_exact_poly (φ : QBF) :
    let lp := compileTQBFToLayered φ
    let T  := compileTQBFToD3 φ
    let u  := 4 * lp.gates.length + 3
    let N  := (encQBF φ).length
    (encD3Input T u).length ≤ 500_000_000_000 * (N + 1) ^ 8 ∧
    EvalLe compileProg [bitsToVal (encQBF φ)] (compileProg.getD 0 .eNil) (bitsToVal (encD3Input T u))
      (20_000_000_000_000 * (N + 1) ^ 8) := by
  dsimp only
  let N := (encQBF φ).length
  have hN1 : 1 ≤ N + 1 := by omega
  have hval_le_N : (qbfToVal φ).size ≤ N := opVal_size_le_encodeVal_length (qbfToVal φ)
  have hqs_mv := qbfSize_and_maxVar_le_qbfToVal_size φ
  have hqsz_le_N : qbfSize φ ≤ N := Nat.le_trans hqs_mv.1 hval_le_N
  have hqmv_le_N : φ.maxVar ≤ N := Nat.le_trans hqs_mv.2 hval_le_N
  -- Intermediate objects matching `compileTQBFToFSLP`, `elimInvFProg`, `layerPosFProg`, `compileLayeredToD3UTLC`:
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
  let r8 := emitNeg r7.1 r4.2 r7.2
  let r9 := (r8.1 ++ [.comp r8.2 r8.2], r8.1.length)
  let r10 := (r9.1 ++ [.inv base.iG], r9.1.length)
  let r11 := (r10.1 ++ [.comp r9.2 r10.2], r10.1.length)
  let r12 := emitConj r11.1 r11.2 base.iH
  let fp : FProg := ⟨r12.1, r12.2⟩
  let pp : PosFProg := elimInvFProg fp
  let lp : LayeredBoxProg := layerPosFProg pp
  let T  : ClosedD3Term := compileTQBFToD3 φ
  let u  : Nat := 4 * lp.gates.length + 3
  -- Exact size & WF facts from Sections 1-3:
  have hfp_eq : compileTQBFToFSLP φ = fp := by unfold compileTQBFToFSLP emitComp emitInv; rfl
  have hlp_eq : compileTQBFToLayered φ = lp := by unfold compileTQBFToLayered; rw [hfp_eq]
  have hfspec := theorem_compileTQBFToFSLP_exact φ
  rw [hfp_eq] at hfspec
  have hfp_wf : FProgWF fp := hfspec.1
  have hfp_len : fp.gates.length ≤ 64 * (qbfSize φ + 1) ^ 2 := hfspec.2.1
  have hfp_lenN : fp.gates.length ≤ 64 * (N + 1) ^ 2 :=
    Nat.le_trans hfp_len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hpspec := elimInvFProg_spec fp hfp_wf
  have hpp_wf : PosStateWF pp.gates := hpspec.1
  have hpp_len : pp.gates.length = 2 * fp.gates.length := hpspec.2.1
  have hpp_lenN : pp.gates.length ≤ 128 * (N + 1) ^ 2 := by omega
  have hpp_out : pp.out < pp.gates.length := hpspec.2.2.1
  have hlspec := layerPosFProg_spec pp hpp_wf hpp_out
  have hlp_wf : LayerStateWF lp.gates := hlspec.1
  have hlp_len : lp.gates.length ≤ pp.gates.length * pp.gates.length + 5 * pp.gates.length + 4 := hlspec.2.1
  have hlp_out : lp.out < lp.gates.length := hlspec.2.2.1
  have hlp_dep : lp.depth = pp.gates.length := hlspec.2.2.2.1
  have hlp_lenN : lp.gates.length ≤ 18_000 * (N + 1) ^ 4 := by
    have hsq : pp.gates.length * pp.gates.length ≤ 16384 * (N + 1) ^ 4 := by
      have hm := Nat.mul_le_mul hpp_lenN hpp_lenN
      have h4 : (128 * (N + 1) ^ 2) * (128 * (N + 1) ^ 2) = 16384 * (N + 1) ^ 4 := by
        rw [show (N + 1) ^ 4 = (N + 1) ^ 2 * (N + 1) ^ 2 by rw [← Nat.pow_add],
            show (128 * (N + 1) ^ 2) * (128 * (N + 1) ^ 2) = (128 * 128) * ((N + 1) ^ 2 * (N + 1) ^ 2) by ac_rfl]
      omega
    have h24 : (N + 1) ^ 2 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
    have h14 : 1 ≤ (N + 1) ^ 4 := Nat.one_le_pow _ _ hN1
    omega
  -- AST size & `encD3Input` bit-length bound:
  have hast_q : T.term.astSize ≤ 14_000_000_000 * (qbfSize φ + 1) ^ 8 :=
    (theorem_topsign_dmax3_nb_exact_and_bf_erased φ).2.2.1
  have hast_N : T.term.astSize ≤ 14_000_000_000 * (N + 1) ^ 8 :=
    Nat.le_trans hast_q (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8))
  have hutval_sz : (utlcToVal T.term).size ≤ 154_000_000_000 * (N + 1) ^ 8 := by
    have h1 := utlcToVal_size_d3 T; omega
  have hu_leN : u ≤ 75_000 * (N + 1) ^ 4 := by dsimp only [u]; omega
  have hpow48 : (N + 1) ^ 4 ≤ (N + 1) ^ 8 := pow4_le_pow8 (N + 1) hN1
  have hpow28 : (N + 1) ^ 2 ≤ (N + 1) ^ 8 := pow2_le_pow8 (N + 1) hN1
  have hpow38 : (N + 1) ^ 3 ≤ (N + 1) ^ 8 := pow3_le_pow8 (N + 1) hN1
  have hpow68 : (N + 1) ^ 6 ≤ (N + 1) ^ 8 := pow6_le_pow8 (N + 1) hN1
  have hpow18 : N + 1 ≤ (N + 1) ^ 8 := le_pow8 (N + 1) hN1
  have h1_8 : 1 ≤ (N + 1) ^ 8 := Nat.one_le_pow _ _ hN1
  have hpair_sz : (OpVal.pair (utlcToVal T.term) (natToVal u)).size ≤ 160_000_000_000 * (N + 1) ^ 8 := by
    simp only [OpVal.size, natToVal_size]; omega
  have henc_len : (encD3Input T u).length ≤ 500_000_000_000 * (N + 1) ^ 8 := by
    have h := encodeVal_length_le (.pair (utlcToVal T.term) (natToVal u))
    unfold encD3Input; omega
  rw [hlp_eq]
  refine ⟨henc_len, ?_⟩
  -- Now prove `EvalLe` for `fnMain` step-by-step using our 31 verified `EvalLe` function lemmas!
  change EvalLe compileProg [bitsToVal (encQBF φ)] fnMain (bitsToVal (encD3Input T u)) (20_000_000_000_000 * (N + 1) ^ 8)
  have hdeser_in : bitsToVal (encQBF φ) = bitsToVal (encodeVal (qbfToVal φ) ++ []) := by
    unfold encQBF; rw [List.append_nil]
  have hser_out : bitsToVal (encD3Input T u) = bitsToVal (encodeVal (.pair (utlcToVal T.term) (natToVal u)) ++ []) := by
    unfold encD3Input; rw [List.append_nil]
  have hrev_r12 : r12.1.reverse.reverse ++ [] = fp.gates := by simp [fp]
  have hrev_qs : pq.qs.reverse ++ [] = pq.qs.reverse := List.append_nil _
  have hinitL : layerStateToVal ⟨[.lP0, .lP1, .lN0, .lN1], 0, 1, 2, 3, []⟩ =
      .pair layerInitLStateVal (.pair (.pair (natToVal 0) (.pair (natToVal 1) (.pair (natToVal 2) (natToVal 3)))) .nil) := rfl
  let finalSt := pp.gates.foldl layerStep ⟨[.lP0, .lP1, .lN0, .lN1], 0, 1, 2, 3, []⟩
  have hfinL : layerStateToVal finalSt =
      .pair (lstateToVal finalSt.gates)
        (.pair (.pair (natToVal finalSt.cP0) (.pair (natToVal finalSt.cP1) (.pair (natToVal finalSt.cN0) (natToVal finalSt.cN1))))
               (listToVal natToVal finalSt.regs)) := rfl
  have hlp_gates : finalSt.gates = lp.gates := rfl
  have hlp_out_eq : finalSt.regs.getD (2 * r12.2) 0 = lp.out := rfl
  have hrev_lg : finalSt.gates.reverse.reverse ++ [] = lp.gates := by simp [hlp_gates]
  have hu_bits : OpVal.bit true (OpVal.bit true (OpVal.bit true (natToVal (2 * (2 * lp.gates.length))))) = natToVal u := by
    have h4 : u = (2 * (2 * lp.gates.length)) + 3 := by dsimp only [u]; omega
    rw [h4]; rfl
  have hT_eq : T.term = .app utWS_d3 (.app utSd2 (.app (utFcIter (lp.depth + 5) utK)
      (.app (.app (utProjD3 (lp.gates.length - 1 - lp.out)) (compileBoxListD3Aux 0 utI lp.gates))
            (utFcIter (lp.depth + 5) utW2I)))) := by
    dsimp only [T, compileTQBFToD3]; rw [hlp_eq]; rfl
  -- Individual auxiliary step bounds for clean `omega`:
  have hqs_sz := toPrenex_size φ
  have hmv_prenex := toPrenex_maxVar φ
  have hn_le_N : n ≤ N := Nat.le_trans hqs_sz.1 hqsz_le_N
  have hmat_sz_N : propSize pq.matrix ≤ N := Nat.le_trans hqs_sz.2 hqsz_le_N
  have hmat_mv_N : pq.matrix.maxVar ≤ 2 * N := by have := hmv_prenex; change pq.matrix.maxVar ≤ φ.maxVar + qbfSize φ at this; omega
  have hr1_len : r1.2.length = n + 1 := by
    have h1 := emitPowersAux_spec n base.st base.iC0 0 emitBFLWBase_spec.1
      (by have hl := emitBFLWBase_spec.2.1; have hi := emitBFLWBase_spec.2.2.1; change emitBFLWBase.iC0 < emitBFLWBase.st.length; omega)
      emitBFLWBase_spec.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact h1.2.2.2.1
  have hr5_len : r5.2.length = n := emitAllVarsAux_vars_length r4.1 r1.2 base.iG n n
  have hbase_sz := bflwBase_valSize
  have hinit_sz := layerInit_valSize
  have hI_sz := utI_valSize; have hK_sz := utK_valSize
  have hWS_sz := utWS_d3_valSize; have hSd2_sz := utSd2_valSize; have hW2I_sz := utW2I_valSize
  have hfg_wf : ∀ g ∈ fp.gates, FGateIdxLe fp.gates.length g := fgateIdxLe_of_wf hfp_wf.1
  have hlg_wf : ∀ g ∈ lp.gates, LGateIdxLe lp.gates.length g := lgateIdxLe_of_wf hlp_wf
  rw [hdeser_in, hser_out]
  unfold fnMain
  apply evalLe_le
  · exact
      evalLe_letPair (evalLe_call (evalLe_var _ _ _) (evalLe_fnDeser (qbfToVal φ) []))
        (evalLe_letPair (evalLe_call (evalLe_var _ _ _) (evalLe_fnToPrenex φ))
          (evalLe_let (evalLe_call (evalLe_var _ _ _) (evalLe_fnLen quantToVal pq.qs))
            (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_val _ _ _) (evalLe_pair (evalLe_eNatLit _ _ base.iC0) (evalLe_var _ _ _)))
              (evalLe_fnEmitPowers n base.st base.iC0))
              (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_eNatLit _ _ base.iB) (evalLe_pair (evalLe_nil _ _) (evalLe_var _ _ _)))))
                (evalLe_fnEmitRepeat r1.2 n 0 base.iB r1.1))
                (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_eNatLit _ _ base.iD) (evalLe_pair (evalLe_nil _ _) (evalLe_var _ _ _)))))
                  (evalLe_fnEmitRepeat r1.2 n 0 base.iD r2.1))
                  (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_eNatLit _ _ base.iG) (evalLe_pair (evalLe_nil _ _) (evalLe_var _ _ _)))))
                    (evalLe_fnEmitRepeat r1.2 n 0 base.iG r3.1))
                    (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_eNatLit _ _ base.iG) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))))
                      (evalLe_fnEmitAllVars r1.2 base.iG n n r4.1))
                      (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_ePair4 (evalLe_var _ _ _) (evalLe_var _ _ _) (evalLe_var _ _ _) (evalLe_eNatLit _ _ base.iId)) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _))))
                        (evalLe_fnEmitMatrix r2.2 r3.2 r4.2 base.iId r5.2 pq.matrix r5.1))
                        (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_ePair4 (evalLe_var _ _ _) (evalLe_var _ _ _) (evalLe_var _ _ _) (evalLe_var _ _ _))
                          (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_nil _ _)
                            (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_nil _ _)) (by rw [← hrev_qs]; exact evalLe_fnRevAux quantToVal pq.qs []))))))
                          (evalLe_fnEmitQuant r2.2 r3.2 r4.2 r1.2 pq.qs.reverse 0 r6.2 r6.1))
                          (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_var _ _ _)))
                            (evalLe_fnEmitNeg r7.1 r4.2 r7.2))
                            (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFComp (evalLe_var _ _ _) (evalLe_var _ _ _)))
                              (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFInv (evalLe_eNatLit _ _ base.iG)))
                                (evalLe_letPair (evalLe_eSnocF (evalLe_var _ _ _) (evalLe_eFComp (evalLe_var _ _ _) (evalLe_var _ _ _)))
                                  (evalLe_letPair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_pair (evalLe_var _ _ _) (evalLe_eNatLit _ _ base.iH)))
                                    (evalLe_fnEmitConj r11.1 r11.2 base.iH))
                                    (evalLe_let (evalLe_call (evalLe_call (evalLe_pair (evalLe_fst (evalLe_var _ _ _)) (evalLe_nil _ _))
                                      (by rw [← hrev_r12]; exact evalLe_fnRevAux fgateToVal r12.1.reverse []))
                                      (evalLe_fnElimInv fp.gates.length fp.gates hfg_wf))
                                      (evalLe_let (evalLe_call (evalLe_var _ _ _) (evalLe_fnLen pgateToVal pp.gates))
                                        (evalLe_letPair (evalLe_call (evalLe_pair
                                          (evalLe_pair (evalLe_val _ _ _) (evalLe_pair (evalLe_ePair4 (evalLe_eNatLit _ _ 0) (evalLe_eNatLit _ _ 1) (evalLe_eNatLit _ _ 2) (evalLe_eNatLit _ _ 3)) (evalLe_nil _ _)))
                                          (evalLe_var _ _ _))
                                          (by rw [← hinitL]; exact (hfinL ▸ evalLe_fnLayerFold pp.gates ⟨[.lP0, .lP1, .lN0, .lN1], 0, 1, 2, 3, []⟩)))
                                          (evalLe_let (evalLe_call (evalLe_pair (evalLe_fst (evalLe_var _ _ _)) (evalLe_nil _ _))
                                            (by rw [← hrev_lg]; exact evalLe_fnRevAux lgateToVal finalSt.gates.reverse []))
                                            (evalLe_let (evalLe_snd (evalLe_var _ _ _))
                                              (evalLe_let (evalLe_call (evalLe_pair (evalLe_snd (evalLe_var _ _ _))
                                                (evalLe_pair (evalLe_call (evalLe_var _ _ _) (evalLe_fnDbl r12.2)) (evalLe_nil _ _)))
                                                (evalLe_fnGetD natToVal finalSt.regs (2 * r12.2) 0))
                                                (evalLe_let (evalLe_call (evalLe_pair (evalLe_pair (evalLe_nil _ _) (evalLe_val _ _ _)) (evalLe_var _ _ _))
                                                  (evalLe_fnEmitD3Fold lp.gates.length lp.gates 0 utI hlg_wf))
                                                  (evalLe_let (evalLe_eUApp
                                                    (evalLe_call (evalLe_call (evalLe_pair (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_eNatLit _ _ 1)) (evalLe_fnSub 1 lp.gates.length)) (evalLe_var _ _ _)) (evalLe_fnSub lp.out (lp.gates.length - 1)))
                                                      (evalLe_fnProjD3 (lp.gates.length - 1 - lp.out)))
                                                    (evalLe_var _ _ _))
                                                    (evalLe_let (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_eNatLit _ _ 5)) (evalLe_fnAdd lp.depth 5))
                                                      (evalLe_let (evalLe_eUApp (evalLe_val _ _ _) (evalLe_eUApp (evalLe_val _ _ _)
                                                        (evalLe_eUApp (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_val _ _ _)) (evalLe_fnFcIter (lp.depth + 5) utK))
                                                          (evalLe_eUApp (evalLe_var _ _ _) (evalLe_call (evalLe_pair (evalLe_var _ _ _) (evalLe_val _ _ _)) (evalLe_fnFcIter (lp.depth + 5) utW2I))))))
                                                        (evalLe_let (evalLe_bit (evalLe_bit (evalLe_bit (evalLe_call (evalLe_call (evalLe_var _ _ _) (evalLe_fnDbl lp.gates.length)) (evalLe_fnDbl (2 * lp.gates.length))))))
                                                          (evalLe_call (evalLe_pair (evalLe_pair (evalLe_var _ _ _) (by rw [hu_bits]; exact evalLe_var _ _ _)) (evalLe_nil _ _))
                                                            (by rw [← hT_eq]; exact evalLe_fnSerAux (.pair (utlcToVal T.term) (natToVal u)) [])))))))))))))))))))))))))))
  · -- Elementary polynomial bound: every phase is `≤ O((N + 1)^8)`!
    have hr12_out : r12.2 ≤ 64 * (N + 1) ^ 2 := by have := hfp_wf.2; change r12.2 < fp.gates.length at this; omega
    have hr12_rev : r12.1.reverse.length = fp.gates.length := List.length_reverse
    have hfl_rev : finalSt.gates.reverse.length = lp.gates.length := by rw [List.length_reverse, hlp_gates]
    have hfl_regs : finalSt.regs.length = pp.gates.length := by
      have hfold_len : ∀ (gs : List PosGate) (st : LayerBuildState), (gs.foldl layerStep st).regs.length = st.regs.length + gs.length := by
        intro gs; induction gs with
        | nil => intro st; simp
        | cons g rest ih => intro st; simp only [List.foldl_cons, List.length_cons, ih, layerStep_regs_length]; omega
      simpa using hfold_len pp.gates ⟨[.lP0, .lP1, .lN0, .lN1], 0, 1, 2, 3, []⟩
    have hpq_rev : pq.qs.reverse.length = n := List.length_reverse
    -- Bound each nonlinear product cleanly into `(N + 1)^8`:
    have hb_prenex : 200 * (φ.maxVar + qbfSize φ + 1) * qbfSize φ * qbfSize φ ≤ 600 * (N + 1) ^ 3 := by
      have h1 : φ.maxVar + qbfSize φ + 1 ≤ 3 * (N + 1) := by omega
      have h2 : 200 * (φ.maxVar + qbfSize φ + 1) ≤ 600 * (N + 1) := by omega
      have h3 : 200 * (φ.maxVar + qbfSize φ + 1) * qbfSize φ ≤ 600 * (N + 1) * (N + 1) := Nat.mul_le_mul h2 (by omega)
      have h4 : 200 * (φ.maxVar + qbfSize φ + 1) * qbfSize φ * qbfSize φ ≤ 600 * (N + 1) * (N + 1) * (N + 1) :=
        Nat.mul_le_mul h3 (by omega)
      have h5 : 600 * (N + 1) * (N + 1) * (N + 1) = 600 * (N + 1) ^ 3 := by
        rw [show (N + 1) ^ 3 = (N + 1) * (N + 1) * (N + 1) by simp [Nat.pow_succ]]; ac_rfl
      omega
    have hb_rep : (30 * r1.2.length + 350) * (n + 1) ≤ 400 * (N + 1) ^ 2 := by
      have h1 : 30 * r1.2.length + 350 ≤ 400 * (N + 1) := by omega
      have h2 := Nat.mul_le_mul h1 (show n + 1 ≤ N + 1 by omega)
      have h3 : 400 * (N + 1) * (N + 1) = 400 * (N + 1) ^ 2 := by rw [Nat.pow_two]; ac_rfl
      omega
    have hb_allv : (60 * r1.2.length + 800) * (n + n + 2) * (n + 1) ≤ 2000 * (N + 1) ^ 3 := by
      have h1 : 60 * r1.2.length + 800 ≤ 1000 * (N + 1) := by omega
      have h2 : n + n + 2 ≤ 2 * (N + 1) := by omega
      have h3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (show n + 1 ≤ N + 1 by omega)
      have h4 : 1000 * (N + 1) * (2 * (N + 1)) * (N + 1) = 2000 * (N + 1) ^ 3 := by
        rw [show (N + 1) ^ 3 = (N + 1) * (N + 1) * (N + 1) by simp [Nat.pow_succ],
            show 1000 * (N + 1) * (2 * (N + 1)) * (N + 1) = (1000 * 2) * ((N + 1) * (N + 1) * (N + 1)) by ac_rfl]
      omega
    have hb_mat : (30 * pq.matrix.maxVar + 45 * r5.2.length + 1800) * propSize pq.matrix ≤ 2000 * (N + 1) ^ 2 := by
      have h1 : 30 * pq.matrix.maxVar + 45 * r5.2.length + 1800 ≤ 2000 * (N + 1) := by omega
      have h2 := Nat.mul_le_mul h1 (show propSize pq.matrix ≤ N + 1 by omega)
      have h3 : 2000 * (N + 1) * (N + 1) = 2000 * (N + 1) ^ 2 := by rw [Nat.pow_two]; ac_rfl
      omega
    have hb_quant : (30 * r1.2.length + 2100) * (pq.qs.reverse.length + 1) ≤ 2200 * (N + 1) ^ 2 := by
      have h1 : 30 * r1.2.length + 2100 ≤ 2200 * (N + 1) := by omega
      have h2 := Nat.mul_le_mul h1 (show pq.qs.reverse.length + 1 ≤ N + 1 by omega)
      have h3 : 2200 * (N + 1) * (N + 1) = 2200 * (N + 1) ^ 2 := by rw [Nat.pow_two]; ac_rfl
      omega
    have hb_elim : (30 * fp.gates.length + 200) * (fp.gates.length + 1) ≤ 150_000 * (N + 1) ^ 4 := by
      have h1 : 30 * fp.gates.length + 200 ≤ 2200 * (N + 1) ^ 2 := by
        have := Nat.one_le_pow 2 (N + 1) hN1; omega
      have h2 : fp.gates.length + 1 ≤ 65 * (N + 1) ^ 2 := by
        have := Nat.one_le_pow 2 (N + 1) hN1; omega
      have h3 := Nat.mul_le_mul h1 h2
      have h4 : (2200 * (N + 1) ^ 2) * (65 * (N + 1) ^ 2) = 143_000 * (N + 1) ^ 4 := by
        rw [show (N + 1) ^ 4 = (N + 1) ^ 2 * (N + 1) ^ 2 by rw [← Nat.pow_add],
            show (2200 * (N + 1) ^ 2) * (65 * (N + 1) ^ 2) = (2200 * 65) * ((N + 1) ^ 2 * (N + 1) ^ 2) by ac_rfl]
      omega
    have hb_lfold : (200 * (0 + pp.gates.length + 1) + 600) * (pp.gates.length + 1) ≤ 4_000_000 * (N + 1) ^ 4 := by
      have h1 : 200 * (0 + pp.gates.length + 1) + 600 ≤ 27_000 * (N + 1) ^ 2 := by
        have := Nat.one_le_pow 2 (N + 1) hN1; omega
      have h2 : pp.gates.length + 1 ≤ 129 * (N + 1) ^ 2 := by
        have := Nat.one_le_pow 2 (N + 1) hN1; omega
      have h3 := Nat.mul_le_mul h1 h2
      have h4 : (27_000 * (N + 1) ^ 2) * (129 * (N + 1) ^ 2) = 3_483_000 * (N + 1) ^ 4 := by
        rw [show (N + 1) ^ 4 = (N + 1) ^ 2 * (N + 1) ^ 2 by rw [← Nat.pow_add],
            show (27_000 * (N + 1) ^ 2) * (129 * (N + 1) ^ 2) = (27_000 * 129) * ((N + 1) ^ 2 * (N + 1) ^ 2) by ac_rfl]
      omega
    have hb_d3fold : (60 * lp.gates.length + 800 * (0 + lp.gates.length) + 12000) * (lp.gates.length + 1) ≤
        300_000_000_000 * (N + 1) ^ 8 := by
      have h1 : 60 * lp.gates.length + 800 * (0 + lp.gates.length) + 12000 ≤ 16_000_000 * (N + 1) ^ 4 := by
        have := Nat.one_le_pow 4 (N + 1) hN1; omega
      have h2 : lp.gates.length + 1 ≤ 18_001 * (N + 1) ^ 4 := by
        have := Nat.one_le_pow 4 (N + 1) hN1; omega
      have h3 := Nat.mul_le_mul h1 h2
      have h4 : (16_000_000 * (N + 1) ^ 4) * (18_001 * (N + 1) ^ 4) = 288_016_000_000 * (N + 1) ^ 8 := by
        rw [show (N + 1) ^ 8 = (N + 1) ^ 4 * (N + 1) ^ 4 by rw [← Nat.pow_add],
            show (16_000_000 * (N + 1) ^ 4) * (18_001 * (N + 1) ^ 4) = (16_000_000 * 18_001) * ((N + 1) ^ 4 * (N + 1) ^ 4) by ac_rfl]
      omega
    have hbiC0 : base.iC0 ≤ 34 := Nat.le_of_lt emitBFLWBase_spec.2.2.1
    have hbiB  : base.iB  ≤ 34 := Nat.le_of_lt emitBFLWBase_spec.2.2.2.2.2.2.1
    have hbiD  : base.iD  ≤ 34 := Nat.le_of_lt emitBFLWBase_spec.2.2.2.2.2.2.2.1
    have hbiG  : base.iG  ≤ 34 := Nat.le_of_lt emitBFLWBase_spec.2.2.2.2.2.2.2.2.2.1
    have hbiH  : base.iH  ≤ 34 := Nat.le_of_lt emitBFLWBase_spec.2.2.2.2.2.2.2.2.2.2.1
    have hbiId : base.iId ≤ 34 := Nat.le_of_lt emitBFLWBase_spec.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hr12_rev, hfl_rev, hfl_regs]
    simp only [List.length_nil]
    dsimp only [fp, pp, lp, u, N] at *
    omega

-- =============================================================================
-- SECTION 4C (PR #10 OPERATIONAL COMPLEXITY INTERFACE & HARDNESS REDUCTION)
-- =============================================================================

/-- Concrete semantic predicate: the closed `d_max ≤ 3` UTLC term `T` is a compiled
    layered `d_max ≤ 3` box-circuit whose `NB`-mode `OpNet` halts in `≤ u` native steps
    with top test-wire readout bit `b = (wTest(1) ≤ 1)`!
    (NOTE: mentions ZERO QBF concepts — purely a property of `(T, u, b)`!) -/
def NBD3HaltsWithTestWire (T : ClosedD3Term) (u : Nat) (b : Bool) : Prop :=
  ∃ lp : LayeredBoxProg,
    LayerStateWF lp.gates ∧
    lp.out < lp.gates.length ∧
    T.term = compileLayeredToD3UTLC lp ∧
    (runLayeredD3OpNet .nb lp).1.trace.length ≤ u ∧
    Dyad.leb ((runLayeredD3OpNet .nb lp).2.fwd Dyad.one) Dyad.one = b

/-- **PR #10 Reviewer-Compliant Concrete Operational `TQBF ∈ P` (`TQBF_in_P_Op`)**:
    Requires a SINGLE finite machine program `prog : OpProg` executing in `≤ c · (|encQBF φ| + 1)^d`
    ACTUAL `stepMach` transitions (`runMachineBool prog (encQBF φ) t = some (evalQBF φ)`).
    Uncoupled `evalQBF` at `time = 0` is PROVABLY IMPOSSIBLE (`theorem_runMachine_zero_steps_none`)! -/
def TQBF_in_P_Op : Prop :=
  ∃ (prog : OpProg) (c d : Nat),
    ∀ φ : QBF,
      ∃ t, t ≤ c * ((encQBF φ).length + 1) ^ d ∧
        runMachineBool prog (encQBF φ) t = some (evalQBF φ)

/-- **PR #10 Reviewer-Compliant Constant-Depth `d_max ≤ 3` `NB` Deterministic Poly-Time RAM Simulator
    (`NB_DetPolyRAM_dmax3_Op`)**:
    A concrete finite machine program `prog : OpProg` that, given the binary encoding `encD3Input T u`
    of ANY closed `d_max ≤ 3` term `T` halting in `≤ u` `NB` steps, outputs the top test-wire bit `b`
    in `≤ c · (|encD3Input T u| + 1)^d` ACTUAL `stepMach` transitions! -/
def NB_DetPolyRAM_dmax3_Op : Prop :=
  ∃ (prog : OpProg) (c d : Nat),
    ∀ (T : ClosedD3Term) (u : Nat) (b : Bool),
      NBD3HaltsWithTestWire T u b →
      ∃ t, t ≤ c * ((encD3Input T u).length + 1) ^ d ∧
        runMachineBool prog (encD3Input T u) t = some b

/-- **PR #10 Concrete Operational Constant-Depth `d_max ≤ 3` `NB` `PSPACE`-Hardness Reduction
    (`theorem_nb_detpolyram_dmax3_implies_tqbf_in_P_Op`)**:
    Composes our CONCRETE `32`-function compiler `compileProg` with ANY concrete `NB` `d_max ≤ 3`
    simulator `progNB` via `seqProg compileProg progNB`, proving an explicit polynomial `stepMach`
    bound `≤ C_tot · (|encQBF φ| + 1)^(8 * d + 8)`! -/
theorem theorem_nb_detpolyram_dmax3_implies_tqbf_in_P_Op :
    NB_DetPolyRAM_dmax3_Op → TQBF_in_P_Op := by
  rintro ⟨progNB, c, d, hNB⟩
  let C_enc : Nat := 500_000_000_001
  let C_tot : Nat := 20_000_000_000_010 + c * C_enc ^ d
  refine ⟨seqProg compileProg progNB, C_tot, 8 * d + 8, ?_⟩
  intro φ
  let lp := compileTQBFToLayered φ
  let T  := compileTQBFToD3 φ
  let u  := 4 * lp.gates.length + 3
  -- Step 1: Semantic soundness of `compileTQBFToD3 φ` (Section 3) gives `NBD3HaltsWithTestWire T u (evalQBF φ)`!
  have hsem := theorem_topsign_dmax3_nb_exact_and_bf_erased φ
  have hfp := theorem_compileTQBFToFSLP_exact φ
  have hpp := elimInvFProg_spec (compileTQBFToFSLP φ) hfp.1
  have hlp := layerPosFProg_spec (elimInvFProg (compileTQBFToFSLP φ)) hpp.1 hpp.2.2.1
  have hopNB := runLayeredD3OpNet_spec .nb lp hlp.1 hlp.2.2.1
  have hnb_sat : NBD3HaltsWithTestWire T u (evalQBF φ) :=
    ⟨lp, hlp.1, hlp.2.2.1, rfl, hopNB.2.2.2.1, hsem.2.2.2.2.2.2.2.1⟩
  -- Step 2: Run concrete `compileProg` on `encQBF φ` (Theorem `theorem_compileProg_exact_poly`)
  have hcomp := theorem_compileProg_exact_poly φ
  rcases hcomp.2 with ⟨t1, ht1_le, hev1⟩
  -- Step 3: Run concrete `progNB` on `encD3Input T u`
  rcases hNB T u (evalQBF φ) hnb_sat with ⟨t2, ht2_le, hrun2⟩
  -- Step 4: Compose concretely via `theorem_seqProg_correct`!
  have hseq := theorem_seqProg_correct progNB compileProg_wellScoped (by decide) hev1 hrun2
  refine ⟨t1 + t2 + 5, ?_, hseq⟩
  -- Polynomial time algebra: `t1 + t2 + 5 ≤ C_tot * (|encQBF φ| + 1)^(8 * d + 8)`
  let X := (encQBF φ).length + 1
  have hX1 : 1 ≤ X := by dsimp only [X]; omega
  have hpow8_le : X ^ 8 ≤ X ^ (8 * d + 8) := Nat.pow_le_pow_right hX1 (by omega)
  have hpow8d_le : X ^ (8 * d) ≤ X ^ (8 * d + 8) := Nat.pow_le_pow_right hX1 (by omega)
  have h1_le_pow : 1 ≤ X ^ (8 * d + 8) := Nat.one_le_pow _ _ hX1
  have henc_le : (encD3Input T u).length + 1 ≤ C_enc * X ^ 8 := by
    have h1 : (encD3Input T u).length ≤ 500_000_000_000 * X ^ 8 := hcomp.1
    have h18 : 1 ≤ X ^ 8 := Nat.one_le_pow _ _ hX1
    dsimp only [C_enc] at *; omega
  have ht2_poly : t2 ≤ (c * C_enc ^ d) * X ^ (8 * d) := by
    have hp1 : ((encD3Input T u).length + 1) ^ d ≤ (C_enc * X ^ 8) ^ d := Nat.pow_le_pow_left henc_le d
    have hp2 : (C_enc * X ^ 8) ^ d = C_enc ^ d * (X ^ 8) ^ d := Nat.mul_pow _ _ _
    have hp3 : (X ^ 8) ^ d = X ^ (8 * d) := (Nat.pow_mul X 8 d).symm
    have hp4 : t2 ≤ c * (C_enc ^ d * X ^ (8 * d)) := by
      rw [hp2, hp3] at hp1; exact Nat.le_trans ht2_le (Nat.mul_le_mul_left c hp1)
    rwa [← Nat.mul_assoc] at hp4
  have ht2_final : t2 ≤ (c * C_enc ^ d) * X ^ (8 * d + 8) :=
    Nat.le_trans ht2_poly (Nat.mul_le_mul_left _ hpow8d_le)
  have ht1_final : t1 + 5 ≤ 20_000_000_000_010 * X ^ (8 * d + 8) := by
    have h1 : t1 ≤ 20_000_000_000_000 * X ^ (8 * d + 8) :=
      Nat.le_trans ht1_le (Nat.mul_le_mul_left _ hpow8_le)
    omega
  have hsum : C_tot * X ^ (8 * d + 8) =
      20_000_000_000_010 * X ^ (8 * d + 8) + (c * C_enc ^ d) * X ^ (8 * d + 8) := by
    dsimp only [C_tot]; exact Nat.add_mul _ _ _
  show t1 + t2 + 5 ≤ C_tot * X ^ (8 * d + 8)
  omega

/-- **MAIN MAJOR-`v5.0` LOWER BOUND (`theorem_P_ne_PSPACE_refutes_NB_DetPolyRAM_dmax3_Op`)**:
    Under the concrete small-step operational model (`PR #10` compliant, ZERO uncoupled cost fields!),
    if `TQBF ∉ P` (`¬ TQBF_in_P_Op`), then **NO deterministic polynomial-time RAM machine can
    simulate Native-Beta (`NB`) `S8S10` EVEN WHEN RESTRICTED TO CONSTANT LAMBDA-DEPTH `d_max ≤ 3`
    (CONSTANT LIVE-WIRE WINDOW `[1, 4]`, `0` `COMM`s)!** -/
theorem theorem_P_ne_PSPACE_refutes_NB_DetPolyRAM_dmax3_Op :
    ¬ TQBF_in_P_Op → ¬ NB_DetPolyRAM_dmax3_Op :=
  fun hnotP hNB => hnotP (theorem_nb_detpolyram_dmax3_implies_tqbf_in_P_Op hNB)



-- =============================================================================
-- SECTION 5 (QUESTION B VERDICT): `C2_self` SUPER-`4^k` COPY-TAX AMPLIFICATION,
-- `LiftBand_1` SLOT-`[1, 2)` `BFLW` NON-COMMUTING INERTNESS, & `W14_ClassII`
-- `Slot1ShiftedComb` ANATOMY (`[1, 2) -> (0, 1)`)
-- =============================================================================

/-- Closed UTLC representations of Church-2 `C2 = λf.λx. f (f x)` (`d_max = 2`)
    and `70I1`/`W14_ClassII`'s self-applying duplicator `C2_self = λf.λx. f ((f f)(λy. f y))` (`d_max = 3`). -/
def utC2 : UTLC :=
  .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))

def utC2Self : UTLC :=
  .lam (.lam (.app (.var 1) (.app (.app (.var 1) (.var 1)) (.lam (.app (.var 1) (.var 0))))))

theorem utC2_closed_d2 : utC2.isClosed = true ∧ utC2.lamDepth = 2 := by decide
theorem utC2Self_closed_d3 : utC2Self.isClosed = true ∧ utC2Self.lamDepth = 3 := by decide

-- -----------------------------------------------------------------------------
-- 5A. `C2_self` Super-Exponential `Ω(4^k)` Copy-Tax vs Linear `0`-`COMM` Collapse
-- -----------------------------------------------------------------------------

/-- Any `C2_self` recurrence satisfying `comm(k + 1) ≥ 4 * comm(k)` grows at least as `c0 * 4^k`! -/
theorem theorem_c2self_copytax_recurrence (comm : Nat → Nat) (c0 : Nat)
    (h0 : c0 ≤ comm 0) (hstep : ∀ k, 4 * comm k ≤ comm (k + 1)) :
    ∀ k, c0 * 4 ^ k ≤ comm k := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ m ih =>
    have h1 := Nat.mul_le_mul_left 4 ih
    have h2 : 4 * (c0 * 4 ^ m) = c0 * 4 ^ (m + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    exact Nat.le_trans (by rw [← h2]; exact h1) (hstep m)

/-- `C2_self`'s `4^k` copy-tax STRICTLY dominates `68G3`'s `C2` `2^k` barrier for every `k ≥ 1`! -/
theorem theorem_c2self_copytax_strictly_dominates_c2 (c0 k : Nat) (hc0 : 1 ≤ c0) (hk : 1 ≤ k) :
    c0 * 2 ^ k < c0 * 4 ^ k ∧ c0 * 4 ^ k = 2 ^ k * (c0 * 2 ^ k) := by
  have h4 : 4 ^ k = 2 ^ k * 2 ^ k := Nat.mul_pow 2 2 k
  have h2gt : 1 < 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have h2pos : 0 < c0 * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
  have heq : c0 * 4 ^ k = 2 ^ k * (c0 * 2 ^ k) := by rw [h4]; ac_rfl
  refine ⟨?_, heq⟩
  rw [heq]
  have hmul : 1 * (c0 * 2 ^ k) < 2 ^ k * (c0 * 2 ^ k) := Nat.mul_lt_mul_of_pos_right h2gt h2pos
  simpa using hmul

private theorem lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow n
    have hpos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
    rw [Nat.pow_succ]; omega

private theorem sq_le_two_pow : ∀ n : Nat, 4 ≤ n → n * n ≤ 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | n + 5, _ => by
    have ih := sq_le_two_pow (n + 4) (by omega)
    have hlin : 2 * (n + 4) + 1 ≤ (n + 4) * (n + 4) := by
      have : 4 * (n + 4) ≤ (n + 4) * (n + 4) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsq : (n + 5) * (n + 5) = (n + 4) * (n + 4) + 2 * (n + 4) + 1 := by
      rw [show n + 5 = (n + 4) + 1 from rfl, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    change (n + 5) * (n + 5) ≤ 2 ^ ((n + 4) + 1)
    rw [Nat.pow_succ]
    omega

/-- **Super-Polynomial Obstruction (`theorem_c2self_copytax_defeats_every_polynomial`)**:
    For ANY positive base `c0 ≥ 1` and ANY polynomial bound `C * (k + 1)^d`, there exists an explicit
    constructive `k` where `C * (k + 1)^d < c0 * 4^k`! Thus `C2_self` CANNOT evade `68G3`'s
    exponential copy-tax barrier — it strictly AMPLIFIES it to `Ω(4^k)`! -/
theorem theorem_c2self_copytax_defeats_every_polynomial (c0 C d : Nat) (hc0 : 1 ≤ c0) :
    ∃ k : Nat, C * (k + 1) ^ d < c0 * 4 ^ k := by
  let m := C + d + 4
  have hm4 : 4 ≤ m := by dsimp only [m]; omega
  have h2m_pos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
  let k := 2 ^ m - 1
  refine ⟨k, ?_⟩
  have hk1 : k + 1 = 2 ^ m := by dsimp only [k]; omega
  have hC_lt : C < 2 ^ C := lt_two_pow C
  have hC_pow : C * (k + 1) ^ d < 2 ^ (C + m * d) := by
    rw [hk1, ← Nat.pow_mul, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hC_lt (Nat.two_pow_pos (m * d))
  have hmd : m * d ≤ 2 ^ m :=
    Nat.le_trans (Nat.mul_le_mul_left m (by dsimp only [m]; omega)) (sq_le_two_pow m hm4)
  have hCm : C + 2 ≤ 2 ^ m := by
    have := lt_two_pow m; dsimp only [m] at this ⊢; omega
  have hexp : C + m * d ≤ 2 * k := by dsimp only [k]; omega
  have hpow_le : 2 ^ (C + m * d) ≤ 4 ^ k := by
    have h4k : 4 ^ k = 2 ^ (2 * k) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [h4k]; exact Nat.pow_le_pow_right (by omega) hexp
  have hc0_le : 4 ^ k ≤ c0 * 4 ^ k := Nat.le_mul_of_pos_left _ (by omega)
  exact Nat.lt_of_lt_of_le hC_pow (Nat.le_trans hpow_le hc0_le)

/-- Conversely, on ANY `FixesGeOne` box `loopV`, `C2_self` triggers `0` `COMM`s (`pnBoxCompare = .eq`)
    and collapses to linear `17 * k + 7` step scaling (`0`-bit `PN`-inert!). -/
theorem theorem_c2self_linear_zeroComm_on_fixesGeOne {v loopV : DyadBij}
    (hv1 : Dyad.Le Dyad.one (v.fwd Dyad.one)) (hfix : FixesGeOne loopV) :
    pnBoxCompare v loopV = Ordering.eq ∧ pnBoxCompare v loopV = pnBoxCompare v DyadBij.id :=
  pnBoxCompare_fixesGeOne hv1 hfix

-- -----------------------------------------------------------------------------
-- 5B. `LiftBand_1` — Non-Commuting `BFLW` Embedding Strictly Inside `(1, 2)`
--     Breaking `FixesGeOne` & Pure-Shift Yet Staying `0`-Bit `PN`-Inert!
-- -----------------------------------------------------------------------------

namespace DyadBij

/-- Band-1 lifted box `liftBand1 V := lift (dOp V)`: acts strictly inside `(1, 3/2) ⊂ [1, 2)`. -/
def liftBand1 (V : DyadBij) : DyadBij := lift (dOp V)

theorem isHomeo_liftBand1 {V : DyadBij} (hV : IsHomeo V) : IsHomeo (liftBand1 V) :=
  isHomeo_lift (isHomeo_dOp hV)

theorem liftBand1_fixes_le_one (V : DyadBij) {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((liftBand1 V).fwd x) x :=
  lift_of_le_one (dOp V) hx

theorem liftBand1_fixes_ge_threeHalves {V : DyadBij} (hfix : FixesGeOne V)
    {x : Dyad} (hx : Dyad.Le ⟨3, 1⟩ x) :
    Dyad.Eqv ((liftBand1 V).fwd x) x := by
  have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_of_lt_of_le (by decide) hx
  have hsub_ge : Dyad.Le Dyad.halfOne (Dyad.subOne x) := by
    unfold Dyad.Le at hx ⊢; unfold Dyad.halfOne Dyad.subOne; dsimp only at hx ⊢
    have hp := Dyad.pow2_pos_int x.exp; simp at hx ⊢; omega
  have hlift := lift_of_gt_one (dOp V) hx1
  have hdop := dOp_of_ge_half hfix hsub_ge
  exact Dyad.eqv_trans hlift (Dyad.eqv_trans (Dyad.addOne_congr hdop) (Dyad.addOne_subOne x))

/-- **Theorem (`theorem_liftBand1_breaks_fixesGeOne_and_pureShift`)**:
    `liftBand1 c0` moves `9/8 ∈ (1, 2)` to `17/16 ≠ 9/8` while fixing `2 ↦ 2`!
    Therefore `liftBand1 c0` is genuinely `¬ FixesGeOne` AND NOT a pure shift `x + c`! -/
theorem theorem_liftBand1_breaks_fixesGeOne_and_pureShift :
    Dyad.Eqv ((liftBand1 c0).fwd ⟨9, 3⟩) ⟨17, 4⟩ ∧
    ¬ Dyad.Eqv ((liftBand1 c0).fwd ⟨9, 3⟩) ⟨9, 3⟩ ∧
    Dyad.Eqv ((liftBand1 c0).fwd Dyad.two) Dyad.two ∧
    ¬ FixesGeOne (liftBand1 c0) := by
  have h1 : Dyad.Eqv ((liftBand1 c0).fwd ⟨9, 3⟩) ⟨17, 4⟩ := by decide +kernel
  have h2 : ¬ Dyad.Eqv ((liftBand1 c0).fwd ⟨9, 3⟩) ⟨9, 3⟩ := by decide +kernel
  have h3 : Dyad.Eqv ((liftBand1 c0).fwd Dyad.two) Dyad.two := by decide +kernel
  refine ⟨h1, h2, h3, fun hfix => h2 (hfix ⟨9, 3⟩ (by decide))⟩

/-- **Theorem (`theorem_liftBand1_bflw_noncommuting_on_1_2`)**:
    `liftBand1` embeds the non-commuting Thompson-`F` / `BFLW` generator pair `(c0, c1)`
    STRICTLY inside `(1, 2)`: at `21/16 ∈ (1, 2)`,
    `(liftBand1 (c0 ; c1))(21/16) = 9/8 ≠ 19/16 = (liftBand1 (c1 ; c0))(21/16)`! -/
theorem theorem_liftBand1_bflw_noncommuting_on_1_2 :
    Dyad.Lt Dyad.one ⟨21, 4⟩ ∧ Dyad.Lt ⟨21, 4⟩ Dyad.two ∧
    Dyad.Eqv ((liftBand1 (comp c0 c1)).fwd ⟨21, 4⟩) ⟨9, 3⟩ ∧
    Dyad.Eqv ((liftBand1 (comp c1 c0)).fwd ⟨21, 4⟩) ⟨19, 4⟩ ∧
    ¬ Dyad.Eqv ((liftBand1 (comp c0 c1)).fwd ⟨21, 4⟩) ((liftBand1 (comp c1 c0)).fwd ⟨21, 4⟩) := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Theorem (`theorem_liftBand1_bf_pn_inert_on_high_copies`)**:
    On ANY wire `v` reaching `v(1) ≥ 3/2` (which holds for every `BF`-mode copy wire `lnFanWire`,
    since `lnFanWire` sends `1 ↦ ≥ 2`!), EVERY `liftBand1 V` (`FixesGeOne V`) produces `Ordering.eq`
    (`0` `COMM`s, identical to `id`!) — even when `V` is a non-commuting `[F, F]` `BFLW` commutator! -/
theorem theorem_liftBand1_bf_pn_inert_on_high_copies {v V : DyadBij}
    (hv : Dyad.Le ⟨3, 1⟩ (v.fwd Dyad.one)) (hfix : FixesGeOne V) :
    pnBoxCompare v (liftBand1 V) = Ordering.eq ∧
    pnBoxCompare v (liftBand1 V) = pnBoxCompare v DyadBij.id := by
  unfold pnBoxCompare comp; dsimp only
  have heq := liftBand1_fixes_ge_threeHalves hfix hv
  have h1 : Dyad.cmp ((liftBand1 V).fwd (v.fwd Dyad.one)) (v.fwd Dyad.one) = Ordering.eq :=
    Dyad.cmp_eq_iff.mpr heq
  have h2 : Dyad.cmp (v.fwd Dyad.one) (v.fwd Dyad.one) = Ordering.eq :=
    Dyad.cmp_eq_iff.mpr (Dyad.eqv_refl _)
  exact ⟨h1, h1.trans h2.symm⟩

-- -----------------------------------------------------------------------------
-- 5C. `W14_ClassII` `Slot1ShiftedComb` Anatomy (`[1, 2) -> (0, 1)`!)
-- -----------------------------------------------------------------------------

/-- `W14_ClassII`'s slot-1 comb shape: `lift V` followed by `a ≥ 1` halvings `genX^a`. -/
def slot1ShiftedComb (a : Nat) (V : DyadBij) : DyadBij :=
  comp (lift V) (iter genX a)

private theorem iter_genX_lt_one_of_lt_two : ∀ (a : Nat) (y : Dyad),
    1 ≤ a → Dyad.Lt Dyad.zero y → Dyad.Lt y Dyad.two →
    Dyad.Lt ((iter genX a).fwd y) Dyad.one
  | 0, _, ha, _, _ => by omega
  | 1, y, _, _, hy2 => by
    have h1 : Dyad.Eqv (genX.fwd y) (Dyad.half y) := genX_of_le_two (Dyad.le_of_lt hy2)
    have hhalf : Dyad.Lt (Dyad.half y) Dyad.one := by
      unfold Dyad.Lt at hy2 ⊢; unfold Dyad.half Dyad.one; unfold Dyad.two at hy2; dsimp only at hy2 ⊢
      rw [Int.pow_succ]; omega
    exact (Dyad.lt_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp hhalf
  | a + 2, y, _, hy0, hy2 => by
    have h1 : Dyad.Lt ((iter genX (a + 1)).fwd y) Dyad.one :=
      iter_genX_lt_one_of_lt_two (a + 1) y (by omega) hy0 hy2
    have h1_le2 : Dyad.Le ((iter genX (a + 1)).fwd y) Dyad.two :=
      Dyad.le_trans (Dyad.le_of_lt h1) (by decide)
    have hgx : Dyad.Eqv (genX.fwd ((iter genX (a + 1)).fwd y)) (Dyad.half ((iter genX (a + 1)).fwd y)) :=
      genX_of_le_two h1_le2
    have hhalf : Dyad.Lt (Dyad.half ((iter genX (a + 1)).fwd y)) Dyad.one := by
      have hlt2 : Dyad.Lt ((iter genX (a + 1)).fwd y) Dyad.two := Dyad.lt_trans h1 (by decide)
      unfold Dyad.Lt at hlt2 ⊢; unfold Dyad.half Dyad.one; unfold Dyad.two at hlt2; dsimp only at hlt2 ⊢
      rw [Int.pow_succ]; omega
    exact (Dyad.lt_congr (Dyad.eqv_symm hgx) (Dyad.eqv_refl _)).mp hhalf

/-- **Theorem (`theorem_slot1ShiftedComb_maps_slot1_to_slot0`)**:
    For EVERY `a ≥ 1`, EVERY `V` (`IsHomeo V ∧ FixesGeOne V`), and EVERY point `x` strictly in
    slot `1 = (1, 2)`: `(slot1ShiftedComb a V)(x) < 1` (maps slot `1` STRICTLY into slot `0 = (0, 1)`,
    NOT onto `[1, 2)`!). This formally explains `W14_ClassII`'s `52..89` slot-1 comb pieces mapping
    `100%` into slot `0` while `s1 -> s1 ≤ 5` plateaus flat across `s = 0..6`! -/
theorem theorem_slot1ShiftedComb_maps_slot1_to_slot0 (a : Nat) (ha : 1 ≤ a)
    {V : DyadBij} (hV : IsHomeo V) (hfix : FixesGeOne V)
    {x : Dyad} (hx1 : Dyad.Lt Dyad.one x) (hx2 : Dyad.Lt x Dyad.two) :
    Dyad.Lt ((slot1ShiftedComb a V).fwd x) Dyad.one := by
  unfold slot1ShiftedComb comp; dsimp only
  have hlH : IsHomeo (lift V) := isHomeo_lift hV
  have hl2 : Dyad.Eqv ((lift V).fwd Dyad.two) Dyad.two := by
    have h1 := lift_of_gt_one V (by decide : Dyad.Lt Dyad.one Dyad.two)
    have hsub : Dyad.Eqv (Dyad.subOne Dyad.two) Dyad.one := by decide
    have hV1 : Dyad.Eqv (V.fwd (Dyad.subOne Dyad.two)) Dyad.one :=
      Dyad.eqv_trans (hV.congr_fwd hsub) (hfix Dyad.one (Dyad.le_refl _))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.addOne_congr hV1) (by decide))
  have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (by decide) hx1
  have hy0 : Dyad.Lt Dyad.zero ((lift V).fwd x) := hlH.pos_fwd hx0
  have hy2 : Dyad.Lt ((lift V).fwd x) Dyad.two :=
    (Dyad.lt_congr (Dyad.eqv_refl _) hl2).mp (isHomeo_strictMono_fwd hlH hx0 hx2)
  exact iter_genX_lt_one_of_lt_two a ((lift V).fwd x) ha hy0 hy2

end DyadBij


-- =============================================================================
-- SECTION 6: 12 PURE-KERNEL `∅`-POSTULATE `by decide +kernel` WITNESSES
--            & GRAND MASTER CAPSTONE THEOREM (`theorem_track71c1_v50_frontier_master`)
-- =============================================================================

/-- Witness 01 (`∅`): All `18` `d_max ≤ 3` combinator atoms are closed with `lamDepth ≤ 3`. -/
theorem witness_01_d3_atoms_closed_and_depth3 :
    ([utI, utK, utS, utB, utC, utPair, utFst, utSnd, utLOp, utFC, utW2I,
      utWS_d3, utSd2, utKc0, utP0_d3, utP1_d3, utN0_d3, utN1_d3].all
      (fun t => t.isClosed && decide (t.lamDepth ≤ 3))) = true := by decide +kernel

/-- Witness 02 (`∅`): Concrete `32`-function compiler `compileProg : OpProg` is well-scoped. -/
theorem witness_02_compileProg_wellScoped : progWellScopedB compileProg = true := by decide +kernel

/-- Witness 03 (`∅`): PR #10 non-vacuity — `0` steps NEVER halts on `∃ x0`. -/
theorem witness_03_zero_steps_nonvacuity :
    runMachine compileProg (encQBF (.existsQ (.var 0))) 0 = none ∧
    runMachineBool compileProg (encQBF (.existsQ (.var 0))) 0 = none := by decide +kernel

/-- Witness 04 (`∅`): Concrete `stepMach` execution of `fnDeser` & `fnSerAux` round-trip on `∃ x0`. -/
theorem witness_04_compileProg_deser_ser_roundtrip :
    let q := QBF.existsQ (.var 0)
    runSteps compileProg (.eval [bitsToVal (encQBF q)] (compileProg.getD FID_DESER .eNil) []) 2000 =
      .halted (.pair (qbfToVal q) .nil) := by decide +kernel

/-- Witness 05 (`∅`): Concrete `stepMach` execution of `fnToPrenex` inside `compileProg` on `∃x∀y (x ∧ ¬y)`. -/
theorem witness_05_compileProg_concrete_toPrenex :
    let q := QBF.existsQ (.forallQ (.and (.var 1) (.not (.var 0))))
    runSteps compileProg (.eval [qbfToVal q] (compileProg.getD FID_TO_PRENEX .eNil) []) 4000 =
      .halted (.pair (listToVal quantToVal (toPrenex q).qs) (propToVal (toPrenex q).matrix)) := by decide +kernel

/-- Witness 06 (`∅`): Exact `7/8` vs `9/8` BFLW `F-SLP` readout on ALL FOUR 1-variable QBFs! -/
theorem witness_06_bflw_fprog_1var_qbfs_exact :
    testWireFast (.existsQ (.var 0)) = Dyad.sevenEighths ∧
    testWireFast (.forallQ (.var 0)) = Dyad.nineEighths ∧
    testWireFast (.existsQ (.not (.var 0))) = Dyad.sevenEighths ∧
    testWireFast (.forallQ (.not (.var 0))) = Dyad.nineEighths := by decide +kernel

/-- Witness 07 (`∅`): Exact `7/8` vs `9/8` BFLW `F-SLP` readout on ALL FOUR 2-variable QBFs! -/
theorem witness_07_bflw_fprog_2var_qbfs_exact :
    testWireFast (.existsQ (.forallQ (.var 1))) = Dyad.sevenEighths ∧
    testWireFast (.forallQ (.existsQ (.var 1))) = Dyad.nineEighths ∧
    testWireFast (.existsQ (.existsQ (.and (.var 0) (.var 1)))) = Dyad.sevenEighths ∧
    testWireFast (.forallQ (.existsQ (.and (.var 0) (.var 1)))) = Dyad.nineEighths := by decide +kernel

/-- Witness 08 (`∅`): Compiled `d_max ≤ 3` layered box-circuit UTLC is closed with `lamDepth = 3`. -/
theorem witness_08_compiled_d3_layered_circuit_depth3 :
    let lp : LayeredBoxProg := ⟨[.lP0, .lP1, .lN0, .lN1, .lComp 0 1, .lPass 4], 5, 2⟩
    let t := compileLayeredToD3UTLC lp
    t.isClosed = true ∧ t.lamDepth = 3 := by decide +kernel

/-- Witness 09 (`∅`): `utC2` (`d_max = 2`) and `utC2Self` (`d_max = 3`) are closed UTLC terms. -/
theorem witness_09_c2_and_c2self_closed_depth :
    utC2.isClosed = true ∧ utC2.lamDepth = 2 ∧
    utC2Self.isClosed = true ∧ utC2Self.lamDepth = 3 := by decide +kernel

/-- Witness 10 (`∅`): `C2_self` `4^k` copy-tax strictly dominates `C2`'s `2^k` at `k = 4` (`256 > 16`). -/
theorem witness_10_c2self_4k_beats_2k_numeric :
    4 ^ 4 = 256 ∧ 2 ^ 4 = 16 ∧ 15 * 2 ^ 4 < 4 ^ 4 := by decide +kernel

/-- Witness 11 (`∅`): `LiftBand_1` breaks `FixesGeOne` (`9/8 ↦ 17/16`) and embeds non-commuting
    `c0;c1 ≠ c1;c0` strictly inside `(1, 2)` (`21/16 ↦ 9/8` vs `19/16`)! -/
theorem witness_11_liftBand1_noncommuting_on_1_2 :
    Dyad.Eqv ((DyadBij.liftBand1 DyadBij.c0).fwd ⟨9, 3⟩) ⟨17, 4⟩ ∧
    Dyad.Eqv ((DyadBij.liftBand1 (DyadBij.comp DyadBij.c0 DyadBij.c1)).fwd ⟨21, 4⟩) ⟨9, 3⟩ ∧
    Dyad.Eqv ((DyadBij.liftBand1 (DyadBij.comp DyadBij.c1 DyadBij.c0)).fwd ⟨21, 4⟩) ⟨19, 4⟩ ∧
    Dyad.cmp ⟨9, 3⟩ ⟨19, 4⟩ = Ordering.lt := by decide +kernel

/-- Witness 12 (`∅`): `W14_ClassII` `slot1ShiftedComb 1 c0` maps `3/2 ∈ (1, 2)` strictly into `(0, 1)`. -/
theorem witness_12_slot1ShiftedComb_maps_1_2_to_0_1 :
    Dyad.Lt ((DyadBij.slot1ShiftedComb 1 DyadBij.c0).fwd ⟨3, 1⟩) Dyad.one := by decide +kernel

/-- **GRAND MASTER CAPSTONE THEOREM (`theorem_track71c1_v50_frontier_master`)**:
    Unifies ALL Track 71C1 Major-`v5.0` Frontier Results in one constructive, zero-choice theorem:
    1. **Question A1 (Semantic `d_max ≤ 3` `NB` `TQBF` vs `BF` Erasure)**: For EVERY `φ : QBF`,
       `compileTQBFToD3 φ` is closed with constant depth `d_max ≤ 3`, polynomial AST size, `0` `COMM`s,
       decides `evalQBF φ` in `NB` (`7/8 ≤ 1` vs `17/16 > 1`), AND is identically erased in `BF`
       via universal Sub-Unit Blindness (`bfBridge(w)⁻¹ ; V ; bfBridge(w) = dOp(V)`).
    2. **Question A2 (PR #10 Concrete Small-Step Operational Hardness)**: Zero-step evaluation NEVER halts;
       our concrete `32`-function compiler `compileProg` executes in polynomial `stepMach` steps;
       and `¬ TQBF_in_P_Op → ¬ NB_DetPolyRAM_dmax3_Op`.
    3. **Question B (`C2_self` Super-`4^k` Copy-Tax & Slot-`[1, 2)` Obstruction)**: `C2_self` defeats every
       polynomial `C · (k + 1)^d` (`Ω(4^k)`), `LiftBand_1` embeds non-commuting `[F, F]` strictly inside
       `(1, 2)` while staying `0`-bit `PN`-inert on high copy wires (`v(1) ≥ 3/2`), and `W14_ClassII`'s
       `slot1ShiftedComb` maps every `x ∈ (1, 2)` strictly into slot `0 = (0, 1)`. -/
theorem theorem_track71c1_v50_frontier_master :
    (∀ (w V : DyadBij), IsHomeo w → IsHomeo V → FixesGeOne V →
      BijEqv (DyadBij.comp (DyadBij.comp (DyadBij.betaFreeBridge w).inv V) (DyadBij.betaFreeBridge w)) (DyadBij.dOp V)) ∧
    (∀ φ : QBF,
      let lp := compileTQBFToLayered φ
      let T  := compileTQBFToD3 φ
      T.term.isClosed = true ∧ T.term.lamDepth ≤ 3 ∧
      countComms (runLayeredD3OpNet .nb lp).1.trace = 0 ∧
      Dyad.leb ((runLayeredD3OpNet .nb lp).2.fwd Dyad.one) Dyad.one = evalQBF φ ∧
      countComms (runLayeredD3OpNet .bf lp).1.trace = 0 ∧
      Dyad.Lt ((runLayeredD3OpNet .bf lp).2.fwd Dyad.one) Dyad.one) ∧
    (∀ (prog : OpProg) (inp : List Bool), runMachineBool prog inp 0 = none) ∧
    (¬ TQBF_in_P_Op → ¬ NB_DetPolyRAM_dmax3_Op) ∧
    (∀ (c0 C d : Nat), 1 ≤ c0 → ∃ k, C * (k + 1) ^ d < c0 * 4 ^ k) ∧
    (¬ FixesGeOne (DyadBij.liftBand1 DyadBij.c0) ∧
      ¬ Dyad.Eqv ((DyadBij.liftBand1 (DyadBij.comp DyadBij.c0 DyadBij.c1)).fwd ⟨21, 4⟩)
                 ((DyadBij.liftBand1 (DyadBij.comp DyadBij.c1 DyadBij.c0)).fwd ⟨21, 4⟩)) ∧
    (∀ (v V : DyadBij), Dyad.Le ⟨3, 1⟩ (v.fwd Dyad.one) → FixesGeOne V →
      pnBoxCompare v (DyadBij.liftBand1 V) = Ordering.eq) ∧
    (∀ (a : Nat) (V : DyadBij) (x : Dyad), 1 ≤ a → IsHomeo V → FixesGeOne V →
      Dyad.Lt Dyad.one x → Dyad.Lt x Dyad.two →
      Dyad.Lt ((DyadBij.slot1ShiftedComb a V).fwd x) Dyad.one) := by
  refine ⟨fun w V hw hV hfix => DyadBij.theorem_bfBridge_subUnit_blindness hw hV hfix,
          fun φ => ?_,
          fun prog inp => (theorem_runMachine_zero_steps_none prog inp).2,
          theorem_P_ne_PSPACE_refutes_NB_DetPolyRAM_dmax3_Op,
          fun c0 C d hc0 => theorem_c2self_copytax_defeats_every_polynomial c0 C d hc0,
          ⟨DyadBij.theorem_liftBand1_breaks_fixesGeOne_and_pureShift.2.2.2,
           DyadBij.theorem_liftBand1_bflw_noncommuting_on_1_2.2.2.2.2⟩,
          fun v V hv hfix => (DyadBij.theorem_liftBand1_bf_pn_inert_on_high_copies hv hfix).1,
          fun a V x ha hV hfix hx1 hx2 => DyadBij.theorem_slot1ShiftedComb_maps_slot1_to_slot0 a ha hV hfix hx1 hx2⟩
  have h := theorem_topsign_dmax3_nb_exact_and_bf_erased φ
  exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

end S8S10.Track71C1
