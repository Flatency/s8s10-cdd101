/-!
# Sprint 67 — Track 67B5 (`s8s10-cdd101`):
# Closed-UTLC Reachable `BF`-`FSLP` Grammar, Monotone `ExpMono`/`ContMono` Width Collapse,
# Bounded Reversal-Depth `W_online` Theorem, Exact 9-Rule `BF` `OpNet` Emission,
# & Unconditional `0`-`COMM` / `k`-`COMM` `DetPolyRAM` Prover
Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens across both code and comments
- 100% constructive and choice-free across every declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`, and all pure-kernel `by decide +kernel` witnesses + observational parity theorems
   depend on zero foundational postulates).
-/

namespace S8S10.ReachableBFFSLPStructure

-- =============================================================================
-- SECTION 0: Constructive Dyadic Rationals `Dyad`, `DyadHomeo`, `MergedBitPiece`,
--            Executable `CompDAG` Engine (`evalGate`, `runDAGQueries`),
--            & Lift-Offset Miss-Logged Engine (`evalGateLiftLog`)
-- =============================================================================
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad
def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩
def halfOne : Dyad := ⟨1, 1⟩
def negOne : Dyad := ⟨-1, 0⟩
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
def Eqv (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)
def Le (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)
def Lt (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)
def eqb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int))
def leb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int))
def ltb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int))
theorem eqb_true_iff {a b : Dyad} : eqb a b = true ↔ Eqv a b := by unfold eqb Eqv; exact decide_eq_true_iff
theorem eqb_false_iff {a b : Dyad} : eqb a b = false ↔ ¬ Eqv a b := by unfold eqb Eqv; exact decide_eq_false_iff_not
theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by unfold leb Le; exact decide_eq_true_iff
theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by unfold ltb Lt; exact decide_eq_true_iff
theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by unfold leb Lt; rw [decide_eq_false_iff_not, Int.not_le]
theorem ltb_false_iff {a b : Dyad} : ltb a b = false ↔ Le b a := by unfold ltb Le; rw [decide_eq_false_iff_not, Int.not_lt]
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
theorem eqv_refl (a : Dyad) : Eqv a a := rfl
theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm
theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  simp only [Eqv] at h1 h2 ⊢; apply int_mul_cancel_right_pos (pow2_pos_int b.exp)
  calc
    a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int)
        = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    _ = b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := by rw [h1]
    _ = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    _ = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by rw [h2]
    _ = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
theorem le_refl (a : Dyad) : Le a a := Int.le_refl _
theorem le_of_eqv {a b : Dyad} (h : Eqv a b) : Le a b := by unfold Eqv at h; unfold Le; omega
theorem le_of_lt {a b : Dyad} (h : Lt a b) : Le a b := by unfold Lt at h; unfold Le; omega
theorem le_antisymm_eqv {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by unfold Le at h1 h2; unfold Eqv; omega
theorem le_trans {a b c : Dyad} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  simp only [Le] at h1 h2 ⊢; apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp); have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  calc
    a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int)
        = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    _ ≤ b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := h1'
    _ = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    _ ≤ c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := h2'
    _ = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
theorem lt_of_le_of_lt {a b c : Dyad} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  unfold Le at h1; simp only [Lt] at h2 ⊢; apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp)); have h2' := Int.mul_lt_mul_of_pos_right h2 (pow2_pos_int a.exp)
  have e1 : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  have e2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
  have e3 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  omega
theorem lt_of_lt_of_le {a b c : Dyad} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  simp only [Lt] at h1 ⊢; unfold Le at h2; apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp); have h1' := Int.mul_lt_mul_of_pos_right h1 (pow2_pos_int c.exp)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  have e1 : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  have e2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
  have e3 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  omega
theorem lt_trans {a b c : Dyad} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := lt_of_lt_of_le h1 (le_of_lt h2)
theorem le_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Le a1 b1 ↔ Le a2 b2 :=
  ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)), fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩
theorem lt_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Lt a1 b1 ↔ Lt a2 b2 :=
  ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)),
   fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩
theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by unfold Lt; omega
theorem not_le_iff_lt {a b : Dyad} : ¬ Le a b ↔ Lt b a := by unfold Le Lt; exact Int.not_le
theorem not_lt_iff_le {a b : Dyad} : ¬ Lt a b ↔ Le b a := by unfold Le Lt; exact Int.not_lt
theorem ofNat_le_iff {m n : Nat} : Le (ofNat m) (ofNat n) ↔ m ≤ n := by unfold Le ofNat; dsimp only; simp
theorem ofNat_lt_iff {m n : Nat} : Lt (ofNat m) (ofNat n) ↔ m < n := by unfold Lt ofNat; dsimp only; simp
def add (a b : Dyad) : Dyad := ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
def sub (a b : Dyad) : Dyad := ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
def addAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * (2 ^ (b.exp - a.exp) : Int) + b.num, b.exp⟩
  else ⟨a.num + b.num * (2 ^ (a.exp - b.exp) : Int), a.exp⟩
def subAlign (a b : Dyad) : Dyad :=
  if a.exp ≤ b.exp then ⟨a.num * (2 ^ (b.exp - a.exp) : Int) - b.num, b.exp⟩
  else ⟨a.num - b.num * (2 ^ (a.exp - b.exp) : Int), a.exp⟩
def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def dbl (a : Dyad) : Dyad :=
  match a.exp with
  | 0 => ⟨2 * a.num, 0⟩
  | e + 1 => ⟨a.num, e⟩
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
theorem dbl_eqv_mul2 (a : Dyad) : Eqv (dbl a) ⟨2 * a.num, a.exp⟩ := by
  unfold dbl Eqv
  cases he : a.exp with
  | zero => simp
  | succ e => dsimp only; rw [Int.pow_succ, Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm (2 ^ e : Int) 2]
theorem addAlign_eqv_add (a b : Dyad) : Eqv (addAlign a b) (add a b) := by
  unfold addAlign add Eqv
  by_cases h : a.exp ≤ b.exp
  · simp only [h, ite_true]; rw [Int.pow_add, Int.add_mul, Int.add_mul]
    have hsplit : b.exp = (b.exp - a.exp) + a.exp := by omega
    have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by rw [← Int.pow_add, ← hsplit]
    congr 1
    · calc
        a.num * (2 ^ (b.exp - a.exp) : Int) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int))
            = a.num * ((2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int)) * (2 ^ b.exp : Int) := by simp only [Int.mul_assoc]
        _ = a.num * (2 ^ b.exp : Int) * (2 ^ b.exp : Int) := by rw [hpow]
    · rw [Int.mul_assoc]
  · simp only [h, ite_false]; rw [Int.pow_add, Int.add_mul, Int.add_mul]
    have hsplit : a.exp = (a.exp - b.exp) + b.exp := by omega
    have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by rw [← Int.pow_add, ← hsplit]
    congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    · calc
        b.num * (2 ^ (a.exp - b.exp) : Int) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int))
            = b.num * ((2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int)) * (2 ^ a.exp : Int) := by
              simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
        _ = b.num * (2 ^ a.exp : Int) * (2 ^ a.exp : Int) := by rw [hpow]
theorem subAlign_eqv_sub (a b : Dyad) : Eqv (subAlign a b) (sub a b) := by
  unfold subAlign sub Eqv
  by_cases h : a.exp ≤ b.exp
  · simp only [h, ite_true]; rw [Int.pow_add, Int.sub_mul, Int.sub_mul]
    have hsplit : b.exp = (b.exp - a.exp) + a.exp := by omega
    have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by rw [← Int.pow_add, ← hsplit]
    congr 1
    · calc
        a.num * (2 ^ (b.exp - a.exp) : Int) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int))
            = a.num * ((2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int)) * (2 ^ b.exp : Int) := by simp only [Int.mul_assoc]
        _ = a.num * (2 ^ b.exp : Int) * (2 ^ b.exp : Int) := by rw [hpow]
    · rw [Int.mul_assoc]
  · simp only [h, ite_false]; rw [Int.pow_add, Int.sub_mul, Int.sub_mul]
    have hsplit : a.exp = (a.exp - b.exp) + b.exp := by omega
    have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by rw [← Int.pow_add, ← hsplit]
    congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    · calc
        b.num * (2 ^ (a.exp - b.exp) : Int) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int))
            = b.num * ((2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int)) * (2 ^ a.exp : Int) := by
              simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
        _ = b.num * (2 ^ a.exp : Int) * (2 ^ a.exp : Int) := by rw [hpow]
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
      have h0 : (2 ^ 0 : Int) = 1 := rfl; rw [h0, Int.mul_one, hpow, Int.mul_assoc]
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
theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  simp only [Eqv, add] at ha hb ⊢; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have t1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm (2 ^ b1.exp : Int)]
      _ = (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by rw [ha]
      _ = a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ b1.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
  have t2 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
      _ = (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by rw [hb]
      _ = b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int), Int.mul_left_comm (2 ^ b1.exp : Int), Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
  rw [t1, t2]
theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (sub a1 b1) (sub a2 b2) := by
  simp only [Eqv, sub] at ha hb ⊢; rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul]
  have t1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm (2 ^ b1.exp : Int)]
      _ = (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by rw [ha]
      _ = a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ b1.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
  have t2 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
      _ = (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by rw [hb]
      _ = b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int), Int.mul_left_comm (2 ^ b1.exp : Int), Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
  rw [t1, t2]
theorem add_comm (a b : Dyad) : Eqv (add a b) (add b a) := by unfold Eqv add; dsimp only; rw [Nat.add_comm a.exp b.exp, Int.add_comm]
theorem add_assoc (a b c : Dyad) : Eqv (add (add a b) c) (add a (add b c)) := by
  unfold Eqv add; dsimp only; rw [Nat.add_assoc]; congr 1; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul, Int.add_assoc]; congr 1
  · exact Int.mul_assoc _ _ _
  · congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    · rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
theorem add_zero (a : Dyad) : Eqv (add a zero) a := by unfold Eqv add zero; dsimp only; simp
theorem zero_add (a : Dyad) : Eqv (add zero a) a := eqv_trans (add_comm zero a) (add_zero a)
theorem add_sub_cancel (a b : Dyad) : Eqv (add (sub a b) b) a := by
  unfold Eqv add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.sub_mul]
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := Int.mul_assoc _ _ _
  rw [h1, Int.sub_add_cancel]; simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]
theorem sub_add_cancel (a b : Dyad) : Eqv (sub (add a b) b) a := by
  unfold Eqv add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.add_mul]
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := Int.mul_assoc _ _ _
  rw [h1, Int.add_sub_cancel]; simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]
theorem sub_add_cancel_right (a b c : Dyad) : Eqv (sub (add a c) (add b c)) (sub a b) := by
  have h1 := add_sub_cancel (add a c) (add b c)
  have h2 : Eqv (add (sub a b) (add b c)) (add a c) := eqv_trans (eqv_symm (add_assoc (sub a b) b c)) (add_congr (add_sub_cancel a b) (eqv_refl c))
  have h3 := sub_congr (eqv_trans h1 (eqv_symm h2)) (eqv_refl (add b c))
  exact eqv_trans (eqv_symm (sub_add_cancel _ (add b c))) (eqv_trans h3 (sub_add_cancel (sub a b) (add b c)))
theorem add_lt_iff_lt_sub {a b c : Dyad} : Lt a (add b c) ↔ Lt (sub a c) b := by
  unfold Lt add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
  have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc]
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]
  rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem add_le_iff_le_sub {a b c : Dyad} : Le (add b c) a ↔ Le b (sub a c) := by
  unfold Le add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
  have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc]
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]
  rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem add_le_add_right {a b : Dyad} (c : Dyad) (h : Le a b) : Le (add a c) (add b c) := by
  rw [add_le_iff_le_sub]; exact (le_congr (eqv_refl a) (eqv_symm (sub_add_cancel b c))).mp h
theorem add_lt_add_right {a b : Dyad} (c : Dyad) (h : Lt a b) : Lt (add a c) (add b c) := by
  rw [add_lt_iff_lt_sub]; exact (lt_congr (eqv_symm (sub_add_cancel a c)) (eqv_refl b)).mp h
theorem add_le_add_cancel_right {a b c : Dyad} : Le (add a c) (add b c) ↔ Le a b := by
  constructor
  · intro h; rw [add_le_iff_le_sub] at h; exact (le_congr (eqv_refl a) (sub_add_cancel b c)).mp h
  · exact add_le_add_right c
theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  simp only [Eqv, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]
theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  refine eqv_trans (dbl_eqv_mul2 a) (eqv_trans ?_ (eqv_symm (dbl_eqv_mul2 b)))
  simp only [Eqv] at h ⊢; rw [Int.mul_assoc, h, ← Int.mul_assoc]
theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by
  simp only [Eqv, addOne] at h ⊢; rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  simp only [Eqv, subOne] at h ⊢; rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem addOne_eqv_add_one (a : Dyad) : Eqv (addOne a) (add a one) := by unfold Eqv addOne add one; dsimp only; simp
theorem subOne_eqv_sub_one (a : Dyad) : Eqv (subOne a) (sub a one) := by unfold Eqv subOne sub one; dsimp only; simp
theorem dbl_half (a : Dyad) : Eqv (dbl (half a)) a := by exact eqv_refl a
theorem half_dbl (a : Dyad) : Eqv (half (dbl a)) a := by
  have h1 := half_congr (dbl_eqv_mul2 a)
  refine eqv_trans h1 ?_
  unfold Eqv half; dsimp only; rw [Int.pow_succ, Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm 2]
theorem addOne_subOne (a : Dyad) : Eqv (addOne (subOne a)) a := by unfold Eqv addOne subOne; dsimp only; congr 1; omega
theorem subOne_addOne (a : Dyad) : Eqv (subOne (addOne a)) a := by unfold Eqv subOne addOne; dsimp only; congr 1; omega
theorem addOne_le_addOne {a b : Dyad} : Le (addOne a) (addOne b) ↔ Le a b := by
  rw [le_congr (addOne_eqv_add_one a) (addOne_eqv_add_one b), add_le_add_cancel_right]
theorem addOne_lt_addOne {a b : Dyad} : Lt (addOne a) (addOne b) ↔ Lt a b := by rw [← not_le_iff_lt, ← not_le_iff_lt, addOne_le_addOne]
theorem subOne_lt_subOne {a b : Dyad} : Lt (subOne a) (subOne b) ↔ Lt a b := by rw [← addOne_lt_addOne, lt_congr (addOne_subOne a) (addOne_subOne b)]
theorem half_lt_half {a b : Dyad} : Lt (half a) (half b) ↔ Lt a b := by
  unfold Lt half; dsimp only; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc]
  exact ⟨int_mul_lt_cancel_right_pos (by decide), fun h => Int.mul_lt_mul_of_pos_right h (by decide)⟩
theorem dbl_lt_dbl {a b : Dyad} : Lt (dbl a) (dbl b) ↔ Lt a b := by rw [← half_lt_half, lt_congr (half_dbl a) (half_dbl b)]
theorem scale2_zero (a : Dyad) : Eqv (scale2 a 0) a := by unfold scale2 Eqv; dsimp only; simp
theorem scale2_one (a : Dyad) : Eqv (scale2 a 1) (dbl a) := by
  refine eqv_trans ?_ (eqv_symm (dbl_eqv_mul2 a))
  unfold scale2 Eqv; dsimp only; have h21 : (2 ^ 1 : Int) = 2 := rfl; rw [h21, Int.mul_comm a.num 2]
theorem scale2_neg_one (a : Dyad) : Eqv (scale2 a (-1)) (half a) := by change Eqv ⟨a.num, a.exp + 0 + 1⟩ ⟨a.num, a.exp + 1⟩; rfl
theorem scale2_congr (s : Int) {a b : Dyad} (h : Eqv a b) : Eqv (scale2 a s) (scale2 b s) := by
  unfold Eqv at h
  cases s with
  | ofNat k =>
    unfold scale2 Eqv; dsimp only
    rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int) (2 ^ b.exp : Int), ← Int.mul_assoc, h,
        Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
  | negSucc k =>
    unfold scale2 Eqv; dsimp only; rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, h]
theorem scale2_lt_iff (s : Int) {a b : Dyad} : Lt (scale2 a s) (scale2 b s) ↔ Lt a b := by
  cases s with
  | ofNat k =>
    unfold scale2 Lt; dsimp only; have hp := pow2_pos_int k
    have e1 : a.num * (2 ^ k : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ k : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int), ← Int.mul_assoc]
    have e2 : b.num * (2 ^ k : Int) * (2 ^ a.exp : Int) = b.num * (2 ^ a.exp : Int) * (2 ^ k : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int), ← Int.mul_assoc]
    rw [e1, e2]; exact ⟨int_mul_lt_cancel_right_pos hp, fun h => Int.mul_lt_mul_of_pos_right h hp⟩
  | negSucc k =>
    unfold scale2 Lt; dsimp only; have hp := pow2_pos_int (k + 1)
    have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc]; exact ⟨int_mul_lt_cancel_right_pos hp, fun h => Int.mul_lt_mul_of_pos_right h hp⟩
theorem scale2_le_iff (s : Int) {a b : Dyad} : Le (scale2 a s) (scale2 b s) ↔ Le a b := by rw [← not_lt_iff_le, ← not_lt_iff_le, scale2_lt_iff]
theorem scale2_add_dyad (a b : Dyad) (s : Int) :
    Eqv (scale2 (add a b) s) (add (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold scale2 add Eqv; dsimp only; rw [Int.add_mul]; congr 1
    have t1 : a.num * (2 ^ b.exp : Int) * (2 ^ k : Int) = a.num * (2 ^ k : Int) * (2 ^ b.exp : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
    have t2 : b.num * (2 ^ a.exp : Int) * (2 ^ k : Int) = b.num * (2 ^ k : Int) * (2 ^ a.exp : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
    rw [t1, t2]
  | negSucc k =>
    unfold scale2 add Eqv; dsimp only
    have h1 : (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) = (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; congr 1; omega
    have h2 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    have h3 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    rw [h1, h2, h3, Int.add_mul, Int.add_mul]
    have t1 : a.num * (2 ^ b.exp : Int) * ((2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int)) =
              a.num * ((2 ^ b.exp : Int) * (2 ^ (k + 1) : Int)) * (2 ^ (a.exp + b.exp + k + 1) : Int) := by
      simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
    have t2 : b.num * (2 ^ a.exp : Int) * ((2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int)) =
              b.num * ((2 ^ a.exp : Int) * (2 ^ (k + 1) : Int)) * (2 ^ (a.exp + b.exp + k + 1) : Int) := by
      simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
    rw [t1, t2]
theorem scale2_sub_dyad (a b : Dyad) (s : Int) :
    Eqv (scale2 (sub a b) s) (sub (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold scale2 sub Eqv; dsimp only; rw [Int.sub_mul]; congr 1
    have t1 : a.num * (2 ^ b.exp : Int) * (2 ^ k : Int) = a.num * (2 ^ k : Int) * (2 ^ b.exp : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
    have t2 : b.num * (2 ^ a.exp : Int) * (2 ^ k : Int) = b.num * (2 ^ k : Int) * (2 ^ a.exp : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
    rw [t1, t2]
  | negSucc k =>
    unfold scale2 sub Eqv; dsimp only
    have h1 : (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) = (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; congr 1; omega
    have h2 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    have h3 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    rw [h1, h2, h3, Int.sub_mul, Int.sub_mul]
    have t1 : a.num * (2 ^ b.exp : Int) * ((2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int)) =
              a.num * ((2 ^ b.exp : Int) * (2 ^ (k + 1) : Int)) * (2 ^ (a.exp + b.exp + k + 1) : Int) := by
      simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
    have t2 : b.num * (2 ^ a.exp : Int) * ((2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int)) =
              b.num * ((2 ^ a.exp : Int) * (2 ^ (k + 1) : Int)) * (2 ^ (a.exp + b.exp + k + 1) : Int) := by
      simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
    rw [t1, t2]
theorem scale2_scale2_nat_neg (a : Dyad) (j r : Nat) :
    Eqv (scale2 (scale2 a (j : Int)) (-(r : Int))) (scale2 a ((j : Int) - (r : Int))) := by
  by_cases h : r ≤ j
  · have hdiff : (j : Int) - (r : Int) = ((j - r : Nat) : Int) := by omega
    rw [hdiff]
    cases r with
    | zero => simp only [Nat.sub_zero, Int.natCast_zero, Int.neg_zero]; exact scale2_zero _
    | succ r' =>
      change Eqv (scale2 (scale2 a (Int.ofNat j)) (Int.negSucc r')) (scale2 a (Int.ofNat (j - (r' + 1)))); unfold scale2 Eqv; dsimp only
      have hp1 : (2 ^ j : Int) = (2 ^ (j - (r' + 1)) : Int) * (2 ^ (r' + 1) : Int) := by rw [← Int.pow_add]; congr 1; omega
      have hp2 : (2 ^ (a.exp + r' + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (r' + 1) : Int) := by rw [← Int.pow_add]; rfl
      rw [hp1, hp2]; simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
  · cases r with
    | zero => exact False.elim (by omega)
    | succ r' =>
      have hdiff : (j : Int) - ((r' + 1 : Nat) : Int) = Int.negSucc (r' - j) := by
        change (j : Int) - ((r' + 1 : Nat) : Int) = -((r' - j + 1 : Nat) : Int); omega
      rw [hdiff]; change Eqv (scale2 (scale2 a (Int.ofNat j)) (Int.negSucc r')) (scale2 a (Int.negSucc (r' - j))); unfold scale2 Eqv; dsimp only
      have hp : (2 ^ (a.exp + r' + 1) : Int) = (2 ^ (a.exp + (r' - j) + 1) : Int) * (2 ^ j : Int) := by rw [← Int.pow_add]; congr 1; omega
      rw [hp]; simp only [Int.mul_assoc]; congr 1; exact Int.mul_comm _ _
theorem scale2_scale2 (a : Dyad) (s1 s2 : Int) :
    Eqv (scale2 (scale2 a s1) s2) (scale2 a (s1 + s2)) := by
  cases s1 with
  | ofNat j =>
    cases s2 with
    | ofNat m =>
      change Eqv (scale2 (scale2 a (Int.ofNat j)) (Int.ofNat m)) (scale2 a (Int.ofNat (j + m)))
      unfold scale2 Eqv; dsimp only; rw [Int.pow_add]; simp only [Int.mul_assoc]
    | negSucc m =>
      have h2 : Int.ofNat j + Int.negSucc m = (j : Int) - ((m + 1 : Nat) : Int) := by
        change (j : Int) + -((m + 1 : Nat) : Int) = (j : Int) - ((m + 1 : Nat) : Int); omega
      rw [h2]; exact scale2_scale2_nat_neg a j (m + 1)
  | negSucc j =>
    cases s2 with
    | ofNat m =>
      by_cases h : j + 1 ≤ m
      · have hsum : Int.negSucc j + Int.ofNat m = Int.ofNat (m - (j + 1)) := by
          change -((j + 1 : Nat) : Int) + (m : Int) = ((m - (j + 1) : Nat) : Int); omega
        rw [hsum]; unfold scale2 Eqv; dsimp only
        have hp1 : (2 ^ m : Int) = (2 ^ (m - (j + 1)) : Int) * (2 ^ (j + 1) : Int) := by rw [← Int.pow_add]; congr 1; omega
        have hp2 : (2 ^ (a.exp + j + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (j + 1) : Int) := by rw [← Int.pow_add]; rfl
        rw [hp1, hp2]; simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
      · have hsum : Int.negSucc j + Int.ofNat m = Int.negSucc (j - m) := by
          change -((j + 1 : Nat) : Int) + (m : Int) = -((j - m + 1 : Nat) : Int); omega
        rw [hsum]; unfold scale2 Eqv; dsimp only
        have hp : (2 ^ (a.exp + j + 1) : Int) = (2 ^ (a.exp + (j - m) + 1) : Int) * (2 ^ m : Int) := by rw [← Int.pow_add]; congr 1; omega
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
theorem scale2_lt_of_lt_slope {a : Dyad} (ha : Lt zero a) {s1 s2 : Int} (hs : s1 < s2) :
    Lt (scale2 a s1) (scale2 a s2) := by
  have hpos : (0 : Int) < a.num := by unfold Lt zero at ha; dsimp only at ha; omega
  have h1 : Eqv (scale2 (scale2 a s1) (-s1)) a := scale2_scale2_neg a s1
  have h2 : Eqv (scale2 (scale2 a s2) (-s1)) (scale2 a (s2 - s1)) := by
    have he : s2 + -s1 = s2 - s1 := by omega
    rw [← he]; exact scale2_scale2 a s2 (-s1)
  rw [← scale2_lt_iff (-s1)]; apply (lt_congr (eqv_symm h1) (eqv_symm h2)).mp
  have hdiff : ∃ k : Nat, s2 - s1 = Int.ofNat (k + 1) := ⟨(s2 - s1 - 1).toNat, by change s2 - s1 = (((s2 - s1 - 1).toNat + 1 : Nat) : Int); omega⟩
  rcases hdiff with ⟨k, hk⟩; rw [hk]; unfold scale2 Lt; dsimp only
  have h2k : (1 : Int) < (2 ^ (k + 1) : Int) := by rw [Int.pow_succ]; have := pow2_pos_int k; omega
  have hmul := Int.mul_lt_mul_of_pos_left h2k hpos; rw [Int.mul_one] at hmul; exact Int.mul_lt_mul_of_pos_right hmul (pow2_pos_int a.exp)
theorem scale2_slope_lt_zero {a b : Dyad} (ha : Lt zero a) (hab : Lt b a) {s : Int}
    (h : Eqv (scale2 a s) b) : s < 0 := by
  by_cases hs : s < 0
  · exact hs
  · by_cases h0 : s = 0
    · subst h0; have heq : Eqv a b := eqv_trans (eqv_symm (scale2_zero a)) h; exact False.elim (lt_irrefl ((lt_congr heq (eqv_refl a)).mpr hab))
    · have hgt : (0 : Int) < s := by omega
      have hlt := scale2_lt_of_lt_slope ha hgt; have hlt' : Lt a b := (lt_congr (scale2_zero a) h).mp hlt; exact False.elim (lt_irrefl (lt_trans hab hlt'))
theorem scale2_slope_gt_zero {a b : Dyad} (ha : Lt zero a) (hab : Lt a b) {s : Int}
    (h : Eqv (scale2 a s) b) : 0 < s := by
  by_cases hs : 0 < s
  · exact hs
  · by_cases h0 : s = 0
    · subst h0; have heq : Eqv a b := eqv_trans (eqv_symm (scale2_zero a)) h; exact False.elim (lt_irrefl ((lt_congr heq (eqv_refl _)).mp hab))
    · have hlt_s : s < 0 := by omega
      have hlt := scale2_lt_of_lt_slope ha hlt_s; have hlt' : Lt b a := (lt_congr h (scale2_zero a)).mp hlt; exact False.elim (lt_irrefl (lt_trans hab hlt'))
theorem ofNat_add (m n : Nat) : Eqv (add (ofNat m) (ofNat n)) (ofNat (m + n)) := by unfold Eqv add ofNat; dsimp only; simp
theorem int_add_eqv (z1 z2 : Int) : Eqv (add ⟨z1, 0⟩ ⟨z2, 0⟩) ⟨z1 + z2, 0⟩ := by unfold Eqv add; dsimp only; simp
theorem int_sub_eqv (z1 z2 : Int) : Eqv (sub ⟨z1, 0⟩ ⟨z2, 0⟩) ⟨z1 - z2, 0⟩ := by unfold Eqv sub; dsimp only; simp
theorem scale2_int_nonneg (z : Int) (k : Nat) :
    Eqv (scale2 ⟨z, 0⟩ (k : Int)) ⟨z * (2 ^ k : Int), 0⟩ := by unfold scale2 Eqv; simp
theorem addOne_ofNat (n : Nat) : Eqv (addOne (ofNat n)) (ofNat (n + 1)) := by unfold Eqv addOne ofNat; dsimp only; simp
theorem subOne_ofNat_succ (n : Nat) : Eqv (subOne (ofNat (n + 1))) (ofNat n) := by unfold Eqv subOne ofNat; dsimp only; simp

end Dyad

-- =============================================================================
-- Dyadic Thompson-`F` Homeomorphisms (`DyadHomeo`), `MergedBitPiece`, & `CompDAG`
-- =============================================================================
structure DyadHomeo where
  fwd : Dyad → Dyad
  congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)
def HomeoEqv (u v : DyadHomeo) : Prop := ∀ x : Dyad, Dyad.Eqv (u.fwd x) (v.fwd x)
theorem homeoEqv_refl (u : DyadHomeo) : HomeoEqv u u := fun x => Dyad.eqv_refl (u.fwd x)

namespace DyadHomeo
def id : DyadHomeo where
  fwd x := x
  congr h := h
def comp (u v : DyadHomeo) : DyadHomeo where
  fwd x := v.fwd (u.fwd x)
  congr h := v.congr (u.congr h)
def iter (h : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | n + 1 => comp (iter h n) h
theorem homeoEqv_comp {u1 u2 v1 v2 : DyadHomeo} (hu : HomeoEqv u1 u2) (hv : HomeoEqv v1 v2) :
    HomeoEqv (comp u1 v1) (comp u2 v2) :=
  fun x => Dyad.eqv_trans (v1.congr (hu x)) (hv (u2.fwd x))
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
def betaFreeBridge (w : DyadHomeo) : DyadHomeo := comp (lift w) genX
def nativeBetaBridge (w : DyadHomeo) : DyadHomeo := comp genX w
theorem homeoEqv_lift {u1 u2 : DyadHomeo} (hu : HomeoEqv u1 u2) : HomeoEqv (lift u1) (lift u2) := by
  intro x; unfold lift; dsimp only
  cases Dyad.leb x Dyad.one with
  | true => exact Dyad.eqv_refl x
  | false => exact Dyad.addOne_congr (hu (Dyad.subOne x))
theorem homeoEqv_bfBridge {u1 u2 : DyadHomeo} (hu : HomeoEqv u1 u2) :
    HomeoEqv (betaFreeBridge u1) (betaFreeBridge u2) :=
  homeoEqv_comp (homeoEqv_lift hu) (homeoEqv_refl genX)
theorem lift_id_eqv_id : HomeoEqv (lift id) id := by
  intro x; unfold lift id; dsimp only
  cases Dyad.leb x Dyad.one with
  | true => exact Dyad.eqv_refl x
  | false => exact Dyad.addOne_subOne x
theorem bfBridge_id_eqv_genX : HomeoEqv (betaFreeBridge id) genX := homeoEqv_comp lift_id_eqv_id (homeoEqv_refl genX)
theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by
  unfold genx; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genx_of_gt_one {x : Dyad} (h : Dyad.Lt Dyad.one x) : Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by
  unfold genx; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) : Dyad.Eqv (genX.fwd x) (Dyad.half x) := by
  unfold genX; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_gt_two {x : Dyad} (h : Dyad.Lt Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  unfold genX; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
theorem lift_of_le_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((lift h).fwd x) x := by unfold lift; dsimp only; rw [Dyad.leb_true_iff.mpr hx]; exact Dyad.eqv_refl _
theorem lift_of_gt_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.one x) :
    Dyad.Eqv ((lift h).fwd x) (Dyad.addOne (h.fwd (Dyad.subOne x))) := by unfold lift; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; exact Dyad.eqv_refl _
theorem betaFreeBridge_of_le_one (w : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((betaFreeBridge w).fwd x) (Dyad.half x) := by
  unfold betaFreeBridge comp; dsimp only; have h1 := lift_of_le_one w hx
  have hx2 : Dyad.Le x Dyad.two := Dyad.le_trans hx (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  exact Dyad.eqv_trans (genX.congr h1) (genX_of_le_two hx2)
theorem genx_genX_id (x : Dyad) : Dyad.Eqv (genx.fwd (genX.fwd x)) x := by
  cases h2 : Dyad.leb x Dyad.two with
  | true =>
    have hx2 := Dyad.leb_true_iff.mp h2; have hX := genX_of_le_two hx2
    have hhalf1 : Dyad.Le (Dyad.half x) Dyad.one := by
      unfold Dyad.Le Dyad.two at hx2; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hx2 ⊢; rw [Int.pow_succ]; omega
    exact Dyad.eqv_trans (genx.congr hX) (Dyad.eqv_trans (genx_of_le_one hhalf1) (Dyad.dbl_half x))
  | false =>
    have hx2 := Dyad.leb_false_iff.mp h2; have hX := genX_of_gt_two hx2
    have hsub1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
      unfold Dyad.Lt Dyad.two at hx2; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hx2 ⊢; omega
    exact Dyad.eqv_trans (genx.congr hX) (Dyad.eqv_trans (genx_of_gt_one hsub1) (Dyad.addOne_subOne x))
theorem genx_strictMono {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt (genx.fwd x) (genx.fwd y) := by
  cases hx : Dyad.leb x Dyad.one with
  | true =>
    have hx1 := Dyad.leb_true_iff.mp hx
    cases hy : Dyad.leb y Dyad.one with
    | true =>
      have hy1 := Dyad.leb_true_iff.mp hy; exact (Dyad.lt_congr (Dyad.eqv_symm (genx_of_le_one hx1)) (Dyad.eqv_symm (genx_of_le_one hy1))).mp
        (Dyad.dbl_lt_dbl.mpr h)
    | false =>
      have hy1 := Dyad.leb_false_iff.mp hy
      have h1 : Dyad.Le (Dyad.dbl x) Dyad.two := by
        apply (Dyad.le_congr (Dyad.eqv_symm (Dyad.dbl_eqv_mul2 x)) (Dyad.eqv_refl Dyad.two)).mp
        unfold Dyad.Le Dyad.one at hx1; unfold Dyad.Le Dyad.two; dsimp only at hx1 ⊢; omega
      have h2 : Dyad.Lt Dyad.two (Dyad.addOne y) := by
        unfold Dyad.Lt Dyad.one at hy1; unfold Dyad.Lt Dyad.two Dyad.addOne; dsimp only at hy1 ⊢; omega
      exact (Dyad.lt_congr (Dyad.eqv_symm (genx_of_le_one hx1)) (Dyad.eqv_symm (genx_of_gt_one hy1))).mp
        (Dyad.lt_of_le_of_lt h1 h2)
  | false =>
    have hx1 := Dyad.leb_false_iff.mp hx; have hy1 : Dyad.Lt Dyad.one y := Dyad.lt_trans hx1 h
    exact (Dyad.lt_congr (Dyad.eqv_symm (genx_of_gt_one hx1)) (Dyad.eqv_symm (genx_of_gt_one hy1))).mp
      (Dyad.addOne_lt_addOne.mpr h)
theorem genX_strictMono {x y : Dyad} (h : Dyad.Lt x y) : Dyad.Lt (genX.fwd x) (genX.fwd y) := by
  cases hx : Dyad.leb x Dyad.two with
  | true =>
    have hx2 := Dyad.leb_true_iff.mp hx
    cases hy : Dyad.leb y Dyad.two with
    | true =>
      have hy2 := Dyad.leb_true_iff.mp hy; exact (Dyad.lt_congr (Dyad.eqv_symm (genX_of_le_two hx2)) (Dyad.eqv_symm (genX_of_le_two hy2))).mp
        (Dyad.half_lt_half.mpr h)
    | false =>
      have hy2 := Dyad.leb_false_iff.mp hy
      have h1 : Dyad.Le (Dyad.half x) Dyad.one := by
        unfold Dyad.Le Dyad.two at hx2; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hx2 ⊢; rw [Int.pow_succ]; omega
      have h2 : Dyad.Lt Dyad.one (Dyad.subOne y) := by
        unfold Dyad.Lt Dyad.two at hy2; unfold Dyad.Lt Dyad.one Dyad.subOne; dsimp only at hy2 ⊢; omega
      exact (Dyad.lt_congr (Dyad.eqv_symm (genX_of_le_two hx2)) (Dyad.eqv_symm (genX_of_gt_two hy2))).mp
        (Dyad.lt_of_le_of_lt h1 h2)
  | false =>
    have hx2 := Dyad.leb_false_iff.mp hx; have hy2 : Dyad.Lt Dyad.two y := Dyad.lt_trans hx2 h
    exact (Dyad.lt_congr (Dyad.eqv_symm (genX_of_gt_two hx2)) (Dyad.eqv_symm (genX_of_gt_two hy2))).mp
      (Dyad.subOne_lt_subOne.mpr h)
theorem lift_strictMono {u : DyadHomeo}
    (hpos : ∀ z, Dyad.Lt Dyad.zero z → Dyad.Lt Dyad.zero (u.fwd z))
    (hmono : ∀ {a b}, Dyad.Lt Dyad.zero a → Dyad.Lt a b → Dyad.Lt (u.fwd a) (u.fwd b))
    {x y : Dyad} (_hx0 : Dyad.Lt Dyad.zero x) (hxy : Dyad.Lt x y) :
    Dyad.Lt ((lift u).fwd x) ((lift u).fwd y) := by
  cases hx : Dyad.leb x Dyad.one with
  | true =>
    have hx1 := Dyad.leb_true_iff.mp hx
    cases hy : Dyad.leb y Dyad.one with
    | true => have hy1 := Dyad.leb_true_iff.mp hy; exact (Dyad.lt_congr (Dyad.eqv_symm (lift_of_le_one u hx1)) (Dyad.eqv_symm (lift_of_le_one u hy1))).mp hxy
    | false =>
      have hy1 := Dyad.leb_false_iff.mp hy
      have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne y) := by
        unfold Dyad.Lt Dyad.one at hy1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hy1 ⊢; omega
      have hu_pos := hpos (Dyad.subOne y) hsub_pos
      have hgt1 : Dyad.Lt Dyad.one (Dyad.addOne (u.fwd (Dyad.subOne y))) := by
        unfold Dyad.Lt Dyad.zero at hu_pos; unfold Dyad.Lt Dyad.one Dyad.addOne; dsimp only at hu_pos ⊢; omega
      exact (Dyad.lt_congr (Dyad.eqv_symm (lift_of_le_one u hx1)) (Dyad.eqv_symm (lift_of_gt_one u hy1))).mp
        (Dyad.lt_of_le_of_lt hx1 hgt1)
  | false =>
    have hx1 := Dyad.leb_false_iff.mp hx; have hy1 := Dyad.lt_trans hx1 hxy
    have hsubx_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
      unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
    have hsub_lt : Dyad.Lt (Dyad.subOne x) (Dyad.subOne y) := Dyad.subOne_lt_subOne.mpr hxy
    exact (Dyad.lt_congr (Dyad.eqv_symm (lift_of_gt_one u hx1)) (Dyad.eqv_symm (lift_of_gt_one u hy1))).mp
      (Dyad.addOne_lt_addOne.mpr (hmono hsubx_pos hsub_lt))
theorem genx_ge_id {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Le x (genx.fwd x) := by
  cases h : Dyad.leb x Dyad.one with
  | true =>
    have hx1 := Dyad.leb_true_iff.mp h; have h1 := genx_of_le_one hx1; have h2 := Dyad.dbl_eqv_mul2 x
    apply (Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm (Dyad.eqv_trans h1 h2))).mp
    unfold Dyad.Lt Dyad.zero at hx; unfold Dyad.Le; dsimp only at hx ⊢; have hp := Dyad.pow2_pos_int x.exp
    have hpos : (0 : Int) < x.num * (2 ^ x.exp : Int) := Int.mul_pos (by omega) hp
    rw [Int.mul_assoc]; omega
  | false =>
    have hx1 := Dyad.leb_false_iff.mp h; apply (Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm (genx_of_gt_one hx1))).mp
    unfold Dyad.Le Dyad.addOne; dsimp only; have hp := Dyad.pow2_pos_int x.exp
    rw [Int.add_mul]; have hmul : (0 : Int) < (2 ^ x.exp : Int) * (2 ^ x.exp : Int) := Int.mul_pos hp hp; omega
theorem genX_le_id {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Le (genX.fwd x) x := by
  cases h : Dyad.leb x Dyad.two with
  | true =>
    have hx2 := Dyad.leb_true_iff.mp h; apply (Dyad.le_congr (Dyad.eqv_symm (genX_of_le_two hx2)) (Dyad.eqv_refl x)).mp
    unfold Dyad.Lt Dyad.zero at hx; unfold Dyad.Le Dyad.half; dsimp only at hx ⊢; rw [Int.pow_succ]; have hp := Dyad.pow2_pos_int x.exp
    have hpos : (0 : Int) < x.num * (2 ^ x.exp : Int) := Int.mul_pos (by omega) hp
    have : x.num * ((2 ^ x.exp : Int) * 2) = (x.num * (2 ^ x.exp : Int)) * 2 := by rw [Int.mul_assoc]
    omega
  | false =>
    have hx2 := Dyad.leb_false_iff.mp h; apply (Dyad.le_congr (Dyad.eqv_symm (genX_of_gt_two hx2)) (Dyad.eqv_refl x)).mp
    unfold Dyad.Le Dyad.subOne; dsimp only; have hp := Dyad.pow2_pos_int x.exp
    rw [Int.sub_mul]; have hmul : (0 : Int) < (2 ^ x.exp : Int) * (2 ^ x.exp : Int) := Int.mul_pos hp hp; omega

end DyadHomeo
structure MergedBitPiece where
  lo     : Dyad
  hi     : Option Dyad
  slope  : Int
  offset : Dyad
  deriving DecidableEq, Repr

namespace MergedBitPiece
def InDom (pc : MergedBitPiece) (x : Dyad) : Prop := Dyad.Lt pc.lo x ∧ match pc.hi with | none => True | some u => Dyad.Le x u
def inDomBool (pc : MergedBitPiece) (x : Dyad) : Bool := Dyad.ltb pc.lo x && match pc.hi with | none => true | some u => Dyad.leb x u
theorem inDomBool_true_iff (pc : MergedBitPiece) (x : Dyad) :
    pc.inDomBool x = true ↔ pc.InDom x := by
  unfold inDomBool InDom; rw [Bool.and_eq_true, Dyad.ltb_true_iff]
  cases pc.hi with | none => simp | some u => simp [Dyad.leb_true_iff]
theorem inDom_congr (pc : MergedBitPiece) {x y : Dyad} (h : Dyad.Eqv x y) :
    pc.InDom x ↔ pc.InDom y := by
  unfold InDom; have h1 := Dyad.lt_congr (Dyad.eqv_refl pc.lo) h
  cases pc.hi with
  | none => exact ⟨fun ⟨a, _⟩ => ⟨h1.mp a, trivial⟩, fun ⟨a, _⟩ => ⟨h1.mpr a, trivial⟩⟩
  | some u => have h2 := Dyad.le_congr h (Dyad.eqv_refl u); exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩
def apply (pc : MergedBitPiece) (x : Dyad) : Dyad := Dyad.addAlign (Dyad.scale2Align x pc.slope) pc.offset
theorem apply_eqv_std (pc : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv (pc.apply x) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) :=
  Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 x pc.slope) (Dyad.eqv_refl _))
theorem apply_congr (pc : MergedBitPiece) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (pc.apply x) (pc.apply y) :=
  Dyad.eqv_trans (pc.apply_eqv_std x)
    (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_congr pc.slope h) (Dyad.eqv_refl _)) (Dyad.eqv_symm (pc.apply_eqv_std y)))
theorem apply_le_apply (pc : MergedBitPiece) {x y : Dyad} (h : Dyad.Le x y) :
    Dyad.Le (pc.apply x) (pc.apply y) := by
  apply (Dyad.le_congr (Dyad.eqv_symm (pc.apply_eqv_std x)) (Dyad.eqv_symm (pc.apply_eqv_std y))).mp
  exact Dyad.add_le_add_right pc.offset ((Dyad.scale2_le_iff pc.slope).mpr h)
theorem apply_sub_eqv (pc : MergedBitPiece) (x y : Dyad) :
    Dyad.Eqv (Dyad.sub (pc.apply y) (pc.apply x)) (Dyad.scale2 (Dyad.sub y x) pc.slope) := by
  have h1 := Dyad.sub_congr (pc.apply_eqv_std y) (pc.apply_eqv_std x); have h2 := Dyad.sub_add_cancel_right (Dyad.scale2 y pc.slope) (Dyad.scale2 x pc.slope) pc.offset
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_symm (Dyad.scale2_sub_dyad y x pc.slope)))
def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop := ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)
def pullbackPt (pc : MergedBitPiece) (y : Dyad) : Dyad := Dyad.scale2Align (Dyad.subAlign y pc.offset) (-pc.slope)
theorem pullbackPt_eqv (pc : MergedBitPiece) (y : Dyad) :
    Dyad.Eqv (pc.pullbackPt y) (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) :=
  Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_congr _ (Dyad.subAlign_eqv_sub _ _))
theorem apply_pullbackPt (pc : MergedBitPiece) (y : Dyad) :
    Dyad.Eqv (pc.apply (pc.pullbackPt y)) y := by
  have h1 := pc.apply_eqv_std (pc.pullbackPt y); have h2 := Dyad.add_congr (Dyad.scale2_congr pc.slope (pc.pullbackPt_eqv y)) (Dyad.eqv_refl pc.offset)
  have h3 := Dyad.scale2_scale2 (Dyad.sub y pc.offset) (-pc.slope) pc.slope
  have hz : -pc.slope + pc.slope = 0 := by omega
  rw [hz] at h3; have h4 := Dyad.eqv_trans h3 (Dyad.scale2_zero _)
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans (Dyad.add_congr h4 (Dyad.eqv_refl _)) (Dyad.add_sub_cancel y pc.offset)))
theorem lt_apply_iff_pullback_lt (pc : MergedBitPiece) (y x : Dyad) :
    Dyad.Lt y (pc.apply x) ↔ Dyad.Lt (pc.pullbackPt y) x := by
  have h1 : Dyad.Lt y (pc.apply x) ↔ Dyad.Lt y (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) := Dyad.lt_congr (Dyad.eqv_refl y) (pc.apply_eqv_std x)
  rw [h1, Dyad.add_lt_iff_lt_sub]
  have h2 : Dyad.Lt (Dyad.sub y pc.offset) (Dyad.scale2 x pc.slope) ↔
            Dyad.Lt (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) (Dyad.scale2 (Dyad.scale2 x pc.slope) (-pc.slope)) :=
    (Dyad.scale2_lt_iff (-pc.slope)).symm
  rw [h2]; exact Dyad.lt_congr (Dyad.eqv_symm (pc.pullbackPt_eqv y)) (Dyad.scale2_scale2_neg x pc.slope)
theorem apply_le_iff_le_pullback (pc : MergedBitPiece) (x y : Dyad) :
    Dyad.Le (pc.apply x) y ↔ Dyad.Le x (pc.pullbackPt y) := by
  have h1 : Dyad.Le (pc.apply x) y ↔ Dyad.Le (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) y := Dyad.le_congr (pc.apply_eqv_std x) (Dyad.eqv_refl y)
  rw [h1, Dyad.add_le_iff_le_sub]
  have h2 : Dyad.Le (Dyad.scale2 x pc.slope) (Dyad.sub y pc.offset) ↔
            Dyad.Le (Dyad.scale2 (Dyad.scale2 x pc.slope) (-pc.slope)) (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) :=
    (Dyad.scale2_le_iff (-pc.slope)).symm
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
  unfold comp InDom; dsimp only; rw [Dyad.lt_maxD_iff, ← lt_apply_iff_pullback_lt]
  cases h1 : p1.hi <;> cases h2 : p2.hi
  · exact ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨⟨a, trivial⟩, b, trivial⟩, fun ⟨⟨a, _⟩, b, _⟩ => ⟨⟨a, b⟩, trivial⟩⟩
  · simp only [apply_le_iff_le_pullback, and_true]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  · simp only [and_true]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  · simp only [Dyad.le_minD_iff, apply_le_iff_le_pullback]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
theorem comp_apply_eqv (p1 p2 : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv ((comp p1 p2).apply x) (p2.apply (p1.apply x)) := by
  have hL := (comp p1 p2).apply_eqv_std x; have hR1 := p2.apply_eqv_std (p1.apply x)
  have hR2 := Dyad.add_congr (Dyad.scale2_congr p2.slope (p1.apply_eqv_std x)) (Dyad.eqv_refl p2.offset)
  have hR3 := Dyad.add_congr (Dyad.scale2_add_dyad (Dyad.scale2 x p1.slope) p1.offset p2.slope) (Dyad.eqv_refl p2.offset)
  have hR4 := Dyad.add_assoc (Dyad.scale2 (Dyad.scale2 x p1.slope) p2.slope) (Dyad.scale2 p1.offset p2.slope) p2.offset
  have hR5 := Dyad.add_congr (Dyad.scale2_scale2 x p1.slope p2.slope) (Dyad.eqv_refl (Dyad.add (Dyad.scale2 p1.offset p2.slope) p2.offset))
  have hoff : Dyad.Eqv (comp p1 p2).offset (Dyad.add (Dyad.scale2 p1.offset p2.slope) p2.offset) :=
    Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.eqv_refl _))
  have hL' := Dyad.eqv_trans hL (Dyad.add_congr (Dyad.eqv_refl _) hoff)
  have hR' := Dyad.eqv_trans hR1 (Dyad.eqv_trans hR2 (Dyad.eqv_trans hR3 (Dyad.eqv_trans hR4 hR5))); exact Dyad.eqv_trans hL' (Dyad.eqv_symm hR')
theorem comp_sound {p1 p2 : MergedBitPiece} {u v : DyadHomeo}
    (hs1 : p1.Sound u) (hs2 : p2.Sound v) : (comp p1 p2).Sound (DyadHomeo.comp u v) := by
  intro x hx; rcases (comp_inDom_iff p1 p2 x).mp hx with ⟨hx1, hx2⟩
  exact Dyad.eqv_trans (v.congr (hs1 x hx1)) (Dyad.eqv_trans (hs2 (p1.apply x) hx2) (Dyad.eqv_symm (comp_apply_eqv p1 p2 x)))
def liftPiece (pu : MergedBitPiece) : MergedBitPiece where
  lo := Dyad.maxD Dyad.one (Dyad.addOne pu.lo)
  hi := pu.hi.map Dyad.addOne
  slope := pu.slope
  offset := Dyad.addAlign (Dyad.subAlign Dyad.one (Dyad.scale2Align Dyad.one pu.slope)) pu.offset
theorem liftPiece_inDom_iff (pu : MergedBitPiece) (x : Dyad) :
    (liftPiece pu).InDom x ↔ Dyad.Lt Dyad.one x ∧ pu.InDom (Dyad.subOne x) := by
  unfold liftPiece InDom; dsimp only; rw [Dyad.lt_maxD_iff]
  have hlo : Dyad.Lt (Dyad.addOne pu.lo) x ↔ Dyad.Lt pu.lo (Dyad.subOne x) := by
    have h1 := Dyad.lt_congr (Dyad.addOne_eqv_add_one pu.lo) (Dyad.eqv_refl x); have h2 := Dyad.lt_congr (Dyad.eqv_refl pu.lo) (Dyad.subOne_eqv_sub_one x)
    rw [h1, h2]; unfold Dyad.Lt Dyad.add Dyad.sub Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]
    rw [Int.add_mul, Int.sub_mul, Int.mul_comm (2 ^ pu.lo.exp : Int) (2 ^ x.exp : Int)]
    exact ⟨fun h => by omega, fun h => by omega⟩
  rw [hlo]
  cases hhi : pu.hi with
  | none => exact ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨a, b, trivial⟩, fun ⟨a, b, _⟩ => ⟨⟨a, b⟩, trivial⟩⟩
  | some u =>
    simp only [Option.map_some]
    have hhi_iff : Dyad.Le x (Dyad.addOne u) ↔ Dyad.Le (Dyad.subOne x) u := by
      have h1 := Dyad.le_congr (Dyad.eqv_refl x) (Dyad.addOne_eqv_add_one u); have h2 := Dyad.le_congr (Dyad.subOne_eqv_sub_one x) (Dyad.eqv_refl u)
      rw [h1, h2]; unfold Dyad.Le Dyad.add Dyad.sub Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]
      rw [Int.add_mul, Int.sub_mul, Int.mul_comm (2 ^ u.exp : Int) (2 ^ x.exp : Int)]
      exact ⟨fun h => by omega, fun h => by omega⟩
    rw [hhi_iff]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
theorem liftPiece_apply_eqv (pu : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv ((liftPiece pu).apply x) (Dyad.addOne (pu.apply (Dyad.subOne x))) := by
  have h5 := Dyad.eqv_trans (Dyad.addOne_eqv_add_one (pu.apply (Dyad.subOne x)))
    (Dyad.add_congr (pu.apply_eqv_std (Dyad.subOne x)) (Dyad.eqv_refl Dyad.one))
  have hsc : Dyad.Eqv (Dyad.scale2 (Dyad.subOne x) pu.slope)
      (Dyad.sub (Dyad.scale2 x pu.slope) (Dyad.scale2 Dyad.one pu.slope)) :=
    Dyad.eqv_trans (Dyad.scale2_congr pu.slope (Dyad.subOne_eqv_sub_one x))
      (Dyad.scale2_sub_dyad x Dyad.one pu.slope)
  let hA := Dyad.scale2 x pu.slope; let hB := Dyad.scale2 Dyad.one pu.slope; let hC := pu.offset
  have halg : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub hA hB) hC) Dyad.one)
                       (Dyad.add hA (Dyad.add (Dyad.sub Dyad.one hB) hC)) := by
    have step1 : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub hA hB) hC) Dyad.one)
                          (Dyad.add (Dyad.add (Dyad.sub hA hB) Dyad.one) hC) :=
      Dyad.eqv_trans (Dyad.add_assoc _ _ _)
        (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _)) (Dyad.eqv_symm (Dyad.add_assoc _ _ _)))
    have step2 : Dyad.Eqv (Dyad.add (Dyad.sub hA hB) Dyad.one) (Dyad.add hA (Dyad.sub Dyad.one hB)) := by
      have hsum : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub hA hB) Dyad.one) hB)
                           (Dyad.add (Dyad.add hA (Dyad.sub Dyad.one hB)) hB) := by
        have pL : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub hA hB) Dyad.one) hB) (Dyad.add hA Dyad.one) := Dyad.eqv_trans (Dyad.add_assoc _ _ _)
            (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _)) (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _))
                (Dyad.add_congr (Dyad.add_sub_cancel hA hB) (Dyad.eqv_refl _))))
        have pR : Dyad.Eqv (Dyad.add (Dyad.add hA (Dyad.sub Dyad.one hB)) hB) (Dyad.add hA Dyad.one) := Dyad.eqv_trans (Dyad.add_assoc _ _ _)
            (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_sub_cancel Dyad.one hB))
        exact Dyad.eqv_trans pL (Dyad.eqv_symm pR)
      exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ hB))
        (Dyad.eqv_trans (Dyad.sub_congr hsum (Dyad.eqv_refl hB)) (Dyad.sub_add_cancel _ hB))
    exact Dyad.eqv_trans step1 (Dyad.eqv_trans (Dyad.add_congr step2 (Dyad.eqv_refl hC)) (Dyad.add_assoc _ _ _))
  have hL5 := Dyad.eqv_trans h5 (Dyad.add_congr (Dyad.add_congr hsc (Dyad.eqv_refl _)) (Dyad.eqv_refl _))
  have hoff : Dyad.Eqv (liftPiece pu).offset (Dyad.add (Dyad.sub Dyad.one (Dyad.scale2 Dyad.one pu.slope)) pu.offset) := Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _)
      (Dyad.add_congr (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _) (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2Align_eqv_scale2 _ _))) (Dyad.eqv_refl _))
  have hR := Dyad.eqv_trans ((liftPiece pu).apply_eqv_std x) (Dyad.add_congr (Dyad.eqv_refl _) hoff)
  exact Dyad.eqv_symm (Dyad.eqv_trans hL5 (Dyad.eqv_trans halg (Dyad.eqv_symm hR)))
theorem liftPiece_sound {pu : MergedBitPiece} {u : DyadHomeo}
    (hs : pu.Sound u) : (liftPiece pu).Sound (DyadHomeo.lift u) := by
  intro x hx; rcases (liftPiece_inDom_iff pu x).mp hx with ⟨hx1, hsub⟩; have h1 := DyadHomeo.lift_of_gt_one u hx1
  have h2 := Dyad.addOne_congr (hs (Dyad.subOne x) hsub); exact Dyad.eqv_trans (Dyad.eqv_trans h1 h2) (Dyad.eqv_symm (liftPiece_apply_eqv pu x))
def pieceId : MergedBitPiece := ⟨Dyad.zero, none, 0, Dyad.zero⟩
def pieceGenxLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 1, Dyad.zero⟩
def pieceGenxHigh : MergedBitPiece := ⟨Dyad.one, none, 0, Dyad.one⟩
def pieceGenXLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.two, -1, Dyad.zero⟩
def pieceGenXHigh : MergedBitPiece := ⟨Dyad.two, none, 0, Dyad.negOne⟩
def pieceLiftLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 0, Dyad.zero⟩
def pieceBFFirewall : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩
def pieceGenx (x : Dyad) : MergedBitPiece :=
  if Dyad.leb x Dyad.one then pieceGenxLow else pieceGenxHigh
def pieceGenX (x : Dyad) : MergedBitPiece :=
  if Dyad.leb x Dyad.two then pieceGenXLow else pieceGenXHigh
theorem pieceId_sound : pieceId.Sound DyadHomeo.id := by
  intro x _; refine Dyad.eqv_symm (Dyad.eqv_trans (pieceId.apply_eqv_std x) ?_); exact Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x)
theorem pieceGenxLow_sound : pieceGenxLow.Sound DyadHomeo.genx := by
  intro x hx; exact Dyad.eqv_trans (DyadHomeo.genx_of_le_one hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_one x))))
theorem pieceGenxHigh_sound : pieceGenxHigh.Sound DyadHomeo.genx := by
  intro x hx; have h1 := DyadHomeo.genx_of_gt_one hx.1; have h2 := Dyad.eqv_trans (pieceGenxHigh.apply_eqv_std x)
    (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl Dyad.one))
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_eqv_add_one x)) (Dyad.eqv_symm h2)
theorem pieceGenXLow_sound : pieceGenXLow.Sound DyadHomeo.genX := by
  intro x hx; exact Dyad.eqv_trans (DyadHomeo.genX_of_le_two hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))))
theorem pieceGenXHigh_sound : pieceGenXHigh.Sound DyadHomeo.genX := by
  intro x hx; have h1 := DyadHomeo.genX_of_gt_two hx.1; have h2 := Dyad.eqv_trans (pieceGenXHigh.apply_eqv_std x)
    (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl Dyad.negOne))
  have h3 : Dyad.Eqv (Dyad.subOne x) (Dyad.add x Dyad.negOne) := by
    unfold Dyad.Eqv Dyad.subOne Dyad.add Dyad.negOne; dsimp only; simp
    have hsub : x.num - (2 ^ x.exp : Int) = x.num + -(2 ^ x.exp : Int) := by omega
    rw [hsub]
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 h3) (Dyad.eqv_symm h2)
theorem pieceLiftLow_sound (u : DyadHomeo) : pieceLiftLow.Sound (DyadHomeo.lift u) := by
  intro x hx; exact Dyad.eqv_trans (DyadHomeo.lift_of_le_one u hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceLiftLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x))))
theorem pieceBFFirewall_sound (u : DyadHomeo) : pieceBFFirewall.Sound (DyadHomeo.betaFreeBridge u) := by
  intro x hx; exact Dyad.eqv_trans (DyadHomeo.betaFreeBridge_of_le_one u hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceBFFirewall.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))))
theorem pieceGenx_inDom {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : (pieceGenx x).InDom x := by
  unfold pieceGenx; cases h : Dyad.leb x Dyad.one
  · exact ⟨Dyad.leb_false_iff.mp h, trivial⟩
  · exact ⟨hx, Dyad.leb_true_iff.mp h⟩
theorem pieceGenx_sound (x : Dyad) : (pieceGenx x).Sound DyadHomeo.genx := by
  unfold pieceGenx; cases Dyad.leb x Dyad.one
  · exact pieceGenxHigh_sound
  · exact pieceGenxLow_sound
theorem pieceGenX_inDom {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : (pieceGenX x).InDom x := by
  unfold pieceGenX; cases h : Dyad.leb x Dyad.two
  · exact ⟨Dyad.leb_false_iff.mp h, trivial⟩
  · exact ⟨hx, Dyad.leb_true_iff.mp h⟩
theorem pieceGenX_sound (x : Dyad) : (pieceGenX x).Sound DyadHomeo.genX := by
  unfold pieceGenX; cases Dyad.leb x Dyad.two
  · exact pieceGenXHigh_sound
  · exact pieceGenXLow_sound

end MergedBitPiece
theorem genx_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (DyadHomeo.genx.fwd x) := by
  unfold DyadHomeo.genx; dsimp only
  cases Dyad.leb x Dyad.one
  · simp only [Bool.false_eq_true, ite_false, Dyad.Lt, Dyad.zero, Dyad.addOne] at hx ⊢
    have := Dyad.pow2_pos_int x.exp; omega
  · simp only [ite_true]
    have hd := Dyad.dbl_eqv_mul2 x; apply (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hd)).mp; unfold Dyad.Lt Dyad.zero at hx ⊢; dsimp only at hx ⊢; omega
theorem genX_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (DyadHomeo.genX.fwd x) := by
  unfold DyadHomeo.genX; dsimp only
  cases h : Dyad.leb x Dyad.two
  · have h2 := Dyad.leb_false_iff.mp h
    simp only [Bool.false_eq_true, ite_false, Dyad.Lt, Dyad.zero, Dyad.two, Dyad.subOne] at h2 ⊢; have := Dyad.pow2_pos_int x.exp; omega
  · simp only [ite_true, Dyad.Lt, Dyad.zero, Dyad.half] at hx ⊢; omega
theorem lift_pos {u : DyadHomeo} (hu : ∀ y, Dyad.Lt Dyad.zero y → Dyad.Lt Dyad.zero (u.fwd y))
    {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero ((DyadHomeo.lift u).fwd x) := by
  unfold DyadHomeo.lift; dsimp only
  cases h : Dyad.leb x Dyad.one
  · have h1 := Dyad.leb_false_iff.mp h
    have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at h1 ⊢; omega
    have hu_pos := hu (Dyad.subOne x) hsub_pos; simp only [Bool.false_eq_true, ite_false, Dyad.Lt, Dyad.zero, Dyad.addOne] at hu_pos ⊢
    have := Dyad.pow2_pos_int (u.fwd (Dyad.subOne x)).exp; omega
  · simp only [ite_true]; exact hx

-- =============================================================================
-- Executable `CompDAG` (`DAGGate`, `DAGWF`, `evalDAG`, `evalGate`, `runDAGQueries`)
-- =============================================================================
inductive DAGGate where
  | id
  | genx
  | genX
  | lift (u : Nat)
  | bfBridge (u : Nat)
  | nbBridge (u : Nat)
  | cat (u v : Nat)
  deriving DecidableEq, Repr
def DAGWF (dag : List DAGGate) : Prop := ∀ i : Nat, i < dag.length →
    match dag.getD i .id with
    | .id | .genx | .genX => True
    | .lift u | .bfBridge u | .nbBridge u => u < i
    | .cat u v => u < i ∧ v < i
def evalDAGAux (dag : List DAGGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, v =>
    match dag.getD v .id with
    | .id => DyadHomeo.id
    | .genx => DyadHomeo.genx
    | .genX => DyadHomeo.genX
    | .lift u => DyadHomeo.lift (evalDAGAux dag fuel u)
    | .bfBridge u => DyadHomeo.betaFreeBridge (evalDAGAux dag fuel u)
    | .nbBridge u => DyadHomeo.nativeBetaBridge (evalDAGAux dag fuel u)
    | .cat u w => DyadHomeo.comp (evalDAGAux dag fuel u) (evalDAGAux dag fuel w)
def evalDAG (dag : List DAGGate) (v : Nat) : DyadHomeo := evalDAGAux dag (v + 1) v
theorem evalDAGAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (f1 f2 v : Nat), v < dag.length → v < f1 → v < f2 →
      evalDAGAux dag f1 v = evalDAGAux dag f2 v := by
  intro f1
  induction f1 with
  | zero => intro _ v _ h1 _; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 v hv h1 h2
    cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf v hv; unfold evalDAGAux
      cases hg : dag.getD v .id with
      | id => rfl
      | genx => rfl
      | genX => rfl
      | lift u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih f2' u (Nat.lt_trans hgate hv) (by omega) (by omega)]
      | bfBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih f2' u (Nat.lt_trans hgate hv) (by omega) (by omega)]
      | nbBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih f2' u (Nat.lt_trans hgate hv) (by omega) (by omega)]
      | cat u w =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih f2' u (Nat.lt_trans hgate.1 hv) (by omega) (by omega), ih f2' w (Nat.lt_trans hgate.2 hv) (by omega) (by omega)]
theorem evalDAG_eq_of_lt_fuel {dag : List DAGGate} (hwf : DAGWF dag) {v fuel : Nat}
    (hv : v < dag.length) (hf : v < fuel) : evalDAGAux dag fuel v = evalDAG dag v :=
  evalDAGAux_fuel_irrel hwf fuel (v + 1) v hv hf (Nat.lt_succ_self v)
/-- Pure computational (zero-proof) forward evaluator proven identical to `(evalDAG dag v).fwd x`. -/
def evalDAGFwdAux (dag : List DAGGate) : Nat → Nat → Dyad → Dyad
  | 0, _, x => x
  | fuel + 1, v, x =>
    match dag.getD v .id with
    | .id => x
    | .genx => if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
    | .genX => if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
    | .lift u => if Dyad.leb x Dyad.one then x else Dyad.addOne (evalDAGFwdAux dag fuel u (Dyad.subOne x))
    | .bfBridge u =>
      let y := if Dyad.leb x Dyad.one then x else Dyad.addOne (evalDAGFwdAux dag fuel u (Dyad.subOne x))
      if Dyad.leb y Dyad.two then Dyad.half y else Dyad.subOne y
    | .nbBridge u => evalDAGFwdAux dag fuel u (if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x)
    | .cat u w => evalDAGFwdAux dag fuel w (evalDAGFwdAux dag fuel u x)
def evalDAGFwd (dag : List DAGGate) (v : Nat) (x : Dyad) : Dyad := evalDAGFwdAux dag (v + 1) v x
theorem evalDAGFwdAux_eq (dag : List DAGGate) :
    ∀ (fuel v : Nat) (x : Dyad), evalDAGFwdAux dag fuel v x = (evalDAGAux dag fuel v).fwd x
  | 0, _, _ => rfl
  | fuel + 1, v, x => by
    unfold evalDAGFwdAux evalDAGAux
    cases dag.getD v .id with
    | id | genx | genX => rfl
    | lift u => dsimp only [DyadHomeo.lift]; cases Dyad.leb x Dyad.one <;> simp only [ite_true, ite_false, Bool.false_eq_true, evalDAGFwdAux_eq]
    | bfBridge u => dsimp only [DyadHomeo.betaFreeBridge, DyadHomeo.comp, DyadHomeo.lift, DyadHomeo.genX]; cases Dyad.leb x Dyad.one <;> simp only [ite_true, ite_false, Bool.false_eq_true, evalDAGFwdAux_eq]
    | nbBridge u => dsimp only [DyadHomeo.nativeBetaBridge, DyadHomeo.comp, DyadHomeo.genX]; rw [evalDAGFwdAux_eq]
    | cat u w => dsimp only [DyadHomeo.comp]; rw [evalDAGFwdAux_eq, evalDAGFwdAux_eq]
theorem evalDAGFwd_eq (dag : List DAGGate) (v : Nat) (x : Dyad) :
    evalDAGFwd dag v x = (evalDAG dag v).fwd x := evalDAGFwdAux_eq dag (v + 1) v x
theorem evalDAG_pos {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel →
      ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero ((evalDAGAux dag fuel v).fwd x) := by
  intro fuel
  induction fuel with
  | zero => intro v _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf x hx; have hgate := hwf v hv; unfold evalDAGAux
    cases hg : dag.getD v .id with
    | id => exact hx
    | genx => exact genx_pos hx
    | genX => exact genX_pos hx
    | lift u =>
      rw [hg] at hgate
      exact lift_pos (fun y hy => ih u (Nat.lt_trans hgate hv) (by omega) y hy) hx
    | bfBridge u =>
      rw [hg] at hgate
      exact genX_pos (lift_pos (fun y hy => ih u (Nat.lt_trans hgate hv) (by omega) y hy) hx)
    | nbBridge u =>
      rw [hg] at hgate
      exact ih u (Nat.lt_trans hgate hv) (by omega) _ (genX_pos hx)
    | cat u w =>
      rw [hg] at hgate
      exact ih w (Nat.lt_trans hgate.2 hv) (by omega) _ (ih u (Nat.lt_trans hgate.1 hv) (by omega) x hx)
theorem evalDAG_pos_direct {dag : List DAGGate} (hwf : DAGWF dag) {v : Nat} (hv : v < dag.length)
    {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero ((evalDAG dag v).fwd x) :=
  evalDAG_pos hwf (v + 1) v hv (Nat.lt_succ_self v) x hx
theorem evalDAG_strictMono {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel → ∀ {x y : Dyad}, Dyad.Lt Dyad.zero x → Dyad.Lt x y →
        Dyad.Lt ((evalDAGAux dag fuel v).fwd x) ((evalDAGAux dag fuel v).fwd y) := by
  intro fuel
  induction fuel with
  | zero => intro v _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf x y hx hxy; have hgate := hwf v hv; unfold evalDAGAux
    cases hg : dag.getD v .id with
    | id => exact hxy
    | genx => exact DyadHomeo.genx_strictMono hxy
    | genX => exact DyadHomeo.genX_strictMono hxy
    | lift u =>
      rw [hg] at hgate; have hu_lt := Nat.lt_trans hgate hv; exact DyadHomeo.lift_strictMono
        (fun z hz => evalDAG_pos hwf f u hu_lt (by omega) z hz)
        (fun ha hab => ih u hu_lt (by omega) ha hab) hx hxy
    | bfBridge u =>
      rw [hg] at hgate; have hu_lt := Nat.lt_trans hgate hv
      exact DyadHomeo.genX_strictMono (DyadHomeo.lift_strictMono (fun z hz => evalDAG_pos hwf f u hu_lt (by omega) z hz)
        (fun ha hab => ih u hu_lt (by omega) ha hab) hx hxy)
    | nbBridge u =>
      rw [hg] at hgate; have hu_lt := Nat.lt_trans hgate hv
      exact ih u hu_lt (by omega) (genX_pos hx) (DyadHomeo.genX_strictMono hxy)
    | cat u w =>
      rw [hg] at hgate; have hu_lt := Nat.lt_trans hgate.1 hv; have hw_lt := Nat.lt_trans hgate.2 hv
      exact ih w hw_lt (by omega) (evalDAG_pos hwf f u hu_lt (by omega) x hx)
        (ih u hu_lt (by omega) hx hxy)
theorem evalDAG_strictMono_direct {dag : List DAGGate} (hwf : DAGWF dag) {v : Nat} (hv : v < dag.length)
    {x y : Dyad} (hx : Dyad.Lt Dyad.zero x) (hxy : Dyad.Lt x y) :
    Dyad.Lt ((evalDAG dag v).fwd x) ((evalDAG dag v).fwd y) :=
  evalDAG_strictMono hwf (v + 1) v hv (Nat.lt_succ_self v) hx hxy
abbrev DAGCache := Nat → List MergedBitPiece
def emptyCache : DAGCache := fun _ => []
def insertAt (c : DAGCache) (v : Nat) (pc : MergedBitPiece) : DAGCache := fun i => if i = v then pc :: c i else c i
def sumWidths (c : DAGCache) : Nat → Nat
  | 0 => 0
  | n + 1 => sumWidths c n + (c n).length
def maxWidth (c : DAGCache) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.max (maxWidth c n) (c n).length
theorem width_le_maxWidth (c : DAGCache) :
    ∀ (S v : Nat), v < S → (c v).length ≤ maxWidth c S
  | 0, _, hv => by omega
  | n + 1, v, hv => by
    unfold maxWidth
    by_cases heq : v = n
    · subst heq; exact Nat.le_max_right _ _
    · exact Nat.le_trans (width_le_maxWidth c n v (by omega)) (Nat.le_max_left _ _)
theorem maxWidth_le_of_all_le (c : DAGCache) (B : Nat) :
    ∀ S : Nat, (∀ v, v < S → (c v).length ≤ B) → maxWidth c S ≤ B
  | 0, _ => Nat.zero_le B
  | n + 1, h => by
    unfold maxWidth
    exact Nat.max_le.mpr ⟨maxWidth_le_of_all_le c B n (fun v hv => h v (by omega)), h n (Nat.lt_succ_self n)⟩
theorem sumWidths_le_mul_maxWidth (c : DAGCache) :
    ∀ S : Nat, sumWidths c S ≤ S * maxWidth c S
  | 0 => by simp [sumWidths]
  | n + 1 => by
    have ih := sumWidths_le_mul_maxWidth c n; have h1 : maxWidth c n ≤ maxWidth c (n + 1) := Nat.le_max_left _ _
    have h2 : (c n).length ≤ maxWidth c (n + 1) := Nat.le_max_right _ _; have h3 : n * maxWidth c n ≤ n * maxWidth c (n + 1) := Nat.mul_le_mul_left n h1
    have h4 : (n + 1) * maxWidth c (n + 1) = n * maxWidth c (n + 1) + maxWidth c (n + 1) := Nat.succ_mul _ _; unfold sumWidths; omega
theorem sumWidths_insertAt (c : DAGCache) (v : Nat) (pc : MergedBitPiece) :
    ∀ S : Nat, v < S → sumWidths (insertAt c v pc) S = sumWidths c S + 1 := by
  intro S
  induction S with
  | zero => intro hv; omega
  | succ n ih =>
    intro hv; unfold sumWidths
    by_cases hvn : v = n
    · subst hvn
      have aux : ∀ k, k ≤ v → sumWidths (insertAt c v pc) k = sumWidths c k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm; unfold sumWidths
          have hne : m ≠ v := by omega
          have hm_eq : insertAt c v pc m = c m := by unfold insertAt; simp [hne]
          rw [hm_eq, ihm (by omega)]
      have hpre := aux v (Nat.le_refl v)
      have hcur : (insertAt c v pc v).length = (c v).length + 1 := by simp [insertAt]
      rw [hpre, hcur]; omega
    · have hne : n ≠ v := fun h => hvn h.symm
      have hcur : insertAt c v pc n = c n := by simp [insertAt, hne]
      rw [ih (by omega), hcur]; omega
theorem sumWidths_empty (S : Nat) : sumWidths emptyCache S = 0 := by
  induction S with | zero => rfl | succ n ih => simp [sumWidths, emptyCache, ih]
theorem maxWidth_empty (S : Nat) : maxWidth emptyCache S = 0 := by
  induction S with | zero => rfl | succ n ih => simp [maxWidth, emptyCache, ih]
def CacheMono (c1 c2 : DAGCache) : Prop := ∀ i : Nat, (c1 i).length ≤ (c2 i).length
def CacheSub (c1 c2 : DAGCache) : Prop := ∀ i : Nat, ∀ pc ∈ c1 i, pc ∈ c2 i
theorem cacheMono_refl (c : DAGCache) : CacheMono c c := fun _ => Nat.le_refl _
theorem cacheMono_trans {c1 c2 c3 : DAGCache} (h1 : CacheMono c1 c2) (h2 : CacheMono c2 c3) :
    CacheMono c1 c3 := fun i => Nat.le_trans (h1 i) (h2 i)
theorem cacheMono_insertAt (c : DAGCache) (v : Nat) (pc : MergedBitPiece) :
    CacheMono c (insertAt c v pc) := by intro i; unfold insertAt; by_cases h : i = v <;> simp [h]
theorem cacheSub_refl (c : DAGCache) : CacheSub c c := fun _ _ h => h
theorem cacheSub_trans {c1 c2 c3 : DAGCache} (h1 : CacheSub c1 c2) (h2 : CacheSub c2 c3) :
    CacheSub c1 c3 := fun i pc hm => h2 i pc (h1 i pc hm)
theorem cacheSub_insertAt (c : DAGCache) (v : Nat) (pc : MergedBitPiece) :
    CacheSub c (insertAt c v pc) := by
  intro i q hm; unfold insertAt
  by_cases h : i = v
  · subst h; simp only [ite_true, List.mem_cons]; exact Or.inr hm
  · simp only [h, ite_false]; exact hm
theorem maxWidth_mono {c1 c2 : DAGCache} (hm : CacheMono c1 c2) :
    ∀ S : Nat, maxWidth c1 S ≤ maxWidth c2 S := by
  intro S
  induction S with
  | zero => exact Nat.le_refl 0
  | succ n ih => unfold maxWidth; exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_trans (hm n) (Nat.le_max_right _ _)⟩
def findCoveringPiece : List MergedBitPiece → Dyad → Option MergedBitPiece
  | [], _ => none
  | pc :: rest, x => if pc.inDomBool x then some pc else findCoveringPiece rest x
theorem findCoveringPiece_spec {tbl : List MergedBitPiece} {x : Dyad} {pc : MergedBitPiece}
    (h : findCoveringPiece tbl x = some pc) : pc ∈ tbl ∧ pc.InDom x := by
  induction tbl with
  | nil => simp [findCoveringPiece] at h
  | cons p rest ih =>
    unfold findCoveringPiece at h
    cases hb : p.inDomBool x with
    | true => rw [hb] at h; simp only [ite_true, Option.some.injEq] at h; subst h; exact ⟨List.Mem.head _, (p.inDomBool_true_iff x).mp hb⟩
    | false => rw [hb] at h; simp only [Bool.false_eq_true, ite_false] at h; rcases ih h with ⟨hm, hd⟩; exact ⟨List.Mem.tail _ hm, hd⟩
theorem findCoveringPiece_none_iff {tbl : List MergedBitPiece} {x : Dyad} :
    findCoveringPiece tbl x = none ↔ ∀ pc ∈ tbl, ¬ pc.InDom x := by
  induction tbl with
  | nil => refine ⟨(fun _ _ hm => by cases hm), fun _ => rfl⟩
  | cons p rest ih =>
    unfold findCoveringPiece
    cases hb : p.inDomBool x with
    | true =>
      simp only [ite_true]
      refine ⟨(fun h => by cases h), fun hall => ?_⟩
      exact False.elim (hall p (List.Mem.head _) ((p.inDomBool_true_iff x).mp hb))
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hnp : ¬ p.InDom x := fun hd => by
        have ht := (p.inDomBool_true_iff x).mpr hd; rw [hb] at ht; cases ht
      rw [ih]
      refine ⟨fun hrest pc hmem => ?_, fun hall pc hmem => hall pc (List.Mem.tail _ hmem)⟩
      cases hmem with
      | head => exact hnp
      | tail _ ht => exact hrest pc ht
def CacheSound (dag : List DAGGate) (c : DAGCache) : Prop := ∀ v : Nat, v < dag.length → ∀ pc ∈ c v, pc.Sound (evalDAG dag v)
theorem cacheSound_empty (dag : List DAGGate) : CacheSound dag emptyCache := by intro _ _ _ h; cases h
theorem cacheSound_insertAt {dag : List DAGGate} {c : DAGCache} {v : Nat} {pc : MergedBitPiece}
    (hc : CacheSound dag c) (hp : pc.Sound (evalDAG dag v)) : CacheSound dag (insertAt c v pc) := by
  intro w hw p hmem; unfold insertAt at hmem
  by_cases h : w = v
  · subst h; simp only [ite_true, List.mem_cons] at hmem
    cases hmem with | inl heq => subst heq; exact hp | inr htail => exact hc w hw p htail
  · simp only [h, ite_false] at hmem; exact hc w hw p hmem
def CacheNoDup (c : DAGCache) : Prop := ∀ i : Nat, (c i).Nodup
theorem cacheNoDup_empty : CacheNoDup emptyCache := fun _ => List.nodup_nil
theorem cacheNoDup_insertAt {c : DAGCache} {v : Nat} {pc : MergedBitPiece}
    (hnd : CacheNoDup c) (hnot : pc ∉ c v) : CacheNoDup (insertAt c v pc) := by
  intro i; unfold insertAt
  by_cases h : i = v
  · subst h; simp only [ite_true]; exact List.nodup_cons.mpr ⟨hnot, hnd i⟩
  · simp only [h, ite_false]; exact hnd i
structure EvalRes where
  piece  : MergedBitPiece
  out    : Dyad
  cache  : DAGCache
  misses : Nat
  calls  : Nat
  ramOps : Nat
def evalGate (dag : List DAGGate) (C0 : Nat) : Nat → DAGCache → Nat → Dyad → EvalRes
  | 0, c, _, x => ⟨MergedBitPiece.pieceId, x, c, 0, 1, C0⟩
  | fuel + 1, c, v, x =>
    let scanCost := (c v).length + C0
    match findCoveringPiece (c v) x with
    | some pc => ⟨pc, pc.apply x, c, 0, 1, scanCost⟩
    | none =>
      match dag.getD v .id with
      | .id =>
        let pc := MergedBitPiece.pieceId
        ⟨pc, pc.apply x, insertAt c v pc, 1, 1, scanCost⟩
      | .genx =>
        let pc := MergedBitPiece.pieceGenx x
        ⟨pc, pc.apply x, insertAt c v pc, 1, 1, scanCost⟩
      | .genX =>
        let pc := MergedBitPiece.pieceGenX x
        ⟨pc, pc.apply x, insertAt c v pc, 1, 1, scanCost⟩
      | .lift u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceLiftLow
          ⟨pc, pc.apply x, insertAt c v pc, 1, 1, scanCost⟩
        else
          let r1 := evalGate dag C0 fuel c u (Dyad.subOne x); let pc := MergedBitPiece.liftPiece r1.piece
          ⟨pc, pc.apply x, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .bfBridge u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceBFFirewall
          ⟨pc, pc.apply x, insertAt c v pc, 1, 1, scanCost⟩
        else
          let r1 := evalGate dag C0 fuel c u (Dyad.subOne x); let pLift := MergedBitPiece.liftPiece r1.piece; let y1 := pLift.apply x
          let pX := MergedBitPiece.pieceGenX y1; let pc := MergedBitPiece.comp pLift pX
          ⟨pc, pc.apply x, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .nbBridge u =>
        let pX := MergedBitPiece.pieceGenX x; let y1 := pX.apply x; let r1 := evalGate dag C0 fuel c u y1; let pc := MergedBitPiece.comp pX r1.piece
        ⟨pc, pc.apply x, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .cat u w =>
        let r1 := evalGate dag C0 fuel c u x; let r2 := evalGate dag C0 fuel r1.cache w r1.out; let pc := MergedBitPiece.comp r1.piece r2.piece
        ⟨pc, pc.apply x, insertAt r2.cache v pc, r1.misses + r2.misses + 1, r1.calls + r2.calls + 1, scanCost + r1.ramOps + r2.ramOps⟩
theorem evalGate_preserves_gt {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v w : Nat) (x : Dyad),
      v < dag.length → v < fuel → v < w → (evalGate dag C0 fuel c v x).cache w = c w := by
  intro fuel
  induction fuel with
  | zero => intro _ v _ _ _ hf _; exact False.elim (by omega)
  | succ f ih =>
    intro c v w x hv hf hvw; have hgate := hwf v hv; unfold evalGate; dsimp only
    cases findCoveringPiece (c v) x with
    | some _ => rfl
    | none =>
      dsimp only
      have hne : w ≠ v := by omega
      cases hg : dag.getD v .id with
      | id => simp [insertAt, hne]
      | genx => simp [insertAt, hne]
      | genX => simp [insertAt, hne]
      | lift u =>
        rw [hg] at hgate
        cases Dyad.leb x Dyad.one with
        | true => simp [insertAt, hne]
        | false =>
          simp only [Bool.false_eq_true, ite_false, insertAt, hne, ite_false]
          exact ih c u w (Dyad.subOne x) (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvw)
      | bfBridge u =>
        rw [hg] at hgate
        cases Dyad.leb x Dyad.one with
        | true => simp [insertAt, hne]
        | false =>
          simp only [Bool.false_eq_true, ite_false, insertAt, hne, ite_false]
          exact ih c u w (Dyad.subOne x) (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvw)
      | nbBridge u =>
        rw [hg] at hgate; simp only [insertAt, hne, ite_false]
        exact ih c u w _ (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvw)
      | cat u z =>
        rw [hg] at hgate; simp only [insertAt, hne, ite_false]
        have h1 := ih c u w x (Nat.lt_trans hgate.1 hv) (by omega) (Nat.lt_trans hgate.1 hvw)
        have h2 := ih (evalGate dag C0 f c u x).cache z w (evalGate dag C0 f c u x).out
          (Nat.lt_trans hgate.2 hv) (by omega) (Nat.lt_trans hgate.2 hvw)
        rw [h2, h1]
theorem evalGate_spec {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad), v < dag.length → v < fuel → Dyad.Lt Dyad.zero x → CacheSound dag c → CacheNoDup c →
      let r := evalGate dag C0 fuel c v x
      r.piece.Sound (evalDAG dag v) ∧
      r.piece.InDom x ∧
      Dyad.Eqv r.out ((evalDAG dag v).fwd x) ∧
      CacheSound dag r.cache ∧
      CacheMono c r.cache ∧
      CacheSub c r.cache ∧
      CacheNoDup r.cache ∧
      r.misses + sumWidths c dag.length = sumWidths r.cache dag.length ∧
      r.calls ≤ 1 + 2 * r.misses ∧
      r.ramOps ≤ r.calls * (maxWidth r.cache dag.length + C0) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x hv hf hx hc hnd; have hgate := hwf v hv; have hdagEq : evalDAG dag v = evalDAGAux dag (f + 1) v := (evalDAG_eq_of_lt_fuel hwf hv hf).symm
    have hscan_le : ∀ c', CacheMono c c' → (c v).length + C0 ≤ maxWidth c' dag.length + C0 := fun c' hm => by
      have h1 := width_le_maxWidth c dag.length v hv; have h2 := maxWidth_mono hm dag.length; omega
    unfold evalGate; dsimp only
    cases hfind : findCoveringPiece (c v) x with
    | some pc =>
      dsimp only; rcases findCoveringPiece_spec hfind with ⟨hmem, hdom⟩; have hps : pc.Sound (evalDAG dag v) := hc v hv pc hmem
      have hle := width_le_maxWidth c dag.length v hv
      refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), hc, cacheMono_refl c, cacheSub_refl c, hnd,
        by omega, by omega, ?_⟩
      simp only [Nat.one_mul]; omega
    | none =>
      dsimp only; have hnone := findCoveringPiece_none_iff.mp hfind
      cases hg : dag.getD v .id with
      | id =>
        dsimp only
        have hsem : evalDAG dag v = DyadHomeo.id := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have hps : MergedBitPiece.pieceId.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceId_sound
        have hdom : MergedBitPiece.pieceId.InDom x := ⟨hx, trivial⟩; have hnot : MergedBitPiece.pieceId ∉ c v := fun hm => hnone _ hm hdom
        have hm := cacheMono_insertAt c v MergedBitPiece.pieceId; have hsum := sumWidths_insertAt c v MergedBitPiece.pieceId dag.length hv; have hsc := hscan_le _ hm
        refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm, cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
        simp only [Nat.one_mul]; omega
      | genx =>
        dsimp only
        have hsem : evalDAG dag v = DyadHomeo.genx := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have hps : (MergedBitPiece.pieceGenx x).Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceGenx_sound x
        have hdom := MergedBitPiece.pieceGenx_inDom hx; have hnot : MergedBitPiece.pieceGenx x ∉ c v := fun hm => hnone _ hm hdom
        have hm := cacheMono_insertAt c v (MergedBitPiece.pieceGenx x)
        have hsum := sumWidths_insertAt c v (MergedBitPiece.pieceGenx x) dag.length hv; have hsc := hscan_le _ hm
        refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm, cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
        simp only [Nat.one_mul]; omega
      | genX =>
        dsimp only
        have hsem : evalDAG dag v = DyadHomeo.genX := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have hps : (MergedBitPiece.pieceGenX x).Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceGenX_sound x
        have hdom := MergedBitPiece.pieceGenX_inDom hx; have hnot : MergedBitPiece.pieceGenX x ∉ c v := fun hm => hnone _ hm hdom
        have hm := cacheMono_insertAt c v (MergedBitPiece.pieceGenX x)
        have hsum := sumWidths_insertAt c v (MergedBitPiece.pieceGenX x) dag.length hv; have hsc := hscan_le _ hm
        refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm, cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
        simp only [Nat.one_mul]; omega
      | lift u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt : u < dag.length := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.lift (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hps : MergedBitPiece.pieceLiftLow.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceLiftLow_sound _
          have hdom : MergedBitPiece.pieceLiftLow.InDom x := ⟨hx, Dyad.leb_true_iff.mp hleb⟩
          have hnot : MergedBitPiece.pieceLiftLow ∉ c v := fun hm => hnone _ hm hdom
          have hm := cacheMono_insertAt c v MergedBitPiece.pieceLiftLow
          have hsum := sumWidths_insertAt c v MergedBitPiece.pieceLiftLow dag.length hv; have hsc := hscan_le _ hm
          refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm,
            cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
          simp only [Nat.one_mul]; omega
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
          have hih := ih c u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd; have hpres := evalGate_preserves_gt hwf C0 f c u v (Dyad.subOne x) hu_lt hu_f hgate
          generalize hr1eq : evalGate dag C0 f c u (Dyad.subOne x) = r1 at hih hpres ⊢
          rcases hih with ⟨hp1, hd1, _, hc1, hm1, hsub1, hnd1, hsum1, hcalls1, hram1⟩; let pc := MergedBitPiece.liftPiece r1.piece
          have hps : pc.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.liftPiece_sound hp1
          have hdom : pc.InDom x := (MergedBitPiece.liftPiece_inDom_iff r1.piece x).mpr ⟨hx1, hd1⟩
          have hnot : pc ∉ r1.cache v := by rw [hpres]; exact fun hm => hnone _ hm hdom
          have hm_ins := cacheMono_insertAt r1.cache v pc; have hm := cacheMono_trans hm1 hm_ins
          have hsum2 := sumWidths_insertAt r1.cache v pc dag.length hv; have hWmono := maxWidth_mono hm_ins dag.length
          have hram1' : r1.ramOps ≤ r1.calls * (maxWidth (insertAt r1.cache v pc) dag.length + C0) := Nat.le_trans hram1 (Nat.mul_le_mul_left r1.calls (by omega))
          have hsc := hscan_le _ hm
          refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc1 hps, hm,
            cacheSub_trans hsub1 (cacheSub_insertAt r1.cache v pc), cacheNoDup_insertAt hnd1 hnot,
            ?_, ?_, ?_⟩
          · dsimp only [pc] at hsum2 ⊢; omega
          · omega
          · dsimp only [pc] at hram1' hsc ⊢
            have hmul : (r1.calls + 1) * (maxWidth (insertAt r1.cache v (MergedBitPiece.liftPiece r1.piece)) dag.length + C0) =
                r1.calls * (maxWidth (insertAt r1.cache v (MergedBitPiece.liftPiece r1.piece)) dag.length + C0) +
                (maxWidth (insertAt r1.cache v (MergedBitPiece.liftPiece r1.piece)) dag.length + C0) := Nat.succ_mul _ _
            omega
      | bfBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt : u < dag.length := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.betaFreeBridge (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hps : MergedBitPiece.pieceBFFirewall.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceBFFirewall_sound _
          have hdom : MergedBitPiece.pieceBFFirewall.InDom x := ⟨hx, Dyad.leb_true_iff.mp hleb⟩
          have hnot : MergedBitPiece.pieceBFFirewall ∉ c v := fun hm => hnone _ hm hdom
          have hm := cacheMono_insertAt c v MergedBitPiece.pieceBFFirewall
          have hsum := sumWidths_insertAt c v MergedBitPiece.pieceBFFirewall dag.length hv; have hsc := hscan_le _ hm
          refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm,
            cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
          simp only [Nat.one_mul]; omega
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
          have hih := ih c u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd; have hpres := evalGate_preserves_gt hwf C0 f c u v (Dyad.subOne x) hu_lt hu_f hgate
          generalize hr1eq : evalGate dag C0 f c u (Dyad.subOne x) = r1 at hih hpres ⊢
          rcases hih with ⟨hp1, hd1, _, hc1, hm1, hsub1, hnd1, hsum1, hcalls1, hram1⟩
          let pLift := MergedBitPiece.liftPiece r1.piece; let y1 := pLift.apply x; let pX := MergedBitPiece.pieceGenX y1; let pc := MergedBitPiece.comp pLift pX
          have hpLift_s : pLift.Sound (DyadHomeo.lift (evalDAG dag u)) := MergedBitPiece.liftPiece_sound hp1
          have hpLift_d : pLift.InDom x := (MergedBitPiece.liftPiece_inDom_iff r1.piece x).mpr ⟨hx1, hd1⟩
          have hy1_eqv : Dyad.Eqv ((DyadHomeo.lift (evalDAG dag u)).fwd x) y1 := hpLift_s x hpLift_d
          have hy1_pos : Dyad.Lt Dyad.zero y1 := by
            have hupos : ∀ z, Dyad.Lt Dyad.zero z → Dyad.Lt Dyad.zero ((evalDAG dag u).fwd z) := fun z hz => by
              rw [← evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]; exact evalDAG_pos hwf f u hu_lt hu_f z hz
            exact (Dyad.lt_congr (Dyad.eqv_refl _) hy1_eqv).mp (lift_pos hupos hx)
          have hps : pc.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.comp_sound hpLift_s (MergedBitPiece.pieceGenX_sound y1)
          have hdom : pc.InDom x := (MergedBitPiece.comp_inDom_iff pLift pX x).mpr ⟨hpLift_d, MergedBitPiece.pieceGenX_inDom hy1_pos⟩
          have hnot : pc ∉ r1.cache v := by rw [hpres]; exact fun hm => hnone _ hm hdom
          have hm_ins := cacheMono_insertAt r1.cache v pc; have hm := cacheMono_trans hm1 hm_ins
          have hsum2 := sumWidths_insertAt r1.cache v pc dag.length hv; have hWmono := maxWidth_mono hm_ins dag.length
          have hram1' : r1.ramOps ≤ r1.calls * (maxWidth (insertAt r1.cache v pc) dag.length + C0) := Nat.le_trans hram1 (Nat.mul_le_mul_left r1.calls (by omega))
          have hsc := hscan_le _ hm
          refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc1 hps, hm,
            cacheSub_trans hsub1 (cacheSub_insertAt r1.cache v pc), cacheNoDup_insertAt hnd1 hnot,
            ?_, ?_, ?_⟩
          · dsimp only [pc, pLift, pX, y1] at hsum2 ⊢; omega
          · omega
          · dsimp only [pc, pLift, pX, y1] at hram1' hsc ⊢
            have hmul : (r1.calls + 1) * (maxWidth (insertAt r1.cache v (MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x)))) dag.length + C0) =
                r1.calls * (maxWidth (insertAt r1.cache v (MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x)))) dag.length + C0) +
                (maxWidth (insertAt r1.cache v (MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x)))) dag.length + C0) := Nat.succ_mul _ _
            omega
      | nbBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt : u < dag.length := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.nativeBetaBridge (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]
        let pX := MergedBitPiece.pieceGenX x; let y1 := pX.apply x; have hpX_s := MergedBitPiece.pieceGenX_sound x; have hpX_d := MergedBitPiece.pieceGenX_inDom hx
        have hy1_pos : Dyad.Lt Dyad.zero y1 := (Dyad.lt_congr (Dyad.eqv_refl _) (hpX_s x hpX_d)).mp (genX_pos hx)
        have hih := ih c u y1 hu_lt hu_f hy1_pos hc hnd; have hpres := evalGate_preserves_gt hwf C0 f c u v y1 hu_lt hu_f hgate
        generalize hr1eq : evalGate dag C0 f c u ((MergedBitPiece.pieceGenX x).apply x) = r1 at hih hpres ⊢
        rcases hih with ⟨hp1, hd1, _, hc1, hm1, hsub1, hnd1, hsum1, hcalls1, hram1⟩; let pc := MergedBitPiece.comp pX r1.piece
        have hps : pc.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.comp_sound hpX_s hp1
        have hdom : pc.InDom x := (MergedBitPiece.comp_inDom_iff pX r1.piece x).mpr ⟨hpX_d, hd1⟩
        have hnot : pc ∉ r1.cache v := by rw [hpres]; exact fun hm => hnone _ hm hdom
        have hm_ins := cacheMono_insertAt r1.cache v pc; have hm := cacheMono_trans hm1 hm_ins
        have hsum2 := sumWidths_insertAt r1.cache v pc dag.length hv; have hWmono := maxWidth_mono hm_ins dag.length
        have hram1' : r1.ramOps ≤ r1.calls * (maxWidth (insertAt r1.cache v pc) dag.length + C0) := Nat.le_trans hram1 (Nat.mul_le_mul_left r1.calls (by omega))
        have hsc := hscan_le _ hm
        refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc1 hps, hm,
          cacheSub_trans hsub1 (cacheSub_insertAt r1.cache v pc), cacheNoDup_insertAt hnd1 hnot,
          ?_, ?_, ?_⟩
        · dsimp only [pc, pX] at hsum2 ⊢; omega
        · omega
        · dsimp only [pc, pX] at hram1' hsc ⊢
          have hmul : (r1.calls + 1) * (maxWidth (insertAt r1.cache v (MergedBitPiece.comp (MergedBitPiece.pieceGenX x) r1.piece)) dag.length + C0) =
              r1.calls * (maxWidth (insertAt r1.cache v (MergedBitPiece.comp (MergedBitPiece.pieceGenX x) r1.piece)) dag.length + C0) +
              (maxWidth (insertAt r1.cache v (MergedBitPiece.comp (MergedBitPiece.pieceGenX x) r1.piece)) dag.length + C0) := Nat.succ_mul _ _
          omega
      | cat u w =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt : u < dag.length := Nat.lt_trans hgate.1 hv; have hw_lt : w < dag.length := Nat.lt_trans hgate.2 hv
        have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f, evalDAG_eq_of_lt_fuel hwf hw_lt hw_f]
        have hih1 := ih c u x hu_lt hu_f hx hc hnd; have hpres1 := evalGate_preserves_gt hwf C0 f c u v x hu_lt hu_f hgate.1
        generalize hr1eq : evalGate dag C0 f c u x = r1 at hih1 hpres1 ⊢
        rcases hih1 with ⟨hp1, hd1, hout1, hc1, hm1, hsub1, hnd1, hsum1, hcalls1, hram1⟩
        have hy1_pos : Dyad.Lt Dyad.zero r1.out := by
          have hupos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd x) := by
            rw [← evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]; exact evalDAG_pos hwf f u hu_lt hu_f x hx
          exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout1)).mp hupos
        have hih2 := ih r1.cache w r1.out hw_lt hw_f hy1_pos hc1 hnd1; have hpres2 := evalGate_preserves_gt hwf C0 f r1.cache w v r1.out hw_lt hw_f hgate.2
        generalize hr2eq : evalGate dag C0 f r1.cache w r1.out = r2 at hih2 hpres2 ⊢
        rcases hih2 with ⟨hp2, hd2, _, hc2, hm2, hsub2, hnd2, hsum2, hcalls2, hram2⟩; let pc := MergedBitPiece.comp r1.piece r2.piece
        have hps : pc.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.comp_sound hp1 hp2
        have hout1_eqv : Dyad.Eqv r1.out (r1.piece.apply x) := Dyad.eqv_trans hout1 (hp1 x hd1)
        have hd2' : r2.piece.InDom (r1.piece.apply x) := (r2.piece.inDom_congr hout1_eqv).mp hd2
        have hdom : pc.InDom x := (MergedBitPiece.comp_inDom_iff r1.piece r2.piece x).mpr ⟨hd1, hd2'⟩
        have hnot : pc ∉ r2.cache v := by rw [hpres2, hpres1]; exact fun hm => hnone _ hm hdom
        have hm_ins := cacheMono_insertAt r2.cache v pc; have hm12 := cacheMono_trans hm1 hm2; have hm := cacheMono_trans hm12 hm_ins
        have hsum3 := sumWidths_insertAt r2.cache v pc dag.length hv; have hW1 := maxWidth_mono (cacheMono_trans hm2 hm_ins) dag.length
        have hW2 := maxWidth_mono hm_ins dag.length
        have hram1' : r1.ramOps ≤ r1.calls * (maxWidth (insertAt r2.cache v pc) dag.length + C0) := Nat.le_trans hram1 (Nat.mul_le_mul_left r1.calls (by omega))
        have hram2' : r2.ramOps ≤ r2.calls * (maxWidth (insertAt r2.cache v pc) dag.length + C0) := Nat.le_trans hram2 (Nat.mul_le_mul_left r2.calls (by omega))
        have hsc := hscan_le _ hm
        refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc2 hps, hm,
          cacheSub_trans (cacheSub_trans hsub1 hsub2) (cacheSub_insertAt r2.cache v pc),
          cacheNoDup_insertAt hnd2 hnot, ?_, ?_, ?_⟩
        · dsimp only [pc] at hsum3 ⊢; omega
        · omega
        · dsimp only [pc] at hram1' hram2' hsc ⊢
          have hmul : (r1.calls + r2.calls + 1) * (maxWidth (insertAt r2.cache v (MergedBitPiece.comp r1.piece r2.piece)) dag.length + C0) =
              r1.calls * (maxWidth (insertAt r2.cache v (MergedBitPiece.comp r1.piece r2.piece)) dag.length + C0) +
              r2.calls * (maxWidth (insertAt r2.cache v (MergedBitPiece.comp r1.piece r2.piece)) dag.length + C0) +
              (maxWidth (insertAt r2.cache v (MergedBitPiece.comp r1.piece r2.piece)) dag.length + C0) := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          omega
structure BatchRes where
  outputs     : List Dyad
  cache       : DAGCache
  totalMisses : Nat
  totalCalls  : Nat
  totalRamOps : Nat
def runDAGQueries (dag : List DAGGate) (C0 : Nat) : DAGCache → List (Nat × Dyad) → BatchRes
  | c, [] => ⟨[], c, 0, 0, 0⟩
  | c, (v, x) :: rest =>
    let r1 := evalGate dag C0 (v + 1) c v x; let r2 := runDAGQueries dag C0 r1.cache rest
    ⟨r1.out :: r2.outputs, r2.cache, r1.misses + r2.totalMisses, r1.calls + r2.totalCalls, r1.ramOps + r2.totalRamOps⟩
def QueriesValid (S : Nat) : List (Nat × Dyad) → Prop
  | [] => True
  | (v, x) :: rest => v < S ∧ Dyad.Lt Dyad.zero x ∧ QueriesValid S rest
def OutputsSound (dag : List DAGGate) : List (Nat × Dyad) → List Dyad → Prop
  | [], [] => True
  | (v, x) :: qs, y :: ys => Dyad.Eqv y ((evalDAG dag v).fwd x) ∧ OutputsSound dag qs ys
  | _, _ => False
theorem runDAGQueries_spec {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (c0 : DAGCache), QueriesValid dag.length qs → CacheSound dag c0 → CacheNoDup c0 →
      let res := runDAGQueries dag C0 c0 qs
      OutputsSound dag qs res.outputs ∧
      CacheSound dag res.cache ∧
      CacheMono c0 res.cache ∧
      CacheNoDup res.cache ∧
      res.totalMisses + sumWidths c0 dag.length = sumWidths res.cache dag.length ∧
      res.totalCalls ≤ qs.length + 2 * res.totalMisses ∧
      res.totalRamOps ≤ res.totalCalls * (maxWidth res.cache dag.length + C0) := by
  intro qs
  induction qs with
  | nil =>
    intro c0 _ hc0 hnd0; dsimp only [runDAGQueries, List.length_nil]
    exact ⟨trivial, hc0, cacheMono_refl c0, hnd0, by omega, by omega, by simp⟩
  | cons q rest ih =>
    rcases q with ⟨v, x⟩; intro c0 ⟨hv, hx, hrest⟩ hc0 hnd0; unfold runDAGQueries; dsimp only
    have hs1 := evalGate_spec hwf C0 (v + 1) c0 v x hv (Nat.lt_succ_self v) hx hc0 hnd0
    generalize hr1eq : evalGate dag C0 (v + 1) c0 v x = r1 at hs1 ⊢
    rcases hs1 with ⟨_, _, hout1, hc1, hm1, _, hnd1, hsum1, hcalls1, hram1⟩; have hs2 := ih r1.cache hrest hc1 hnd1
    generalize hr2eq : runDAGQueries dag C0 r1.cache rest = r2 at hs2 ⊢
    rcases hs2 with ⟨houts2, hc2, hm2, hnd2, hsum2, hcalls2, hram2⟩; have hWmono := maxWidth_mono hm2 dag.length
    have hram1' : r1.ramOps ≤ r1.calls * (maxWidth r2.cache dag.length + C0) := Nat.le_trans hram1 (Nat.mul_le_mul_left r1.calls (by omega))
    have hmul : (r1.calls + r2.totalCalls) * (maxWidth r2.cache dag.length + C0) = r1.calls * (maxWidth r2.cache dag.length + C0) +
        r2.totalCalls * (maxWidth r2.cache dag.length + C0) := Nat.add_mul _ _ _
    refine ⟨⟨hout1, houts2⟩, hc2, cacheMono_trans hm1 hm2, hnd2, by omega, ?_, by omega⟩
    simp only [List.length_cons]; omega

-- =============================================================================
-- Lift-Offset Miss-Logged Engine (`evalGateLiftLog`) & Zero-Postulate Parity
-- =============================================================================
structure MissRec where
  gate    : Nat
  liftOff : Nat
  xIn     : Dyad
  xOut    : Dyad
  piece   : MergedBitPiece
  deriving DecidableEq, Repr
structure LiftEvalRes where
  piece  : MergedBitPiece
  out    : Dyad
  cache  : DAGCache
  misses : Nat
  calls  : Nat
  ramOps : Nat
  log    : List MissRec
def evalGateLiftLog (dag : List DAGGate) (C0 : Nat) :
    Nat → DAGCache → Nat → Dyad → Nat → LiftEvalRes
  | 0, c, _, x, _ => ⟨MergedBitPiece.pieceId, x, c, 0, 1, C0, []⟩
  | fuel + 1, c, v, x, d =>
    let scanCost := (c v).length + C0
    match findCoveringPiece (c v) x with
    | some pc => ⟨pc, pc.apply x, c, 0, 1, scanCost, []⟩
    | none =>
      match dag.getD v .id with
      | .id =>
        let pc := MergedBitPiece.pieceId; let y := pc.apply x
        ⟨pc, y, insertAt c v pc, 1, 1, scanCost, [⟨v, d, x, y, pc⟩]⟩
      | .genx =>
        let pc := MergedBitPiece.pieceGenx x; let y := pc.apply x
        ⟨pc, y, insertAt c v pc, 1, 1, scanCost, [⟨v, d, x, y, pc⟩]⟩
      | .genX =>
        let pc := MergedBitPiece.pieceGenX x; let y := pc.apply x
        ⟨pc, y, insertAt c v pc, 1, 1, scanCost, [⟨v, d, x, y, pc⟩]⟩
      | .lift u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceLiftLow; let y := pc.apply x
          ⟨pc, y, insertAt c v pc, 1, 1, scanCost, [⟨v, d, x, y, pc⟩]⟩
        else
          let r1 := evalGateLiftLog dag C0 fuel c u (Dyad.subOne x) (d + 1); let pc := MergedBitPiece.liftPiece r1.piece; let y := pc.apply x
          ⟨pc, y, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps, r1.log ++ [⟨v, d, x, y, pc⟩]⟩
      | .bfBridge u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceBFFirewall; let y := pc.apply x
          ⟨pc, y, insertAt c v pc, 1, 1, scanCost, [⟨v, d, x, y, pc⟩]⟩
        else
          let r1 := evalGateLiftLog dag C0 fuel c u (Dyad.subOne x) (d + 1); let pLift := MergedBitPiece.liftPiece r1.piece; let y1 := pLift.apply x
          let pX := MergedBitPiece.pieceGenX y1; let pc := MergedBitPiece.comp pLift pX; let y := pc.apply x
          ⟨pc, y, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps, r1.log ++ [⟨v, d, x, y, pc⟩]⟩
      | .nbBridge u =>
        let pX := MergedBitPiece.pieceGenX x; let y1 := pX.apply x; let r1 := evalGateLiftLog dag C0 fuel c u y1 d; let pc := MergedBitPiece.comp pX r1.piece
        let y := pc.apply x
        ⟨pc, y, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps, r1.log ++ [⟨v, d, x, y, pc⟩]⟩
      | .cat u w =>
        let r1 := evalGateLiftLog dag C0 fuel c u x d; let r2 := evalGateLiftLog dag C0 fuel r1.cache w r1.out d; let pc := MergedBitPiece.comp r1.piece r2.piece
        let y := pc.apply x
        ⟨pc, y, insertAt r2.cache v pc, r1.misses + r2.misses + 1, r1.calls + r2.calls + 1, scanCost + r1.ramOps + r2.ramOps, r1.log ++ r2.log ++ [⟨v, d, x, y, pc⟩]⟩

/-- Zero-postulate (`∅`) exact observational parity between `evalGateLiftLog` and `evalGate`. -/
theorem evalGateLiftLog_eq_evalGate (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad) (d : Nat),
      let rL := evalGateLiftLog dag C0 fuel c v x d; let r0 := evalGate dag C0 fuel c v x
      rL.piece = r0.piece ∧ rL.out = r0.out ∧ rL.cache = r0.cache ∧
      rL.misses = r0.misses ∧ rL.calls = r0.calls ∧ rL.ramOps = r0.ramOps := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ f ih =>
    intro c v x d; unfold evalGateLiftLog evalGate; dsimp only
    cases findCoveringPiece (c v) x with
    | some pc => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | none =>
      cases dag.getD v .id with
      | id => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | genx => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | genX => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | lift u =>
        cases Dyad.leb x Dyad.one with
        | true => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | false =>
          dsimp only; rcases ih c u (Dyad.subOne x) (d + 1) with ⟨hp, _, hc, hm, hca, hr⟩
          rw [hp, hc, hm, hca, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | bfBridge u =>
        cases Dyad.leb x Dyad.one with
        | true => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | false =>
          dsimp only; rcases ih c u (Dyad.subOne x) (d + 1) with ⟨hp, _, hc, hm, hca, hr⟩
          rw [hp, hc, hm, hca, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | nbBridge u =>
        dsimp only; rcases ih c u ((MergedBitPiece.pieceGenX x).apply x) d with ⟨hp, _, hc, hm, hca, hr⟩
        rw [hp, hc, hm, hca, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | cat u w =>
        dsimp only; rcases ih c u x d with ⟨hp1, ho1, hc1, hm1, hca1, hr1⟩; rw [hp1, ho1, hc1, hm1, hca1, hr1]
        rcases ih (evalGate dag C0 f c u x).cache w (evalGate dag C0 f c u x).out d with
          ⟨hp2, _, hc2, hm2, hca2, hr2⟩
        rw [hp2, hc2, hm2, hca2, hr2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact per-gate miss count identity linking `evalGateLiftLog.cache` and `evalGateLiftLog.log`. -/
private theorem nat_beq_self (n : Nat) : (n == n) = true := by
  change decide (n = n) = true; exact decide_eq_true rfl
private theorem nat_eq_of_beq {a b : Nat} (h : (a == b) = true) : a = b :=
  of_decide_eq_true h
theorem evalGateLiftLog_cache_len_eq (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad) (d w : Nat),
      let r := evalGateLiftLog dag C0 fuel c v x d
      (r.cache w).length = (c w).length + (r.log.filter (fun m => m.gate == w)).length := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; unfold evalGateLiftLog; dsimp only [List.filter_nil, List.length_nil]; rw [Nat.add_zero]
  | succ f ih =>
    intro c v x d w
    have hins : ∀ (c' : DAGCache) (pc : MergedBitPiece),
        (insertAt c' v pc w).length = (c' w).length + (if v == w then 1 else 0) := by
      intro c' pc; unfold insertAt
      by_cases h : w = v
      · subst h; rw [if_pos rfl, nat_beq_self]; simp only [ite_true, List.length_cons]
      · have hbf : (v == w) = false := by cases hb : (v == w); rfl; exact False.elim (h (nat_eq_of_beq hb).symm)
        rw [if_neg h, hbf]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    have hfilt1 : ∀ (m : MissRec), ([m].filter (fun r => r.gate == w)).length = if m.gate == w then 1 else 0 := by
      intro m; simp only [List.filter_cons, List.filter_nil]; cases m.gate == w <;> rfl
    unfold evalGateLiftLog; dsimp only
    cases findCoveringPiece (c v) x with
    | some _ => dsimp only [List.filter_nil, List.length_nil]; rw [Nat.add_zero]
    | none =>
      dsimp only
      cases dag.getD v .id with
      | id => dsimp only; rw [hins, hfilt1]
      | genx => dsimp only; rw [hins, hfilt1]
      | genX => dsimp only; rw [hins, hfilt1]
      | lift u =>
        dsimp only
        cases Dyad.leb x Dyad.one with
        | true => simp only [ite_true]; rw [hins, hfilt1]
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have h1 := ih c u (Dyad.subOne x) (d + 1) w
          rw [List.filter_append, List.length_append, hfilt1, hins]; dsimp only; omega
      | bfBridge u =>
        dsimp only
        cases Dyad.leb x Dyad.one with
        | true => simp only [ite_true]; rw [hins, hfilt1]
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have h1 := ih c u (Dyad.subOne x) (d + 1) w
          rw [List.filter_append, List.length_append, hfilt1, hins]; dsimp only; omega
      | nbBridge u =>
        dsimp only; have h1 := ih c u ((MergedBitPiece.pieceGenX x).apply x) d w; rw [List.filter_append, List.length_append, hfilt1, hins]; dsimp only; omega
      | cat u z =>
        dsimp only; have h1 := ih c u x d w; have h2 := ih (evalGateLiftLog dag C0 f c u x d).cache z (evalGateLiftLog dag C0 f c u x d).out d w
        rw [List.filter_append, List.filter_append, List.length_append, List.length_append, hfilt1, hins]; dsimp only; omega

-- =============================================================================
-- SECTION 1: Exact Monotone Polarity (`IsExpMonoGate`, `IsContMonoGate`) &
--            Unconditional Polynomial `W_online` Collapse Theorems
-- =============================================================================

/-- Decidable downward-closed expanding-shift predicate (`{ .id, .genx, .lift, .cat }`). -/
def isExpMonoAux (dag : List DAGGate) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, v =>
    match dag.getD v .id with
    | .id | .genx => true
    | .genX | .bfBridge _ | .nbBridge _ => false
    | .lift u => isExpMonoAux dag fuel u
    | .cat u w => isExpMonoAux dag fuel u && isExpMonoAux dag fuel w
def isExpMonoGate (dag : List DAGGate) (v : Nat) : Bool := isExpMonoAux dag (v + 1) v
def IsExpMonoGate (dag : List DAGGate) (v : Nat) : Prop := isExpMonoGate dag v = true

/-- Decidable downward-closed contracting-shift predicate (`{ .id, .genX, .lift, .bfBridge, .cat }`). -/
def isContMonoAux (dag : List DAGGate) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, v =>
    match dag.getD v .id with
    | .id | .genX => true
    | .genx | .nbBridge _ => false
    | .lift u | .bfBridge u => isContMonoAux dag fuel u
    | .cat u w => isContMonoAux dag fuel u && isContMonoAux dag fuel w
def isContMonoGate (dag : List DAGGate) (v : Nat) : Bool := isContMonoAux dag (v + 1) v
def IsContMonoGate (dag : List DAGGate) (v : Nat) : Prop := isContMonoGate dag v = true
theorem isExpMonoAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (f1 f2 v : Nat), v < dag.length → v < f1 → v < f2 →
      isExpMonoAux dag f1 v = isExpMonoAux dag f2 v := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 v hv h1 h2
    cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf v hv; unfold isExpMonoAux
      cases hg : dag.getD v .id with
      | id | genx | genX | bfBridge _ | nbBridge _ => rfl
      | lift u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        exact ih f2' u (Nat.lt_trans hgate hv) (by omega) (by omega)
      | cat u w =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih f2' u (Nat.lt_trans hgate.1 hv) (by omega) (by omega), ih f2' w (Nat.lt_trans hgate.2 hv) (by omega) (by omega)]
theorem isContMonoAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (f1 f2 v : Nat), v < dag.length → v < f1 → v < f2 →
      isContMonoAux dag f1 v = isContMonoAux dag f2 v := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 v hv h1 h2
    cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf v hv; unfold isContMonoAux
      cases hg : dag.getD v .id with
      | id | genx | genX | nbBridge _ => rfl
      | lift u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        exact ih f2' u (Nat.lt_trans hgate hv) (by omega) (by omega)
      | bfBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        exact ih f2' u (Nat.lt_trans hgate hv) (by omega) (by omega)
      | cat u w =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih f2' u (Nat.lt_trans hgate.1 hv) (by omega) (by omega), ih f2' w (Nat.lt_trans hgate.2 hv) (by omega) (by omega)]
theorem isExpMonoGate_eq_of_lt_fuel {dag : List DAGGate} (hwf : DAGWF dag) {v fuel : Nat}
    (hv : v < dag.length) (hf : v < fuel) :
    isExpMonoAux dag fuel v = isExpMonoGate dag v :=
  isExpMonoAux_fuel_irrel hwf fuel (v + 1) v hv hf (Nat.lt_succ_self v)
theorem isContMonoGate_eq_of_lt_fuel {dag : List DAGGate} (hwf : DAGWF dag) {v fuel : Nat}
    (hv : v < dag.length) (hf : v < fuel) :
    isContMonoAux dag fuel v = isContMonoGate dag v :=
  isContMonoAux_fuel_irrel hwf fuel (v + 1) v hv hf (Nat.lt_succ_self v)

/-- Exact lift-height `L(v)` for `ExpMono` and contracting bound `K(v)` for `ContMono`. -/
def monoHeightAux (dag : List DAGGate) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, v =>
    match dag.getD v .id with
    | .id => 0
    | .genx | .genX => 1
    | .lift u | .bfBridge u | .nbBridge u => monoHeightAux dag fuel u + 1
    | .cat u w => Nat.max (monoHeightAux dag fuel u) (monoHeightAux dag fuel w)
def monoHeight (dag : List DAGGate) (v : Nat) : Nat := monoHeightAux dag (v + 1) v
theorem monoHeightAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (f1 f2 v : Nat), v < dag.length → v < f1 → v < f2 →
      monoHeightAux dag f1 v = monoHeightAux dag f2 v := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 v hv h1 h2
    cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf v hv; unfold monoHeightAux
      cases hg : dag.getD v .id with
      | id | genx | genX => rfl
      | lift u | bfBridge u | nbBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih f2' u (Nat.lt_trans hgate hv) (by omega) (by omega)]
      | cat u w =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih f2' u (Nat.lt_trans hgate.1 hv) (by omega) (by omega), ih f2' w (Nat.lt_trans hgate.2 hv) (by omega) (by omega)]
theorem monoHeight_eq_of_lt_fuel {dag : List DAGGate} (hwf : DAGWF dag) {v fuel : Nat}
    (hv : v < dag.length) (hf : v < fuel) :
    monoHeightAux dag fuel v = monoHeight dag v :=
  monoHeightAux_fuel_irrel hwf fuel (v + 1) v hv hf (Nat.lt_succ_self v)
theorem monoHeight_le_succ {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel → monoHeightAux dag fuel v ≤ v + 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf; have hgate := hwf v hv; unfold monoHeightAux
    cases hg : dag.getD v .id with
    | id => exact Nat.zero_le _
    | genx | genX => dsimp only; omega
    | lift u | bfBridge u | nbBridge u =>
      rw [hg] at hgate; dsimp only at hgate ⊢
      have h1 := ih u (Nat.lt_trans hgate hv) (by omega)
      omega
    | cat u w =>
      rw [hg] at hgate; dsimp only at hgate ⊢
      have h1 := ih u (Nat.lt_trans hgate.1 hv) (by omega)
      have h2 := ih w (Nat.lt_trans hgate.2 hv) (by omega)
      exact Nat.max_le.mpr ⟨by omega, by omega⟩
theorem monoHeight_le_len {dag : List DAGGate} (hwf : DAGWF dag) {v : Nat} (hv : v < dag.length) :
    monoHeight dag v ≤ dag.length :=
  Nat.le_trans (monoHeight_le_succ hwf (v + 1) v hv (Nat.lt_succ_self v)) hv

/-- `ExpMono` gates are non-decreasing (`x ≤ h(x)`) and map positive integers to positive integers. -/
theorem expMono_ge_id_and_posNat {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel → IsExpMonoGate dag v → (∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le x ((evalDAGAux dag fuel v).fwd x)) ∧
      (∀ m : Nat, 1 ≤ m → ∃ m' : Nat, 1 ≤ m' ∧
        Dyad.Eqv ((evalDAGAux dag fuel v).fwd (Dyad.ofNat m)) (Dyad.ofNat m')) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hf _; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf hexp; have hgate := hwf v hv
    have hexp' : isExpMonoAux dag (f + 1) v = true := by rw [isExpMonoGate_eq_of_lt_fuel hwf hv hf]; exact hexp
    unfold evalDAGAux; unfold isExpMonoAux at hexp'
    cases hg : dag.getD v .id with
    | id => exact ⟨fun x _ => Dyad.le_refl x, fun m hm => ⟨m, hm, Dyad.eqv_refl _⟩⟩
    | genx =>
      refine ⟨fun x hx => DyadHomeo.genx_ge_id hx, fun m hm => ?_⟩
      cases hm1 : Nat.decEq m 1 with
      | isTrue h1 =>
        subst h1
        refine ⟨2, by decide, ?_⟩
        exact Dyad.eqv_trans (DyadHomeo.genx_of_le_one (Dyad.le_refl Dyad.one)) (Dyad.eqv_refl Dyad.two)
      | isFalse hne =>
        have hgt : Dyad.Lt Dyad.one (Dyad.ofNat m) := (Dyad.ofNat_lt_iff (m := 1) (n := m)).mpr (by omega)
        exact ⟨m + 1, by omega, Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hgt) (Dyad.addOne_ofNat m)⟩
    | genX | bfBridge _ | nbBridge _ => rw [hg] at hexp'; dsimp only at hexp'; cases hexp'
    | lift u =>
      rw [hg] at hgate hexp'; dsimp only at hgate hexp' ⊢; have hu_lt := Nat.lt_trans hgate hv
      have hu_exp : IsExpMonoGate dag u := by
        unfold IsExpMonoGate; rw [← isExpMonoGate_eq_of_lt_fuel (fuel := f) hwf hu_lt (by omega)]; exact hexp'
      rcases ih u hu_lt (by omega) hu_exp with ⟨hge_u, hnat_u⟩
      refine ⟨fun x hx => ?_, fun m hm => ?_⟩
      · cases h1 : Dyad.leb x Dyad.one with
        | true => exact Dyad.le_of_eqv (Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ (Dyad.leb_true_iff.mp h1)))
        | false =>
          have hx1 := Dyad.leb_false_iff.mp h1
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
          have hstep := hge_u (Dyad.subOne x) hsub_pos; have hadd := Dyad.addOne_le_addOne.mpr hstep
          exact (Dyad.le_congr (Dyad.addOne_subOne x) (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hx1))).mp hadd
      · cases hm1 : Nat.decEq m 1 with
        | isTrue h1 => subst h1; exact ⟨1, Nat.le_refl 1, DyadHomeo.lift_of_le_one _ (Dyad.le_refl Dyad.one)⟩
        | isFalse hne =>
          have hgt : Dyad.Lt Dyad.one (Dyad.ofNat m) := (Dyad.ofNat_lt_iff (m := 1) (n := m)).mpr (by omega)
          have hsub : Dyad.Eqv (Dyad.subOne (Dyad.ofNat m)) (Dyad.ofNat (m - 1)) := by
            have hm_eq : m = (m - 1) + 1 := by omega
            conv => lhs; rw [hm_eq]
            exact Dyad.subOne_ofNat_succ (m - 1)
          rcases hnat_u (m - 1) (by omega) with ⟨m', hm', heqv⟩
          refine ⟨m' + 1, by omega, ?_⟩
          exact Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hgt)
            (Dyad.eqv_trans (Dyad.addOne_congr ((evalDAGAux dag f u).congr hsub)) (Dyad.eqv_trans (Dyad.addOne_congr heqv) (Dyad.addOne_ofNat m')))
    | cat u w =>
      rw [hg] at hgate hexp'; dsimp only at hgate hexp' ⊢; rw [Bool.and_eq_true] at hexp'; have hu_lt := Nat.lt_trans hgate.1 hv; have hw_lt := Nat.lt_trans hgate.2 hv
      have hu_exp : IsExpMonoGate dag u := by
        unfold IsExpMonoGate; rw [← isExpMonoGate_eq_of_lt_fuel (fuel := f) hwf hu_lt (by omega)]; exact hexp'.1
      have hw_exp : IsExpMonoGate dag w := by
        unfold IsExpMonoGate; rw [← isExpMonoGate_eq_of_lt_fuel (fuel := f) hwf hw_lt (by omega)]; exact hexp'.2
      rcases ih u hu_lt (by omega) hu_exp with ⟨hge_u, hnat_u⟩
      rcases ih w hw_lt (by omega) hw_exp with ⟨hge_w, hnat_w⟩
      refine ⟨fun x hx => ?_, fun m hm => ?_⟩
      · exact Dyad.le_trans (hge_u x hx) (hge_w _ (evalDAG_pos hwf f u hu_lt (by omega) x hx))
      · rcases hnat_u m hm with ⟨m1, hm1, he1⟩; rcases hnat_w m1 hm1 with ⟨m2, hm2, he2⟩; exact ⟨m2, hm2, Dyad.eqv_trans ((evalDAGAux dag f w).congr he1) he2⟩

/-- `ContMono` gates are non-increasing (`h(x) ≤ x`). -/
theorem contMono_le_id {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel → IsContMonoGate dag v →
      ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Le ((evalDAGAux dag fuel v).fwd x) x := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hf _; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf hcont x hx; have hgate := hwf v hv
    have hcont' : isContMonoAux dag (f + 1) v = true := by rw [isContMonoGate_eq_of_lt_fuel hwf hv hf]; exact hcont
    unfold evalDAGAux; unfold isContMonoAux at hcont'
    cases hg : dag.getD v .id with
    | id => exact Dyad.le_refl x
    | genX => exact DyadHomeo.genX_le_id hx
    | genx | nbBridge _ => rw [hg] at hcont'; dsimp only at hcont'; cases hcont'
    | lift u =>
      rw [hg] at hgate hcont'; dsimp only at hgate hcont' ⊢; have hu_lt := Nat.lt_trans hgate hv
      have hu_cont : IsContMonoGate dag u := by
        unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel (fuel := f) hwf hu_lt (by omega)]; exact hcont'
      cases h1 : Dyad.leb x Dyad.one with
      | true => exact Dyad.le_of_eqv (DyadHomeo.lift_of_le_one _ (Dyad.leb_true_iff.mp h1))
      | false =>
        have hx1 := Dyad.leb_false_iff.mp h1
        have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
          unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
        have hstep := ih u hu_lt (by omega) hu_cont (Dyad.subOne x) hsub_pos
        exact (Dyad.le_congr (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hx1)) (Dyad.addOne_subOne x)).mp
          (Dyad.addOne_le_addOne.mpr hstep)
    | bfBridge u =>
      rw [hg] at hgate hcont'; dsimp only at hgate hcont' ⊢; have hu_lt := Nat.lt_trans hgate hv
      have hu_cont : IsContMonoGate dag u := by
        unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel (fuel := f) hwf hu_lt (by omega)]; exact hcont'
      have hlift_pos : Dyad.Lt Dyad.zero ((DyadHomeo.lift (evalDAGAux dag f u)).fwd x) := lift_pos (fun z hz => evalDAG_pos hwf f u hu_lt (by omega) z hz) hx
      have hlift_le : Dyad.Le ((DyadHomeo.lift (evalDAGAux dag f u)).fwd x) x := by
        cases h1 : Dyad.leb x Dyad.one with
        | true => exact Dyad.le_of_eqv (DyadHomeo.lift_of_le_one _ (Dyad.leb_true_iff.mp h1))
        | false =>
          have hx1 := Dyad.leb_false_iff.mp h1
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
          exact (Dyad.le_congr (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hx1)) (Dyad.addOne_subOne x)).mp
            (Dyad.addOne_le_addOne.mpr (ih u hu_lt (by omega) hu_cont (Dyad.subOne x) hsub_pos))
      exact Dyad.le_trans (DyadHomeo.genX_le_id hlift_pos) hlift_le
    | cat u w =>
      rw [hg] at hgate hcont'; dsimp only at hgate hcont' ⊢; rw [Bool.and_eq_true] at hcont'; have hu_lt := Nat.lt_trans hgate.1 hv
      have hw_lt := Nat.lt_trans hgate.2 hv
      have hu_cont : IsContMonoGate dag u := by
        unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel (fuel := f) hwf hu_lt (by omega)]; exact hcont'.1
      have hw_cont : IsContMonoGate dag w := by
        unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel (fuel := f) hwf hw_lt (by omega)]; exact hcont'.2
      exact Dyad.le_trans (ih w hw_lt (by omega) hw_cont _ (evalDAG_pos hwf f u hu_lt (by omega) x hx))
        (ih u hu_lt (by omega) hu_cont x hx)

/-- Exact structural invariant for every piece cached at an `ExpMono` gate:
    non-negative slope, upper endpoints `≤ monoHeight dag v`, and positive-integer upper images! -/
structure ExpMonoPieceInv (L : Nat) (h : DyadHomeo) (pc : MergedBitPiece) : Prop where
  sound  : pc.Sound h
  slope0 : 0 ≤ pc.slope
  hiSpec : ∀ uHi : Dyad, pc.hi = some uHi → Dyad.Le uHi (Dyad.ofNat L) ∧ ∃ m : Nat, 1 ≤ m ∧ Dyad.Eqv (pc.apply uHi) (Dyad.ofNat m)

/-- Exact structural invariant for every piece cached at a `ContMono` gate:
    non-positive slope, natural left endpoint, integral `2^{-slope} · offset`, and
    every positive `y ≤ pc.lo` maps into `(0, K]`! -/
structure ContMonoPieceInv (K : Nat) (h : DyadHomeo) (pc : MergedBitPiece) : Prop where
  sound    : pc.Sound h
  slope0   : pc.slope ≤ 0
  loNat    : ∃ nLo : Nat, Dyad.Eqv pc.lo (Dyad.ofNat nLo)
  offInt   : ∃ z : Int, Dyad.Eqv (Dyad.scale2 pc.offset (-pc.slope)) ⟨z, 0⟩
  belowLo  : ∀ y : Dyad, Dyad.Lt Dyad.zero y → Dyad.Le y pc.lo → Dyad.Le (h.fwd y) (Dyad.ofNat K)

/-- Global cache piece invariant maintained unconditionally across ALL `DAGWF` `CompDAG`s. -/
structure CacheMonoPieceInv (dag : List DAGGate) (c : DAGCache) : Prop where
  expInv  : ∀ v, v < dag.length → IsExpMonoGate dag v → ∀ pc ∈ c v, ExpMonoPieceInv (monoHeight dag v) (evalDAG dag v) pc
  contInv : ∀ v, v < dag.length → IsContMonoGate dag v → ∀ pc ∈ c v, ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) pc
theorem cacheMonoPieceInv_empty (dag : List DAGGate) : CacheMonoPieceInv dag emptyCache := ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
private theorem expMonoPieceInv_comp {L1 L2 : Nat} {u w : DyadHomeo} {p1 p2 : MergedBitPiece}
    {x : Dyad}
    (hp1 : ExpMonoPieceInv L1 u p1) (hp2 : ExpMonoPieceInv L2 w p2)
    (hd1 : p1.InDom x) (hd2 : p2.InDom (p1.apply x))
    (hu_ge : ∀ z, Dyad.Lt Dyad.zero z → Dyad.Le z (u.fwd z))
    (hw_nat : ∀ m, 1 ≤ m → ∃ m', 1 ≤ m' ∧ Dyad.Eqv (w.fwd (Dyad.ofNat m)) (Dyad.ofNat m'))
    (hx0 : Dyad.Lt Dyad.zero x) :
    ExpMonoPieceInv (Nat.max L1 L2) (DyadHomeo.comp u w) (MergedBitPiece.comp p1 p2) := by
  refine ⟨MergedBitPiece.comp_sound hp1.sound hp2.sound, by unfold MergedBitPiece.comp; dsimp only; have := hp1.slope0; have := hp2.slope0; omega, ?_⟩
  intro uHi hhi; unfold MergedBitPiece.comp at hhi; dsimp only at hhi
  cases h1 : p1.hi with
  | none =>
    cases h2 : p2.hi with
    | none => rw [h1, h2] at hhi; dsimp only at hhi; cases hhi
    | some u2 =>
      rw [h1, h2] at hhi; dsimp only at hhi; cases hhi
      have hxle : Dyad.Le x (p1.pullbackPt u2) := (p1.apply_le_iff_le_pullback x u2).mp (by have := hd2.2; rw [h2] at this; exact this)
      have hpb_dom : p1.InDom (p1.pullbackPt u2) := by
        refine ⟨Dyad.lt_of_lt_of_le hd1.1 hxle, ?_⟩; rw [h1]; trivial
      have hpb_pos : Dyad.Lt Dyad.zero (p1.pullbackPt u2) := Dyad.lt_of_lt_of_le hx0 hxle
      have hpb_le_u2 : Dyad.Le (p1.pullbackPt u2) u2 := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (hp1.sound _ hpb_dom) (p1.apply_pullbackPt u2))).mp
          (hu_ge _ hpb_pos)
      rcases hp2.hiSpec u2 h2 with ⟨hu2_le, m2, hm2, hm2_eq⟩
      refine ⟨Dyad.le_trans hpb_le_u2 (Dyad.le_trans hu2_le (Dyad.ofNat_le_iff.mpr (Nat.le_max_right L1 L2))), m2, hm2, ?_⟩
      exact Dyad.eqv_trans (MergedBitPiece.comp_apply_eqv p1 p2 _)
        (Dyad.eqv_trans (p2.apply_congr (p1.apply_pullbackPt u2)) hm2_eq)
  | some u1 =>
    cases h2 : p2.hi with
    | none =>
      rw [h1, h2] at hhi; dsimp only at hhi; injection hhi with hu1; subst hu1; rcases hp1.hiSpec u1 h1 with ⟨hu1_le, m1, hm1, hm1_eq⟩
      have hxle1 : Dyad.Le x u1 := by have := hd1.2; rw [h1] at this; exact this
      have hp2_dom : p2.InDom (Dyad.ofNat m1) := by
        refine ⟨?_, ?_⟩
        · exact (Dyad.lt_congr (Dyad.eqv_refl _) hm1_eq).mp
            (Dyad.lt_of_lt_of_le hd2.1 (p1.apply_le_apply hxle1))
        · rw [h2]; trivial
      rcases hw_nat m1 hm1 with ⟨m2, hm2, hm2_eq⟩
      refine ⟨Dyad.le_trans hu1_le (Dyad.ofNat_le_iff.mpr (Nat.le_max_left L1 L2)), m2, hm2, ?_⟩
      exact Dyad.eqv_trans (MergedBitPiece.comp_apply_eqv p1 p2 u1)
        (Dyad.eqv_trans (p2.apply_congr hm1_eq) (Dyad.eqv_trans (Dyad.eqv_symm (hp2.sound _ hp2_dom)) hm2_eq))
    | some u2 =>
      rw [h1, h2] at hhi; dsimp only at hhi; cases hhi; rcases hp1.hiSpec u1 h1 with ⟨hu1_le, m1, hm1, hm1_eq⟩
      rcases hp2.hiSpec u2 h2 with ⟨hu2_le, m2, hm2, hm2_eq⟩
      have hxle1 : Dyad.Le x u1 := by have := hd1.2; rw [h1] at this; exact this
      have hxle2 : Dyad.Le x (p1.pullbackPt u2) := (p1.apply_le_iff_le_pullback x u2).mp (by have := hd2.2; rw [h2] at this; exact this)
      unfold Dyad.minD
      cases hcmp : Dyad.leb u1 (p1.pullbackPt u2) with
      | true =>
        simp only [ite_true]; have hu1_pb := Dyad.leb_true_iff.mp hcmp
        have hp2_dom : p2.InDom (Dyad.ofNat m1) := by
          refine ⟨?_, ?_⟩
          · exact (Dyad.lt_congr (Dyad.eqv_refl _) hm1_eq).mp
              (Dyad.lt_of_lt_of_le hd2.1 (p1.apply_le_apply hxle1))
          · rw [h2]; exact (Dyad.le_congr hm1_eq (Dyad.eqv_refl u2)).mp
              ((p1.apply_le_iff_le_pullback u1 u2).mpr hu1_pb)
        rcases hw_nat m1 hm1 with ⟨m2', hm2', hm2'_eq⟩
        refine ⟨Dyad.le_trans hu1_le (Dyad.ofNat_le_iff.mpr (Nat.le_max_left L1 L2)), m2', hm2', ?_⟩
        exact Dyad.eqv_trans (MergedBitPiece.comp_apply_eqv p1 p2 u1)
          (Dyad.eqv_trans (p2.apply_congr hm1_eq) (Dyad.eqv_trans (Dyad.eqv_symm (hp2.sound _ hp2_dom)) hm2'_eq))
      | false =>
        simp only [Bool.false_eq_true, ite_false]; have hpb_lt := Dyad.leb_false_iff.mp hcmp
        have hpb_dom : p1.InDom (p1.pullbackPt u2) := by
          refine ⟨Dyad.lt_of_lt_of_le hd1.1 hxle2, ?_⟩
          rw [h1]; exact Dyad.le_of_lt hpb_lt
        have hpb_pos : Dyad.Lt Dyad.zero (p1.pullbackPt u2) := Dyad.lt_of_lt_of_le hx0 hxle2
        have hpb_le_u2 : Dyad.Le (p1.pullbackPt u2) u2 := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (hp1.sound _ hpb_dom) (p1.apply_pullbackPt u2))).mp
            (hu_ge _ hpb_pos)
        refine ⟨Dyad.le_trans hpb_le_u2 (Dyad.le_trans hu2_le (Dyad.ofNat_le_iff.mpr (Nat.le_max_right L1 L2))), m2, hm2, ?_⟩
        exact Dyad.eqv_trans (MergedBitPiece.comp_apply_eqv p1 p2 _)
          (Dyad.eqv_trans (p2.apply_congr (p1.apply_pullbackPt u2)) hm2_eq)
private theorem contMonoPieceInv_comp {K1 K2 : Nat} {u w : DyadHomeo} {p1 p2 : MergedBitPiece}
    {x : Dyad}
    (hp1 : ContMonoPieceInv K1 u p1) (hp2 : ContMonoPieceInv K2 w p2)
    (hd1 : p1.InDom x) (hd2 : p2.InDom (p1.apply x))
    (hu_pos : ∀ z, Dyad.Lt Dyad.zero z → Dyad.Lt Dyad.zero (u.fwd z))
    (hw_le : ∀ z, Dyad.Lt Dyad.zero z → Dyad.Le (w.fwd z) z) :
    ContMonoPieceInv (Nat.max K1 K2) (DyadHomeo.comp u w) (MergedBitPiece.comp p1 p2) := by
  have hs1 : 0 ≤ -p1.slope := by have := hp1.slope0; omega
  have hs2 : 0 ≤ -p2.slope := by have := hp2.slope0; omega
  let k1 : Nat := (-p1.slope).toNat
  let k2 : Nat := (-p2.slope).toNat
  have hk1 : -p1.slope = (k1 : Int) := by dsimp only [k1]; omega
  have hk2 : -p2.slope = (k2 : Int) := by dsimp only [k2]; omega
  rcases hp1.loNat with ⟨n1, hn1⟩; rcases hp2.loNat with ⟨n2, hn2⟩; rcases hp1.offInt with ⟨z1, hz1⟩; rcases hp2.offInt with ⟨z2, hz2⟩
  refine ⟨MergedBitPiece.comp_sound hp1.sound hp2.sound, by unfold MergedBitPiece.comp; dsimp only; have := hp1.slope0; have := hp2.slope0; omega, ?_, ?_, ?_⟩
  · -- `loNat`: `maxD p1.lo (p1.pullbackPt p2.lo)` is equivalent to a natural number
    have hpb_int : Dyad.Eqv (p1.pullbackPt p2.lo) ⟨(n2 : Int) * (2 ^ k1 : Int) - z1, 0⟩ := by
      have h1 := p1.pullbackPt_eqv p2.lo; have h2 := Dyad.scale2_congr (-p1.slope) (Dyad.sub_congr hn2 (Dyad.eqv_refl p1.offset))
      have h3 := Dyad.scale2_sub_dyad (Dyad.ofNat n2) p1.offset (-p1.slope)
      have h4 : Dyad.Eqv (Dyad.scale2 (Dyad.ofNat n2) (-p1.slope)) ⟨(n2 : Int) * (2 ^ k1 : Int), 0⟩ := by
        rw [hk1]; exact Dyad.scale2_int_nonneg (n2 : Int) k1
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.sub_congr h4 hz1) (Dyad.int_sub_eqv _ _))))
    unfold MergedBitPiece.comp Dyad.maxD; dsimp only
    cases hcmp : Dyad.leb p1.lo (p1.pullbackPt p2.lo) with
    | false => exact ⟨n1, hn1⟩
    | true =>
      have hle := Dyad.leb_true_iff.mp hcmp
      have hle_int : (n1 : Int) ≤ (n2 : Int) * (2 ^ k1 : Int) - z1 := by
        have h := (Dyad.le_congr hn1 hpb_int).mp hle; unfold Dyad.Le Dyad.ofNat at h; dsimp only at h; simp at h; exact h
      refine ⟨((n2 : Int) * (2 ^ k1 : Int) - z1).toNat, ?_⟩
      refine Dyad.eqv_trans hpb_int ?_
      unfold Dyad.Eqv Dyad.ofNat; dsimp only; omega
  · -- `offInt`: `scale2 comp.offset (-(p1.slope + p2.slope))` is an exact integer
    have hoff : Dyad.Eqv (MergedBitPiece.comp p1 p2).offset
        (Dyad.add (Dyad.scale2 p1.offset p2.slope) p2.offset) :=
      Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _)
        (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.eqv_refl _))
    have hneg : -(p1.slope + p2.slope) = (-p2.slope) + (-p1.slope) := by omega
    have hsc1 := Dyad.scale2_congr (-(p1.slope + p2.slope)) hoff; have hsc2 := Dyad.scale2_add_dyad (Dyad.scale2 p1.offset p2.slope) p2.offset (-(p1.slope + p2.slope))
    have ht1 : Dyad.Eqv (Dyad.scale2 (Dyad.scale2 p1.offset p2.slope) (-(p1.slope + p2.slope))) ⟨z1, 0⟩ := by
      have ha := Dyad.scale2_scale2 p1.offset p2.slope (-(p1.slope + p2.slope))
      have he : p2.slope + -(p1.slope + p2.slope) = -p1.slope := by omega
      rw [he] at ha; exact Dyad.eqv_trans ha hz1
    have ht2 : Dyad.Eqv (Dyad.scale2 p2.offset (-(p1.slope + p2.slope))) ⟨z2 * (2 ^ k1 : Int), 0⟩ := by
      rw [hneg, hk1]; have ha := Dyad.eqv_symm (Dyad.scale2_scale2 p2.offset (-p2.slope) (k1 : Int))
      have hb := Dyad.scale2_congr (k1 : Int) hz2; exact Dyad.eqv_trans ha (Dyad.eqv_trans hb (Dyad.scale2_int_nonneg z2 k1))
    exact ⟨z1 + z2 * (2 ^ k1 : Int), Dyad.eqv_trans hsc1 (Dyad.eqv_trans hsc2 (Dyad.eqv_trans (Dyad.add_congr ht1 ht2) (Dyad.int_add_eqv _ _)))⟩
  · -- `belowLo`: `0 < y ≤ maxD p1.lo (p1.pullbackPt p2.lo) → w(u(y)) ≤ max K1 K2`
    intro y hy0 hyle; have hlo_lt_x : Dyad.Lt (MergedBitPiece.comp p1 p2).lo x := ((MergedBitPiece.comp_inDom_iff p1 p2 x).mpr ⟨hd1, hd2⟩).1
    have hyltx : Dyad.Lt y x := Dyad.lt_of_le_of_lt hyle hlo_lt_x
    cases h1 : Dyad.leb y p1.lo with
    | true =>
      have huK1 := hp1.belowLo y hy0 (Dyad.leb_true_iff.mp h1); have hw1 := hw_le (u.fwd y) (hu_pos y hy0)
      exact Dyad.le_trans hw1 (Dyad.le_trans huK1 (Dyad.ofNat_le_iff.mpr (Nat.le_max_left K1 K2)))
    | false =>
      have hp1lt := Dyad.leb_false_iff.mp h1
      have hy_dom1 : p1.InDom y := by
        refine ⟨hp1lt, ?_⟩
        cases hhi1 : p1.hi with
        | none => trivial
        | some u1 =>
          have hxu1 : Dyad.Le x u1 := by have := hd1.2; rw [hhi1] at this; exact this
          exact Dyad.le_trans (Dyad.le_of_lt hyltx) hxu1
      have hy_le_pb : Dyad.Le y (p1.pullbackPt p2.lo) := by
        unfold MergedBitPiece.comp Dyad.maxD at hyle; dsimp only at hyle
        cases hcmp : Dyad.leb p1.lo (p1.pullbackPt p2.lo) with
        | true => rw [hcmp] at hyle; exact hyle
        | false => rw [hcmp] at hyle; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hp1lt hyle))
      have huy_le : Dyad.Le (u.fwd y) p2.lo := by
        have h1' := (p1.apply_le_iff_le_pullback y p2.lo).mpr hy_le_pb; exact (Dyad.le_congr (Dyad.eqv_symm (hp1.sound y hy_dom1)) (Dyad.eqv_refl _)).mp h1'
      have hwK2 := hp2.belowLo (u.fwd y) (hu_pos y hy0) huy_le; exact Dyad.le_trans hwK2 (Dyad.ofNat_le_iff.mpr (Nat.le_max_right K1 K2))
private theorem expMonoPieceInv_lift {L : Nat} {u : DyadHomeo} {p1 : MergedBitPiece}
    (hp1 : ExpMonoPieceInv L u p1) :
    ExpMonoPieceInv (L + 1) (DyadHomeo.lift u) (MergedBitPiece.liftPiece p1) := by
  refine ⟨MergedBitPiece.liftPiece_sound hp1.sound, hp1.slope0, ?_⟩
  intro uHi hhi; unfold MergedBitPiece.liftPiece at hhi; dsimp only at hhi
  cases h1 : p1.hi with
  | none => rw [h1] at hhi; cases hhi
  | some u1 =>
    rw [h1] at hhi; simp only [Option.map_some, Option.some.injEq] at hhi; subst hhi; rcases hp1.hiSpec u1 h1 with ⟨hu1_le, m, hm, hm_eq⟩
    refine ⟨?_, m + 1, by omega, ?_⟩
    · exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.addOne_ofNat L)).mp (Dyad.addOne_le_addOne.mpr hu1_le)
    · have h2 := MergedBitPiece.liftPiece_apply_eqv p1 (Dyad.addOne u1); have h3 := Dyad.addOne_congr (p1.apply_congr (Dyad.subOne_addOne u1))
      exact Dyad.eqv_trans h2 (Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.addOne_congr hm_eq) (Dyad.addOne_ofNat m)))
private theorem contMonoPieceInv_lift {K : Nat} {u : DyadHomeo} {p1 : MergedBitPiece}
    (hp1 : ContMonoPieceInv K u p1) :
    ContMonoPieceInv (K + 1) (DyadHomeo.lift u) (MergedBitPiece.liftPiece p1) := by
  have hs1 : 0 ≤ -p1.slope := by have := hp1.slope0; omega
  let k1 : Nat := (-p1.slope).toNat
  have hk1 : -p1.slope = (k1 : Int) := by dsimp only [k1]; omega
  rcases hp1.loNat with ⟨n1, hn1⟩; rcases hp1.offInt with ⟨z1, hz1⟩
  refine ⟨MergedBitPiece.liftPiece_sound hp1.sound, hp1.slope0, ?_, ?_, ?_⟩
  · -- `loNat`: `maxD 1 (addOne p1.lo) ≈ ofNat (n1 + 1)`
    have hadd1 : Dyad.Eqv (Dyad.addOne p1.lo) (Dyad.ofNat (n1 + 1)) := Dyad.eqv_trans (Dyad.addOne_congr hn1) (Dyad.addOne_ofNat n1)
    have hle1 : Dyad.Le Dyad.one (Dyad.addOne p1.lo) :=
      (Dyad.le_congr (Dyad.eqv_refl Dyad.one) (Dyad.eqv_symm hadd1)).mp (Dyad.ofNat_le_iff (m := 1) (n := n1 + 1) |>.mpr (by omega))
    unfold MergedBitPiece.liftPiece Dyad.maxD; dsimp only; rw [Dyad.leb_true_iff.mpr hle1]; exact ⟨n1 + 1, hadd1⟩
  · -- `offInt`: `scale2 (1 - 2^{slope} + offset) k1 = 2^{k1} - 1 + z1`
    have hoff : Dyad.Eqv (MergedBitPiece.liftPiece p1).offset
        (Dyad.add (Dyad.sub Dyad.one (Dyad.scale2 Dyad.one p1.slope)) p1.offset) :=
      Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _)
        (Dyad.add_congr (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _) (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2Align_eqv_scale2 _ _))) (Dyad.eqv_refl _))
    have hsc1 := Dyad.scale2_congr (-p1.slope) hoff; have hsc2 := Dyad.scale2_add_dyad (Dyad.sub Dyad.one (Dyad.scale2 Dyad.one p1.slope)) p1.offset (-p1.slope)
    have hsc3 := Dyad.scale2_sub_dyad Dyad.one (Dyad.scale2 Dyad.one p1.slope) (-p1.slope)
    have h1sc : Dyad.Eqv (Dyad.scale2 Dyad.one (-p1.slope)) ⟨(2 ^ k1 : Int), 0⟩ := by
      rw [hk1]; have h := Dyad.scale2_int_nonneg 1 k1; simp only [Int.one_mul] at h; exact h
    have h2sc : Dyad.Eqv (Dyad.scale2 (Dyad.scale2 Dyad.one p1.slope) (-p1.slope)) ⟨1, 0⟩ := Dyad.scale2_scale2_neg Dyad.one p1.slope
    refine ⟨(2 ^ k1 : Int) - 1 + z1, ?_⟩
    exact Dyad.eqv_trans hsc1 (Dyad.eqv_trans hsc2 (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans hsc3
        (Dyad.eqv_trans (Dyad.sub_congr h1sc h2sc) (Dyad.int_sub_eqv _ _))) hz1)
        (Dyad.int_add_eqv _ _)))
  · -- `belowLo`
    intro y hy0 hyle
    cases hy1 : Dyad.leb y Dyad.one with
    | true =>
      have h1 := Dyad.leb_true_iff.mp hy1; exact (Dyad.le_congr (Dyad.eqv_symm (DyadHomeo.lift_of_le_one u h1)) (Dyad.eqv_refl _)).mp
        (Dyad.le_trans h1 (Dyad.ofNat_le_iff (m := 1) (n := K + 1) |>.mpr (by omega)))
    | false =>
      have h1 := Dyad.leb_false_iff.mp hy1
      have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne y) := by
        unfold Dyad.Lt Dyad.one at h1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at h1 ⊢; omega
      have hadd1 : Dyad.Le Dyad.one (Dyad.addOne p1.lo) := by
        have h := Dyad.eqv_trans (Dyad.addOne_congr hn1) (Dyad.addOne_ofNat n1)
        exact (Dyad.le_congr (Dyad.eqv_refl Dyad.one) (Dyad.eqv_symm h)).mp (Dyad.ofNat_le_iff (m := 1) (n := n1 + 1) |>.mpr (by omega))
      have hyle' : Dyad.Le y (Dyad.addOne p1.lo) := by
        unfold MergedBitPiece.liftPiece Dyad.maxD at hyle; dsimp only at hyle; rwa [Dyad.leb_true_iff.mpr hadd1] at hyle
      have hsub_le : Dyad.Le (Dyad.subOne y) p1.lo := by
        rw [← Dyad.addOne_le_addOne]; exact (Dyad.le_congr (Dyad.eqv_symm (Dyad.addOne_subOne y)) (Dyad.eqv_refl _)).mp hyle'
      have huK := hp1.belowLo (Dyad.subOne y) hsub_pos hsub_le; have haddK := (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.addOne_ofNat K)).mp (Dyad.addOne_le_addOne.mpr huK)
      exact (Dyad.le_congr (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one u h1)) (Dyad.eqv_refl _)).mp haddK
private theorem contMonoPieceInv_genX (y : Dyad) :
    ContMonoPieceInv 1 DyadHomeo.genX (MergedBitPiece.pieceGenX y) := by
  unfold MergedBitPiece.pieceGenX
  cases Dyad.leb y Dyad.two with
  | true =>
    simp only [ite_true]
    refine ⟨MergedBitPiece.pieceGenXLow_sound, by decide, ⟨0, Dyad.eqv_refl _⟩, ⟨0, rfl⟩, ?_⟩
    intro z hz0 hzle; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hz0 hzle))
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨MergedBitPiece.pieceGenXHigh_sound, by decide, ⟨2, Dyad.eqv_refl _⟩, ⟨-1, by unfold MergedBitPiece.pieceGenXHigh Dyad.scale2 Dyad.Eqv Dyad.negOne; decide⟩, ?_⟩
    intro z _ hzle; apply (Dyad.le_congr (Dyad.eqv_symm (DyadHomeo.genX_of_le_two hzle)) (Dyad.eqv_refl _)).mp
    unfold MergedBitPiece.pieceGenXHigh Dyad.Le Dyad.two at hzle; unfold Dyad.Le Dyad.half Dyad.ofNat; dsimp only at hzle ⊢
    rw [Int.pow_succ]; omega
theorem cacheMonoPieceInv_insertAt {dag : List DAGGate} {c : DAGCache} {v : Nat} {pc : MergedBitPiece}
    (hinv : CacheMonoPieceInv dag c)
    (he : IsExpMonoGate dag v → ExpMonoPieceInv (monoHeight dag v) (evalDAG dag v) pc)
    (hc : IsContMonoGate dag v → ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) pc) :
    CacheMonoPieceInv dag (insertAt c v pc) := by
  refine ⟨?_, ?_⟩
  · intro w hw hwe p hmem; unfold insertAt at hmem
    by_cases h : w = v
    · subst h; simp only [ite_true, List.mem_cons] at hmem
      cases hmem with | inl h1 => subst h1; exact he hwe | inr h2 => exact hinv.expInv w hw hwe p h2
    · simp only [h, ite_false] at hmem; exact hinv.expInv w hw hwe p hmem
  · intro w hw hwc p hmem; unfold insertAt at hmem
    by_cases h : w = v
    · subst h; simp only [ite_true, List.mem_cons] at hmem
      cases hmem with | inl h1 => subst h1; exact hc hwc | inr h2 => exact hinv.contInv w hw hwc p h2
    · simp only [h, ite_false] at hmem; exact hinv.contInv w hw hwc p hmem

/-- `evalGate` unconditionally preserves `CacheMonoPieceInv` on ANY `DAGWF` `CompDAG`! -/
theorem evalGate_preserves_cacheMonoPieceInv {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad), v < dag.length → v < fuel → Dyad.Lt Dyad.zero x → CacheSound dag c → CacheNoDup c → CacheMonoPieceInv dag c →
      let r := evalGate dag C0 fuel c v x
      CacheMonoPieceInv dag r.cache ∧
      (IsExpMonoGate dag v → ExpMonoPieceInv (monoHeight dag v) (evalDAG dag v) r.piece) ∧
      (IsContMonoGate dag v → ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) r.piece) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x hv hf hx hcs hnd hinv; have hgate := hwf v hv; have hdagEq : evalDAG dag v = evalDAGAux dag (f + 1) v := (evalDAG_eq_of_lt_fuel hwf hv hf).symm
    have hmhEq : monoHeight dag v = monoHeightAux dag (f + 1) v := (monoHeight_eq_of_lt_fuel hwf hv hf).symm; unfold evalGate; dsimp only
    cases hfind : findCoveringPiece (c v) x with
    | some pc =>
      rcases findCoveringPiece_spec hfind with ⟨hmem, _⟩
      exact ⟨hinv, fun he => hinv.expInv v hv he pc hmem, fun hc => hinv.contInv v hv hc pc hmem⟩
    | none =>
      dsimp only
      cases hg : dag.getD v .id with
      | id =>
        have hsem : evalDAG dag v = DyadHomeo.id := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have he : ExpMonoPieceInv (monoHeight dag v) (evalDAG dag v) MergedBitPiece.pieceId := by
          rw [hsem]; exact ⟨MergedBitPiece.pieceId_sound, by decide, fun _ h => by cases h⟩
        have hc : ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) MergedBitPiece.pieceId := by
          rw [hsem]
          refine ⟨MergedBitPiece.pieceId_sound, by decide, ⟨0, Dyad.eqv_refl _⟩, ⟨0, rfl⟩, ?_⟩
          intro y hy0 hyle; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hy0 hyle))
        exact ⟨cacheMonoPieceInv_insertAt hinv (fun _ => he) (fun _ => hc), fun _ => he, fun _ => hc⟩
      | genx =>
        have hsem : evalDAG dag v = DyadHomeo.genx := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have hmh : monoHeight dag v = 1 := by rw [hmhEq]; unfold monoHeightAux; rw [hg]
        have hnotC : ¬ IsContMonoGate dag v := by
          intro hc; have h1 : isContMonoAux dag (f + 1) v = true := by rw [isContMonoGate_eq_of_lt_fuel hwf hv hf]; exact hc
          unfold isContMonoAux at h1; rw [hg] at h1; cases h1
        have he : ExpMonoPieceInv (monoHeight dag v) (evalDAG dag v) (MergedBitPiece.pieceGenx x) := by
          rw [hsem, hmh]; unfold MergedBitPiece.pieceGenx
          cases Dyad.leb x Dyad.one with
          | true =>
            refine ⟨MergedBitPiece.pieceGenxLow_sound, by decide, fun uHi hhi => ?_⟩
            cases hhi
            exact ⟨Dyad.le_refl Dyad.one, 2, by decide, by unfold MergedBitPiece.apply Dyad.addAlign Dyad.scale2Align Dyad.Eqv Dyad.one Dyad.ofNat; decide⟩
          | false => exact ⟨MergedBitPiece.pieceGenxHigh_sound, by decide, fun _ h => by cases h⟩
        exact ⟨cacheMonoPieceInv_insertAt hinv (fun _ => he) (fun hc => False.elim (hnotC hc)), fun _ => he, fun hc => False.elim (hnotC hc)⟩
      | genX =>
        have hsem : evalDAG dag v = DyadHomeo.genX := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have hmh : monoHeight dag v = 1 := by rw [hmhEq]; unfold monoHeightAux; rw [hg]
        have hnotE : ¬ IsExpMonoGate dag v := by
          intro he; have h1 : isExpMonoAux dag (f + 1) v = true := by rw [isExpMonoGate_eq_of_lt_fuel hwf hv hf]; exact he
          unfold isExpMonoAux at h1; rw [hg] at h1; cases h1
        have hc : ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) (MergedBitPiece.pieceGenX x) := by
          rw [hsem, hmh]; exact contMonoPieceInv_genX x
        exact ⟨cacheMonoPieceInv_insertAt hinv (fun he => False.elim (hnotE he)) (fun _ => hc), fun he => False.elim (hnotE he), fun _ => hc⟩
      | lift u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.lift (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]
        have hmh : monoHeight dag v = monoHeight dag u + 1 := by
          rw [hmhEq]; unfold monoHeightAux; rw [hg]; dsimp only; rw [monoHeight_eq_of_lt_fuel hwf hu_lt hu_f]
        have he_u : IsExpMonoGate dag v → IsExpMonoGate dag u := by
          intro hve
          have h1 : isExpMonoAux dag (f + 1) v = true := by rw [isExpMonoGate_eq_of_lt_fuel hwf hv hf]; exact hve
          unfold isExpMonoAux at h1; rw [hg] at h1; dsimp only at h1; unfold IsExpMonoGate; rw [← isExpMonoGate_eq_of_lt_fuel hwf hu_lt hu_f]; exact h1
        have hc_u : IsContMonoGate dag v → IsContMonoGate dag u := by
          intro hvc
          have h1 : isContMonoAux dag (f + 1) v = true := by rw [isContMonoGate_eq_of_lt_fuel hwf hv hf]; exact hvc
          unfold isContMonoAux at h1; rw [hg] at h1; dsimp only at h1; unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel hwf hu_lt hu_f]; exact h1
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have he : ExpMonoPieceInv (monoHeight dag v) (evalDAG dag v) MergedBitPiece.pieceLiftLow := by
            rw [hsem, hmh]
            refine ⟨MergedBitPiece.pieceLiftLow_sound _, by decide, fun uHi hhi => ?_⟩
            cases hhi
            exact ⟨Dyad.ofNat_le_iff (m := 1) (n := monoHeight dag u + 1) |>.mpr (by omega), 1, Nat.le_refl 1, rfl⟩
          have hc : ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) MergedBitPiece.pieceLiftLow := by
            rw [hsem, hmh]
            refine ⟨MergedBitPiece.pieceLiftLow_sound _, by decide, ⟨0, Dyad.eqv_refl _⟩, ⟨0, rfl⟩, ?_⟩
            intro y hy0 hyle; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hy0 hyle))
          exact ⟨cacheMonoPieceInv_insertAt hinv (fun _ => he) (fun _ => hc), fun _ => he, fun _ => hc⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
          have hih := ih c u (Dyad.subOne x) hu_lt hu_f hsub_pos hcs hnd hinv
          generalize hr1eq : evalGate dag C0 f c u (Dyad.subOne x) = r1 at hih ⊢
          rcases hih with ⟨hinv1, he1, hc1⟩
          have he : IsExpMonoGate dag v → ExpMonoPieceInv (monoHeight dag v) (evalDAG dag v) (MergedBitPiece.liftPiece r1.piece) := by
            intro hve; rw [hsem, hmh]; exact expMonoPieceInv_lift (he1 (he_u hve))
          have hc : IsContMonoGate dag v → ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) (MergedBitPiece.liftPiece r1.piece) := by
            intro hvc; rw [hsem, hmh]; exact contMonoPieceInv_lift (hc1 (hc_u hvc))
          exact ⟨cacheMonoPieceInv_insertAt hinv1 he hc, he, hc⟩
      | bfBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.betaFreeBridge (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]
        have hmh : monoHeight dag v = monoHeight dag u + 1 := by
          rw [hmhEq]; unfold monoHeightAux; rw [hg]; dsimp only; rw [monoHeight_eq_of_lt_fuel hwf hu_lt hu_f]
        have hnotE : ¬ IsExpMonoGate dag v := by
          intro he; have h1 : isExpMonoAux dag (f + 1) v = true := by rw [isExpMonoGate_eq_of_lt_fuel hwf hv hf]; exact he
          unfold isExpMonoAux at h1; rw [hg] at h1; cases h1
        have hc_u : IsContMonoGate dag v → IsContMonoGate dag u := by
          intro hvc
          have h1 : isContMonoAux dag (f + 1) v = true := by rw [isContMonoGate_eq_of_lt_fuel hwf hv hf]; exact hvc
          unfold isContMonoAux at h1; rw [hg] at h1; dsimp only at h1; unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel hwf hu_lt hu_f]; exact h1
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hc : ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) MergedBitPiece.pieceBFFirewall := by
            rw [hsem, hmh]
            refine ⟨MergedBitPiece.pieceBFFirewall_sound _, by decide, ⟨0, Dyad.eqv_refl _⟩, ⟨0, rfl⟩, ?_⟩
            intro y hy0 hyle; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hy0 hyle))
          exact ⟨cacheMonoPieceInv_insertAt hinv (fun he => False.elim (hnotE he)) (fun _ => hc), fun he => False.elim (hnotE he), fun _ => hc⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
          have hih := ih c u (Dyad.subOne x) hu_lt hu_f hsub_pos hcs hnd hinv; have hsp1 := evalGate_spec hwf C0 f c u (Dyad.subOne x) hu_lt hu_f hsub_pos hcs hnd
          generalize hr1eq : evalGate dag C0 f c u (Dyad.subOne x) = r1 at hih hsp1 ⊢
          rcases hih with ⟨hinv1, _, hc1⟩
          let pLift := MergedBitPiece.liftPiece r1.piece; let y1 := pLift.apply x; let pX := MergedBitPiece.pieceGenX y1; let pc := MergedBitPiece.comp pLift pX
          have hpLift_d : pLift.InDom x := (MergedBitPiece.liftPiece_inDom_iff r1.piece x).mpr ⟨hx1, hsp1.2.1⟩
          have hy1_pos : Dyad.Lt Dyad.zero y1 := by
            have hupos : ∀ z, Dyad.Lt Dyad.zero z → Dyad.Lt Dyad.zero ((evalDAG dag u).fwd z) := fun z hz => evalDAG_pos_direct hwf hu_lt hz
            have heqv := (MergedBitPiece.liftPiece_sound hsp1.1) x hpLift_d; exact (Dyad.lt_congr (Dyad.eqv_refl _) heqv).mp (lift_pos hupos hx)
          have hpX_d : pX.InDom y1 := MergedBitPiece.pieceGenX_inDom hy1_pos
          have hc : IsContMonoGate dag v → ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) pc := by
            intro hvc
            have hmax : Nat.max (monoHeight dag u + 1) 1 = monoHeight dag u + 1 := Nat.max_eq_left (by omega)
            rw [hsem, hmh, ← hmax]; exact contMonoPieceInv_comp (contMonoPieceInv_lift (hc1 (hc_u hvc))) (contMonoPieceInv_genX y1)
              hpLift_d hpX_d (fun z hz => lift_pos (fun a ha => evalDAG_pos_direct hwf hu_lt ha) hz)
              (fun z hz => DyadHomeo.genX_le_id hz)
          exact ⟨cacheMonoPieceInv_insertAt hinv1 (fun he => False.elim (hnotE he)) hc, fun he => False.elim (hnotE he), hc⟩
      | nbBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have hnotE : ¬ IsExpMonoGate dag v := by
          intro he; have h1 : isExpMonoAux dag (f + 1) v = true := by rw [isExpMonoGate_eq_of_lt_fuel hwf hv hf]; exact he
          unfold isExpMonoAux at h1; rw [hg] at h1; cases h1
        have hnotC : ¬ IsContMonoGate dag v := by
          intro hc; have h1 : isContMonoAux dag (f + 1) v = true := by rw [isContMonoGate_eq_of_lt_fuel hwf hv hf]; exact hc
          unfold isContMonoAux at h1; rw [hg] at h1; cases h1
        have hy1_pos : Dyad.Lt Dyad.zero ((MergedBitPiece.pieceGenX x).apply x) :=
          (Dyad.lt_congr (Dyad.eqv_refl _) ((MergedBitPiece.pieceGenX_sound x) x (MergedBitPiece.pieceGenX_inDom hx))).mp (genX_pos hx)
        have hih := ih c u ((MergedBitPiece.pieceGenX x).apply x) hu_lt hu_f hy1_pos hcs hnd hinv
        exact ⟨cacheMonoPieceInv_insertAt hih.1 (fun he => False.elim (hnotE he)) (fun hc => False.elim (hnotC hc)),
               fun he => False.elim (hnotE he), fun hc => False.elim (hnotC hc)⟩
      | cat u w =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt := Nat.lt_trans hgate.1 hv; have hw_lt := Nat.lt_trans hgate.2 hv
        have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f, evalDAG_eq_of_lt_fuel hwf hw_lt hw_f]
        have hmh : monoHeight dag v = Nat.max (monoHeight dag u) (monoHeight dag w) := by
          rw [hmhEq]; unfold monoHeightAux; rw [hg]; dsimp only; rw [monoHeight_eq_of_lt_fuel hwf hu_lt hu_f, monoHeight_eq_of_lt_fuel hwf hw_lt hw_f]
        have he_uw : IsExpMonoGate dag v → IsExpMonoGate dag u ∧ IsExpMonoGate dag w := by
          intro hve
          have h1 : isExpMonoAux dag (f + 1) v = true := by rw [isExpMonoGate_eq_of_lt_fuel hwf hv hf]; exact hve
          unfold isExpMonoAux at h1; rw [hg] at h1; dsimp only at h1; rw [Bool.and_eq_true] at h1
          exact ⟨by unfold IsExpMonoGate; rw [← isExpMonoGate_eq_of_lt_fuel hwf hu_lt hu_f]; exact h1.1,
                 by unfold IsExpMonoGate; rw [← isExpMonoGate_eq_of_lt_fuel hwf hw_lt hw_f]; exact h1.2⟩
        have hc_uw : IsContMonoGate dag v → IsContMonoGate dag u ∧ IsContMonoGate dag w := by
          intro hvc
          have h1 : isContMonoAux dag (f + 1) v = true := by rw [isContMonoGate_eq_of_lt_fuel hwf hv hf]; exact hvc
          unfold isContMonoAux at h1; rw [hg] at h1; dsimp only at h1; rw [Bool.and_eq_true] at h1
          exact ⟨by unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel hwf hu_lt hu_f]; exact h1.1,
                 by unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel hwf hw_lt hw_f]; exact h1.2⟩
        have hsp1 := evalGate_spec hwf C0 f c u x hu_lt hu_f hx hcs hnd; have hih1 := ih c u x hu_lt hu_f hx hcs hnd hinv
        generalize hr1eq : evalGate dag C0 f c u x = r1 at hsp1 hih1 ⊢
        rcases hsp1 with ⟨hp1_s, hp1_d, hout1, hcs1, _, _, hnd1, _, _, _⟩; rcases hih1 with ⟨hinv1, he1, hc1⟩
        have hy1_pos : Dyad.Lt Dyad.zero r1.out := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout1)).mp (evalDAG_pos_direct hwf hu_lt hx)
        have hsp2 := evalGate_spec hwf C0 f r1.cache w r1.out hw_lt hw_f hy1_pos hcs1 hnd1; have hih2 := ih r1.cache w r1.out hw_lt hw_f hy1_pos hcs1 hnd1 hinv1
        generalize hr2eq : evalGate dag C0 f r1.cache w r1.out = r2 at hsp2 hih2 ⊢
        rcases hsp2 with ⟨_, hp2_d, _, _, _, _, _, _, _, _⟩; rcases hih2 with ⟨hinv2, he2, hc2⟩
        have hout1_eqv : Dyad.Eqv r1.out (r1.piece.apply x) := Dyad.eqv_trans hout1 (hp1_s x hp1_d)
        have hp2_d' : r2.piece.InDom (r1.piece.apply x) := (r2.piece.inDom_congr hout1_eqv).mp hp2_d
        have he : IsExpMonoGate dag v → ExpMonoPieceInv (monoHeight dag v) (evalDAG dag v) (MergedBitPiece.comp r1.piece r2.piece) := by
          intro hve; rcases he_uw hve with ⟨hue, hwe⟩; rw [hsem, hmh]
          have hgu := (expMono_ge_id_and_posNat hwf (u + 1) u hu_lt (Nat.lt_succ_self u) hue).1
          have hnw := (expMono_ge_id_and_posNat hwf (w + 1) w hw_lt (Nat.lt_succ_self w) hwe).2; exact expMonoPieceInv_comp (he1 hue) (he2 hwe) hp1_d hp2_d' hgu hnw hx
        have hc : IsContMonoGate dag v → ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) (MergedBitPiece.comp r1.piece r2.piece) := by
          intro hvc; rcases hc_uw hvc with ⟨huc, hwc⟩; rw [hsem, hmh]; exact contMonoPieceInv_comp (hc1 huc) (hc2 hwc) hp1_d hp2_d'
            (fun z hz => evalDAG_pos_direct hwf hu_lt hz)
            (fun z hz => contMono_le_id hwf (w + 1) w hw_lt (Nat.lt_succ_self w) hwc z hz)
        exact ⟨cacheMonoPieceInv_insertAt hinv2 he hc, he, hc⟩

-- =============================================================================
-- Global-Coordinate Monotonicity on `evalGateLiftLog` & Exact Counting Bounds
-- =============================================================================

/-- Pairwise chronological relation `PairwiseRel R xs`: `R a b` for every `a` strictly before `b` in `xs`. -/
def PairwiseRel {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | a :: rest => (∀ b ∈ rest, R a b) ∧ PairwiseRel R rest
theorem pairwiseRel_append {α : Type} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : PairwiseRel R l1) (h2 : PairwiseRel R l2)
    (hcross : ∀ a ∈ l1, ∀ b ∈ l2, R a b) :
    PairwiseRel R (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    refine ⟨?_, ih h1.2 (fun a ha b hb => hcross a (List.mem_cons_of_mem _ ha) b hb)⟩
    intro b hb; rcases List.mem_append.mp hb with hb1 | hb2
    · exact h1.1 b hb1
    · exact hcross x (List.mem_cons_self ..) b hb2
theorem pairwiseRel_filter {α : Type} {R : α → α → Prop} (p : α → Bool) :
    ∀ {l : List α}, PairwiseRel R l → PairwiseRel R (l.filter p)
  | [], _ => trivial
  | a :: rest, ⟨ha, hrest⟩ => by
    simp only [List.filter_cons]
    cases p a with
    | false => exact pairwiseRel_filter p hrest
    | true => refine ⟨fun b hb => ha b (List.mem_filter.mp hb).1, pairwiseRel_filter p hrest⟩

/-- Global-coordinate Miss-Log invariant for `ExpMono`:
    Every miss stays within `[x + d, y + d]`, every later miss at the same gate occurs at
    higher/equal global coordinate AND misses the earlier inserted piece! -/
def ExpLogOk (dag : List DAGGate) (v : Nat) (x y : Dyad) (d : Nat) (log : List MissRec) : Prop := (∀ m ∈ log, m.gate ≤ v ∧ m.gate + m.liftOff ≤ v + d ∧
    Dyad.Lt Dyad.zero m.xIn ∧
    IsExpMonoGate dag m.gate ∧
    ExpMonoPieceInv (monoHeight dag m.gate) (evalDAG dag m.gate) m.piece ∧
    m.piece.InDom m.xIn ∧
    Dyad.Eqv m.xOut ((evalDAG dag m.gate).fwd m.xIn) ∧
    Dyad.Le m.xIn m.xOut ∧
    Dyad.Le (Dyad.add x (Dyad.ofNat d)) (Dyad.add m.xIn (Dyad.ofNat m.liftOff)) ∧
    Dyad.Le (Dyad.add m.xOut (Dyad.ofNat m.liftOff)) (Dyad.add y (Dyad.ofNat d))) ∧
  PairwiseRel (fun m1 m2 =>
    m1.gate = m2.gate → Dyad.Le (Dyad.add m1.xOut (Dyad.ofNat m1.liftOff)) (Dyad.add m2.xIn (Dyad.ofNat m2.liftOff)) ∧ ¬ m1.piece.InDom m2.xIn) log

/-- Global-coordinate Miss-Log invariant for `ContMono`:
    Exact dual — global coordinate is non-increasing (`y + d ≤ m.xOut + m.d ≤ m.xIn + m.d ≤ x + d`)! -/
def ContLogOk (dag : List DAGGate) (v : Nat) (x y : Dyad) (d : Nat) (log : List MissRec) : Prop := (∀ m ∈ log, m.gate ≤ v ∧ m.gate + m.liftOff ≤ v + d ∧
    Dyad.Lt Dyad.zero m.xIn ∧
    IsContMonoGate dag m.gate ∧
    ContMonoPieceInv (monoHeight dag m.gate) (evalDAG dag m.gate) m.piece ∧
    m.piece.InDom m.xIn ∧
    Dyad.Eqv m.xOut ((evalDAG dag m.gate).fwd m.xIn) ∧
    Dyad.Le m.xOut m.xIn ∧
    Dyad.Le (Dyad.add m.xIn (Dyad.ofNat m.liftOff)) (Dyad.add x (Dyad.ofNat d)) ∧
    Dyad.Le (Dyad.add y (Dyad.ofNat d)) (Dyad.add m.xOut (Dyad.ofNat m.liftOff))) ∧
  PairwiseRel (fun m1 m2 =>
    m1.gate = m2.gate → Dyad.Le (Dyad.add m2.xIn (Dyad.ofNat m2.liftOff)) (Dyad.add m1.xOut (Dyad.ofNat m1.liftOff)) ∧ ¬ m1.piece.InDom m2.xIn) log

/-- Every miss recorded in `r.log` has its piece present in `r.cache m.gate` and missed all pieces in `c m.gate`. -/
theorem evalGateLiftLog_log_cache_spec {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad) (d : Nat), v < dag.length → v < fuel →
      let r := evalGateLiftLog dag C0 fuel c v x d
      (∀ m ∈ r.log, m.piece ∈ r.cache m.gate ∧ ∀ pc ∈ c m.gate, ¬ pc.InDom m.xIn) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x d hv hf; have hgate := hwf v hv; unfold evalGateLiftLog; dsimp only
    cases hfind : findCoveringPiece (c v) x with
    | some _ => dsimp only; intro _ hm; cases hm
    | none =>
      dsimp only; have hnone := findCoveringPiece_none_iff.mp hfind
      have hself : ∀ (c' : DAGCache) (pc : MergedBitPiece) (y : Dyad), CacheSub c c' → (∀ p ∈ c v, ¬ p.InDom x) →
          (∀ m ∈ ([⟨v, d, x, y, pc⟩] : List MissRec), m.piece ∈ insertAt c' v pc m.gate ∧ ∀ p ∈ c m.gate, ¬ p.InDom m.xIn) := by
        intro c' pc y _ hn m hm; rcases List.mem_singleton.mp hm with rfl; exact ⟨by unfold insertAt; simp, hn⟩
      cases hg : dag.getD v .id with
      | id => dsimp only; exact hself c _ _ (cacheSub_refl c) hnone
      | genx => dsimp only; exact hself c _ _ (cacheSub_refl c) hnone
      | genX => dsimp only; exact hself c _ _ (cacheSub_refl c) hnone
      | lift u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt := Nat.lt_trans hgate hv
        cases Dyad.leb x Dyad.one with
        | true => simp only [ite_true]; exact hself c _ _ (cacheSub_refl c) hnone
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have h1 := ih c u (Dyad.subOne x) (d + 1) hu_lt (by omega)
          intro m hm; rcases List.mem_append.mp hm with hm1 | hm2
          · rcases h1 m hm1 with ⟨hin, hnot⟩; exact ⟨cacheSub_insertAt _ v _ m.gate m.piece hin, hnot⟩
          · rcases List.mem_singleton.mp hm2 with rfl
            exact ⟨by unfold insertAt; simp, hnone⟩
      | bfBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt := Nat.lt_trans hgate hv
        cases Dyad.leb x Dyad.one with
        | true => simp only [ite_true]; exact hself c _ _ (cacheSub_refl c) hnone
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have h1 := ih c u (Dyad.subOne x) (d + 1) hu_lt (by omega)
          intro m hm; rcases List.mem_append.mp hm with hm1 | hm2
          · rcases h1 m hm1 with ⟨hin, hnot⟩; exact ⟨cacheSub_insertAt _ v _ m.gate m.piece hin, hnot⟩
          · rcases List.mem_singleton.mp hm2 with rfl
            exact ⟨by unfold insertAt; simp, hnone⟩
      | nbBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt := Nat.lt_trans hgate hv
        have h1 := ih c u ((MergedBitPiece.pieceGenX x).apply x) d hu_lt (by omega)
        intro m hm; rcases List.mem_append.mp hm with hm1 | hm2
        · rcases h1 m hm1 with ⟨hin, hnot⟩; exact ⟨cacheSub_insertAt _ v _ m.gate m.piece hin, hnot⟩
        · rcases List.mem_singleton.mp hm2 with rfl
          exact ⟨by unfold insertAt; simp, hnone⟩
      | cat u w =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt := Nat.lt_trans hgate.1 hv; have hw_lt := Nat.lt_trans hgate.2 hv
        have h1 := ih c u x d hu_lt (by omega)
        have hsp1 := evalGate_spec hwf C0 f c u x hu_lt (by omega)
        have heq1 := evalGateLiftLog_eq_evalGate dag C0 f c u x d
        generalize hr1eq : evalGateLiftLog dag C0 f c u x d = r1 at h1 heq1 ⊢
        have h2 := ih r1.cache w r1.out d hw_lt (by omega)
        have heq2 := evalGateLiftLog_eq_evalGate dag C0 f r1.cache w r1.out d
        generalize hr2eq : evalGateLiftLog dag C0 f r1.cache w r1.out d = r2 at h2 heq2 ⊢
        -- Note: `CacheSub c r1.cache` and `CacheSub r1.cache r2.cache` hold unconditionally by fuel induction!
        have hsub12 : ∀ (cA : DAGCache) (g : Nat) (z : Dyad), g < dag.length →
            CacheSub cA (evalGate dag C0 f cA g z).cache := by
          clear h1 h2 hsp1 heq1 heq2 hr1eq hr2eq hgate hu_lt hw_lt hnone hfind hg; intro cA g z hgA
          -- Simple unconditional CacheSub for evalGate:
          suffices ∀ (k : Nat) (ck : DAGCache) (vk : Nat) (zk : Dyad), CacheSub ck (evalGate dag C0 k ck vk zk).cache from
            this f cA g z
          intro k
          induction k with
          | zero => intro ck _ _; exact cacheSub_refl ck
          | succ k' ihk =>
            intro ck vk zk; unfold evalGate; dsimp only
            cases findCoveringPiece (ck vk) zk with
            | some _ => exact cacheSub_refl ck
            | none =>
              cases dag.getD vk .id with
              | id | genx | genX => exact cacheSub_insertAt ck vk _
              | lift u' | bfBridge u' =>
                cases Dyad.leb zk Dyad.one with
                | true => exact cacheSub_insertAt ck vk _
                | false => exact cacheSub_trans (ihk ck u' _) (cacheSub_insertAt _ vk _)
              | nbBridge u' => exact cacheSub_trans (ihk ck u' _) (cacheSub_insertAt _ vk _)
              | cat u' w' => exact cacheSub_trans (cacheSub_trans (ihk ck u' _) (ihk _ w' _)) (cacheSub_insertAt _ vk _)
        have hsub_c_r1 : CacheSub c r1.cache := by rw [heq1.2.2.1]; exact hsub12 c u x hu_lt
        have hsub_r1_r2 : CacheSub r1.cache r2.cache := by rw [heq2.2.2.1]; exact hsub12 r1.cache w r1.out hw_lt
        intro m hm; rcases List.mem_append.mp hm with hm12 | hm3
        · rcases List.mem_append.mp hm12 with hm1 | hm2
          · rcases h1 m hm1 with ⟨hin1, hnot1⟩; exact ⟨cacheSub_insertAt r2.cache v _ m.gate m.piece (hsub_r1_r2 m.gate m.piece hin1), hnot1⟩
          · rcases h2 m hm2 with ⟨hin2, hnot2⟩
            exact ⟨cacheSub_insertAt r2.cache v _ m.gate m.piece hin2, fun p hp => hnot2 p (hsub_c_r1 m.gate p hp)⟩
        · rcases List.mem_singleton.mp hm3 with rfl
          exact ⟨by unfold insertAt; simp, hnone⟩
private theorem add_subOne_addOne_nat (x : Dyad) (d : Nat) :
    Dyad.Eqv (Dyad.add (Dyad.subOne x) (Dyad.ofNat (d + 1))) (Dyad.add x (Dyad.ofNat d)) := by
  have h1 := Dyad.add_congr (Dyad.subOne_eqv_sub_one x) (Dyad.eqv_symm (Dyad.ofNat_add d 1))
  have h2 := Dyad.eqv_trans h1 (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm (Dyad.ofNat d) Dyad.one))
  have h3 := Dyad.eqv_trans h2 (Dyad.eqv_symm (Dyad.add_assoc (Dyad.sub x Dyad.one) Dyad.one (Dyad.ofNat d)))
  exact Dyad.eqv_trans h3 (Dyad.add_congr (Dyad.add_sub_cancel x Dyad.one) (Dyad.eqv_refl _))
private theorem add_addOne_nat (x : Dyad) (d : Nat) :
    Dyad.Eqv (Dyad.add x (Dyad.ofNat (d + 1))) (Dyad.add (Dyad.addOne x) (Dyad.ofNat d)) := by
  have h1 := Dyad.add_congr (Dyad.eqv_refl x)
    (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.ofNat_add d 1)) (Dyad.add_comm (Dyad.ofNat d) Dyad.one))
  have h2 := Dyad.eqv_trans h1 (Dyad.eqv_symm (Dyad.add_assoc x Dyad.one (Dyad.ofNat d)))
  exact Dyad.eqv_trans h2 (Dyad.add_congr (Dyad.eqv_symm (Dyad.addOne_eqv_add_one x)) (Dyad.eqv_refl _))

/-- Global-coordinate monotonicity theorem for `ExpMono` calls on `evalGateLiftLog`. -/
theorem evalGateLiftLog_expLogOk {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad) (d : Nat), v < dag.length → v < fuel → Dyad.Lt Dyad.zero x →
      IsExpMonoGate dag v → CacheSound dag c → CacheNoDup c → CacheMonoPieceInv dag c →
      let r := evalGateLiftLog dag C0 fuel c v x d
      ExpLogOk dag v x r.out d r.log := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x d hv hf hx hve hcs hnd hinv; have hgate := hwf v hv; have hsp := evalGate_spec hwf C0 (f + 1) c v x hv hf hx hcs hnd
    have hminv := evalGate_preserves_cacheMonoPieceInv hwf C0 (f + 1) c v x hv hf hx hcs hnd hinv; have heq0 := evalGateLiftLog_eq_evalGate dag C0 (f + 1) c v x d
    have hge_v := (expMono_ge_id_and_posNat hwf (v + 1) v hv (Nat.lt_succ_self v) hve).1
    have hout_ge : Dyad.Le x (evalGateLiftLog dag C0 (f + 1) c v x d).out := by
      rw [heq0.2.1]; exact (Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm hsp.2.2.1)).mp (hge_v x hx)
    have hsingle : ∀ (pc : MergedBitPiece) (y : Dyad), ExpMonoPieceInv (monoHeight dag v) (evalDAG dag v) pc →
        pc.InDom x → Dyad.Eqv y ((evalDAG dag v).fwd x) → Dyad.Le x y →
        ExpLogOk dag v x y d [⟨v, d, x, y, pc⟩] := by
      intro pc y hpi hdom hy hxy
      refine ⟨fun m hm => ?_, ⟨(fun _ h => by cases h), trivial⟩⟩
      rcases List.mem_singleton.mp hm with rfl; exact ⟨Nat.le_refl _, Nat.le_refl _, hx, hve, hpi, hdom, hy, hxy, Dyad.le_refl _, Dyad.le_refl _⟩
    unfold evalGateLiftLog; dsimp only
    cases hfind : findCoveringPiece (c v) x with
    | some _ => dsimp only; exact ⟨(fun _ h => by cases h), trivial⟩
    | none =>
      dsimp only; have hpi_self : ExpMonoPieceInv (monoHeight dag v) (evalDAG dag v) (evalGate dag C0 (f + 1) c v x).piece := hminv.2.1 hve
      have hdom_self : (evalGate dag C0 (f + 1) c v x).piece.InDom x := hsp.2.1
      have hout_self : Dyad.Eqv (evalGate dag C0 (f + 1) c v x).out ((evalDAG dag v).fwd x) := hsp.2.2.1
      have hve' : isExpMonoAux dag (f + 1) v = true := by rw [isExpMonoGate_eq_of_lt_fuel hwf hv hf]; exact hve
      unfold isExpMonoAux at hve'
      cases hg : dag.getD v .id with
      | id =>
        dsimp only
        have hp_eq : MergedBitPiece.pieceId = (evalGate dag C0 (f + 1) c v x).piece := by unfold evalGate; rw [hfind]; dsimp only; rw [hg]
        have hy_eq : MergedBitPiece.pieceId.apply x = (evalGate dag C0 (f + 1) c v x).out := by
          unfold evalGate; rw [hfind]; dsimp only; rw [hg]
        have hxy : Dyad.Le x (MergedBitPiece.pieceId.apply x) := by rw [hy_eq, ← heq0.2.1]; exact hout_ge
        exact hsingle _ _ (by rw [hp_eq]; exact hpi_self) (by rw [hp_eq]; exact hdom_self) (by rw [hy_eq]; exact hout_self) hxy
      | genx =>
        dsimp only
        have hp_eq : MergedBitPiece.pieceGenx x = (evalGate dag C0 (f + 1) c v x).piece := by
          unfold evalGate; rw [hfind]; dsimp only; rw [hg]
        have hy_eq : (MergedBitPiece.pieceGenx x).apply x = (evalGate dag C0 (f + 1) c v x).out := by
          unfold evalGate; rw [hfind]; dsimp only; rw [hg]
        have hxy : Dyad.Le x ((MergedBitPiece.pieceGenx x).apply x) := by rw [hy_eq, ← heq0.2.1]; exact hout_ge
        exact hsingle _ _ (by rw [hp_eq]; exact hpi_self) (by rw [hp_eq]; exact hdom_self) (by rw [hy_eq]; exact hout_self) hxy
      | genX | bfBridge _ | nbBridge _ => rw [hg] at hve'; dsimp only at hve'; cases hve'
      | lift u =>
        rw [hg] at hgate hve'; dsimp only at hgate hve' ⊢; have hu_lt := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have hue : IsExpMonoGate dag u := by unfold IsExpMonoGate; rw [← isExpMonoGate_eq_of_lt_fuel hwf hu_lt hu_f]; exact hve'
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hp_eq : MergedBitPiece.pieceLiftLow = (evalGate dag C0 (f + 1) c v x).piece := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [ite_true]
          have hy_eq : MergedBitPiece.pieceLiftLow.apply x = (evalGate dag C0 (f + 1) c v x).out := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [ite_true]
          have hxy : Dyad.Le x (MergedBitPiece.pieceLiftLow.apply x) := by rw [hy_eq, ← heq0.2.1]; exact hout_ge
          exact hsingle _ _ (by rw [hp_eq]; exact hpi_self) (by rw [hp_eq]; exact hdom_self) (by rw [hy_eq]; exact hout_self) hxy
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
          have hih1 := ih c u (Dyad.subOne x) (d + 1) hu_lt hu_f hsub_pos hue hcs hnd hinv
          have heq1 := evalGateLiftLog_eq_evalGate dag C0 f c u (Dyad.subOne x) (d + 1)
          have hsp1 := evalGate_spec hwf C0 f c u (Dyad.subOne x) hu_lt hu_f hsub_pos hcs hnd
          generalize hr1eq : evalGateLiftLog dag C0 f c u (Dyad.subOne x) (d + 1) = r1 at hih1 heq1 ⊢
          let pc := MergedBitPiece.liftPiece r1.piece; let y := pc.apply x
          have hp_eq : MergedBitPiece.liftPiece r1.piece = (evalGate dag C0 (f + 1) c v x).piece := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [Bool.false_eq_true, ite_false]; rw [heq1.1]
          have hy_eq : (MergedBitPiece.liftPiece r1.piece).apply x = (evalGate dag C0 (f + 1) c v x).out := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [Bool.false_eq_true, ite_false]; rw [heq1.1]
          have hxy : Dyad.Le x y := by dsimp only [y, pc]; rw [hy_eq, ← heq0.2.1]; exact hout_ge
          have hy_add1 : Dyad.Eqv y (Dyad.addOne r1.out) := by
            have ha := MergedBitPiece.liftPiece_apply_eqv r1.piece x
            have hb : Dyad.Eqv r1.out (r1.piece.apply (Dyad.subOne x)) := by
              rw [heq1.1, heq1.2.1]; exact Dyad.eqv_trans hsp1.2.2.1 (hsp1.1 _ hsp1.2.1)
            exact Dyad.eqv_trans ha (Dyad.addOne_congr (Dyad.eqv_symm hb))
          have hshift_in := add_subOne_addOne_nat x d
          have hshift_out : Dyad.Eqv (Dyad.add r1.out (Dyad.ofNat (d + 1))) (Dyad.add y (Dyad.ofNat d)) :=
            Dyad.eqv_trans (add_addOne_nat r1.out d) (Dyad.add_congr (Dyad.eqv_symm hy_add1) (Dyad.eqv_refl _))
          refine ⟨?_, pairwiseRel_append hih1.2 ⟨(fun _ h => by cases h), trivial⟩ ?_⟩
          · intro m hm
            rcases List.mem_append.mp hm with hm1 | hm2
            · rcases hih1.1 m hm1 with ⟨hg1, hgd1, hpos1, hex1, hpi1, hdom1, hout1, hle1, hin1, hou1⟩
              exact ⟨by omega, by omega, hpos1, hex1, hpi1, hdom1, hout1, hle1, (Dyad.le_congr hshift_in (Dyad.eqv_refl _)).mp hin1,
                     (Dyad.le_congr (Dyad.eqv_refl _) hshift_out).mp hou1⟩
            · rcases List.mem_singleton.mp hm2 with rfl; dsimp only
              exact ⟨Nat.le_refl _, Nat.le_refl _, hx, hve, (by rw [hp_eq]; exact hpi_self), (by rw [hp_eq]; exact hdom_self),
                     (by rw [hy_eq]; exact hout_self), hxy, Dyad.le_refl _, Dyad.le_refl _⟩
          · intro m1 hm1 m2 hm2 heqg; rcases List.mem_singleton.mp hm2 with rfl; dsimp only at heqg; have hg1 := (hih1.1 m1 hm1).1
            exact False.elim (by omega)
      | cat u w =>
        rw [hg] at hgate hve'; dsimp only at hgate hve' ⊢; rw [Bool.and_eq_true] at hve'; have hu_lt := Nat.lt_trans hgate.1 hv; have hw_lt := Nat.lt_trans hgate.2 hv
        have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have hue : IsExpMonoGate dag u := by unfold IsExpMonoGate; rw [← isExpMonoGate_eq_of_lt_fuel hwf hu_lt hu_f]; exact hve'.1
        have hwe : IsExpMonoGate dag w := by unfold IsExpMonoGate; rw [← isExpMonoGate_eq_of_lt_fuel hwf hw_lt hw_f]; exact hve'.2
        have hsp1 := evalGate_spec hwf C0 f c u x hu_lt hu_f hx hcs hnd; have hminv1 := evalGate_preserves_cacheMonoPieceInv hwf C0 f c u x hu_lt hu_f hx hcs hnd hinv
        have hih1 := ih c u x d hu_lt hu_f hx hue hcs hnd hinv; have hlog1 := evalGateLiftLog_log_cache_spec hwf C0 f c u x d hu_lt hu_f
        have heq1 := evalGateLiftLog_eq_evalGate dag C0 f c u x d
        generalize hr1eq : evalGateLiftLog dag C0 f c u x d = r1 at hih1 hlog1 heq1 ⊢
        have hy1_pos : Dyad.Lt Dyad.zero r1.out := by
          rw [heq1.2.1]; exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos_direct hwf hu_lt hx)
        have hcs1 : CacheSound dag r1.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
        have hnd1 : CacheNoDup r1.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
        have hinv1 : CacheMonoPieceInv dag r1.cache := by rw [heq1.2.2.1]; exact hminv1.1
        have hsp2 := evalGate_spec hwf C0 f r1.cache w r1.out hw_lt hw_f hy1_pos hcs1 hnd1; have hih2 := ih r1.cache w r1.out d hw_lt hw_f hy1_pos hwe hcs1 hnd1 hinv1
        have hlog2 := evalGateLiftLog_log_cache_spec hwf C0 f r1.cache w r1.out d hw_lt hw_f; have heq2 := evalGateLiftLog_eq_evalGate dag C0 f r1.cache w r1.out d
        generalize hr2eq : evalGateLiftLog dag C0 f r1.cache w r1.out d = r2 at hih2 hlog2 heq2 ⊢
        let pc := MergedBitPiece.comp r1.piece r2.piece; let y := pc.apply x
        have hp_eq : MergedBitPiece.comp r1.piece r2.piece = (evalGate dag C0 (f + 1) c v x).piece := by
          unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [heq2.1, heq1.1, heq1.2.1, heq1.2.2.1]
        have hy_eq : (MergedBitPiece.comp r1.piece r2.piece).apply x = (evalGate dag C0 (f + 1) c v x).out := by
          unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [heq2.1, heq1.1, heq1.2.1, heq1.2.2.1]
        have hxy : Dyad.Le x y := by dsimp only [y, pc]; rw [hy_eq, ← heq0.2.1]; exact hout_ge
        have hx_le_r1 : Dyad.Le x r1.out := by
          rw [heq1.2.1]; exact (Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm hsp1.2.2.1)).mp
            ((expMono_ge_id_and_posNat hwf (u + 1) u hu_lt (Nat.lt_succ_self u) hue).1 x hx)
        have hr1_le_r2 : Dyad.Le r1.out r2.out := by
          rw [heq2.2.1]; exact (Dyad.le_congr (Dyad.eqv_refl r1.out) (Dyad.eqv_symm hsp2.2.2.1)).mp
            ((expMono_ge_id_and_posNat hwf (w + 1) w hw_lt (Nat.lt_succ_self w) hwe).1 r1.out hy1_pos)
        have hr2_eqv_y : Dyad.Eqv r2.out y := by
          have h1 : Dyad.Eqv y ((evalDAG dag v).fwd x) := by dsimp only [y, pc]; rw [hy_eq]; exact hout_self
          have hvsem : evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
            rw [← evalDAG_eq_of_lt_fuel hwf hv hf]; unfold evalDAGAux; rw [hg]; dsimp only
            rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f, evalDAG_eq_of_lt_fuel hwf hw_lt hw_f]
          have h2 : Dyad.Eqv r2.out ((evalDAG dag w).fwd r1.out) := by rw [heq2.2.1]; exact hsp2.2.2.1
          have h3 : Dyad.Eqv r1.out ((evalDAG dag u).fwd x) := by rw [heq1.2.1]; exact hsp1.2.2.1
          rw [hvsem] at h1; exact Dyad.eqv_trans h2 (Dyad.eqv_trans ((evalDAG dag w).congr h3) (Dyad.eqv_symm h1))
        refine ⟨?_, pairwiseRel_append (pairwiseRel_append hih1.2 hih2.2 ?_) ⟨(fun _ h => by cases h), trivial⟩ ?_⟩
        · intro m hm
          rcases List.mem_append.mp hm with hm12 | hm3
          · rcases List.mem_append.mp hm12 with hm1 | hm2
            · rcases hih1.1 m hm1 with ⟨hg1, hgd1, hpos1, hex1, hpi1, hdom1, hout1, hle1, hin1, hou1⟩
              exact ⟨by omega, by omega, hpos1, hex1, hpi1, hdom1, hout1, hle1, hin1, Dyad.le_trans hou1 (Dyad.le_trans (Dyad.add_le_add_right _ hr1_le_r2)
                       (Dyad.le_of_eqv (Dyad.add_congr hr2_eqv_y (Dyad.eqv_refl _))))⟩
            · rcases hih2.1 m hm2 with ⟨hg2, hgd2, hpos2, hex2, hpi2, hdom2, hout2, hle2, hin2, hou2⟩
              exact ⟨by omega, by omega, hpos2, hex2, hpi2, hdom2, hout2, hle2, Dyad.le_trans (Dyad.add_le_add_right _ hx_le_r1) hin2,
                     (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.add_congr hr2_eqv_y (Dyad.eqv_refl _))).mp hou2⟩
          · rcases List.mem_singleton.mp hm3 with rfl; dsimp only
            exact ⟨Nat.le_refl _, Nat.le_refl _, hx, hve, (by rw [hp_eq]; exact hpi_self), (by rw [hp_eq]; exact hdom_self),
                   (by rw [hy_eq]; exact hout_self), hxy, Dyad.le_refl _, Dyad.le_refl _⟩
        · intro m1 hm1 m2 hm2 heqg; have h1o := (hih1.1 m1 hm1).2.2.2.2.2.2.2.2.2; have h2i := (hih2.1 m2 hm2).2.2.2.2.2.2.2.2.1; have hin1 := (hlog1 m1 hm1).1
          have hnot2 := (hlog2 m2 hm2).2; rw [← heqg] at hnot2; exact ⟨Dyad.le_trans h1o h2i, hnot2 m1.piece hin1⟩
        · intro m1 hm1 m2 hm2 heqg
          rcases List.mem_singleton.mp hm2 with rfl; dsimp only at heqg; rcases List.mem_append.mp hm1 with h1 | h2
          · have := (hih1.1 m1 h1).1; exact False.elim (by omega)
          · have := (hih2.1 m1 h2).1; exact False.elim (by omega)

/-- Global-coordinate monotonicity theorem for `ContMono` calls on `evalGateLiftLog`. -/
theorem evalGateLiftLog_contLogOk {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad) (d : Nat), v < dag.length → v < fuel → Dyad.Lt Dyad.zero x →
      IsContMonoGate dag v → CacheSound dag c → CacheNoDup c → CacheMonoPieceInv dag c →
      let r := evalGateLiftLog dag C0 fuel c v x d
      ContLogOk dag v x r.out d r.log := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x d hv hf hx hvc hcs hnd hinv; have hgate := hwf v hv; have hsp := evalGate_spec hwf C0 (f + 1) c v x hv hf hx hcs hnd
    have hminv := evalGate_preserves_cacheMonoPieceInv hwf C0 (f + 1) c v x hv hf hx hcs hnd hinv
    have heq0 := evalGateLiftLog_eq_evalGate dag C0 (f + 1) c v x d; have hle_v := contMono_le_id hwf (v + 1) v hv (Nat.lt_succ_self v) hvc
    have hout_le : Dyad.Le (evalGateLiftLog dag C0 (f + 1) c v x d).out x := by
      rw [heq0.2.1]; exact (Dyad.le_congr (Dyad.eqv_symm hsp.2.2.1) (Dyad.eqv_refl x)).mp (hle_v x hx)
    have hsingle : ∀ (pc : MergedBitPiece) (y : Dyad), ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) pc →
        pc.InDom x → Dyad.Eqv y ((evalDAG dag v).fwd x) → Dyad.Le y x →
        ContLogOk dag v x y d [⟨v, d, x, y, pc⟩] := by
      intro pc y hpi hdom hy hyx
      refine ⟨fun m hm => ?_, ⟨(fun _ h => by cases h), trivial⟩⟩
      rcases List.mem_singleton.mp hm with rfl; exact ⟨Nat.le_refl _, Nat.le_refl _, hx, hvc, hpi, hdom, hy, hyx, Dyad.le_refl _, Dyad.le_refl _⟩
    unfold evalGateLiftLog; dsimp only
    cases hfind : findCoveringPiece (c v) x with
    | some _ => dsimp only; exact ⟨(fun _ h => by cases h), trivial⟩
    | none =>
      dsimp only; have hpi_self : ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) (evalGate dag C0 (f + 1) c v x).piece := hminv.2.2 hvc
      have hdom_self : (evalGate dag C0 (f + 1) c v x).piece.InDom x := hsp.2.1
      have hout_self : Dyad.Eqv (evalGate dag C0 (f + 1) c v x).out ((evalDAG dag v).fwd x) := hsp.2.2.1
      have hvc' : isContMonoAux dag (f + 1) v = true := by rw [isContMonoGate_eq_of_lt_fuel hwf hv hf]; exact hvc
      unfold isContMonoAux at hvc'
      cases hg : dag.getD v .id with
      | id =>
        dsimp only
        have hp_eq : MergedBitPiece.pieceId = (evalGate dag C0 (f + 1) c v x).piece := by unfold evalGate; rw [hfind]; dsimp only; rw [hg]
        have hy_eq : MergedBitPiece.pieceId.apply x = (evalGate dag C0 (f + 1) c v x).out := by unfold evalGate; rw [hfind]; dsimp only; rw [hg]
        have hyx : Dyad.Le (MergedBitPiece.pieceId.apply x) x := by rw [hy_eq, ← heq0.2.1]; exact hout_le
        exact hsingle _ _ (by rw [hp_eq]; exact hpi_self) (by rw [hp_eq]; exact hdom_self) (by rw [hy_eq]; exact hout_self) hyx
      | genX =>
        dsimp only
        have hp_eq : MergedBitPiece.pieceGenX x = (evalGate dag C0 (f + 1) c v x).piece := by unfold evalGate; rw [hfind]; dsimp only; rw [hg]
        have hy_eq : (MergedBitPiece.pieceGenX x).apply x = (evalGate dag C0 (f + 1) c v x).out := by unfold evalGate; rw [hfind]; dsimp only; rw [hg]
        have hyx : Dyad.Le ((MergedBitPiece.pieceGenX x).apply x) x := by rw [hy_eq, ← heq0.2.1]; exact hout_le
        exact hsingle _ _ (by rw [hp_eq]; exact hpi_self) (by rw [hp_eq]; exact hdom_self) (by rw [hy_eq]; exact hout_self) hyx
      | genx | nbBridge _ => rw [hg] at hvc'; dsimp only at hvc'; cases hvc'
      | lift u =>
        rw [hg] at hgate hvc'; dsimp only at hgate hvc' ⊢; have hu_lt := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have huc : IsContMonoGate dag u := by unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel hwf hu_lt hu_f]; exact hvc'
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hp_eq : MergedBitPiece.pieceLiftLow = (evalGate dag C0 (f + 1) c v x).piece := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [ite_true]
          have hy_eq : MergedBitPiece.pieceLiftLow.apply x = (evalGate dag C0 (f + 1) c v x).out := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [ite_true]
          have hyx : Dyad.Le (MergedBitPiece.pieceLiftLow.apply x) x := by rw [hy_eq, ← heq0.2.1]; exact hout_le
          exact hsingle _ _ (by rw [hp_eq]; exact hpi_self) (by rw [hp_eq]; exact hdom_self) (by rw [hy_eq]; exact hout_self) hyx
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
          have hih1 := ih c u (Dyad.subOne x) (d + 1) hu_lt hu_f hsub_pos huc hcs hnd hinv
          have heq1 := evalGateLiftLog_eq_evalGate dag C0 f c u (Dyad.subOne x) (d + 1)
          have hsp1 := evalGate_spec hwf C0 f c u (Dyad.subOne x) hu_lt hu_f hsub_pos hcs hnd
          generalize hr1eq : evalGateLiftLog dag C0 f c u (Dyad.subOne x) (d + 1) = r1 at hih1 heq1 ⊢
          let pc := MergedBitPiece.liftPiece r1.piece; let y := pc.apply x
          have hp_eq : MergedBitPiece.liftPiece r1.piece = (evalGate dag C0 (f + 1) c v x).piece := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [Bool.false_eq_true, ite_false]; rw [heq1.1]
          have hy_eq : (MergedBitPiece.liftPiece r1.piece).apply x = (evalGate dag C0 (f + 1) c v x).out := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [Bool.false_eq_true, ite_false]; rw [heq1.1]
          have hyx : Dyad.Le y x := by dsimp only [y, pc]; rw [hy_eq, ← heq0.2.1]; exact hout_le
          have hy_add1 : Dyad.Eqv y (Dyad.addOne r1.out) := by
            have ha := MergedBitPiece.liftPiece_apply_eqv r1.piece x
            have hb : Dyad.Eqv r1.out (r1.piece.apply (Dyad.subOne x)) := by
              rw [heq1.1, heq1.2.1]; exact Dyad.eqv_trans hsp1.2.2.1 (hsp1.1 _ hsp1.2.1)
            exact Dyad.eqv_trans ha (Dyad.addOne_congr (Dyad.eqv_symm hb))
          have hshift_in := add_subOne_addOne_nat x d
          have hshift_out : Dyad.Eqv (Dyad.add r1.out (Dyad.ofNat (d + 1))) (Dyad.add y (Dyad.ofNat d)) :=
            Dyad.eqv_trans (add_addOne_nat r1.out d) (Dyad.add_congr (Dyad.eqv_symm hy_add1) (Dyad.eqv_refl _))
          refine ⟨?_, pairwiseRel_append hih1.2 ⟨(fun _ h => by cases h), trivial⟩ ?_⟩
          · intro m hm
            rcases List.mem_append.mp hm with hm1 | hm2
            · rcases hih1.1 m hm1 with ⟨hg1, hgd1, hpos1, hc1, hpi1, hdom1, hout1, hle1, hin1, hou1⟩
              exact ⟨by omega, by omega, hpos1, hc1, hpi1, hdom1, hout1, hle1, (Dyad.le_congr (Dyad.eqv_refl _) hshift_in).mp hin1,
                     (Dyad.le_congr hshift_out (Dyad.eqv_refl _)).mp hou1⟩
            · rcases List.mem_singleton.mp hm2 with rfl; dsimp only
              exact ⟨Nat.le_refl _, Nat.le_refl _, hx, hvc, (by rw [hp_eq]; exact hpi_self), (by rw [hp_eq]; exact hdom_self),
                     (by rw [hy_eq]; exact hout_self), hyx, Dyad.le_refl _, Dyad.le_refl _⟩
          · intro m1 hm1 m2 hm2 heqg; rcases List.mem_singleton.mp hm2 with rfl; dsimp only at heqg; have hg1 := (hih1.1 m1 hm1).1
            exact False.elim (by omega)
      | bfBridge u =>
        rw [hg] at hgate hvc'; dsimp only at hgate hvc' ⊢; have hu_lt := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have huc : IsContMonoGate dag u := by unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel hwf hu_lt hu_f]; exact hvc'
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hp_eq : MergedBitPiece.pieceBFFirewall = (evalGate dag C0 (f + 1) c v x).piece := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [ite_true]
          have hy_eq : MergedBitPiece.pieceBFFirewall.apply x = (evalGate dag C0 (f + 1) c v x).out := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [ite_true]
          have hyx : Dyad.Le (MergedBitPiece.pieceBFFirewall.apply x) x := by rw [hy_eq, ← heq0.2.1]; exact hout_le
          exact hsingle _ _ (by rw [hp_eq]; exact hpi_self) (by rw [hp_eq]; exact hdom_self) (by rw [hy_eq]; exact hout_self) hyx
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
          have hih1 := ih c u (Dyad.subOne x) (d + 1) hu_lt hu_f hsub_pos huc hcs hnd hinv
          have heq1 := evalGateLiftLog_eq_evalGate dag C0 f c u (Dyad.subOne x) (d + 1)
          have hsp1 := evalGate_spec hwf C0 f c u (Dyad.subOne x) hu_lt hu_f hsub_pos hcs hnd
          generalize hr1eq : evalGateLiftLog dag C0 f c u (Dyad.subOne x) (d + 1) = r1 at hih1 heq1 ⊢
          let pLift := MergedBitPiece.liftPiece r1.piece; let y1 := pLift.apply x; let pX := MergedBitPiece.pieceGenX y1; let pc := MergedBitPiece.comp pLift pX
          let y := pc.apply x
          have hp_eq : MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x)) = (evalGate dag C0 (f + 1) c v x).piece := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [Bool.false_eq_true, ite_false]; rw [heq1.1]
          have hy_eq : (MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))).apply x = (evalGate dag C0 (f + 1) c v x).out := by
            unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [hleb]; simp only [Bool.false_eq_true, ite_false]; rw [heq1.1]
          have hyx : Dyad.Le y x := by dsimp only [y, pc, pX, y1, pLift]; rw [hy_eq, ← heq0.2.1]; exact hout_le
          have hy1_add1 : Dyad.Eqv y1 (Dyad.addOne r1.out) := by
            have ha := MergedBitPiece.liftPiece_apply_eqv r1.piece x
            have hb : Dyad.Eqv r1.out (r1.piece.apply (Dyad.subOne x)) := by
              rw [heq1.1, heq1.2.1]; exact Dyad.eqv_trans hsp1.2.2.1 (hsp1.1 _ hsp1.2.1)
            exact Dyad.eqv_trans ha (Dyad.addOne_congr (Dyad.eqv_symm hb))
          have hy1_pos : Dyad.Lt Dyad.zero y1 := by
            have hu1 : Dyad.Lt Dyad.zero r1.out := by
              rw [heq1.2.1]; exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos_direct hwf hu_lt hsub_pos)
            apply (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hy1_add1)).mp
            unfold Dyad.Lt Dyad.zero at hu1; unfold Dyad.Lt Dyad.zero Dyad.addOne; dsimp only at hu1 ⊢
            have := Dyad.pow2_pos_int r1.out.exp; omega
          have hy_le_y1 : Dyad.Le y y1 := by
            have h1 := MergedBitPiece.comp_apply_eqv pLift pX x; have h2 := MergedBitPiece.pieceGenX_sound y1 y1 (MergedBitPiece.pieceGenX_inDom hy1_pos)
            exact (Dyad.le_congr (Dyad.eqv_symm (Dyad.eqv_trans h1 (Dyad.eqv_symm h2))) (Dyad.eqv_refl y1)).mp
              (DyadHomeo.genX_le_id hy1_pos)
          have hshift_in := add_subOne_addOne_nat x d
          have hshift_out : Dyad.Le (Dyad.add y (Dyad.ofNat d)) (Dyad.add r1.out (Dyad.ofNat (d + 1))) := by
            have ha := Dyad.add_le_add_right (Dyad.ofNat d) hy_le_y1
            have hb : Dyad.Eqv (Dyad.add y1 (Dyad.ofNat d)) (Dyad.add r1.out (Dyad.ofNat (d + 1))) :=
              Dyad.eqv_trans (Dyad.add_congr hy1_add1 (Dyad.eqv_refl _)) (Dyad.eqv_symm (add_addOne_nat r1.out d))
            exact (Dyad.le_congr (Dyad.eqv_refl _) hb).mp ha
          refine ⟨?_, pairwiseRel_append hih1.2 ⟨(fun _ h => by cases h), trivial⟩ ?_⟩
          · intro m hm
            rcases List.mem_append.mp hm with hm1 | hm2
            · rcases hih1.1 m hm1 with ⟨hg1, hgd1, hpos1, hc1, hpi1, hdom1, hout1, hle1, hin1, hou1⟩
              exact ⟨by omega, by omega, hpos1, hc1, hpi1, hdom1, hout1, hle1, (Dyad.le_congr (Dyad.eqv_refl _) hshift_in).mp hin1, Dyad.le_trans hshift_out hou1⟩
            · rcases List.mem_singleton.mp hm2 with rfl; dsimp only
              exact ⟨Nat.le_refl _, Nat.le_refl _, hx, hvc, (by rw [hp_eq]; exact hpi_self), (by rw [hp_eq]; exact hdom_self),
                     (by rw [hy_eq]; exact hout_self), hyx, Dyad.le_refl _, Dyad.le_refl _⟩
          · intro m1 hm1 m2 hm2 heqg; rcases List.mem_singleton.mp hm2 with rfl; dsimp only at heqg; have hg1 := (hih1.1 m1 hm1).1
            exact False.elim (by omega)
      | cat u w =>
        rw [hg] at hgate hvc'; dsimp only at hgate hvc' ⊢; rw [Bool.and_eq_true] at hvc'; have hu_lt := Nat.lt_trans hgate.1 hv; have hw_lt := Nat.lt_trans hgate.2 hv
        have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have huc : IsContMonoGate dag u := by unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel hwf hu_lt hu_f]; exact hvc'.1
        have hwc : IsContMonoGate dag w := by unfold IsContMonoGate; rw [← isContMonoGate_eq_of_lt_fuel hwf hw_lt hw_f]; exact hvc'.2
        have hsp1 := evalGate_spec hwf C0 f c u x hu_lt hu_f hx hcs hnd; have hminv1 := evalGate_preserves_cacheMonoPieceInv hwf C0 f c u x hu_lt hu_f hx hcs hnd hinv
        have hih1 := ih c u x d hu_lt hu_f hx huc hcs hnd hinv; have hlog1 := evalGateLiftLog_log_cache_spec hwf C0 f c u x d hu_lt hu_f
        have heq1 := evalGateLiftLog_eq_evalGate dag C0 f c u x d
        generalize hr1eq : evalGateLiftLog dag C0 f c u x d = r1 at hih1 hlog1 heq1 ⊢
        have hy1_pos : Dyad.Lt Dyad.zero r1.out := by
          rw [heq1.2.1]; exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos_direct hwf hu_lt hx)
        have hcs1 : CacheSound dag r1.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
        have hnd1 : CacheNoDup r1.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
        have hinv1 : CacheMonoPieceInv dag r1.cache := by rw [heq1.2.2.1]; exact hminv1.1
        have hsp2 := evalGate_spec hwf C0 f r1.cache w r1.out hw_lt hw_f hy1_pos hcs1 hnd1; have hih2 := ih r1.cache w r1.out d hw_lt hw_f hy1_pos hwc hcs1 hnd1 hinv1
        have hlog2 := evalGateLiftLog_log_cache_spec hwf C0 f r1.cache w r1.out d hw_lt hw_f; have heq2 := evalGateLiftLog_eq_evalGate dag C0 f r1.cache w r1.out d
        generalize hr2eq : evalGateLiftLog dag C0 f r1.cache w r1.out d = r2 at hih2 hlog2 heq2 ⊢
        let pc := MergedBitPiece.comp r1.piece r2.piece; let y := pc.apply x
        have hp_eq : MergedBitPiece.comp r1.piece r2.piece = (evalGate dag C0 (f + 1) c v x).piece := by
          unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [heq2.1, heq1.1, heq1.2.1, heq1.2.2.1]
        have hy_eq : (MergedBitPiece.comp r1.piece r2.piece).apply x = (evalGate dag C0 (f + 1) c v x).out := by
          unfold evalGate; rw [hfind]; dsimp only; rw [hg]; dsimp only; rw [heq2.1, heq1.1, heq1.2.1, heq1.2.2.1]
        have hyx : Dyad.Le y x := by dsimp only [y, pc]; rw [hy_eq, ← heq0.2.1]; exact hout_le
        have hr1_le_x : Dyad.Le r1.out x := by
          rw [heq1.2.1]; exact (Dyad.le_congr (Dyad.eqv_symm hsp1.2.2.1) (Dyad.eqv_refl x)).mp
            (contMono_le_id hwf (u + 1) u hu_lt (Nat.lt_succ_self u) huc x hx)
        have hr2_le_r1 : Dyad.Le r2.out r1.out := by
          rw [heq2.2.1]; exact (Dyad.le_congr (Dyad.eqv_symm hsp2.2.2.1) (Dyad.eqv_refl r1.out)).mp
            (contMono_le_id hwf (w + 1) w hw_lt (Nat.lt_succ_self w) hwc r1.out hy1_pos)
        have hr2_eqv_y : Dyad.Eqv r2.out y := by
          have h1 : Dyad.Eqv y ((evalDAG dag v).fwd x) := by dsimp only [y, pc]; rw [hy_eq]; exact hout_self
          have hvsem : evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
            rw [← evalDAG_eq_of_lt_fuel hwf hv hf]; unfold evalDAGAux; rw [hg]; dsimp only
            rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f, evalDAG_eq_of_lt_fuel hwf hw_lt hw_f]
          have h2 : Dyad.Eqv r2.out ((evalDAG dag w).fwd r1.out) := by rw [heq2.2.1]; exact hsp2.2.2.1
          have h3 : Dyad.Eqv r1.out ((evalDAG dag u).fwd x) := by rw [heq1.2.1]; exact hsp1.2.2.1
          rw [hvsem] at h1; exact Dyad.eqv_trans h2 (Dyad.eqv_trans ((evalDAG dag w).congr h3) (Dyad.eqv_symm h1))
        refine ⟨?_, pairwiseRel_append (pairwiseRel_append hih1.2 hih2.2 ?_) ⟨(fun _ h => by cases h), trivial⟩ ?_⟩
        · intro m hm
          rcases List.mem_append.mp hm with hm12 | hm3
          · rcases List.mem_append.mp hm12 with hm1 | hm2
            · rcases hih1.1 m hm1 with ⟨hg1, hgd1, hpos1, hc1, hpi1, hdom1, hout1, hle1, hin1, hou1⟩
              exact ⟨by omega, by omega, hpos1, hc1, hpi1, hdom1, hout1, hle1, hin1,
                     Dyad.le_trans (Dyad.le_trans (Dyad.le_of_eqv (Dyad.add_congr (Dyad.eqv_symm hr2_eqv_y) (Dyad.eqv_refl _)))
                       (Dyad.add_le_add_right _ hr2_le_r1)) hou1⟩
            · rcases hih2.1 m hm2 with ⟨hg2, hgd2, hpos2, hc2, hpi2, hdom2, hout2, hle2, hin2, hou2⟩
              exact ⟨by omega, by omega, hpos2, hc2, hpi2, hdom2, hout2, hle2, Dyad.le_trans hin2 (Dyad.add_le_add_right _ hr1_le_x),
                     (Dyad.le_congr (Dyad.add_congr hr2_eqv_y (Dyad.eqv_refl _)) (Dyad.eqv_refl _)).mp hou2⟩
          · rcases List.mem_singleton.mp hm3 with rfl; dsimp only
            exact ⟨Nat.le_refl _, Nat.le_refl _, hx, hvc, (by rw [hp_eq]; exact hpi_self), (by rw [hp_eq]; exact hdom_self),
                   (by rw [hy_eq]; exact hout_self), hyx, Dyad.le_refl _, Dyad.le_refl _⟩
        · intro m1 hm1 m2 hm2 heqg; have h1o := (hih1.1 m1 hm1).2.2.2.2.2.2.2.2.2; have h2i := (hih2.1 m2 hm2).2.2.2.2.2.2.2.2.1; have hin1 := (hlog1 m1 hm1).1
          have hnot2 := (hlog2 m2 hm2).2; rw [← heqg] at hnot2; exact ⟨Dyad.le_trans h2i h1o, hnot2 m1.piece hin1⟩
        · intro m1 hm1 m2 hm2 heqg
          rcases List.mem_singleton.mp hm2 with rfl; dsimp only at heqg; rcases List.mem_append.mp hm1 with h1 | h2
          · have := (hih1.1 m1 h1).1; exact False.elim (by omega)
          · have := (hih2.1 m1 h2).1; exact False.elim (by omega)

-- =============================================================================
-- Exact Combinatorial Counting Lemmas for Fixed `(v, d)` & Summing over `d < S`
-- =============================================================================

/-- Summing filtered sublist lengths over keys `< B`. -/
theorem list_length_le_of_key_bound {α : Type} (key : α → Nat) (M : Nat) :
    ∀ (B : Nat) (xs : List α), (∀ x ∈ xs, key x < B) → (∀ d : Nat, d < B → (xs.filter (fun x => key x == d)).length ≤ M) →
      xs.length ≤ B * M := by
  intro B
  induction B with
  | zero =>
    intro xs hall _
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x _ => exact False.elim (Nat.not_lt_zero _ (hall x (List.mem_cons_self ..)))
  | succ b ih =>
    intro xs hall hflt
    have hpart : ∀ (l : List α) (p : α → Bool), l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
      intro l p
      induction l with
      | nil => rfl
      | cons y ys ihl =>
        simp only [List.filter_cons]
        cases p y <;> simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, List.length_cons] <;> omega
    have hsplit := hpart xs (fun x => key x == b)
    have hlt_b : ∀ x ∈ xs.filter (fun x => !(key x == b)), key x < b := by
      intro x hx; rcases List.mem_filter.mp hx with ⟨hmem, hnb⟩; have hlt := hall x hmem
      have hne : key x ≠ b := fun heq => by rw [heq, nat_beq_self] at hnb; cases hnb
      omega
    have hflt_sub : ∀ d, d < b → ((xs.filter (fun x => !(key x == b))).filter (fun x => key x == d)).length ≤ M := by
      intro d hd
      have hle : ∀ (l : List α) (p q : α → Bool), ((l.filter p).filter q).length ≤ (l.filter q).length := by
        intro l p q
        induction l with
        | nil => exact Nat.le_refl 0
        | cons y ys ihl =>
          cases hp : p y <;> cases hq : q y <;>
            simp only [List.filter_cons, hp, hq, ite_true, ite_false, Bool.false_eq_true, List.length_cons] <;> omega
      exact Nat.le_trans (hle xs _ _) (hflt d (by omega))
    have hrest := ih (xs.filter (fun x => !(key x == b))) hlt_b hflt_sub; have hcur := hflt b (Nat.lt_succ_self b); rw [Nat.succ_mul]; omega

/-- Clean 2-step strong induction for `ExpMono` fixed-`(v, d)` miss bound (`≤ 2 * L + 1`). -/
theorem expMono_fixed_vd_misses_le {dag : List DAGGate} (hwf : DAGWF dag) {v : Nat} (hv : v < dag.length)
    (L : Nat) :
    ∀ (n : Nat) (k : Nat) (ms : List MissRec), ms.length ≤ n → (∀ m ∈ ms, m.gate = v ∧ Dyad.Lt Dyad.zero m.xIn ∧ ExpMonoPieceInv L (evalDAG dag v) m.piece ∧
        m.piece.InDom m.xIn ∧
        Dyad.Eqv m.xOut ((evalDAG dag v).fwd m.xIn) ∧
        Dyad.Le m.xIn m.xOut ∧
        Dyad.Lt (Dyad.ofNat k) m.xIn) →
      PairwiseRel (fun m1 m2 => Dyad.Le m1.xOut m2.xIn ∧ ¬ m1.piece.InDom m2.xIn) ms →
      ms.length ≤ 2 * (L - k) + 1 := by
  intro n
  induction n with
  | zero =>
    intro k ms hlen _ _
    cases ms with | nil => exact Nat.zero_le _ | cons _ _ => exact False.elim (by simp only [List.length_cons] at hlen; omega)
  | succ r ih =>
    intro k ms hlen hall hpw
    cases ms with
    | nil => exact Nat.zero_le _
    | cons m0 rest =>
      cases rest with
      | nil => exact Nat.le_add_left 1 _
      | cons m1 tail =>
        rcases hall m0 (List.mem_cons_self ..) with ⟨_, hpos0, hpi0, hdom0, hout0, hle0, hk0⟩
        rcases hall m1 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨_, _, _, _, hout1, _, _⟩; rcases hpw.1 m1 (List.mem_cons_self ..) with ⟨h01_le, hnot01⟩
        have hlo0_lt1 : Dyad.Lt m0.piece.lo m1.xIn := Dyad.lt_of_lt_of_le hdom0.1 (Dyad.le_trans hle0 h01_le)
        cases hhi0 : m0.piece.hi with
        | none => exact False.elim (hnot01 ⟨hlo0_lt1, by rw [hhi0]; trivial⟩)
        | some u0 =>
          have hu0_lt1 : Dyad.Lt u0 m1.xIn := by
            cases hcmp : Dyad.leb m1.xIn u0 with
            | true => exact False.elim (hnot01 ⟨hlo0_lt1, by rw [hhi0]; exact Dyad.leb_true_iff.mp hcmp⟩)
            | false => exact Dyad.leb_false_iff.mp hcmp
          rcases hpi0.hiSpec u0 hhi0 with ⟨hu0_leL, n0, _, hn0_eq⟩
          have hx0_le_u0 : Dyad.Le m0.xIn u0 := by have := hdom0.2; rw [hhi0] at this; exact this
          have hk_lt_L : k < L := Dyad.ofNat_lt_iff.mp (Dyad.lt_of_lt_of_le hk0 (Dyad.le_trans hx0_le_u0 hu0_leL))
          have hu0_dom : m0.piece.InDom u0 := ⟨Dyad.lt_of_lt_of_le hdom0.1 hx0_le_u0, by rw [hhi0]; exact Dyad.le_refl u0⟩
          have hu0_pos : Dyad.Lt Dyad.zero u0 := Dyad.lt_of_lt_of_le hpos0 hx0_le_u0; have hm0_le_n0 : Dyad.Le m0.xIn (Dyad.ofNat n0) := Dyad.le_trans hle0
              ((Dyad.le_congr (Dyad.eqv_symm (Dyad.eqv_trans hout0 (hpi0.sound m0.xIn hdom0))) hn0_eq).mp (m0.piece.apply_le_apply hx0_le_u0))
          have hk_lt_n0 : k < n0 := Dyad.ofNat_lt_iff.mp (Dyad.lt_of_lt_of_le hk0 hm0_le_n0)
          have hn0_lt_m1out : Dyad.Lt (Dyad.ofNat n0) m1.xOut := by
            have h1 := evalDAG_strictMono_direct hwf hv hu0_pos hu0_lt1
            have heq_u0 : Dyad.Eqv ((evalDAG dag v).fwd u0) (Dyad.ofNat n0) := Dyad.eqv_trans (hpi0.sound u0 hu0_dom) hn0_eq
            exact (Dyad.lt_congr heq_u0 (Dyad.eqv_symm hout1)).mp h1
          have htail := ih n0 tail (by simp only [List.length_cons] at hlen; omega)
            (fun m hm => by
              rcases hall m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) with ⟨a1, a2, a3, a4, a5, a6, _⟩; have hm1_le := (hpw.2.1 m hm).1
              exact ⟨a1, a2, a3, a4, a5, a6, Dyad.lt_of_lt_of_le hn0_lt_m1out hm1_le⟩)
            hpw.2.2
          simp only [List.length_cons] at htail ⊢; omega

/-- Clean induction for `ContMono` fixed-`(v, d)` miss bound (`≤ K + 3`). -/
theorem contMono_fixed_vd_misses_le {dag : List DAGGate} (_hwf : DAGWF dag) {v : Nat} (_hv : v < dag.length)
    (K : Nat) :
    ∀ (ms : List MissRec), (∀ m ∈ ms, m.gate = v ∧ Dyad.Lt Dyad.zero m.xIn ∧ ContMonoPieceInv K (evalDAG dag v) m.piece ∧
        m.piece.InDom m.xIn ∧
        Dyad.Eqv m.xOut ((evalDAG dag v).fwd m.xIn) ∧
        Dyad.Le m.xOut m.xIn) →
      PairwiseRel (fun m1 m2 => Dyad.Le m2.xIn m1.xOut ∧ ¬ m1.piece.InDom m2.xIn) ms →
      ms.length ≤ K + 3 := by
  -- Helper: once every `m ∈ ms` satisfies `m.xIn ≤ ofNat cap`, each miss strictly drops `cap` by `≥ 1` (`ms.length ≤ cap + 1`)!
  have hbounded : ∀ (cap : Nat) (xs : List MissRec), (∀ m ∈ xs, m.gate = v ∧ Dyad.Lt Dyad.zero m.xIn ∧ ContMonoPieceInv K (evalDAG dag v) m.piece ∧
        m.piece.InDom m.xIn ∧
        Dyad.Le m.xOut m.xIn ∧
        Dyad.Le m.xIn (Dyad.ofNat cap)) →
      PairwiseRel (fun m1 m2 => Dyad.Le m2.xIn m1.xOut ∧ ¬ m1.piece.InDom m2.xIn) xs →
      xs.length ≤ cap + 1 := by
    intro cap
    induction cap with
    | zero =>
      intro xs hall _
      cases xs with
      | nil => simp
      | cons m0 _ => rcases hall m0 (List.mem_cons_self ..) with ⟨_, hpos, _, _, _, hle0⟩; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hpos hle0))
    | succ c ihc =>
      intro xs hall hpw
      cases xs with
      | nil => simp
      | cons m0 rest =>
        cases rest with
        | nil => simp
        | cons m1 tail =>
          rcases hall m0 (List.mem_cons_self ..) with ⟨_, _, hpi0, hdom0, hle0, hcap0⟩
          rcases hpw.1 m1 (List.mem_cons_self ..) with ⟨h10_le, hnot01⟩; rcases hpi0.loNat with ⟨n0, hn0⟩
          -- `m1.xIn ≤ m0.xOut ≤ m0.xIn ≤ m0.piece.hi`, so `¬ m0.piece.InDom m1.xIn` forces `m1.xIn ≤ m0.piece.lo ≈ n0 < m0.xIn ≤ c + 1`!
          have hhi_ok : match m0.piece.hi with | none => True | some u => Dyad.Le m1.xIn u := by
            cases hhi : m0.piece.hi with
            | none => trivial
            | some u =>
              have hx0u : Dyad.Le m0.xIn u := by have := hdom0.2; rw [hhi] at this; exact this
              exact Dyad.le_trans (Dyad.le_trans h10_le hle0) hx0u
          have hm1_le_lo : Dyad.Le m1.xIn m0.piece.lo := by
            cases hcmp : Dyad.ltb m0.piece.lo m1.xIn with
            | true => exact False.elim (hnot01 ⟨Dyad.ltb_true_iff.mp hcmp, hhi_ok⟩)
            | false => exact Dyad.ltb_false_iff.mp hcmp
          have hn0_lt : n0 < c + 1 := Dyad.ofNat_lt_iff.mp (Dyad.lt_of_lt_of_le ((Dyad.lt_congr hn0 (Dyad.eqv_refl _)).mp hdom0.1) hcap0)
          have hm1_le_c : Dyad.Le m1.xIn (Dyad.ofNat c) := Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_refl _) hn0).mp hm1_le_lo) (Dyad.ofNat_le_iff.mpr (by omega))
          have hrest := ihc (m1 :: tail)
            (fun m hm => by
              rcases hall m (List.mem_cons_of_mem _ hm) with ⟨a1, a2, a3, a4, a5, _⟩
              have hle_c : Dyad.Le m.xIn (Dyad.ofNat c) := by
                rcases List.mem_cons.mp hm with rfl | htl
                · exact hm1_le_c
                · exact Dyad.le_trans (Dyad.le_trans (hpw.2.1 m htl).1 (hall m1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2.2.2.1) hm1_le_c
              exact ⟨a1, a2, a3, a4, a5, hle_c⟩)
            hpw.2
          simp only [List.length_cons] at hrest ⊢; omega
  -- Now handle the initial 2 misses before dropping into `(0, K]`:
  intro ms hall hpw
  cases ms with
  | nil => simp
  | cons m0 r1 =>
    cases r1 with
    | nil => simp
    | cons m1 r2 =>
      rcases hall m0 (List.mem_cons_self ..) with ⟨_, _, hpi0, hdom0, _, hle0⟩
      rcases hall m1 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with ⟨_, hpos1, _, _, hout1, _⟩; rcases hpw.1 m1 (List.mem_cons_self ..) with ⟨h10_le, hnot01⟩
      have hhi_ok : match m0.piece.hi with | none => True | some u => Dyad.Le m1.xIn u := by
        cases hhi : m0.piece.hi with
        | none => trivial
        | some u =>
          have hx0u : Dyad.Le m0.xIn u := by have := hdom0.2; rw [hhi] at this; exact this
          exact Dyad.le_trans (Dyad.le_trans h10_le hle0) hx0u
      have hm1_le_lo : Dyad.Le m1.xIn m0.piece.lo := by
        cases hcmp : Dyad.ltb m0.piece.lo m1.xIn with
        | true => exact False.elim (hnot01 ⟨Dyad.ltb_true_iff.mp hcmp, hhi_ok⟩)
        | false => exact Dyad.ltb_false_iff.mp hcmp
      -- By `hpi0.belowLo`, `m1.xOut ≈ (evalDAG dag v).fwd m1.xIn ≤ K`!
      have hm1_out_le_K : Dyad.Le m1.xOut (Dyad.ofNat K) := (Dyad.le_congr (Dyad.eqv_symm hout1) (Dyad.eqv_refl _)).mp (hpi0.belowLo m1.xIn hpos1 hm1_le_lo)
      have hr2 := hbounded K r2
        (fun m hm => by
          rcases hall m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) with ⟨a1, a2, a3, a4, _, a6⟩
          exact ⟨a1, a2, a3, a4, a6, Dyad.le_trans (hpw.2.1 m hm).1 hm1_out_le_K⟩)
        hpw.2.2
      simp only [List.length_cons] at hr2 ⊢; omega

/-- **THEOREM 1A (Unconditional Polynomial `W_online` Collapse for `ExpMono` `{ .id, .genx, .lift, .cat }`)**:
    On ANY `DAGWF` `CompDAG` `dag` of size `S` and ANY single query to an `ExpMono` gate `r`,
    every gate `v < S` gains at most `S * (2 * S + 1)` new cache pieces — EVEN when `r` contains
    `2^S` static squaring/lift diamonds! -/
theorem theorem_expMono_single_query_delta {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat)
    {c : DAGCache} {r : Nat} {x : Dyad}
    (hr : r < dag.length) (hx : Dyad.Lt Dyad.zero x) (hre : IsExpMonoGate dag r)
    (hcs : CacheSound dag c) (hnd : CacheNoDup c) (hinv : CacheMonoPieceInv dag c) :
    ∀ v : Nat, v < dag.length → ((evalGate dag C0 (r + 1) c r x).cache v).length - (c v).length ≤
        dag.length * (2 * dag.length + 1) := by
  intro v hv; have heq := evalGateLiftLog_eq_evalGate dag C0 (r + 1) c r x 0; have hlen := evalGateLiftLog_cache_len_eq dag C0 (r + 1) c r x 0 v
  have hok := evalGateLiftLog_expLogOk hwf C0 (r + 1) c r x 0 hr (Nat.lt_succ_self r) hx hre hcs hnd hinv; rw [← heq.2.2.1, hlen, Nat.add_sub_cancel_left]
  let lv := (evalGateLiftLog dag C0 (r + 1) c r x 0).log.filter (fun m => m.gate == v)
  have hkey_lt : ∀ m ∈ lv, m.liftOff < dag.length := by
    intro m hm; have hmem := (List.mem_filter.mp hm).1; have hgd := (hok.1 m hmem).2.1; omega
  have hpw_v : PairwiseRel (fun m1 m2 =>
      Dyad.Le (Dyad.add m1.xOut (Dyad.ofNat m1.liftOff)) (Dyad.add m2.xIn (Dyad.ofNat m2.liftOff)) ∧
      ¬ m1.piece.InDom m2.xIn) lv := by
    have hsub := pairwiseRel_filter (fun m : MissRec => m.gate == v) hok.2
    have hconv : ∀ (xs : List MissRec), (∀ m ∈ xs, m.gate = v) → PairwiseRel (fun m1 m2 => m1.gate = m2.gate →
          Dyad.Le (Dyad.add m1.xOut (Dyad.ofNat m1.liftOff)) (Dyad.add m2.xIn (Dyad.ofNat m2.liftOff)) ∧
          ¬ m1.piece.InDom m2.xIn) xs →
        PairwiseRel (fun m1 m2 =>
          Dyad.Le (Dyad.add m1.xOut (Dyad.ofNat m1.liftOff)) (Dyad.add m2.xIn (Dyad.ofNat m2.liftOff)) ∧
          ¬ m1.piece.InDom m2.xIn) xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons a tl iht =>
        intro ha hp
        refine ⟨fun b hb => hp.1 b hb ((ha a (List.mem_cons_self ..)).trans (ha b (List.mem_cons_of_mem _ hb)).symm),
                iht (fun m hm => ha m (List.mem_cons_of_mem _ hm)) hp.2⟩
    exact hconv lv (fun m hm => of_decide_eq_true (List.mem_filter.mp hm).2) hsub
  have hbd := list_length_le_of_key_bound (fun m : MissRec => m.liftOff) (2 * dag.length + 1) dag.length lv hkey_lt
    (fun d _ => by
      let lvd := lv.filter (fun m => m.liftOff == d)
      have hpw_vd : PairwiseRel (fun m1 m2 => Dyad.Le m1.xOut m2.xIn ∧ ¬ m1.piece.InDom m2.xIn) lvd := by
        have hsub := pairwiseRel_filter (fun m : MissRec => m.liftOff == d) hpw_v
        have hconv : ∀ (xs : List MissRec), (∀ m ∈ xs, m.liftOff = d) →
            PairwiseRel (fun m1 m2 =>
              Dyad.Le (Dyad.add m1.xOut (Dyad.ofNat m1.liftOff)) (Dyad.add m2.xIn (Dyad.ofNat m2.liftOff)) ∧
              ¬ m1.piece.InDom m2.xIn) xs →
            PairwiseRel (fun m1 m2 => Dyad.Le m1.xOut m2.xIn ∧ ¬ m1.piece.InDom m2.xIn) xs := by
          intro xs
          induction xs with
          | nil => intro _ _; trivial
          | cons a tl iht =>
            intro ha hp
            refine ⟨fun b hb => ?_, iht (fun m hm => ha m (List.mem_cons_of_mem _ hm)) hp.2⟩
            rcases hp.1 b hb with ⟨hle, hnot⟩
            rw [ha a (List.mem_cons_self ..), ha b (List.mem_cons_of_mem _ hb), Dyad.add_le_add_cancel_right] at hle; exact ⟨hle, hnot⟩
        exact hconv lvd (fun m hm => of_decide_eq_true (List.mem_filter.mp hm).2) hsub
      have hall_vd : ∀ m ∈ lvd, m.gate = v ∧ Dyad.Lt Dyad.zero m.xIn ∧ ExpMonoPieceInv (monoHeight dag v) (evalDAG dag v) m.piece ∧ m.piece.InDom m.xIn ∧
          Dyad.Eqv m.xOut ((evalDAG dag v).fwd m.xIn) ∧
          Dyad.Le m.xIn m.xOut ∧
          Dyad.Lt (Dyad.ofNat 0) m.xIn := by
        intro m hm; have hmv := (List.mem_filter.mp hm).1; have hmlog := (List.mem_filter.mp hmv).1
        have hmg : m.gate = v := of_decide_eq_true (List.mem_filter.mp hmv).2
        rcases hok.1 m hmlog with ⟨_, _, hpos, _, hpi, hdom, hout, hle, _, _⟩; rw [hmg] at hpi hout; exact ⟨hmg, hpos, hpi, hdom, hout, hle, hpos⟩
      have hcnt := expMono_fixed_vd_misses_le hwf hv (monoHeight dag v) lvd.length 0 lvd (Nat.le_refl _) hall_vd hpw_vd; have hmh_le := monoHeight_le_len hwf hv
      dsimp only [lvd] at hcnt; dsimp only; omega)
  exact hbd

/-- **THEOREM 1B (Unconditional Polynomial `W_online` Collapse for `ContMono` `{ .id, .genX, .lift, .bfBridge, .cat }`)**:
    On ANY `DAGWF` `CompDAG` `dag` of size `S` and ANY single query to a `ContMono` gate `r`,
    every gate `v < S` gains at most `S * (S + 3)` new cache pieces — EVEN when `r` contains
    `2^S` static `bfBridge`/lift squaring diamonds! -/
theorem theorem_contMono_single_query_delta {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat)
    {c : DAGCache} {r : Nat} {x : Dyad}
    (hr : r < dag.length) (hx : Dyad.Lt Dyad.zero x) (hrc : IsContMonoGate dag r)
    (hcs : CacheSound dag c) (hnd : CacheNoDup c) (hinv : CacheMonoPieceInv dag c) :
    ∀ v : Nat, v < dag.length → ((evalGate dag C0 (r + 1) c r x).cache v).length - (c v).length ≤
        dag.length * (dag.length + 3) := by
  intro v hv; have heq := evalGateLiftLog_eq_evalGate dag C0 (r + 1) c r x 0; have hlen := evalGateLiftLog_cache_len_eq dag C0 (r + 1) c r x 0 v
  have hok := evalGateLiftLog_contLogOk hwf C0 (r + 1) c r x 0 hr (Nat.lt_succ_self r) hx hrc hcs hnd hinv; rw [← heq.2.2.1, hlen, Nat.add_sub_cancel_left]
  let lv := (evalGateLiftLog dag C0 (r + 1) c r x 0).log.filter (fun m => m.gate == v)
  have hkey_lt : ∀ m ∈ lv, m.liftOff < dag.length := by
    intro m hm; have hmem := (List.mem_filter.mp hm).1; have hgd := (hok.1 m hmem).2.1; omega
  have hpw_v : PairwiseRel (fun m1 m2 =>
      Dyad.Le (Dyad.add m2.xIn (Dyad.ofNat m2.liftOff)) (Dyad.add m1.xOut (Dyad.ofNat m1.liftOff)) ∧
      ¬ m1.piece.InDom m2.xIn) lv := by
    have hsub := pairwiseRel_filter (fun m : MissRec => m.gate == v) hok.2
    have hconv : ∀ (xs : List MissRec), (∀ m ∈ xs, m.gate = v) → PairwiseRel (fun m1 m2 => m1.gate = m2.gate →
          Dyad.Le (Dyad.add m2.xIn (Dyad.ofNat m2.liftOff)) (Dyad.add m1.xOut (Dyad.ofNat m1.liftOff)) ∧
          ¬ m1.piece.InDom m2.xIn) xs →
        PairwiseRel (fun m1 m2 =>
          Dyad.Le (Dyad.add m2.xIn (Dyad.ofNat m2.liftOff)) (Dyad.add m1.xOut (Dyad.ofNat m1.liftOff)) ∧
          ¬ m1.piece.InDom m2.xIn) xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons a tl iht =>
        intro ha hp
        refine ⟨fun b hb => hp.1 b hb ((ha a (List.mem_cons_self ..)).trans (ha b (List.mem_cons_of_mem _ hb)).symm),
                iht (fun m hm => ha m (List.mem_cons_of_mem _ hm)) hp.2⟩
    exact hconv lv (fun m hm => of_decide_eq_true (List.mem_filter.mp hm).2) hsub
  exact list_length_le_of_key_bound (fun m : MissRec => m.liftOff) (dag.length + 3) dag.length lv hkey_lt
    (fun d _ => by
      let lvd := lv.filter (fun m => m.liftOff == d)
      have hpw_vd : PairwiseRel (fun m1 m2 => Dyad.Le m2.xIn m1.xOut ∧ ¬ m1.piece.InDom m2.xIn) lvd := by
        have hsub := pairwiseRel_filter (fun m : MissRec => m.liftOff == d) hpw_v
        have hconv : ∀ (xs : List MissRec), (∀ m ∈ xs, m.liftOff = d) →
            PairwiseRel (fun m1 m2 =>
              Dyad.Le (Dyad.add m2.xIn (Dyad.ofNat m2.liftOff)) (Dyad.add m1.xOut (Dyad.ofNat m1.liftOff)) ∧
              ¬ m1.piece.InDom m2.xIn) xs →
            PairwiseRel (fun m1 m2 => Dyad.Le m2.xIn m1.xOut ∧ ¬ m1.piece.InDom m2.xIn) xs := by
          intro xs
          induction xs with
          | nil => intro _ _; trivial
          | cons a tl iht =>
            intro ha hp
            refine ⟨fun b hb => ?_, iht (fun m hm => ha m (List.mem_cons_of_mem _ hm)) hp.2⟩
            rcases hp.1 b hb with ⟨hle, hnot⟩
            rw [ha a (List.mem_cons_self ..), ha b (List.mem_cons_of_mem _ hb), Dyad.add_le_add_cancel_right] at hle; exact ⟨hle, hnot⟩
        exact hconv lvd (fun m hm => of_decide_eq_true (List.mem_filter.mp hm).2) hsub
      have hall_vd : ∀ m ∈ lvd, m.gate = v ∧ Dyad.Lt Dyad.zero m.xIn ∧ ContMonoPieceInv (monoHeight dag v) (evalDAG dag v) m.piece ∧ m.piece.InDom m.xIn ∧
          Dyad.Eqv m.xOut ((evalDAG dag v).fwd m.xIn) ∧
          Dyad.Le m.xOut m.xIn := by
        intro m hm; have hmv := (List.mem_filter.mp hm).1; have hmlog := (List.mem_filter.mp hmv).1
        have hmg : m.gate = v := of_decide_eq_true (List.mem_filter.mp hmv).2
        rcases hok.1 m hmlog with ⟨_, _, hpos, _, hpi, hdom, hout, hle, _, _⟩; rw [hmg] at hpi hout; exact ⟨hmg, hpos, hpi, hdom, hout, hle⟩
      have hcnt := contMono_fixed_vd_misses_le hwf hv (monoHeight dag v) lvd hall_vd hpw_vd; have hmh_le := monoHeight_le_len hwf hv
      dsimp only [lvd] at hcnt; dsimp only; omega)

-- =============================================================================
-- SECTION 2: Sharp Negative Result — Unconstrained `{id, genx, lift, bfBridge, cat}`
--            Grammar Is Thompson-`F`-Complete and Realizes `W_online = 2 ^ k` on `Q = 1` at `x = 1`
-- =============================================================================

/-- Constructive length-`n` list builder `[f 0, f 1, ..., f (n - 1)]`. -/
def buildList {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => buildList f n ++ [f n]
theorem buildList_length {α : Type} (f : Nat → α) : ∀ n : Nat, (buildList f n).length = n
  | 0 => rfl
  | n + 1 => by simp [buildList, buildList_length f n]
theorem buildList_getD {α : Type} (f : Nat → α) (d : α) :
    ∀ (n i : Nat), i < n → (buildList f n).getD i d = f i
  | 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | m + 1, i, hi => by
    unfold buildList
    by_cases hlt : i < m
    · have h1 : (buildList f m ++ [f m])[i]? = (buildList f m)[i]? := by
        rw [List.getElem?_append_left (by rw [buildList_length]; exact hlt)]
      simp only [List.getD, h1]; exact buildList_getD f d m i hlt
    · have heq : i = m := by omega
      subst heq
      have h1 : (buildList f i ++ [f i])[i]? = some (f i) := by
        rw [List.getElem?_append_right (by rw [buildList_length]; exact Nat.le_refl i), buildList_length, Nat.sub_self]; rfl
      simp [List.getD, h1]

/-- Pure `BF`-grammar predicate: uses ONLY `{ .id, .genx, .lift, .bfBridge, .cat }`
    (ZERO `.genX` and ZERO `.nbBridge`!). -/
def InBFMonotoneSyntax (dag : List DAGGate) : Prop := ∀ i : Nat, i < dag.length →
    match dag.getD i .id with
    | .id | .genx | .lift _ | .bfBridge _ | .cat _ _ => True
    | .genX | .nbBridge _ => False
def bfCascX : Nat → Nat
  | 0 => 1
  | j + 1 => 11 + 2 * j
def bfCascInvX : Nat → Nat
  | 0 => 2
  | j + 1 => 12 + 2 * j
def bfCascComb (k : Nat) : Nat → Nat
  | 0 => 5
  | j + 1 => 11 + 2 * k + 3 * j + 2
def bfCascStep (k : Nat) : Nat := 11 + 5 * k
def bfCascIter (k : Nat) : Nat → Nat
  | 0 => bfCascStep k
  | j + 1 => bfCascStep k + j + 1
def bfCascStart : Nat := 10
def bfCascRoot (k : Nat) : Nat := 12 + 6 * k

/-- `6 * k + 13`-gate DAG built strictly from `{ .id, .genx, .lift, .bfBridge, .cat }`
    (ZERO `.genX`, ZERO `.nbBridge`) whose single query at `x = 1` forces `2 ^ k` distinct pieces! -/
def bfCascGate (k i : Nat) : DAGGate :=
  if i < 11 then
    match i with
    | 0 => .id
    | 1 => .genx
    | 2 => .bfBridge 0
    | 3 => .lift 2
    | 4 => .cat 1 3
    | 5 => .lift 4
    | 6 => .cat 1 1
    | 7 => .bfBridge 2
    | 8 => .cat 1 7
    | 9 => .cat 8 1
    | _ => .cat 9 1
  else if i < 11 + 2 * k then
    let d := i - 11; let j := d / 2
    if d % 2 = 0 then .cat (bfCascX j) (bfCascX j)
    else .cat (bfCascInvX j) (bfCascInvX j)
  else if i < 11 + 5 * k then
    let d := i - (11 + 2 * k); let j := d / 3; let r := d % 3
    if r = 0 then .cat (bfCascInvX (j + 1)) (bfCascComb k j)
    else if r = 1 then .cat (11 + 2 * k + 3 * j) (bfCascX (j + 1))
    else .cat (bfCascComb k j) (11 + 2 * k + 3 * j + 1)
  else if i = 11 + 5 * k then .cat (bfCascComb k k) 6
  else if i ≤ 11 + 6 * k then
    let j := i - (11 + 5 * k + 1)
    .cat (bfCascIter k j) (bfCascIter k j)
  else .cat bfCascStart (bfCascIter k k)
def bfGrammarCascadingDAG (k : Nat) : List DAGGate := buildList (bfCascGate k) (13 + 6 * k)
theorem bfGrammarCascadingDAG_length (k : Nat) : (bfGrammarCascadingDAG k).length = 6 * k + 13 := by
  unfold bfGrammarCascadingDAG; rw [buildList_length]; omega
theorem bfGrammarCascadingDAG_wf_and_syntax (k : Nat) :
    DAGWF (bfGrammarCascadingDAG k) ∧ InBFMonotoneSyntax (bfGrammarCascadingDAG k) := by
  have hxlt : ∀ j, bfCascX j < 11 + 2 * j := by intro j; cases j <;> dsimp only [bfCascX] <;> omega
  have hXlt : ∀ j, bfCascInvX j < 12 + 2 * j := by intro j; cases j <;> dsimp only [bfCascInvX] <;> omega
  have hclt : ∀ j, bfCascComb k j < 11 + 2 * k + 3 * j := by intro j; cases j <;> dsimp only [bfCascComb] <;> omega
  have hck : bfCascComb k k < 11 + 5 * k := by cases k <;> dsimp only [bfCascComb] <;> omega
  have hilt : ∀ j, bfCascIter k j < 11 + 5 * k + j + 1 := by intro j; cases j <;> dsimp only [bfCascIter, bfCascStep] <;> omega
  have hmain : ∀ i, i < 6 * k + 13 →
      (match bfCascGate k i with | .id | .genx | .genX => True | .lift u | .bfBridge u | .nbBridge u => u < i | .cat u v => u < i ∧ v < i) ∧
      (match bfCascGate k i with | .id | .genx | .lift _ | .bfBridge _ | .cat _ _ => True | .genX | .nbBridge _ => False) := by
    intro i hi
    by_cases h0 : i < 11
    · unfold bfCascGate; rw [if_pos h0]
      match i with
      | 0 | 1 => exact ⟨trivial, trivial⟩
      | 2 | 3 | 5 | 7 => exact ⟨by decide, trivial⟩
      | 4 | 6 | 8 | 9 | 10 => exact ⟨⟨by decide, by decide⟩, trivial⟩
      | n + 11 => exact False.elim (by omega)
    · unfold bfCascGate; rw [if_neg h0]
      by_cases h1 : i < 11 + 2 * k
      · rw [if_pos h1]
        by_cases hev : (i - 11) % 2 = 0
        · rw [if_pos hev]; have := hxlt ((i - 11) / 2); exact ⟨⟨by omega, by omega⟩, trivial⟩
        · rw [if_neg hev]; have := hXlt ((i - 11) / 2); exact ⟨⟨by omega, by omega⟩, trivial⟩
      · rw [if_neg h1]
        by_cases h2 : i < 11 + 5 * k
        · rw [if_pos h2]
          by_cases hr0 : (i - (11 + 2 * k)) % 3 = 0
          · rw [if_pos hr0]; have := hclt ((i - (11 + 2 * k)) / 3); simp only [bfCascInvX]; exact ⟨⟨by omega, by omega⟩, trivial⟩
          · rw [if_neg hr0]
            by_cases hr1 : (i - (11 + 2 * k)) % 3 = 1
            · rw [if_pos hr1]; simp only [bfCascX]; exact ⟨⟨by omega, by omega⟩, trivial⟩
            · rw [if_neg hr1]; have := hclt ((i - (11 + 2 * k)) / 3); exact ⟨⟨by omega, by omega⟩, trivial⟩
        · rw [if_neg h2]
          by_cases h3 : i = 11 + 5 * k
          · rw [if_pos h3]; exact ⟨⟨by omega, by omega⟩, trivial⟩
          · rw [if_neg h3]
            by_cases h4 : i ≤ 11 + 6 * k
            · rw [if_pos h4]; have := hilt (i - (11 + 5 * k + 1)); exact ⟨⟨by omega, by omega⟩, trivial⟩
            · rw [if_neg h4]; dsimp only [bfCascStart]
              have hik : bfCascIter k k < i := by cases k <;> dsimp only [bfCascIter, bfCascStep] at hi h4 ⊢ <;> omega
              exact ⟨⟨by omega, hik⟩, trivial⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [bfGrammarCascadingDAG_length] at hi; rw [bfGrammarCascadingDAG, buildList_getD _ _ _ _ (by omega)]; exact (hmain i hi).1
  · rw [bfGrammarCascadingDAG_length] at hi; rw [bfGrammarCascadingDAG, buildList_getD _ _ _ _ (by omega)]; exact (hmain i hi).2
private theorem bfCasc_getD_small (k i : Nat) (hi : i < 11) :
    (bfGrammarCascadingDAG k).getD i .id =
      match i with
      | 0 => .id | 1 => .genx | 2 => .bfBridge 0 | 3 => .lift 2 | 4 => .cat 1 3
      | 5 => .lift 4 | 6 => .cat 1 1 | 7 => .bfBridge 2 | 8 => .cat 1 7 | 9 => .cat 8 1 | _ => .cat 9 1 := by
  rw [bfGrammarCascadingDAG, buildList_getD _ _ _ _ (by omega)]; unfold bfCascGate; rw [if_pos hi]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => omega
private theorem bfCasc_getD_xSucc (k m : Nat) (h : m < k) :
    (bfGrammarCascadingDAG k).getD (bfCascX (m + 1)) .id = .cat (bfCascX m) (bfCascX m) := by
  rw [bfGrammarCascadingDAG, buildList_getD _ _ _ _ (by simp [bfCascX]; omega)]
  dsimp only [bfCascX]; unfold bfCascGate
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  have : (11 + 2 * m - 11) / 2 = m := by omega
  rw [this]; rfl
private theorem bfCasc_getD_invXSucc (k m : Nat) (h : m < k) :
    (bfGrammarCascadingDAG k).getD (bfCascInvX (m + 1)) .id = .cat (bfCascInvX m) (bfCascInvX m) := by
  rw [bfGrammarCascadingDAG, buildList_getD _ _ _ _ (by simp [bfCascInvX]; omega)]
  dsimp only [bfCascInvX]; unfold bfCascGate
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  have : (12 + 2 * m - 11) / 2 = m := by omega
  rw [this]; rfl
private theorem bfCasc_getD_combTriple (k r : Nat) (h : r < k) :
    (bfGrammarCascadingDAG k).getD (11 + 2 * k + 3 * r) .id = .cat (bfCascInvX (r + 1)) (bfCascComb k r) ∧
    (bfGrammarCascadingDAG k).getD (11 + 2 * k + 3 * r + 1) .id = .cat (11 + 2 * k + 3 * r) (bfCascX (r + 1)) ∧
    (bfGrammarCascadingDAG k).getD (bfCascComb k (r + 1)) .id = .cat (bfCascComb k r) (11 + 2 * k + 3 * r + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bfGrammarCascadingDAG, buildList_getD _ _ _ _ (by omega)]
    unfold bfCascGate; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    have : (11 + 2 * k + 3 * r - (11 + 2 * k)) / 3 = r := by omega
    rw [this]
  · rw [bfGrammarCascadingDAG, buildList_getD _ _ _ _ (by omega)]
    unfold bfCascGate; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    have : (11 + 2 * k + 3 * r + 1 - (11 + 2 * k)) / 3 = r := by omega
    rw [this]
  · rw [bfGrammarCascadingDAG, buildList_getD _ _ _ _ (by simp [bfCascComb]; omega)]
    dsimp only [bfCascComb]; unfold bfCascGate
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    have : (11 + 2 * k + 3 * r + 2 - (11 + 2 * k)) / 3 = r := by omega
    rw [this]; rfl
private theorem bfCasc_getD_step (k : Nat) :
    (bfGrammarCascadingDAG k).getD (bfCascStep k) .id = .cat (bfCascComb k k) 6 := by
  rw [bfGrammarCascadingDAG, buildList_getD _ _ _ _ (by simp [bfCascStep]; omega)]
  dsimp only [bfCascStep]; unfold bfCascGate
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
private theorem bfCasc_getD_iterSucc (k r : Nat) (h : r < k) :
    (bfGrammarCascadingDAG k).getD (bfCascIter k (r + 1)) .id = .cat (bfCascIter k r) (bfCascIter k r) := by
  rw [bfGrammarCascadingDAG, buildList_getD _ _ _ _ (by simp [bfCascIter, bfCascStep]; omega)]
  dsimp only [bfCascIter, bfCascStep]; unfold bfCascGate
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have : 11 + 5 * k + r + 1 - (11 + 5 * k + 1) = r := by omega
  rw [this]; rfl
private theorem bfCasc_getD_root (k : Nat) :
    (bfGrammarCascadingDAG k).getD (bfCascRoot k) .id = .cat bfCascStart (bfCascIter k k) := by
  rw [bfGrammarCascadingDAG, buildList_getD _ _ _ _ (by simp [bfCascRoot])]
  dsimp only [bfCascRoot]; unfold bfCascGate
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
private theorem bfCasc_lt_len (k i : Nat) (h : i < 13) : i < (bfGrammarCascadingDAG k).length := by rw [bfGrammarCascadingDAG_length]; omega
private def evalGateStep (dag : List DAGGate) : DAGGate → DyadHomeo
  | .id => DyadHomeo.id
  | .genx => DyadHomeo.genx
  | .genX => DyadHomeo.genX
  | .lift u => DyadHomeo.lift (evalDAG dag u)
  | .bfBridge u => DyadHomeo.betaFreeBridge (evalDAG dag u)
  | .nbBridge u => DyadHomeo.nativeBetaBridge (evalDAG dag u)
  | .cat u w => DyadHomeo.comp (evalDAG dag u) (evalDAG dag w)
private theorem evalDAG_step_eq {dag : List DAGGate} (hwf : DAGWF dag) {v : Nat} (hv : v < dag.length) :
    evalDAG dag v = evalGateStep dag (dag.getD v .id) := by
  have hg := hwf v hv
  conv => lhs; unfold evalDAG evalDAGAux
  unfold evalGateStep
  cases h : dag.getD v .id with
  | id | genx | genX => rfl
  | lift u | bfBridge u | nbBridge u => rw [h] at hg; dsimp only at hg ⊢; rw [evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hg hv) hg]
  | cat u w =>
    rw [h] at hg; dsimp only at hg ⊢
    rw [evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hg.1 hv) hg.1, evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hg.2 hv) hg.2]
private theorem evalDAG_eq_of_getD {dag : List DAGGate} (hwf : DAGWF dag) {v : Nat} {g : DAGGate}
    (hv : v < dag.length) (hg : dag.getD v .id = g) :
    evalDAG dag v = evalGateStep dag g := by rw [evalDAG_step_eq hwf hv, hg]
private theorem bfCasc_eval_small (k : Nat) :
    let dag := bfGrammarCascadingDAG k
    evalDAG dag 0 = DyadHomeo.id ∧
    evalDAG dag 1 = DyadHomeo.genx ∧
    HomeoEqv (evalDAG dag 2) DyadHomeo.genX ∧
    HomeoEqv (evalDAG dag 5) (DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX))) ∧
    evalDAG dag 6 = DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx ∧
    Dyad.Eqv ((evalDAG dag bfCascStart).fwd Dyad.one) ⟨5, 1⟩ := by
  dsimp only; have hwf := (bfGrammarCascadingDAG_wf_and_syntax k).1
  have h0 : evalDAG (bfGrammarCascadingDAG k) 0 = DyadHomeo.id := evalDAG_eq_of_getD hwf (bfCasc_lt_len k 0 (by decide)) (bfCasc_getD_small k 0 (by decide))
  have h1 : evalDAG (bfGrammarCascadingDAG k) 1 = DyadHomeo.genx := evalDAG_eq_of_getD hwf (bfCasc_lt_len k 1 (by decide)) (bfCasc_getD_small k 1 (by decide))
  have h2 : HomeoEqv (evalDAG (bfGrammarCascadingDAG k) 2) DyadHomeo.genX := by
    have he := evalDAG_eq_of_getD hwf (bfCasc_lt_len k 2 (by decide)) (bfCasc_getD_small k 2 (by decide))
    dsimp only [evalGateStep] at he; rw [he, h0]; exact DyadHomeo.bfBridge_id_eqv_genX
  have h3 : HomeoEqv (evalDAG (bfGrammarCascadingDAG k) 3) (DyadHomeo.lift DyadHomeo.genX) := by
    have he := evalDAG_eq_of_getD hwf (bfCasc_lt_len k 3 (by decide)) (bfCasc_getD_small k 3 (by decide))
    dsimp only [evalGateStep] at he; rw [he]; exact DyadHomeo.homeoEqv_lift h2
  have h4 : HomeoEqv (evalDAG (bfGrammarCascadingDAG k) 4) (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)) := by
    have he := evalDAG_eq_of_getD hwf (bfCasc_lt_len k 4 (by decide)) (bfCasc_getD_small k 4 (by decide))
    dsimp only [evalGateStep] at he; rw [he, h1]; exact DyadHomeo.homeoEqv_comp (homeoEqv_refl _) h3
  have h5 : HomeoEqv (evalDAG (bfGrammarCascadingDAG k) 5)
      (DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX))) := by
    have he := evalDAG_eq_of_getD hwf (bfCasc_lt_len k 5 (by decide)) (bfCasc_getD_small k 5 (by decide))
    dsimp only [evalGateStep] at he; rw [he]; exact DyadHomeo.homeoEqv_lift h4
  have h6 : evalDAG (bfGrammarCascadingDAG k) 6 = DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx := by
    have he := evalDAG_eq_of_getD hwf (bfCasc_lt_len k 6 (by decide)) (bfCasc_getD_small k 6 (by decide))
    dsimp only [evalGateStep] at he; rw [he, h1]
  have h7 : HomeoEqv (evalDAG (bfGrammarCascadingDAG k) 7) (DyadHomeo.betaFreeBridge DyadHomeo.genX) := by
    have he := evalDAG_eq_of_getD hwf (bfCasc_lt_len k 7 (by decide)) (bfCasc_getD_small k 7 (by decide))
    dsimp only [evalGateStep] at he; rw [he]; exact DyadHomeo.homeoEqv_bfBridge h2
  have h8 : HomeoEqv (evalDAG (bfGrammarCascadingDAG k) 8) (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.betaFreeBridge DyadHomeo.genX)) := by
    have he := evalDAG_eq_of_getD hwf (bfCasc_lt_len k 8 (by decide)) (bfCasc_getD_small k 8 (by decide))
    dsimp only [evalGateStep] at he; rw [he, h1]; exact DyadHomeo.homeoEqv_comp (homeoEqv_refl _) h7
  have h9 : HomeoEqv (evalDAG (bfGrammarCascadingDAG k) 9)
      (DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.betaFreeBridge DyadHomeo.genX)) DyadHomeo.genx) := by
    have he := evalDAG_eq_of_getD hwf (bfCasc_lt_len k 9 (by decide)) (bfCasc_getD_small k 9 (by decide))
    dsimp only [evalGateStep] at he; rw [he, h1]; exact DyadHomeo.homeoEqv_comp h8 (homeoEqv_refl _)
  have h10 : Dyad.Eqv ((evalDAG (bfGrammarCascadingDAG k) bfCascStart).fwd Dyad.one) ⟨5, 1⟩ := by
    have he := evalDAG_eq_of_getD hwf (bfCasc_lt_len k 10 (by decide)) (bfCasc_getD_small k 10 (by decide))
    dsimp only [evalGateStep] at he; unfold bfCascStart; rw [he, h1]; exact Dyad.eqv_trans (DyadHomeo.genx.congr (h9 Dyad.one))
      (by unfold DyadHomeo.comp DyadHomeo.betaFreeBridge DyadHomeo.lift DyadHomeo.genx DyadHomeo.genX Dyad.Eqv Dyad.one; decide)
  exact ⟨h0, h1, h2, h5, h6, h10⟩
private theorem bfCasc_eval_x_invX (k : Nat) :
    let dag := bfGrammarCascadingDAG k
    ∀ j, j ≤ k → (∀ x, Dyad.Lt Dyad.one x → Dyad.Eqv ((evalDAG dag (bfCascX j)).fwd x) (Dyad.add x (Dyad.ofNat (2 ^ j)))) ∧
      (∀ x, Dyad.Lt (Dyad.ofNat (2 ^ j + 1)) x → Dyad.Eqv ((evalDAG dag (bfCascInvX j)).fwd x) (Dyad.sub x (Dyad.ofNat (2 ^ j)))) ∧
      (∀ x, Dyad.Le x (Dyad.ofNat (2 ^ j + 1)) → Dyad.Le ((evalDAG dag (bfCascInvX j)).fwd x) Dyad.one) ∧
      (∀ x, Dyad.Eqv ((evalDAG dag (bfCascX j)).fwd ((evalDAG dag (bfCascInvX j)).fwd x)) x) := by
  dsimp only; have hwf := (bfGrammarCascadingDAG_wf_and_syntax k).1; have hlen := bfGrammarCascadingDAG_length k; rcases bfCasc_eval_small k with ⟨_, h1, h2, _, _, _⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
    · dsimp only [bfCascX]; rw [h1]; exact Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hx) (Dyad.addOne_eqv_add_one x)
    · dsimp only [bfCascInvX]; exact Dyad.eqv_trans (h2 x) (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hx) (Dyad.subOne_eqv_sub_one x))
    · dsimp only [bfCascInvX]; apply (Dyad.le_congr (Dyad.eqv_symm (Dyad.eqv_trans (h2 x) (DyadHomeo.genX_of_le_two hx))) (Dyad.eqv_refl _)).mp
      unfold Dyad.Le Dyad.ofNat at hx; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hx ⊢; rw [Int.pow_succ]; omega
    · dsimp only [bfCascX, bfCascInvX]; rw [h1]; exact Dyad.eqv_trans (DyadHomeo.genx.congr (h2 x)) (DyadHomeo.genx_genX_id x)
  | succ m ih =>
    intro hmk
    rcases ih (by omega) with ⟨hx_m, hX_m, hX_le, hid_m⟩
    have hgx : evalDAG (bfGrammarCascadingDAG k) (bfCascX (m + 1)) =
        DyadHomeo.comp (evalDAG (bfGrammarCascadingDAG k) (bfCascX m)) (evalDAG (bfGrammarCascadingDAG k) (bfCascX m)) :=
      evalDAG_eq_of_getD hwf (by rw [hlen]; dsimp only [bfCascX]; omega) (bfCasc_getD_xSucc k m (by omega))
    have hgX : evalDAG (bfGrammarCascadingDAG k) (bfCascInvX (m + 1)) =
        DyadHomeo.comp (evalDAG (bfGrammarCascadingDAG k) (bfCascInvX m)) (evalDAG (bfGrammarCascadingDAG k) (bfCascInvX m)) :=
      evalDAG_eq_of_getD hwf (by rw [hlen]; dsimp only [bfCascInvX]; omega) (bfCasc_getD_invXSucc k m (by omega))
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
    · rw [hgx]; dsimp only [DyadHomeo.comp]; have h1' := hx_m x hx
      have hy_gt : Dyad.Lt Dyad.one ((evalDAG (bfGrammarCascadingDAG k) (bfCascX m)).fwd x) := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1')).mp
          (Dyad.lt_of_lt_of_le hx ((Dyad.le_congr (Dyad.zero_add x) (Dyad.add_comm _ _)).mp
            (Dyad.add_le_add_right x (Dyad.ofNat_le_iff (m := 0) (n := 2 ^ m) |>.mpr (Nat.zero_le _)))))
      exact Dyad.eqv_trans (Dyad.eqv_trans (hx_m _ hy_gt) (Dyad.add_congr h1' (Dyad.eqv_refl _)))
        (Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.add_congr (Dyad.eqv_refl _) (by rw [hpow]; exact Dyad.ofNat_add (2 ^ m) (2 ^ m))))
    · rw [hgX]; dsimp only [DyadHomeo.comp]
      have hx1 : Dyad.Lt (Dyad.ofNat (2 ^ m + 1)) x :=
        Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (by rw [hpow]; exact Nat.add_le_add_right (Nat.le_add_right _ _) 1)) hx
      have h1' := hX_m x hx1
      have hy_gt : Dyad.Lt (Dyad.ofNat (2 ^ m + 1)) ((evalDAG (bfGrammarCascadingDAG k) (bfCascInvX m)).fwd x) := by
        apply (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1')).mp
        unfold Dyad.Lt Dyad.ofNat at hx; unfold Dyad.Lt Dyad.sub Dyad.ofNat; dsimp only at hx ⊢
        simp only [Nat.add_zero, Int.pow_zero, Int.mul_one] at hx ⊢
        have hpp : ((2 ^ (m + 1) + 1 : Nat) : Int) = ((2 ^ m + 1 : Nat) : Int) + ((2 ^ m : Nat) : Int) := by rw [hpow]; omega
        rw [hpp, Int.add_mul] at hx; omega
      refine Dyad.eqv_trans (Dyad.eqv_trans (hX_m _ hy_gt) (Dyad.sub_congr h1' (Dyad.eqv_refl _))) ?_
      rw [hpow]
      have hsub : Dyad.Eqv (Dyad.sub (Dyad.sub x (Dyad.ofNat (2 ^ m))) (Dyad.ofNat (2 ^ m)))
                           (Dyad.sub x (Dyad.add (Dyad.ofNat (2 ^ m)) (Dyad.ofNat (2 ^ m)))) := by
        unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.ofNat; dsimp only; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.add_mul, Int.sub_mul]; omega
      exact Dyad.eqv_trans hsub (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.ofNat_add (2 ^ m) (2 ^ m)))
    · rw [hgX]; dsimp only [DyadHomeo.comp]
      cases hcmp : Dyad.leb x (Dyad.ofNat (2 ^ m + 1)) with
      | true => exact hX_le _ (Dyad.le_trans (hX_le x (Dyad.leb_true_iff.mp hcmp)) (Dyad.ofNat_le_iff (m := 1) (n := 2 ^ m + 1) |>.mpr (Nat.le_add_left 1 _)))
      | false =>
        have h1' := hX_m x (Dyad.leb_false_iff.mp hcmp); apply hX_le _ ((Dyad.le_congr (Dyad.eqv_symm h1') (Dyad.eqv_refl _)).mp _)
        unfold Dyad.Le Dyad.ofNat at hx; unfold Dyad.Le Dyad.sub Dyad.ofNat; dsimp only at hx ⊢
        simp only [Nat.add_zero, Int.pow_zero, Int.mul_one] at hx ⊢
        have hpp : ((2 ^ (m + 1) + 1 : Nat) : Int) = ((2 ^ m + 1 : Nat) : Int) + ((2 ^ m : Nat) : Int) := by rw [hpow]; omega
        rw [hpp, Int.add_mul] at hx; omega
    · rw [hgx, hgX]; dsimp only [DyadHomeo.comp]; exact Dyad.eqv_trans ((evalDAG (bfGrammarCascadingDAG k) (bfCascX m)).congr (hid_m _)) (hid_m x)
private theorem bfCasc_eval_comb (k : Nat) :
    let dag := bfGrammarCascadingDAG k
    ∀ j, j ≤ k → (∀ x, Dyad.Le x Dyad.one → Dyad.Eqv ((evalDAG dag (bfCascComb k j)).fwd x) x) ∧
      (∀ x, Dyad.Le (Dyad.ofNat (2 ^ (j + 1) + 1)) x → Dyad.Eqv ((evalDAG dag (bfCascComb k j)).fwd x) x) ∧
      (∀ m, m < 2 ^ j → Dyad.Eqv ((evalDAG dag (bfCascComb k j)).fwd (Dyad.ofNat (2 * m + 3))) (Dyad.ofNat (2 * m + 3))) ∧
      (∀ m, m < 2 ^ j → Dyad.Eqv ((evalDAG dag (bfCascComb k j)).fwd (Dyad.ofNat (2 * m + 2))) (Dyad.add (Dyad.ofNat (2 * m + 2)) Dyad.halfOne)) ∧
      (∀ m, m < 2 ^ j → ∀ x, Dyad.Lt (Dyad.ofNat (2 * m + 2)) x → Dyad.Lt x (Dyad.ofNat (2 * m + 3)) →
        Dyad.Eqv ((evalDAG dag (bfCascComb k j)).fwd x) (Dyad.half (Dyad.add x (Dyad.ofNat (2 * m + 3))))) := by
  dsimp only; have hwf := (bfGrammarCascadingDAG_wf_and_syntax k).1; have hlen := bfGrammarCascadingDAG_length k
  rcases bfCasc_eval_small k with ⟨_, _, _, hcomb0, _, _⟩; intro j
  induction j with
  | zero =>
    intro _; dsimp only [bfCascComb]
    refine ⟨fun x hx => Dyad.eqv_trans (hcomb0 x) (DyadHomeo.lift_of_le_one _ hx), fun x hx => ?_, fun m hm => ?_, fun m hm => ?_, fun m hm x hxlo hxhi => ?_⟩
    · have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_of_lt_of_le (by unfold Dyad.Lt Dyad.one Dyad.ofNat; decide) hx
      have hsub1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
        unfold Dyad.Le Dyad.ofNat at hx; unfold Dyad.Lt Dyad.one Dyad.subOne; dsimp only at hx ⊢
        have := Dyad.pow2_pos_int x.exp; omega
      have hgx := Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hsub1) (Dyad.addOne_subOne x)
      have hlgX : Dyad.Eqv ((DyadHomeo.lift DyadHomeo.genX).fwd x) (Dyad.subOne x) := by
        refine Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hx1) ?_
        cases hgt2b : Dyad.ltb Dyad.two (Dyad.subOne x) with
        | true => exact Dyad.eqv_trans (Dyad.addOne_congr (DyadHomeo.genX_of_gt_two (Dyad.ltb_true_iff.mp hgt2b))) (Dyad.addOne_subOne (Dyad.subOne x))
        | false =>
          have hle2 : Dyad.Le (Dyad.subOne x) Dyad.two := Dyad.ltb_false_iff.mp hgt2b
          have heq3 : Dyad.Eqv x (Dyad.ofNat 3) := by
            unfold Dyad.Le Dyad.ofNat at hx; unfold Dyad.Le Dyad.subOne Dyad.two at hle2
            unfold Dyad.Eqv Dyad.ofNat; dsimp only at hx hle2 ⊢
            simp only [Int.pow_zero, Int.mul_one] at hx hle2 ⊢; omega
          exact Dyad.eqv_trans (Dyad.addOne_congr (DyadHomeo.genX_of_le_two hle2))
            (by
              unfold Dyad.Eqv Dyad.ofNat at heq3; unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.subOne; dsimp only at heq3 ⊢
              rw [Int.pow_succ]; simp only [Int.pow_zero, Int.mul_one] at heq3 ⊢
              have h2e : (2 ^ x.exp : Int) * 2 = 2 ^ x.exp + 2 ^ x.exp := by omega
              rw [h2e, heq3]; simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_assoc]; omega)
      exact Dyad.eqv_trans (hcomb0 x) (Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hx1)
        (Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr hgx) hlgX)) (Dyad.addOne_subOne x)))
    · have hm0 : m = 0 := by omega
      subst hm0
      exact Dyad.eqv_trans (hcomb0 _) (by unfold DyadHomeo.lift DyadHomeo.comp DyadHomeo.genx DyadHomeo.genX Dyad.Eqv Dyad.ofNat; decide)
    · have hm0 : m = 0 := by omega
      subst hm0
      exact Dyad.eqv_trans (hcomb0 _) (by unfold DyadHomeo.lift DyadHomeo.comp DyadHomeo.genx DyadHomeo.genX Dyad.Eqv Dyad.ofNat Dyad.add Dyad.halfOne; decide)
    · have hm0 : m = 0 := by omega
      subst hm0
      have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.ofNat; decide) hxlo
      have hsub1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
        unfold Dyad.Lt Dyad.ofNat at hxlo; unfold Dyad.Lt Dyad.one Dyad.subOne; dsimp only at hxlo ⊢; omega
      have hgx := Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hsub1) (Dyad.addOne_subOne x)
      have hsub_le2 : Dyad.Le (Dyad.subOne x) Dyad.two := by
        unfold Dyad.Lt Dyad.ofNat at hxhi; unfold Dyad.Le Dyad.subOne Dyad.two; dsimp only at hxhi ⊢; omega
      have hlgX := Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hx1) (Dyad.addOne_congr (DyadHomeo.genX_of_le_two hsub_le2))
      have halg : Dyad.Eqv (Dyad.addOne (Dyad.addOne (Dyad.half (Dyad.subOne x)))) (Dyad.half (Dyad.add x (Dyad.ofNat 3))) := by
        unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.subOne Dyad.add Dyad.ofNat; dsimp only; rw [Int.pow_succ, Int.pow_zero]
        have h2e : (2 ^ x.exp : Int) * 2 = 2 ^ x.exp + 2 ^ x.exp := by omega
        rw [h2e]; simp only [Int.mul_one, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_assoc]; omega
      exact Dyad.eqv_trans (hcomb0 x) (Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hx1)
        (Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr hgx) hlgX)) halg))
  | succ r ihr =>
    intro hrk
    rcases ihr (by omega) with ⟨hlo_r, hhi_r, hodd_r, hev_r, hmid_r⟩
    rcases bfCasc_eval_x_invX k (r + 1) hrk with ⟨hx_s, hX_s, hX_le, hid_s⟩
    rcases bfCasc_getD_combTriple k r (by omega) with ⟨hg0d, hg1d, hg2d⟩
    have hstep_comb : evalDAG (bfGrammarCascadingDAG k) (bfCascComb k (r + 1)) = DyadHomeo.comp (evalDAG (bfGrammarCascadingDAG k) (bfCascComb k r))
          (DyadHomeo.comp (DyadHomeo.comp (evalDAG (bfGrammarCascadingDAG k) (bfCascInvX (r + 1))) (evalDAG (bfGrammarCascadingDAG k) (bfCascComb k r)))
            (evalDAG (bfGrammarCascadingDAG k) (bfCascX (r + 1)))) := by
      have hg0 : evalDAG (bfGrammarCascadingDAG k) (11 + 2 * k + 3 * r) =
          DyadHomeo.comp (evalDAG (bfGrammarCascadingDAG k) (bfCascInvX (r + 1))) (evalDAG (bfGrammarCascadingDAG k) (bfCascComb k r)) :=
        evalDAG_eq_of_getD hwf (by rw [hlen]; omega) hg0d
      have hg1 : evalDAG (bfGrammarCascadingDAG k) (11 + 2 * k + 3 * r + 1) =
          DyadHomeo.comp (evalDAG (bfGrammarCascadingDAG k) (11 + 2 * k + 3 * r)) (evalDAG (bfGrammarCascadingDAG k) (bfCascX (r + 1))) :=
        evalDAG_eq_of_getD hwf (by rw [hlen]; omega) hg1d
      have hg2 := evalDAG_eq_of_getD hwf (by rw [hlen]; dsimp only [bfCascComb]; omega) hg2d
      dsimp only [evalGateStep] at hg2; rw [hg2, hg1, hg0]
    let fC := evalDAG (bfGrammarCascadingDAG k) (bfCascComb k r); let fX := evalDAG (bfGrammarCascadingDAG k) (bfCascX (r + 1))
    let fInv := evalDAG (bfGrammarCascadingDAG k) (bfCascInvX (r + 1))
    have hS : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
    have hconj_fix_le : ∀ y, Dyad.Le y (Dyad.ofNat (2 ^ (r + 1) + 1)) → Dyad.Eqv (fX.fwd (fC.fwd (fInv.fwd y))) y :=
      fun y hy => Dyad.eqv_trans (fX.congr (hlo_r (fInv.fwd y) (hX_le y hy))) (hid_s y)
    have hconj_gt : ∀ y, Dyad.Lt (Dyad.ofNat (2 ^ (r + 1) + 1)) y → Dyad.Lt Dyad.one (fC.fwd (Dyad.sub y (Dyad.ofNat (2 ^ (r + 1))))) →
        Dyad.Eqv (fX.fwd (fC.fwd (fInv.fwd y)))
          (Dyad.add (fC.fwd (Dyad.sub y (Dyad.ofNat (2 ^ (r + 1))))) (Dyad.ofNat (2 ^ (r + 1)))) := by
      intro y hy hfc1; have h1' := fC.congr (hX_s y hy)
      exact Dyad.eqv_trans (hx_s _ ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1')).mp hfc1)) (Dyad.add_congr h1' (Dyad.eqv_refl _))
    have hfc_gt1 : ∀ z, Dyad.Lt Dyad.one z → Dyad.Lt Dyad.one (fC.fwd z) := by
      intro z hz
      have hcr_lt : bfCascComb k r < (bfGrammarCascadingDAG k).length := by rw [hlen]; cases r <;> simp [bfCascComb] <;> omega
      exact (Dyad.lt_congr (hlo_r Dyad.one (Dyad.le_refl _)) (Dyad.eqv_refl _)).mp
        (evalDAG_strictMono_direct hwf hcr_lt (by unfold Dyad.Lt Dyad.zero Dyad.one; decide) hz)
    have hpow2 : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun m hm => ?_, fun m hm => ?_, fun m hm x hxlo hxhi => ?_⟩
    · rw [hstep_comb]; dsimp only [DyadHomeo.comp]; have h1' := hlo_r x hx
      exact Dyad.eqv_trans (hconj_fix_le _ (Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm h1') (Dyad.eqv_refl _)).mp hx)
        (Dyad.ofNat_le_iff (m := 1) (n := 2 ^ (r + 1) + 1) |>.mpr (by omega)))) h1'
    · rw [hstep_comb]; dsimp only [DyadHomeo.comp]
      have h1' := hhi_r x (Dyad.le_trans (Dyad.ofNat_le_iff.mpr (by rw [hpow2]; have := Nat.one_le_pow (r + 1) 2 (by decide); omega)) hx)
      have hsub_ge : Dyad.Le (Dyad.ofNat (2 ^ (r + 1) + 1)) (Dyad.sub x (Dyad.ofNat (2 ^ (r + 1)))) := by
        unfold Dyad.Le Dyad.ofNat at hx; unfold Dyad.Le Dyad.sub Dyad.ofNat; dsimp only at hx ⊢
        simp only [Nat.add_zero, Int.pow_zero, Int.mul_one] at hx ⊢
        have hpp : ((2 ^ (r + 2) + 1 : Nat) : Int) = ((2 ^ (r + 1) + 1 : Nat) : Int) + ((2 ^ (r + 1) : Nat) : Int) := by rw [hpow2]; omega
        rw [hpp, Int.add_mul] at hx; omega
      have hx_gt : Dyad.Lt (Dyad.ofNat (2 ^ (r + 1) + 1)) x :=
        Dyad.lt_of_lt_of_le (Dyad.ofNat_lt_iff.mpr (by rw [hpow2]; have := Nat.one_le_pow (r + 1) 2 (by decide); omega)) hx
      have hfc1 := hfc_gt1 _ (Dyad.lt_of_lt_of_le (Dyad.ofNat_lt_iff (m := 1) (n := 2 ^ (r + 1) + 1) |>.mpr (by have := Nat.one_le_pow (r + 1) 2 (by decide); omega)) hsub_ge)
      exact Dyad.eqv_trans (Dyad.eqv_trans (fX.congr (fC.congr (fInv.congr h1'))) (hconj_gt x hx_gt hfc1))
        (Dyad.eqv_trans (Dyad.add_congr (hhi_r _ hsub_ge) (Dyad.eqv_refl _)) (Dyad.add_sub_cancel _ _))
    · rw [hstep_comb]; dsimp only [DyadHomeo.comp]
      by_cases hmlt : m < 2 ^ r
      · have h1' := hodd_r m hmlt
        exact Dyad.eqv_trans (hconj_fix_le _ ((Dyad.le_congr (Dyad.eqv_symm h1') (Dyad.eqv_refl _)).mp (Dyad.ofNat_le_iff.mpr (by rw [hS]; omega)))) h1'
      · let m' := m - 2 ^ r
        have h1' := hhi_r (Dyad.ofNat (2 * m + 3)) (Dyad.ofNat_le_iff (m := 2 ^ (r + 1) + 1) (n := 2 * m + 3) |>.mpr (by rw [hS]; omega))
        have hsub : Dyad.Eqv (Dyad.sub (Dyad.ofNat (2 * m + 3)) (Dyad.ofNat (2 ^ (r + 1)))) (Dyad.ofNat (2 * m' + 3)) := by
          unfold Dyad.Eqv Dyad.sub Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; dsimp only [m']; rw [hS]; omega
        have hfc1 := hfc_gt1 _ ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsub)).mp (Dyad.ofNat_lt_iff (m := 1) (n := 2 * m' + 3) |>.mpr (by omega)))
        have h4 := Dyad.eqv_trans (Dyad.eqv_trans (fX.congr (fC.congr (fInv.congr h1'))) (hconj_gt _ (Dyad.ofNat_lt_iff.mpr (by rw [hS]; omega)) hfc1))
          (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (fC.congr hsub) (hodd_r m' (by rw [hS] at hm; omega))) (Dyad.eqv_refl _)) (Dyad.ofNat_add (2 * m' + 3) (2 ^ (r + 1))))
        rwa [show 2 * m' + 3 + 2 ^ (r + 1) = 2 * m + 3 by dsimp only [m']; rw [hS]; omega] at h4
    · rw [hstep_comb]; dsimp only [DyadHomeo.comp]
      by_cases hmlt : m < 2 ^ r
      · have h1' := hev_r m hmlt
        refine Dyad.eqv_trans (hconj_fix_le _ ((Dyad.le_congr (Dyad.eqv_symm h1') (Dyad.eqv_refl _)).mp ?_)) h1'
        unfold Dyad.Le Dyad.add Dyad.ofNat Dyad.halfOne; dsimp only; simp only [Nat.zero_add, Int.pow_succ, Int.pow_zero, Int.mul_one]; rw [hS]; omega
      · let m' := m - 2 ^ r
        have h1' := hhi_r (Dyad.ofNat (2 * m + 2)) (Dyad.ofNat_le_iff (m := 2 ^ (r + 1) + 1) (n := 2 * m + 2) |>.mpr (by rw [hS]; omega))
        have hsub : Dyad.Eqv (Dyad.sub (Dyad.ofNat (2 * m + 2)) (Dyad.ofNat (2 ^ (r + 1)))) (Dyad.ofNat (2 * m' + 2)) := by
          unfold Dyad.Eqv Dyad.sub Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; dsimp only [m']; rw [hS]; omega
        have hfc1 := hfc_gt1 _ ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsub)).mp (Dyad.ofNat_lt_iff (m := 1) (n := 2 * m' + 2) |>.mpr (by omega)))
        refine Dyad.eqv_trans (Dyad.eqv_trans (fX.congr (fC.congr (fInv.congr h1'))) (hconj_gt _ (Dyad.ofNat_lt_iff.mpr (by rw [hS]; omega)) hfc1))
          (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (fC.congr hsub) (hev_r m' (by rw [hS] at hm; omega))) (Dyad.eqv_refl _)) ?_)
        unfold Dyad.Eqv Dyad.add Dyad.ofNat Dyad.halfOne; dsimp only; simp only [Nat.zero_add, Nat.add_zero, Int.pow_succ, Int.pow_zero, Int.mul_one]
        dsimp only [m']; rw [hS]; omega
    · rw [hstep_comb]; dsimp only [DyadHomeo.comp]
      by_cases hmlt : m < 2 ^ r
      · have h1' := hmid_r m hmlt x hxlo hxhi
        refine Dyad.eqv_trans (hconj_fix_le _ ((Dyad.le_congr (Dyad.eqv_symm h1') (Dyad.eqv_refl _)).mp ?_)) h1'
        unfold Dyad.Lt Dyad.ofNat at hxhi; unfold Dyad.Le Dyad.half Dyad.add Dyad.ofNat; dsimp only at hxhi ⊢
        rw [Int.pow_succ]; simp only [Int.pow_zero, Int.mul_one] at hxhi ⊢
        have hm1 : ((2 * m + 3 : Nat) : Int) * (2 ^ x.exp : Int) ≤ ((2 ^ (r + 1) + 1 : Nat) : Int) * (2 ^ x.exp : Int) :=
          Int.mul_le_mul_of_nonneg_right (by rw [hS]; omega) (by have := Dyad.pow2_pos_int x.exp; omega)
        have h2e : (2 ^ x.exp : Int) * 2 = 2 ^ x.exp + 2 ^ x.exp := by omega
        rw [h2e, Int.mul_add]; omega
      · let m' := m - 2 ^ r
        have hgt : Dyad.Lt (Dyad.ofNat (2 ^ (r + 1) + 1)) x := Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (by rw [hS]; omega)) hxlo
        have h1' := hhi_r x (Dyad.le_of_lt hgt)
        have hxlo' : Dyad.Lt (Dyad.ofNat (2 * m' + 2)) (Dyad.sub x (Dyad.ofNat (2 ^ (r + 1)))) := by
          unfold Dyad.Lt Dyad.ofNat at hxlo; unfold Dyad.Lt Dyad.sub Dyad.ofNat; dsimp only at hxlo ⊢
          simp only [Nat.add_zero, Int.pow_zero, Int.mul_one] at hxlo ⊢
          have hpp : ((2 * m + 2 : Nat) : Int) = ((2 * m' + 2 : Nat) : Int) + ((2 ^ (r + 1) : Nat) : Int) := by dsimp only [m']; rw [hS]; omega
          rw [hpp, Int.add_mul] at hxlo; omega
        have hxhi' : Dyad.Lt (Dyad.sub x (Dyad.ofNat (2 ^ (r + 1)))) (Dyad.ofNat (2 * m' + 3)) := by
          unfold Dyad.Lt Dyad.ofNat at hxhi; unfold Dyad.Lt Dyad.sub Dyad.ofNat; dsimp only at hxhi ⊢
          simp only [Nat.add_zero, Int.pow_zero, Int.mul_one] at hxhi ⊢
          have hpp : ((2 * m + 3 : Nat) : Int) = ((2 * m' + 3 : Nat) : Int) + ((2 ^ (r + 1) : Nat) : Int) := by dsimp only [m']; rw [hS]; omega
          rw [hpp, Int.add_mul] at hxhi; omega
        have hfc1 := hfc_gt1 _ (Dyad.lt_trans (Dyad.ofNat_lt_iff (m := 1) (n := 2 * m' + 2) |>.mpr (by omega)) hxlo')
        refine Dyad.eqv_trans (Dyad.eqv_trans (fX.congr (fC.congr (fInv.congr h1'))) (hconj_gt x hgt hfc1))
          (Dyad.eqv_trans (Dyad.add_congr (hmid_r m' (by rw [hS] at hm; omega) _ hxlo' hxhi') (Dyad.eqv_refl _)) ?_)
        unfold Dyad.Eqv Dyad.add Dyad.half Dyad.sub Dyad.ofNat; dsimp only; rw [Int.pow_succ]; simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
        have hpp : ((2 * m + 3 : Nat) : Int) = ((2 * m' + 3 : Nat) : Int) + ((2 ^ (r + 1) : Nat) : Int) := by dsimp only [m']; rw [hS]; omega
        have h2e : (2 ^ x.exp : Int) * 2 = 2 ^ x.exp + 2 ^ x.exp := by omega
        rw [hpp, h2e]; simp only [Int.add_mul, Int.sub_mul, Int.mul_add]; omega

/-- Pigeonhole lower bound: `N` points covered by `tbl` with no single piece covering two distinct points
    implies `N ≤ tbl.length`. -/
private theorem table_length_ge_of_separated_points {tbl : List MergedBitPiece} (z : Nat → Dyad) :
    ∀ N : Nat, (∀ m, m < N → ∃ pc ∈ tbl, pc.InDom (z m)) → (∀ a b, a < b → b < N → ∀ pc ∈ tbl, ¬ (pc.InDom (z a) ∧ pc.InDom (z b))) →
      N ≤ tbl.length := by
  suffices h : ∀ (ts : List MergedBitPiece) (idxs : List Nat), idxs.Nodup → (∀ m ∈ idxs, ∃ pc ∈ ts, pc.InDom (z m)) →
      (∀ a ∈ idxs, ∀ b ∈ idxs, a < b → ∀ pc ∈ ts, ¬ (pc.InDom (z a) ∧ pc.InDom (z b))) →
      idxs.length ≤ ts.length by
    have hpw_snoc : ∀ {l : List Nat} {x : Nat}, l.Nodup → (∀ y ∈ l, y ≠ x) → (l ++ [x]).Nodup := by
      intro l x hl hne
      induction l with
      | nil => exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
      | cons a as ihl =>
        rcases hl with _ | ⟨ha, has⟩
        refine List.Pairwise.cons (fun b hb => ?_) (ihl has (fun y hy => hne y (List.mem_cons_of_mem _ hy)))
        rcases List.mem_append.mp hb with h1 | h2
        · exact ha b h1
        · rcases List.mem_singleton.mp h2 with rfl; exact hne a (List.mem_cons_self ..)
    have hnd_range : ∀ M : Nat, (List.range M).Nodup := by
      intro M; induction M with
      | zero => exact List.Pairwise.nil
      | succ m ihm => rw [List.range_succ]; exact hpw_snoc ihm (fun y hy => Nat.ne_of_lt (List.mem_range.mp hy))
    intro N hcov hsep
    have hr := h tbl (List.range N) (hnd_range N) (fun m hm => hcov m (List.mem_range.mp hm))
      (fun a ha b hb hab => hsep a b hab (List.mem_range.mp hb))
    rwa [List.length_range] at hr
  intro ts
  induction ts with
  | nil =>
    intro idxs _ hcov _
    cases idxs with | nil => exact Nat.le_refl 0 | cons a _ => rcases hcov a (List.mem_cons_self ..) with ⟨_, hm, _⟩; cases hm
  | cons p rest ih =>
    intro idxs hnd hcov hsep
    let kept := idxs.filter (fun m => !p.inDomBool (z m))
    let hit := idxs.filter (fun m => p.inDomBool (z m))
    have hpart : idxs.length = hit.length + kept.length := by
      clear hnd hcov hsep
      induction idxs with
      | nil => rfl
      | cons a tl iht =>
        dsimp only [hit, kept] at iht ⊢; simp only [List.filter_cons, List.length_cons]
        cases p.inDomBool (z a) <;> simp <;> omega
    have hhit_le1 : hit.length ≤ 1 := by
      cases hh : hit with
      | nil => simp
      | cons a tl =>
        cases tl with
        | nil => simp
        | cons b tl2 =>
          have ha_f : a ∈ hit := by rw [hh]; exact List.mem_cons_self ..
          have hb_f : b ∈ hit := by rw [hh]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          have hpa : p.InDom (z a) := (p.inDomBool_true_iff _).mp (List.mem_filter.mp ha_f).2
          have hpb : p.InDom (z b) := (p.inDomBool_true_iff _).mp (List.mem_filter.mp hb_f).2; have hnd_hit : hit.Nodup := List.Pairwise.filter _ hnd
          rw [hh] at hnd_hit
          have hne : a ≠ b := fun heq => (List.nodup_cons.mp hnd_hit).1 (heq ▸ List.mem_cons_self ..)
          by_cases hab : a < b
          · exact False.elim (hsep a (List.mem_filter.mp ha_f).1 b (List.mem_filter.mp hb_f).1 hab p (List.mem_cons_self ..) ⟨hpa, hpb⟩)
          · exact False.elim (hsep b (List.mem_filter.mp hb_f).1 a (List.mem_filter.mp ha_f).1 (by omega) p (List.mem_cons_self ..) ⟨hpb, hpa⟩)
    have hkept_cov : ∀ m ∈ kept, ∃ pc ∈ rest, pc.InDom (z m) := by
      intro m hm; rcases List.mem_filter.mp hm with ⟨hm_in, hnotp⟩; rcases hcov m hm_in with ⟨pc, hpc_mem, hpc_dom⟩
      rcases List.mem_cons.mp hpc_mem with rfl | hrest
      · have hbt := (pc.inDomBool_true_iff (z m)).mpr hpc_dom; rw [hbt] at hnotp; cases hnotp
      · exact ⟨pc, hrest, hpc_dom⟩
    have hkept_le := ih kept (List.Pairwise.filter _ hnd) hkept_cov
      (fun a ha b hb hab pc hpc => hsep a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hab pc (List.mem_cons_of_mem _ hpc))
    simp only [List.length_cons]; omega
private theorem dyad_mid_band (r : Nat) (x : Dyad)
    (hlo : Dyad.Lt (Dyad.ofNat (2 * r + 2)) x) (hhi : Dyad.Lt x (Dyad.ofNat (2 * r + 3))) :
    Dyad.Lt (Dyad.ofNat (2 * r + 2)) (Dyad.half (Dyad.add x (Dyad.ofNat (2 * r + 3)))) ∧
    Dyad.Lt (Dyad.half (Dyad.add x (Dyad.ofNat (2 * r + 3)))) (Dyad.ofNat (2 * r + 3)) := by
  refine ⟨?_, ?_⟩
  · unfold Dyad.Lt Dyad.ofNat at hlo; unfold Dyad.Lt Dyad.half Dyad.add Dyad.ofNat; dsimp only at hlo ⊢
    rw [Int.pow_succ]; simp only [Int.pow_zero, Int.mul_one] at hlo ⊢
    have h2e : (2 ^ x.exp : Int) * 2 = 2 ^ x.exp + 2 ^ x.exp := by omega
    rw [h2e, Int.mul_add]; have hp : (0 : Int) < 2 ^ x.exp := Dyad.pow2_pos_int x.exp
    have h23 : ((2 * r + 3 : Nat) : Int) = ((2 * r + 2 : Nat) : Int) + 1 := by omega
    rw [h23, Int.add_mul, Int.one_mul]; omega
  · unfold Dyad.Lt Dyad.ofNat at hhi; unfold Dyad.Lt Dyad.half Dyad.add Dyad.ofNat; dsimp only at hhi ⊢
    rw [Int.pow_succ]; simp only [Int.pow_zero, Int.mul_one] at hhi ⊢
    have h2e : (2 ^ x.exp : Int) * 2 = 2 ^ x.exp + 2 ^ x.exp := by omega
    rw [h2e, Int.mul_add]; omega
private theorem dyad_lt_addOne (x : Dyad) : Dyad.Lt x (Dyad.addOne x) := by
  unfold Dyad.Lt Dyad.addOne; dsimp only; have hp := Dyad.pow2_pos_int x.exp; rw [Int.add_mul]; have := Int.mul_pos hp hp; omega
private theorem dyad_addOne2_ofNat (n : Nat) : Dyad.Eqv (Dyad.addOne (Dyad.addOne (Dyad.ofNat n))) (Dyad.ofNat (n + 2)) := by
  unfold Dyad.Eqv Dyad.addOne Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; omega

/-- **THEOREM 2 (`theorem_bf_unconstrained_grammar_allows_exp_width` — Sharp `[证伪]` Result)**:
    Replacing `.genX` with `.bfBridge .id` makes the unconstrained 5-operator grammar
    `{ .id, .genx, .lift, .bfBridge, .cat }` Thompson-`F`-complete: for EVERY `k : Nat`,
    `bfGrammarCascadingDAG k` has `6 * k + 13` gates, ZERO `.genX` / `.nbBridge` gates,
    and a SINGLE query `[(bfCascRoot k, Dyad.one)]` (`Q = 1` at `x = 1`!) forces
    **`2 ^ k ≤ (res.cache (bfCascComb k k)).length ≤ maxWidth res.cache dag.length`**! -/
theorem theorem_bf_unconstrained_grammar_allows_exp_width (k C0 : Nat) :
    let dag := bfGrammarCascadingDAG k; let res := runDAGQueries dag C0 emptyCache [(bfCascRoot k, Dyad.one)]
    DAGWF dag ∧
    InBFMonotoneSyntax dag ∧
    dag.length = 6 * k + 13 ∧
    OutputsSound dag [(bfCascRoot k, Dyad.one)] res.outputs ∧
    2 ^ k ≤ (res.cache (bfCascComb k k)).length ∧
    2 ^ k ≤ maxWidth res.cache dag.length := by
  dsimp only; have hwf_syn := bfGrammarCascadingDAG_wf_and_syntax k; have hwf := hwf_syn.1; have hlen := bfGrammarCascadingDAG_length k
  have hroot_lt : bfCascRoot k < (bfGrammarCascadingDAG k).length := by rw [hlen]; unfold bfCascRoot; omega
  have hq : QueriesValid (bfGrammarCascadingDAG k).length [(bfCascRoot k, Dyad.one)] := ⟨hroot_lt, by unfold Dyad.Lt Dyad.zero Dyad.one; decide, trivial⟩
  have hsp := runDAGQueries_spec hwf C0 [(bfCascRoot k, Dyad.one)] emptyCache hq (cacheSound_empty _) cacheNoDup_empty
  have hcomb_spec := bfCasc_eval_comb k k (Nat.le_refl k); rcases bfCasc_eval_small k with ⟨_, _, _, _, h6, hstart_eqv⟩
  have hstep_sem : evalDAG (bfGrammarCascadingDAG k) (bfCascStep k) =
      DyadHomeo.comp (evalDAG (bfGrammarCascadingDAG k) (bfCascComb k k)) (DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx) := by
    have he := evalDAG_eq_of_getD hwf (by rw [hlen]; unfold bfCascStep; omega) (bfCasc_getD_step k)
    dsimp only [evalGateStep] at he; rw [he, h6]
  let stepF := evalDAG (bfGrammarCascadingDAG k) (bfCascStep k)
  let z : Nat → Dyad := fun m => (DyadHomeo.iter stepF m).fwd ⟨5, 1⟩
  have hz_band : ∀ m, m ≤ 2 ^ k → Dyad.Lt (Dyad.ofNat (2 * m + 2)) (z m) ∧ Dyad.Lt (z m) (Dyad.ofNat (2 * m + 3)) := by
    intro m
    induction m with
    | zero =>
      intro _; dsimp only [z, DyadHomeo.iter, DyadHomeo.id]
      exact ⟨by unfold Dyad.Lt Dyad.ofNat; decide, by unfold Dyad.Lt Dyad.ofNat; decide⟩
    | succ r ihr =>
      intro hrk; rcases ihr (by omega) with ⟨hlo, hhi⟩
      have hcm := hcomb_spec.2.2.2.2 r (by omega) (z r) hlo hhi
      have hmid := dyad_mid_band r (z r) hlo hhi
      have hmid_gt1 : Dyad.Lt Dyad.one ((evalDAG (bfGrammarCascadingDAG k) (bfCascComb k k)).fwd (z r)) :=
        Dyad.lt_trans (Dyad.ofNat_lt_iff (m := 1) (n := 2 * r + 2) |>.mpr (by omega))
          ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hcm)).mp hmid.1)
      have hstep_eq : Dyad.Eqv (z (r + 1)) (Dyad.addOne (Dyad.addOne (Dyad.half (Dyad.add (z r) (Dyad.ofNat (2 * r + 3)))))) := by
        change Dyad.Eqv (stepF.fwd (z r)) _; dsimp only [stepF]; rw [hstep_sem]; dsimp only [DyadHomeo.comp]
        have ha1 : Dyad.Lt Dyad.one (Dyad.addOne ((evalDAG (bfGrammarCascadingDAG k) (bfCascComb k k)).fwd (z r))) := Dyad.lt_trans hmid_gt1 (dyad_lt_addOne _)
        exact Dyad.eqv_trans (Dyad.eqv_trans (DyadHomeo.genx.congr (DyadHomeo.genx_of_gt_one hmid_gt1)) (DyadHomeo.genx_of_gt_one ha1))
          (Dyad.addOne_congr (Dyad.addOne_congr hcm))
      refine ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hstep_eq)).mp ((Dyad.lt_congr (dyad_addOne2_ofNat (2 * r + 2)) (Dyad.eqv_refl _)).mp
                  (Dyad.addOne_lt_addOne.mpr (Dyad.addOne_lt_addOne.mpr hmid.1))),
              (Dyad.lt_congr (Dyad.eqv_symm hstep_eq) (Dyad.eqv_refl _)).mp
                ((Dyad.lt_congr (Dyad.eqv_refl _) (dyad_addOne2_ofNat (2 * r + 3))).mp (Dyad.addOne_lt_addOne.mpr (Dyad.addOne_lt_addOne.mpr hmid.2)))⟩
  have hcomb_sep : ∀ a b, a < b → b < 2 ^ k → ∀ p0 : MergedBitPiece, p0.Sound (evalDAG (bfGrammarCascadingDAG k) (bfCascComb k k)) →
        ¬ (p0.InDom (z a) ∧ p0.InDom (z b)) := by
    intro a b hab hbk p0 hps ⟨hda, hdb⟩
    have hza := hz_band a (by omega); have hzb := hz_band b (by omega)
    have h34 : Dyad.Lt (Dyad.ofNat (2 * a + 3)) (Dyad.ofNat (2 * a + 4)) := Dyad.ofNat_lt_iff.mpr (by omega)
    have h4zb : Dyad.Lt (Dyad.ofNat (2 * a + 4)) (z b) := Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (by omega)) hzb.1
    have hd_in : ∀ y, Dyad.Lt (z a) y → Dyad.Lt y (z b) → p0.InDom y := fun y h1' h2' => by
      refine ⟨Dyad.lt_trans hda.1 h1', ?_⟩
      cases hhi : p0.hi with | none => trivial | some u => exact Dyad.le_trans (Dyad.le_of_lt h2') (by have := hdb.2; rw [hhi] at this; exact this)
    have hd3 := hd_in (Dyad.ofNat (2 * a + 3)) hza.2 (Dyad.lt_trans h34 h4zb); have hd4 := hd_in (Dyad.ofNat (2 * a + 4)) (Dyad.lt_trans hza.2 h34) h4zb
    have hlt0 : p0.slope < 0 := by
      let d1 := Dyad.sub (Dyad.ofNat (2 * a + 3)) (z a)
      have hd1_pos : Dyad.Lt Dyad.zero d1 := by
        have h := hza.2; unfold Dyad.Lt Dyad.ofNat at h; unfold Dyad.Lt Dyad.zero d1 Dyad.sub Dyad.ofNat; dsimp only at h ⊢; simp at h ⊢; omega
      have hsub_eq : Dyad.Eqv (Dyad.sub (p0.apply (Dyad.ofNat (2 * a + 3))) (p0.apply (z a))) (Dyad.half d1) := by
        refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_trans (Dyad.eqv_symm (hps _ hd3)) (hcomb_spec.2.2.1 a (by omega)))
          (Dyad.eqv_trans (Dyad.eqv_symm (hps (z a) hda)) (hcomb_spec.2.2.2.2 a (by omega) (z a) hza.1 hza.2))) ?_
        dsimp only [d1]; unfold Dyad.Eqv Dyad.sub Dyad.half Dyad.add Dyad.ofNat; dsimp only
        rw [Int.pow_succ]; simp only [Nat.zero_add, Nat.add_zero, Int.pow_zero, Int.mul_one]
        have h2e : (2 ^ (z a).exp : Int) * 2 = 2 ^ (z a).exp + 2 ^ (z a).exp := by omega
        rw [h2e]; simp only [Int.mul_add, Int.add_mul, Int.sub_mul]; omega
      have hlt_d1 : Dyad.Lt (Dyad.half d1) d1 := by
        unfold Dyad.Lt Dyad.zero at hd1_pos; unfold Dyad.Lt Dyad.half; dsimp only at hd1_pos ⊢
        rw [Int.pow_succ]; have hp := Dyad.pow2_pos_int d1.exp
        have hpos : (0 : Int) < d1.num * (2 ^ d1.exp : Int) := Int.mul_pos (by omega) hp
        have h2e : (2 ^ d1.exp : Int) * 2 = 2 ^ d1.exp + 2 ^ d1.exp := by omega
        rw [h2e, Int.mul_add]; omega
      exact Dyad.scale2_slope_lt_zero hd1_pos hlt_d1 (Dyad.eqv_trans (Dyad.eqv_symm (p0.apply_sub_eqv _ _)) hsub_eq)
    have hgt0 : 0 < p0.slope := by
      let d2 := Dyad.sub (Dyad.ofNat (2 * a + 4)) (Dyad.ofNat (2 * a + 3))
      have hd2_one : Dyad.Eqv d2 Dyad.one := by unfold Dyad.Eqv d2 Dyad.sub Dyad.ofNat Dyad.one; dsimp only; simp; omega
      have hd2_pos : Dyad.Lt Dyad.zero d2 := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hd2_one)).mp (by unfold Dyad.Lt Dyad.zero Dyad.one; decide)
      have hf4 : Dyad.Eqv (p0.apply (Dyad.ofNat (2 * a + 4))) (Dyad.add (Dyad.ofNat (2 * a + 4)) Dyad.halfOne) := by
        have h := hcomb_spec.2.2.2.1 (a + 1) (by omega); rw [show 2 * (a + 1) + 2 = 2 * a + 4 by omega] at h
        exact Dyad.eqv_trans (Dyad.eqv_symm (hps _ hd4)) h
      have hsub_eq : Dyad.Eqv (Dyad.sub (p0.apply (Dyad.ofNat (2 * a + 4))) (p0.apply (Dyad.ofNat (2 * a + 3)))) ⟨3, 1⟩ := by
        refine Dyad.eqv_trans (Dyad.sub_congr hf4 (Dyad.eqv_trans (Dyad.eqv_symm (hps _ hd3)) (hcomb_spec.2.2.1 a (by omega)))) ?_
        unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.ofNat Dyad.halfOne; dsimp only; simp; omega
      exact Dyad.scale2_slope_gt_zero hd2_pos ((Dyad.lt_congr (Dyad.eqv_symm hd2_one) (Dyad.eqv_refl _)).mp (by unfold Dyad.Lt Dyad.one; decide))
        (Dyad.eqv_trans (Dyad.eqv_symm (p0.apply_sub_eqv _ _)) hsub_eq)
    omega
  let IterDom (c : DAGCache) (m : Nat) : Prop := ∀ j, j ≤ k → ∀ pc ∈ c (bfCascIter k j),
      ∃ a, a < m ∧ pc.InDom (z a) ∧ ∃ p0 : MergedBitPiece, p0.Sound (evalDAG (bfGrammarCascadingDAG k) (bfCascComb k k)) ∧ ∀ y, pc.InDom y → p0.InDom y
  have hiter_miss : ∀ {c m j t x}, IterDom c m → j ≤ k → m ≤ t → t < 2 ^ k → Dyad.Eqv x (z t) →
      findCoveringPiece (c (bfCascIter k j)) x = none := fun {c m j t x} hdom hj hmt htk hxz =>
    (findCoveringPiece_none_iff).mpr fun pc hmem hdx => by
      rcases hdom j hj pc hmem with ⟨a, ham, hda, p0, hs, himp⟩
      exact hcomb_sep a t (by omega) htk p0 hs ⟨himp _ hda, himp _ ((pc.inDom_congr hxz).mp hdx)⟩
  have hiter_covers : ∀ j, j ≤ k → ∀ (fuel : Nat) (c : DAGCache) (m : Nat) (x : Dyad), bfCascIter k j < fuel → m + 2 ^ j ≤ 2 ^ k → Dyad.Eqv x (z m) →
        CacheSound (bfGrammarCascadingDAG k) c → CacheNoDup c → IterDom c m →
        let r := evalGate (bfGrammarCascadingDAG k) C0 fuel c (bfCascIter k j) x
        (∀ i, i < 2 ^ j → ∃ pc ∈ r.cache (bfCascComb k k), pc.InDom (z (m + i))) ∧
        Dyad.Eqv r.out (z (m + 2 ^ j)) ∧ IterDom r.cache (m + 2 ^ j) ∧
        (∃ p0 : MergedBitPiece, p0.Sound (evalDAG (bfGrammarCascadingDAG k) (bfCascComb k k)) ∧ ∀ y, r.piece.InDom y → p0.InDom y) := by
    intro j
    induction j with
    | zero =>
      intro _ fuel c m x hf hm hxz hcs hnd hdom
      have hstep_lt : bfCascStep k < (bfGrammarCascadingDAG k).length := by rw [hlen]; unfold bfCascStep; omega
      have hcomb_lt : bfCascComb k k < (bfGrammarCascadingDAG k).length := by rw [hlen]; cases k <;> simp [bfCascComb] <;> omega
      have hx_pos : Dyad.Lt Dyad.zero x := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hxz)).mp
          (Dyad.lt_trans (Dyad.ofNat_lt_iff (m := 0) (n := 2 * m + 2) |>.mpr (by omega)) (hz_band m (by omega)).1)
      have hsp0 := evalGate_spec hwf C0 fuel c (bfCascStep k) x hstep_lt hf hx_pos hcs hnd
      have hout_z : Dyad.Eqv (evalGate (bfGrammarCascadingDAG k) C0 fuel c (bfCascStep k) x).out (z (m + 1)) := Dyad.eqv_trans hsp0.2.2.1 (stepF.congr hxz)
      cases fuel with
      | zero => exact False.elim (by omega)
      | succ f =>
        have hfind := hiter_miss hdom (Nat.zero_le k) (Nat.le_refl m) (by omega) hxz
        have hg_step := bfCasc_getD_step k
        have hck_lt_step : bfCascComb k k < bfCascStep k := by unfold bfCascStep; cases k <;> simp [bfCascComb] <;> omega
        have hsp1 := evalGate_spec hwf C0 f c (bfCascComb k k) x hcomb_lt (by dsimp only [bfCascIter] at hf; omega) hx_pos hcs hnd
        have hpres1 : ∀ u, bfCascStep k ≤ u → (evalGate (bfGrammarCascadingDAG k) C0 f c (bfCascComb k k) x).cache u = c u :=
          fun u hu => evalGate_preserves_gt hwf C0 f c (bfCascComb k k) u x hcomb_lt (by dsimp only [bfCascIter] at hf; omega) (by omega)
        have hr1_out_pos : Dyad.Lt Dyad.zero (evalGate (bfGrammarCascadingDAG k) C0 f c (bfCascComb k k) x).out :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos_direct hwf hcomb_lt hx_pos)
        have hsp2 := evalGate_spec hwf C0 f (evalGate (bfGrammarCascadingDAG k) C0 f c (bfCascComb k k) x).cache 6
          (evalGate (bfGrammarCascadingDAG k) C0 f c (bfCascComb k k) x).out (by rw [hlen]; omega)
          (by dsimp only [bfCascIter, bfCascStep] at hf; omega) hr1_out_pos hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1
        have hpres2 : ∀ u, bfCascStep k ≤ u → (evalGate (bfGrammarCascadingDAG k) C0 f (evalGate (bfGrammarCascadingDAG k) C0 f c (bfCascComb k k) x).cache 6
              (evalGate (bfGrammarCascadingDAG k) C0 f c (bfCascComb k k) x).out).cache u = c u := fun u hu => by
          rw [evalGate_preserves_gt hwf C0 f _ 6 u _ (by rw [hlen]; omega) (by dsimp only [bfCascIter, bfCascStep] at hf; omega) (by unfold bfCascStep at hu; omega), hpres1 u hu]
        have hr1_in_r1 : (evalGate (bfGrammarCascadingDAG k) C0 f c (bfCascComb k k) x).piece ∈
            (evalGate (bfGrammarCascadingDAG k) C0 f c (bfCascComb k k) x).cache (bfCascComb k k) := by
          cases hf_eq : f with
          | zero => dsimp only [bfCascIter] at hf; omega
          | succ f' =>
            unfold evalGate; dsimp only
            cases hfnd : findCoveringPiece (c (bfCascComb k k)) x with
            | some pc => exact (findCoveringPiece_spec hfnd).1
            | none =>
              dsimp only
              cases (bfGrammarCascadingDAG k).getD (bfCascComb k k) .id with
              | id | genx | genX | nbBridge _ | cat _ _ => unfold insertAt; simp
              | lift _ | bfBridge _ => cases Dyad.leb x Dyad.one <;> (unfold insertAt; simp)
        unfold evalGate; dsimp only [bfCascIter] at hfind ⊢; rw [hfind, hg_step]; dsimp only
        generalize hr1e : evalGate (bfGrammarCascadingDAG k) C0 f c (bfCascComb k k) x = r1 at hsp1 hr1_in_r1 hsp2 hpres2 ⊢
        generalize hr2e : evalGate (bfGrammarCascadingDAG k) C0 f r1.cache 6 r1.out = r2 at hsp2 hpres2 ⊢
        have hdom_comp : ∀ y, (MergedBitPiece.comp r1.piece r2.piece).InDom y → r1.piece.InDom y :=
          fun y hy => ((MergedBitPiece.comp_inDom_iff r1.piece r2.piece y).mp hy).1
        refine ⟨fun i hi => ?_, ?_, ?_, ⟨r1.piece, hsp1.1, hdom_comp⟩⟩
        · have hi0 : i = 0 := by omega
          subst hi0; rw [Nat.add_zero]
          refine ⟨r1.piece, ?_, (r1.piece.inDom_congr hxz).mp hsp1.2.1⟩
          unfold insertAt; rw [if_neg (by omega : bfCascComb k k ≠ bfCascStep k)]
          exact hsp2.2.2.2.2.2.1 (bfCascComb k k) r1.piece hr1_in_r1
        · unfold evalGate at hout_z; dsimp only [bfCascIter] at hout_z; rw [hfind, hg_step] at hout_z; dsimp only at hout_z; rw [hr1e, hr2e] at hout_z; exact hout_z
        · intro j' hj' pc hpc; unfold insertAt at hpc
          by_cases hjeq : bfCascIter k j' = bfCascStep k
          · rw [if_pos hjeq] at hpc
            rcases List.mem_cons.mp hpc with rfl | htail
            · have hpc_dom : (MergedBitPiece.comp r1.piece r2.piece).InDom x := by
                have h := hsp0.2.1; unfold evalGate at h; rw [hfind, hg_step] at h; dsimp only at h; rw [hr1e, hr2e] at h; exact h
              exact ⟨m, by omega, ((MergedBitPiece.comp r1.piece r2.piece).inDom_congr hxz).mp hpc_dom, r1.piece, hsp1.1, hdom_comp⟩
            · rw [hpres2 (bfCascIter k j') (by cases j' <;> simp [bfCascIter] <;> omega)] at htail
              rcases hdom j' hj' pc htail with ⟨a, ham, hda, p0, hs, hi⟩; exact ⟨a, by omega, hda, p0, hs, hi⟩
          · rw [if_neg hjeq, hpres2 (bfCascIter k j') (by cases j' <;> simp [bfCascIter] <;> omega)] at hpc
            rcases hdom j' hj' pc hpc with ⟨a, ham, hda, p0, hs, hi⟩; exact ⟨a, by omega, hda, p0, hs, hi⟩
    | succ r ihr =>
      intro hrk fuel c m x hf hm hxz hcs hnd hdom
      have hr_lt : bfCascIter k (r + 1) < (bfGrammarCascadingDAG k).length := by rw [hlen]; dsimp only [bfCascIter, bfCascStep]; omega
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      cases fuel with
      | zero => exact False.elim (by omega)
      | succ f =>
        have hfind := hiter_miss hdom hrk (Nat.le_refl m) (by rw [hpow] at hm; have := Nat.one_le_pow r 2 (by decide); omega) hxz
        have hg_it := bfCasc_getD_iterSucc k r (by omega)
        have hf_sub : bfCascIter k r < f := by cases r <;> simp [bfCascIter, bfCascStep] at hf ⊢ <;> omega
        have hx_pos : Dyad.Lt Dyad.zero x := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hxz)).mp
            (Dyad.lt_trans (Dyad.ofNat_lt_iff (m := 0) (n := 2 * m + 2) |>.mpr (by omega)) (hz_band m (by rw [hpow] at hm; have := Nat.one_le_pow r 2 (by decide); omega)).1)
        have hit_lt : bfCascIter k r < (bfGrammarCascadingDAG k).length := by rw [hlen]; cases r <;> simp [bfCascIter, bfCascStep] <;> omega
        have hsp1 := evalGate_spec hwf C0 f c (bfCascIter k r) x hit_lt hf_sub hx_pos hcs hnd
        have hc1 := ihr (by omega) f c m x hf_sub (by rw [hpow] at hm; have := Nat.one_le_pow r 2 (by decide); omega) hxz hcs hnd hdom
        unfold evalGate; rw [hfind, hg_it]; dsimp only
        generalize hr1e : evalGate (bfGrammarCascadingDAG k) C0 f c (bfCascIter k r) x = r1 at hsp1 hc1 ⊢
        rcases hc1 with ⟨hcov1, hout1, hdom1, ⟨p0, hp0s, hp0i⟩⟩
        have hy1_pos : Dyad.Lt Dyad.zero r1.out := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos_direct hwf hit_lt hx_pos)
        have hsp2 := evalGate_spec hwf C0 f r1.cache (bfCascIter k r) r1.out hit_lt hf_sub hy1_pos hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1
        have hc2 := ihr (by omega) f r1.cache (m + 2 ^ r) r1.out hf_sub (by rw [hpow] at hm; omega) hout1 hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1 hdom1
        generalize hr2e : evalGate (bfGrammarCascadingDAG k) C0 f r1.cache (bfCascIter k r) r1.out = r2 at hsp2 hc2 ⊢
        rcases hc2 with ⟨hcov2, hout2, hdom2, _⟩
        have hdom_comp : ∀ y, (MergedBitPiece.comp r1.piece r2.piece).InDom y → p0.InDom y :=
          fun y hy => hp0i y ((MergedBitPiece.comp_inDom_iff r1.piece r2.piece y).mp hy).1
        have hcomp_dom_x : (MergedBitPiece.comp r1.piece r2.piece).InDom x := by
          have := (evalGate_spec hwf C0 (f + 1) c (bfCascIter k (r + 1)) x hr_lt hf hx_pos hcs hnd).2.1
          unfold evalGate at this; rw [hfind, hg_it] at this; dsimp only at this; rw [hr1e, hr2e] at this; exact this
        have hcomp_out : Dyad.Eqv ((MergedBitPiece.comp r1.piece r2.piece).apply x) (z (m + 2 ^ (r + 1))) := by
          have ha := MergedBitPiece.comp_apply_eqv r1.piece r2.piece x; have hb := Dyad.eqv_symm (Dyad.eqv_trans hsp1.2.2.1 (hsp1.1 x hsp1.2.1))
          have hc := Dyad.eqv_symm (Dyad.eqv_trans hsp2.2.2.1 (hsp2.1 r1.out hsp2.2.1))
          have hadd2 : m + 2 ^ r + 2 ^ r = m + 2 ^ (r + 1) := by rw [hpow, Nat.add_assoc]
          rw [hadd2] at hout2
          exact Dyad.eqv_trans ha (Dyad.eqv_trans (r2.piece.apply_congr hb) (Dyad.eqv_trans hc hout2))
        refine ⟨fun i hi => ?_, hcomp_out, ?_, ⟨p0, hp0s, hdom_comp⟩⟩
        · unfold insertAt; rw [if_neg (by unfold bfCascIter bfCascStep; cases k <;> simp [bfCascComb] <;> omega : bfCascComb k k ≠ bfCascIter k (r + 1))]
          by_cases hilt : i < 2 ^ r
          · rcases hcov1 i hilt with ⟨pc, hpc, hd⟩; exact ⟨pc, hsp2.2.2.2.2.2.1 _ _ hpc, hd⟩
          · rcases hcov2 (i - 2 ^ r) (by rw [hpow] at hi; omega) with ⟨pc, hpc, hd⟩
            rw [show m + 2 ^ r + (i - 2 ^ r) = m + i by omega] at hd; exact ⟨pc, hpc, hd⟩
        · intro j' hj' pc hpc; unfold insertAt at hpc
          have hadd2 : m + 2 ^ r + 2 ^ r = m + 2 ^ (r + 1) := by rw [hpow, Nat.add_assoc]
          by_cases hjeq : bfCascIter k j' = bfCascIter k (r + 1)
          · rw [if_pos hjeq] at hpc
            rcases List.mem_cons.mp hpc with rfl | htail
            · exact ⟨m, by rw [hpow]; have := Nat.one_le_pow r 2 (by decide); omega,
                     ((MergedBitPiece.comp r1.piece r2.piece).inDom_congr hxz).mp hcomp_dom_x, p0, hp0s, hdom_comp⟩
            · have hm2 := hdom2 j' hj' pc htail; rwa [hadd2] at hm2
          · rw [if_neg hjeq] at hpc
            have hm2 := hdom2 j' hj' pc hpc; rwa [hadd2] at hm2
  -- Assemble single query `[(bfCascRoot k, Dyad.one)]`: `bfCascStart = 10 < bfCascIter k j` gives 1-line `hdom0`!
  have hroot_cov : ∀ m, m < 2 ^ k → ∃ pc ∈ (runDAGQueries (bfGrammarCascadingDAG k) C0 emptyCache [(bfCascRoot k, Dyad.one)]).cache (bfCascComb k k),
        pc.InDom (z m) := by
    unfold runDAGQueries runDAGQueries; dsimp only; unfold evalGate; dsimp only [emptyCache, findCoveringPiece]; rw [bfCasc_getD_root k]; dsimp only
    have hspS := evalGate_spec hwf C0 (bfCascRoot k) emptyCache bfCascStart Dyad.one
      (by rw [hlen]; unfold bfCascStart; omega) (by unfold bfCascRoot bfCascStart; omega)
      (by unfold Dyad.Lt Dyad.zero Dyad.one; decide) (cacheSound_empty _) cacheNoDup_empty
    have hdom0 : IterDom (evalGate (bfGrammarCascadingDAG k) C0 (bfCascRoot k) emptyCache bfCascStart Dyad.one).cache 0 :=
      fun j _ pc hpc => by
        rw [evalGate_preserves_gt hwf C0 (bfCascRoot k) emptyCache bfCascStart (bfCascIter k j) Dyad.one
          (by rw [hlen]; unfold bfCascStart; omega) (by unfold bfCascRoot bfCascStart; omega)
          (by unfold bfCascStart; cases j <;> simp [bfCascIter, bfCascStep] <;> omega)] at hpc
        cases hpc
    have hc := hiter_covers k (Nat.le_refl k) (bfCascRoot k)
      (evalGate (bfGrammarCascadingDAG k) C0 (bfCascRoot k) emptyCache bfCascStart Dyad.one).cache 0
      (evalGate (bfGrammarCascadingDAG k) C0 (bfCascRoot k) emptyCache bfCascStart Dyad.one).out
      (by unfold bfCascRoot; cases k <;> simp [bfCascIter, bfCascStep] <;> omega) (by omega)
      (Dyad.eqv_trans hspS.2.2.1 hstart_eqv) hspS.2.2.2.1 hspS.2.2.2.2.2.2.1 hdom0
    intro m hm; unfold insertAt; rw [if_neg (by unfold bfCascRoot; cases k <;> simp [bfCascComb] <;> omega : bfCascComb k k ≠ bfCascRoot k)]
    have h := hc.1 m hm; rwa [Nat.zero_add] at h
  have hcomb_lt : bfCascComb k k < (bfGrammarCascadingDAG k).length := by rw [hlen]; cases k <;> simp [bfCascComb] <;> omega
  have hcomb_ge : 2 ^ k ≤ ((runDAGQueries (bfGrammarCascadingDAG k) C0 emptyCache [(bfCascRoot k, Dyad.one)]).cache (bfCascComb k k)).length :=
    table_length_ge_of_separated_points z (2 ^ k) hroot_cov
      (fun a b hab hbk pc hpc => hcomb_sep a b hab hbk pc (hsp.2.1 (bfCascComb k k) hcomb_lt pc hpc))
  exact ⟨hwf, hwf_syn.2, hlen, hsp.1, hcomb_ge, Nat.le_trans hcomb_ge (width_le_maxWidth _ _ _ hcomb_lt)⟩

-- =============================================================================
-- SECTION 3: Exact Polarity & Reversal-Depth (`gateRevDepth`) Width Theorem
--            (`W_online ≤ Q · 2 ^ R · (S · (2 S + 1) + 1)`) & `66C` Degree-`4` /
--            Cubic-Polylog `DetPolyRAM` Plug-In
-- =============================================================================

/-- Decidable monotonicity polarity of a `CompDAG` gate. -/
inductive GatePol where
  | both | exp | cont | mixed
  deriving DecidableEq, Repr

/-- Exact fuel-indexed polarity & reversal-depth analyzer (`gateRevDepth dag v = 0` iff
    gate `v` is purely `ExpMono` or purely `ContMono`). -/
def gatePolRevAux (dag : List DAGGate) : Nat → Nat → GatePol × Nat
  | 0, _ => (.both, 0)
  | fuel + 1, v =>
    match dag.getD v .id with
    | .id => (.both, 0)
    | .genx => (.exp, 0)
    | .genX => (.cont, 0)
    | .lift u => gatePolRevAux dag fuel u
    | .bfBridge u =>
      let p := gatePolRevAux dag fuel u
      match p.1 with | .both | .cont => (.cont, 0) | .exp | .mixed => (.mixed, p.2 + 1)
    | .nbBridge u => (.mixed, (gatePolRevAux dag fuel u).2 + 1)
    | .cat u w =>
      let pu := gatePolRevAux dag fuel u; let pw := gatePolRevAux dag fuel w
      match pu.1, pw.1 with
      | .both, .both => (.both, 0)
      | .both, .exp | .exp, .both | .exp, .exp => (.exp, 0)
      | .both, .cont | .cont, .both | .cont, .cont => (.cont, 0)
      | _, _ => (.mixed, Nat.max pu.2 pw.2 + 1)
def gatePol (dag : List DAGGate) (v : Nat) : GatePol := (gatePolRevAux dag (v + 1) v).1
def gateRevDepth (dag : List DAGGate) (v : Nat) : Nat := (gatePolRevAux dag (v + 1) v).2
theorem gatePolRevAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (f1 f2 v : Nat), v < dag.length → v < f1 → v < f2 →
      gatePolRevAux dag f1 v = gatePolRevAux dag f2 v := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ h1 _; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 v hv h1 h2
    cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf v hv; unfold gatePolRevAux
      cases hg : dag.getD v .id with
      | id | genx | genX => rfl
      | lift u | bfBridge u | nbBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih f2' u (Nat.lt_trans hgate hv) (by omega) (by omega)]
      | cat u w =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih f2' u (Nat.lt_trans hgate.1 hv) (by omega) (by omega), ih f2' w (Nat.lt_trans hgate.2 hv) (by omega) (by omega)]
theorem gatePolRev_eq_of_lt_fuel {dag : List DAGGate} (hwf : DAGWF dag) {v fuel : Nat}
    (hv : v < dag.length) (hf : v < fuel) :
    gatePolRevAux dag fuel v = (gatePol dag v, gateRevDepth dag v) := by rw [gatePolRevAux_fuel_irrel hwf fuel (v + 1) v hv hf (Nat.lt_succ_self v)]; rfl
theorem gateRevDepth_zero_imp_mono {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel →
      let p := gatePolRevAux dag fuel v
      (p.1 = .both → IsExpMonoGate dag v ∧ IsContMonoGate dag v) ∧
      (p.1 = .exp → IsExpMonoGate dag v) ∧
      (p.1 = .cont → IsContMonoGate dag v) ∧
      (p.2 = 0 → p.1 ≠ .mixed) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf; have hgate := hwf v hv
    have heqE : IsExpMonoGate dag v ↔ isExpMonoAux dag (f + 1) v = true := by
      unfold IsExpMonoGate; rw [isExpMonoGate_eq_of_lt_fuel hwf hv hf]
    have heqC : IsContMonoGate dag v ↔ isContMonoAux dag (f + 1) v = true := by
      unfold IsContMonoGate; rw [isContMonoGate_eq_of_lt_fuel hwf hv hf]
    unfold gatePolRevAux
    cases hg : dag.getD v .id with
    | id =>
      exact ⟨(fun _ => ⟨heqE.mpr (by unfold isExpMonoAux; rw [hg]), heqC.mpr (by unfold isContMonoAux; rw [hg])⟩),
             (fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h)⟩
    | genx => exact ⟨(fun h => by cases h), (fun _ => heqE.mpr (by unfold isExpMonoAux; rw [hg])), (fun h => by cases h), (fun _ h => by cases h)⟩
    | genX => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => heqC.mpr (by unfold isContMonoAux; rw [hg])), (fun _ h => by cases h)⟩
    | lift u =>
      rw [hg] at hgate; dsimp only at hgate ⊢
      have hu_lt := Nat.lt_trans hgate hv
      rcases ih u hu_lt (by omega) with ⟨hb, he, hc, h0⟩
      have heu : IsExpMonoGate dag u → IsExpMonoGate dag v := fun hu =>
        heqE.mpr (by unfold isExpMonoAux; rw [hg]; dsimp only; rw [isExpMonoGate_eq_of_lt_fuel hwf hu_lt (by omega)]; exact hu)
      have hcu : IsContMonoGate dag u → IsContMonoGate dag v := fun hu =>
        heqC.mpr (by unfold isContMonoAux; rw [hg]; dsimp only; rw [isContMonoGate_eq_of_lt_fuel hwf hu_lt (by omega)]; exact hu)
      exact ⟨fun h => ⟨heu (hb h).1, hcu (hb h).2⟩, fun h => heu (he h), fun h => hcu (hc h), h0⟩
    | bfBridge u =>
      rw [hg] at hgate; dsimp only at hgate ⊢
      have hu_lt := Nat.lt_trans hgate hv
      rcases ih u hu_lt (by omega) with ⟨hb, _, hc, _⟩
      have hcu : IsContMonoGate dag u → IsContMonoGate dag v := fun hu =>
        heqC.mpr (by unfold isContMonoAux; rw [hg]; dsimp only; rw [isContMonoGate_eq_of_lt_fuel hwf hu_lt (by omega)]; exact hu)
      cases hp : (gatePolRevAux dag f u).1 with
      | both => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => hcu (hb hp).2), (fun _ h => by cases h)⟩
      | exp => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by dsimp only at h; omega)⟩
      | cont => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => hcu (hc hp)), (fun _ h => by cases h)⟩
      | mixed => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by dsimp only at h; omega)⟩
    | nbBridge u => exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by dsimp only at h; omega)⟩
    | cat u w =>
      rw [hg] at hgate; dsimp only at hgate ⊢
      have hu_lt := Nat.lt_trans hgate.1 hv; have hw_lt := Nat.lt_trans hgate.2 hv
      rcases ih u hu_lt (by omega) with ⟨hbu, heu, hcu, _⟩
      rcases ih w hw_lt (by omega) with ⟨hbw, hew, hcw, _⟩
      have hcatE : IsExpMonoGate dag u → IsExpMonoGate dag w → IsExpMonoGate dag v := fun hu hw =>
        heqE.mpr (by unfold isExpMonoAux; rw [hg]; dsimp only; rw [isExpMonoGate_eq_of_lt_fuel hwf hu_lt (by omega), isExpMonoGate_eq_of_lt_fuel hwf hw_lt (by omega), hu, hw]; rfl)
      have hcatC : IsContMonoGate dag u → IsContMonoGate dag w → IsContMonoGate dag v := fun hu hw =>
        heqC.mpr (by unfold isContMonoAux; rw [hg]; dsimp only; rw [isContMonoGate_eq_of_lt_fuel hwf hu_lt (by omega), isContMonoGate_eq_of_lt_fuel hwf hw_lt (by omega), hu, hw]; rfl)
      cases hpu : (gatePolRevAux dag f u).1 <;> cases hpw : (gatePolRevAux dag f w).1 <;> dsimp only
      · exact ⟨(fun _ => ⟨hcatE (hbu hpu).1 (hbw hpw).1, hcatC (hbu hpu).2 (hbw hpw).2⟩), (fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun _ => hcatE (hbu hpu).1 (hew hpw)), (fun h => by cases h), (fun _ h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => hcatC (hbu hpu).2 (hcw hpw)), (fun _ h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by omega)⟩
      · exact ⟨(fun h => by cases h), (fun _ => hcatE (heu hpu) (hbw hpw).1), (fun h => by cases h), (fun _ h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun _ => hcatE (heu hpu) (hew hpw)), (fun h => by cases h), (fun _ h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by omega)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by omega)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => hcatC (hcu hpu) (hbw hpw).2), (fun _ h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by omega)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun _ => hcatC (hcu hpu) (hcw hpw)), (fun _ h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by omega)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by omega)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by omega)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by omega)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h _ => by omega)⟩
theorem gateRevDepth_zero_mono {dag : List DAGGate} (hwf : DAGWF dag) {v : Nat}
    (hv : v < dag.length) (h0 : gateRevDepth dag v = 0) :
    IsExpMonoGate dag v ∨ IsContMonoGate dag v := by
  have h := gateRevDepth_zero_imp_mono hwf (v + 1) v hv (Nat.lt_succ_self v); dsimp only at h
  cases hp : (gatePolRevAux dag (v + 1) v).1 with
  | both => exact Or.inl (h.1 hp).1
  | exp => exact Or.inl (h.2.1 hp)
  | cont => exact Or.inr (h.2.2.1 hp)
  | mixed => exact False.elim (h.2.2.2 h0 hp)

/-- **THEOREM 3A (`evalGate_revDepth_width_delta_bound` — Exact Single-Query Reversal-Depth Width Delta)**:
    For ANY `DAGWF` `CompDAG` `dag` of size `S` and ANY query to gate `r < S` of reversal depth `R := gateRevDepth dag r`,
    EVERY gate `v < S` gains at most `2 ^ R * (S * (2 * S + 1) + 1)` new cache pieces! -/
theorem evalGate_revDepth_width_delta_bound {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (r v : Nat) (x : Dyad), r < dag.length → r < fuel → v < dag.length → Dyad.Lt Dyad.zero x →
      CacheSound dag c → CacheNoDup c → CacheMonoPieceInv dag c →
      ((evalGate dag C0 fuel c r x).cache v).length - (c v).length ≤
        2 ^ (gateRevDepth dag r) * (dag.length * (2 * dag.length + 1) + 1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c r v x hr hf hv hx hcs hnd hinv; let M := dag.length * (2 * dag.length + 1) + 1
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hpow_pos : ∀ k, 1 ≤ 2 ^ k := fun k => Nat.one_le_pow k 2 (by decide)
    cases hrev : gateRevDepth dag r with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul]
      have hfuel_eq : evalGate dag C0 (f + 1) c r x = evalGate dag C0 (r + 1) c r x := by
        suffices hfi : ∀ (f1 f2 : Nat) (cc : DAGCache) (g : Nat) (xx : Dyad),
            g < dag.length → g < f1 → g < f2 → evalGate dag C0 f1 cc g xx = evalGate dag C0 f2 cc g xx from
          hfi (f + 1) (r + 1) c r x hr hf (Nat.lt_succ_self r)
        intro f1
        induction f1 with
        | zero => intro _ _ _ _ _ h1 _; exact False.elim (by omega)
        | succ a iha =>
          intro f2 cc g xx hg ha hb
          cases f2 with
          | zero => exact False.elim (by omega)
          | succ b =>
            have hgt := hwf g hg; unfold evalGate; dsimp only
            cases findCoveringPiece (cc g) xx with
            | some _ => rfl
            | none =>
              dsimp only
              cases hdg : dag.getD g .id with
              | id | genx | genX => rfl
              | lift u | bfBridge u =>
                rw [hdg] at hgt; dsimp only at hgt ⊢
                cases Dyad.leb xx Dyad.one with
                | true => rfl
                | false => simp only [Bool.false_eq_true, ite_false]; rw [iha b cc u _ (Nat.lt_trans hgt hg) (by omega) (by omega)]
              | nbBridge u => rw [hdg] at hgt; dsimp only at hgt ⊢; rw [iha b cc u _ (Nat.lt_trans hgt hg) (by omega) (by omega)]
              | cat u w =>
                rw [hdg] at hgt; dsimp only at hgt ⊢
                rw [iha b cc u xx (Nat.lt_trans hgt.1 hg) (by omega) (by omega), iha b _ w _ (Nat.lt_trans hgt.2 hg) (by omega) (by omega)]
      rw [hfuel_eq]
      rcases gateRevDepth_zero_mono hwf hr hrev with hre | hrc
      · exact Nat.le_trans (theorem_expMono_single_query_delta hwf C0 hr hx hre hcs hnd hinv v hv) (by omega)
      · have h1 := theorem_contMono_single_query_delta hwf C0 hr hx hrc hcs hnd hinv v hv
        have hS2 : dag.length * (dag.length + 3) ≤ dag.length * (2 * dag.length + 1) + 1 := by
          cases hS : dag.length with
          | zero => simp
          | succ s =>
            have hA : (s + 1) * (2 * s + 3) = 2 * (s * s) + 5 * s + 3 := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_assoc]; omega
            have hB : (s + 1) * (s + 4) = s * s + 5 * s + 4 := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
            have hC : 2 * (s + 1) + 1 = 2 * s + 3 := by omega
            have hD : s + 1 + 3 = s + 4 := by omega
            rw [hC, hD, hA, hB]; omega
        exact Nat.le_trans h1 hS2
    | succ R =>
      have hgate := hwf r hr
      have hrev_eq : (gatePolRevAux dag (f + 1) r).2 = R + 1 := by
        rw [gatePolRev_eq_of_lt_fuel hwf hr hf]; exact hrev
      unfold evalGate; dsimp only
      cases hfind : findCoveringPiece (c r) x with
      | some _ => dsimp only; rw [Nat.sub_self]; exact Nat.zero_le _
      | none =>
        dsimp only
        by_cases hvr : v = r
        · subst hvr
          have h1 : ∀ (c' : DAGCache) (pc : MergedBitPiece), c' v = c v → (insertAt c' v pc v).length - (c v).length ≤ 1 := by
            intro c' pc hce; unfold insertAt; rw [if_pos rfl, List.length_cons, hce]; omega
          have h1M : 1 ≤ 2 ^ (R + 1) * M := Nat.le_trans hM1 (by simpa [Nat.one_mul] using Nat.mul_le_mul_right M (hpow_pos (R + 1)))
          cases hg : dag.getD v .id with
          | id | genx | genX => exact Nat.le_trans (h1 c _ rfl) h1M
          | lift u | bfBridge u =>
            rw [hg] at hgate; dsimp only at hgate ⊢
            cases Dyad.leb x Dyad.one with
            | true => simp only [ite_true]; exact Nat.le_trans (h1 c _ rfl) h1M
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              exact Nat.le_trans (h1 _ _ (evalGate_preserves_gt hwf C0 f c u v _ (Nat.lt_trans hgate hv) (by omega) hgate)) h1M
          | nbBridge u =>
            rw [hg] at hgate; dsimp only at hgate ⊢
            exact Nat.le_trans (h1 _ _ (evalGate_preserves_gt hwf C0 f c u v _ (Nat.lt_trans hgate hv) (by omega) hgate)) h1M
          | cat u w =>
            rw [hg] at hgate; dsimp only at hgate ⊢
            have hp1 := evalGate_preserves_gt hwf C0 f c u v x (Nat.lt_trans hgate.1 hv) (by omega) hgate.1
            have hp2 := evalGate_preserves_gt hwf C0 f (evalGate dag C0 f c u x).cache w v (evalGate dag C0 f c u x).out (Nat.lt_trans hgate.2 hv) (by omega) hgate.2
            exact Nat.le_trans (h1 _ _ (hp2.trans hp1)) h1M
        · have hne : ∀ (c' : DAGCache) (pc : MergedBitPiece), (insertAt c' r pc v).length = (c' v).length := by
            intro c' pc; unfold insertAt; rw [if_neg hvr]
          have hpow_mono : ∀ {a b}, a ≤ b → 2 ^ a ≤ 2 ^ b := by
            intro a b hab; induction hab with | refl => exact Nat.le_refl _ | @step m _ ihm => rw [Nat.pow_succ]; omega
          unfold gatePolRevAux at hrev_eq
          cases hg : dag.getD r .id with
          | id | genx | genX => rw [hg] at hrev_eq; dsimp only at hrev_eq; exact False.elim (by omega)
          | lift u =>
            rw [hg] at hgate hrev_eq; dsimp only at hgate hrev_eq ⊢
            have hu_lt := Nat.lt_trans hgate hr
            have hru : gateRevDepth dag u = R + 1 := by rw [gatePolRev_eq_of_lt_fuel hwf hu_lt (by omega)] at hrev_eq; exact hrev_eq
            cases hleb : Dyad.leb x Dyad.one with
            | true => simp only [ite_true]; rw [hne, Nat.sub_self]; exact Nat.zero_le _
            | false =>
              simp only [Bool.false_eq_true, ite_false]; rw [hne]; have hx1 := Dyad.leb_false_iff.mp hleb
              have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
                unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
              have h1 := ih c u v (Dyad.subOne x) hu_lt (by omega) hv hsub_pos hcs hnd hinv
              rwa [hru] at h1
          | bfBridge u =>
            rw [hg] at hgate hrev_eq; dsimp only at hgate hrev_eq ⊢
            have hu_lt := Nat.lt_trans hgate hr
            rw [gatePolRev_eq_of_lt_fuel hwf hu_lt (by omega)] at hrev_eq; dsimp only at hrev_eq
            have hru : gateRevDepth dag u ≤ R := by
              cases hpu : gatePol dag u <;> (rw [hpu] at hrev_eq; dsimp only at hrev_eq; first | exact False.elim (by omega) | omega)
            cases hleb : Dyad.leb x Dyad.one with
            | true => simp only [ite_true]; rw [hne, Nat.sub_self]; exact Nat.zero_le _
            | false =>
              simp only [Bool.false_eq_true, ite_false]; rw [hne]; have hx1 := Dyad.leb_false_iff.mp hleb
              have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
                unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
              exact Nat.le_trans (ih c u v (Dyad.subOne x) hu_lt (by omega) hv hsub_pos hcs hnd hinv)
                (Nat.mul_le_mul_right M (hpow_mono (by omega)))
          | nbBridge u =>
            rw [hg] at hgate hrev_eq; dsimp only at hgate hrev_eq ⊢
            have hu_lt := Nat.lt_trans hgate hr
            rw [gatePolRev_eq_of_lt_fuel hwf hu_lt (by omega)] at hrev_eq; dsimp only at hrev_eq
            have hru : gateRevDepth dag u = R := by omega
            rw [hne]
            have hy1_pos : Dyad.Lt Dyad.zero ((MergedBitPiece.pieceGenX x).apply x) :=
              (Dyad.lt_congr (Dyad.eqv_refl _) ((MergedBitPiece.pieceGenX_sound x) x (MergedBitPiece.pieceGenX_inDom hx))).mp (genX_pos hx)
            have h1 := ih c u v ((MergedBitPiece.pieceGenX x).apply x) hu_lt (by omega) hv hy1_pos hcs hnd hinv
            rw [hru] at h1; exact Nat.le_trans h1 (Nat.mul_le_mul_right M (hpow_mono (by omega)))
          | cat u w =>
            rw [hg] at hgate hrev_eq; dsimp only at hgate hrev_eq ⊢
            have hu_lt := Nat.lt_trans hgate.1 hr; have hw_lt := Nat.lt_trans hgate.2 hr
            rw [gatePolRev_eq_of_lt_fuel hwf hu_lt (by omega), gatePolRev_eq_of_lt_fuel hwf hw_lt (by omega)] at hrev_eq
            dsimp only at hrev_eq
            have hruw : gateRevDepth dag u ≤ R ∧ gateRevDepth dag w ≤ R := by
              have hmax_le : ∀ a b c : Nat, Nat.max a b + 1 = c + 1 → a ≤ c ∧ b ≤ c := by
                intro a b c h; have heq : Nat.max a b = c := Nat.succ.inj h; rw [← heq]; exact ⟨Nat.le_max_left a b, Nat.le_max_right a b⟩
              cases hpu : gatePol dag u <;> cases hpw : gatePol dag w <;>
                (rw [hpu, hpw] at hrev_eq; dsimp only at hrev_eq; first | exact hmax_le _ _ _ hrev_eq | exact False.elim (by omega))
            rw [hne]
            have hsp1 := evalGate_spec hwf C0 f c u x hu_lt (by omega) hx hcs hnd
            have hminv1 := evalGate_preserves_cacheMonoPieceInv hwf C0 f c u x hu_lt (by omega) hx hcs hnd hinv
            have h1 := ih c u v x hu_lt (by omega) hv hx hcs hnd hinv
            generalize hr1e : evalGate dag C0 f c u x = r1 at hsp1 hminv1 h1 ⊢
            have hy1_pos : Dyad.Lt Dyad.zero r1.out := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos_direct hwf hu_lt hx)
            have h2 := ih r1.cache w v r1.out hw_lt (by omega) hv hy1_pos hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1 hminv1.1
            have hmono1 : (c v).length ≤ (r1.cache v).length := hsp1.2.2.2.2.1 v; have h1' := Nat.le_trans h1 (Nat.mul_le_mul_right M (hpow_mono hruw.1))
            have h2' := Nat.le_trans h2 (Nat.mul_le_mul_right M (hpow_mono hruw.2))
            have hadd_pow : 2 ^ R * M + 2 ^ R * M = 2 ^ (R + 1) * M := by rw [Nat.pow_succ, ← Nat.add_mul]; congr 1; omega
            dsimp only [M] at h1' h2' hadd_pow; omega

/-- **THEOREM 3B (`runDAGQueries_revDepth_width_bound` — Multi-Query Bounded-Reversal Width Theorem)**: -/
theorem runDAGQueries_revDepth_width_bound {dag : List DAGGate} (hwf : DAGWF dag) (C0 R : Nat) :
    ∀ (qs : List (Nat × Dyad)) (c : DAGCache), QueriesValid dag.length qs → (∀ q ∈ qs, gateRevDepth dag q.1 ≤ R) →
      CacheSound dag c → CacheNoDup c → CacheMonoPieceInv dag c →
      let res := runDAGQueries dag C0 c qs
      (∀ v, v < dag.length → (res.cache v).length - (c v).length ≤ qs.length * 2 ^ R * (dag.length * (2 * dag.length + 1) + 1)) ∧
      CacheMonoPieceInv dag res.cache := by
  intro qs
  induction qs with
  | nil => intro c _ _ _ _ hinv; exact ⟨fun _ _ => by simp [runDAGQueries], hinv⟩
  | cons q rest ih =>
    rcases q with ⟨r, x⟩; intro c ⟨hr, hx, hrest⟩ hR hcs hnd hinv
    have hpow_mono : ∀ {a b}, a ≤ b → 2 ^ a ≤ 2 ^ b := by
      intro a b hab; induction hab with | refl => exact Nat.le_refl _ | @step m _ ihm => rw [Nat.pow_succ]; omega
    unfold runDAGQueries; dsimp only; have hsp1 := evalGate_spec hwf C0 (r + 1) c r x hr (Nat.lt_succ_self r) hx hcs hnd
    have hminv1 := evalGate_preserves_cacheMonoPieceInv hwf C0 (r + 1) c r x hr (Nat.lt_succ_self r) hx hcs hnd hinv
    have hd1 : ∀ v, v < dag.length → ((evalGate dag C0 (r + 1) c r x).cache v).length - (c v).length ≤ 2 ^ R * (dag.length * (2 * dag.length + 1) + 1) :=
      fun v hv => Nat.le_trans (evalGate_revDepth_width_delta_bound hwf C0 (r + 1) c r v x hr (Nat.lt_succ_self r) hv hx hcs hnd hinv)
        (Nat.mul_le_mul_right _ (hpow_mono (hR (r, x) (List.mem_cons_self ..))))
    generalize hr1e : evalGate dag C0 (r + 1) c r x = r1 at hsp1 hminv1 hd1 ⊢
    have h2 := ih r1.cache hrest (fun q' hq' => hR q' (List.mem_cons_of_mem _ hq')) hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1 hminv1.1
    refine ⟨fun v hv => ?_, h2.2⟩
    have hmono1 := hsp1.2.2.2.2.1 v; have ha := hd1 v hv; have hb := h2.1 v hv; simp only [List.length_cons]
    have hmul : (rest.length + 1) * 2 ^ R * (dag.length * (2 * dag.length + 1) + 1) =
                rest.length * 2 ^ R * (dag.length * (2 * dag.length + 1) + 1) + 2 ^ R * (dag.length * (2 * dag.length + 1) + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega

/-- Constructive `natLog2` matching Sprint `66C` bit-for-bit. -/
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + natLog2Aux fuel (n / 2)
def natLog2 (n : Nat) : Nat := natLog2Aux n n

/-- Sprint `66C` (`CubicAndTopDownLCPOnlineOpNet.lean`) exact unconditional RAM envelopes:
    Pure Degree `D = 4` (`C * M ^ 4`) and Cubic-Polylog (`C * M ^ 3 * (natLog2 M + 1) ^ 4`). -/
def onlineGrandBound66C (C_grand n u W : Nat) : Nat := C_grand * (n + u + W + 1) ^ 4
def onlineCubicPolylogBound66C (C_pl n u W : Nat) : Nat :=
  let M := n + u + W + 1; C_pl * M ^ 3 * (natLog2 M + 1) ^ 4
private theorem nat_pow_mono_base {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with | zero => exact Nat.le_refl 1 | succ m ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h
private theorem nat_pow_mono_exp {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  induction h with | refl => exact Nat.le_refl _ | @step m _ ih => rw [Nat.pow_succ]; exact Nat.le_trans ih (by simpa [Nat.mul_one] using Nat.mul_le_mul_left (b ^ m) hb)

/-- **THEOREM 3C (`theorem_revDepth_to_66C_detPolyRAM` — Direct `66C` Degree-`4` `DetPolyRAM` Plug-In)**: -/
theorem theorem_revDepth_to_66C_detPolyRAM
    (dag : List DAGGate) (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs)
    (n u B0 C_grand R : Nat)
    (hS : dag.length ≤ B0 * (n + u + 1)) (hQ : qs.length ≤ B0 * (n + u + 1))
    (hR : ∀ q ∈ qs, gateRevDepth dag q.1 ≤ R) :
    let res := runDAGQueries dag C0 emptyCache qs; let W := maxWidth res.cache dag.length; let N := n + u + 1
    OutputsSound dag qs res.outputs ∧
    W ≤ qs.length * 2 ^ R * (dag.length * (2 * dag.length + 1) + 1) ∧
    res.totalMisses ≤ dag.length * (qs.length * 2 ^ R * (dag.length * (2 * dag.length + 1) + 1)) ∧
    W ≤ B0 * 2 ^ R * (3 * B0 ^ 2 + 1) * N ^ 3 ∧
    onlineGrandBound66C C_grand n u W ≤ C_grand * (B0 * 2 ^ R * (3 * B0 ^ 2 + 1) + 1) ^ 4 * N ^ 12 ∧
    (∀ c L : Nat, R ≤ c * L → 2 ^ L ≤ N → W ≤ B0 * (3 * B0 ^ 2 + 1) * N ^ (c + 3) ∧
      onlineGrandBound66C C_grand n u W ≤ C_grand * (B0 * (3 * B0 ^ 2 + 1) + 1) ^ 4 * N ^ (4 * (c + 3))) := by
  dsimp only; let res := runDAGQueries dag C0 emptyCache qs; let W := maxWidth res.cache dag.length; let N := n + u + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hsp := runDAGQueries_spec hwf C0 qs emptyCache hq (cacheSound_empty dag) cacheNoDup_empty
  have hbd := runDAGQueries_revDepth_width_bound hwf C0 R qs emptyCache hq hR (cacheSound_empty dag) cacheNoDup_empty (cacheMonoPieceInv_empty dag)
  have hW_q : W ≤ qs.length * 2 ^ R * (dag.length * (2 * dag.length + 1) + 1) :=
    maxWidth_le_of_all_le _ _ dag.length (fun v hv => by have h := hbd.1 v hv; dsimp only [emptyCache] at h; rw [List.length_nil, Nat.sub_zero] at h; exact h)
  have hmiss : res.totalMisses ≤ dag.length * (qs.length * 2 ^ R * (dag.length * (2 * dag.length + 1) + 1)) := by
    have hm := hsp.2.2.2.2.1; rw [sumWidths_empty, Nat.add_zero] at hm; rw [hm]
    exact Nat.le_trans (sumWidths_le_mul_maxWidth _ dag.length) (Nat.mul_le_mul_left dag.length hW_q)
  have hSpoly : dag.length * (2 * dag.length + 1) + 1 ≤ (3 * B0 ^ 2 + 1) * N ^ 2 := by
    have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    have hS2 : dag.length * dag.length ≤ B0 ^ 2 * N ^ 2 := by
      have h1 := Nat.mul_le_mul hS hS
      have heq : (B0 * N) * (B0 * N) = B0 ^ 2 * N ^ 2 := by rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one]; ac_rfl
      rwa [heq] at h1
    have hS1 : dag.length ≤ B0 ^ 2 * N ^ 2 := by
      by_cases hB0 : B0 = 0
      · rw [hB0, Nat.zero_mul] at hS; omega
      · have h1 : B0 ≤ B0 ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]; simpa [Nat.mul_one] using Nat.mul_le_mul_left B0 (by omega : 1 ≤ B0)
        have h2 : N ≤ N ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]; simpa [Nat.mul_one] using Nat.mul_le_mul_left N hN1
        exact Nat.le_trans hS (Nat.mul_le_mul h1 h2)
    have hmul : dag.length * (2 * dag.length + 1) = 2 * (dag.length * dag.length) + dag.length := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm dag.length 2, Nat.mul_assoc]
    have hrhs : (3 * B0 ^ 2 + 1) * N ^ 2 = 2 * (B0 ^ 2 * N ^ 2) + B0 ^ 2 * N ^ 2 + N ^ 2 := by
      rw [Nat.add_mul, Nat.one_mul, show 3 * B0 ^ 2 = 2 * B0 ^ 2 + B0 ^ 2 by omega, Nat.add_mul, Nat.mul_assoc]
    omega
  have hW_N3 : W ≤ B0 * 2 ^ R * (3 * B0 ^ 2 + 1) * N ^ 3 := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ R) hQ) hSpoly
    have heq : B0 * N * 2 ^ R * ((3 * B0 ^ 2 + 1) * N ^ 2) = B0 * 2 ^ R * (3 * B0 ^ 2 + 1) * N ^ 3 := by
      rw [show N ^ 3 = N * N ^ 2 by rw [Nat.pow_succ, Nat.mul_comm]]; ac_rfl
    rw [heq] at h1; exact Nat.le_trans hW_q h1
  have hN12 : onlineGrandBound66C C_grand n u W ≤ C_grand * (B0 * 2 ^ R * (3 * B0 ^ 2 + 1) + 1) ^ 4 * N ^ 12 := by
    unfold onlineGrandBound66C
    have hNle : N ≤ N ^ 3 := by rw [show N ^ 3 = N * N ^ 2 by rw [Nat.pow_succ, Nat.mul_comm]]; simpa [Nat.mul_one] using Nat.mul_le_mul_left N (Nat.one_le_pow 2 N hN1)
    have hbase : n + u + W + 1 ≤ (B0 * 2 ^ R * (3 * B0 ^ 2 + 1) + 1) * N ^ 3 := by rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hNle hW_N3 ⊢; omega
    have hp := Nat.mul_le_mul_left C_grand (nat_pow_mono_base (k := 4) hbase); rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at hp; exact hp
  refine ⟨hsp.1, hW_q, hmiss, hW_N3, hN12, fun c L hRL h2L => ?_⟩
  have h2R : 2 ^ R ≤ N ^ c := by
    have h1 : 2 ^ R ≤ 2 ^ (c * L) := nat_pow_mono_exp (by decide) hRL
    rw [Nat.mul_comm c L, Nat.pow_mul] at h1; exact Nat.le_trans h1 (nat_pow_mono_base h2L)
  have hW_log : W ≤ B0 * (3 * B0 ^ 2 + 1) * N ^ (c + 3) := by
    have h1 := Nat.mul_le_mul_right (N ^ 3) (Nat.mul_le_mul_right (3 * B0 ^ 2 + 1) (Nat.mul_le_mul_left B0 h2R))
    have heq : B0 * N ^ c * (3 * B0 ^ 2 + 1) * N ^ 3 = B0 * (3 * B0 ^ 2 + 1) * N ^ (c + 3) := by rw [Nat.pow_add]; ac_rfl
    rw [heq] at h1; exact Nat.le_trans hW_N3 h1
  have hNle : N ≤ N ^ (c + 3) := by
    rw [show c + 3 = 1 + (c + 2) by omega, Nat.pow_add, Nat.pow_one]
    simpa [Nat.mul_one] using Nat.mul_le_mul_left N (Nat.one_le_pow (c + 2) N hN1)
  have hbase : n + u + W + 1 ≤ (B0 * (3 * B0 ^ 2 + 1) + 1) * N ^ (c + 3) := by rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hNle hW_log ⊢; omega
  have hp := Nat.mul_le_mul_left C_grand (nat_pow_mono_base (k := 4) hbase)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (c + 3) 4, ← Nat.mul_assoc] at hp; exact ⟨hW_log, hp⟩

-- =============================================================================
-- SECTION 4: Exact 9-Rule Concrete `BF`-`FSLP` Operational `OpNet` Emitter &
--            Unconditional `0`-`COMM` / `k`-`COMM` Width & `66C` `DetPolyRAM` Theorem
-- =============================================================================

/-- Untyped lambda calculus terms in de Bruijn representation. -/
inductive UTLC where
  | var (idx : Nat)
  | lam (body : UTLC)
  | app (fn arg : UTLC)
  deriving DecidableEq, Repr
def UTLC.size : UTLC → Nat
  | .var _ => 1
  | .lam b => 1 + b.size
  | .app f a => 1 + f.size + a.size
def UTLC.closedAt (d : Nat) : UTLC → Bool
  | .var k => decide (k < d)
  | .lam b => b.closedAt (d + 1)
  | .app f a => f.closedAt d && a.closedAt d

structure ClosedTerm where
  term : UTLC
  closed : term.closedAt 0 = true

inductive PosTag where | lam | dupPos | eraPos deriving DecidableEq, Repr
inductive NegTag where | app | dupNeg | eraNeg deriving DecidableEq, Repr
inductive NodeTag where | posTag (p : PosTag) | negTag (n : NegTag) deriving DecidableEq, Repr
inductive PortSlot where | p0 | p1 | p2 deriving DecidableEq, Repr
inductive PortEndpoint where | root | node (nid : Nat) (slot : PortSlot) | sock (sid : Nat) deriving DecidableEq, Repr
inductive PNKind where | ann | comm deriving DecidableEq, Repr

/-- Forward/backward gate-index pair in the emitted `BF` `CompDAG`. -/
structure WirePair where
  fwd : Nat
  bwd : Nat
  deriving DecidableEq, Repr
def WirePair.inv (wp : WirePair) : WirePair := ⟨wp.bwd, wp.fwd⟩
def wpId : WirePair := ⟨0, 0⟩
def wpGenx : WirePair := ⟨1, 2⟩
def wpGenX : WirePair := ⟨2, 1⟩

/-- Concrete free-group `F_2` reflection words for exact `dup_ann` vs `dup_comm` discrimination. -/
inductive F2Lit where | aPos | aNeg | bPos | bNeg deriving DecidableEq, Repr
def invLit : F2Lit → F2Lit | .aPos => .aNeg | .aNeg => .aPos | .bPos => .bNeg | .bNeg => .bPos
def sigmaLit : F2Lit → F2Lit | .aPos => .aPos | .aNeg => .aNeg | .bPos => .bNeg | .bNeg => .bPos
def sigmaF2Word (w : List F2Lit) : List F2Lit := w.map sigmaLit
def reduceF2Step : F2Lit → List F2Lit → List F2Lit
  | x, [] => [x]
  | x, y :: ys => if invLit x = y then ys else x :: y :: ys
def reduceF2 : List F2Lit → List F2Lit
  | [] => []
  | x :: xs => reduceF2Step x (reduceF2 xs)
def f2InitWord (orig : Nat) : List F2Lit := List.replicate orig .aPos ++ [.bPos]
def f2CommConj (h l : List F2Lit) : List F2Lit := reduceF2 (h ++ sigmaF2Word l ++ h)

structure BFOpNode where
  id      : Nat
  tag     : NodeTag
  origin  : Nat
  refl    : List F2Lit
  fanPair : WirePair
  deriving DecidableEq, Repr

structure BFOpWire where
  src      : PortEndpoint
  dst      : PortEndpoint
  wirePair : WirePair
  deriving DecidableEq, Repr

/-- Concrete zero-oracle `BF`-emitting `OpNet` state tracking the emitted `CompDAG`,
    exact per-gate `commDepth` (cross-inversion nesting from `dup_comm`), emitted queries,
    and cumulative `commCount`. -/
structure BFEmittingOpNet where
  nodes      : List BFOpNode
  wires      : List BFOpWire
  dag        : List DAGGate
  commDepths : List Nat
  queries    : List (Nat × Dyad)
  commCount  : Nat
  nextId     : Nat
  nextOrigin : Nat
  deriving DecidableEq, Repr

/-- Pure `BF`-DAG + `commDepth` emission substate shared by compilation and all 9 rewrite rules. -/
structure BFDagState where
  dag        : List DAGGate
  commDepths : List Nat
  deriving DecidableEq, Repr
def addGateBF (ds : BFDagState) (g : DAGGate) (d : Nat) : BFDagState × Nat := (⟨ds.dag ++ [g], ds.commDepths ++ [d]⟩, ds.dag.length)
def addWirePairCatBF (ds : BFDagState) (u v : WirePair) (extra : Nat := 0) : BFDagState × WirePair :=
  let df := Nat.max (ds.commDepths.getD u.fwd 0) (ds.commDepths.getD v.fwd 0) + extra; let (ds1, f) := addGateBF ds (.cat u.fwd v.fwd) df
  let db := Nat.max (ds1.commDepths.getD v.bwd 0) (ds1.commDepths.getD u.bwd 0) + extra; let (ds2, b) := addGateBF ds1 (.cat v.bwd u.bwd) db
  (ds2, ⟨f, b⟩)
def addWirePairLiftBF (ds : BFDagState) (u : WirePair) : BFDagState × WirePair :=
  let (ds1, f) := addGateBF ds (.lift u.fwd) (ds.commDepths.getD u.fwd 0); let (ds2, b) := addGateBF ds1 (.lift u.bwd) (ds1.commDepths.getD u.bwd 0)
  (ds2, ⟨f, b⟩)

/-- `BF` beta-bridge emitter: `fwd = bfBridge w.fwd`, `bwd = cat genx (lift w.bwd)` (`+3` gates). -/
def addWirePairBetaFreeBF (ds : BFDagState) (w : WirePair) : BFDagState × WirePair :=
  let (ds1, f) := addGateBF ds (.bfBridge w.fwd) (ds.commDepths.getD w.fwd 0); let (ds2, lb) := addGateBF ds1 (.lift w.bwd) (ds1.commDepths.getD w.bwd 0)
  let (ds3, b) := addGateBF ds2 (.cat 1 lb) (ds2.commDepths.getD lb 0)
  (ds3, ⟨f, b⟩)

/-- `LN` (`dup_lam`) fan emitter: `genx ; lift (wb ; w.inv)` (`+6` gates). -/
def addWirePairDupLamFanBF (ds : BFDagState) (wb w : WirePair) : BFDagState × WirePair :=
  let (ds1, c) := addWirePairCatBF ds wb w.inv; let (ds2, l) := addWirePairLiftBF ds1 c
  addWirePairCatBF ds2 wpGenx l

/-- Pre-built `genx^0 .. genx^n` ladder (`3 + 2 * n` gates, all `commDepth = 0`, `InBFMonotoneSyntax`). -/
def buildGenxLadderAux : Nat → BFDagState × List WirePair
  | 0 => (⟨[.id, .genx, .bfBridge 0], [0, 0, 0]⟩, [wpId])
  | n + 1 =>
    let (ds, wps) := buildGenxLadderAux n; let prev := wps.getD n wpId; let (ds1, nf) := addGateBF ds (.cat prev.fwd 1) 0
    let (ds2, nb) := addGateBF ds1 (.cat 2 prev.bwd) 0
    (ds2, wps ++ [⟨nf, nb⟩])
private inductive BFPlug where | var (idx : Nat) | port (ep : PortEndpoint) (wp : WirePair)
private structure BFCompileState where
  nodes      : List BFOpNode
  wires      : List BFOpWire
  nextId     : Nat
  nextOrigin : Nat
private def BFCompileState.addNode (st : BFCompileState) (tag : NodeTag) (orig : Nat) :
    BFCompileState × Nat :=
  let nid := st.nextId
  let refl := if orig = 0 then [] else f2InitWord orig
  (⟨⟨nid, tag, orig, refl, wpId⟩ :: st.nodes, st.wires, nid + 1,
    if orig = 0 then st.nextOrigin else Nat.max st.nextOrigin (orig + 1)⟩, nid)
private def BFCompileState.addWire (st : BFCompileState) (src dst : PortEndpoint) (wp : WirePair) :
    BFCompileState := { st with wires := ⟨src, dst, wp⟩ :: st.wires }
private def wireVarUsesBF (ladder : List WirePair) (srcEp : PortEndpoint)
    (uses : List (PortEndpoint × Nat)) (st : BFCompileState) : BFCompileState :=
  match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0
    st1.addWire srcEp (.node eid .p0) wpId
  | [(ep, k)] => st.addWire srcEp ep (ladder.getD k wpId)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin
    let (st1, dupId) := st.addNode (.negTag .dupNeg) orig; let st2 := st1.addWire srcEp (.node dupId .p0) wpId
    let st3 := st2.addWire (.node dupId .p1) ep1 (ladder.getD k1 wpId)
    wireVarUsesBF ladder (.node dupId .p2) rest st3
private def compileBFRec (ladder : List WirePair) (t : UTLC) (st : BFCompileState) :
    BFPlug × List (Nat × PortEndpoint × Nat) × BFCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0; let (bodyPlug, bodyEnv, st2) := compileBFRec ladder body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep wp => (bodyEnv, st2.addWire ep (.node lid .p2) wp)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    let st4 := wireVarUsesBF ladder (.node lid .p1) boundUses st3
    (.port (.node lid .p0) wpId, freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0; let (fnPlug, fnEnv, st2) := compileBFRec ladder fn st1; let (argPlug, argEnv, st3) := compileBFRec ladder arg st2
    let (env1, st4) := match fnPlug with
      | .port ep wp => (fnEnv, st3.addWire ep (.node aid .p0) wp)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep wp => (argEnv, st4.addWire ep (.node aid .p1) wp)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2) wpId, env1 ++ env2, st5)

/-- Translate ANY closed UTLC term `ct` into the initial `BFEmittingOpNet` (`0` comms, `0` queries). -/
def translateBFOpNet (ct : ClosedTerm) : BFEmittingOpNet :=
  let (ds, ladder) := buildGenxLadderAux ct.term.size; let res := compileBFRec ladder ct.term ⟨[], [], 0, 1⟩
  let stFinal := match res.1 with
    | .port ep wp => res.2.2.addWire ep .root wp
    | .var _ => res.2.2
  ⟨stFinal.nodes, stFinal.wires, ds.dag, ds.commDepths, [], 0, stFinal.nextId, stFinal.nextOrigin⟩
def detachAux4BF (uid vid : Nat) (ep : PortEndpoint) : PortEndpoint :=
  if ep == .node uid .p1 then .sock 0
  else if ep == .node uid .p2 then .sock 1
  else if ep == .node vid .p1 then .sock 2
  else if ep == .node vid .p2 then .sock 3
  else ep
def contractOneSocketBF (sid : Nat) (ds : BFDagState) (ws : List BFOpWire) : BFDagState × List BFOpWire :=
  let s := PortEndpoint.sock sid
  let inc := ws.find? fun e => e.dst == s
  let out := ws.find? fun e => e.src == s
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match inc, out with
  | some e1, some e2 =>
    if e1.src == s || e2.dst == s then (ds, rest)
    else
      let (ds', wp) := addWirePairCatBF ds e1.wirePair e2.wirePair
      (ds', ⟨e1.src, e2.dst, wp⟩ :: rest)
  | _, _ => (ds, rest)
def contractSockets4BF (ds : BFDagState) (ws : List BFOpWire) : BFDagState × List BFOpWire :=
  let (d0, w0) := contractOneSocketBF 0 ds ws; let (d1, w1) := contractOneSocketBF 1 d0 w0; let (d2, w2) := contractOneSocketBF 2 d1 w1
  contractOneSocketBF 3 d2 w2
def mkDupCommBFNodes (u v : BFOpNode) (pHi : Bool) (wN wP : WirePair) (nextId : Nat)
    (baseNodes : List BFOpNode) : List BFOpNode :=
  let gConj := if pHi then f2CommConj u.refl v.refl else f2CommConj v.refl u.refl
  let gN1 := if pHi then gConj else v.refl
  let gP1 := if pHi then u.refl else gConj
  ⟨nextId, .negTag .dupNeg, v.origin, v.refl, wN⟩ :: ⟨nextId + 1, .negTag .dupNeg, v.origin, gN1, wN⟩ ::
  ⟨nextId + 2, .posTag .dupPos, u.origin, u.refl, wP⟩ :: ⟨nextId + 3, .posTag .dupPos, u.origin, gP1, wP⟩ :: baseNodes

/-- Exact `dup_comm` rule (the ONLY rule emitting a query & incrementing `commCount`/`commDepth`):
    decides `q(1) > 1` directly from the emitted `BF` `CompDAG` gate `q.fwd`! -/
def mkDupCommBFStep (st : BFEmittingOpNet) (u v : BFOpNode) (w : WirePair)
    (baseNodes : List BFOpNode) (baseWires : List BFOpWire) : BFEmittingOpNet × Option PNKind :=
  let ds0 : BFDagState := ⟨st.dag, st.commDepths⟩; let (ds1, uw) := addWirePairCatBF ds0 u.fanPair w 0; let (ds2, q) := addWirePairCatBF ds1 uw v.fanPair.inv 1
  let pHi := Dyad.ltb Dyad.one (evalDAGFwd ds2.dag q.fwd Dyad.one); let (ds3, wN) := addWirePairCatBF ds2 v.fanPair w.inv 1
  let (ds4, wP) := addWirePairCatBF ds3 u.fanPair w 1; let cn0 := st.nextId; let cn1 := st.nextId + 1; let cp0 := st.nextId + 2; let cp1 := st.nextId + 3
  let ns := mkDupCommBFNodes u v pHi wN wP st.nextId baseNodes
  let ws := ⟨.sock 0, .node cn0 .p0, wpId⟩ :: ⟨.sock 1, .node cn1 .p0, wpId⟩ :: ⟨.node cp0 .p0, .sock 2, wpId⟩ :: ⟨.node cp1 .p0, .sock 3, wpId⟩ ::
    ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ ::
    ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ :: baseWires
  (⟨ns, ws, ds4.dag, ds4.commDepths, st.queries ++ [(q.fwd, Dyad.one)], st.commCount + 1, st.nextId + 4, st.nextOrigin⟩, some .comm)

/-- Exact concrete 9-rule S8S10 `BF` operational transition (stage 1):
    `era×5`, `beta (BF)`, `dup_ann`, `dup_comm`, `dup_app (PA)`, `dup_lam (LN)`. -/
def stepBFOpStage1 (st : BFEmittingOpNet) (uid vid : Nat) : BFEmittingOpNet × Option PNKind :=
  match st.nodes.find? (fun nd => nd.id == uid), st.nodes.find? (fun nd => nd.id == vid),
        st.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := st.nodes.filter fun nd => nd.id != uid && nd.id != vid
    let baseWires := (st.wires.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)).map
      fun e => ⟨detachAux4BF uid vid e.src, detachAux4BF uid vid e.dst, e.wirePair⟩
    let w := em.wirePair; let ds0 : BFDagState := ⟨st.dag, st.commDepths⟩
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg => ({ st with nodes := baseNodes, wires := baseWires }, none)
    | .posTag .eraPos, .negTag .app =>
      let e1 := st.nextId; let e2 := st.nextId + 1; let ns := ⟨e1, .negTag .eraNeg, 0, [], wpId⟩ :: ⟨e2, .posTag .eraPos, 0, [], wpId⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0, wpId⟩ :: ⟨.node e2 .p0, .sock 3, wpId⟩ :: baseWires
      ({ st with nodes := ns, wires := ws, nextId := st.nextId + 2 }, none)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := st.nextId; let e2 := st.nextId + 1; let ns := ⟨e1, .posTag .eraPos, 0, [], wpId⟩ :: ⟨e2, .posTag .eraPos, 0, [], wpId⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2, wpId⟩ :: ⟨.node e2 .p0, .sock 3, wpId⟩ :: baseWires
      ({ st with nodes := ns, wires := ws, nextId := st.nextId + 2 }, none)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := st.nextId; let e2 := st.nextId + 1; let ns := ⟨e1, .posTag .eraPos, 0, [], wpId⟩ :: ⟨e2, .negTag .eraNeg, 0, [], wpId⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0, wpId⟩ :: ⟨.sock 1, .node e2 .p0, wpId⟩ :: baseWires
      ({ st with nodes := ns, wires := ws, nextId := st.nextId + 2 }, none)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := st.nextId; let e2 := st.nextId + 1; let ns := ⟨e1, .negTag .eraNeg, 0, [], wpId⟩ :: ⟨e2, .negTag .eraNeg, 0, [], wpId⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0, wpId⟩ :: ⟨.sock 1, .node e2 .p0, wpId⟩ :: baseWires
      ({ st with nodes := ns, wires := ws, nextId := st.nextId + 2 }, none)
    | .posTag .lam, .negTag .app =>
      let (ds1, br) := addWirePairBetaFreeBF ds0 w; let ws := ⟨.sock 2, .sock 0, br.inv⟩ :: ⟨.sock 1, .sock 3, br⟩ :: baseWires
      ({ st with nodes := baseNodes, wires := ws, dag := ds1.dag, commDepths := ds1.commDepths }, none)
    | .posTag .dupPos, .negTag .dupNeg =>
      if u.origin == v.origin && u.refl == v.refl then
        let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires
        ({ st with nodes := baseNodes, wires := ws }, some .ann)
      else mkDupCommBFStep st u v w baseNodes baseWires
    | .posTag .dupPos, .negTag .app =>
      let (ds1, wNew) := addWirePairCatBF ds0 u.fanPair w; let a0 := st.nextId; let a1 := st.nextId + 1; let fN := st.nextId + 2; let fP := st.nextId + 3
      let ns := ⟨a0, .negTag .app, 0, [], wpId⟩ :: ⟨a1, .negTag .app, 0, [], wpId⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, u.refl, wNew⟩ :: ⟨fP, .posTag .dupPos, u.origin, u.refl, wNew⟩ :: baseNodes
      let ws := ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ :: ⟨.sock 2, .node fN .p0, wpId⟩ :: ⟨.node fP .p0, .sock 3, wpId⟩ ::
        ⟨.node fN .p1, .node a0 .p1, wpId⟩ :: ⟨.node fN .p2, .node a1 .p1, wpId⟩ ::
        ⟨.node a0 .p2, .node fP .p1, wpId⟩ :: ⟨.node a1 .p2, .node fP .p2, wpId⟩ :: baseWires
      ({ st with nodes := ns, wires := ws, dag := ds1.dag, commDepths := ds1.commDepths, nextId := st.nextId + 4 }, none)
    | .posTag .lam, .negTag .dupNeg =>
      let (ds1, wNew) := addWirePairDupLamFanBF ds0 v.fanPair w; let l0 := st.nextId; let l1 := st.nextId + 1; let fP := st.nextId + 2; let fN := st.nextId + 3
      let ns := ⟨l0, .posTag .lam, 0, [], wpId⟩ :: ⟨l1, .posTag .lam, 0, [], wpId⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, v.refl, wNew⟩ :: ⟨fN, .negTag .dupNeg, v.origin, v.refl, wNew⟩ :: baseNodes
      let ws := ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ :: ⟨.node fP .p0, .sock 0, wpId⟩ :: ⟨.sock 1, .node fN .p0, wpId⟩ ::
        ⟨.node l0 .p1, .node fP .p1, wpId⟩ :: ⟨.node l1 .p1, .node fP .p2, wpId⟩ ::
        ⟨.node fN .p1, .node l0 .p2, wpId⟩ :: ⟨.node fN .p2, .node l1 .p2, wpId⟩ :: baseWires
      ({ st with nodes := ns, wires := ws, dag := ds1.dag, commDepths := ds1.commDepths, nextId := st.nextId + 4 }, none)
    | _, _ => (st, none)
  | _, _, _ => (st, none)
def stepBFOpNet (st : BFEmittingOpNet) (uid vid : Nat) : BFEmittingOpNet × Option PNKind :=
  let (st1, pn) := stepBFOpStage1 st uid vid; let (ds2, ws2) := contractSockets4BF ⟨st1.dag, st1.commDepths⟩ st1.wires
  ({ st1 with dag := ds2.dag, commDepths := ds2.commDepths, wires := ws2 }, pn)
def runBFOpSched : BFEmittingOpNet → List (Nat × Nat) → BFEmittingOpNet × List (Option PNKind)
  | st, [] => (st, [])
  | st, (uid, vid) :: rest =>
    let (st1, pn) := stepBFOpNet st uid vid; let (stF, pns) := runBFOpSched st1 rest
    (stF, pn :: pns)

-- ---------------------------------------------------------------------------
-- 4.1 Structural Emission Invariant & Preservation Across ALL 9 S8S10 Rules
-- ---------------------------------------------------------------------------
def WirePairInBounds (S : Nat) (wp : WirePair) : Prop := wp.fwd < S ∧ wp.bwd < S
private theorem wpInBounds_mono {S1 S2 : Nat} {wp : WirePair} (h : WirePairInBounds S1 wp) (hle : S1 ≤ S2) :
    WirePairInBounds S2 wp := ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2 hle⟩
private theorem wpId_inBounds {S : Nat} (h3 : 3 ≤ S) : WirePairInBounds S wpId := ⟨by dsimp only [wpId]; omega, by dsimp only [wpId]; omega⟩
private theorem wpGenx_inBounds {S : Nat} (h3 : 3 ≤ S) : WirePairInBounds S wpGenx := ⟨by dsimp only [wpGenx]; omega, by dsimp only [wpGenx]; omega⟩
private theorem queriesValid_mono {S1 S2 : Nat} {qs : List (Nat × Dyad)} (hq : QueriesValid S1 qs) (hle : S1 ≤ S2) :
    QueriesValid S2 qs := by
  induction qs with
  | nil => trivial
  | cons q rest ih => exact ⟨Nat.lt_of_lt_of_le hq.1 hle, hq.2.1, ih hq.2.2⟩
private theorem queriesValid_append_single {S : Nat} {qs : List (Nat × Dyad)} {q : Nat × Dyad}
    (hq : QueriesValid S qs) (hq1 : q.1 < S ∧ Dyad.Lt Dyad.zero q.2) : QueriesValid S (qs ++ [q]) := by
  induction qs with
  | nil => exact ⟨hq1.1, hq1.2, trivial⟩
  | cons a rest ih => exact ⟨hq.1, hq.2.1, ih hq.2.2⟩
private theorem list_getD_append_lt {α : Type} (xs ys : List α) (d : α) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by simp only [List.getD, List.getElem?_append_left hi]
private theorem list_getD_append_self {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by simp [List.getD]

/-- Linear-time bottom-up memoized polarity & reversal-depth table (proven identical to
    `(gatePol dag v, gateRevDepth dag v)` for every `DAGWF` `CompDAG`). -/
def gatePolRevStep (tbl : List (GatePol × Nat)) : DAGGate → GatePol × Nat
  | .id => (.both, 0)
  | .genx => (.exp, 0)
  | .genX => (.cont, 0)
  | .lift u => tbl.getD u (.both, 0)
  | .bfBridge u =>
    let p := tbl.getD u (.both, 0)
    match p.1 with | .both | .cont => (.cont, 0) | .exp | .mixed => (.mixed, p.2 + 1)
  | .nbBridge u => (.mixed, (tbl.getD u (.both, 0)).2 + 1)
  | .cat u w =>
    let pu := tbl.getD u (.both, 0); let pw := tbl.getD w (.both, 0)
    match pu.1, pw.1 with
    | .both, .both => (.both, 0)
    | .both, .exp | .exp, .both | .exp, .exp => (.exp, 0)
    | .both, .cont | .cont, .both | .cont, .cont => (.cont, 0)
    | _, _ => (.mixed, Nat.max pu.2 pw.2 + 1)
def gatePolRevTableAux (dag : List DAGGate) : Nat → List (GatePol × Nat)
  | 0 => []
  | n + 1 => let tbl := gatePolRevTableAux dag n; tbl ++ [gatePolRevStep tbl (dag.getD n .id)]
def gatePolRevTable (dag : List DAGGate) : List (GatePol × Nat) := gatePolRevTableAux dag dag.length
def gateRevDepthFast (dag : List DAGGate) (v : Nat) : Nat := ((gatePolRevTable dag).getD v (.both, 0)).2
theorem gatePolRevTableAux_spec {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ n, n ≤ dag.length → (gatePolRevTableAux dag n).length = n ∧ ∀ v, v < n → (gatePolRevTableAux dag n).getD v (.both, 0) = (gatePol dag v, gateRevDepth dag v)
  | 0, _ => ⟨rfl, fun _ h => nomatch h⟩
  | n + 1, hn => by
    have ih := gatePolRevTableAux_spec hwf n (by omega)
    unfold gatePolRevTableAux; dsimp only
    refine ⟨by simp [ih.1], fun v hv => ?_⟩
    by_cases hlt : v < n
    · rw [list_getD_append_lt _ _ _ _ (by rw [ih.1]; exact hlt)]; exact ih.2 v hlt
    · have heq : v = n := by omega
      subst heq; have hget := list_getD_append_self (gatePolRevTableAux dag v) (gatePolRevStep (gatePolRevTableAux dag v) (dag.getD v .id)) (.both, 0)
      rw [ih.1] at hget; rw [hget]
      have hgate := hwf v (by omega)
      have hpr : (gatePol dag v, gateRevDepth dag v) = gatePolRevAux dag (v + 1) v := rfl; rw [hpr]; unfold gatePolRevStep gatePolRevAux
      cases hg : dag.getD v .id with
      | id | genx | genX => rfl
      | lift u | bfBridge u | nbBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih.2 u hgate, gatePolRev_eq_of_lt_fuel hwf (by omega) hgate]
      | cat u w =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih.2 u hgate.1, ih.2 w hgate.2, gatePolRev_eq_of_lt_fuel hwf (by omega) hgate.1, gatePolRev_eq_of_lt_fuel hwf (by omega) hgate.2]
theorem gateRevDepthFast_eq {dag : List DAGGate} (hwf : DAGWF dag) {v : Nat} (hv : v < dag.length) :
    gateRevDepthFast dag v = gateRevDepth dag v := by
  unfold gateRevDepthFast gatePolRevTable; rw [(gatePolRevTableAux_spec hwf dag.length (Nat.le_refl _)).2 v hv]

/-- Non-dependent gate well-formedness and `BF`-syntax predicates (avoids dependent-match capture). -/
private def GateWFAt (S : Nat) : DAGGate → Prop
  | .id | .genx | .genX => True
  | .lift u | .bfBridge u | .nbBridge u => u < S
  | .cat u v => u < S ∧ v < S
private def GateInBFSyn : DAGGate → Prop
  | .id | .genx | .lift _ | .bfBridge _ | .cat _ _ => True
  | .genX | .nbBridge _ => False

/-- Modular DAG + `commDepth` invariant for `BFDagState` under a `commCount` cap `cap`. -/
structure BFDagCDInv (ds : BFDagState) (cap : Nat) : Prop where
  wf       : DAGWF ds.dag
  syntaxOK : InBFMonotoneSyntax ds.dag
  base3    : 3 ≤ ds.dag.length
  cdLen    : ds.commDepths.length = ds.dag.length
  cdLe     : ∀ g, g < ds.dag.length → ds.commDepths.getD g 0 ≤ cap
private theorem bfDagCDInv_cap_mono {ds : BFDagState} {c1 c2 : Nat} (h : BFDagCDInv ds c1) (hle : c1 ≤ c2) :
    BFDagCDInv ds c2 := ⟨h.wf, h.syntaxOK, h.base3, h.cdLen, fun g hg => Nat.le_trans (h.cdLe g hg) hle⟩
private theorem addGateBF_pres {ds : BFDagState} {cap : Nat} (h : BFDagCDInv ds cap) (g : DAGGate) (d : Nat)
    (hg_wf : GateWFAt ds.dag.length g) (hg_syn : GateInBFSyn g) (hd : d ≤ cap) :
    let res := addGateBF ds g d
    BFDagCDInv res.1 cap ∧ res.1.dag.length = ds.dag.length + 1 ∧ res.2 = ds.dag.length ∧
    (∀ i, i < ds.dag.length → res.1.commDepths.getD i 0 = ds.commDepths.getD i 0) := by
  unfold addGateBF; dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by simp, rfl, fun i hi => list_getD_append_lt _ _ _ _ (by rw [h.cdLen]; exact hi)⟩
  · intro i hi; simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < ds.dag.length
    · rw [list_getD_append_lt _ _ _ _ hlt]; exact h.wf i hlt
    · have heq : i = ds.dag.length := by omega
      subst heq; rw [list_getD_append_self]; exact hg_wf
  · intro i hi; simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < ds.dag.length
    · rw [list_getD_append_lt _ _ _ _ hlt]; exact h.syntaxOK i hlt
    · have heq : i = ds.dag.length := by omega
      subst heq; rw [list_getD_append_self]; exact hg_syn
  · simp only [List.length_append, List.length_singleton]; have := h.base3; omega
  · simp only [List.length_append, List.length_singleton, h.cdLen]
  · intro i hi; simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < ds.dag.length
    · rw [list_getD_append_lt _ _ _ _ (by rw [h.cdLen]; exact hlt)]; exact h.cdLe i hlt
    · have heq : i = ds.dag.length := by omega
      subst heq; rw [← h.cdLen, list_getD_append_self]; exact hd
private theorem nat_max_le_of {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : Nat.max a b ≤ c := Nat.max_le.mpr ⟨ha, hb⟩
private theorem getD_cd_le {ds : BFDagState} {cap : Nat} (h : BFDagCDInv ds cap) (idx : Nat) :
    ds.commDepths.getD idx 0 ≤ cap := by
  by_cases hi : idx < ds.dag.length
  · exact h.cdLe idx hi
  · rw [List.getD, List.getElem?_eq_none (by rw [h.cdLen]; omega)]; exact Nat.zero_le _
private theorem addWirePairCatBF_pres_gen {ds : BFDagState} {cap capIn extra : Nat} {u v : WirePair}
    (h : BFDagCDInv ds cap) (hu : WirePairInBounds ds.dag.length u) (hv : WirePairInBounds ds.dag.length v)
    (hcin : capIn + extra ≤ cap)
    (hcd_u : ds.commDepths.getD u.fwd 0 ≤ capIn ∧ ds.commDepths.getD u.bwd 0 ≤ capIn)
    (hcd_v : ds.commDepths.getD v.fwd 0 ≤ capIn ∧ ds.commDepths.getD v.bwd 0 ≤ capIn) :
    let res := addWirePairCatBF ds u v extra
    BFDagCDInv res.1 cap ∧ res.1.dag.length = ds.dag.length + 2 ∧ WirePairInBounds res.1.dag.length res.2 ∧
    (∀ i, i < ds.dag.length → res.1.commDepths.getD i 0 = ds.commDepths.getD i 0) := by
  unfold addWirePairCatBF; dsimp only
  have hdf : Nat.max (ds.commDepths.getD u.fwd 0) (ds.commDepths.getD v.fwd 0) + extra ≤ cap :=
    Nat.le_trans (Nat.add_le_add_right (nat_max_le_of hcd_u.1 hcd_v.1) extra) hcin
  have h1 := addGateBF_pres h (.cat u.fwd v.fwd) (Nat.max (ds.commDepths.getD u.fwd 0) (ds.commDepths.getD v.fwd 0) + extra) ⟨hu.1, hv.1⟩ trivial hdf
  rcases c1 : addGateBF ds (.cat u.fwd v.fwd) (Nat.max (ds.commDepths.getD u.fwd 0) (ds.commDepths.getD v.fwd 0) + extra) with ⟨ds1, f⟩
  rw [c1] at h1; dsimp only at h1 ⊢
  have hdb : Nat.max (ds1.commDepths.getD v.bwd 0) (ds1.commDepths.getD u.bwd 0) + extra ≤ cap := by
    rw [h1.2.2.2 v.bwd hv.2, h1.2.2.2 u.bwd hu.2]
    exact Nat.le_trans (Nat.add_le_add_right (nat_max_le_of hcd_v.2 hcd_u.2) extra) hcin
  have h2 := addGateBF_pres h1.1 (.cat v.bwd u.bwd) (Nat.max (ds1.commDepths.getD v.bwd 0) (ds1.commDepths.getD u.bwd 0) + extra)
    ⟨Nat.lt_of_lt_of_le hv.2 (by omega), Nat.lt_of_lt_of_le hu.2 (by omega)⟩ trivial hdb
  rcases c2 : addGateBF ds1 (.cat v.bwd u.bwd) (Nat.max (ds1.commDepths.getD v.bwd 0) (ds1.commDepths.getD u.bwd 0) + extra) with ⟨ds2, b⟩
  rw [c2] at h2; dsimp only at h2 ⊢
  exact ⟨h2.1, by omega, ⟨by dsimp only; omega, by dsimp only; omega⟩, fun i hi => by rw [h2.2.2.2 i (by omega), h1.2.2.2 i hi]⟩
private theorem addWirePairCatBF_pres {ds : BFDagState} {cap : Nat} {u v : WirePair}
    (h : BFDagCDInv ds cap) (hu : WirePairInBounds ds.dag.length u) (hv : WirePairInBounds ds.dag.length v) :
    let res := addWirePairCatBF ds u v 0
    BFDagCDInv res.1 cap ∧ res.1.dag.length = ds.dag.length + 2 ∧ WirePairInBounds res.1.dag.length res.2 ∧
    (∀ i, i < ds.dag.length → res.1.commDepths.getD i 0 = ds.commDepths.getD i 0) :=
  addWirePairCatBF_pres_gen h hu hv (by omega) ⟨getD_cd_le h _, getD_cd_le h _⟩ ⟨getD_cd_le h _, getD_cd_le h _⟩
private theorem addWirePairLiftBF_pres {ds : BFDagState} {cap : Nat} {u : WirePair}
    (h : BFDagCDInv ds cap) (hu : WirePairInBounds ds.dag.length u) :
    let res := addWirePairLiftBF ds u
    BFDagCDInv res.1 cap ∧ res.1.dag.length = ds.dag.length + 2 ∧ WirePairInBounds res.1.dag.length res.2 := by
  unfold addWirePairLiftBF; dsimp only; have h1 := addGateBF_pres h (.lift u.fwd) (ds.commDepths.getD u.fwd 0) hu.1 trivial (getD_cd_le h u.fwd)
  rcases c1 : addGateBF ds (.lift u.fwd) (ds.commDepths.getD u.fwd 0) with ⟨ds1, f⟩; rw [c1] at h1; dsimp only at h1 ⊢
  have h2 := addGateBF_pres h1.1 (.lift u.bwd) (ds1.commDepths.getD u.bwd 0) (Nat.lt_of_lt_of_le hu.2 (by omega)) trivial (getD_cd_le h1.1 u.bwd)
  rcases c2 : addGateBF ds1 (.lift u.bwd) (ds1.commDepths.getD u.bwd 0) with ⟨ds2, b⟩; rw [c2] at h2; dsimp only at h2 ⊢
  exact ⟨h2.1, by omega, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
private theorem addWirePairBetaFreeBF_pres {ds : BFDagState} {cap : Nat} {w : WirePair}
    (h : BFDagCDInv ds cap) (hw : WirePairInBounds ds.dag.length w) :
    let res := addWirePairBetaFreeBF ds w
    BFDagCDInv res.1 cap ∧ res.1.dag.length = ds.dag.length + 3 ∧ WirePairInBounds res.1.dag.length res.2 := by
  unfold addWirePairBetaFreeBF; dsimp only; have h1 := addGateBF_pres h (.bfBridge w.fwd) (ds.commDepths.getD w.fwd 0) hw.1 trivial (getD_cd_le h w.fwd)
  rcases c1 : addGateBF ds (.bfBridge w.fwd) (ds.commDepths.getD w.fwd 0) with ⟨ds1, f⟩; rw [c1] at h1; dsimp only at h1 ⊢
  have h2 := addGateBF_pres h1.1 (.lift w.bwd) (ds1.commDepths.getD w.bwd 0) (Nat.lt_of_lt_of_le hw.2 (by omega)) trivial (getD_cd_le h1.1 w.bwd)
  rcases c2 : addGateBF ds1 (.lift w.bwd) (ds1.commDepths.getD w.bwd 0) with ⟨ds2, lb⟩; rw [c2] at h2; dsimp only at h2 ⊢
  have h3 := addGateBF_pres h2.1 (.cat 1 lb) (ds2.commDepths.getD lb 0) ⟨by have := h2.1.base3; omega, by omega⟩ trivial (getD_cd_le h2.1 lb)
  rcases c3 : addGateBF ds2 (.cat 1 lb) (ds2.commDepths.getD lb 0) with ⟨ds3, b⟩; rw [c3] at h3; dsimp only at h3 ⊢
  exact ⟨h3.1, by omega, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
private theorem addWirePairDupLamFanBF_pres {ds : BFDagState} {cap : Nat} {wb w : WirePair}
    (h : BFDagCDInv ds cap) (hwb : WirePairInBounds ds.dag.length wb) (hw : WirePairInBounds ds.dag.length w) :
    let res := addWirePairDupLamFanBF ds wb w
    BFDagCDInv res.1 cap ∧ res.1.dag.length = ds.dag.length + 6 ∧ WirePairInBounds res.1.dag.length res.2 := by
  unfold addWirePairDupLamFanBF; dsimp only; have h1 := addWirePairCatBF_pres (v := w.inv) h hwb ⟨hw.2, hw.1⟩
  rcases c1 : addWirePairCatBF ds wb w.inv 0 with ⟨ds1, c⟩; rw [c1] at h1; dsimp only at h1 ⊢
  have h2 := addWirePairLiftBF_pres h1.1 h1.2.2.1
  rcases c2 : addWirePairLiftBF ds1 c with ⟨ds2, l⟩; rw [c2] at h2; dsimp only at h2 ⊢
  have h3 := addWirePairCatBF_pres h2.1 (wpGenx_inBounds h2.1.base3) h2.2.2
  rcases c3 : addWirePairCatBF ds2 wpGenx l 0 with ⟨ds3, r⟩; rw [c3] at h3; dsimp only at h3 ⊢
  exact ⟨h3.1, by omega, h3.2.2.1⟩
private theorem buildGenxLadderAux_inv : ∀ n : Nat,
    let res := buildGenxLadderAux n
    BFDagCDInv res.1 0 ∧ res.1.dag.length = 3 + 2 * n ∧ res.2.length = n + 1 ∧
    ∀ wp ∈ res.2, WirePairInBounds res.1.dag.length wp
  | 0 => by
    unfold buildGenxLadderAux; dsimp only
    refine ⟨⟨?_, ?_, by decide, rfl, ?_⟩, rfl, rfl, ?_⟩
    · intro i hi; dsimp only [List.length] at hi; match i with | 0 | 1 => trivial | 2 => exact (by decide : 0 < 2) | _ + 3 => exact False.elim (by omega)
    · intro i hi; dsimp only [List.length] at hi; match i with | 0 | 1 | 2 => trivial | _ + 3 => exact False.elim (by omega)
    · intro g hg; dsimp only [List.length] at hg; match g with | 0 | 1 | 2 => exact Nat.le_refl 0 | _ + 3 => exact False.elim (by omega)
    · intro wp hwp; rcases List.mem_singleton.mp hwp with rfl; exact wpId_inBounds (by decide)
  | n + 1 => by
    have ih := buildGenxLadderAux_inv n; unfold buildGenxLadderAux; dsimp only
    rcases c0 : buildGenxLadderAux n with ⟨ds, wps⟩; rw [c0] at ih; dsimp only at ih ⊢
    have hprev : WirePairInBounds ds.dag.length (wps.getD n wpId) := by
      simp only [List.getD]
      cases hget : wps[n]? with
      | none => exact wpId_inBounds ih.1.base3
      | some wp => exact ih.2.2.2 wp (List.mem_of_getElem? hget)
    have h1 := addGateBF_pres ih.1 (.cat (wps.getD n wpId).fwd 1) 0 ⟨hprev.1, by have := ih.1.base3; omega⟩ trivial (Nat.le_refl 0)
    rcases c1 : addGateBF ds (.cat (wps.getD n wpId).fwd 1) 0 with ⟨ds1, nf⟩; rw [c1] at h1; dsimp only at h1 ⊢
    have h2 := addGateBF_pres h1.1 (.cat 2 (wps.getD n wpId).bwd) 0 ⟨by have := h1.1.base3; omega, Nat.lt_of_lt_of_le hprev.2 (by omega)⟩ trivial (Nat.le_refl 0)
    rcases c2 : addGateBF ds1 (.cat 2 (wps.getD n wpId).bwd) 0 with ⟨ds2, nb⟩; rw [c2] at h2; dsimp only at h2 ⊢
    refine ⟨h2.1, by omega, by simp [ih.2.2.1], fun wp hwp => ?_⟩
    rcases List.mem_append.mp hwp with hmem | hsing
    · exact wpInBounds_mono (ih.2.2.2 wp hmem) (by omega)
    · rcases List.mem_singleton.mp hsing with rfl; exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- Complete structural invariant of a reachable `BFEmittingOpNet`. -/
structure BFOpNetInv (st : BFEmittingOpNet) : Prop where
  dagInv  : BFDagCDInv ⟨st.dag, st.commDepths⟩ st.commCount
  qLen    : st.queries.length = st.commCount
  qValid  : QueriesValid st.dag.length st.queries
  nodesOK : ∀ nd ∈ st.nodes, WirePairInBounds st.dag.length nd.fanPair
  wiresOK : ∀ e ∈ st.wires, WirePairInBounds st.dag.length e.wirePair
private theorem wireVarUsesBF_inBounds {S : Nat} {ladder : List WirePair}
    (h3 : 3 ≤ S) (hlad : ∀ wp ∈ ladder, WirePairInBounds S wp) :
    ∀ (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : BFCompileState), (∀ nd ∈ st.nodes, WirePairInBounds S nd.fanPair) →
      (∀ e ∈ st.wires, WirePairInBounds S e.wirePair) →
      (∀ nd ∈ (wireVarUsesBF ladder srcEp uses st).nodes, WirePairInBounds S nd.fanPair) ∧
      (∀ e ∈ (wireVarUsesBF ladder srcEp uses st).wires, WirePairInBounds S e.wirePair)
  | srcEp, [], st, hn, hw => by
    unfold wireVarUsesBF BFCompileState.addNode BFCompileState.addWire; dsimp only
    exact ⟨fun nd hnd => by rcases List.mem_cons.mp hnd with rfl | hm; exact wpId_inBounds h3; exact hn nd hm,
           fun e he => by rcases List.mem_cons.mp he with rfl | hm; exact wpId_inBounds h3; exact hw e hm⟩
  | srcEp, [(ep, k)], st, hn, hw => by
    unfold wireVarUsesBF BFCompileState.addWire; dsimp only
    refine ⟨hn, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hm
    · simp only [List.getD]; cases hg : ladder[k]? with | none => exact wpId_inBounds h3 | some wp => exact hlad wp (List.mem_of_getElem? hg)
    · exact hw e hm
  | srcEp, (ep1, k1) :: u2 :: rest, st, hn, hw => by
    unfold wireVarUsesBF; dsimp only; apply wireVarUsesBF_inBounds h3 hlad
    · intro nd hnd; unfold BFCompileState.addWire BFCompileState.addNode at hnd; dsimp only at hnd
      rcases List.mem_cons.mp hnd with rfl | hm; exact wpId_inBounds h3; exact hn nd hm
    · intro e he; unfold BFCompileState.addWire BFCompileState.addNode at he; dsimp only at he
      rcases List.mem_cons.mp he with rfl | h1
      · simp only [List.getD]; cases hg : ladder[k1]? with | none => exact wpId_inBounds h3 | some wp => exact hlad wp (List.mem_of_getElem? hg)
      · rcases List.mem_cons.mp h1 with rfl | h2; exact wpId_inBounds h3; exact hw e h2
private theorem compileBFRec_inBounds {S : Nat} {ladder : List WirePair}
    (h3 : 3 ≤ S) (hlad : ∀ wp ∈ ladder, WirePairInBounds S wp) :
    ∀ (t : UTLC) (st : BFCompileState), (∀ nd ∈ st.nodes, WirePairInBounds S nd.fanPair) → (∀ e ∈ st.wires, WirePairInBounds S e.wirePair) →
      let r := compileBFRec ladder t st
      (∀ ep wp, r.1 = .port ep wp → WirePairInBounds S wp) ∧
      (∀ nd ∈ r.2.2.nodes, WirePairInBounds S nd.fanPair) ∧
      (∀ e ∈ r.2.2.wires, WirePairInBounds S e.wirePair)
  | .var _, _, hn, hw => ⟨(fun _ _ h => by cases h), hn, hw⟩
  | .lam body, st, hn, hw => by
    unfold compileBFRec; dsimp only
    have hn1 : ∀ nd ∈ (st.addNode (.posTag .lam) 0).1.nodes, WirePairInBounds S nd.fanPair := fun nd hnd => by
      unfold BFCompileState.addNode at hnd; rcases List.mem_cons.mp hnd with rfl | hm; exact wpId_inBounds h3; exact hn nd hm
    have ih := compileBFRec_inBounds h3 hlad body (st.addNode (.posTag .lam) 0).1 hn1 hw
    rcases cr : compileBFRec ladder body (st.addNode (.posTag .lam) 0).1 with ⟨bp, benv, st2⟩
    rw [cr] at ih; dsimp only at ih ⊢
    cases bp with
    | var _ =>
      exact ⟨(fun _ _ h => by cases h; exact wpId_inBounds h3), (wireVarUsesBF_inBounds h3 hlad _ _ _ ih.2.1 ih.2.2).1,
        (wireVarUsesBF_inBounds h3 hlad _ _ _ ih.2.1 ih.2.2).2⟩
    | port ep wp =>
      let st3 := st2.addWire ep (.node (st.addNode (.posTag .lam) 0).2 .p2) wp; have hn3 : ∀ nd ∈ st3.nodes, WirePairInBounds S nd.fanPair := ih.2.1
      have hw3 : ∀ e ∈ st3.wires, WirePairInBounds S e.wirePair := fun e he => by
        unfold st3 BFCompileState.addWire at he; rcases List.mem_cons.mp he with rfl | hm; exact ih.1 ep wp rfl; exact ih.2.2 e hm
      exact ⟨(fun _ _ h => by cases h; exact wpId_inBounds h3), (wireVarUsesBF_inBounds h3 hlad _ _ st3 hn3 hw3).1,
        (wireVarUsesBF_inBounds h3 hlad _ _ st3 hn3 hw3).2⟩
  | .app fn arg, st, hn, hw => by
    unfold compileBFRec; dsimp only
    have hn1 : ∀ nd ∈ (st.addNode (.negTag .app) 0).1.nodes, WirePairInBounds S nd.fanPair := fun nd hnd => by
      unfold BFCompileState.addNode at hnd; rcases List.mem_cons.mp hnd with rfl | hm; exact wpId_inBounds h3; exact hn nd hm
    have ih1 := compileBFRec_inBounds h3 hlad fn (st.addNode (.negTag .app) 0).1 hn1 hw
    rcases cr1 : compileBFRec ladder fn (st.addNode (.negTag .app) 0).1 with ⟨fp, fenv, st2⟩
    rw [cr1] at ih1; dsimp only at ih1 ⊢
    have ih2 := compileBFRec_inBounds h3 hlad arg st2 ih1.2.1 ih1.2.2; rcases cr2 : compileBFRec ladder arg st2 with ⟨ap, aenv, st3⟩
    rw [cr2] at ih2; dsimp only at ih2 ⊢
    cases fp <;> cases ap <;> dsimp only
    · exact ⟨(fun _ _ h => by cases h; exact wpId_inBounds h3), ih2.2.1, ih2.2.2⟩
    · refine ⟨(fun _ _ h => by cases h; exact wpId_inBounds h3), ih2.2.1, fun e he => ?_⟩
      unfold BFCompileState.addWire at he; rcases List.mem_cons.mp he with rfl | hm; exact ih2.1 _ _ rfl; exact ih2.2.2 e hm
    · refine ⟨(fun _ _ h => by cases h; exact wpId_inBounds h3), ih2.2.1, fun e he => ?_⟩
      unfold BFCompileState.addWire at he; rcases List.mem_cons.mp he with rfl | hm; exact ih1.1 _ _ rfl; exact ih2.2.2 e hm
    · refine ⟨(fun _ _ h => by cases h; exact wpId_inBounds h3), ih2.2.1, fun e he => ?_⟩
      unfold BFCompileState.addWire at he; rcases List.mem_cons.mp he with rfl | h1'; exact ih2.1 _ _ rfl
      rcases List.mem_cons.mp h1' with rfl | hm; exact ih1.1 _ _ rfl; exact ih2.2.2 e hm
theorem translateBFOpNet_inv (ct : ClosedTerm) :
    let st := translateBFOpNet ct
    BFOpNetInv st ∧ st.dag.length = 3 + 2 * ct.term.size ∧ st.commCount = 0 ∧ st.queries = [] := by
  unfold translateBFOpNet; dsimp only; have hl := buildGenxLadderAux_inv ct.term.size
  rcases cl : buildGenxLadderAux ct.term.size with ⟨ds, ladder⟩; rw [cl] at hl; dsimp only at hl ⊢
  have hc := compileBFRec_inBounds hl.1.base3 hl.2.2.2 ct.term ⟨[], [], 0, 1⟩ (fun _ h => nomatch h) (fun _ h => nomatch h)
  rcases cr : compileBFRec ladder ct.term ⟨[], [], 0, 1⟩ with ⟨plug, env, st2⟩; rw [cr] at hc; dsimp only at hc ⊢
  refine ⟨⟨hl.1, rfl, trivial, ?_, ?_⟩, hl.2.1, rfl, rfl⟩
  · cases plug <;> exact hc.2.1
  · cases plug with
    | var _ => exact hc.2.2
    | port ep wp =>
      intro e he; unfold BFCompileState.addWire at he
      rcases List.mem_cons.mp he with rfl | hm; exact hc.1 ep wp rfl; exact hc.2.2 e hm
private theorem mem_of_find?_some {α : Type} {l : List α} {p : α → Bool} {a : α}
    (h : l.find? p = some a) : a ∈ l := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hpx : p x with
    | true => rw [hpx] at h; cases h; exact List.mem_cons_self ..
    | false => rw [hpx] at h; exact List.mem_cons_of_mem _ (ih h)
private theorem contractOneSocketBF_inv {sid cap : Nat} {ds : BFDagState} {ws : List BFOpWire}
    (hd : BFDagCDInv ds cap) (hw : ∀ e ∈ ws, WirePairInBounds ds.dag.length e.wirePair) :
    let res := contractOneSocketBF sid ds ws
    BFDagCDInv res.1 cap ∧ ds.dag.length ≤ res.1.dag.length ∧ res.1.dag.length ≤ ds.dag.length + 2 ∧
    ∀ e ∈ res.2, WirePairInBounds res.1.dag.length e.wirePair := by
  unfold contractOneSocketBF; dsimp only
  cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none => dsimp only; exact ⟨hd, Nat.le_refl _, by omega, fun e he => hw e (List.mem_filter.mp he).1⟩
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none => dsimp only; exact ⟨hd, Nat.le_refl _, by omega, fun e he => hw e (List.mem_filter.mp he).1⟩
    | some e2 =>
      dsimp only
      cases (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) with
      | true => simp only [ite_true]; exact ⟨hd, Nat.le_refl _, by omega, fun e he => hw e (List.mem_filter.mp he).1⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hc := addWirePairCatBF_pres hd (hw e1 (mem_of_find?_some hinc)) (hw e2 (mem_of_find?_some hout))
        rcases c1 : addWirePairCatBF ds e1.wirePair e2.wirePair 0 with ⟨ds', wp⟩; rw [c1] at hc; dsimp only at hc ⊢
        refine ⟨hc.1, by omega, by omega, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact hc.2.2.1
        · exact wpInBounds_mono (hw e (List.mem_filter.mp hrest).1) (by omega)
private theorem contractSockets4BF_inv {cap : Nat} {ds : BFDagState} {ws : List BFOpWire}
    (hd : BFDagCDInv ds cap) (hw : ∀ e ∈ ws, WirePairInBounds ds.dag.length e.wirePair) :
    let res := contractSockets4BF ds ws
    BFDagCDInv res.1 cap ∧ ds.dag.length ≤ res.1.dag.length ∧ res.1.dag.length ≤ ds.dag.length + 8 ∧
    ∀ e ∈ res.2, WirePairInBounds res.1.dag.length e.wirePair := by
  unfold contractSockets4BF; dsimp only; have h0 := contractOneSocketBF_inv (sid := 0) hd hw
  rcases c0 : contractOneSocketBF 0 ds ws with ⟨d0, w0⟩; rw [c0] at h0; dsimp only at h0 ⊢
  have h1 := contractOneSocketBF_inv (sid := 1) h0.1 h0.2.2.2
  rcases c1 : contractOneSocketBF 1 d0 w0 with ⟨d1, w1⟩; rw [c1] at h1; dsimp only at h1 ⊢
  have h2 := contractOneSocketBF_inv (sid := 2) h1.1 h1.2.2.2
  rcases c2 : contractOneSocketBF 2 d1 w1 with ⟨d2, w2⟩; rw [c2] at h2; dsimp only at h2 ⊢
  have h3 := contractOneSocketBF_inv (sid := 3) h2.1 h2.2.2.2
  rcases c3 : contractOneSocketBF 3 d2 w2 with ⟨d3, w3⟩; rw [c3] at h3; dsimp only at h3 ⊢
  exact ⟨h3.1, by omega, by omega, h3.2.2.2⟩
private theorem forall_mem_cons4 {α : Type} {P : α → Prop} {a1 a2 a3 a4 : α} {xs : List α}
    (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) (hr : ∀ x ∈ xs, P x) :
    ∀ x ∈ a1 :: a2 :: a3 :: a4 :: xs, P x := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx; exact h1; rcases List.mem_cons.mp hx with rfl | hx; exact h2
  rcases List.mem_cons.mp hx with rfl | hx; exact h3; rcases List.mem_cons.mp hx with rfl | hx; exact h4; exact hr x hx
private theorem forall_mem_cons8 {α : Type} {P : α → Prop} {a1 a2 a3 a4 a5 a6 a7 a8 : α} {xs : List α}
    (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) (h5 : P a5) (h6 : P a6) (h7 : P a7) (h8 : P a8)
    (hr : ∀ x ∈ xs, P x) : ∀ x ∈ a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: xs, P x :=
  forall_mem_cons4 h1 h2 h3 h4 (forall_mem_cons4 h5 h6 h7 h8 hr)
private theorem mkDupCommBFNodes_ok {S : Nat} {u v : BFOpNode} {pHi : Bool} {wN wP : WirePair}
    {nextId : Nat} {baseNodes : List BFOpNode}
    (hwN : WirePairInBounds S wN) (hwP : WirePairInBounds S wP)
    (hbn : ∀ nd ∈ baseNodes, WirePairInBounds S nd.fanPair) :
    ∀ nd ∈ mkDupCommBFNodes u v pHi wN wP nextId baseNodes, WirePairInBounds S nd.fanPair :=
  forall_mem_cons4 hwN hwN hwP hwP hbn
private theorem mkDupCommBFStep_inv {st : BFEmittingOpNet} {u v : BFOpNode} {w : WirePair}
    {baseNodes : List BFOpNode} {baseWires : List BFOpWire}
    (h : BFOpNetInv st) (hu : WirePairInBounds st.dag.length u.fanPair) (hv : WirePairInBounds st.dag.length v.fanPair)
    (hw : WirePairInBounds st.dag.length w)
    (hbn : ∀ nd ∈ baseNodes, WirePairInBounds st.dag.length nd.fanPair)
    (hbw : ∀ e ∈ baseWires, WirePairInBounds st.dag.length e.wirePair) :
    let res := (mkDupCommBFStep st u v w baseNodes baseWires).1
    BFOpNetInv res ∧ st.dag.length ≤ res.dag.length ∧ res.dag.length ≤ st.dag.length + 8 ∧
    res.commCount = st.commCount + 1 := by
  unfold mkDupCommBFStep; dsimp only; have h1 := addWirePairCatBF_pres h.dagInv hu hw
  rcases c1 : addWirePairCatBF ⟨st.dag, st.commDepths⟩ u.fanPair w 0 with ⟨ds1, uw⟩; rw [c1] at h1; dsimp only at h1 ⊢
  have h2 := addWirePairCatBF_pres_gen (capIn := st.commCount) (extra := 1)
    (bfDagCDInv_cap_mono h1.1 (Nat.le_succ _)) h1.2.2.1 (wpInBounds_mono (wp := v.fanPair.inv) ⟨hv.2, hv.1⟩ (by omega)) (Nat.le_refl _)
    ⟨getD_cd_le h1.1 _, getD_cd_le h1.1 _⟩ ⟨getD_cd_le h1.1 _, getD_cd_le h1.1 _⟩
  rcases c2 : addWirePairCatBF ds1 uw v.fanPair.inv 1 with ⟨ds2, q⟩; rw [c2] at h2; dsimp only at h2 ⊢
  have hcd2 : ∀ i, i < st.dag.length → ds2.commDepths.getD i 0 ≤ st.commCount := fun i hi => by
    rw [h2.2.2.2 i (by omega), h1.2.2.2 i hi]; exact h.dagInv.cdLe i hi
  have h3 := addWirePairCatBF_pres_gen (capIn := st.commCount) (extra := 1) h2.1
    (wpInBounds_mono hv (by omega)) (wpInBounds_mono (wp := w.inv) ⟨hw.2, hw.1⟩ (by omega)) (Nat.le_refl _)
    ⟨hcd2 _ hv.1, hcd2 _ hv.2⟩ ⟨hcd2 _ hw.2, hcd2 _ hw.1⟩
  rcases c3 : addWirePairCatBF ds2 v.fanPair w.inv 1 with ⟨ds3, wN⟩; rw [c3] at h3; dsimp only at h3 ⊢
  have hcd3 : ∀ i, i < st.dag.length → ds3.commDepths.getD i 0 ≤ st.commCount := fun i hi => by
    rw [h3.2.2.2 i (by omega)]; exact hcd2 i hi
  have h4 := addWirePairCatBF_pres_gen (capIn := st.commCount) (extra := 1) h3.1
    (wpInBounds_mono hu (by omega)) (wpInBounds_mono hw (by omega)) (Nat.le_refl _)
    ⟨hcd3 _ hu.1, hcd3 _ hu.2⟩ ⟨hcd3 _ hw.1, hcd3 _ hw.2⟩
  rcases c4 : addWirePairCatBF ds3 u.fanPair w 1 with ⟨ds4, wP⟩; rw [c4] at h4; dsimp only at h4 ⊢
  have hlen4 : ds4.dag.length = st.dag.length + 8 := by omega
  have hlen34 : ds3.dag.length ≤ ds4.dag.length := by omega
  have hlen24 : ds2.dag.length ≤ ds4.dag.length := by omega
  have hlen04 : st.dag.length ≤ ds4.dag.length := by omega
  refine ⟨⟨h4.1, by simp [h.qLen], queriesValid_append_single (queriesValid_mono h.qValid hlen04)
    ⟨Nat.lt_of_lt_of_le h2.2.2.1.1 hlen24, by change Dyad.Lt Dyad.zero Dyad.one; unfold Dyad.Lt Dyad.zero Dyad.one; decide⟩,
    mkDupCommBFNodes_ok (wpInBounds_mono h3.2.2.1 hlen34) h4.2.2.1 (fun nd hm => wpInBounds_mono (hbn nd hm) hlen04),
    forall_mem_cons8 (wpId_inBounds h4.1.base3) (wpId_inBounds h4.1.base3) (wpId_inBounds h4.1.base3) (wpId_inBounds h4.1.base3)
      (wpInBounds_mono hw hlen04) (wpInBounds_mono hw hlen04) (wpInBounds_mono hw hlen04) (wpInBounds_mono hw hlen04)
      (fun e hm => wpInBounds_mono (hbw e hm) hlen04)⟩, hlen04, by omega, rfl⟩
private theorem era2_inv {st : BFEmittingOpNet} {ns : List BFOpNode} {ws : List BFOpWire}
    (h : BFOpNetInv st) (hn : ∀ nd ∈ ns, WirePairInBounds st.dag.length nd.fanPair)
    (hw : ∀ e ∈ ws, WirePairInBounds st.dag.length e.wirePair) :
    BFOpNetInv { st with nodes := ns, wires := ws, nextId := st.nextId + 2 } :=
  ⟨h.dagInv, h.qLen, h.qValid, hn, hw⟩
theorem stepBFOpNet_inv {st : BFEmittingOpNet} (h : BFOpNetInv st) (uid vid : Nat) :
    let res := (stepBFOpNet st uid vid).1
    BFOpNetInv res ∧ st.dag.length ≤ res.dag.length ∧ res.dag.length ≤ st.dag.length + 18 ∧
    st.commCount ≤ res.commCount ∧ res.commCount ≤ st.commCount + 1 := by
  have h1 : let s1 := (stepBFOpStage1 st uid vid).1
      BFOpNetInv s1 ∧ st.dag.length ≤ s1.dag.length ∧ s1.dag.length ≤ st.dag.length + 8 ∧
      st.commCount ≤ s1.commCount ∧ s1.commCount ≤ st.commCount + 1 := by
    unfold stepBFOpStage1; dsimp only
    cases hfu : st.nodes.find? (fun nd => nd.id == uid) with
    | none => dsimp only; exact ⟨h, Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
    | some u =>
      cases hfv : st.nodes.find? (fun nd => nd.id == vid) with
      | none => dsimp only; exact ⟨h, Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
      | some v =>
        cases hfe : st.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
        | none => dsimp only; exact ⟨h, Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
        | some em =>
          dsimp only
          have hu := h.nodesOK u (mem_of_find?_some hfu); have hv := h.nodesOK v (mem_of_find?_some hfv)
          have hw := h.wiresOK em (mem_of_find?_some hfe); have h3 := h.dagInv.base3
          have hbn : ∀ nd ∈ st.nodes.filter (fun nd => nd.id != uid && nd.id != vid), WirePairInBounds st.dag.length nd.fanPair :=
            fun nd hnd => h.nodesOK nd (List.mem_filter.mp hnd).1
          have hbw : ∀ e ∈ (st.wires.filter (fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0))).map
              (fun e => (⟨detachAux4BF uid vid e.src, detachAux4BF uid vid e.dst, e.wirePair⟩ : BFOpWire)),
              WirePairInBounds st.dag.length e.wirePair := fun e he => by
            rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩; exact h.wiresOK e0 (List.mem_filter.mp he0).1
          have h2n : ∀ a b : BFOpNode, WirePairInBounds st.dag.length a.fanPair → WirePairInBounds st.dag.length b.fanPair →
              ∀ nd ∈ a :: b :: st.nodes.filter (fun nd => nd.id != uid && nd.id != vid), WirePairInBounds st.dag.length nd.fanPair := by
            intro a b ha hb nd hnd; rcases List.mem_cons.mp hnd with rfl | h1'; exact ha
            rcases List.mem_cons.mp h1' with rfl | hm; exact hb; exact hbn nd hm
          have h2w : ∀ a b : BFOpWire, WirePairInBounds st.dag.length a.wirePair → WirePairInBounds st.dag.length b.wirePair →
              ∀ e ∈ a :: b :: (st.wires.filter (fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0))).map
                (fun e => (⟨detachAux4BF uid vid e.src, detachAux4BF uid vid e.dst, e.wirePair⟩ : BFOpWire)),
              WirePairInBounds st.dag.length e.wirePair := by
            intro a b ha hb e he; rcases List.mem_cons.mp he with rfl | h1'; exact ha
            rcases List.mem_cons.mp h1' with rfl | hm; exact hb; exact hbw e hm
          cases hu_t : u.tag with
          | negTag _ => dsimp only; exact ⟨h, Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
          | posTag pt =>
            cases hv_t : v.tag with
            | posTag _ => cases pt <;> (dsimp only; exact ⟨h, Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩)
            | negTag nt =>
              cases pt <;> cases nt <;> dsimp only
              · have hb := addWirePairBetaFreeBF_pres h.dagInv hw; rcases cb : addWirePairBetaFreeBF ⟨st.dag, st.commDepths⟩ em.wirePair with ⟨ds1, br⟩
                rw [cb] at hb; dsimp only at hb ⊢
                have hle : st.dag.length ≤ ds1.dag.length := by omega
                have hle8 : ds1.dag.length ≤ st.dag.length + 8 := by omega
                refine ⟨⟨hb.1, h.qLen, queriesValid_mono h.qValid hle, fun nd hnd => wpInBounds_mono (hbn nd hnd) hle, fun e he => ?_⟩,
                  hle, hle8, Nat.le_refl _, by omega⟩
                rcases List.mem_cons.mp he with rfl | h1'; exact ⟨hb.2.2.2, hb.2.2.1⟩
                rcases List.mem_cons.mp h1' with rfl | hm; exact hb.2.2
                exact wpInBounds_mono (hbw e hm) hle
              · have hl := addWirePairDupLamFanBF_pres h.dagInv hv hw; rcases cl : addWirePairDupLamFanBF ⟨st.dag, st.commDepths⟩ v.fanPair em.wirePair with ⟨ds1, wNew⟩
                rw [cl] at hl; dsimp only at hl ⊢
                have hle : st.dag.length ≤ ds1.dag.length := by omega
                have hle8 : ds1.dag.length ≤ st.dag.length + 8 := by omega
                have hi3 := wpId_inBounds hl.1.base3; have hw1 := wpInBounds_mono hw hle
                exact ⟨⟨hl.1, h.qLen, queriesValid_mono h.qValid hle,
                  forall_mem_cons4 hi3 hi3 hl.2.2 hl.2.2 (fun nd hm => wpInBounds_mono (hbn nd hm) hle),
                  forall_mem_cons8 hw1 hw1 hi3 hi3 hi3 hi3 hi3 hi3 (fun e hm => wpInBounds_mono (hbw e hm) hle)⟩,
                  hle, hle8, Nat.le_refl _, by omega⟩
              · exact ⟨era2_inv h (h2n _ _ (wpId_inBounds h3) (wpId_inBounds h3)) (h2w _ _ (wpId_inBounds h3) (wpId_inBounds h3)),
                  Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
              · have hc := addWirePairCatBF_pres h.dagInv hu hw; rcases cc : addWirePairCatBF ⟨st.dag, st.commDepths⟩ u.fanPair em.wirePair 0 with ⟨ds1, wNew⟩
                rw [cc] at hc; dsimp only at hc ⊢
                have hle : st.dag.length ≤ ds1.dag.length := by omega
                have hle8 : ds1.dag.length ≤ st.dag.length + 8 := by omega
                have hi3 := wpId_inBounds hc.1.base3; have hw1 := wpInBounds_mono hw hle
                exact ⟨⟨hc.1, h.qLen, queriesValid_mono h.qValid hle,
                  forall_mem_cons4 hi3 hi3 hc.2.2.1 hc.2.2.1 (fun nd hm => wpInBounds_mono (hbn nd hm) hle),
                  forall_mem_cons8 hw1 hw1 hi3 hi3 hi3 hi3 hi3 hi3 (fun e hm => wpInBounds_mono (hbw e hm) hle)⟩,
                  hle, hle8, Nat.le_refl _, by omega⟩
              · by_cases hann : (u.origin == v.origin && u.refl == v.refl) = true
                · rw [if_pos hann]; dsimp only
                  exact ⟨⟨h.dagInv, h.qLen, h.qValid, hbn, h2w _ _ hw hw⟩, Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
                · rw [if_neg hann]; have hcm := mkDupCommBFStep_inv h hu hv hw hbn hbw
                  exact ⟨hcm.1, hcm.2.1, hcm.2.2.1, by omega, by omega⟩
              · exact ⟨era2_inv h (h2n _ _ (wpId_inBounds h3) (wpId_inBounds h3)) (h2w _ _ (wpId_inBounds h3) (wpId_inBounds h3)),
                  Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
              · exact ⟨era2_inv h (h2n _ _ (wpId_inBounds h3) (wpId_inBounds h3)) (h2w _ _ (wpId_inBounds h3) (wpId_inBounds h3)),
                  Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
              · exact ⟨era2_inv h (h2n _ _ (wpId_inBounds h3) (wpId_inBounds h3)) (h2w _ _ (wpId_inBounds h3) (wpId_inBounds h3)),
                  Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
              · exact ⟨⟨h.dagInv, h.qLen, h.qValid, hbn, hbw⟩, Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
  unfold stepBFOpNet; dsimp only
  rcases c1 : stepBFOpStage1 st uid vid with ⟨st1, pn⟩; rw [c1] at h1; dsimp only at h1 ⊢
  have h2 := contractSockets4BF_inv h1.1.dagInv h1.1.wiresOK
  rcases c2 : contractSockets4BF ⟨st1.dag, st1.commDepths⟩ st1.wires with ⟨ds2, ws2⟩; rw [c2] at h2; dsimp only at h2 ⊢
  have hlen12 : st.dag.length ≤ ds2.dag.length := by omega
  have hlen18 : ds2.dag.length ≤ st.dag.length + 18 := by omega
  exact ⟨⟨h2.1, h1.1.qLen, queriesValid_mono h1.1.qValid h2.2.1, fun nd hnd => wpInBounds_mono (h1.1.nodesOK nd hnd) h2.2.1, h2.2.2.2⟩,
    hlen12, hlen18, h1.2.2.2.1, h1.2.2.2.2⟩
theorem runBFOpSched_inv : ∀ (sched : List (Nat × Nat)) (st : BFEmittingOpNet), BFOpNetInv st →
    let res := (runBFOpSched st sched).1
    BFOpNetInv res ∧ res.dag.length ≤ st.dag.length + 18 * sched.length ∧
    res.commCount ≤ st.commCount + sched.length
  | [], st, h => by dsimp only [runBFOpSched]; exact ⟨h, by simp only [List.length_nil]; omega, by simp only [List.length_nil]; omega⟩
  | (uid, vid) :: rest, st, h => by
    unfold runBFOpSched; dsimp only; have h1 := stepBFOpNet_inv h uid vid
    rcases c1 : stepBFOpNet st uid vid with ⟨st1, pn⟩; rw [c1] at h1; dsimp only at h1 ⊢
    have h2 := runBFOpSched_inv rest st1 h1.1
    rcases c2 : runBFOpSched st1 rest with ⟨stF, pns⟩; rw [c2] at h2; dsimp only at h2 ⊢
    simp only [List.length_cons]
    exact ⟨h2.1, by omega, by omega⟩

-- ---------------------------------------------------------------------------
-- 4.2 HEADLINE THEOREM 4 (`theorem_bf_opNet_zeroComm_and_kComm_width_bound`)
-- ---------------------------------------------------------------------------

/-- **HEADLINE THEOREM 4 (`theorem_bf_opNet_zeroComm_and_kComm_width_bound`)**:
    Exact operational bridge from ALL closed UTLC terms `ct` and ALL 9-rule `BF` `OpNet` schedules
    `sched` to unconditional `0`-`COMM` AND bounded-`COMM`/bounded-reversal `W_online` & `66C` `DetPolyRAM`:
    - **Emission Invariants**: EVERY reachable `BF` `OpNet` trace emits a `DAGWF`, `InBFMonotoneSyntax`
      `CompDAG` of size `S ≤ 3 + 2n + 18u`, with `commDepth g ≤ res.commCount ≤ u` and `res.queries.length = res.commCount`.
    - **Part A (Unconditional ALL Closed UTLC, `0`-`COMM`, NO `PrefixSafe`)**:
      `res.commCount = 0` ⇒ `res.queries = []`, `∀ g < S, commDepth g = 0`, `W_online = 0`,
      `totalMisses = 0`, `totalCalls = 0`, direct `66C` `O((n+u+1)^4)` & cubic-polylog `DetPolyRAM`,
      PLUS ANY additional monotone (`gateRevDepth = 0`) query batch `qs` satisfies `W_online ≤ qs.length * (S * (2S + 1) + 1)`!
    - **Part B (Unconditional ALL Closed UTLC, `≤ k` `COMM` Events & Reversal Depth `≤ r`)**:
      `res.commCount ≤ k` and `∀ q ∈ res.queries, gateRevDepth res.dag q.1 ≤ r` ⇒
      `W_online ≤ k * 2^r * (S * (2S + 1) + 1)` AND direct `66C` `DetPolyRAM` for constant `r = O(1)` (`O((n+u+1)^12)`)
      AND logarithmic `r ≤ c * L` (`2^L ≤ n + u + 1`, `O((n+u+1)^(4*(c+3)))`)! -/
theorem theorem_bf_opNet_zeroComm_and_kComm_width_bound
    (ct : ClosedTerm) (sched : List (Nat × Nat)) (C0 C_grand : Nat) :
    let n := ct.term.size; let u := sched.length; let res := (runBFOpSched (translateBFOpNet ct) sched).1; let S := res.dag.length
    let qRes := runDAGQueries res.dag C0 emptyCache res.queries
    DAGWF res.dag ∧
    InBFMonotoneSyntax res.dag ∧
    S ≤ 3 + 2 * n + 18 * u ∧
    res.commDepths.length = S ∧
    (∀ g, g < S → res.commDepths.getD g 0 ≤ res.commCount) ∧
    res.queries.length = res.commCount ∧
    res.commCount ≤ u ∧
    QueriesValid S res.queries ∧
    OutputsSound res.dag res.queries qRes.outputs ∧
    (res.commCount = 0 → res.queries = [] ∧ (∀ g, g < S → res.commDepths.getD g 0 = 0) ∧ maxWidth qRes.cache S = 0 ∧
      qRes.totalMisses = 0 ∧
      qRes.totalCalls = 0 ∧
      onlineGrandBound66C C_grand n u (maxWidth qRes.cache S) ≤ C_grand * (n + u + 1) ^ 4 ∧
      onlineCubicPolylogBound66C C_grand n u (maxWidth qRes.cache S) ≤ C_grand * (n + u + 1) ^ 3 * (natLog2 (n + u + 1) + 1) ^ 4 ∧
      (∀ qs : List (Nat × Dyad), QueriesValid S qs → (∀ q ∈ qs, gateRevDepth res.dag q.1 = 0) →
        maxWidth (runDAGQueries res.dag C0 emptyCache qs).cache S ≤ qs.length * (S * (2 * S + 1) + 1))) ∧
    (∀ k r : Nat, res.commCount ≤ k → (∀ q ∈ res.queries, gateRevDepth res.dag q.1 ≤ r) → res.queries.length ≤ k ∧ (∀ g, g < S → res.commDepths.getD g 0 ≤ k) ∧
      maxWidth qRes.cache S ≤ k * 2 ^ r * (S * (2 * S + 1) + 1) ∧
      onlineGrandBound66C C_grand n u (maxWidth qRes.cache S) ≤ C_grand * (18 * 2 ^ r * (3 * 18 ^ 2 + 1) + 1) ^ 4 * (n + u + 1) ^ 12 ∧
      (∀ c L : Nat, r ≤ c * L → 2 ^ L ≤ n + u + 1 → onlineGrandBound66C C_grand n u (maxWidth qRes.cache S) ≤
          C_grand * (18 * (3 * 18 ^ 2 + 1) + 1) ^ 4 * (n + u + 1) ^ (4 * (c + 3)))) := by
  dsimp only; have htr := translateBFOpNet_inv ct; have hrun := runBFOpSched_inv sched (translateBFOpNet ct) htr.1; rcases htr with ⟨_, hlen0, hcc0, _⟩
  rcases hrun with ⟨hinv, hlenS, hccU⟩; rw [hlen0] at hlenS; rw [hcc0, Nat.zero_add] at hccU
  have hqsp := runDAGQueries_spec hinv.dagInv.wf C0 _ emptyCache hinv.qValid (cacheSound_empty _) cacheNoDup_empty
  refine ⟨hinv.dagInv.wf, hinv.dagInv.syntaxOK, hlenS, hinv.dagInv.cdLen, hinv.dagInv.cdLe, hinv.qLen, hccU, hinv.qValid, hqsp.1, ?_, ?_⟩
  · intro h0
    have hqnil : (runBFOpSched (translateBFOpNet ct) sched).1.queries = [] := List.eq_nil_of_length_eq_zero (by rw [hinv.qLen, h0])
    have hcd0 : ∀ g, g < (runBFOpSched (translateBFOpNet ct) sched).1.dag.length →
        (runBFOpSched (translateBFOpNet ct) sched).1.commDepths.getD g 0 = 0 := fun g hg => by
      have hle := hinv.dagInv.cdLe g hg; dsimp only at hle; omega
    have hmw0 : maxWidth (runDAGQueries (runBFOpSched (translateBFOpNet ct) sched).1.dag C0 emptyCache (runBFOpSched (translateBFOpNet ct) sched).1.queries).cache
        (runBFOpSched (translateBFOpNet ct) sched).1.dag.length = 0 := by
      rw [hqnil]; unfold runDAGQueries; dsimp only; exact maxWidth_empty _
    have hm0 : (runDAGQueries (runBFOpSched (translateBFOpNet ct) sched).1.dag C0 emptyCache
        (runBFOpSched (translateBFOpNet ct) sched).1.queries).totalMisses = 0 := by rw [hqnil]; rfl
    have hc0 : (runDAGQueries (runBFOpSched (translateBFOpNet ct) sched).1.dag C0 emptyCache
        (runBFOpSched (translateBFOpNet ct) sched).1.queries).totalCalls = 0 := by rw [hqnil]; rfl
    refine ⟨hqnil, hcd0, hmw0, hm0, hc0, ?_, ?_, fun qs hqsv hqr0 => ?_⟩
    · rw [hmw0]; unfold onlineGrandBound66C; rw [Nat.add_zero]; exact Nat.le_refl _
    · rw [hmw0]; unfold onlineCubicPolylogBound66C; rw [Nat.add_zero]; exact Nat.le_refl _
    · have hbd := runDAGQueries_revDepth_width_bound hinv.dagInv.wf C0 0 qs emptyCache hqsv
        (fun q hq => by rw [hqr0 q hq]; exact Nat.le_refl 0) (cacheSound_empty _) cacheNoDup_empty (cacheMonoPieceInv_empty _)
      exact maxWidth_le_of_all_le _ _ _ (fun v hv => by
        have h := hbd.1 v hv; dsimp only [emptyCache] at h; rw [Nat.pow_zero, Nat.mul_one, List.length_nil] at h; omega)
  · intro k r hck hqr; have h66 := theorem_revDepth_to_66C_detPolyRAM (runBFOpSched (translateBFOpNet ct) sched).1.dag hinv.dagInv.wf C0
      (runBFOpSched (translateBFOpNet ct) sched).1.queries hinv.qValid ct.term.size sched.length 18 C_grand r
      (by omega) (by rw [hinv.qLen]; omega) hqr
    have hW_k : maxWidth (runDAGQueries (runBFOpSched (translateBFOpNet ct) sched).1.dag C0 emptyCache (runBFOpSched (translateBFOpNet ct) sched).1.queries).cache
        (runBFOpSched (translateBFOpNet ct) sched).1.dag.length ≤
        k * 2 ^ r * ((runBFOpSched (translateBFOpNet ct) sched).1.dag.length * (2 * (runBFOpSched (translateBFOpNet ct) sched).1.dag.length + 1) + 1) :=
      Nat.le_trans h66.2.1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (2 ^ r) (by rw [hinv.qLen]; exact hck)))
    refine ⟨by rw [hinv.qLen]; exact hck, fun g hg => Nat.le_trans (hinv.dagInv.cdLe g hg) hck,
      hW_k, h66.2.2.2.2.1, fun c L hRL h2L => (h66.2.2.2.2.2 c L hRL h2L).2⟩

-- =============================================================================
-- SECTION 5: Zero-Postulate (`by decide +kernel`) Operational Witnesses &
--            Grand Master Capstone (`track67b5_reachable_bf_fslp_structure_master`)
-- =============================================================================
def utlcI  : UTLC := .lam (.var 0)
def utlcK  : UTLC := .lam (.lam (.var 1))
def utlcD  : UTLC := .lam (.app (.var 0) (.var 0))
def utlcC2 : UTLC := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def ctC2II   : ClosedTerm := ⟨.app (.app utlcC2 utlcI) utlcI, by decide⟩
def ctDKI    : ClosedTerm := ⟨.app utlcD (.app utlcK utlcI), by decide⟩
def ctC2DI   : ClosedTerm := ⟨.app (.app utlcC2 utlcD) utlcI, by decide⟩
def ctC2C2DI : ClosedTerm := ⟨.app (.app utlcC2 (.app utlcC2 utlcD)) utlcI, by decide⟩
def schedC2II   : List (Nat × Nat) := [(2,1),(3,0),(7,6),(10,5),(9,4),(11,12)]
def schedDKI    : List (Nat × Nat) := [(5,4),(1,0),(6,3),(9,2),(8,12),(15,16),(11,7),(10,17),(14,20),(21,22),(19,18)]
def schedC2DI   : List (Nat × Nat) := [(2,1),(3,0),(7,6),(12,5),(11,4),(13,9),(17,8),(22,14),(18,21),(10,16),(23,20),(25,26),(24,15),(27,19),(29,30)]
def schedC2C2DI16 : List (Nat × Nat) := [(8,7),(13,12),(18,11),(17,10),(19,15),(23,14),(28,20),(24,27),(2,1),(3,0),(9,6),(30,5),(29,4), (31,22),(35,26),(40,21)]

/-- `k`-level `ExpMono` (`2^k`-path `genx` doubling) & `ContMono` (`2^k`-path `bfBridge` doubling) diamonds. -/
def expDiamondDAG : Nat → List DAGGate
  | 0 => [.id, .genx]
  | k + 1 => expDiamondDAG k ++ [.cat (k + 1) (k + 1)]
def contDiamondDAG : Nat → List DAGGate
  | 0 => [.id, .bfBridge 0]
  | k + 1 => contDiamondDAG k ++ [.cat (k + 1) (k + 1)]
private structure TraceSummary where
  dagLen  : Nat
  comms   : Nat
  qLen    : Nat
  anns    : Nat
  nNodes  : Nat
  maxCD   : Nat
  qRevs   : List Nat
  wVal    : Nat
  deriving DecidableEq
private def evalTraceSummary (ct : ClosedTerm) (sched : List (Nat × Nat))
    (doRev doW : Bool) : TraceSummary :=
  match runBFOpSched (translateBFOpNet ct) sched with
  | (st, pns) =>
    let revs := if doRev then let tbl := gatePolRevTable st.dag; st.queries.map (fun q => (tbl.getD q.1 (.both, 0)).2) else []
    let w := if doW then maxWidth (runDAGQueries st.dag 0 emptyCache st.queries).cache st.dag.length else 0
    ⟨st.dag.length, st.commCount, st.queries.length, (pns.filter (· == some .ann)).length, st.nodes.length, st.commDepths.foldl Nat.max 0, revs, w⟩
private theorem witness_c2ii_sum :
    evalTraceSummary ctC2II schedC2II false true = ⟨95, 0, 0, 1, 1, 0, [], 0⟩ := by decide +kernel
private theorem witness_dki_sum :
    evalTraceSummary ctDKI schedDKI false true = ⟨106, 0, 0, 1, 1, 0, [], 0⟩ := by decide +kernel

/-- **WITNESS 1 (`∅` postulates, `by decide +kernel`)**: Concrete `0`-`COMM` closed-UTLC `BF` `OpNet` traces:
    - `C2 I I`: `6` steps, `0` comms, `1` ann, `dag=95`, `maxCD=0`, `W_online=0`, reduces to `1` node (`I`)!
    - `D (K I)` (exercises `era` rules!): `11` steps, `0` comms, `1` ann, `dag=106`, `maxCD=0`, `W_online=0`, reduces to `1` node (`I`)! -/
theorem witness_zeroComm_bf_opNet_C2II_and_DKI :
    (let r := runBFOpSched (translateBFOpNet ctC2II) schedC2II; r.1.dag.length = 95 ∧ r.1.commCount = 0 ∧ r.1.queries.length = 0 ∧
     (r.2.filter (· == some .ann)).length = 1 ∧ r.1.nodes.length = 1 ∧
     r.1.commDepths.foldl Nat.max 0 = 0 ∧
     maxWidth (runDAGQueries r.1.dag 0 emptyCache r.1.queries).cache r.1.dag.length = 0) ∧
    (let r := runBFOpSched (translateBFOpNet ctDKI) schedDKI; r.1.dag.length = 106 ∧ r.1.commCount = 0 ∧ r.1.queries.length = 0 ∧
     (r.2.filter (· == some .ann)).length = 1 ∧ r.1.nodes.length = 1 ∧
     r.1.commDepths.foldl Nat.max 0 = 0 ∧
     maxWidth (runDAGQueries r.1.dag 0 emptyCache r.1.queries).cache r.1.dag.length = 0) := by
  constructor
  · have h := witness_c2ii_sum; unfold evalTraceSummary at h
    cases hEq : runBFOpSched (translateBFOpNet ctC2II) schedC2II with
    | mk st pns =>
      rw [hEq] at h
      exact ⟨congrArg TraceSummary.dagLen h, congrArg TraceSummary.comms h, congrArg TraceSummary.qLen h,
        congrArg TraceSummary.anns h, congrArg TraceSummary.nNodes h, congrArg TraceSummary.maxCD h,
        congrArg TraceSummary.wVal h⟩
  · have h := witness_dki_sum; unfold evalTraceSummary at h
    cases hEq : runBFOpSched (translateBFOpNet ctDKI) schedDKI with
    | mk st pns =>
      rw [hEq] at h
      exact ⟨congrArg TraceSummary.dagLen h, congrArg TraceSummary.comms h, congrArg TraceSummary.qLen h,
        congrArg TraceSummary.anns h, congrArg TraceSummary.nNodes h, congrArg TraceSummary.maxCD h,
        congrArg TraceSummary.wVal h⟩

/-- **WITNESS 2 (`∅` postulates, `by decide +kernel`)**: `k = 5` (`32`-path!) `ExpMono` & `ContMono`
    `bfBridge` diamonds both have `gateRevDepth = 0` and collapse to `W_online ≤ 4` (vs `32` paths)! -/
theorem witness_expMono_and_contMono_diamond_collapse :
    (let d := expDiamondDAG 5; gateRevDepth d 6 = 0 ∧ isExpMonoAux d 7 6 = true ∧
     maxWidth (runDAGQueries d 0 emptyCache [(6, Dyad.one), (6, ⟨1, 2⟩)]).cache d.length ≤ 4) ∧
    (let d := contDiamondDAG 5; gateRevDepth d 6 = 0 ∧ isContMonoAux d 7 6 = true ∧
     maxWidth (runDAGQueries d 0 emptyCache [(6, Dyad.ofNat 5), (6, Dyad.one)]).cache d.length ≤ 4) := by decide +kernel
private theorem witness_c2di_sum :
    evalTraceSummary ctC2DI schedC2DI true true = ⟨199, 1, 1, 4, 1, 1, [3], 1⟩ := by decide +kernel

/-- **WITNESS 3A (`∅` postulates, `by decide +kernel`)**: Concrete `1`-`COMM` closed-UTLC `BF` `OpNet` trace
    `C2 D I`: `15` steps, `1` comm, `4` anns, `dag=199`, `maxCD=1`, `q_revs=[3]`, `rem_nodes=1`, exact `W_online=1`! -/
theorem witness_comm1_bf_opNet_C2DI :
    let r := runBFOpSched (translateBFOpNet ctC2DI) schedC2DI
    r.1.dag.length = 199 ∧ r.1.commCount = 1 ∧ r.1.queries.length = 1 ∧
    (r.2.filter (· == some .ann)).length = 4 ∧ r.1.nodes.length = 1 ∧
    r.1.commDepths.foldl Nat.max 0 = 1 ∧
    r.1.queries.map (fun q => gateRevDepthFast r.1.dag q.1) = [3] ∧
    maxWidth (runDAGQueries r.1.dag 0 emptyCache r.1.queries).cache r.1.dag.length = 1 := by
  have h := witness_c2di_sum; unfold evalTraceSummary at h
  cases hEq : runBFOpSched (translateBFOpNet ctC2DI) schedC2DI with
  | mk st pns =>
    rw [hEq] at h
    exact ⟨congrArg TraceSummary.dagLen h, congrArg TraceSummary.comms h, congrArg TraceSummary.qLen h,
      congrArg TraceSummary.anns h, congrArg TraceSummary.nNodes h, congrArg TraceSummary.maxCD h,
      congrArg TraceSummary.qRevs h, congrArg TraceSummary.wVal h⟩
private theorem witness_c2c2di_sum :
    evalTraceSummary ctC2C2DI schedC2C2DI16 true true = ⟨238, 3, 3, 2, 13, 2, [3, 7, 9], 2⟩ := by decide +kernel

/-- **WITNESS 3B (`∅` postulates, `by decide +kernel`)**: Concrete nested `3`-`COMM` closed-UTLC `BF` `OpNet`
    trace `C2 (C2 D) I` (`16`-step prefix through all 3 nested `COMM` events!):
    `dag=238`, `3` comms, `3` queries, `2` anns, `maxCD=2`, `q_revs=[3, 7, 9]`, exact `W_online=2`! -/
theorem witness_comm3_bf_opNet_C2C2DI :
    let r := runBFOpSched (translateBFOpNet ctC2C2DI) schedC2C2DI16
    r.1.dag.length = 238 ∧ r.1.commCount = 3 ∧ r.1.queries.length = 3 ∧
    (r.2.filter (· == some .ann)).length = 2 ∧ r.1.nodes.length = 13 ∧
    r.1.commDepths.foldl Nat.max 0 = 2 ∧
    r.1.queries.map (fun q => gateRevDepthFast r.1.dag q.1) = [3, 7, 9] ∧
    maxWidth (runDAGQueries r.1.dag 0 emptyCache r.1.queries).cache r.1.dag.length = 2 := by
  have h := witness_c2c2di_sum; unfold evalTraceSummary at h
  cases hEq : runBFOpSched (translateBFOpNet ctC2C2DI) schedC2C2DI16 with
  | mk st pns =>
    rw [hEq] at h
    exact ⟨congrArg TraceSummary.dagLen h, congrArg TraceSummary.comms h, congrArg TraceSummary.qLen h,
      congrArg TraceSummary.anns h, congrArg TraceSummary.nNodes h, congrArg TraceSummary.maxCD h,
      congrArg TraceSummary.qRevs h, congrArg TraceSummary.wVal h⟩

/-- **WITNESS 4 (`∅` postulates, `by decide +kernel`)**: Sharp `[证伪]` witness `bfGrammarCascadingDAG 4`:
    `37` gates strictly in `{.id, .genx, .lift, .bfBridge, .cat}` (ZERO `.genX`, ZERO `.nbBridge`),
    single query `Q = 1` at `x = 1` forcing exact width `16 = 2 ^ 4` at `bfCascComb 4 4`! -/
theorem witness_bfGrammarCascadingDAG_k4_W16_at_x1 :
    let dag := bfGrammarCascadingDAG 4; let res := runDAGQueries dag 0 emptyCache [(bfCascRoot 4, Dyad.one)]
    dag.length = 37 ∧
    (dag.all fun g => match g with | .genX | .nbBridge _ => false | _ => true) = true ∧
    (res.cache (bfCascComb 4 4)).length = 16 ∧
    16 ≤ maxWidth res.cache dag.length := by decide +kernel

/-- **GRAND MASTER CAPSTONE (`track67b5_reachable_bf_fslp_structure_master`)**:
    Unifies ALL 5 Track 67B5 theorems & all 5 zero-postulate witnesses with 100% constructive
    `Init`-only Lean `4.24.0` proofs:
    1. Unconditional `ExpMono` (`S*(2S+1)`) & `ContMono` (`S*(S+3)`) quadratic single-query collapse.
    2. Sharp `[证伪]` separation: unconstrained `{id, genx, lift, bfBridge, cat}` hits `W_online ≥ 2^k` at `Q=1, x=1`.
    3. Exact `gateRevDepth` width theorem (`Q * 2^R * (S*(2S+1)+1)`) + `66C` degree-`12` / degree-`4(c+3)` `DetPolyRAM`.
    4. Exact 9-rule concrete `BF` `OpNet` operational emission + unconditional `0`-`COMM` & bounded-`COMM`/bounded-reversal `DetPolyRAM`.
    5. All 5 zero-postulate (`∅`) operational trace & counterexample witnesses. -/
theorem track67b5_reachable_bf_fslp_structure_master :
    (∀ (dag : List DAGGate) (_ : DAGWF dag) (C0 r v : Nat) (c : DAGCache) (x : Dyad), r < dag.length → Dyad.Lt Dyad.zero x → IsExpMonoGate dag r →
      CacheSound dag c → CacheNoDup c → CacheMonoPieceInv dag c → v < dag.length →
      ((evalGate dag C0 (r + 1) c r x).cache v).length - (c v).length ≤ dag.length * (2 * dag.length + 1)) ∧
    (∀ (dag : List DAGGate) (_ : DAGWF dag) (C0 r v : Nat) (c : DAGCache) (x : Dyad), r < dag.length → Dyad.Lt Dyad.zero x → IsContMonoGate dag r →
      CacheSound dag c → CacheNoDup c → CacheMonoPieceInv dag c → v < dag.length →
      ((evalGate dag C0 (r + 1) c r x).cache v).length - (c v).length ≤ dag.length * (dag.length + 3)) ∧
    (∀ k C0 : Nat,
      let dag := bfGrammarCascadingDAG k; let res := runDAGQueries dag C0 emptyCache [(bfCascRoot k, Dyad.one)]
      DAGWF dag ∧ InBFMonotoneSyntax dag ∧ dag.length = 6 * k + 13 ∧
      2 ^ k ≤ (res.cache (bfCascComb k k)).length ∧ 2 ^ k ≤ maxWidth res.cache dag.length) ∧
    (∀ (ct : ClosedTerm) (sched : List (Nat × Nat)) (C0 C_grand : Nat),
      let n := ct.term.size; let u := sched.length; let res := (runBFOpSched (translateBFOpNet ct) sched).1
      let S := res.dag.length; let qRes := runDAGQueries res.dag C0 emptyCache res.queries
      DAGWF res.dag ∧ InBFMonotoneSyntax res.dag ∧ S ≤ 3 + 2 * n + 18 * u ∧
      (∀ g, g < S → res.commDepths.getD g 0 ≤ res.commCount) ∧
      (res.commCount = 0 → maxWidth qRes.cache S = 0 ∧ onlineGrandBound66C C_grand n u (maxWidth qRes.cache S) ≤ C_grand * (n + u + 1) ^ 4) ∧
      (∀ k r : Nat, res.commCount ≤ k → (∀ q ∈ res.queries, gateRevDepth res.dag q.1 ≤ r) → maxWidth qRes.cache S ≤ k * 2 ^ r * (S * (2 * S + 1) + 1) ∧
        (∀ c L : Nat, r ≤ c * L → 2 ^ L ≤ n + u + 1 → onlineGrandBound66C C_grand n u (maxWidth qRes.cache S) ≤
            C_grand * (18 * (3 * 18 ^ 2 + 1) + 1) ^ 4 * (n + u + 1) ^ (4 * (c + 3))))) ∧
    ((runBFOpSched (translateBFOpNet ctC2II) schedC2II).1.commCount = 0 ∧ (runBFOpSched (translateBFOpNet ctDKI) schedDKI).1.commCount = 0 ∧
     (runBFOpSched (translateBFOpNet ctC2DI) schedC2DI).1.commCount = 1 ∧
     (runBFOpSched (translateBFOpNet ctC2C2DI) schedC2C2DI16).1.commCount = 3 ∧
     ((runDAGQueries (bfGrammarCascadingDAG 4) 0 emptyCache [(bfCascRoot 4, Dyad.one)]).cache (bfCascComb 4 4)).length = 16) := by
  refine ⟨fun _ hwf C0 r v c x hr hx hm hcs hnd hinv hv =>
      theorem_expMono_single_query_delta hwf C0 hr hx hm hcs hnd hinv v hv,
    fun _ hwf C0 r v c x hr hx hm hcs hnd hinv hv =>
      theorem_contMono_single_query_delta hwf C0 hr hx hm hcs hnd hinv v hv,
    fun k C0 => by
      have h := theorem_bf_unconstrained_grammar_allows_exp_width k C0
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun ct sched C0 C_grand => by
      have h := theorem_bf_opNet_zeroComm_and_kComm_width_bound ct sched C0 C_grand
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, fun h0 => ⟨(h.2.2.2.2.2.2.2.2.2.1 h0).2.2.1, (h.2.2.2.2.2.2.2.2.2.1 h0).2.2.2.2.2.1⟩,
        fun k r hck hqr => ⟨(h.2.2.2.2.2.2.2.2.2.2 k r hck hqr).2.2.1, (h.2.2.2.2.2.2.2.2.2.2 k r hck hqr).2.2.2.2⟩⟩,
    ⟨witness_zeroComm_bf_opNet_C2II_and_DKI.1.2.1, witness_zeroComm_bf_opNet_C2II_and_DKI.2.2.1, witness_comm1_bf_opNet_C2DI.2.1, witness_comm3_bf_opNet_C2C2DI.2.1,
     witness_bfGrammarCascadingDAG_k4_W16_at_x1.2.2.1⟩⟩

end S8S10.ReachableBFFSLPStructure
