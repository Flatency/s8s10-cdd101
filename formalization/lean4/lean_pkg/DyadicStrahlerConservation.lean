/-!
# Sprint 67 — Track 67B3 (`s8s10-cdd101`):
# Dyadic Geometry & Structural Conservation Law Behind `D_strahler^{1Q} ≤ 2`
Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens across code and comments
- 100% constructive across every declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all pure-kernel `by decide +kernel` witnesses + observational parity theorems
   depend on zero foundational postulates).
-/

namespace S8S10.DyadicStrahlerConservation

-- =============================================================================
-- SECTION 0: Constructive Signed Dyadic Rationals `Dyad`, Exact Slot Index
--            `ceilSub1`, `DyadHomeo`, `MergedBitPiece`, & Executable `CompDAG`
-- =============================================================================

structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad
def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩
def negOne : Dyad := ⟨-1, 0⟩
def ofNat (n : Nat) : Dyad := ⟨(n : Int), 0⟩
def ofInt (z : Int) : Dyad := ⟨z, 0⟩
def Eqv (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)
def Le (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)
def Lt (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)
instance instDecidableLe (a b : Dyad) : Decidable (Le a b) := inferInstanceAs (Decidable (_ ≤ _))
instance instDecidableLt (a b : Dyad) : Decidable (Lt a b) := inferInstanceAs (Decidable (_ < _))
def eqb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int))
def leb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int))
def ltb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int))
theorem eqb_true_iff {a b : Dyad} : eqb a b = true ↔ Eqv a b := by unfold eqb Eqv; exact decide_eq_true_iff
theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by unfold leb Le; exact decide_eq_true_iff
theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by unfold ltb Lt; exact decide_eq_true_iff
theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by unfold leb Lt; rw [decide_eq_false_iff_not, Int.not_le]
theorem ltb_false_iff {a b : Dyad} : ltb a b = false ↔ Le b a := by unfold ltb Le; rw [decide_eq_false_iff_not, Int.not_lt]
theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 ^ e : Int) := by
  induction e with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega
theorem pow2_pos_nat (e : Nat) : 0 < 2 ^ e := by
  induction e with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega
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
        = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    _ = b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := by rw [h1]
    _ = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    _ = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by rw [h2]
    _ = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
theorem le_refl (a : Dyad) : Le a a := Int.le_refl _
theorem le_of_eqv {a b : Dyad} (h : Eqv a b) : Le a b := by unfold Eqv at h; unfold Le; omega
theorem le_of_lt {a b : Dyad} (h : Lt a b) : Le a b := by unfold Lt at h; unfold Le; omega
theorem le_antisymm_eqv {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by unfold Le at h1 h2; unfold Eqv; omega
theorem le_trans {a b c : Dyad} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  simp only [Le] at h1 h2 ⊢; apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  calc
    a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int)
        = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
    _ ≤ b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := h1'
    _ = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    _ ≤ c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := h2'
    _ = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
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
  simp only [Lt] at h1 ⊢; unfold Le at h2; apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_lt_mul_of_pos_right h1 (pow2_pos_int c.exp); have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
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
  ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)),
   fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩
theorem lt_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Lt a1 b1 ↔ Lt a2 b2 :=
  ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)),
   fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩
theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by unfold Lt; omega
theorem ofNat_le_iff {a b : Nat} : Le (ofNat a) (ofNat b) ↔ a ≤ b := by unfold Le ofNat; dsimp only; simp
theorem ofNat_lt_iff {a b : Nat} : Lt (ofNat a) (ofNat b) ↔ a < b := by unfold Lt ofNat; dsimp only; simp
def add (a b : Dyad) : Dyad := ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
def sub (a b : Dyad) : Dyad := ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩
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
  · simp only [h, ite_true]
    rw [Int.pow_add, Int.add_mul, Int.add_mul]; have hsplit : b.exp = (b.exp - a.exp) + a.exp := by omega
    have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by rw [← Int.pow_add, ← hsplit]
    congr 1
    · calc
        a.num * (2 ^ (b.exp - a.exp) : Int) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int))
            = a.num * ((2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int)) * (2 ^ b.exp : Int) := by simp only [Int.mul_assoc]
        _ = a.num * (2 ^ b.exp : Int) * (2 ^ b.exp : Int) := by rw [hpow]
    · rw [Int.mul_assoc]
  · simp only [h, ite_false]
    rw [Int.pow_add, Int.add_mul, Int.add_mul]; have hsplit : a.exp = (a.exp - b.exp) + b.exp := by omega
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
  · simp only [h, ite_true]
    rw [Int.pow_add, Int.sub_mul, Int.sub_mul]; have hsplit : b.exp = (b.exp - a.exp) + a.exp := by omega
    have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by rw [← Int.pow_add, ← hsplit]
    congr 1
    · calc
        a.num * (2 ^ (b.exp - a.exp) : Int) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int))
            = a.num * ((2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int)) * (2 ^ b.exp : Int) := by simp only [Int.mul_assoc]
        _ = a.num * (2 ^ b.exp : Int) * (2 ^ b.exp : Int) := by rw [hpow]
    · rw [Int.mul_assoc]
  · simp only [h, ite_false]
    rw [Int.pow_add, Int.sub_mul, Int.sub_mul]; have hsplit : a.exp = (a.exp - b.exp) + b.exp := by omega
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
theorem maxD_le_iff {a b c : Dyad} : Le (maxD a b) c ↔ Le a c ∧ Le b c := by
  unfold maxD
  cases h : leb a b
  · have hba := le_of_lt (leb_false_iff.mp h)
    exact ⟨fun hac => ⟨hac, le_trans hba hac⟩, fun ⟨hac, _⟩ => hac⟩
  · have hab := leb_true_iff.mp h
    exact ⟨fun hbc => ⟨le_trans hab hbc, hbc⟩, fun ⟨_, hbc⟩ => hbc⟩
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
            rw [Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int), Int.mul_left_comm (2 ^ b1.exp : Int),
                Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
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
            rw [Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int), Int.mul_left_comm (2 ^ b1.exp : Int),
                Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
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
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
            b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := Int.mul_assoc _ _ _
  rw [h1, Int.sub_add_cancel]; simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]
theorem sub_add_cancel (a b : Dyad) : Eqv (sub (add a b) b) a := by
  unfold Eqv add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.add_mul]
  have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) =
            b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := Int.mul_assoc _ _ _
  rw [h1, Int.add_sub_cancel]; simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]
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
theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  simp only [Eqv, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]
theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by simp only [Eqv, dbl] at h ⊢; rw [Int.mul_assoc, h, ← Int.mul_assoc]
theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by
  simp only [Eqv, addOne] at h ⊢; rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  simp only [Eqv, subOne] at h ⊢; rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem addOne_eqv_add_one (a : Dyad) : Eqv (addOne a) (add a one) := by unfold Eqv addOne add one; dsimp only; simp
theorem subOne_eqv_sub_one (a : Dyad) : Eqv (subOne a) (sub a one) := by unfold Eqv subOne sub one; dsimp only; simp
theorem scale2_zero (a : Dyad) : Eqv (scale2 a 0) a := by unfold scale2 Eqv; dsimp only; simp
theorem scale2_one (a : Dyad) : Eqv (scale2 a 1) (dbl a) := by
  unfold scale2 dbl Eqv; dsimp only; have h21 : (2 ^ 1 : Int) = 2 := rfl; rw [h21, Int.mul_comm a.num 2]
theorem scale2_neg_one (a : Dyad) : Eqv (scale2 a (-1)) (half a) := by change Eqv ⟨a.num, a.exp + 0 + 1⟩ ⟨a.num, a.exp + 1⟩; rfl
theorem scale2_congr (s : Int) {a b : Dyad} (h : Eqv a b) : Eqv (scale2 a s) (scale2 b s) := by
  unfold Eqv at h
  cases s with
  | ofNat k =>
    unfold scale2 Eqv; dsimp only
    rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int) (2 ^ b.exp : Int), ← Int.mul_assoc, h,
        Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc]
  | negSucc k =>
    unfold scale2 Eqv; dsimp only
    rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, ← Int.mul_assoc, ← Int.mul_assoc,
        ← Int.mul_assoc, ← Int.mul_assoc, h]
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
theorem scale2_le_iff (s : Int) {a b : Dyad} : Le (scale2 a s) (scale2 b s) ↔ Le a b := by
  cases s with
  | ofNat k =>
    unfold scale2 Le; dsimp only; have hp := pow2_pos_int k
    have e1 : a.num * (2 ^ k : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ k : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int), ← Int.mul_assoc]
    have e2 : b.num * (2 ^ k : Int) * (2 ^ a.exp : Int) = b.num * (2 ^ a.exp : Int) * (2 ^ k : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int), ← Int.mul_assoc]
    rw [e1, e2]; exact ⟨int_mul_le_cancel_right_pos hp, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩
  | negSucc k =>
    unfold scale2 Le; dsimp only; have hp := pow2_pos_int (k + 1)
    have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc]; exact ⟨int_mul_le_cancel_right_pos hp, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩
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
    have h1 : (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) = (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; congr 1; omega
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
    have h1 : (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) = (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; congr 1; omega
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
    | zero =>
      simp only [Nat.sub_zero, Int.natCast_zero, Int.neg_zero]; exact scale2_zero _
    | succ r' =>
      change Eqv (scale2 (scale2 a (Int.ofNat j)) (Int.negSucc r')) (scale2 a (Int.ofNat (j - (r' + 1))))
      unfold scale2 Eqv; dsimp only; have hp1 : (2 ^ j : Int) = (2 ^ (j - (r' + 1)) : Int) * (2 ^ (r' + 1) : Int) := by rw [← Int.pow_add]; congr 1; omega
      have hp2 : (2 ^ (a.exp + r' + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (r' + 1) : Int) := by rw [← Int.pow_add]; rfl
      rw [hp1, hp2]; simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
  · cases r with
    | zero => exact False.elim (by omega)
    | succ r' =>
      have hdiff : (j : Int) - ((r' + 1 : Nat) : Int) = Int.negSucc (r' - j) := by
        change (j : Int) - ((r' + 1 : Nat) : Int) = -((r' - j + 1 : Nat) : Int); omega
      rw [hdiff]
      change Eqv (scale2 (scale2 a (Int.ofNat j)) (Int.negSucc r')) (scale2 a (Int.negSucc (r' - j)))
      unfold scale2 Eqv; dsimp only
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
        rw [hsum]; unfold scale2 Eqv; dsimp only; have hp1 : (2 ^ m : Int) = (2 ^ (m - (j + 1)) : Int) * (2 ^ (j + 1) : Int) := by rw [← Int.pow_add]; congr 1; omega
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
      rw [hsum]; unfold scale2 Eqv; dsimp only; have hexp : a.exp + j + 1 + m + 1 = a.exp + (j + m + 1) + 1 := by omega
      rw [hexp]
theorem scale2_scale2_neg (a : Dyad) (s : Int) : Eqv (scale2 (scale2 a s) (-s)) a := by
  have h := scale2_scale2 a s (-s); have hz : s + -s = 0 := by omega
  rw [hz] at h; exact eqv_trans h (scale2_zero a)

/-- Exact unit slot index `k = ceil(x) - 1` for positive `x > 0`, satisfying `k < x ≤ k + 1`! -/
def ceilSub1 (x : Dyad) : Nat :=
  if x.num ≤ 0 then 0 else (x.num.toNat - 1) / (2 ^ x.exp)
theorem ceilSub1_lt {x : Dyad} (hx : Lt zero x) : Lt (ofNat (ceilSub1 x)) x := by
  have hpos : (0 : Int) < x.num := by unfold Lt zero at hx; dsimp only at hx; omega
  have hnotle : ¬ (x.num ≤ 0) := by omega
  unfold ceilSub1; rw [if_neg hnotle]; unfold Lt ofNat; dsimp only
  simp only [Int.pow_zero, Int.mul_one]; have hm : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (by omega); have hm1 : 1 ≤ x.num.toNat := by omega
  have hd : 0 < 2 ^ x.exp := pow2_pos_nat x.exp
  have hdiv : ((x.num.toNat - 1) / (2 ^ x.exp)) * (2 ^ x.exp) ≤ x.num.toNat - 1 := Nat.div_mul_le_self (x.num.toNat - 1) (2 ^ x.exp)
  have hcast : (((x.num.toNat - 1) / (2 ^ x.exp) : Nat) : Int) * (2 ^ x.exp : Int) =
      ((((x.num.toNat - 1) / (2 ^ x.exp)) * (2 ^ x.exp) : Nat) : Int) := by
    rw [Int.natCast_mul]; simp
  rw [hcast]; omega
theorem ceilSub1_le {x : Dyad} (hx : Lt zero x) : Le x (ofNat (ceilSub1 x + 1)) := by
  have hpos : (0 : Int) < x.num := by unfold Lt zero at hx; dsimp only at hx; omega
  have hnotle : ¬ (x.num ≤ 0) := by omega
  unfold ceilSub1; rw [if_neg hnotle]; unfold Le ofNat; dsimp only
  simp only [Int.pow_zero, Int.mul_one]; have hm : (x.num.toNat : Int) = x.num := Int.toNat_of_nonneg (by omega); have hm1 : 1 ≤ x.num.toNat := by omega
  have hd : 0 < 2 ^ x.exp := pow2_pos_nat x.exp; have hmod : (x.num.toNat - 1) % (2 ^ x.exp) < 2 ^ x.exp := Nat.mod_lt _ hd
  have heq : (2 ^ x.exp) * ((x.num.toNat - 1) / (2 ^ x.exp)) + (x.num.toNat - 1) % (2 ^ x.exp) = x.num.toNat - 1 :=
    Nat.div_add_mod (x.num.toNat - 1) (2 ^ x.exp)
  have hle_nat : x.num.toNat ≤ ((x.num.toNat - 1) / (2 ^ x.exp) + 1) * (2 ^ x.exp) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ x.exp)]; omega
  have hcast : ((((x.num.toNat - 1) / (2 ^ x.exp) + 1 : Nat) : Int)) * (2 ^ x.exp : Int) =
      ((((x.num.toNat - 1) / (2 ^ x.exp) + 1) * (2 ^ x.exp) : Nat) : Int) := by
    rw [Int.natCast_mul]; simp
  rw [hcast]; omega
theorem ceilSub1_unique {x : Dyad} {k : Nat}
    (h1 : Lt (ofNat k) x) (h2 : Le x (ofNat (k + 1))) : ceilSub1 x = k := by
  have hx : Lt zero x := lt_of_le_of_lt (ofNat_le_iff.mpr (Nat.zero_le k)) h1; have hclt := ceilSub1_lt hx
  have hcle := ceilSub1_le hx; have hlt1 : Lt (ofNat (ceilSub1 x)) (ofNat (k + 1)) := lt_of_lt_of_le hclt h2
  have hlt2 : Lt (ofNat k) (ofNat (ceilSub1 x + 1)) := lt_of_lt_of_le h1 hcle; have hn1 := ofNat_lt_iff.mp hlt1; have hn2 := ofNat_lt_iff.mp hlt2; omega
theorem ceilSub1_congr {x y : Dyad} (hx : Lt zero x) (hxy : Eqv x y) :
    ceilSub1 x = ceilSub1 y := by
  have h1 : Lt (ofNat (ceilSub1 x)) y := (lt_congr (eqv_refl _) hxy).mp (ceilSub1_lt hx)
  have h2 : Le y (ofNat (ceilSub1 x + 1)) := (le_congr hxy (eqv_refl _)).mp (ceilSub1_le hx); exact (ceilSub1_unique h1 h2).symm
theorem ceilSub1_mono {x y : Dyad} (hx : Lt zero x) (hxy : Le x y) :
    ceilSub1 x ≤ ceilSub1 y := by
  have hy : Lt zero y := lt_of_lt_of_le hx hxy
  have hlt : Lt (ofNat (ceilSub1 x)) (ofNat (ceilSub1 y + 1)) := lt_of_lt_of_le (lt_of_lt_of_le (ceilSub1_lt hx) hxy) (ceilSub1_le hy)
  have hn := ofNat_lt_iff.mp hlt; omega
theorem ceilSub1_addOne {x : Dyad} (hx : Lt zero x) :
    ceilSub1 (addOne x) = ceilSub1 x + 1 := by
  have h1 := ceilSub1_lt hx; have h2 := ceilSub1_le hx
  have h1' : Lt (ofNat (ceilSub1 x + 1)) (addOne x) := by
    unfold Lt ofNat at h1; unfold Lt ofNat addOne; dsimp only at h1 ⊢; simp only [Int.pow_zero, Int.mul_one] at h1 ⊢; rw [Int.natCast_add, Int.add_mul]; simp; omega
  have h2' : Le (addOne x) (ofNat (ceilSub1 x + 1 + 1)) := by
    unfold Le ofNat at h2; unfold Le ofNat addOne; dsimp only at h2 ⊢; simp only [Int.pow_zero, Int.mul_one] at h2 ⊢
    rw [Int.natCast_add (ceilSub1 x + 1) 1, Int.add_mul, Int.natCast_one, Int.one_mul]; omega
  exact ceilSub1_unique h1' h2'
theorem ceilSub1_subOne {x : Dyad} (hx : Lt one x) :
    ceilSub1 (subOne x) + 1 = ceilSub1 x := by
  have hsub_pos : Lt zero (subOne x) := by unfold Lt one at hx; unfold Lt zero subOne; dsimp only at hx ⊢; simp at hx ⊢; omega
  have h1 := ceilSub1_addOne hsub_pos; have heqv : Eqv (addOne (subOne x)) x := by unfold Eqv addOne subOne; dsimp only; congr 1; omega
  have hx0 : Lt zero x := lt_trans (by unfold Lt zero one; decide) hx; rw [← h1]; exact (ceilSub1_congr hx0 (eqv_symm heqv)).symm
theorem ceilSub1_lt_iff {x : Dyad} {R : Nat} (hx : Lt zero x) :
    ceilSub1 x < R ↔ Le x (ofNat R) := by
  constructor
  · intro hlt
    exact le_trans (ceilSub1_le hx) (ofNat_le_iff.mpr hlt)
  · intro hle
    by_cases h : ceilSub1 x < R
    · exact h
    · have hge : R ≤ ceilSub1 x := by omega
      have hcontra : Lt (ofNat R) (ofNat R) := lt_of_lt_of_le (lt_of_le_of_lt (ofNat_le_iff.mpr hge) (ceilSub1_lt hx)) hle; exact False.elim (lt_irrefl hcontra)
theorem le_ceilSub1_iff {x : Dyad} {R : Nat} (hx : Lt zero x) :
    R ≤ ceilSub1 x ↔ Lt (ofNat R) x := by
  constructor
  · intro hge
    exact lt_of_le_of_lt (ofNat_le_iff.mpr hge) (ceilSub1_lt hx)
  · intro hlt
    by_cases h : R ≤ ceilSub1 x
    · exact h
    · have hlt' : ceilSub1 x < R := by omega
      have hle := (ceilSub1_lt_iff hx).mp hlt'; exact False.elim (lt_irrefl (lt_of_lt_of_le hlt hle))

end Dyad

-- =============================================================================
-- Dyadic Thompson-`F` Homeomorphisms, `MergedBitPiece`, & Executable `CompDAG`
-- =============================================================================

structure DyadHomeo where
  fwd : Dyad → Dyad
  congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)

namespace DyadHomeo
def id : DyadHomeo where
  fwd x := x
  congr h := h
def comp (u v : DyadHomeo) : DyadHomeo where
  fwd x := v.fwd (u.fwd x)
  congr h := v.congr (u.congr h)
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
theorem genx_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Eqv (genx.fwd x) (Dyad.dbl x) := by
  unfold genx; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genx_of_gt_one {x : Dyad} (h : Dyad.Lt Dyad.one x) : Dyad.Eqv (genx.fwd x) (Dyad.addOne x) := by
  unfold genx; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) : Dyad.Eqv (genX.fwd x) (Dyad.half x) := by
  unfold genX; dsimp only; rw [Dyad.leb_true_iff.mpr h]; exact Dyad.eqv_refl _
theorem genX_of_gt_two {x : Dyad} (h : Dyad.Lt Dyad.two x) : Dyad.Eqv (genX.fwd x) (Dyad.subOne x) := by
  unfold genX; dsimp only; rw [Dyad.leb_false_iff.mpr h]; exact Dyad.eqv_refl _
theorem lift_of_le_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((lift h).fwd x) x := by
  unfold lift; dsimp only; rw [Dyad.leb_true_iff.mpr hx]; exact Dyad.eqv_refl _
theorem lift_of_gt_one (h : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.one x) :
    Dyad.Eqv ((lift h).fwd x) (Dyad.addOne (h.fwd (Dyad.subOne x))) := by
  unfold lift; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; exact Dyad.eqv_refl _
theorem betaFreeBridge_of_le_one (w : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv ((betaFreeBridge w).fwd x) (Dyad.half x) := by
  unfold betaFreeBridge comp; dsimp only; have h1 := lift_of_le_one w hx
  have hx2 : Dyad.Le x Dyad.two := Dyad.le_trans hx (by unfold Dyad.Le Dyad.one Dyad.two; decide); exact Dyad.eqv_trans (genX.congr h1) (genX_of_le_two hx2)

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
  | some u =>
    have h2 := Dyad.le_congr h (Dyad.eqv_refl u); exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩
def apply (pc : MergedBitPiece) (x : Dyad) : Dyad := Dyad.addAlign (Dyad.scale2Align x pc.slope) pc.offset
theorem apply_eqv_std (pc : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv (pc.apply x) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) :=
  Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 x pc.slope) (Dyad.eqv_refl _))
def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop := ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)
def pullbackPt (pc : MergedBitPiece) (y : Dyad) : Dyad := Dyad.scale2Align (Dyad.subAlign y pc.offset) (-pc.slope)
theorem pullbackPt_eqv (pc : MergedBitPiece) (y : Dyad) :
    Dyad.Eqv (pc.pullbackPt y) (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) :=
  Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_congr _ (Dyad.subAlign_eqv_sub _ _))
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
theorem pullback_le_iff_le_apply (pc : MergedBitPiece) (y x : Dyad) :
    Dyad.Le (pc.pullbackPt y) x ↔ Dyad.Le y (pc.apply x) := by
  have h1 : Dyad.Le y (pc.apply x) ↔ Dyad.Le y (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) := Dyad.le_congr (Dyad.eqv_refl y) (pc.apply_eqv_std x); rw [h1]
  have hsub : Dyad.Le y (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) ↔
              Dyad.Le (Dyad.sub y pc.offset) (Dyad.scale2 x pc.slope) := by
    have hA : Dyad.Le y (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) ↔
              Dyad.Le (Dyad.add (Dyad.sub y pc.offset) pc.offset) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) :=
      Dyad.le_congr (Dyad.eqv_symm (Dyad.add_sub_cancel y pc.offset)) (Dyad.eqv_refl _)
    rw [hA, Dyad.add_le_iff_le_sub]; exact Dyad.le_congr (Dyad.eqv_refl _) (Dyad.sub_add_cancel _ _)
  rw [hsub]
  have h2 : Dyad.Le (Dyad.sub y pc.offset) (Dyad.scale2 x pc.slope) ↔
            Dyad.Le (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) (Dyad.scale2 (Dyad.scale2 x pc.slope) (-pc.slope)) :=
    (Dyad.scale2_le_iff (-pc.slope)).symm
  rw [h2]; exact (Dyad.le_congr (Dyad.eqv_symm (pc.pullbackPt_eqv y)) (Dyad.scale2_scale2_neg x pc.slope)).symm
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
    rw [Int.add_mul, Int.sub_mul, Int.mul_comm (2 ^ pu.lo.exp : Int) (2 ^ x.exp : Int)]; exact ⟨fun h => by omega, fun h => by omega⟩
  rw [hlo]
  cases hhi : pu.hi with
  | none => exact ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨a, b, trivial⟩, fun ⟨a, b, _⟩ => ⟨⟨a, b⟩, trivial⟩⟩
  | some u =>
    simp only [Option.map_some]
    have hhi_iff : Dyad.Le x (Dyad.addOne u) ↔ Dyad.Le (Dyad.subOne x) u := by
      have h1 := Dyad.le_congr (Dyad.eqv_refl x) (Dyad.addOne_eqv_add_one u); have h2 := Dyad.le_congr (Dyad.subOne_eqv_sub_one x) (Dyad.eqv_refl u)
      rw [h1, h2]; unfold Dyad.Le Dyad.add Dyad.sub Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]
      rw [Int.add_mul, Int.sub_mul, Int.mul_comm (2 ^ u.exp : Int) (2 ^ x.exp : Int)]; exact ⟨fun h => by omega, fun h => by omega⟩
    rw [hhi_iff]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
theorem liftPiece_sound {pu : MergedBitPiece} {u : DyadHomeo}
    (hs : pu.Sound u) : (liftPiece pu).Sound (DyadHomeo.lift u) := by
  intro x hx; rcases (liftPiece_inDom_iff pu x).mp hx with ⟨hx1, hsub⟩
  have h1 := DyadHomeo.lift_of_gt_one u hx1; have h2 := Dyad.addOne_congr (hs (Dyad.subOne x) hsub)
  have h5 := Dyad.eqv_trans (Dyad.eqv_trans (Dyad.eqv_trans h1 h2) (Dyad.addOne_eqv_add_one _))
    (Dyad.add_congr (pu.apply_eqv_std (Dyad.subOne x)) (Dyad.eqv_refl Dyad.one))
  have hsc : Dyad.Eqv (Dyad.scale2 (Dyad.subOne x) pu.slope)
      (Dyad.sub (Dyad.scale2 x pu.slope) (Dyad.scale2 Dyad.one pu.slope)) :=
    Dyad.eqv_trans (Dyad.scale2_congr pu.slope (Dyad.subOne_eqv_sub_one x))
      (Dyad.scale2_sub_dyad x Dyad.one pu.slope)
  let hA := Dyad.scale2 x pu.slope
  let hB := Dyad.scale2 Dyad.one pu.slope
  let hC := pu.offset
  have halg : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub hA hB) hC) Dyad.one)
                       (Dyad.add hA (Dyad.add (Dyad.sub Dyad.one hB) hC)) := by
    have step1 : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub hA hB) hC) Dyad.one)
                          (Dyad.add (Dyad.add (Dyad.sub hA hB) Dyad.one) hC) :=
      Dyad.eqv_trans (Dyad.add_assoc _ _ _)
        (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _))
          (Dyad.eqv_symm (Dyad.add_assoc _ _ _)))
    have step2 : Dyad.Eqv (Dyad.add (Dyad.sub hA hB) Dyad.one) (Dyad.add hA (Dyad.sub Dyad.one hB)) := by
      have hsum : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub hA hB) Dyad.one) hB)
                           (Dyad.add (Dyad.add hA (Dyad.sub Dyad.one hB)) hB) := by
        have pL : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub hA hB) Dyad.one) hB) (Dyad.add hA Dyad.one) :=
          Dyad.eqv_trans (Dyad.add_assoc _ _ _)
            (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _))
              (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _))
                (Dyad.add_congr (Dyad.add_sub_cancel hA hB) (Dyad.eqv_refl _))))
        have pR : Dyad.Eqv (Dyad.add (Dyad.add hA (Dyad.sub Dyad.one hB)) hB) (Dyad.add hA Dyad.one) :=
          Dyad.eqv_trans (Dyad.add_assoc _ _ _)
            (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_sub_cancel Dyad.one hB))
        exact Dyad.eqv_trans pL (Dyad.eqv_symm pR)
      exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ hB))
        (Dyad.eqv_trans (Dyad.sub_congr hsum (Dyad.eqv_refl hB)) (Dyad.sub_add_cancel _ hB))
    exact Dyad.eqv_trans step1 (Dyad.eqv_trans (Dyad.add_congr step2 (Dyad.eqv_refl hC)) (Dyad.add_assoc _ _ _))
  have hL5 := Dyad.eqv_trans h5 (Dyad.add_congr (Dyad.add_congr hsc (Dyad.eqv_refl _)) (Dyad.eqv_refl _))
  have hoff : Dyad.Eqv (liftPiece pu).offset (Dyad.add (Dyad.sub Dyad.one (Dyad.scale2 Dyad.one pu.slope)) pu.offset) :=
    Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _)
      (Dyad.add_congr (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _)
        (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2Align_eqv_scale2 _ _))) (Dyad.eqv_refl _))
  have hR := Dyad.eqv_trans ((liftPiece pu).apply_eqv_std x) (Dyad.add_congr (Dyad.eqv_refl _) hoff)
  exact Dyad.eqv_trans hL5 (Dyad.eqv_trans halg (Dyad.eqv_symm hR))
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
  intro x hx
  exact Dyad.eqv_trans (DyadHomeo.genx_of_le_one hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_one x))))
theorem pieceGenxHigh_sound : pieceGenxHigh.Sound DyadHomeo.genx := by
  intro x hx; have h1 := DyadHomeo.genx_of_gt_one hx.1
  have h2 := Dyad.eqv_trans (pieceGenxHigh.apply_eqv_std x)
    (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl Dyad.one))
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_eqv_add_one x)) (Dyad.eqv_symm h2)
theorem pieceGenXLow_sound : pieceGenXLow.Sound DyadHomeo.genX := by
  intro x hx
  exact Dyad.eqv_trans (DyadHomeo.genX_of_le_two hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))))
theorem pieceGenXHigh_sound : pieceGenXHigh.Sound DyadHomeo.genX := by
  intro x hx; have h1 := DyadHomeo.genX_of_gt_two hx.1
  have h2 := Dyad.eqv_trans (pieceGenXHigh.apply_eqv_std x)
    (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl Dyad.negOne))
  have h3 : Dyad.Eqv (Dyad.subOne x) (Dyad.add x Dyad.negOne) := by
    unfold Dyad.Eqv Dyad.subOne Dyad.add Dyad.negOne; dsimp only; simp; have hsub : x.num - (2 ^ x.exp : Int) = x.num + -(2 ^ x.exp : Int) := by omega
    rw [hsub]
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 h3) (Dyad.eqv_symm h2)
theorem pieceLiftLow_sound (u : DyadHomeo) : pieceLiftLow.Sound (DyadHomeo.lift u) := by
  intro x hx
  exact Dyad.eqv_trans (DyadHomeo.lift_of_le_one u hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceLiftLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x))))
theorem pieceBFFirewall_sound (u : DyadHomeo) : pieceBFFirewall.Sound (DyadHomeo.betaFreeBridge u) := by
  intro x hx
  exact Dyad.eqv_trans (DyadHomeo.betaFreeBridge_of_le_one u hx.2)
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
  · simp only [ite_true, Dyad.Lt, Dyad.zero, Dyad.dbl] at hx ⊢; omega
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
def DAGWF (dag : List DAGGate) : Prop :=
  ∀ i : Nat, i < dag.length →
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
        rw [hg] at hgate; dsimp only at hgate ⊢; rw [ih f2' u (Nat.lt_trans hgate hv) (by omega) (by omega)]
      | bfBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; rw [ih f2' u (Nat.lt_trans hgate hv) (by omega) (by omega)]
      | nbBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; rw [ih f2' u (Nat.lt_trans hgate hv) (by omega) (by omega)]
      | cat u w =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        rw [ih f2' u (Nat.lt_trans hgate.1 hv) (by omega) (by omega),
            ih f2' w (Nat.lt_trans hgate.2 hv) (by omega) (by omega)]
theorem evalDAG_eq_of_lt_fuel {dag : List DAGGate} (hwf : DAGWF dag) {v fuel : Nat}
    (hv : v < dag.length) (hf : v < fuel) :
    evalDAGAux dag fuel v = evalDAG dag v :=
  evalDAGAux_fuel_irrel hwf fuel (v + 1) v hv hf (Nat.lt_succ_self v)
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
      rw [hg] at hgate; exact lift_pos (fun y hy => ih u (Nat.lt_trans hgate hv) (by omega) y hy) hx
    | bfBridge u =>
      rw [hg] at hgate; exact genX_pos (lift_pos (fun y hy => ih u (Nat.lt_trans hgate hv) (by omega) y hy) hx)
    | nbBridge u =>
      rw [hg] at hgate; exact ih u (Nat.lt_trans hgate hv) (by omega) _ (genX_pos hx)
    | cat u w =>
      rw [hg] at hgate; exact ih w (Nat.lt_trans hgate.2 hv) (by omega) _ (ih u (Nat.lt_trans hgate.1 hv) (by omega) x hx)
abbrev DAGCache := Nat → List MergedBitPiece
def emptyCache : DAGCache := fun _ => []
def insertAt (c : DAGCache) (v : Nat) (pc : MergedBitPiece) : DAGCache :=
  fun i => if i = v then pc :: c i else c i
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
    unfold maxWidth; exact Nat.max_le.mpr ⟨maxWidth_le_of_all_le c B n (fun v hv => h v (by omega)), h n (Nat.lt_succ_self n)⟩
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
  | zero => intro hv; exact False.elim (by omega)
  | succ n ih =>
    intro hv; unfold sumWidths
    by_cases hvn : v = n
    · subst hvn
      have aux : ∀ k, k ≤ v → sumWidths (insertAt c v pc) k = sumWidths c k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm; unfold sumWidths; have hne : m ≠ v := by omega
          have hm_eq : insertAt c v pc m = c m := by unfold insertAt; simp [hne]
          rw [hm_eq, ihm (by omega)]
      have hpre := aux v (Nat.le_refl v); have hcur : (insertAt c v pc v).length = (c v).length + 1 := by simp [insertAt]
      rw [hpre, hcur]; omega
    · have hne : n ≠ v := fun h => hvn h.symm
      have hcur : insertAt c v pc n = c n := by simp [insertAt, hne]
      rw [ih (by omega), hcur]; omega
theorem sumWidths_empty (S : Nat) : sumWidths emptyCache S = 0 := by
  induction S with | zero => rfl | succ n ih => simp [sumWidths, emptyCache, ih]
def CacheMono (c1 c2 : DAGCache) : Prop := ∀ i : Nat, (c1 i).length ≤ (c2 i).length
def CacheSub (c1 c2 : DAGCache) : Prop := ∀ i : Nat, ∀ pc ∈ c1 i, pc ∈ c2 i
theorem cacheMono_refl (c : DAGCache) : CacheMono c c := fun _ => Nat.le_refl _
theorem cacheMono_trans {c1 c2 c3 : DAGCache} (h1 : CacheMono c1 c2) (h2 : CacheMono c2 c3) :
    CacheMono c1 c3 := fun i => Nat.le_trans (h1 i) (h2 i)
theorem cacheMono_insertAt (c : DAGCache) (v : Nat) (pc : MergedBitPiece) :
    CacheMono c (insertAt c v pc) := by
  intro i; unfold insertAt; by_cases h : i = v <;> simp [h]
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
  | succ n ih =>
    unfold maxWidth; exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_trans (hm n) (Nat.le_max_right _ _)⟩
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
    | true =>
      rw [hb] at h; simp only [ite_true, Option.some.injEq] at h; subst h; exact ⟨List.Mem.head _, (p.inDomBool_true_iff x).mp hb⟩
    | false =>
      rw [hb] at h; simp only [Bool.false_eq_true, ite_false] at h; rcases ih h with ⟨hm, hd⟩; exact ⟨List.Mem.tail _ hm, hd⟩
theorem findCoveringPiece_none_iff {tbl : List MergedBitPiece} {x : Dyad} :
    findCoveringPiece tbl x = none ↔ ∀ pc ∈ tbl, ¬ pc.InDom x := by
  induction tbl with
  | nil => refine ⟨(fun _ _ hm => by cases hm), fun _ => rfl⟩
  | cons p rest ih =>
    unfold findCoveringPiece
    cases hb : p.inDomBool x with
    | true =>
      simp only [ite_true]; refine ⟨(fun h => by cases h), fun hall => ?_⟩
      exact False.elim (hall p (List.Mem.head _) ((p.inDomBool_true_iff x).mp hb))
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hnp : ¬ p.InDom x := fun hd => by
        have ht := (p.inDomBool_true_iff x).mpr hd; rw [hb] at ht; cases ht
      rw [ih]; refine ⟨fun hrest pc hmem => ?_, fun hall pc hmem => hall pc (List.Mem.tail _ hmem)⟩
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
          let r1 := evalGate dag C0 fuel c u (Dyad.subOne x)
          let pc := MergedBitPiece.liftPiece r1.piece
          ⟨pc, pc.apply x, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .bfBridge u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceBFFirewall
          ⟨pc, pc.apply x, insertAt c v pc, 1, 1, scanCost⟩
        else
          let r1 := evalGate dag C0 fuel c u (Dyad.subOne x)
          let pLift := MergedBitPiece.liftPiece r1.piece
          let y1 := pLift.apply x
          let pX := MergedBitPiece.pieceGenX y1
          let pc := MergedBitPiece.comp pLift pX
          ⟨pc, pc.apply x, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .nbBridge u =>
        let pX := MergedBitPiece.pieceGenX x
        let y1 := pX.apply x
        let r1 := evalGate dag C0 fuel c u y1
        let pc := MergedBitPiece.comp pX r1.piece
        ⟨pc, pc.apply x, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .cat u w =>
        let r1 := evalGate dag C0 fuel c u x
        let r2 := evalGate dag C0 fuel r1.cache w r1.out
        let pc := MergedBitPiece.comp r1.piece r2.piece
        ⟨pc, pc.apply x, insertAt r2.cache v pc, r1.misses + r2.misses + 1, r1.calls + r2.calls + 1,
          scanCost + r1.ramOps + r2.ramOps⟩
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
      dsimp only; have hne : w ≠ v := by omega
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
        rw [hg] at hgate; simp only [insertAt, hne, ite_false]; exact ih c u w _ (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvw)
      | cat u z =>
        rw [hg] at hgate; simp only [insertAt, hne, ite_false]; have h1 := ih c u w x (Nat.lt_trans hgate.1 hv) (by omega) (Nat.lt_trans hgate.1 hvw)
        have h2 := ih (evalGate dag C0 f c u x).cache z w (evalGate dag C0 f c u x).out
          (Nat.lt_trans hgate.2 hv) (by omega) (Nat.lt_trans hgate.2 hvw)
        rw [h2, h1]
theorem evalGate_spec {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad),
      v < dag.length → v < fuel → Dyad.Lt Dyad.zero x → CacheSound dag c → CacheNoDup c →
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
      dsimp only; rcases findCoveringPiece_spec hfind with ⟨hmem, hdom⟩
      have hps : pc.Sound (evalDAG dag v) := hc v hv pc hmem; have hle := width_le_maxWidth c dag.length v hv
      refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), hc, cacheMono_refl c, cacheSub_refl c, hnd,
        by omega, by omega, ?_⟩
      simp only [Nat.one_mul]; omega
    | none =>
      dsimp only; have hnone := findCoveringPiece_none_iff.mp hfind
      cases hg : dag.getD v .id with
      | id =>
        dsimp only; have hsem : evalDAG dag v = DyadHomeo.id := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have hps : MergedBitPiece.pieceId.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceId_sound
        have hdom : MergedBitPiece.pieceId.InDom x := ⟨hx, trivial⟩; have hnot : MergedBitPiece.pieceId ∉ c v := fun hm => hnone _ hm hdom
        have hm := cacheMono_insertAt c v MergedBitPiece.pieceId; have hsum := sumWidths_insertAt c v MergedBitPiece.pieceId dag.length hv; have hsc := hscan_le _ hm
        refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm,
          cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
        simp only [Nat.one_mul]; omega
      | genx =>
        dsimp only; have hsem : evalDAG dag v = DyadHomeo.genx := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have hps : (MergedBitPiece.pieceGenx x).Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceGenx_sound x
        have hdom := MergedBitPiece.pieceGenx_inDom hx; have hnot : MergedBitPiece.pieceGenx x ∉ c v := fun hm => hnone _ hm hdom
        have hm := cacheMono_insertAt c v (MergedBitPiece.pieceGenx x); have hsum := sumWidths_insertAt c v (MergedBitPiece.pieceGenx x) dag.length hv
        have hsc := hscan_le _ hm
        refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm,
          cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
        simp only [Nat.one_mul]; omega
      | genX =>
        dsimp only; have hsem : evalDAG dag v = DyadHomeo.genX := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have hps : (MergedBitPiece.pieceGenX x).Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceGenX_sound x
        have hdom := MergedBitPiece.pieceGenX_inDom hx; have hnot : MergedBitPiece.pieceGenX x ∉ c v := fun hm => hnone _ hm hdom
        have hm := cacheMono_insertAt c v (MergedBitPiece.pieceGenX x); have hsum := sumWidths_insertAt c v (MergedBitPiece.pieceGenX x) dag.length hv
        have hsc := hscan_le _ hm
        refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm,
          cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
        simp only [Nat.one_mul]; omega
      | lift u =>
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt : u < dag.length := Nat.lt_trans hgate hv; have hu_f : u < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.lift (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]; have hps : MergedBitPiece.pieceLiftLow.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceLiftLow_sound _
          have hdom : MergedBitPiece.pieceLiftLow.InDom x := ⟨hx, Dyad.leb_true_iff.mp hleb⟩
          have hnot : MergedBitPiece.pieceLiftLow ∉ c v := fun hm => hnone _ hm hdom; have hm := cacheMono_insertAt c v MergedBitPiece.pieceLiftLow
          have hsum := sumWidths_insertAt c v MergedBitPiece.pieceLiftLow dag.length hv; have hsc := hscan_le _ hm
          refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm,
            cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
          simp only [Nat.one_mul]; omega
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
          have hih := ih c u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd; have hpres := evalGate_preserves_gt hwf C0 f c u v (Dyad.subOne x) hu_lt hu_f hgate
          generalize hr1eq : evalGate dag C0 f c u (Dyad.subOne x) = r1 at hih hpres ⊢
          rcases hih with ⟨hp1, hd1, _, hc1, hm1, hsub1, hnd1, hsum1, hcalls1, hram1⟩
          let pc := MergedBitPiece.liftPiece r1.piece
          have hps : pc.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.liftPiece_sound hp1
          have hdom : pc.InDom x := (MergedBitPiece.liftPiece_inDom_iff r1.piece x).mpr ⟨hx1, hd1⟩
          have hnot : pc ∉ r1.cache v := by rw [hpres]; exact fun hm => hnone _ hm hdom
          have hm_ins := cacheMono_insertAt r1.cache v pc; have hm := cacheMono_trans hm1 hm_ins
          have hsum2 := sumWidths_insertAt r1.cache v pc dag.length hv; have hWmono := maxWidth_mono hm_ins dag.length
          have hram1' : r1.ramOps ≤ r1.calls * (maxWidth (insertAt r1.cache v pc) dag.length + C0) :=
            Nat.le_trans hram1 (Nat.mul_le_mul_left r1.calls (by omega))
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
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt : u < dag.length := Nat.lt_trans hgate hv; have hu_f : u < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.betaFreeBridge (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]; have hps : MergedBitPiece.pieceBFFirewall.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceBFFirewall_sound _
          have hdom : MergedBitPiece.pieceBFFirewall.InDom x := ⟨hx, Dyad.leb_true_iff.mp hleb⟩
          have hnot : MergedBitPiece.pieceBFFirewall ∉ c v := fun hm => hnone _ hm hdom; have hm := cacheMono_insertAt c v MergedBitPiece.pieceBFFirewall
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
          let pLift := MergedBitPiece.liftPiece r1.piece
          let y1 := pLift.apply x
          let pX := MergedBitPiece.pieceGenX y1
          let pc := MergedBitPiece.comp pLift pX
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
          have hram1' : r1.ramOps ≤ r1.calls * (maxWidth (insertAt r1.cache v pc) dag.length + C0) :=
            Nat.le_trans hram1 (Nat.mul_le_mul_left r1.calls (by omega))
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
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt : u < dag.length := Nat.lt_trans hgate hv; have hu_f : u < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.nativeBetaBridge (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]
        let pX := MergedBitPiece.pieceGenX x
        let y1 := pX.apply x
        have hpX_s := MergedBitPiece.pieceGenX_sound x; have hpX_d := MergedBitPiece.pieceGenX_inDom hx
        have hy1_pos : Dyad.Lt Dyad.zero y1 := (Dyad.lt_congr (Dyad.eqv_refl _) (hpX_s x hpX_d)).mp (genX_pos hx); have hih := ih c u y1 hu_lt hu_f hy1_pos hc hnd
        have hpres := evalGate_preserves_gt hwf C0 f c u v y1 hu_lt hu_f hgate
        generalize hr1eq : evalGate dag C0 f c u ((MergedBitPiece.pieceGenX x).apply x) = r1 at hih hpres ⊢
        rcases hih with ⟨hp1, hd1, _, hc1, hm1, hsub1, hnd1, hsum1, hcalls1, hram1⟩
        let pc := MergedBitPiece.comp pX r1.piece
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
        rw [hg] at hgate; dsimp only at hgate ⊢; have hu_lt : u < dag.length := Nat.lt_trans hgate.1 hv
        have hw_lt : w < dag.length := Nat.lt_trans hgate.2 hv; have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f, evalDAG_eq_of_lt_fuel hwf hw_lt hw_f]
        have hih1 := ih c u x hu_lt hu_f hx hc hnd; have hpres1 := evalGate_preserves_gt hwf C0 f c u v x hu_lt hu_f hgate.1
        generalize hr1eq : evalGate dag C0 f c u x = r1 at hih1 hpres1 ⊢
        rcases hih1 with ⟨hp1, hd1, hout1, hc1, hm1, hsub1, hnd1, hsum1, hcalls1, hram1⟩
        have hy1_pos : Dyad.Lt Dyad.zero r1.out := by
          have hupos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd x) := by rw [← evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]; exact evalDAG_pos hwf f u hu_lt hu_f x hx
          exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout1)).mp hupos
        have hih2 := ih r1.cache w r1.out hw_lt hw_f hy1_pos hc1 hnd1; have hpres2 := evalGate_preserves_gt hwf C0 f r1.cache w v r1.out hw_lt hw_f hgate.2
        generalize hr2eq : evalGate dag C0 f r1.cache w r1.out = r2 at hih2 hpres2 ⊢
        rcases hih2 with ⟨hp2, hd2, _, hc2, hm2, hsub2, hnd2, hsum2, hcalls2, hram2⟩
        let pc := MergedBitPiece.comp r1.piece r2.piece
        have hps : pc.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.comp_sound hp1 hp2
        have hout1_eqv : Dyad.Eqv r1.out (r1.piece.apply x) := Dyad.eqv_trans hout1 (hp1 x hd1)
        have hd2' : r2.piece.InDom (r1.piece.apply x) := (r2.piece.inDom_congr hout1_eqv).mp hd2
        have hdom : pc.InDom x := (MergedBitPiece.comp_inDom_iff r1.piece r2.piece x).mpr ⟨hd1, hd2'⟩
        have hnot : pc ∉ r2.cache v := by rw [hpres2, hpres1]; exact fun hm => hnone _ hm hdom
        have hm_ins := cacheMono_insertAt r2.cache v pc; have hm12 := cacheMono_trans hm1 hm2
        have hm := cacheMono_trans hm12 hm_ins; have hsum3 := sumWidths_insertAt r2.cache v pc dag.length hv
        have hW1 := maxWidth_mono (cacheMono_trans hm2 hm_ins) dag.length; have hW2 := maxWidth_mono hm_ins dag.length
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
    let r1 := evalGate dag C0 (v + 1) c v x
    let r2 := runDAGQueries dag C0 r1.cache rest
    ⟨r1.out :: r2.outputs, r2.cache, r1.misses + r2.totalMisses,
     r1.calls + r2.totalCalls, r1.ramOps + r2.totalRamOps⟩
def QueriesValid (S : Nat) : List (Nat × Dyad) → Prop
  | [] => True
  | (v, x) :: rest => v < S ∧ Dyad.Lt Dyad.zero x ∧ QueriesValid S rest
def OutputsSound (dag : List DAGGate) : List (Nat × Dyad) → List Dyad → Prop
  | [], [] => True
  | (v, x) :: qs, y :: ys => Dyad.Eqv y ((evalDAG dag v).fwd x) ∧ OutputsSound dag qs ys
  | _, _ => False
theorem runDAGQueries_spec {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (c0 : DAGCache),
      QueriesValid dag.length qs → CacheSound dag c0 → CacheNoDup c0 →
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
    intro c0 _ hc0 hnd0; dsimp only [runDAGQueries, List.length_nil]; exact ⟨trivial, hc0, cacheMono_refl c0, hnd0, by omega, by omega, by simp⟩
  | cons q rest ih =>
    rcases q with ⟨v, x⟩; intro c0 ⟨hv, hx, hrest⟩ hc0 hnd0
    unfold runDAGQueries; dsimp only; have hs1 := evalGate_spec hwf C0 (v + 1) c0 v x hv (Nat.lt_succ_self v) hx hc0 hnd0
    generalize hr1eq : evalGate dag C0 (v + 1) c0 v x = r1 at hs1 ⊢
    rcases hs1 with ⟨_, _, hout1, hc1, hm1, _, hnd1, hsum1, hcalls1, hram1⟩; have hs2 := ih r1.cache hrest hc1 hnd1
    generalize hr2eq : runDAGQueries dag C0 r1.cache rest = r2 at hs2 ⊢
    rcases hs2 with ⟨houts2, hc2, hm2, hnd2, hsum2, hcalls2, hram2⟩; have hWmono := maxWidth_mono hm2 dag.length
    have hram1' : r1.ramOps ≤ r1.calls * (maxWidth r2.cache dag.length + C0) := Nat.le_trans hram1 (Nat.mul_le_mul_left r1.calls (by omega))
    have hmul : (r1.calls + r2.totalCalls) * (maxWidth r2.cache dag.length + C0) =
        r1.calls * (maxWidth r2.cache dag.length + C0) +
        r2.totalCalls * (maxWidth r2.cache dag.length + C0) := Nat.add_mul _ _ _
    refine ⟨⟨hout1, houts2⟩, hc2, cacheMono_trans hm1 hm2, hnd2, by omega, ?_, by omega⟩
    simp only [List.length_cons]; omega
-- Constructive list builder & `natLog2` utilities
def buildList {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => buildList f n ++ [f n]
theorem nat_pow_mono_exp {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hd : e2 = e1 + (e2 - e1) := by omega
  rw [hd, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := by
    induction (e2 - e1) with
    | zero => exact Nat.le_refl 1
    | succ k ih => rw [Nat.pow_succ]; exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hb)
  exact Nat.le_mul_of_pos_right _ hpos
theorem nat_pow_mono_base {a b k : Nat} (hab : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ r ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih hab
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + natLog2Aux fuel (n / 2)
def natLog2 (n : Nat) : Nat := natLog2Aux n n
private theorem natLog2Aux_pow_bound : ∀ (fuel n : Nat), n ≤ fuel → n < 2 ^ (natLog2Aux fuel n + 1) := by
  intro fuel
  induction fuel with
  | zero => intro n hn; simp [natLog2Aux]; omega
  | succ f ih =>
    intro n hn; unfold natLog2Aux
    by_cases h1 : n ≤ 1
    · rw [if_pos h1]; simp; omega
    · rw [if_neg h1]
      have hsub := ih (n / 2) (by omega)
      have hpow : 2 ^ (1 + natLog2Aux f (n / 2) + 1) = 2 ^ (natLog2Aux f (n / 2) + 1) * 2 := by
        rw [show 1 + natLog2Aux f (n / 2) + 1 = (natLog2Aux f (n / 2) + 1) + 1 by omega, Nat.pow_succ]
      rw [hpow]; omega
theorem natLog2_pow_bound (n : Nat) : n < 2 ^ (natLog2 n + 1) := natLog2Aux_pow_bound n n (Nat.le_refl n)
theorem le_natLog2_of_pow2_le {s m : Nat} (h : 2 ^ s ≤ m) : s ≤ natLog2 m := by
  have hlt : 2 ^ s < 2 ^ (natLog2 m + 1) := Nat.lt_of_le_of_lt h (natLog2_pow_bound m)
  by_cases hs : s ≤ natLog2 m
  · exact hs
  · have hge : natLog2 m + 1 ≤ s := by omega
    have hcontra := nat_pow_mono_exp (b := 2) (by omega) hge; omega
theorem le_one_of_pow2_le_three {s : Nat} (h : 2 ^ s ≤ 3) : s ≤ 1 := by
  cases s with
  | zero => omega
  | succ s' =>
    cases s' with
    | zero => omega
    | succ s'' =>
      have h4 : 2 ^ 2 ≤ 2 ^ (s'' + 2) := nat_pow_mono_exp (by omega) (by omega); have h4' : 4 ≤ 2 ^ (s'' + 2) := h4; have h3 : 2 ^ (s'' + 2) ≤ 3 := h; omega

-- =============================================================================
-- SECTION 1: Exact Dynamic Call-Tree Engine (`MissTree`, `evalGateCT`),
--            Horton–Strahler Balanced-Doubling Order `strahler1Q`,
--            & Exact Pascal-Comb Polynomial Width Conservation
-- =============================================================================

/-- Exact dynamic binary miss call tree for a target gate `tgt` inside a single query!
    - `empty`: target gate `tgt` suffered `0` misses in this subtree;
    - `leaf`: `tgt` itself suffered a cache miss here (1 leaf);
    - `binary l r`: a `cat(A, B)` gate where BOTH `A` and `B` subtrees missed `tgt`. -/
inductive MissTree where
  | empty
  | leaf
  | binary (l r : MissTree)
  deriving DecidableEq, Repr

namespace MissTree
def merge (l r : MissTree) : MissTree :=
  match l, r with
  | .empty, t => t
  | t, .empty => t
  | l, r => .binary l r

/-- Exact number of target-gate cache misses in this call tree. -/
def leaves : MissTree → Nat
  | .empty => 0
  | .leaf => 1
  | .binary l r => l.leaves + r.leaves

/-- Exact dynamic call-tree binary-split depth (`D_calltree^{1Q}`). -/
def splitDepth : MissTree → Nat
  | .empty => 0
  | .leaf => 0
  | .binary l r => 1 + Nat.max l.splitDepth r.splitDepth

/-- Exact Horton–Strahler balanced-doubling order (`D_strahler^{1Q}`). -/
def strahler : MissTree → Nat
  | .empty => 0
  | .leaf => 0
  | .binary l r =>
    let sl := l.strahler
    let sr := r.strahler
    if sl = sr then sl + 1 else Nat.max sl sr

/-- Exact two-sided non-linear merge nesting order:
    a binary split `binary l r` is **one-sided affine** if `l.leaves ≤ 1` or `r.leaves ≤ 1`,
    and **two-sided non-linear** iff BOTH `l.leaves ≥ 2` and `r.leaves ≥ 2`! -/
def twoSidedOrder : MissTree → Nat
  | .empty => 0
  | .leaf => 0
  | .binary l r =>
    let ol := l.twoSidedOrder
    let or_ := r.twoSidedOrder
    if decide (2 ≤ l.leaves) && decide (2 ≤ r.leaves) then
      if ol = or_ then ol + 1 else Nat.max ol or_
    else
      Nat.max ol or_

/-- Predicate asserting EVERY binary node has non-empty children (maintained by `merge`). -/
def Proper : MissTree → Prop
  | .empty => True
  | .leaf => True
  | .binary l r => l ≠ .empty ∧ r ≠ .empty ∧ l.Proper ∧ r.Proper
theorem merge_proper {l r : MissTree} (hl : l.Proper) (hr : r.Proper) : (merge l r).Proper := by
  cases l with
  | empty => cases r <;> exact hr
  | leaf =>
    cases r with
    | empty => exact hl
    | leaf => exact ⟨(by intro h; cases h), (by intro h; cases h), hl, hr⟩
    | binary _ _ => exact ⟨(by intro h; cases h), (by intro h; cases h), hl, hr⟩
  | binary _ _ =>
    cases r with
    | empty => exact hl
    | leaf => exact ⟨(by intro h; cases h), (by intro h; cases h), hl, hr⟩
    | binary _ _ => exact ⟨(by intro h; cases h), (by intro h; cases h), hl, hr⟩
theorem splitDepth_merge_empty_right (t : MissTree) : (merge t .empty).splitDepth = t.splitDepth := by
  cases t <;> rfl
theorem splitDepth_merge_le (l r : MissTree) : (merge l r).splitDepth ≤ 1 + Nat.max l.splitDepth r.splitDepth := by
  cases l with
  | empty =>
    simp only [merge, splitDepth]; have h : Nat.max 0 r.splitDepth = r.splitDepth := Nat.max_eq_right (Nat.zero_le _); omega
  | leaf =>
    cases r with
    | empty => simp only [merge, splitDepth]; omega
    | leaf => simp only [merge, splitDepth]; omega
    | binary _ _ => simp only [merge, splitDepth]; omega
  | binary l1 l2 =>
    cases r with
    | empty =>
      simp only [merge]; have h : Nat.max (MissTree.binary l1 l2).splitDepth 0 = (MissTree.binary l1 l2).splitDepth := Nat.max_eq_left (Nat.zero_le _)
      change (MissTree.binary l1 l2).splitDepth ≤ 1 + Nat.max (MissTree.binary l1 l2).splitDepth 0
      omega
    | leaf => simp only [merge, splitDepth]; omega
    | binary _ _ => simp only [merge, splitDepth]; omega
theorem leaves_merge (l r : MissTree) : (merge l r).leaves = l.leaves + r.leaves := by
  cases l <;> cases r <;> simp [merge, leaves]
theorem leaves_pos_of_ne_empty {t : MissTree} (hp : t.Proper) (hne : t ≠ .empty) : 1 ≤ t.leaves := by
  induction t with
  | empty => exact False.elim (hne rfl)
  | leaf => exact Nat.le_refl 1
  | binary l r ihl ihr =>
    rcases hp with ⟨hlne, _, hlp, _⟩; unfold leaves; have h1 := ihl hlp hlne; omega
theorem leaves_eq_zero_iff {t : MissTree} (hp : t.Proper) : t.leaves = 0 ↔ t = .empty := by
  constructor
  · intro hz
    cases t with
    | empty => rfl
    | leaf => simp [leaves] at hz
    | binary l r =>
      have hpos := leaves_pos_of_ne_empty hp (by intro h; cases h); omega
  · intro heq; subst heq; rfl

/-- **HORTON–STRAHLER EXPONENTIAL LOWER BOUND**:
    Every non-empty proper miss call tree of Horton–Strahler order `s` has at least `2 ^ s` misses! -/
theorem two_pow_strahler_le_leaves {t : MissTree} (hp : t.Proper) (hne : t ≠ .empty) :
    2 ^ t.strahler ≤ t.leaves := by
  induction t with
  | empty => exact False.elim (hne rfl)
  | leaf => decide
  | binary l r ihl ihr =>
    rcases hp with ⟨hlne, hrne, hlp, hrp⟩; have hL := ihl hlp hlne; have hR := ihr hrp hrne; unfold strahler leaves; dsimp only
    by_cases heq : l.strahler = r.strahler
    · rw [if_pos heq, Nat.pow_succ, heq]
      rw [heq] at hL; omega
    · rw [if_neg heq]
      by_cases hle : l.strahler ≤ r.strahler
      · have hm : Nat.max l.strahler r.strahler = r.strahler := Nat.max_eq_right hle
        rw [hm]; omega
      · have hm : Nat.max l.strahler r.strahler = l.strahler := Nat.max_eq_left (by omega)
        rw [hm]; omega
theorem strahler_le_splitDepth (t : MissTree) : t.strahler ≤ t.splitDepth := by
  induction t with
  | empty => exact Nat.le_refl 0
  | leaf => exact Nat.le_refl 0
  | binary l r ihl ihr =>
    unfold strahler splitDepth; dsimp only; have hmax1 : l.splitDepth ≤ Nat.max l.splitDepth r.splitDepth := Nat.le_max_left _ _
    have hmax2 : r.splitDepth ≤ Nat.max l.splitDepth r.splitDepth := Nat.le_max_right _ _
    by_cases heq : l.strahler = r.strahler
    · rw [if_pos heq]; omega
    · rw [if_neg heq]
      have hm : Nat.max l.strahler r.strahler ≤ Nat.max l.splitDepth r.splitDepth := Nat.max_le.mpr ⟨Nat.le_trans ihl hmax1, Nat.le_trans ihr hmax2⟩; omega

/-- Exact Pascal-sum recurrence `pascalSum h r = ∑_{j=0}^{r} C(h, j)`:
    exact maximum number of leaves of ANY binary tree with split depth `≤ h` and Strahler order `≤ r`! -/
def pascalSum : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | h + 1, r + 1 => pascalSum h (r + 1) + pascalSum h r
theorem pascalSum_mono_h : ∀ (h1 h2 r : Nat), h1 ≤ h2 → pascalSum h1 r ≤ pascalSum h2 r := by
  intro h1 h2 r hle
  induction h2 generalizing h1 r with
  | zero =>
    have heq : h1 = 0 := by omega
    subst heq; exact Nat.le_refl _
  | succ h2' ih =>
    by_cases heq : h1 = h2' + 1
    · subst heq; exact Nat.le_refl _
    · have h1le : h1 ≤ h2' := by omega
      have hstep : pascalSum h2' r ≤ pascalSum (h2' + 1) r := by
        cases r with
        | zero => cases h2' <;> simp [pascalSum]
        | succ r' =>
          have he : pascalSum (h2' + 1) (r' + 1) = pascalSum h2' (r' + 1) + pascalSum h2' r' := rfl; omega
      exact Nat.le_trans (ih h1 r h1le) hstep
theorem pascalSum_mono_r : ∀ (h r1 r2 : Nat), r1 ≤ r2 → pascalSum h r1 ≤ pascalSum h r2 := by
  intro h
  induction h with
  | zero => intro _ _ _; simp [pascalSum]
  | succ h' ih =>
    intro r1 r2 hle
    cases r1 with
    | zero =>
      cases r2 with
      | zero => exact Nat.le_refl 1
      | succ r2' =>
        have hpos : ∀ a b : Nat, 1 ≤ pascalSum a b := by
          intro a; induction a with
          | zero => intro _; exact Nat.le_refl 1
          | succ a' iha =>
            intro b; cases b with
            | zero => exact Nat.le_refl 1
            | succ b' =>
              have he : pascalSum (a' + 1) (b' + 1) = pascalSum a' (b' + 1) + pascalSum a' b' := rfl; have := iha b'; omega
        have he : pascalSum (h' + 1) (r2' + 1) = pascalSum h' (r2' + 1) + pascalSum h' r2' := rfl; have hp := hpos h' r2'
        have hz : pascalSum (h' + 1) 0 = 1 := rfl; omega
    | succ r1' =>
      cases r2 with
      | zero => exact False.elim (by omega)
      | succ r2' =>
        have he1 : pascalSum (h' + 1) (r1' + 1) = pascalSum h' (r1' + 1) + pascalSum h' r1' := rfl
        have he2 : pascalSum (h' + 1) (r2' + 1) = pascalSum h' (r2' + 1) + pascalSum h' r2' := rfl; have h1 := ih (r1' + 1) (r2' + 1) hle
        have h2 := ih r1' r2' (by omega); omega
theorem pascalSum_le_pow : ∀ (h r : Nat), pascalSum h r ≤ (h + 1) ^ r := by
  intro h
  induction h with
  | zero =>
    intro r; simp [pascalSum]
  | succ h' ih =>
    intro r
    cases r with
    | zero => simp [pascalSum]
    | succ r' =>
      have he : pascalSum (h' + 1) (r' + 1) = pascalSum h' (r' + 1) + pascalSum h' r' := rfl; have h1 := ih (r' + 1)
      have h2 := ih r'; have hbase : (h' + 1) ^ r' ≤ (h' + 2) ^ r' := nat_pow_mono_base (by omega)
      have hmul : (h' + 1) ^ (r' + 1) + (h' + 1) ^ r' = (h' + 1) ^ r' * (h' + 2) := by
        rw [Nat.pow_succ]
        have hstep : (h' + 1) ^ r' * (h' + 2) = (h' + 1) ^ r' * (h' + 1) + (h' + 1) ^ r' := by
          rw [show h' + 2 = (h' + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
        omega
      have hmul2 : (h' + 2) ^ (r' + 1) = (h' + 2) ^ r' * (h' + 2) := Nat.pow_succ _ _
      have hle_mul : (h' + 1) ^ r' * (h' + 2) ≤ (h' + 2) ^ r' * (h' + 2) := Nat.mul_le_mul_right (h' + 2) hbase
      change pascalSum (h' + 1) (r' + 1) ≤ (h' + 2) ^ (r' + 1)
      omega

/-- **EXACT PASCAL-COMB POLYNOMIAL CONSERVATION THEOREM**:
    For EVERY proper miss call tree `t`,
    `t.leaves ≤ pascalSum t.splitDepth t.strahler ≤ (t.splitDepth + 1) ^ t.strahler`!
    Eliminates exponential `2 ^ splitDepth` blowup on arbitrary linear combs! -/
theorem leaves_le_pascalSum (t : MissTree) : t.leaves ≤ pascalSum t.splitDepth t.strahler := by
  induction t with
  | empty => simp [leaves, splitDepth, strahler, pascalSum]
  | leaf => simp [leaves, splitDepth, strahler, pascalSum]
  | binary l r ihl ihr =>
    unfold leaves splitDepth strahler; dsimp only
    let h := Nat.max l.splitDepth r.splitDepth
    have hcomm : 1 + h = h + 1 := Nat.add_comm 1 h
    change l.leaves + r.leaves ≤ pascalSum (1 + h) (if l.strahler = r.strahler then l.strahler + 1 else Nat.max l.strahler r.strahler)
    rw [hcomm]; have hL_le : l.leaves ≤ pascalSum h l.strahler := Nat.le_trans ihl (pascalSum_mono_h l.splitDepth h l.strahler (Nat.le_max_left _ _))
    have hR_le : r.leaves ≤ pascalSum h r.strahler := Nat.le_trans ihr (pascalSum_mono_h r.splitDepth h r.strahler (Nat.le_max_right _ _))
    by_cases heq : l.strahler = r.strahler
    · rw [if_pos heq]
      have he : pascalSum (h + 1) (l.strahler + 1) = pascalSum h (l.strahler + 1) + pascalSum h l.strahler := rfl
      have hL' : l.leaves ≤ pascalSum h (l.strahler + 1) := Nat.le_trans hL_le (pascalSum_mono_r h l.strahler (l.strahler + 1) (by omega)); rw [← heq] at hR_le
      omega
    · rw [if_neg heq]
      by_cases hlr : l.strahler < r.strahler
      · have hmax : Nat.max l.strahler r.strahler = r.strahler := Nat.max_eq_right (by omega)
        rw [hmax]
        cases hr : r.strahler with
        | zero => exact False.elim (by omega)
        | succ s' =>
          have he : pascalSum (h + 1) (s' + 1) = pascalSum h (s' + 1) + pascalSum h s' := rfl
          have hL' : l.leaves ≤ pascalSum h s' := Nat.le_trans hL_le (pascalSum_mono_r h l.strahler s' (by omega)); rw [hr] at hR_le; omega
      · have hrl : r.strahler < l.strahler := by omega
        have hmax : Nat.max l.strahler r.strahler = l.strahler := Nat.max_eq_left (by omega); rw [hmax]
        cases hl : l.strahler with
        | zero => exact False.elim (by omega)
        | succ s' =>
          have he : pascalSum (h + 1) (s' + 1) = pascalSum h (s' + 1) + pascalSum h s' := rfl
          have hR' : r.leaves ≤ pascalSum h s' := Nat.le_trans hR_le (pascalSum_mono_r h r.strahler s' (by omega)); rw [hl] at hL_le; omega
theorem leaves_le_pow_strahler (t : MissTree) : t.leaves ≤ (t.splitDepth + 1) ^ t.strahler :=
  Nat.le_trans (leaves_le_pascalSum t) (pascalSum_le_pow t.splitDepth t.strahler)

/-- **ONE-SIDED AFFINE MERGE CONSERVATION**:
    For EVERY proper miss call tree `t`:
    - If `t.twoSidedOrder = 0` (every binary split has at least one 1-leaf / piece-affine side!),
      then `t.strahler ≤ 1` (and `t.leaves ≤ t.splitDepth + 1` — LINEAR IN COMB DEPTH!);
    - In general, `t.strahler ≤ t.twoSidedOrder + 1`! -/
theorem strahler_le_twoSidedOrder_add_one {t : MissTree} (hp : t.Proper) :
    t.strahler ≤ t.twoSidedOrder + 1 := by
  induction t with
  | empty => exact Nat.zero_le 1
  | leaf => exact Nat.zero_le 1
  | binary l r ihl ihr =>
    rcases hp with ⟨hlne, hrne, hlp, hrp⟩; have hL := ihl hlp; have hR := ihr hrp; unfold strahler twoSidedOrder; dsimp only
    have hmax_o1 : l.twoSidedOrder ≤ Nat.max l.twoSidedOrder r.twoSidedOrder := Nat.le_max_left _ _
    have hmax_o2 : r.twoSidedOrder ≤ Nat.max l.twoSidedOrder r.twoSidedOrder := Nat.le_max_right _ _
    by_cases h2L : 2 ≤ l.leaves
    · by_cases h2R : 2 ≤ r.leaves
      · have hb : (decide (2 ≤ l.leaves) && decide (2 ≤ r.leaves)) = true := by simp [h2L, h2R]
        rw [hb]; simp only [ite_true]
        by_cases heqS : l.strahler = r.strahler
        · rw [if_pos heqS]
          by_cases heqO : l.twoSidedOrder = r.twoSidedOrder
          · rw [if_pos heqO]; omega
          · rw [if_neg heqO]
            by_cases hol : l.twoSidedOrder < r.twoSidedOrder
            · have hm : Nat.max l.twoSidedOrder r.twoSidedOrder = r.twoSidedOrder := Nat.max_eq_right (by omega)
              rw [hm]; omega
            · have hm : Nat.max l.twoSidedOrder r.twoSidedOrder = l.twoSidedOrder := Nat.max_eq_left (by omega)
              rw [hm]; omega
        · rw [if_neg heqS]
          have hms : Nat.max l.strahler r.strahler ≤ Nat.max l.twoSidedOrder r.twoSidedOrder + 1 :=
            Nat.max_le.mpr ⟨Nat.le_trans hL (by omega), Nat.le_trans hR (by omega)⟩
          by_cases heqO : l.twoSidedOrder = r.twoSidedOrder
          · rw [if_pos heqO]
            have hmo : Nat.max l.twoSidedOrder r.twoSidedOrder = l.twoSidedOrder := by rw [← heqO]; exact Nat.max_eq_left (Nat.le_refl _)
            omega
          · rw [if_neg heqO]; omega
      · -- Right side has `r.leaves ≤ 1`, hence `r.strahler = 0`!
        have hr_pow := two_pow_strahler_le_leaves hrp hrne
        have hr0 : r.strahler = 0 := by
          cases h : r.strahler with
          | zero => rfl
          | succ s' =>
            rw [h] at hr_pow; have h2 : 2 ^ 1 ≤ 2 ^ (s' + 1) := nat_pow_mono_exp (by omega) (by omega); have h2' : 2 ≤ 2 ^ (s' + 1) := h2; omega
        have hb : (decide (2 ≤ l.leaves) && decide (2 ≤ r.leaves)) = false := by simp [h2R]
        rw [hb]; simp only [Bool.false_eq_true, ite_false]; rw [hr0]
        by_cases hl0 : l.strahler = 0
        · rw [if_pos hl0]; omega
        · rw [if_neg hl0]
          have hm : Nat.max l.strahler 0 = l.strahler := Nat.max_eq_left (Nat.zero_le _); rw [hm]; omega
    · -- Left side has `l.leaves ≤ 1`, hence `l.strahler = 0`!
      have hl_pow := two_pow_strahler_le_leaves hlp hlne
      have hl0 : l.strahler = 0 := by
        cases h : l.strahler with
        | zero => rfl
        | succ s' =>
          rw [h] at hl_pow; have h2 : 2 ^ 1 ≤ 2 ^ (s' + 1) := nat_pow_mono_exp (by omega) (by omega); have h2' : 2 ≤ 2 ^ (s' + 1) := h2; omega
      have hb : (decide (2 ≤ l.leaves) && decide (2 ≤ r.leaves)) = false := by simp [h2L]
      rw [hb]; simp only [Bool.false_eq_true, ite_false]; rw [hl0]
      by_cases hr0 : 0 = r.strahler
      · rw [if_pos hr0]; omega
      · rw [if_neg hr0]
        have hm : Nat.max 0 r.strahler = r.strahler := Nat.max_eq_right (Nat.zero_le _); rw [hm]; omega

end MissTree

-- =============================================================================
-- Executable Call-Tree & Chronological Miss-Trace Instrumented Engine
-- (`evalGateCT`, `runDAGQueriesCT`, `0`-Postulate Exact Observational Parity!)
-- =============================================================================

structure EvalCTRes where
  piece     : MergedBitPiece
  out       : Dyad
  cache     : DAGCache
  misses    : Nat
  calls     : Nat
  ramOps    : Nat
  tree      : Nat → MissTree
  missTrace : Nat → List (Dyad × Nat)
def emptyTreeMap : Nat → MissTree := fun _ => .empty
def singleLeafTree (v : Nat) : Nat → MissTree := fun tgt => if tgt = v then .leaf else .empty
def mergeTreeMap (t1 t2 : Nat → MissTree) : Nat → MissTree := fun tgt => MissTree.merge (t1 tgt) (t2 tgt)
def emptyTraceMap : Nat → List (Dyad × Nat) := fun _ => []
def singleTraceMap (v : Nat) (pt : Dyad × Nat) : Nat → List (Dyad × Nat) :=
  fun tgt => if tgt = v then [pt] else []
def appendTraceMap (m1 m2 : Nat → List (Dyad × Nat)) : Nat → List (Dyad × Nat) :=
  fun tgt => m1 tgt ++ m2 tgt

/-- Exact dynamic call-tree + chronological lift-depth miss-trace evaluator on `CompDAG`.
    Records for EVERY target gate `tgt`:
    - `tree tgt`: exact binary miss call tree (giving exact `D_calltree^{1Q}` and `D_strahler^{1Q}`!),
    - `missTrace tgt`: exact chronological list of `(probe_x, lift_depth)` pairs where `tgt` missed!
    Bit-for-bit identical in `(piece, out, cache, misses, calls, ramOps)` to core `evalGate` (`∅` postulates!). -/
def evalGateCT (dag : List DAGGate) (C0 : Nat) :
    Nat → DAGCache → Nat → Dyad → Nat → EvalCTRes
  | 0, c, _, x, _ => ⟨MergedBitPiece.pieceId, x, c, 0, 1, C0, emptyTreeMap, emptyTraceMap⟩
  | fuel + 1, c, v, x, ld =>
    let scanCost := (c v).length + C0
    match findCoveringPiece (c v) x with
    | some pc => ⟨pc, pc.apply x, c, 0, 1, scanCost, emptyTreeMap, emptyTraceMap⟩
    | none =>
      let selfTree := singleLeafTree v
      let selfTrace := singleTraceMap v (x, ld)
      match dag.getD v .id with
      | .id =>
        let pc := MergedBitPiece.pieceId
        ⟨pc, pc.apply x, insertAt c v pc, 1, 1, scanCost, selfTree, selfTrace⟩
      | .genx =>
        let pc := MergedBitPiece.pieceGenx x
        ⟨pc, pc.apply x, insertAt c v pc, 1, 1, scanCost, selfTree, selfTrace⟩
      | .genX =>
        let pc := MergedBitPiece.pieceGenX x
        ⟨pc, pc.apply x, insertAt c v pc, 1, 1, scanCost, selfTree, selfTrace⟩
      | .lift u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceLiftLow
          ⟨pc, pc.apply x, insertAt c v pc, 1, 1, scanCost, selfTree, selfTrace⟩
        else
          let r1 := evalGateCT dag C0 fuel c u (Dyad.subOne x) (ld + 1)
          let pc := MergedBitPiece.liftPiece r1.piece
          ⟨pc, pc.apply x, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps,
            mergeTreeMap r1.tree selfTree, appendTraceMap r1.missTrace selfTrace⟩
      | .bfBridge u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceBFFirewall
          ⟨pc, pc.apply x, insertAt c v pc, 1, 1, scanCost, selfTree, selfTrace⟩
        else
          let r1 := evalGateCT dag C0 fuel c u (Dyad.subOne x) (ld + 1)
          let pLift := MergedBitPiece.liftPiece r1.piece
          let y1 := pLift.apply x
          let pX := MergedBitPiece.pieceGenX y1
          let pc := MergedBitPiece.comp pLift pX
          ⟨pc, pc.apply x, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps,
            mergeTreeMap r1.tree selfTree, appendTraceMap r1.missTrace selfTrace⟩
      | .nbBridge u =>
        let pX := MergedBitPiece.pieceGenX x
        let y1 := pX.apply x
        let r1 := evalGateCT dag C0 fuel c u y1 ld
        let pc := MergedBitPiece.comp pX r1.piece
        ⟨pc, pc.apply x, insertAt r1.cache v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps,
          mergeTreeMap r1.tree selfTree, appendTraceMap r1.missTrace selfTrace⟩
      | .cat u w =>
        let r1 := evalGateCT dag C0 fuel c u x ld
        let r2 := evalGateCT dag C0 fuel r1.cache w r1.out ld
        let pc := MergedBitPiece.comp r1.piece r2.piece
        ⟨pc, pc.apply x, insertAt r2.cache v pc, r1.misses + r2.misses + 1, r1.calls + r2.calls + 1,
          scanCost + r1.ramOps + r2.ramOps,
          mergeTreeMap (mergeTreeMap r1.tree r2.tree) selfTree,
          appendTraceMap (appendTraceMap r1.missTrace r2.missTrace) selfTrace⟩

/-- Exact zero-postulate (`∅`) observational parity between `evalGateCT` and core `evalGate`! -/
theorem evalGateCT_eq_evalGate (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad) (ld : Nat),
      let rCT := evalGateCT dag C0 fuel c v x ld
      let rE  := evalGate dag C0 fuel c v x
      rCT.piece = rE.piece ∧ rCT.out = rE.out ∧ rCT.cache = rE.cache ∧
      rCT.misses = rE.misses ∧ rCT.calls = rE.calls ∧ rCT.ramOps = rE.ramOps := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ f ih =>
    intro c v x ld; unfold evalGateCT evalGate; dsimp only
    cases findCoveringPiece (c v) x with
    | some _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | none =>
      dsimp only
      cases dag.getD v .id with
      | id => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | genx => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | genX => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | lift u =>
        cases Dyad.leb x Dyad.one with
        | true => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | false =>
          dsimp only; rcases ih c u (Dyad.subOne x) (ld + 1) with ⟨hp, _, hc, hm, hcl, hr⟩; rw [hp, hc, hm, hcl, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | bfBridge u =>
        cases Dyad.leb x Dyad.one with
        | true => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | false =>
          dsimp only; rcases ih c u (Dyad.subOne x) (ld + 1) with ⟨hp, _, hc, hm, hcl, hr⟩; rw [hp, hc, hm, hcl, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | nbBridge u =>
        dsimp only; rcases ih c u ((MergedBitPiece.pieceGenX x).apply x) ld with ⟨hp, _, hc, hm, hcl, hr⟩
        rw [hp, hc, hm, hcl, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | cat u w =>
        dsimp only; rcases ih c u x ld with ⟨hp1, ho1, hc1, hm1, hcl1, hr1⟩
        have h2 := ih (evalGate dag C0 f c u x).cache w (evalGate dag C0 f c u x).out ld; rw [hc1, ho1]
        rcases h2 with ⟨hp2, _, hc2, hm2, hcl2, hr2⟩; rw [hp1, hp2, hc2, hm1, hm2, hcl1, hcl2, hr1, hr2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem evalGateCT_tree_empty_of_lt {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v tgt : Nat) (x : Dyad) (ld : Nat),
      v < dag.length → v < fuel → v < tgt →
      (evalGateCT dag C0 fuel c v x ld).tree tgt = .empty ∧
      (evalGateCT dag C0 fuel c v x ld).missTrace tgt = [] := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hf _; exact False.elim (by omega)
  | succ f ih =>
    intro c v tgt x ld hv hf hvt; have hgate := hwf v hv; have hne : tgt ≠ v := by omega
    unfold evalGateCT; dsimp only
    cases findCoveringPiece (c v) x with
    | some _ => exact ⟨rfl, rfl⟩
    | none =>
      dsimp only; have hselfT : singleLeafTree v tgt = .empty := by simp [singleLeafTree, hne]
      have hselfTr : singleTraceMap v (x, ld) tgt = [] := by simp [singleTraceMap, hne]
      cases hg : dag.getD v .id with
      | id => exact ⟨hselfT, hselfTr⟩
      | genx => exact ⟨hselfT, hselfTr⟩
      | genX => exact ⟨hselfT, hselfTr⟩
      | lift u =>
        rw [hg] at hgate
        cases Dyad.leb x Dyad.one with
        | true => simp only [ite_true]; exact ⟨hselfT, hselfTr⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, mergeTreeMap, appendTraceMap]
          have h1 := ih c u tgt (Dyad.subOne x) (ld + 1) (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvt)
          rw [h1.1, h1.2, hselfT, hselfTr]; exact ⟨rfl, rfl⟩
      | bfBridge u =>
        rw [hg] at hgate
        cases Dyad.leb x Dyad.one with
        | true => simp only [ite_true]; exact ⟨hselfT, hselfTr⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, mergeTreeMap, appendTraceMap]
          have h1 := ih c u tgt (Dyad.subOne x) (ld + 1) (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvt)
          rw [h1.1, h1.2, hselfT, hselfTr]; exact ⟨rfl, rfl⟩
      | nbBridge u =>
        rw [hg] at hgate; dsimp only [mergeTreeMap, appendTraceMap]
        have h1 := ih c u tgt ((MergedBitPiece.pieceGenX x).apply x) ld (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvt)
        rw [h1.1, h1.2, hselfT, hselfTr]; exact ⟨rfl, rfl⟩
      | cat u w =>
        rw [hg] at hgate; dsimp only [mergeTreeMap, appendTraceMap]; have h1 := ih c u tgt x ld (Nat.lt_trans hgate.1 hv) (by omega) (Nat.lt_trans hgate.1 hvt)
        have h2 := ih (evalGateCT dag C0 f c u x ld).cache w tgt (evalGateCT dag C0 f c u x ld).out ld
          (Nat.lt_trans hgate.2 hv) (by omega) (Nat.lt_trans hgate.2 hvt)
        rw [h1.1, h2.1, h1.2, h2.2, hselfT, hselfTr]; exact ⟨rfl, rfl⟩

/-- Exact structural invariants of `evalGateCT`:
    1. `(r.tree tgt).Proper`,
    2. **EXACT WIDTH-DELTA = LEAVES = TRACE-LENGTH**:
       `(c tgt).length + (r.tree tgt).leaves = (r.cache tgt).length`
       AND `(r.missTrace tgt).length = (r.tree tgt).leaves`!
    3. **EXACT DAG HEIGHT BOUND**: `(r.tree tgt).splitDepth ≤ v`! -/
theorem evalGateCT_invariants {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v tgt : Nat) (x : Dyad) (ld : Nat),
      v < dag.length → v < fuel →
      let r := evalGateCT dag C0 fuel c v x ld
      (r.tree tgt).Proper ∧
      (c tgt).length + (r.tree tgt).leaves = (r.cache tgt).length ∧
      (r.missTrace tgt).length = (r.tree tgt).leaves ∧
      (r.tree tgt).splitDepth ≤ v := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v tgt x ld hv hf; have hgate := hwf v hv; unfold evalGateCT; dsimp only
    cases findCoveringPiece (c v) x with
    | some _ =>
      exact ⟨trivial, by simp [emptyTreeMap, MissTree.leaves], by simp [emptyTraceMap, emptyTreeMap, MissTree.leaves], Nat.zero_le v⟩
    | none =>
      dsimp only; have hselfP : (singleLeafTree v tgt).Proper := by unfold singleLeafTree; by_cases h : tgt = v <;> simp [h, MissTree.Proper]
      have hselfL : (singleTraceMap v (x, ld) tgt).length = (singleLeafTree v tgt).leaves := by
        unfold singleTraceMap singleLeafTree; by_cases h : tgt = v <;> simp [h, MissTree.leaves]
      have hinsLen : ∀ (c' : DAGCache) (pc : MergedBitPiece),
          (insertAt c' v pc tgt).length = (c' tgt).length + (singleLeafTree v tgt).leaves := by
        intro c' pc; unfold insertAt singleLeafTree
        by_cases h : tgt = v
        · subst h; simp [MissTree.leaves]
        · simp [h, MissTree.leaves]
      have hleafDep : (singleLeafTree v tgt).splitDepth = 0 := by unfold singleLeafTree; by_cases h : tgt = v <;> simp [h, MissTree.splitDepth]
      cases hg : dag.getD v .id with
      | id =>
        exact ⟨hselfP, by rw [hinsLen], hselfL, by rw [hleafDep]; exact Nat.zero_le v⟩
      | genx =>
        exact ⟨hselfP, by rw [hinsLen], hselfL, by rw [hleafDep]; exact Nat.zero_le v⟩
      | genX =>
        exact ⟨hselfP, by rw [hinsLen], hselfL, by rw [hleafDep]; exact Nat.zero_le v⟩
      | lift u =>
        rw [hg] at hgate
        cases Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]; exact ⟨hselfP, by rw [hinsLen], hselfL, by rw [hleafDep]; exact Nat.zero_le v⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, mergeTreeMap, appendTraceMap]; have h1 := ih c u tgt (Dyad.subOne x) (ld + 1) (Nat.lt_trans hgate hv) (by omega)
          have hemp_fn : tgt = v → (evalGateCT dag C0 f c u (Dyad.subOne x) (ld + 1)).tree tgt = .empty := fun htv => by
            subst htv
            exact (evalGateCT_tree_empty_of_lt hwf C0 f c u tgt (Dyad.subOne x) (ld + 1)
              (Nat.lt_trans hgate hv) (by omega) hgate).1
          generalize hr1 : evalGateCT dag C0 f c u (Dyad.subOne x) (ld + 1) = r1 at h1 hemp_fn ⊢
          rcases h1 with ⟨hp1, hlen1, htr1, hdep1⟩
          have hdep_m : (MissTree.merge (r1.tree tgt) (singleLeafTree v tgt)).splitDepth ≤ v := by
            by_cases htv : tgt = v
            · rw [hemp_fn htv]; subst htv; simp [singleLeafTree, MissTree.merge, MissTree.splitDepth]
            · have hs : singleLeafTree v tgt = .empty := by simp [singleLeafTree, htv]
              rw [hs, MissTree.splitDepth_merge_empty_right]; omega
          refine ⟨MissTree.merge_proper hp1 hselfP, ?_, ?_, hdep_m⟩
          · rw [MissTree.leaves_merge, hinsLen]; omega
          · rw [List.length_append, MissTree.leaves_merge, htr1, hselfL]
      | bfBridge u =>
        rw [hg] at hgate
        cases Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]; exact ⟨hselfP, by rw [hinsLen], hselfL, by rw [hleafDep]; exact Nat.zero_le v⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, mergeTreeMap, appendTraceMap]; have h1 := ih c u tgt (Dyad.subOne x) (ld + 1) (Nat.lt_trans hgate hv) (by omega)
          have hemp_fn : tgt = v → (evalGateCT dag C0 f c u (Dyad.subOne x) (ld + 1)).tree tgt = .empty := fun htv => by
            subst htv
            exact (evalGateCT_tree_empty_of_lt hwf C0 f c u tgt (Dyad.subOne x) (ld + 1)
              (Nat.lt_trans hgate hv) (by omega) hgate).1
          generalize hr1 : evalGateCT dag C0 f c u (Dyad.subOne x) (ld + 1) = r1 at h1 hemp_fn ⊢
          rcases h1 with ⟨hp1, hlen1, htr1, hdep1⟩
          have hdep_m : (MissTree.merge (r1.tree tgt) (singleLeafTree v tgt)).splitDepth ≤ v := by
            by_cases htv : tgt = v
            · rw [hemp_fn htv]; subst htv; simp [singleLeafTree, MissTree.merge, MissTree.splitDepth]
            · have hs : singleLeafTree v tgt = .empty := by simp [singleLeafTree, htv]
              rw [hs, MissTree.splitDepth_merge_empty_right]; omega
          refine ⟨MissTree.merge_proper hp1 hselfP, ?_, ?_, hdep_m⟩
          · rw [MissTree.leaves_merge, hinsLen]; omega
          · rw [List.length_append, MissTree.leaves_merge, htr1, hselfL]
      | nbBridge u =>
        rw [hg] at hgate; dsimp only [mergeTreeMap, appendTraceMap]
        have h1 := ih c u tgt ((MergedBitPiece.pieceGenX x).apply x) ld (Nat.lt_trans hgate hv) (by omega)
        have hemp_fn : tgt = v → (evalGateCT dag C0 f c u ((MergedBitPiece.pieceGenX x).apply x) ld).tree tgt = .empty := fun htv => by
          subst htv
          exact (evalGateCT_tree_empty_of_lt hwf C0 f c u tgt _ ld
            (Nat.lt_trans hgate hv) (by omega) hgate).1
        generalize hr1 : evalGateCT dag C0 f c u ((MergedBitPiece.pieceGenX x).apply x) ld = r1 at h1 hemp_fn ⊢
        rcases h1 with ⟨hp1, hlen1, htr1, hdep1⟩
        have hdep_m : (MissTree.merge (r1.tree tgt) (singleLeafTree v tgt)).splitDepth ≤ v := by
          by_cases htv : tgt = v
          · rw [hemp_fn htv]; subst htv; simp [singleLeafTree, MissTree.merge, MissTree.splitDepth]
          · have hs : singleLeafTree v tgt = .empty := by simp [singleLeafTree, htv]
            rw [hs, MissTree.splitDepth_merge_empty_right]; omega
        refine ⟨MissTree.merge_proper hp1 hselfP, ?_, ?_, hdep_m⟩
        · rw [MissTree.leaves_merge, hinsLen]; omega
        · rw [List.length_append, MissTree.leaves_merge, htr1, hselfL]
      | cat u w =>
        rw [hg] at hgate; dsimp only [mergeTreeMap, appendTraceMap]; have h1 := ih c u tgt x ld (Nat.lt_trans hgate.1 hv) (by omega)
        have h2 := ih (evalGateCT dag C0 f c u x ld).cache w tgt (evalGateCT dag C0 f c u x ld).out ld
          (Nat.lt_trans hgate.2 hv) (by omega)
        have hemp1 : tgt = v → (evalGateCT dag C0 f c u x ld).tree tgt = .empty := fun htv => by
          subst htv; exact (evalGateCT_tree_empty_of_lt hwf C0 f c u tgt x ld (Nat.lt_trans hgate.1 hv) (by omega) hgate.1).1
        have hemp2 : tgt = v → (evalGateCT dag C0 f (evalGateCT dag C0 f c u x ld).cache w (evalGateCT dag C0 f c u x ld).out ld).tree tgt = .empty := fun htv => by
          subst htv
          exact (evalGateCT_tree_empty_of_lt hwf C0 f (evalGateCT dag C0 f c u x ld).cache w tgt
            (evalGateCT dag C0 f c u x ld).out ld (Nat.lt_trans hgate.2 hv) (by omega) hgate.2).1
        generalize hr1 : evalGateCT dag C0 f c u x ld = r1 at h1 h2 hemp1 hemp2 ⊢
        generalize hr2 : evalGateCT dag C0 f r1.cache w r1.out ld = r2 at h2 hemp2 ⊢
        rcases h1 with ⟨hp1, hlen1, htr1, hdep1⟩; rcases h2 with ⟨hp2, hlen2, htr2, hdep2⟩
        have hdep_12 : (MissTree.merge (r1.tree tgt) (r2.tree tgt)).splitDepth ≤ v := by
          have hm := MissTree.splitDepth_merge_le (r1.tree tgt) (r2.tree tgt)
          have hmx : Nat.max (r1.tree tgt).splitDepth (r2.tree tgt).splitDepth ≤ v - 1 := Nat.max_le.mpr ⟨by omega, by omega⟩
          omega
        have hdep_m : (MissTree.merge (MissTree.merge (r1.tree tgt) (r2.tree tgt)) (singleLeafTree v tgt)).splitDepth ≤ v := by
          by_cases htv : tgt = v
          · rw [hemp1 htv, hemp2 htv]; subst htv; simp [singleLeafTree, MissTree.merge, MissTree.splitDepth]
          · have hs : singleLeafTree v tgt = .empty := by simp [singleLeafTree, htv]
            rw [hs, MissTree.splitDepth_merge_empty_right]; exact hdep_12
        refine ⟨MissTree.merge_proper (MissTree.merge_proper hp1 hp2) hselfP, ?_, ?_, hdep_m⟩
        · rw [MissTree.leaves_merge, MissTree.leaves_merge, hinsLen]; omega
        · rw [List.length_append, List.length_append, MissTree.leaves_merge, MissTree.leaves_merge, htr1, htr2, hselfL]

structure QueryCTLog where
  root      : Nat
  probe     : Dyad
  tree      : Nat → MissTree
  missTrace : Nat → List (Dyad × Nat)

structure BatchCTRes where
  outputs     : List Dyad
  cache       : DAGCache
  queryLogs   : List QueryCTLog
  totalMisses : Nat
  totalCalls  : Nat
  totalRamOps : Nat
def runDAGQueriesCT (dag : List DAGGate) (C0 : Nat) :
    DAGCache → List (Nat × Dyad) → BatchCTRes
  | c, [] => ⟨[], c, [], 0, 0, 0⟩
  | c, (r, x) :: rest =>
    let r1 := evalGateCT dag C0 (r + 1) c r x 0
    let qLog : QueryCTLog := ⟨r, x, r1.tree, r1.missTrace⟩
    let r2 := runDAGQueriesCT dag C0 r1.cache rest
    ⟨r1.out :: r2.outputs, r2.cache, qLog :: r2.queryLogs,
     r1.misses + r2.totalMisses, r1.calls + r2.totalCalls, r1.ramOps + r2.totalRamOps⟩

/-- Exact zero-postulate (`∅`) observational parity between `runDAGQueriesCT` and core `runDAGQueries`! -/
theorem runDAGQueriesCT_eq_runDAGQueries (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (c : DAGCache),
      let rCT := runDAGQueriesCT dag C0 c qs
      let rE  := runDAGQueries dag C0 c qs
      rCT.outputs = rE.outputs ∧ rCT.cache = rE.cache ∧
      rCT.totalMisses = rE.totalMisses ∧ rCT.totalCalls = rE.totalCalls ∧ rCT.totalRamOps = rE.totalRamOps := by
  intro qs
  induction qs with
  | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons q rest ih =>
    rcases q with ⟨r, x⟩; intro c
    unfold runDAGQueriesCT runDAGQueries; dsimp only; rcases evalGateCT_eq_evalGate dag C0 (r + 1) c r x 0 with ⟨_, ho1, hc1, hm1, hcl1, hr1⟩
    rw [ho1, hc1, hm1, hcl1, hr1]; rcases ih (evalGate dag C0 (r + 1) c r x).cache with ⟨ho2, hc2, hm2, hcl2, hr2⟩
    rw [ho2, hc2, hm2, hcl2, hr2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
def strahler1Q (qLog : QueryCTLog) (v : Nat) : Nat := (qLog.tree v).strahler
def callTreeDepth1Q (qLog : QueryCTLog) (v : Nat) : Nat := (qLog.tree v).splitDepth
def misses1Q (qLog : QueryCTLog) (v : Nat) : Nat := (qLog.tree v).leaves
def twoSidedOrder1Q (qLog : QueryCTLog) (v : Nat) : Nat := (qLog.tree v).twoSidedOrder
def maxStrahler1Q (v : Nat) : List QueryCTLog → Nat
  | [] => 0
  | q :: rest => Nat.max (strahler1Q q v) (maxStrahler1Q v rest)
def sumLeaves1Q (v : Nat) : List QueryCTLog → Nat
  | [] => 0
  | q :: rest => misses1Q q v + sumLeaves1Q v rest
theorem runDAGQueriesCT_queryLogs_length (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (c : DAGCache),
      (runDAGQueriesCT dag C0 c qs).queryLogs.length = qs.length
  | [], _ => rfl
  | _ :: rest, c => by
    unfold runDAGQueriesCT; simp [runDAGQueriesCT_queryLogs_length dag C0 rest]
theorem runDAGQueriesCT_width_eq_sumLeaves {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (c : DAGCache) (v : Nat),
      QueriesValid dag.length qs →
      let res := runDAGQueriesCT dag C0 c qs
      (c v).length + sumLeaves1Q v res.queryLogs = (res.cache v).length ∧
      (∀ qLog ∈ res.queryLogs,
        (qLog.tree v).Proper ∧
        (qLog.missTrace v).length = misses1Q qLog v ∧
        callTreeDepth1Q qLog v < dag.length) := by
  intro qs
  induction qs with
  | nil =>
    intro c v _; exact ⟨by simp [runDAGQueriesCT, sumLeaves1Q], fun _ h => by cases h⟩
  | cons q rest ih =>
    rcases q with ⟨r, x⟩; intro c v ⟨hr, _, hrest⟩
    unfold runDAGQueriesCT; dsimp only [sumLeaves1Q]; have h1 := evalGateCT_invariants hwf C0 (r + 1) c r v x 0 hr (Nat.lt_succ_self r)
    have h2 := ih (evalGateCT dag C0 (r + 1) c r x 0).cache v hrest; refine ⟨?_, ?_⟩
    · unfold misses1Q; dsimp only; omega
    · intro qLog hmem
      cases hmem with
      | head =>
        exact ⟨h1.1, h1.2.2.1, Nat.lt_of_le_of_lt h1.2.2.2 hr⟩
      | tail _ ht => exact h2.2 qLog ht

-- =============================================================================
-- SECTION 2: THEOREM 1 — DYADIC GEOMETRY CONSERVATION LAWS CAPPING `strahler1Q`
--            (Bounded Band Re-Entry `bandReentries` + One-Sided Affine Merges
--             + Exact Pascal-Comb Polynomial Width Conservation `Q · (S + 1)^r`)
-- =============================================================================

/-- Lift-shifted dyadic slot band `slot(Φ) = ceil(x) - 1 + ℓ` of a miss event `(x, ℓ)`. -/
def phiSlotOf (pt : Dyad × Nat) : Nat := Dyad.ceilSub1 pt.1 + pt.2

/-- Exact contiguous-run decomposition of a chronological miss trace by `phiSlot` band:
    counts `(bandVisits, distinctBands, bandReentries, maxRunLen)` in one constructive pass!
    Satisfies the EXACT conservation identity `bandVisits = distinctBands + bandReentries`
    AND `trace.length ≤ maxRunLen * bandVisits`! -/
structure BandTraceStats where
  visits      : Nat
  distinct    : Nat
  reentries   : Nat
  maxRunLen   : Nat
  deriving DecidableEq, Repr
def natMemBool (b : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => (b == x) || natMemBool b xs
def bandStatsAux (seen : List Nat) (curBand : Nat) (curRun : Nat)
    (visits distinct reentries maxRun : Nat) : List (Dyad × Nat) → BandTraceStats
  | [] => ⟨visits, distinct, reentries, Nat.max maxRun curRun⟩
  | pt :: rest =>
    let b := phiSlotOf pt
    if b == curBand then
      bandStatsAux seen curBand (curRun + 1) visits distinct reentries maxRun rest
    else
      let maxR' := Nat.max maxRun curRun
      if natMemBool b seen then
        bandStatsAux seen b 1 (visits + 1) distinct (reentries + 1) maxR' rest
      else
        bandStatsAux (b :: seen) b 1 (visits + 1) (distinct + 1) reentries maxR' rest
def bandTraceStats : List (Dyad × Nat) → BandTraceStats
  | [] => ⟨0, 0, 0, 0⟩
  | pt :: rest =>
    let b0 := phiSlotOf pt
    bandStatsAux [b0] b0 1 1 1 0 0 rest
private theorem bandStatsAux_invariants :
    ∀ (tr : List (Dyad × Nat)) (seen : List Nat) (curBand curRun visits distinct reentries maxRun : Nat),
      visits = distinct + reentries →
      1 ≤ visits →
      let st := bandStatsAux seen curBand curRun visits distinct reentries maxRun tr
      st.visits = st.distinct + st.reentries ∧
      curRun + tr.length ≤ st.maxRunLen * (st.visits - visits + 1) ∧
      maxRun ≤ st.maxRunLen ∧
      visits ≤ st.visits := by
  intro tr
  induction tr with
  | nil =>
    intro seen curBand curRun visits distinct reentries maxRun hinv _; unfold bandStatsAux; dsimp only; have hsub : visits - visits + 1 = 1 := by omega
    rw [hsub, Nat.mul_one]; exact ⟨hinv, by simp [Nat.le_max_right], Nat.le_max_left _ _, Nat.le_refl _⟩
  | cons pt rest ih =>
    intro seen curBand curRun visits distinct reentries maxRun hinv hv1; unfold bandStatsAux; dsimp only
    cases hsame : (phiSlotOf pt == curBand) with
    | true =>
      simp only [ite_true]
      have hres := ih seen curBand (curRun + 1) visits distinct reentries maxRun hinv hv1; refine ⟨hres.1, ?_, hres.2.2.1, hres.2.2.2⟩
      simp only [List.length_cons]; omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hmem : natMemBool (phiSlotOf pt) seen with
      | true =>
        simp only [ite_true]
        have hres := ih seen (phiSlotOf pt) 1 (visits + 1) distinct (reentries + 1) (Nat.max maxRun curRun)
          (by omega) (by omega)
        rcases hres with ⟨h1, h2, h3, h4⟩; refine ⟨h1, ?_, Nat.le_trans (Nat.le_max_left _ _) h3, by omega⟩
        have hcur_le : curRun ≤ (bandStatsAux seen (phiSlotOf pt) 1 (visits + 1) distinct (reentries + 1) (Nat.max maxRun curRun) rest).maxRunLen :=
          Nat.le_trans (Nat.le_max_right _ _) h3
        have hstep : (bandStatsAux seen (phiSlotOf pt) 1 (visits + 1) distinct (reentries + 1) (Nat.max maxRun curRun) rest).visits - visits + 1 =
            ((bandStatsAux seen (phiSlotOf pt) 1 (visits + 1) distinct (reentries + 1) (Nat.max maxRun curRun) rest).visits - (visits + 1) + 1) + 1 := by omega
        rw [hstep, Nat.mul_add, Nat.mul_one]; simp only [List.length_cons]; omega
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hres := ih (phiSlotOf pt :: seen) (phiSlotOf pt) 1 (visits + 1) (distinct + 1) reentries (Nat.max maxRun curRun)
          (by omega) (by omega)
        rcases hres with ⟨h1, h2, h3, h4⟩; refine ⟨h1, ?_, Nat.le_trans (Nat.le_max_left _ _) h3, by omega⟩
        have hcur_le : curRun ≤ (bandStatsAux (phiSlotOf pt :: seen) (phiSlotOf pt) 1 (visits + 1) (distinct + 1) reentries (Nat.max maxRun curRun) rest).maxRunLen :=
          Nat.le_trans (Nat.le_max_right _ _) h3
        have hstep : (bandStatsAux (phiSlotOf pt :: seen) (phiSlotOf pt) 1 (visits + 1) (distinct + 1) reentries (Nat.max maxRun curRun) rest).visits - visits + 1 =
            ((bandStatsAux (phiSlotOf pt :: seen) (phiSlotOf pt) 1 (visits + 1) (distinct + 1) reentries (Nat.max maxRun curRun) rest).visits - (visits + 1) + 1) + 1 := by omega
        rw [hstep, Nat.mul_add, Nat.mul_one]; simp only [List.length_cons]; omega

/-- **EXACT BAND-VISIT CONSERVATION IDENTITY & LENGTH BOUND**:
    For EVERY chronological miss trace `tr`:
    1. `(bandTraceStats tr).visits = (bandTraceStats tr).distinct + (bandTraceStats tr).reentries`,
    2. `tr.length ≤ (bandTraceStats tr).maxRunLen * ((bandTraceStats tr).distinct + (bandTraceStats tr).reentries)`! -/
theorem bandTraceStats_conservation (tr : List (Dyad × Nat)) :
    let st := bandTraceStats tr
    st.visits = st.distinct + st.reentries ∧
    tr.length ≤ st.maxRunLen * (st.distinct + st.reentries) := by
  cases tr with
  | nil => exact ⟨rfl, Nat.le_refl 0⟩
  | cons pt rest =>
    unfold bandTraceStats; dsimp only; have h := bandStatsAux_invariants rest [phiSlotOf pt] (phiSlotOf pt) 1 1 1 0 0 rfl (Nat.le_refl 1)
    rcases h with ⟨h1, h2, _, h4⟩; refine ⟨h1, ?_⟩
    have hsub : (bandStatsAux [phiSlotOf pt] (phiSlotOf pt) 1 1 1 0 0 rest).visits - 1 + 1 =
        (bandStatsAux [phiSlotOf pt] (phiSlotOf pt) 1 1 1 0 0 rest).visits := by omega
    rw [hsub, h1] at h2; simp only [List.length_cons]; omega

/-- **THEOREM 1 (`theorem_monotone_band_or_oneSided_affine_caps_strahler`)**:
    Unified constructive conservation law on ANY `DAGWF` `CompDAG` of size `S` and ANY valid query batch
    `qs` of length `Q` (with arbitrary DAG sharing and arbitrary linear comb depth `S`):
    1. **Exact Call-Tree Width & Horton–Strahler Conservation**:
       For every gate `v < S` and query `qLog`:
       - `(cache v).length = ∑_{q ∈ qs} misses1Q q v`,
       - `misses1Q q v > 0 → 2 ^ strahler1Q q v ≤ misses1Q q v`,
       - `strahler1Q q v ≤ callTreeDepth1Q q v < S`,
       - `misses1Q q v ≤ pascalSum (callTreeDepth1Q q v) (strahler1Q q v) ≤ (S + 1) ^ (strahler1Q q v)`!
    2. **Polynomial Width Under Bounded `strahler1Q ≤ r` (Arbitrary Linear Combs!)**:
       If `∀ qLog ∈ res.queryLogs, ∀ v < S, strahler1Q qLog v ≤ r`, then:
       - `maxWidth res.cache S ≤ Q * (S + 1) ^ r`,
       - `res.totalMisses ≤ S * Q * (S + 1) ^ r`!
       (In particular, `r = 1 ⇒ W_online ≤ Q · (S + 1)` LINEAR in `S`;
        `r = 2 ⇒ W_online ≤ Q · (S + 1)^2` QUADRATIC in `S`!)
    3. **One-Sided Affine Linearity Law**:
       If every query's miss tree has `twoSidedOrder1Q qLog v ≤ r_nl` (in particular `r_nl = 0`:
       every `cat(A, B)` merge has at least one piece-affine / single-miss side!), then:
       - `strahler1Q qLog v ≤ r_nl + 1` (so `r_nl = 0 ⇒ strahler1Q ≤ 1`!),
       - `maxWidth res.cache S ≤ Q * (S + 1) ^ (r_nl + 1)`!
    4. **Bounded Non-Monotone Band Re-Entry Law**:
       If every query's chronological `phiSlot` miss trace for `v` visits at most `B` distinct slot bands,
       makes at most `r_re` non-monotone band re-entries, and suffers at most `c` misses per band visit, then:
       - `misses1Q qLog v ≤ c * (B + r_re)`,
       - `strahler1Q qLog v ≤ natLog2 (c * (B + r_re))`,
       - `maxWidth res.cache S ≤ Q * (c * (B + r_re))`! -/
theorem theorem_monotone_band_or_oneSided_affine_caps_strahler
    {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs) :
    let res := runDAGQueriesCT dag C0 emptyCache qs
    let S := dag.length
    let Q := qs.length
    -- (0) Exact zero-postulate parity with core `runDAGQueries` & soundness
    res.cache = (runDAGQueries dag C0 emptyCache qs).cache ∧
    OutputsSound dag qs res.outputs ∧
    -- (1) Exact per-query call-tree & Horton-Strahler conservation
    (∀ v, v < S →
      (res.cache v).length = sumLeaves1Q v res.queryLogs ∧
      ∀ qLog ∈ res.queryLogs,
        (1 ≤ misses1Q qLog v → 2 ^ strahler1Q qLog v ≤ misses1Q qLog v) ∧
        strahler1Q qLog v ≤ callTreeDepth1Q qLog v ∧
        callTreeDepth1Q qLog v < S ∧
        misses1Q qLog v ≤ MissTree.pascalSum (callTreeDepth1Q qLog v) (strahler1Q qLog v) ∧
        misses1Q qLog v ≤ (S + 1) ^ strahler1Q qLog v) ∧
    -- (2) Bounded `strahler1Q ≤ r` ⇒ Polynomial Width `W_online ≤ Q · (S + 1)^r`!
    (∀ r : Nat,
      (∀ v, v < S → ∀ qLog ∈ res.queryLogs, strahler1Q qLog v ≤ r) →
      maxWidth res.cache S ≤ Q * (S + 1) ^ r ∧
      res.totalMisses ≤ S * (Q * (S + 1) ^ r)) ∧
    -- (3) One-Sided Affine Linearity Law (`twoSidedOrder1Q ≤ r_nl ⇒ strahler1Q ≤ r_nl + 1`)!
    (∀ r_nl : Nat,
      (∀ v, v < S → ∀ qLog ∈ res.queryLogs, twoSidedOrder1Q qLog v ≤ r_nl) →
      (∀ v, v < S → ∀ qLog ∈ res.queryLogs, strahler1Q qLog v ≤ r_nl + 1) ∧
      maxWidth res.cache S ≤ Q * (S + 1) ^ (r_nl + 1)) ∧
    -- (4) Bounded Non-Monotone Band Re-Entry Law (`distinct ≤ B, reentries ≤ r_re, runLen ≤ c`)!
    (∀ B r_re c : Nat,
      (∀ v, v < S → ∀ qLog ∈ res.queryLogs,
        let st := bandTraceStats (qLog.missTrace v)
        st.distinct ≤ B ∧ st.reentries ≤ r_re ∧ st.maxRunLen ≤ c) →
      (∀ v, v < S → ∀ qLog ∈ res.queryLogs,
        misses1Q qLog v ≤ c * (B + r_re) ∧
        strahler1Q qLog v ≤ natLog2 (c * (B + r_re))) ∧
      maxWidth res.cache S ≤ Q * (c * (B + r_re))) := by
  dsimp only; have hpar := runDAGQueriesCT_eq_runDAGQueries dag C0 qs emptyCache
  have hspec := runDAGQueries_spec hwf C0 qs emptyCache hq (cacheSound_empty dag) cacheNoDup_empty
  have hqlen := runDAGQueriesCT_queryLogs_length dag C0 qs emptyCache
  have hsum_le_mul : ∀ (v B_q : Nat) (logs : List QueryCTLog),
      (∀ qLog ∈ logs, misses1Q qLog v ≤ B_q) → sumLeaves1Q v logs ≤ logs.length * B_q := by
    intro v B_q logs
    induction logs with
    | nil => intro _; exact Nat.zero_le _
    | cons q rest ih =>
      intro hall; unfold sumLeaves1Q; simp only [List.length_cons, Nat.succ_mul]
      have h1 := hall q (List.Mem.head _); have h2 := ih (fun q' hq' => hall q' (List.Mem.tail _ hq')); omega
  have hpart1 : ∀ v, v < dag.length →
      ((runDAGQueriesCT dag C0 emptyCache qs).cache v).length =
        sumLeaves1Q v (runDAGQueriesCT dag C0 emptyCache qs).queryLogs ∧
      ∀ qLog ∈ (runDAGQueriesCT dag C0 emptyCache qs).queryLogs,
        (1 ≤ misses1Q qLog v → 2 ^ strahler1Q qLog v ≤ misses1Q qLog v) ∧
        strahler1Q qLog v ≤ callTreeDepth1Q qLog v ∧
        callTreeDepth1Q qLog v < dag.length ∧
        misses1Q qLog v ≤ MissTree.pascalSum (callTreeDepth1Q qLog v) (strahler1Q qLog v) ∧
        misses1Q qLog v ≤ (dag.length + 1) ^ strahler1Q qLog v := by
    intro v hv; have hw := runDAGQueriesCT_width_eq_sumLeaves hwf C0 qs emptyCache v hq; refine ⟨?_, ?_⟩
    · have h0 : (emptyCache v).length = 0 := rfl
      omega
    · intro qLog hmem
      rcases hw.2 qLog hmem with ⟨hprop, _, hdep_lt⟩
      refine ⟨?_, MissTree.strahler_le_splitDepth (qLog.tree v), hdep_lt,
        MissTree.leaves_le_pascalSum (qLog.tree v), ?_⟩
      · intro h1
        have hne : qLog.tree v ≠ .empty := fun he => by
          unfold misses1Q at h1; rw [he] at h1; simp [MissTree.leaves] at h1
        exact MissTree.two_pow_strahler_le_leaves hprop hne
      · unfold callTreeDepth1Q at hdep_lt
        exact Nat.le_trans (MissTree.leaves_le_pow_strahler (qLog.tree v))
          (nat_pow_mono_base (by omega))
  have hpart2 : ∀ r : Nat,
      (∀ v, v < dag.length → ∀ qLog ∈ (runDAGQueriesCT dag C0 emptyCache qs).queryLogs, strahler1Q qLog v ≤ r) →
      maxWidth (runDAGQueriesCT dag C0 emptyCache qs).cache dag.length ≤ qs.length * (dag.length + 1) ^ r ∧
      (runDAGQueriesCT dag C0 emptyCache qs).totalMisses ≤ dag.length * (qs.length * (dag.length + 1) ^ r) := by
    intro r hr
    have hW : maxWidth (runDAGQueriesCT dag C0 emptyCache qs).cache dag.length ≤ qs.length * (dag.length + 1) ^ r := by
      apply maxWidth_le_of_all_le
      intro v hv; have hp1 := hpart1 v hv; rw [hp1.1, ← hqlen]; apply hsum_le_mul
      intro qLog hmem; have hm := (hp1.2 qLog hmem).2.2.2.2; exact Nat.le_trans hm (nat_pow_mono_exp (by omega) (hr v hv qLog hmem))
    refine ⟨hW, ?_⟩
    have htot : (runDAGQueriesCT dag C0 emptyCache qs).totalMisses =
        sumWidths (runDAGQueriesCT dag C0 emptyCache qs).cache dag.length := by
      rw [hpar.2.2.1, hpar.2.1]; have hsw := hspec.2.2.2.2.1; rw [sumWidths_empty] at hsw; omega
    rw [htot]; exact Nat.le_trans (sumWidths_le_mul_maxWidth _ _) (Nat.mul_le_mul_left dag.length hW)
  refine ⟨hpar.2.1, ?_, hpart1, hpart2, ?_, ?_⟩
  · rw [hpar.1]; exact hspec.1
  · intro r_nl hr_nl
    have hstr : ∀ v, v < dag.length → ∀ qLog ∈ (runDAGQueriesCT dag C0 emptyCache qs).queryLogs,
        strahler1Q qLog v ≤ r_nl + 1 := by
      intro v hv qLog hmem; have hprop := ((runDAGQueriesCT_width_eq_sumLeaves hwf C0 qs emptyCache v hq).2 qLog hmem).1
      have hle := MissTree.strahler_le_twoSidedOrder_add_one hprop; have ho := hr_nl v hv qLog hmem; unfold strahler1Q; unfold twoSidedOrder1Q at ho; omega
    exact ⟨hstr, (hpart2 (r_nl + 1) hstr).1⟩
  · intro B r_re c hband
    have hper : ∀ v, v < dag.length → ∀ qLog ∈ (runDAGQueriesCT dag C0 emptyCache qs).queryLogs,
        misses1Q qLog v ≤ c * (B + r_re) ∧ strahler1Q qLog v ≤ natLog2 (c * (B + r_re)) := by
      intro v hv qLog hmem; have htr_len := ((runDAGQueriesCT_width_eq_sumLeaves hwf C0 qs emptyCache v hq).2 qLog hmem).2.1
      have hcons := (bandTraceStats_conservation (qLog.missTrace v)).2; rcases hband v hv qLog hmem with ⟨hB, hre, hc⟩
      have hm_le : misses1Q qLog v ≤ c * (B + r_re) := by
        rw [← htr_len]; exact Nat.le_trans hcons (Nat.mul_le_mul hc (by omega))
      refine ⟨hm_le, ?_⟩
      by_cases hm0 : misses1Q qLog v = 0
      · have hprop := ((runDAGQueriesCT_width_eq_sumLeaves hwf C0 qs emptyCache v hq).2 qLog hmem).1
        have hemp : qLog.tree v = .empty := (MissTree.leaves_eq_zero_iff hprop).mp hm0; unfold strahler1Q; rw [hemp]; exact Nat.zero_le _
      · have hpow := (hpart1 v hv).2 qLog hmem |>.1 (by omega)
        exact le_natLog2_of_pow2_le (Nat.le_trans hpow hm_le)
    refine ⟨hper, ?_⟩
    apply maxWidth_le_of_all_le
    intro v hv; rw [(hpart1 v hv).1, ← hqlen]; exact hsum_le_mul v (c * (B + r_re)) _ (fun qLog hmem => (hper v hv qLog hmem).1)

-- =============================================================================
-- SECTION 3: THEOREM 2 — MONOTONE EXPANDING / CONTRACTING `CompDAG` CONSERVATION
-- =============================================================================

/-- Every `MergedBitPiece.apply` is order-preserving (`x ≤ y → pc.apply x ≤ pc.apply y`). -/
theorem MergedBitPiece.apply_mono (pc : MergedBitPiece) {x y : Dyad} (hxy : Dyad.Le x y) :
    Dyad.Le (pc.apply x) (pc.apply y) := by
  have h1 := pc.apply_eqv_std x; have h2 := pc.apply_eqv_std y; apply (Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_symm h2)).mp
  have hsc := (Dyad.scale2_le_iff pc.slope).mpr hxy; rw [Dyad.add_le_iff_le_sub]
  exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))).mp hsc
theorem MergedBitPiece.apply_congr (pc : MergedBitPiece) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (pc.apply x) (pc.apply y) :=
  Dyad.le_antisymm_eqv (pc.apply_mono (Dyad.le_of_eqv h)) (pc.apply_mono (Dyad.le_of_eqv (Dyad.eqv_symm h)))

namespace Dyad
theorem ofNat_zero : ofNat 0 = zero := rfl
theorem ofNat_one : ofNat 1 = one := rfl
theorem zero_le_ofNat (k : Nat) : Le zero (ofNat k) := by rw [← ofNat_zero]; exact ofNat_le_iff.mpr (Nat.zero_le k)
theorem ofNat_succ_eqv (k : Nat) : Eqv (ofNat (k + 1)) (addOne (ofNat k)) := by
  unfold Eqv ofNat addOne; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.natCast_add, Int.natCast_one]
theorem addOne_le_addOne {x y : Dyad} : Le (addOne x) (addOne y) ↔ Le x y := by
  unfold Le addOne; dsimp only; rw [Int.add_mul, Int.add_mul, Int.mul_comm (2 ^ y.exp : Int) (2 ^ x.exp : Int)]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem addOne_lt_addOne {x y : Dyad} : Lt (addOne x) (addOne y) ↔ Lt x y := by
  unfold Lt addOne; dsimp only; rw [Int.add_mul, Int.add_mul, Int.mul_comm (2 ^ y.exp : Int) (2 ^ x.exp : Int)]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem subOne_addOne (x : Dyad) : Eqv (addOne (subOne x)) x := by
  unfold Eqv addOne subOne; dsimp only; have h : x.num - (2 ^ x.exp : Int) + (2 ^ x.exp : Int) = x.num := by omega
  rw [h]
theorem addOne_subOne (x : Dyad) : Eqv (subOne (addOne x)) x := by
  unfold Eqv addOne subOne; dsimp only; have h : x.num + (2 ^ x.exp : Int) - (2 ^ x.exp : Int) = x.num := by omega
  rw [h]
theorem subOne_le_iff {x y : Dyad} : Le (subOne x) y ↔ Le x (addOne y) := by
  unfold Le subOne addOne; dsimp only; rw [Int.sub_mul, Int.add_mul, Int.mul_comm (2 ^ y.exp : Int) (2 ^ x.exp : Int)]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem lt_subOne_iff {x y : Dyad} : Lt y (subOne x) ↔ Lt (addOne y) x := by
  unfold Lt subOne addOne; dsimp only; rw [Int.sub_mul, Int.add_mul, Int.mul_comm (2 ^ y.exp : Int) (2 ^ x.exp : Int)]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem subOne_sub_ofNat_eqv (x : Dyad) (k : Nat) :
    Eqv (sub (subOne x) (ofNat k)) (sub x (ofNat (k + 1))) := by
  unfold Eqv sub subOne ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero, Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.one_mul]
  have h : x.num - (2 ^ x.exp : Int) - (k : Int) * (2 ^ x.exp : Int) =
      x.num - ((k : Int) * (2 ^ x.exp : Int) + (2 ^ x.exp : Int)) := by omega
  rw [h]
theorem addOne_add_ofNat_eqv (y : Dyad) (k : Nat) :
    Eqv (addOne (add (ofNat k) y)) (add (ofNat (k + 1)) y) := by
  unfold Eqv addOne add ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.zero_add, Int.natCast_add, Int.natCast_one]
  rw [Int.add_mul (k : Int) 1 (2 ^ y.exp : Int), Int.one_mul]
  have h : (k : Int) * (2 ^ y.exp : Int) + y.num + (2 ^ y.exp : Int) =
      (k : Int) * (2 ^ y.exp : Int) + (2 ^ y.exp : Int) + y.num := by omega
  rw [h]
theorem one_le_ofNat {k : Nat} (h : 1 ≤ k) : Le one (ofNat k) := by rw [← ofNat_one]; exact ofNat_le_iff.mpr h
theorem add_le_add_left {a b c : Dyad} : Le (add a b) (add a c) ↔ Le b c := by
  constructor
  · intro h
    have h1 := (le_congr (add_comm a b) (add_comm a c)).mp h; have h2 := add_le_iff_le_sub.mp h1; exact (le_congr (eqv_refl b) (sub_add_cancel c a)).mp h2
  · intro h
    apply (le_congr (add_comm b a) (add_comm c a)).mp
    rw [add_le_iff_le_sub]; exact (le_congr (eqv_refl b) (eqv_symm (sub_add_cancel c a))).mp h
theorem add_lt_add_left {a b c : Dyad} : Lt (add a b) (add a c) ↔ Lt b c := by
  constructor
  · intro h
    have h1 := (lt_congr (add_comm a b) (add_comm a c)).mp h; have h2 := add_lt_iff_lt_sub.mp h1; exact (lt_congr (sub_add_cancel b a) (eqv_refl c)).mp h2
  · intro h
    apply (lt_congr (add_comm b a) (add_comm c a)).mp
    rw [add_lt_iff_lt_sub]; exact (lt_congr (eqv_symm (sub_add_cancel b a)) (eqv_refl c)).mp h

end Dyad
theorem nat_min_mono {M a b : Nat} (h : a ≤ b) : Nat.min M a ≤ Nat.min M b := Nat.le_min.mpr ⟨Nat.min_le_left M a, Nat.le_trans (Nat.min_le_right M a) h⟩
theorem nat_min_step {M a b : Nat} (hab : a < b) (ha : a < M) :
    Nat.min M a + 1 ≤ Nat.min M b := by
  have h1 : Nat.min M a = a := Nat.min_eq_right (Nat.le_of_lt ha); rw [h1]; exact Nat.le_min.mpr ⟨by omega, by omega⟩

/-- Generic 1-bit missing-piece potential (`0` if `tbl` contains a piece satisfying `pred`, else `1`). -/
def flagMissing (pred : MergedBitPiece → Bool) (tbl : List MergedBitPiece) : Nat :=
  if tbl.any pred then 0 else 1
theorem flagMissing_le_one (pred : MergedBitPiece → Bool) (tbl : List MergedBitPiece) :
    flagMissing pred tbl ≤ 1 := by unfold flagMissing; split <;> omega
theorem flagMissing_mono {pred : MergedBitPiece → Bool} {t1 t2 : List MergedBitPiece}
    (hsub : ∀ pc ∈ t1, pc ∈ t2) : flagMissing pred t2 ≤ flagMissing pred t1 := by
  unfold flagMissing
  cases h1 : t1.any pred with
  | false => simp only [Bool.false_eq_true, ite_false]; split <;> omega
  | true =>
    rcases List.any_eq_true.mp h1 with ⟨pc, hmem, hp⟩; have h2 : t2.any pred = true := List.any_eq_true.mpr ⟨pc, hsub pc hmem, hp⟩; rw [h2]; simp
theorem flagMissing_drop_cons (pred : MergedBitPiece → Bool) (tbl : List MergedBitPiece)
    (pc : MergedBitPiece) (hfalse : tbl.any pred = false) (hgood : pred pc = true) :
    flagMissing pred (pc :: tbl) + 1 = flagMissing pred tbl := by
  unfold flagMissing; simp [List.any_cons, hfalse, hgood]

/-- Generic slot-indexed missing-piece potential over `k ∈ [0, n)`. -/
def slotMissing (active : Nat → Bool) (pred : Nat → MergedBitPiece → Bool)
    (tbl : List MergedBitPiece) : Nat → Nat
  | 0 => 0
  | n + 1 => slotMissing active pred tbl n + if active n then flagMissing (pred n) tbl else 0
theorem slotMissing_le (active : Nat → Bool) (pred : Nat → MergedBitPiece → Bool)
    (tbl : List MergedBitPiece) : ∀ n, slotMissing active pred tbl n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    dsimp only [slotMissing]; have ih := slotMissing_le active pred tbl n; have hf := flagMissing_le_one (pred n) tbl
    cases active n <;> simp <;> omega
theorem slotMissing_mono (active : Nat → Bool) (pred : Nat → MergedBitPiece → Bool)
    {t1 t2 : List MergedBitPiece} (hsub : ∀ pc ∈ t1, pc ∈ t2) :
    ∀ n, slotMissing active pred t2 n ≤ slotMissing active pred t1 n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    dsimp only [slotMissing]; have ih := slotMissing_mono active pred hsub n; have hf := flagMissing_mono (pred := pred n) hsub
    cases active n <;> simp <;> omega
theorem slotMissing_drop_cons (active : Nat → Bool) (pred : Nat → MergedBitPiece → Bool)
    (tbl : List MergedBitPiece) (pc : MergedBitPiece) (k : Nat)
    (hact : active k = true) (hfalse : tbl.any (pred k) = false) (hgood : pred k pc = true) :
    ∀ n, k < n → slotMissing active pred (pc :: tbl) n + 1 ≤ slotMissing active pred tbl n
  | 0, hk => by omega
  | n + 1, hk => by
    dsimp only [slotMissing]; have hsub : ∀ q ∈ tbl, q ∈ pc :: tbl := fun q hq => List.mem_cons_of_mem pc hq
    by_cases hkn : k = n
    · subst hkn
      have ih := slotMissing_mono active pred hsub k; have hd := flagMissing_drop_cons (pred k) tbl pc hfalse hgood; rw [hact]; simp only [ite_true]; omega
    · have ih := slotMissing_drop_cons active pred tbl pc k hact hfalse hgood n (by omega)
      have hf := flagMissing_mono (pred := pred n) hsub
      cases active n <;> simp <;> omega

/-- Reusable helper: on `.cat u w`, `(comp r1.piece r2.piece).apply x` is equivalent to `r2.out`. -/
theorem evalGate_cat_out_eqv {dag : List DAGGate} {u w : Nat} {x : Dyad} {r1 r2 : EvalRes}
    (hs1 : r1.piece.Sound (evalDAG dag u)) (hd1 : r1.piece.InDom x)
    (ho1 : Dyad.Eqv r1.out ((evalDAG dag u).fwd x))
    (hs2 : r2.piece.Sound (evalDAG dag w)) (hd2 : r2.piece.InDom r1.out)
    (ho2 : Dyad.Eqv r2.out ((evalDAG dag w).fwd r1.out)) :
    Dyad.Eqv ((MergedBitPiece.comp r1.piece r2.piece).apply x) r2.out := by
  have h1 := MergedBitPiece.comp_apply_eqv r1.piece r2.piece x; have h2 := r2.piece.apply_congr (Dyad.eqv_trans (Dyad.eqv_symm (hs1 x hd1)) (Dyad.eqv_symm ho1))
  have h3 := Dyad.eqv_trans (Dyad.eqv_symm (hs2 r1.out hd2)) (Dyad.eqv_symm ho2); exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 h3)

-- -----------------------------------------------------------------------------
-- 3.1 Syntactic Polarity Fragments & Exact Prefix Lift/Bridge Counters
-- -----------------------------------------------------------------------------
def IsExpandingGate : DAGGate → Prop
  | .id | .genx | .lift _ | .cat _ _ => True
  | _ => False
def PureExpandingDAG (dag : List DAGGate) : Prop := ∀ i : Nat, i < dag.length → IsExpandingGate (dag.getD i .id)
def IsConcaveGate : DAGGate → Prop
  | .id | .genx | .cat _ _ => True
  | _ => False
def PureConcaveDAG (dag : List DAGGate) : Prop := ∀ i : Nat, i < dag.length → IsConcaveGate (dag.getD i .id)
def IsContractingGate : DAGGate → Prop
  | .id | .genX | .bfBridge _ | .lift _ | .cat _ _ => True
  | _ => False
def PureContractingDAG (dag : List DAGGate) : Prop := ∀ i : Nat, i < dag.length → IsContractingGate (dag.getD i .id)
def IsConvexBFGate : DAGGate → Prop
  | .id | .genX | .bfBridge _ | .cat _ _ => True
  | _ => False
def PureConvexBFDAG (dag : List DAGGate) : Prop := ∀ i : Nat, i < dag.length → IsConvexBFGate (dag.getD i .id)
def isLiftGate : DAGGate → Nat
  | .lift _ => 1
  | _ => 0
def isLiftOrBridgeGate : DAGGate → Nat
  | .lift _ | .bfBridge _ => 1
  | _ => 0
def countLiftsLt (dag : List DAGGate) : Nat → Nat
  | 0 => 0
  | n + 1 => countLiftsLt dag n + isLiftGate (dag.getD n .id)
def countLifts (dag : List DAGGate) : Nat := countLiftsLt dag dag.length
def countLiftsBridgesLt (dag : List DAGGate) : Nat → Nat
  | 0 => 0
  | n + 1 => countLiftsBridgesLt dag n + isLiftOrBridgeGate (dag.getD n .id)
def countLiftsBridges (dag : List DAGGate) : Nat := countLiftsBridgesLt dag dag.length
theorem isLiftGate_le_one (g : DAGGate) : isLiftGate g ≤ 1 := by cases g <;> simp [isLiftGate]
theorem isLiftOrBridgeGate_le_one (g : DAGGate) : isLiftOrBridgeGate g ≤ 1 := by cases g <;> simp [isLiftOrBridgeGate]
theorem countLiftsLt_mono (dag : List DAGGate) : ∀ {a b : Nat}, a ≤ b → countLiftsLt dag a ≤ countLiftsLt dag b := by
  intro a b hab; induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | succ b' ih =>
    by_cases h : a ≤ b'
    · dsimp only [countLiftsLt]; have := ih h; omega
    · have ha : a = b' + 1 := by omega
      subst ha; exact Nat.le_refl _
theorem countLiftsLt_step_of_lift (dag : List DAGGate) {u v : Nat} (huv : u < v)
    (hg : dag.getD v .id = .lift u) : countLiftsLt dag (u + 1) + 1 ≤ countLiftsLt dag (v + 1) := by
  have hm := countLiftsLt_mono dag (a := u + 1) (b := v) (by omega)
  have hs : countLiftsLt dag (v + 1) = countLiftsLt dag v + 1 := by change countLiftsLt dag v + isLiftGate (dag.getD v .id) = _; rw [hg]; rfl
  omega
theorem countLiftsBridgesLt_mono (dag : List DAGGate) :
    ∀ {a b : Nat}, a ≤ b → countLiftsBridgesLt dag a ≤ countLiftsBridgesLt dag b := by
  intro a b hab; induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | succ b' ih =>
    by_cases h : a ≤ b'
    · dsimp only [countLiftsBridgesLt]; have := ih h; omega
    · have ha : a = b' + 1 := by omega
      subst ha; exact Nat.le_refl _
theorem countLiftsLt_le_bridgesLt (dag : List DAGGate) : ∀ n, countLiftsLt dag n ≤ countLiftsBridgesLt dag n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := countLiftsLt_le_bridgesLt dag n
    have hstep : isLiftGate (dag.getD n .id) ≤ isLiftOrBridgeGate (dag.getD n .id) := by
      cases dag.getD n .id <;> simp [isLiftGate, isLiftOrBridgeGate]
    have hs1 : countLiftsLt dag (n + 1) = countLiftsLt dag n + isLiftGate (dag.getD n .id) := rfl
    have hs2 : countLiftsBridgesLt dag (n + 1) = countLiftsBridgesLt dag n + isLiftOrBridgeGate (dag.getD n .id) := rfl; omega
theorem countLiftsBridgesLt_step_of_lift (dag : List DAGGate) {u v : Nat} (huv : u < v)
    (hg : dag.getD v .id = .lift u) : countLiftsBridgesLt dag (u + 1) + 1 ≤ countLiftsBridgesLt dag (v + 1) := by
  have hm := countLiftsBridgesLt_mono dag (a := u + 1) (b := v) (by omega)
  have hs : countLiftsBridgesLt dag (v + 1) = countLiftsBridgesLt dag v + 1 := by
    change countLiftsBridgesLt dag v + isLiftOrBridgeGate (dag.getD v .id) = _; rw [hg]; rfl
  omega
theorem countLiftsBridgesLt_step_of_bfBridge (dag : List DAGGate) {u v : Nat} (huv : u < v)
    (hg : dag.getD v .id = .bfBridge u) : countLiftsBridgesLt dag (u + 1) + 1 ≤ countLiftsBridgesLt dag (v + 1) := by
  have hm := countLiftsBridgesLt_mono dag (a := u + 1) (b := v) (by omega)
  have hs : countLiftsBridgesLt dag (v + 1) = countLiftsBridgesLt dag v + 1 := by
    change countLiftsBridgesLt dag v + isLiftOrBridgeGate (dag.getD v .id) = _; rw [hg]; rfl
  omega
theorem pureConcave_is_expanding {dag : List DAGGate} (hc : PureConcaveDAG dag) :
    PureExpandingDAG dag ∧ countLifts dag = 0 := by
  refine ⟨(fun i hi => by have h := hc i hi; cases hg : dag.getD i .id <;> rw [hg] at h <;> first | trivial | cases h), ?_⟩
  have aux : ∀ n, n ≤ dag.length → countLiftsLt dag n = 0 := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; dsimp only [countLiftsLt]; rw [ih (by omega)]; have h := hc k (by omega)
      cases hg : dag.getD k .id <;> rw [hg] at h <;> first | rfl | cases h
  exact aux dag.length (Nat.le_refl _)
theorem pureConvexBF_is_contracting {dag : List DAGGate} (hc : PureConvexBFDAG dag) :
    PureContractingDAG dag := fun i hi => by
  have h := hc i hi; cases hg : dag.getD i .id <;> rw [hg] at h <;> first | trivial | cases h
theorem pureConvexBF_countLifts_zero {dag : List DAGGate} (hbf : PureConvexBFDAG dag) :
    ∀ n, n ≤ dag.length → countLiftsLt dag n = 0
  | 0, _ => rfl
  | n + 1, hn => by
    dsimp only [countLiftsLt]; rw [pureConvexBF_countLifts_zero hbf n (by omega)]; have h := hbf n (by omega)
    cases hg : dag.getD n .id <;> rw [hg] at h <;> first | rfl | cases h

-- -----------------------------------------------------------------------------
-- 3.2 `PureExpandingDAG`: Exact Potential & Linear-Width Conservation Theorem
-- -----------------------------------------------------------------------------
theorem genx_inflationary {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Le x (DyadHomeo.genx.fwd x) := by
  have hpos := Dyad.pow2_pos_int x.exp
  have hxn : 0 < x.num := by
    unfold Dyad.Lt Dyad.zero at hx; dsimp only at hx; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hx; exact hx
  unfold DyadHomeo.genx; dsimp only
  cases hleb : Dyad.leb x Dyad.one with
  | true =>
    simp only [ite_true]; unfold Dyad.Le Dyad.dbl; dsimp only; exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hpos)
  | false =>
    simp only [Bool.false_eq_true, ite_false]; unfold Dyad.Le Dyad.addOne; dsimp only; exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hpos)
theorem pureExpanding_inflationary {dag : List DAGGate} (hwf : DAGWF dag) (hexp : PureExpandingDAG dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel → ∀ x : Dyad, Dyad.Lt Dyad.zero x →
      Dyad.Le x ((evalDAGAux dag fuel v).fwd x) := by
  intro fuel; induction fuel with
  | zero => intro _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf x hx; have hgate := hwf v hv; have his := hexp v hv; unfold evalDAGAux
    cases hg : dag.getD v .id with
    | id => exact Dyad.le_refl x
    | genx => exact genx_inflationary hx
    | lift u =>
      rw [hg] at hgate; dsimp only [DyadHomeo.lift]
      cases hleb : Dyad.leb x Dyad.one with
      | true => simp only [ite_true]; exact Dyad.le_refl x
      | false =>
        simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
        have hsp : Dyad.Lt Dyad.zero x.subOne := by
          rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
        have h1 := ih u (by omega) (by omega) x.subOne hsp; exact (Dyad.le_congr (Dyad.subOne_addOne x) (Dyad.eqv_refl _)).mp (Dyad.addOne_le_addOne.mpr h1)
    | cat u w =>
      rw [hg] at hgate; dsimp only [DyadHomeo.comp]; have h1 := ih u (by omega) (by omega) x hx
      have hy : Dyad.Lt Dyad.zero ((evalDAGAux dag f u).fwd x) := Dyad.lt_of_lt_of_le hx h1; exact Dyad.le_trans h1 (ih w (by omega) (by omega) _ hy)
    | genX => rw [hg] at his; cases his
    | bfBridge _ => rw [hg] at his; cases his
    | nbBridge _ => rw [hg] at his; cases his
def expTopRayAux (dag : List DAGGate) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, v =>
    match dag.getD v .id with
    | .id => 0
    | .genx => 1
    | .lift u => expTopRayAux dag fuel u + 1
    | .cat u w => Nat.max (expTopRayAux dag fuel u) (expTopRayAux dag fuel w)
    | _ => 0
def expTopRay (dag : List DAGGate) (v : Nat) : Nat := expTopRayAux dag (v + 1) v
theorem expTopRayAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (f1 f2 v : Nat), v < dag.length → v < f1 → v < f2 → expTopRayAux dag f1 v = expTopRayAux dag f2 v := by
  intro f1; induction f1 with
  | zero => intro _ _ _ h1; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 v hv h1 h2; cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf v hv; unfold expTopRayAux
      cases hg : dag.getD v .id with
      | lift u => rw [hg] at hgate; dsimp only; rw [ih f2' u (by omega) (by omega) (by omega)]
      | cat u w =>
        rw [hg] at hgate; dsimp only; rw [ih f2' u (by omega) (by omega) (by omega), ih f2' w (by omega) (by omega) (by omega)]
      | _ => rfl
theorem expTopRay_le_lifts {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel → expTopRayAux dag fuel v ≤ countLiftsLt dag (v + 1) + 1 := by
  intro fuel; induction fuel with
  | zero => intro _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf; have hgate := hwf v hv; unfold expTopRayAux
    cases hg : dag.getD v .id with
    | lift u =>
      rw [hg] at hgate; dsimp only; have := ih u (by omega) (by omega); have := countLiftsLt_step_of_lift dag hgate hg; omega
    | cat u w =>
      rw [hg] at hgate; dsimp only; have h1 := ih u (by omega) (by omega); have h2 := ih w (by omega) (by omega)
      have m1 := countLiftsLt_mono dag (a := u + 1) (b := v + 1) (by omega); have m2 := countLiftsLt_mono dag (a := w + 1) (b := v + 1) (by omega)
      simp only [Nat.max_def]; split <;> omega
    | id => dsimp only; omega
    | genx => dsimp only; omega
    | genX => dsimp only; omega
    | bfBridge _ => dsimp only; omega
    | nbBridge _ => dsimp only; omega
def expStayExpAux (dag : List DAGGate) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, v, k =>
    match dag.getD v .id with
    | .id => some 0
    | .genx => if k = 0 then some 1 else none
    | .lift u => if k = 0 then some 0 else expStayExpAux dag fuel u (k - 1)
    | .cat u w =>
      match expStayExpAux dag fuel u k, expStayExpAux dag fuel w k with
      | some e1, some e2 => some (e1 + e2)
      | _, _ => none
    | _ => none
def expStayExp (dag : List DAGGate) (v k : Nat) : Option Nat := expStayExpAux dag (v + 1) v k
theorem expStayExpAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (f1 f2 v k : Nat), v < dag.length → v < f1 → v < f2 → expStayExpAux dag f1 v k = expStayExpAux dag f2 v k := by
  intro f1; induction f1 with
  | zero => intro _ _ _ _ h1; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 v k hv h1 h2; cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf v hv; unfold expStayExpAux
      cases hg : dag.getD v .id with
      | lift u => rw [hg] at hgate; dsimp only; split; rfl; exact ih f2' u (k - 1) (by omega) (by omega) (by omega)
      | cat u w =>
        rw [hg] at hgate; dsimp only; rw [ih f2' u k (by omega) (by omega) (by omega), ih f2' w k (by omega) (by omega) (by omega)]
      | _ => rfl
def stayHi (k e : Nat) : Dyad := ⟨(k : Int) * (2 ^ e : Int) + 1, e⟩
theorem stayHi_gt_k (k e : Nat) : Dyad.Lt (Dyad.ofNat k) (stayHi k e) := by
  unfold Dyad.Lt Dyad.ofNat stayHi; dsimp only; simp only [Int.pow_zero, Int.mul_one]; omega
theorem stayHi_le_succ (k e : Nat) : Dyad.Le (stayHi k e) (Dyad.ofNat (k + 1)) := by
  unfold Dyad.Le stayHi Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
  have := Dyad.pow2_pos_int e; omega
theorem stayHi_mono_exp (k : Nat) {e1 e2 : Nat} (h : e1 ≤ e2) : Dyad.Le (stayHi k e2) (stayHi k e1) := by
  unfold Dyad.Le stayHi; dsimp only; rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
  have hmul : (k : Int) * (2 ^ e2 : Int) * (2 ^ e1 : Int) = (k : Int) * (2 ^ e1 : Int) * (2 ^ e2 : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ e2 : Int) (2 ^ e1 : Int), ← Int.mul_assoc]
  have hpow : (2 ^ e1 : Int) ≤ (2 ^ e2 : Int) := by
    have hn : 2 ^ e1 ≤ 2 ^ e2 := nat_pow_mono_exp (by omega) h; have hc1 : ((2 ^ e1 : Nat) : Int) = (2 ^ e1 : Int) := by rw [Int.natCast_pow]; rfl
    have hc2 : ((2 ^ e2 : Nat) : Int) = (2 ^ e2 : Int) := by rw [Int.natCast_pow]; rfl
    omega
  omega
theorem stayHi_addOne (k e : Nat) : Dyad.Eqv (Dyad.addOne (stayHi k e)) (stayHi (k + 1) e) := by
  unfold Dyad.Eqv Dyad.addOne stayHi; dsimp only; rw [Int.natCast_add, Int.natCast_one, Int.add_mul (k : Int) 1 (2 ^ e : Int), Int.one_mul]
  have h : (k : Int) * (2 ^ e : Int) + 1 + (2 ^ e : Int) = (k : Int) * (2 ^ e : Int) + (2 ^ e : Int) + 1 := by omega
  rw [h]
theorem stayHi_scale_eqv (k e1 e2 : Nat) :
    Dyad.Eqv (Dyad.add (Dyad.ofNat k) (Dyad.scale2 (Dyad.sub (stayHi k (e1 + e2)) (Dyad.ofNat k)) (e1 : Int)))
      (stayHi k e2) := by
  unfold Dyad.Eqv Dyad.add Dyad.scale2 Dyad.sub Dyad.ofNat stayHi; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero, Nat.zero_add]
  have hsub : (k : Int) * (2 ^ (e1 + e2) : Int) + 1 - (k : Int) * (2 ^ (e1 + e2) : Int) = 1 := by omega
  rw [hsub, Int.one_mul, Int.pow_add]
  have h1 : ((k : Int) * ((2 ^ e1 : Int) * (2 ^ e2 : Int)) + (2 ^ e1 : Int)) * (2 ^ e2 : Int) =
      (k : Int) * (2 ^ e2 : Int) * ((2 ^ e1 : Int) * (2 ^ e2 : Int)) + (2 ^ e1 : Int) * (2 ^ e2 : Int) := by
    rw [Int.add_mul, Int.mul_assoc (k : Int), Int.mul_comm ((2 ^ e1 : Int) * (2 ^ e2 : Int)) (2 ^ e2 : Int), ← Int.mul_assoc]
  rw [h1, Int.add_mul, Int.one_mul]
theorem expStayExp_spec {dag : List DAGGate} (hwf : DAGWF dag) (hexp : PureExpandingDAG dag) :
    ∀ (fuel v k : Nat), v < dag.length → v < fuel →
      match expStayExpAux dag fuel v k with
      | none => ∀ x, Dyad.Lt (Dyad.ofNat k) x → Dyad.Lt (Dyad.ofNat (k + 1)) ((evalDAGAux dag fuel v).fwd x)
      | some e =>
        (∀ x, Dyad.Lt (Dyad.ofNat k) x → Dyad.Le x (stayHi k e) →
          Dyad.Eqv ((evalDAGAux dag fuel v).fwd x)
            (Dyad.add (Dyad.ofNat k) (Dyad.scale2 (Dyad.sub x (Dyad.ofNat k)) (e : Int)))) ∧
        (∀ x, Dyad.Lt (stayHi k e) x → Dyad.Lt (Dyad.ofNat (k + 1)) ((evalDAGAux dag fuel v).fwd x)) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v k hv hf; have hgate := hwf v hv; have his := hexp v hv; unfold expStayExpAux evalDAGAux
    cases hg : dag.getD v .id with
    | id =>
      dsimp only [DyadHomeo.id]; refine ⟨fun x _ _ => ?_, fun x hx => ?_⟩
      · exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.scale2_zero _))
          (Dyad.eqv_trans (Dyad.add_comm _ _) (Dyad.add_sub_cancel x _)))
      · exact (Dyad.lt_congr (by unfold Dyad.Eqv stayHi Dyad.ofNat; dsimp only; simp) (Dyad.eqv_refl _)).mp hx
    | genx =>
      dsimp only
      by_cases hk : k = 0
      · subst hk; simp only [ite_true]
        refine ⟨fun x _ hxhi => ?_, fun x hxhi => ?_⟩
        · have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hxhi (stayHi_le_succ 0 1)
          have hfx := DyadHomeo.genx_of_le_one hx1
          have hr : Dyad.Eqv (Dyad.add (Dyad.ofNat 0) (Dyad.scale2 (Dyad.sub x (Dyad.ofNat 0)) 1)) (Dyad.dbl x) := by
            refine Dyad.eqv_trans (Dyad.zero_add _) (Dyad.eqv_trans (Dyad.scale2_one _) ?_)
            apply Dyad.dbl_congr; unfold Dyad.Eqv Dyad.sub Dyad.ofNat; dsimp only; simp
          exact Dyad.eqv_trans hfx (Dyad.eqv_symm hr)
        · cases hleb : Dyad.leb x Dyad.one with
          | true =>
            have hfx := DyadHomeo.genx_of_le_one (Dyad.leb_true_iff.mp hleb); apply (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hfx)).mp
            unfold Dyad.Lt stayHi at hxhi; unfold Dyad.Lt Dyad.ofNat Dyad.dbl; dsimp only at hxhi ⊢
            simp only [Int.pow_zero, Int.mul_one, Int.natCast_zero, Int.zero_mul, Int.zero_add] at hxhi ⊢; have h21 : (2 ^ 1 : Int) = 2 := rfl
            rw [h21] at hxhi; omega
          | false =>
            have hx1 := Dyad.leb_false_iff.mp hleb; have hfx := DyadHomeo.genx_of_gt_one hx1; apply (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hfx)).mp
            exact Dyad.lt_trans hx1 (by
              unfold Dyad.Lt Dyad.addOne; dsimp only; have hp := Dyad.pow2_pos_int x.exp
              exact Int.mul_lt_mul_of_pos_right (by omega) hp)
      · simp only [hk, ite_false]; intro x hkx
        have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (by omega)) hkx; have hfx := DyadHomeo.genx_of_gt_one hx1
        apply (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hfx)).mp
        exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv k)) (Dyad.eqv_refl _)).mp (Dyad.addOne_lt_addOne.mpr hkx)
    | lift u =>
      rw [hg] at hgate; dsimp only; have hu_lt : u < dag.length := by omega
      cases k with
      | zero =>
        simp only [ite_true]; refine ⟨fun x _ hxhi => ?_, fun x hxhi => ?_⟩
        · have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hxhi (stayHi_le_succ 0 0)
          have hfx := DyadHomeo.lift_of_le_one (evalDAGAux dag f u) hx1
          exact Dyad.eqv_trans hfx (Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.scale2_zero _))
            (Dyad.eqv_trans (Dyad.add_comm _ _) (Dyad.add_sub_cancel x _))))
        · have hx1 : Dyad.Lt Dyad.one x := (Dyad.lt_congr (by unfold Dyad.Eqv stayHi Dyad.one; dsimp only; simp) (Dyad.eqv_refl _)).mp hxhi
          have hfx := DyadHomeo.lift_of_gt_one (evalDAGAux dag f u) hx1
          have hsp : Dyad.Lt Dyad.zero x.subOne := by
            rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
          have hup := evalDAG_pos hwf f u hu_lt (by omega) x.subOne hsp; apply (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hfx)).mp
          exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp (Dyad.addOne_lt_addOne.mpr hup)
      | succ k' =>
        rw [if_neg (Nat.succ_ne_zero k')]; simp only [Nat.add_sub_cancel]; have hih := ih u k' hu_lt (by omega)
        have hsub_gt : ∀ x, Dyad.Lt (Dyad.ofNat (k' + 1)) x → Dyad.Lt Dyad.one x ∧ Dyad.Lt (Dyad.ofNat k') x.subOne := by
          intro x hkx
          refine ⟨Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (by omega)) hkx,
            Dyad.lt_subOne_iff.mpr ((Dyad.lt_congr (Dyad.ofNat_succ_eqv k') (Dyad.eqv_refl _)).mp hkx)⟩
        cases hst : expStayExpAux dag f u k' with
        | none =>
          rw [hst] at hih; dsimp only at hih ⊢; intro x hkx; rcases hsub_gt x hkx with ⟨hx1, hsk⟩
          have hfx := DyadHomeo.lift_of_gt_one (evalDAGAux dag f u) hx1; apply (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hfx)).mp
          exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv (k' + 1))) (Dyad.eqv_refl _)).mp (Dyad.addOne_lt_addOne.mpr (hih x.subOne hsk))
        | some e =>
          rw [hst] at hih; dsimp only at hih ⊢; refine ⟨fun x hkx hxhi => ?_, fun x hxhi => ?_⟩
          · rcases hsub_gt x hkx with ⟨hx1, hsk⟩
            have hfx := DyadHomeo.lift_of_gt_one (evalDAGAux dag f u) hx1
            have hsle : Dyad.Le x.subOne (stayHi k' e) :=
              Dyad.subOne_le_iff.mpr ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (stayHi_addOne k' e))).mp hxhi)
            have h1 := hih.1 x.subOne hsk hsle; refine Dyad.eqv_trans hfx (Dyad.eqv_trans (Dyad.addOne_congr h1) ?_)
            exact Dyad.eqv_trans (Dyad.addOne_add_ofNat_eqv _ k')
              (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.scale2_congr (e : Int) (Dyad.subOne_sub_ofNat_eqv x k')))
          · have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_trans (Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (by omega)) (stayHi_gt_k (k' + 1) e)) hxhi
            have hfx := DyadHomeo.lift_of_gt_one (evalDAGAux dag f u) hx1
            have hsgt : Dyad.Lt (stayHi k' e) x.subOne :=
              Dyad.lt_subOne_iff.mpr ((Dyad.lt_congr (Dyad.eqv_symm (stayHi_addOne k' e)) (Dyad.eqv_refl _)).mp hxhi)
            apply (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hfx)).mp
            exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv (k' + 1))) (Dyad.eqv_refl _)).mp (Dyad.addOne_lt_addOne.mpr (hih.2 x.subOne hsgt))
    | cat u w =>
      rw [hg] at hgate; dsimp only; have hu_lt : u < dag.length := by omega
      have hw_lt : w < dag.length := by omega
      have ihu := ih u k hu_lt (by omega); have ihw := ih w k hw_lt (by omega)
      cases hsu : expStayExpAux dag f u k with
      | none =>
        rw [hsu] at ihu; dsimp only at ihu ⊢; intro x hkx; have hy := ihu x hkx
        have hw_inf := pureExpanding_inflationary hwf hexp f w hw_lt (by omega) _ (Dyad.lt_of_le_of_lt (Dyad.zero_le_ofNat (k + 1)) hy)
        exact Dyad.lt_of_lt_of_le hy hw_inf
      | some e1 =>
        cases hsw : expStayExpAux dag f w k with
        | none =>
          rw [hsu] at ihu; rw [hsw] at ihw; dsimp only at ihu ihw ⊢; intro x hkx
          have hu_inf := pureExpanding_inflationary hwf hexp f u hu_lt (by omega) x (Dyad.lt_of_le_of_lt (Dyad.zero_le_ofNat k) hkx)
          exact ihw _ (Dyad.lt_of_lt_of_le hkx hu_inf)
        | some e2 =>
          rw [hsu] at ihu; rw [hsw] at ihw; dsimp only at ihu ihw ⊢
          have hsub_add : ∀ y, Dyad.Eqv (Dyad.sub (Dyad.add (Dyad.ofNat k) y) (Dyad.ofNat k)) y := fun y =>
            Dyad.eqv_trans (Dyad.sub_congr (Dyad.add_comm _ _) (Dyad.eqv_refl _)) (Dyad.sub_add_cancel y _)
          have hscale_add : ∀ d, Dyad.Eqv (Dyad.scale2 (Dyad.scale2 d (e1 : Int)) (e2 : Int)) (Dyad.scale2 d ((e1 + e2 : Nat) : Int)) := fun d => by
            have h := Dyad.scale2_scale2 d (e1 : Int) (e2 : Int); have hc : (e1 : Int) + (e2 : Int) = ((e1 + e2 : Nat) : Int) := (Int.natCast_add e1 e2).symm
            rw [hc] at h; exact h
          refine ⟨fun x hkx hxhi => ?_, fun x hxhi => ?_⟩
          · have hx1 : Dyad.Le x (stayHi k e1) := Dyad.le_trans hxhi (stayHi_mono_exp k (Nat.le_add_right e1 e2))
            have hy_eqv := ihu.1 x hkx hx1
            have hy_gt : Dyad.Lt (Dyad.ofNat k) ((evalDAGAux dag f u).fwd x) :=
              Dyad.lt_of_lt_of_le hkx (pureExpanding_inflationary hwf hexp f u hu_lt (by omega) x (Dyad.lt_of_le_of_lt (Dyad.zero_le_ofNat k) hkx))
            have hy_le : Dyad.Le ((evalDAGAux dag f u).fwd x) (stayHi k e2) := by
              apply (Dyad.le_congr (Dyad.eqv_symm hy_eqv) (stayHi_scale_eqv k e1 e2)).mp
              apply Dyad.add_le_add_left.mpr
              apply (Dyad.scale2_le_iff (e1 : Int)).mpr
              exact Dyad.add_le_iff_le_sub.mp ((Dyad.le_congr (Dyad.eqv_symm (Dyad.add_sub_cancel x (Dyad.ofNat k))) (Dyad.eqv_refl _)).mp hxhi)
            have hw_eqv := ihw.1 _ hy_gt hy_le; refine Dyad.eqv_trans hw_eqv (Dyad.add_congr (Dyad.eqv_refl _) ?_)
            exact Dyad.eqv_trans (Dyad.scale2_congr (e2 : Int) (Dyad.eqv_trans (Dyad.sub_congr hy_eqv (Dyad.eqv_refl _)) (hsub_add _))) (hscale_add _)
          · by_cases hle1 : Dyad.Le x (stayHi k e1)
            · have hkx : Dyad.Lt (Dyad.ofNat k) x := Dyad.lt_trans (stayHi_gt_k k (e1 + e2)) hxhi
              have hy_eqv := ihu.1 x hkx hle1
              have hy_gt : Dyad.Lt (stayHi k e2) ((evalDAGAux dag f u).fwd x) := by
                apply (Dyad.lt_congr (stayHi_scale_eqv k e1 e2) (Dyad.eqv_symm hy_eqv)).mp
                apply Dyad.add_lt_add_left.mpr
                apply (Dyad.scale2_lt_iff (e1 : Int)).mpr
                rw [← Dyad.add_lt_iff_lt_sub]; exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.add_sub_cancel x (Dyad.ofNat k)))).mp hxhi
              exact ihw.2 _ hy_gt
            · have hgt1 : Dyad.Lt (stayHi k e1) x := by
                have hb : Dyad.leb x (stayHi k e1) = false := by
                  cases h : Dyad.leb x (stayHi k e1) with | false => rfl | true => exact False.elim (hle1 (Dyad.leb_true_iff.mp h))
                exact Dyad.leb_false_iff.mp hb
              have hy := ihu.2 x hgt1
              exact Dyad.lt_of_lt_of_le hy (pureExpanding_inflationary hwf hexp f w hw_lt (by omega) _ (Dyad.lt_of_le_of_lt (Dyad.zero_le_ofNat (k + 1)) hy))
    | genX => rw [hg] at his; cases his
    | bfBridge _ => rw [hg] at his; cases his
    | nbBridge _ => rw [hg] at his; cases his
theorem liftPiece_apply_eqv (pu : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv ((MergedBitPiece.liftPiece pu).apply x) (Dyad.addOne (pu.apply (Dyad.subOne x))) := by
  have h1 := Dyad.eqv_trans (Dyad.addOne_eqv_add_one _) (Dyad.add_congr (pu.apply_eqv_std (Dyad.subOne x)) (Dyad.eqv_refl Dyad.one))
  have hsc := Dyad.eqv_trans (Dyad.scale2_congr pu.slope (Dyad.subOne_eqv_sub_one x)) (Dyad.scale2_sub_dyad x Dyad.one pu.slope)
  let hA := Dyad.scale2 x pu.slope; let hB := Dyad.scale2 Dyad.one pu.slope; let hC := pu.offset
  have hstep1 : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub hA hB) hC) Dyad.one) (Dyad.add (Dyad.add (Dyad.sub hA hB) Dyad.one) hC) :=
    Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _)) (Dyad.eqv_symm (Dyad.add_assoc _ _ _)))
  have hstep2 : Dyad.Eqv (Dyad.add (Dyad.sub hA hB) Dyad.one) (Dyad.add hA (Dyad.sub Dyad.one hB)) := by
    have pL : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub hA hB) Dyad.one) hB) (Dyad.add hA Dyad.one) :=
      Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _))
        (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _)) (Dyad.add_congr (Dyad.add_sub_cancel hA hB) (Dyad.eqv_refl _))))
    have pR : Dyad.Eqv (Dyad.add (Dyad.add hA (Dyad.sub Dyad.one hB)) hB) (Dyad.add hA Dyad.one) :=
      Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_sub_cancel Dyad.one hB))
    exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ hB))
      (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_trans pL (Dyad.eqv_symm pR)) (Dyad.eqv_refl hB)) (Dyad.sub_add_cancel _ hB))
  have halg := Dyad.eqv_trans hstep1 (Dyad.eqv_trans (Dyad.add_congr hstep2 (Dyad.eqv_refl hC)) (Dyad.add_assoc _ _ _))
  have hoff : Dyad.Eqv (MergedBitPiece.liftPiece pu).offset (Dyad.add (Dyad.sub Dyad.one hB) hC) :=
    Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _)
      (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2Align_eqv_scale2 _ _))) (Dyad.eqv_refl _))
  have hR := Dyad.eqv_trans ((MergedBitPiece.liftPiece pu).apply_eqv_std x) (Dyad.add_congr (Dyad.eqv_refl _) hoff)
  exact Dyad.eqv_trans hR (Dyad.eqv_symm (Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.add_congr (Dyad.add_congr hsc (Dyad.eqv_refl _)) (Dyad.eqv_refl _))) halg))
def isExpRayPiece (R : Nat) (pc : MergedBitPiece) : Bool := Dyad.leb pc.lo (Dyad.ofNat R) && pc.hi.isNone && (pc.slope == 0) && Dyad.leb Dyad.zero pc.offset
def coversExpStayPiece (k e : Nat) (pc : MergedBitPiece) : Bool :=
  Dyad.leb pc.lo (Dyad.ofNat k) &&
  (match pc.hi with | none => true | some b => Dyad.leb (stayHi k e) b) &&
  Dyad.leb (Dyad.ofNat k) (pc.apply (Dyad.ofNat k))
def expRayMissing (dag : List DAGGate) (c : DAGCache) (v : Nat) : Nat := flagMissing (isExpRayPiece (expTopRay dag v)) (c v)
def expStayMissing (dag : List DAGGate) (c : DAGCache) (v : Nat) : Nat :=
  slotMissing (fun k => (expStayExp dag v k).isSome)
    (fun k pc => match expStayExp dag v k with | none => false | some e => coversExpStayPiece k e pc)
    (c v) (expTopRay dag v)
theorem isExpRayPiece_inDom {R : Nat} {pc : MergedBitPiece}
    (h : isExpRayPiece R pc = true) {x : Dyad} (hx : Dyad.Lt (Dyad.ofNat R) x) : pc.InDom x := by
  unfold isExpRayPiece at h; simp only [Bool.and_eq_true, Dyad.leb_true_iff, beq_iff_eq] at h
  cases hh : pc.hi with
  | none => exact ⟨Dyad.lt_of_le_of_lt h.1.1.1 hx, by rw [hh]; trivial⟩
  | some _ => rw [hh] at h; simp at h
theorem coversExpStayPiece_inDom {k e : Nat} {pc : MergedBitPiece}
    (h : coversExpStayPiece k e pc = true) {x : Dyad}
    (h1 : Dyad.Lt (Dyad.ofNat k) x) (h2 : Dyad.Le x (stayHi k e)) : pc.InDom x := by
  unfold coversExpStayPiece at h; simp only [Bool.and_eq_true, Dyad.leb_true_iff] at h; refine ⟨Dyad.lt_of_le_of_lt h.1.1 h1, ?_⟩
  cases hh : pc.hi with
  | none => trivial
  | some b => rw [hh] at h; exact Dyad.le_trans h2 (Dyad.leb_true_iff.mp h.1.2)
def ExpCacheOK (dag : List DAGGate) (c : DAGCache) : Prop :=
  ∀ v, v < dag.length → ∀ pc ∈ c v,
    (∀ z, Dyad.Lt (Dyad.ofNat (expTopRay dag v)) z → pc.InDom z → isExpRayPiece (expTopRay dag v) pc = true) ∧
    (∀ k e, expStayExp dag v k = some e → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (stayHi k e) →
      pc.InDom z → coversExpStayPiece k e pc = true)
theorem expCacheOK_empty (dag : List DAGGate) : ExpCacheOK dag emptyCache := fun _ _ _ hm => by cases hm
theorem expCacheOK_insertAt {dag : List DAGGate} {c : DAGCache} {v : Nat} {pc : MergedBitPiece}
    (hok : ExpCacheOK dag c)
    (hray : ∀ z, Dyad.Lt (Dyad.ofNat (expTopRay dag v)) z → pc.InDom z → isExpRayPiece (expTopRay dag v) pc = true)
    (hstay : ∀ k e, expStayExp dag v k = some e → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (stayHi k e) →
      pc.InDom z → coversExpStayPiece k e pc = true) :
    ExpCacheOK dag (insertAt c v pc) := by
  intro w hw q hq; unfold insertAt at hq
  by_cases h : w = v
  · subst h; simp only [ite_true] at hq
    cases hq with | head => exact ⟨hray, hstay⟩ | tail _ ht => exact hok w hw q ht
  · simp only [h, ite_false] at hq; exact hok w hw q hq
theorem isExpRayPiece_apply_ge {R : Nat} {p : MergedBitPiece} (h : isExpRayPiece R p = true) (x : Dyad) :
    Dyad.Le x (p.apply x) := by
  unfold isExpRayPiece at h; simp only [Bool.and_eq_true, Dyad.leb_true_iff, beq_iff_eq] at h; rcases h with ⟨⟨⟨_, _⟩, hsl⟩, hoff⟩
  have happ : Dyad.Eqv (p.apply x) (Dyad.add x p.offset) :=
    Dyad.eqv_trans (p.apply_eqv_std x) (by rw [hsl]; exact Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl _))
  apply (Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm happ)).mp
  unfold Dyad.Le Dyad.zero at hoff; unfold Dyad.Le Dyad.add; dsimp only at hoff ⊢; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hoff
  rw [Int.pow_add, Int.add_mul]; have hp := Dyad.pow2_pos_int x.exp; have hmul : 0 ≤ p.offset.num * (2 ^ x.exp : Int) := Int.mul_nonneg hoff (Int.le_of_lt hp)
  have h2 : x.num * ((2 ^ x.exp : Int) * (2 ^ p.offset.exp : Int)) = x.num * (2 ^ p.offset.exp : Int) * (2 ^ x.exp : Int) := by
    rw [Int.mul_comm (2 ^ x.exp : Int) (2 ^ p.offset.exp : Int), Int.mul_assoc]
  rw [h2]; exact Int.le_add_of_nonneg_right (Int.mul_nonneg hmul (Int.le_of_lt hp))
theorem isExpRayPiece_lift {R : Nat} {p : MergedBitPiece} (h : isExpRayPiece R p = true) :
    isExpRayPiece (R + 1) (MergedBitPiece.liftPiece p) = true := by
  unfold isExpRayPiece at h ⊢; simp only [Bool.and_eq_true, Dyad.leb_true_iff, beq_iff_eq] at h ⊢; rcases h with ⟨⟨⟨hlo, hhi⟩, hsl⟩, hoff⟩
  cases ph : p.hi with
  | none =>
    unfold MergedBitPiece.liftPiece; rw [ph, hsl]; dsimp only
    refine ⟨⟨⟨Dyad.maxD_le_iff.mpr ⟨Dyad.one_le_ofNat (by omega),
      (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.ofNat_succ_eqv R))).mp (Dyad.addOne_le_addOne.mpr hlo)⟩, rfl⟩, rfl⟩, ?_⟩
    have ho : Dyad.Eqv (Dyad.addAlign (Dyad.subAlign Dyad.one (Dyad.scale2Align Dyad.one 0)) p.offset) p.offset := by
      refine Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _)
        (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_zero _)))) (Dyad.eqv_refl _)) ?_)
      have h0 : Dyad.Eqv (Dyad.sub Dyad.one Dyad.one) Dyad.zero := by unfold Dyad.Eqv Dyad.sub Dyad.one Dyad.zero; dsimp only; simp
      exact Dyad.eqv_trans (Dyad.add_congr h0 (Dyad.eqv_refl _)) (Dyad.zero_add _)
    exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ho)).mp hoff
  | some _ => rw [ph] at hhi; simp at hhi
theorem isExpRayPiece_comp {R1 R2 : Nat} {p1 p2 : MergedBitPiece}
    (h1 : isExpRayPiece R1 p1 = true) (h2 : isExpRayPiece R2 p2 = true) :
    isExpRayPiece (Nat.max R1 R2) (MergedBitPiece.comp p1 p2) = true := by
  have hge := isExpRayPiece_apply_ge h1 (Dyad.ofNat (Nat.max R1 R2))
  unfold isExpRayPiece at h1 h2 ⊢; simp only [Bool.and_eq_true, Dyad.leb_true_iff, beq_iff_eq] at h1 h2 ⊢; rcases h1 with ⟨⟨⟨hlo1, hhi1⟩, hsl1⟩, hoff1⟩
  rcases h2 with ⟨⟨⟨hlo2, hhi2⟩, hsl2⟩, hoff2⟩
  cases ph1 : p1.hi <;> cases ph2 : p2.hi
  · unfold MergedBitPiece.comp; rw [ph1, ph2, hsl1, hsl2]; dsimp only
    refine ⟨⟨⟨Dyad.maxD_le_iff.mpr ⟨Dyad.le_trans hlo1 (Dyad.ofNat_le_iff.mpr (Nat.le_max_left R1 R2)), ?_⟩, rfl⟩, rfl⟩, ?_⟩
    · rw [MergedBitPiece.pullback_le_iff_le_apply]
      exact Dyad.le_trans (Dyad.le_trans hlo2 (Dyad.ofNat_le_iff.mpr (Nat.le_max_right R1 R2))) hge
    · have ho : Dyad.Eqv (Dyad.addAlign (Dyad.scale2Align p1.offset 0) p2.offset) (Dyad.add p1.offset p2.offset) :=
        Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_zero _)) (Dyad.eqv_refl _))
      apply (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ho)).mp
      unfold Dyad.Le Dyad.zero at hoff1 hoff2; unfold Dyad.Le Dyad.zero Dyad.add; dsimp only at hoff1 hoff2 ⊢
      simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hoff1 hoff2 ⊢
      exact Int.add_nonneg (Int.mul_nonneg hoff1 (Int.le_of_lt (Dyad.pow2_pos_int p2.offset.exp)))
        (Int.mul_nonneg hoff2 (Int.le_of_lt (Dyad.pow2_pos_int p1.offset.exp)))
  · rw [ph2] at hhi2; simp at hhi2
  · rw [ph1] at hhi1; simp at hhi1
  · rw [ph1] at hhi1; simp at hhi1
theorem evalGate_expCacheOK {dag : List DAGGate} (hwf : DAGWF dag) (hexp : PureExpandingDAG dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad),
      v < dag.length → v < fuel → Dyad.Lt Dyad.zero x →
      CacheSound dag c → CacheNoDup c → ExpCacheOK dag c →
      let r := evalGate dag C0 fuel c v x
      ExpCacheOK dag r.cache ∧
      (∀ z, Dyad.Lt (Dyad.ofNat (expTopRay dag v)) z → r.piece.InDom z → isExpRayPiece (expTopRay dag v) r.piece = true) ∧
      (∀ k e, expStayExp dag v k = some e → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (stayHi k e) →
        r.piece.InDom z → coversExpStayPiece k e r.piece = true) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x hv hf hx hc hnd hok; have hgate := hwf v hv; have his := hexp v hv
    have hR_eq := expTopRayAux_fuel_irrel hwf (v + 1) (f + 1) v hv (Nat.lt_succ_self v) hf
    have hS_eq := fun k => expStayExpAux_fuel_irrel hwf (v + 1) (f + 1) v k hv (Nat.lt_succ_self v) hf; dsimp only; unfold evalGate
    cases hfind : findCoveringPiece (c v) x with
    | some pc =>
      have hm := (findCoveringPiece_spec hfind).1; exact ⟨hok, (hok v hv pc hm).1, (hok v hv pc hm).2⟩
    | none =>
      cases hg : dag.getD v .id with
      | id =>
        have hray : ∀ z, Dyad.Lt (Dyad.ofNat (expTopRay dag v)) z → MergedBitPiece.pieceId.InDom z →
            isExpRayPiece (expTopRay dag v) MergedBitPiece.pieceId = true := fun _ _ _ => by
          unfold isExpRayPiece MergedBitPiece.pieceId
          have h00 : ((0 : Int) == 0) = true := rfl
          simp only [Option.isNone_none, h00, Bool.and_true, Bool.and_eq_true, Dyad.leb_true_iff]
          exact ⟨Dyad.zero_le_ofNat _, Dyad.le_refl _⟩
        have hstay : ∀ k e, expStayExp dag v k = some e → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (stayHi k e) →
            MergedBitPiece.pieceId.InDom z → coversExpStayPiece k e MergedBitPiece.pieceId = true := fun k _ _ _ _ _ _ => by
          unfold coversExpStayPiece MergedBitPiece.pieceId; simp only [Bool.and_true, Bool.and_eq_true, Dyad.leb_true_iff]
          refine ⟨Dyad.zero_le_ofNat k, (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.eqv_trans (MergedBitPiece.pieceId.apply_eqv_std _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero _) (Dyad.eqv_refl _)) (Dyad.add_zero _))))).mp (Dyad.le_refl _)⟩
        exact ⟨expCacheOK_insertAt hok hray hstay, hray, hstay⟩
      | genx =>
        have hRv : expTopRay dag v = 1 := by unfold expTopRay; rw [hR_eq]; unfold expTopRayAux; rw [hg]
        have hray : ∀ z, Dyad.Lt (Dyad.ofNat (expTopRay dag v)) z → (MergedBitPiece.pieceGenx x).InDom z →
            isExpRayPiece (expTopRay dag v) (MergedBitPiece.pieceGenx x) = true := by
          intro z hz hdom; rw [hRv] at hz ⊢; unfold MergedBitPiece.pieceGenx at hdom ⊢
          cases hleb : Dyad.leb x Dyad.one with
          | true => simp only [hleb, ite_true] at hdom; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hz hdom.2))
          | false => simp only [Bool.false_eq_true, ite_false]; rfl
        have hstay : ∀ k e, expStayExp dag v k = some e → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (stayHi k e) →
            (MergedBitPiece.pieceGenx x).InDom z → coversExpStayPiece k e (MergedBitPiece.pieceGenx x) = true := by
          intro k e hst z _ hzle hdom; unfold expStayExp at hst; rw [hS_eq k] at hst; unfold expStayExpAux at hst; rw [hg] at hst; dsimp only at hst
          by_cases hk : k = 0
          · subst hk; simp only [ite_true, Option.some.injEq] at hst; subst hst
            unfold MergedBitPiece.pieceGenx at hdom ⊢
            cases hleb : Dyad.leb x Dyad.one with
            | true => simp only [ite_true]; rfl
            | false =>
              simp only [hleb, Bool.false_eq_true, ite_false] at hdom
              exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hdom.1 (Dyad.le_trans hzle (stayHi_le_succ 0 1))))
          · simp only [hk, ite_false] at hst; cases hst
        exact ⟨expCacheOK_insertAt hok hray hstay, hray, hstay⟩
      | lift u =>
        rw [hg] at hgate; have hu_lt : u < dag.length := by omega
        have hu_f : u < f := by omega
        have hRv : expTopRay dag v = expTopRay dag u + 1 := by
          unfold expTopRay; rw [hR_eq]; unfold expTopRayAux; rw [hg]; dsimp only; rw [expTopRayAux_fuel_irrel hwf f (u + 1) u hu_lt hu_f (Nat.lt_succ_self u)]; rfl
        dsimp only
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hray : ∀ z, Dyad.Lt (Dyad.ofNat (expTopRay dag v)) z → MergedBitPiece.pieceLiftLow.InDom z →
              isExpRayPiece (expTopRay dag v) MergedBitPiece.pieceLiftLow = true := by
            intro z hz hdom; rw [hRv] at hz; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (by omega)) hz) hdom.2))
          have hstay : ∀ k e, expStayExp dag v k = some e → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (stayHi k e) →
              MergedBitPiece.pieceLiftLow.InDom z → coversExpStayPiece k e MergedBitPiece.pieceLiftLow = true := by
            intro k e _ z hkz _ hdom
            cases k with
            | zero =>
              unfold coversExpStayPiece MergedBitPiece.pieceLiftLow; simp only [Bool.and_eq_true, Dyad.leb_true_iff]
              exact ⟨⟨Dyad.le_refl _, stayHi_le_succ 0 e⟩, Dyad.leb_true_iff.mp rfl⟩
            | succ k' =>
              exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (by omega)) hkz) hdom.2))
          exact ⟨expCacheOK_insertAt hok hray hstay, hray, hstay⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero x.subOne := by
            rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
          have hih1 := ih c u x.subOne hu_lt hu_f hsub_pos hc hnd hok
          generalize hr1 : evalGate dag C0 f c u x.subOne = r1 at hih1 ⊢
          rcases hih1 with ⟨hok1, hray1, hstay1⟩
          have hray : ∀ z, Dyad.Lt (Dyad.ofNat (expTopRay dag v)) z → (MergedBitPiece.liftPiece r1.piece).InDom z →
              isExpRayPiece (expTopRay dag v) (MergedBitPiece.liftPiece r1.piece) = true := by
            intro z hz hdom; rw [hRv] at hz ⊢; rcases (MergedBitPiece.liftPiece_inDom_iff r1.piece z).mp hdom with ⟨_, hsubd⟩
            exact isExpRayPiece_lift (hray1 z.subOne (Dyad.lt_subOne_iff.mpr ((Dyad.lt_congr (Dyad.ofNat_succ_eqv _) (Dyad.eqv_refl _)).mp hz)) hsubd)
          have hstay : ∀ k e, expStayExp dag v k = some e → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (stayHi k e) →
              (MergedBitPiece.liftPiece r1.piece).InDom z → coversExpStayPiece k e (MergedBitPiece.liftPiece r1.piece) = true := by
            intro k e hst z hkz hzle hdom; rcases (MergedBitPiece.liftPiece_inDom_iff r1.piece z).mp hdom with ⟨hz1, hsubd⟩
            cases k with
            | zero => exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hz1 (Dyad.le_trans hzle (stayHi_le_succ 0 e))))
            | succ k' =>
              have hstu : expStayExp dag u k' = some e := by
                unfold expStayExp at hst ⊢; rw [hS_eq (k' + 1)] at hst; unfold expStayExpAux at hst; rw [hg] at hst; dsimp only at hst
                rw [if_neg (Nat.succ_ne_zero k')] at hst; simp only [Nat.add_sub_cancel] at hst
                rw [expStayExpAux_fuel_irrel hwf f (u + 1) u k' hu_lt hu_f (Nat.lt_succ_self u)] at hst; exact hst
              have hc1 := hstay1 k' e hstu z.subOne
                (Dyad.lt_subOne_iff.mpr ((Dyad.lt_congr (Dyad.ofNat_succ_eqv k') (Dyad.eqv_refl _)).mp hkz))
                (Dyad.subOne_le_iff.mpr ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (stayHi_addOne k' e))).mp hzle)) hsubd
              unfold coversExpStayPiece at hc1 ⊢; simp only [Bool.and_eq_true, Dyad.leb_true_iff] at hc1 ⊢; rcases hc1 with ⟨⟨hlo1, hhi1⟩, hap1⟩
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · unfold MergedBitPiece.liftPiece; dsimp only
                exact Dyad.maxD_le_iff.mpr ⟨Dyad.one_le_ofNat (by omega),
                  (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.ofNat_succ_eqv k'))).mp (Dyad.addOne_le_addOne.mpr hlo1)⟩
              · unfold MergedBitPiece.liftPiece; dsimp only
                cases ph : r1.piece.hi with
                | none => rfl
                | some b =>
                  rw [ph] at hhi1; exact Dyad.leb_true_iff.mpr
                    ((Dyad.le_congr (stayHi_addOne k' e) (Dyad.eqv_refl _)).mp (Dyad.addOne_le_addOne.mpr (Dyad.leb_true_iff.mp hhi1)))
              · have hlp := liftPiece_apply_eqv r1.piece (Dyad.ofNat (k' + 1))
                have hsk : Dyad.Eqv (Dyad.subOne (Dyad.ofNat (k' + 1))) (Dyad.ofNat k') :=
                  Dyad.eqv_trans (Dyad.subOne_congr (Dyad.ofNat_succ_eqv k')) (Dyad.addOne_subOne _)
                have happ := Dyad.eqv_trans hlp (Dyad.addOne_congr (r1.piece.apply_congr hsk))
                exact (Dyad.le_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv k')) (Dyad.eqv_symm happ)).mp (Dyad.addOne_le_addOne.mpr hap1)
          exact ⟨expCacheOK_insertAt hok1 hray hstay, hray, hstay⟩
      | cat u w =>
        rw [hg] at hgate; have hu_lt : u < dag.length := by omega
        have hw_lt : w < dag.length := by omega
        have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have hRv : expTopRay dag v = Nat.max (expTopRay dag u) (expTopRay dag w) := by
          unfold expTopRay; rw [hR_eq]; unfold expTopRayAux; rw [hg]; dsimp only
          rw [expTopRayAux_fuel_irrel hwf f (u + 1) u hu_lt hu_f (Nat.lt_succ_self u),
              expTopRayAux_fuel_irrel hwf f (w + 1) w hw_lt hw_f (Nat.lt_succ_self w)]
          rfl
        dsimp only; have hih1 := ih c u x hu_lt hu_f hx hc hnd hok; have hsp1 := evalGate_spec hwf C0 f c u x hu_lt hu_f hx hc hnd
        generalize hr1 : evalGate dag C0 f c u x = r1 at hih1 hsp1 ⊢
        rcases hih1 with ⟨hok1, hray1, hstay1⟩
        have hy1_pos : Dyad.Lt Dyad.zero r1.out :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos hwf (u + 1) u hu_lt (Nat.lt_succ_self u) x hx)
        have hih2 := ih r1.cache w r1.out hw_lt hw_f hy1_pos hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1 hok1
        generalize hr2 : evalGate dag C0 f r1.cache w r1.out = r2 at hih2 ⊢
        rcases hih2 with ⟨hok2, hray2, hstay2⟩; have hinf_u := pureExpanding_inflationary hwf hexp (u + 1) u hu_lt (Nat.lt_succ_self u)
        have hray : ∀ z, Dyad.Lt (Dyad.ofNat (expTopRay dag v)) z → (MergedBitPiece.comp r1.piece r2.piece).InDom z →
            isExpRayPiece (expTopRay dag v) (MergedBitPiece.comp r1.piece r2.piece) = true := by
          intro z hz hdom; rw [hRv] at hz ⊢; rcases (MergedBitPiece.comp_inDom_iff r1.piece r2.piece z).mp hdom with ⟨hd1, hd2⟩
          have hz_u := Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (Nat.le_max_left _ _)) hz
          have hz_w : Dyad.Lt (Dyad.ofNat (expTopRay dag w)) (r1.piece.apply z) :=
            Dyad.lt_of_lt_of_le (Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (Nat.le_max_right _ _)) hz)
              (Dyad.le_trans (hinf_u z (Dyad.lt_of_le_of_lt (Dyad.zero_le_ofNat _) hz)) (Dyad.le_of_eqv (hsp1.1 z hd1)))
          exact isExpRayPiece_comp (hray1 z hz_u hd1) (hray2 _ hz_w hd2)
        have hstay : ∀ k e, expStayExp dag v k = some e → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (stayHi k e) →
            (MergedBitPiece.comp r1.piece r2.piece).InDom z → coversExpStayPiece k e (MergedBitPiece.comp r1.piece r2.piece) = true := by
          intro k e hst z hkz hzle hdom; rcases (MergedBitPiece.comp_inDom_iff r1.piece r2.piece z).mp hdom with ⟨hd1, hd2⟩
          unfold expStayExp at hst; rw [hS_eq k] at hst; unfold expStayExpAux at hst; rw [hg] at hst; dsimp only at hst
          rw [expStayExpAux_fuel_irrel hwf f (u + 1) u k hu_lt hu_f (Nat.lt_succ_self u),
              expStayExpAux_fuel_irrel hwf f (w + 1) w k hw_lt hw_f (Nat.lt_succ_self w)] at hst
          cases hsu : expStayExp dag u k with
          | none => unfold expStayExp at hsu; rw [hsu] at hst; cases hst
          | some e1 =>
            cases hsw : expStayExp dag w k with
            | none => unfold expStayExp at hsu hsw; rw [hsu, hsw] at hst; cases hst
            | some e2 =>
              unfold expStayExp at hsu hsw; rw [hsu, hsw] at hst; dsimp only at hst
              injection hst with he; subst he
              have hz_e1 := Dyad.le_trans hzle (stayHi_mono_exp k (Nat.le_add_right e1 e2)); have hc1 := hstay1 k e1 hsu z hkz hz_e1 hd1
              have hsp_u := expStayExp_spec hwf hexp (u + 1) u k hu_lt (Nat.lt_succ_self u); rw [hsu] at hsp_u; dsimp only at hsp_u
              have hy_gt : Dyad.Lt (Dyad.ofNat k) (r1.piece.apply z) :=
                Dyad.lt_of_lt_of_le hkz (Dyad.le_trans (hinf_u z (Dyad.lt_of_le_of_lt (Dyad.zero_le_ofNat k) hkz))
                  (Dyad.le_of_eqv (hsp1.1 z hd1)))
              have hy_eqv := Dyad.eqv_trans (Dyad.eqv_symm (hsp1.1 z hd1)) (hsp_u.1 z hkz hz_e1)
              have hy_le : Dyad.Le (r1.piece.apply z) (stayHi k e2) := by
                apply (Dyad.le_congr (Dyad.eqv_symm hy_eqv) (stayHi_scale_eqv k e1 e2)).mp
                exact Dyad.add_le_add_left.mpr
                  ((Dyad.scale2_le_iff (e1 : Int)).mpr
                    (Dyad.add_le_iff_le_sub.mp ((Dyad.le_congr (Dyad.eqv_symm (Dyad.add_sub_cancel z (Dyad.ofNat k))) (Dyad.eqv_refl _)).mp hzle)))
              have hc2 := hstay2 k e2 hsw (r1.piece.apply z) hy_gt hy_le hd2
              have hdom_mid : r1.piece.InDom (stayHi k (e1 + e2)) :=
                coversExpStayPiece_inDom hc1 (stayHi_gt_k k (e1 + e2)) (stayHi_mono_exp k (Nat.le_add_right e1 e2))
              have hmid_eqv : Dyad.Eqv (r1.piece.apply (stayHi k (e1 + e2))) (stayHi k e2) :=
                Dyad.eqv_trans (Dyad.eqv_symm (hsp1.1 _ hdom_mid)) (Dyad.eqv_trans (hsp_u.1 _ (stayHi_gt_k k (e1 + e2)) (stayHi_mono_exp k (Nat.le_add_right e1 e2))) (stayHi_scale_eqv k e1 e2))
              unfold coversExpStayPiece at hc1 hc2 ⊢; simp only [Bool.and_eq_true, Dyad.leb_true_iff] at hc1 hc2 ⊢
              rcases hc1 with ⟨⟨hlo1, hhi1⟩, hap1⟩; rcases hc2 with ⟨⟨hlo2, hhi2⟩, hap2⟩; unfold MergedBitPiece.comp; dsimp only
              refine ⟨⟨Dyad.maxD_le_iff.mpr ⟨hlo1, (MergedBitPiece.pullback_le_iff_le_apply _ _ _).mpr (Dyad.le_trans hlo2 hap1)⟩, ?_⟩, ?_⟩
              · cases ph1 : r1.piece.hi <;> cases ph2 : r2.piece.hi
                · rfl
                · rw [ph2] at hhi2; dsimp only; exact Dyad.leb_true_iff.mpr ((MergedBitPiece.apply_le_iff_le_pullback _ _ _).mp
                    ((Dyad.le_congr (Dyad.eqv_symm hmid_eqv) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hhi2)))
                · rw [ph1] at hhi1; exact Dyad.leb_true_iff.mpr (Dyad.le_trans (stayHi_mono_exp k (Nat.le_add_right e1 e2)) (Dyad.leb_true_iff.mp hhi1))
                · rw [ph1] at hhi1; rw [ph2] at hhi2; dsimp only; apply Dyad.leb_true_iff.mpr; apply Dyad.le_minD_iff.mpr
                  exact ⟨Dyad.le_trans (stayHi_mono_exp k (Nat.le_add_right e1 e2)) (Dyad.leb_true_iff.mp hhi1),
                    (MergedBitPiece.apply_le_iff_le_pullback _ _ _).mp ((Dyad.le_congr (Dyad.eqv_symm hmid_eqv) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hhi2))⟩
              · exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (MergedBitPiece.comp_apply_eqv r1.piece r2.piece _))).mp
                  (Dyad.le_trans hap2 (r2.piece.apply_mono hap1))
        exact ⟨expCacheOK_insertAt hok2 hray hstay, hray, hstay⟩
      | genX => rw [hg] at his; cases his
      | bfBridge _ => rw [hg] at his; cases his
      | nbBridge _ => rw [hg] at his; cases his
theorem evalGate_pureExpanding_potential {dag : List DAGGate} (hwf : DAGWF dag) (hexp : PureExpandingDAG dag)
    (C0 tgt : Nat) (htgt : tgt < dag.length) :
    let M := countLifts dag + 1
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad) (ld : Nat),
      v < dag.length → v < fuel → Dyad.Lt Dyad.zero x →
      ld + countLiftsLt dag (v + 1) ≤ countLifts dag →
      CacheSound dag c → CacheNoDup c → ExpCacheOK dag c →
      let r := evalGate dag C0 fuel c v x
      Dyad.ceilSub1 x + ld ≤ Dyad.ceilSub1 r.out + ld ∧
      (r.cache tgt).length + expRayMissing dag r.cache tgt + expStayMissing dag r.cache tgt +
        (M - Nat.min M (Dyad.ceilSub1 r.out + ld)) ≤
      (c tgt).length + expRayMissing dag c tgt + expStayMissing dag c tgt +
        (M - Nat.min M (Dyad.ceilSub1 x + ld)) := by
  intro M fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x ld hv hf hx hld hc hnd hok; have hgate := hwf v hv; have his := hexp v hv; have hsp := evalGate_spec hwf C0 (f + 1) c v x hv hf hx hc hnd
    have hinf_v : Dyad.Le x (evalGate dag C0 (f + 1) c v x).out :=
      (Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm hsp.2.2.1)).mp (pureExpanding_inflationary hwf hexp (v + 1) v hv (Nat.lt_succ_self v) x hx)
    have hphi_mono : Dyad.ceilSub1 x + ld ≤ Dyad.ceilSub1 (evalGate dag C0 (f + 1) c v x).out + ld := by have := Dyad.ceilSub1_mono hx hinf_v; omega
    have hmin_mono : Nat.min M (Dyad.ceilSub1 x + ld) ≤ Nat.min M (Dyad.ceilSub1 (evalGate dag C0 (f + 1) c v x).out + ld) := nat_min_mono hphi_mono
    refine ⟨hphi_mono, ?_⟩
    have hself_miss : ∀ (c' : DAGCache) (pc : MergedBitPiece),
        c' tgt = c tgt → findCoveringPiece (c tgt) x = none →
        pc.Sound (evalDAG dag tgt) → pc.InDom x →
        (∀ z, Dyad.Lt (Dyad.ofNat (expTopRay dag tgt)) z → pc.InDom z → isExpRayPiece (expTopRay dag tgt) pc = true) →
        (∀ k e, expStayExp dag tgt k = some e → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (stayHi k e) → pc.InDom z → coversExpStayPiece k e pc = true) →
        ld + countLiftsLt dag (tgt + 1) ≤ countLifts dag →
        (insertAt c' tgt pc tgt).length + expRayMissing dag (insertAt c' tgt pc) tgt + expStayMissing dag (insertAt c' tgt pc) tgt +
          (M - Nat.min M (Dyad.ceilSub1 (pc.apply x) + ld)) ≤
        (c' tgt).length + expRayMissing dag c' tgt + expStayMissing dag c' tgt + (M - Nat.min M (Dyad.ceilSub1 x + ld)) := by
      intro c' pc hceq hnone hps hdom hray_p hstay_p hld_t; have hins_len : (insertAt c' tgt pc tgt).length = (c' tgt).length + 1 := by simp [insertAt]
      have hsub_t : ∀ q ∈ c' tgt, q ∈ insertAt c' tgt pc tgt := fun q hq => by simp [insertAt, hq]
      have hrm : expRayMissing dag (insertAt c' tgt pc) tgt ≤ expRayMissing dag c' tgt := flagMissing_mono hsub_t
      have hsm : expStayMissing dag (insertAt c' tgt pc) tgt ≤ expStayMissing dag c' tgt := slotMissing_mono _ _ hsub_t _
      have hinf_p : Dyad.Le x (pc.apply x) :=
        (Dyad.le_congr (Dyad.eqv_refl x) (hps x hdom)).mp (pureExpanding_inflationary hwf hexp (tgt + 1) tgt htgt (Nat.lt_succ_self tgt) x hx)
      have hmin_p : Nat.min M (Dyad.ceilSub1 x + ld) ≤ Nat.min M (Dyad.ceilSub1 (pc.apply x) + ld) :=
        nat_min_mono (by have := Dyad.ceilSub1_mono hx hinf_p; omega)
      have hmin_leM : Nat.min M (Dyad.ceilSub1 (pc.apply x) + ld) ≤ M := Nat.min_le_left _ _; rw [hins_len]
      by_cases hgtR : Dyad.Lt (Dyad.ofNat (expTopRay dag tgt)) x
      · have hgood := hray_p x hgtR hdom
        have hfalse : (c' tgt).any (isExpRayPiece (expTopRay dag tgt)) = false := by
          cases ha : (c' tgt).any (isExpRayPiece (expTopRay dag tgt)) with
          | false => rfl
          | true =>
            rcases List.any_eq_true.mp ha with ⟨q, hqm, hqp⟩; rw [hceq] at hqm
            exact False.elim (findCoveringPiece_none_iff.mp hnone q hqm (isExpRayPiece_inDom hqp hgtR))
        have hdrop : expRayMissing dag (insertAt c' tgt pc) tgt + 1 = expRayMissing dag c' tgt := by
          unfold expRayMissing; simp only [insertAt, ite_true]; exact flagMissing_drop_cons _ _ _ hfalse hgood
        omega
      · have hleR : Dyad.Le x (Dyad.ofNat (expTopRay dag tgt)) := by
          cases h : Dyad.ltb (Dyad.ofNat (expTopRay dag tgt)) x with
          | false => exact Dyad.ltb_false_iff.mp h
          | true => exact False.elim (hgtR (Dyad.ltb_true_iff.mp h))
        let k := Dyad.ceilSub1 x
        have hk_lt_R : k < expTopRay dag tgt := (Dyad.ceilSub1_lt_iff hx).mpr hleR; have hkx : Dyad.Lt (Dyad.ofNat k) x := Dyad.ceilSub1_lt hx
        have hR_le : expTopRay dag tgt ≤ countLiftsLt dag (tgt + 1) + 1 := expTopRay_le_lifts hwf (tgt + 1) tgt htgt (Nat.lt_succ_self tgt)
        have hk_ld_lt_M : k + ld < M := by dsimp only [M]; omega
        have hspec := expStayExp_spec hwf hexp (tgt + 1) tgt k htgt (Nat.lt_succ_self tgt)
        cases hst : expStayExp dag tgt k with
        | none =>
          unfold expStayExp at hst; rw [hst] at hspec
          have hout_gt : Dyad.Lt (Dyad.ofNat (k + 1)) (pc.apply x) := (Dyad.lt_congr (Dyad.eqv_refl _) (hps x hdom)).mp (hspec x hkx)
          have hslot_ge : k + 1 ≤ Dyad.ceilSub1 (pc.apply x) := (Dyad.le_ceilSub1_iff (Dyad.lt_of_lt_of_le hx hinf_p)).mpr hout_gt
          have hstep := nat_min_step (M := M) (a := k + ld) (b := Dyad.ceilSub1 (pc.apply x) + ld) (by omega) hk_ld_lt_M; dsimp only [k] at hstep; omega
        | some e =>
          unfold expStayExp at hst; rw [hst] at hspec
          by_cases hxhi : Dyad.Le x (stayHi k e)
          · have hgood := hstay_p k e hst x hkx hxhi hdom
            have hfalse : (c' tgt).any (fun pc => match expStayExp dag tgt k with | none => false | some e => coversExpStayPiece k e pc) = false := by
              cases ha : (c' tgt).any (fun pc => match expStayExp dag tgt k with | none => false | some e => coversExpStayPiece k e pc) with
              | false => rfl
              | true =>
                rcases List.any_eq_true.mp ha with ⟨q, hqm, hqp⟩; unfold expStayExp at hqp; rw [hst] at hqp; rw [hceq] at hqm
                exact False.elim (findCoveringPiece_none_iff.mp hnone q hqm (coversExpStayPiece_inDom hqp hkx hxhi))
            have hdrop : expStayMissing dag (insertAt c' tgt pc) tgt + 1 ≤ expStayMissing dag c' tgt := by
              unfold expStayMissing; simp only [insertAt, ite_true]
              exact slotMissing_drop_cons _ _ (c' tgt) pc k (by unfold expStayExp; rw [hst]; rfl) hfalse (by unfold expStayExp; rw [hst]; exact hgood) _ hk_lt_R
            omega
          · have hxgt : Dyad.Lt (stayHi k e) x := by
              cases h : Dyad.leb x (stayHi k e) with | false => exact Dyad.leb_false_iff.mp h | true => exact False.elim (hxhi (Dyad.leb_true_iff.mp h))
            have hout_gt : Dyad.Lt (Dyad.ofNat (k + 1)) (pc.apply x) := (Dyad.lt_congr (Dyad.eqv_refl _) (hps x hdom)).mp (hspec.2 x hxgt)
            have hslot_ge : k + 1 ≤ Dyad.ceilSub1 (pc.apply x) := (Dyad.le_ceilSub1_iff (Dyad.lt_of_lt_of_le hx hinf_p)).mpr hout_gt
            have hstep := nat_min_step (M := M) (a := k + ld) (b := Dyad.ceilSub1 (pc.apply x) + ld) (by omega) hk_ld_lt_M; dsimp only [k] at hstep; omega
    have hok_res := evalGate_expCacheOK hwf hexp C0 (f + 1) c v x hv hf hx hc hnd hok
    have hne_eq : ∀ (c' : DAGCache) (pc : MergedBitPiece), v ≠ tgt → insertAt c' v pc tgt = c' tgt := fun _ _ hne => by
      unfold insertAt; simp [Ne.symm hne]
    dsimp only at hsp hok_res hmin_mono ⊢; unfold evalGate at hsp hok_res hmin_mono ⊢
    cases hfind : findCoveringPiece (c v) x with
    | some pc => simp only [hfind] at hmin_mono ⊢; omega
    | none =>
      simp only [hfind] at hsp hok_res hmin_mono ⊢
      cases hg : dag.getD v .id with
      | id =>
        simp only [hg] at hsp hok_res hmin_mono ⊢
        by_cases hvt : v = tgt
        · subst hvt; exact hself_miss c MergedBitPiece.pieceId rfl hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
        · have heq := hne_eq c MergedBitPiece.pieceId hvt; unfold expRayMissing expStayMissing; rw [heq]; omega
      | genx =>
        simp only [hg] at hsp hok_res hmin_mono ⊢
        by_cases hvt : v = tgt
        · subst hvt; exact hself_miss c (MergedBitPiece.pieceGenx x) rfl hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
        · have heq := hne_eq c (MergedBitPiece.pieceGenx x) hvt; unfold expRayMissing expStayMissing; rw [heq]; omega
      | lift u =>
        rw [hg] at hgate; simp only [hg] at hsp hok_res hmin_mono ⊢; have hu_lt : u < dag.length := by omega
        have hu_f : u < f := by omega
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [hleb, ite_true] at hsp hok_res hmin_mono ⊢
          by_cases hvt : v = tgt
          · subst hvt; exact hself_miss c MergedBitPiece.pieceLiftLow rfl hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
          · have heq := hne_eq c MergedBitPiece.pieceLiftLow hvt; unfold expRayMissing expStayMissing; rw [heq]; omega
        | false =>
          simp only [hleb, Bool.false_eq_true, ite_false] at hsp hok_res hmin_mono ⊢; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero x.subOne := by
            rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
          have hstepL := countLiftsLt_step_of_lift dag hgate hg; have hsp1 := evalGate_spec hwf C0 f c u x.subOne hu_lt hu_f hsub_pos hc hnd
          have hih1 := ih c u x.subOne (ld + 1) hu_lt hu_f hsub_pos (by omega) hc hnd hok
          have hpres1 := evalGate_preserves_gt hwf C0 f c u v x.subOne hu_lt hu_f hgate
          generalize hr1 : evalGate dag C0 f c u x.subOne = r1 at hsp1 hih1 hpres1 hsp hok_res ⊢
          have hcs_in : Dyad.ceilSub1 x.subOne + (ld + 1) = Dyad.ceilSub1 x + ld := by
            have := Dyad.ceilSub1_subOne hx1; have := (Dyad.le_ceilSub1_iff hx).mpr hx1; omega
          by_cases hvt : v = tgt
          · subst hvt
            have hself := hself_miss r1.cache (MergedBitPiece.liftPiece r1.piece) hpres1 hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
            unfold expRayMissing expStayMissing at hself ⊢; rw [hpres1] at hself; exact hself
          · have heq := hne_eq r1.cache (MergedBitPiece.liftPiece r1.piece) hvt
            have hout_eqv : Dyad.Eqv ((MergedBitPiece.liftPiece r1.piece).apply x) (Dyad.addOne r1.out) :=
              Dyad.eqv_trans (liftPiece_apply_eqv r1.piece x) (Dyad.addOne_congr (Dyad.eqv_trans (Dyad.eqv_symm (hsp1.1 _ hsp1.2.1)) (Dyad.eqv_symm hsp1.2.2.1)))
            have hr1_pos : Dyad.Lt Dyad.zero r1.out :=
              (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos hwf (u + 1) u hu_lt (Nat.lt_succ_self u) _ hsub_pos)
            have hp2 : Dyad.Lt Dyad.zero (Dyad.addOne r1.out) :=
              Dyad.lt_trans hr1_pos (by unfold Dyad.Lt Dyad.addOne; dsimp only; exact Int.mul_lt_mul_of_pos_right (by have := Dyad.pow2_pos_int r1.out.exp; omega) (Dyad.pow2_pos_int r1.out.exp))
            have hcs_out : Dyad.ceilSub1 ((MergedBitPiece.liftPiece r1.piece).apply x) + ld = Dyad.ceilSub1 r1.out + (ld + 1) := by
              rw [Dyad.ceilSub1_congr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout_eqv)).mp hp2) hout_eqv, Dyad.ceilSub1_addOne hr1_pos]; omega
            unfold expRayMissing expStayMissing at hih1 ⊢; rw [heq, hcs_out]; rw [hcs_in] at hih1; omega
      | cat u w =>
        rw [hg] at hgate; simp only [hg] at hsp hok_res hmin_mono ⊢; have hu_lt : u < dag.length := by omega
        have hw_lt : w < dag.length := by omega
        have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have hmu := countLiftsLt_mono dag (a := u + 1) (b := v + 1) (by omega); have hmw := countLiftsLt_mono dag (a := w + 1) (b := v + 1) (by omega)
        have hsp1 := evalGate_spec hwf C0 f c u x hu_lt hu_f hx hc hnd; have hok1 := (evalGate_expCacheOK hwf hexp C0 f c u x hu_lt hu_f hx hc hnd hok).1
        have hih1 := ih c u x ld hu_lt hu_f hx (by omega) hc hnd hok; have hpres1 := evalGate_preserves_gt hwf C0 f c u v x hu_lt hu_f hgate.1
        generalize hr1 : evalGate dag C0 f c u x = r1 at hsp1 hok1 hih1 hpres1 hsp hok_res ⊢
        have hy1_pos : Dyad.Lt Dyad.zero r1.out :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos hwf (u + 1) u hu_lt (Nat.lt_succ_self u) x hx)
        have hsp2 := evalGate_spec hwf C0 f r1.cache w r1.out hw_lt hw_f hy1_pos hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1
        have hih2 := ih r1.cache w r1.out ld hw_lt hw_f hy1_pos (by omega) hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1 hok1
        have hpres2 := evalGate_preserves_gt hwf C0 f r1.cache w v r1.out hw_lt hw_f hgate.2
        generalize hr2 : evalGate dag C0 f r1.cache w r1.out = r2 at hsp2 hih2 hpres2 hsp hok_res ⊢
        by_cases hvt : v = tgt
        · subst hvt
          have h12 : r2.cache v = c v := by rw [hpres2, hpres1]
          have hself := hself_miss r2.cache (MergedBitPiece.comp r1.piece r2.piece) h12 hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
          unfold expRayMissing expStayMissing at hself ⊢; rw [h12] at hself; exact hself
        · have heq := hne_eq r2.cache (MergedBitPiece.comp r1.piece r2.piece) hvt
          have hout_eqv := evalGate_cat_out_eqv hsp1.1 hsp1.2.1 hsp1.2.2.1 hsp2.1 hsp2.2.1 hsp2.2.2.1
          have hy2_pos : Dyad.Lt Dyad.zero r2.out :=
            (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp2.2.2.1)).mp (evalDAG_pos hwf (w + 1) w hw_lt (Nat.lt_succ_self w) r1.out hy1_pos)
          have hcs := Dyad.ceilSub1_congr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout_eqv)).mp hy2_pos) hout_eqv
          unfold expRayMissing expStayMissing at hih1 hih2 ⊢; rw [heq, hcs]; omega
      | genX => rw [hg] at his; cases his
      | bfBridge _ => rw [hg] at his; cases his
      | nbBridge _ => rw [hg] at his; cases his

theorem theorem_pureExpanding_linear_width {dag : List DAGGate} (hwf : DAGWF dag) (hexp : PureExpandingDAG dag)
    (C0 : Nat) (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs) :
    let res := runDAGQueriesCT dag C0 emptyCache qs
    let S := dag.length
    let Q := qs.length
    let L := countLifts dag
    (∀ v, v < S →
      (res.cache v).length ≤ (L + 2) + Q * (L + 1) ∧
      ∀ qLog ∈ res.queryLogs,
        misses1Q qLog v ≤ 2 * L + 3 ∧ strahler1Q qLog v ≤ natLog2 (2 * L + 3) ∧
        (L = 0 → misses1Q qLog v ≤ 3 ∧ strahler1Q qLog v ≤ 1)) ∧
    maxWidth res.cache S ≤ (L + 2) + Q * (L + 1) ∧
    maxWidth res.cache S ≤ (Q + 1) * S + 1 := by
  dsimp only
  have hbatch : ∀ (qs' : List (Nat × Dyad)) (c : DAGCache) (v : Nat),
      v < dag.length → QueriesValid dag.length qs' → CacheSound dag c → CacheNoDup c → ExpCacheOK dag c →
      let r := runDAGQueriesCT dag C0 c qs'
      (r.cache v).length + expRayMissing dag r.cache v + expStayMissing dag r.cache v ≤
        (c v).length + expRayMissing dag c v + expStayMissing dag c v + qs'.length * (countLifts dag + 1) ∧
      (∀ qLog ∈ r.queryLogs, misses1Q qLog v ≤ 2 * countLifts dag + 3) := by
    intro qs'; induction qs' with
    | nil => intro _ _ _ _ _ _ _; exact ⟨by simp [runDAGQueriesCT], fun _ h => by cases h⟩
    | cons q rest ih =>
      rcases q with ⟨r, x⟩; intro c v hv ⟨hr, hx, hrest⟩ hc hnd hok; unfold runDAGQueriesCT; dsimp only [List.length_cons]
      have hld0 : 0 + countLiftsLt dag (r + 1) ≤ countLifts dag := by
        have := countLiftsLt_mono dag (a := r + 1) (b := dag.length) (by omega); unfold countLifts; omega
      have hpot := (evalGate_pureExpanding_potential hwf hexp C0 v hv (r + 1) c r x 0 hr (Nat.lt_succ_self r) hx hld0 hc hnd hok).2
      have hpar := evalGateCT_eq_evalGate dag C0 (r + 1) c r x 0; have hsp := evalGate_spec hwf C0 (r + 1) c r x hr (Nat.lt_succ_self r) hx hc hnd
      have hok1 := (evalGate_expCacheOK hwf hexp C0 (r + 1) c r x hr (Nat.lt_succ_self r) hx hc hnd hok).1
      have hinv := evalGateCT_invariants hwf C0 (r + 1) c r v x 0 hr (Nat.lt_succ_self r)
      have hc1 : CacheSound dag (evalGateCT dag C0 (r + 1) c r x 0).cache := by rw [hpar.2.2.1]; exact hsp.2.2.2.1
      have hnd1 : CacheNoDup (evalGateCT dag C0 (r + 1) c r x 0).cache := by rw [hpar.2.2.1]; exact hsp.2.2.2.2.2.2.1
      have hok1' : ExpCacheOK dag (evalGateCT dag C0 (r + 1) c r x 0).cache := by rw [hpar.2.2.1]; exact hok1
      have h2 := ih (evalGateCT dag C0 (r + 1) c r x 0).cache v hv hrest hc1 hnd1 hok1'
      have hmul : (rest.length + 1) * (countLifts dag + 1) = rest.length * (countLifts dag + 1) + (countLifts dag + 1) := by rw [Nat.add_mul, Nat.one_mul]
      have hM_le : countLifts dag + 1 - Nat.min (countLifts dag + 1) (Dyad.ceilSub1 x + 0) ≤ countLifts dag + 1 := Nat.sub_le _ _; rw [← hpar.2.2.1] at hpot
      refine ⟨by omega, ?_⟩
      intro qLog hmem; cases hmem with
      | head =>
        have hr1 : expRayMissing dag c v ≤ 1 := flagMissing_le_one _ _; have hs1 : expStayMissing dag c v ≤ expTopRay dag v := slotMissing_le _ _ _ _
        have hR : expTopRay dag v ≤ countLiftsLt dag (v + 1) + 1 := expTopRay_le_lifts hwf (v + 1) v hv (Nat.lt_succ_self v)
        have hLm : countLiftsLt dag (v + 1) ≤ countLifts dag := countLiftsLt_mono dag (by omega); have hlv := hinv.2.1; unfold misses1Q; dsimp only at hlv ⊢; omega
      | tail _ ht => exact h2.2 qLog ht
  have hall : ∀ v, v < dag.length →
      ((runDAGQueriesCT dag C0 emptyCache qs).cache v).length ≤ (countLifts dag + 2) + qs.length * (countLifts dag + 1) ∧
      ∀ qLog ∈ (runDAGQueriesCT dag C0 emptyCache qs).queryLogs,
        misses1Q qLog v ≤ 2 * countLifts dag + 3 ∧ strahler1Q qLog v ≤ natLog2 (2 * countLifts dag + 3) ∧
        (countLifts dag = 0 → misses1Q qLog v ≤ 3 ∧ strahler1Q qLog v ≤ 1) := by
    intro v hv; have hb := hbatch qs emptyCache v hv hq (cacheSound_empty dag) cacheNoDup_empty (expCacheOK_empty dag)
    have hr0 : expRayMissing dag emptyCache v ≤ 1 := flagMissing_le_one _ _; have hs0 : expStayMissing dag emptyCache v ≤ expTopRay dag v := slotMissing_le _ _ _ _
    have hR : expTopRay dag v ≤ countLiftsLt dag (v + 1) + 1 := expTopRay_le_lifts hwf (v + 1) v hv (Nat.lt_succ_self v)
    have hLm : countLiftsLt dag (v + 1) ≤ countLifts dag := countLiftsLt_mono dag (by omega); have hc0 : (emptyCache v).length = 0 := rfl; refine ⟨by omega, ?_⟩
    intro qLog hmem; have hm := hb.2 qLog hmem; have hprop := ((runDAGQueriesCT_width_eq_sumLeaves hwf C0 qs emptyCache v hq).2 qLog hmem).1
    have hstr : strahler1Q qLog v ≤ natLog2 (2 * countLifts dag + 3) := by
      by_cases hm0 : misses1Q qLog v = 0
      · have hemp := (MissTree.leaves_eq_zero_iff hprop).mp hm0; unfold strahler1Q; rw [hemp]; exact Nat.zero_le _
      · exact le_natLog2_of_pow2_le (Nat.le_trans (MissTree.two_pow_strahler_le_leaves hprop (fun he => by unfold misses1Q at hm0; rw [he] at hm0; simp [MissTree.leaves] at hm0)) hm)
    refine ⟨hm, hstr, ?_⟩
    intro hL0; rw [hL0] at hm; have hm3 : (qLog.tree v).leaves ≤ 3 := by unfold misses1Q at hm; omega
    refine ⟨by omega, ?_⟩
    by_cases hm0 : misses1Q qLog v = 0
    · have hemp := (MissTree.leaves_eq_zero_iff hprop).mp hm0; unfold strahler1Q; rw [hemp]; exact Nat.zero_le 1
    · exact le_one_of_pow2_le_three (Nat.le_trans (MissTree.two_pow_strahler_le_leaves hprop (fun he => by unfold misses1Q at hm0; rw [he] at hm0; simp [MissTree.leaves] at hm0)) hm3)
  have hW1 := maxWidth_le_of_all_le _ _ _ (fun v hv => (hall v hv).1)
  have hW2 : maxWidth (runDAGQueriesCT dag C0 emptyCache qs).cache dag.length ≤ (qs.length + 1) * dag.length + 1 := by
    cases hd : dag.length with
    | zero => exact Nat.le_trans (by simp [maxWidth]) (Nat.zero_le _)
    | succ s' =>
      have hL_lt : countLifts dag ≤ s' := by
        have h00 : isLiftGate (dag.getD 0 .id) = 0 := by
          have hg0 := hwf 0 (by omega)
          cases hg : dag.getD 0 .id <;> rw [hg] at hg0 <;> first | rfl | omega
        have aux : ∀ n, 1 ≤ n → countLiftsLt dag n ≤ n - 1 := by
          intro n; induction n with
          | zero => intro hk; exact False.elim (by omega)
          | succ k ihk =>
            intro hk; cases k with
            | zero =>
              have hs : countLiftsLt dag (0 + 1) = 0 + isLiftGate (dag.getD 0 .id) := rfl; omega
            | succ k' =>
              have hi := ihk (by omega); have hg := isLiftGate_le_one (dag.getD (k' + 1) .id)
              have hs : countLiftsLt dag (k' + 1 + 1) = countLiftsLt dag (k' + 1) + isLiftGate (dag.getD (k' + 1) .id) := rfl; omega
        unfold countLifts; rw [hd]; have := aux (s' + 1) (by omega); omega
      have hmul : qs.length * (countLifts dag + 1) ≤ qs.length * (s' + 1) := Nat.mul_le_mul_left qs.length (by omega)
      have hmul2 : (qs.length + 1) * (s' + 1) = qs.length * (s' + 1) + (s' + 1) := by rw [Nat.add_mul, Nat.one_mul]
      rw [hd] at hW1; omega
  exact ⟨hall, hW1, hW2⟩

-- -----------------------------------------------------------------------------
-- 3.3 `PureContractingDAG`: Contraction Drop Lemma & Linear-Width Conservation
-- -----------------------------------------------------------------------------

namespace Dyad
theorem sub_ofNat_sub_ofNat (x : Dyad) (a b : Nat) :
    Eqv (sub (sub x (ofNat a)) (ofNat b)) (sub x (ofNat (a + b))) := by
  unfold Eqv sub ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero, Int.natCast_add, Int.add_mul]
  have h : x.num - (a : Int) * (2 ^ x.exp : Int) - (b : Int) * (2 ^ x.exp : Int) =
      x.num - ((a : Int) * (2 ^ x.exp : Int) + (b : Int) * (2 ^ x.exp : Int)) := by omega
  rw [h]
theorem addOne_sub_ofNat_subOne (x : Dyad) (s : Nat) :
    Eqv (addOne (sub (subOne x) (ofNat s))) (sub x (ofNat s)) := by
  unfold Eqv addOne sub subOne ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero]
  have h : x.num - (2 ^ x.exp : Int) - (s : Int) * (2 ^ x.exp : Int) + (2 ^ x.exp : Int) =
      x.num - (s : Int) * (2 ^ x.exp : Int) := by omega
  rw [h]
theorem subOne_sub_ofNat (x : Dyad) (s : Nat) :
    Eqv (subOne (sub x (ofNat s))) (sub x (ofNat (s + 1))) := by
  unfold Eqv subOne sub ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
  have h : x.num - (s : Int) * (2 ^ x.exp : Int) - (2 ^ x.exp : Int) =
      x.num - ((s : Int) * (2 ^ x.exp : Int) + (2 ^ x.exp : Int)) := by omega
  rw [h]
theorem lt_sub_ofNat_iff {x : Dyad} {a b : Nat} :
    Lt (ofNat a) (sub x (ofNat b)) ↔ Lt (ofNat (a + b)) x := by
  unfold Lt sub ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero, Int.natCast_add, Int.add_mul]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem sub_ofNat_le_iff {x : Dyad} {a b : Nat} :
    Le (sub x (ofNat b)) (ofNat a) ↔ Le x (ofNat (a + b)) := by
  unfold Le sub ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero, Int.natCast_add, Int.add_mul]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem add_ofInt_neg (x : Dyad) (s : Nat) : Eqv (add x (ofInt (-(s : Int)))) (sub x (ofNat s)) := by
  unfold Eqv add sub ofInt ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero, Int.neg_mul]
  have h : x.num + -((s : Int) * (2 ^ x.exp : Int)) = x.num - (s : Int) * (2 ^ x.exp : Int) := by omega
  rw [h]

end Dyad
theorem genX_deflationary {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Le (DyadHomeo.genX.fwd x) x := by
  have hp := Dyad.pow2_pos_int x.exp
  have hxn : 0 < x.num := by
    unfold Dyad.Lt Dyad.zero at hx; dsimp only at hx; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hx; exact hx
  unfold DyadHomeo.genX; dsimp only
  cases hleb : Dyad.leb x Dyad.two with
  | true =>
    simp only [ite_true]; unfold Dyad.Le Dyad.half; dsimp only; rw [Int.pow_succ, Int.mul_comm (2 ^ x.exp : Int) 2, ← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (a := x.num) (b := x.num * 2) (by omega) (Int.le_of_lt hp)
  | false =>
    simp only [Bool.false_eq_true, ite_false]; unfold Dyad.Le Dyad.subOne; dsimp only; exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hp)
theorem genX_le_of_le_add_two {y : Dyad} {m : Nat}
    (hym : Dyad.Le y (Dyad.ofNat (m + 2))) : Dyad.Le (DyadHomeo.genX.fwd y) (Dyad.ofNat (m + 1)) := by
  cases hleb : Dyad.leb y Dyad.two with
  | true =>
    have hy2 := Dyad.leb_true_iff.mp hleb; have hfx := DyadHomeo.genX_of_le_two hy2
    have hh : Dyad.Le (Dyad.half y) Dyad.one := by
      unfold Dyad.Le Dyad.two at hy2; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hy2 ⊢; simp only [Int.pow_zero, Int.mul_one, Int.pow_succ] at hy2 ⊢; omega
    exact Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm hfx) (Dyad.eqv_refl _)).mp hh) (Dyad.one_le_ofNat (by omega))
  | false =>
    have hy2 := Dyad.leb_false_iff.mp hleb; have hfx := DyadHomeo.genX_of_gt_two hy2; apply (Dyad.le_congr (Dyad.eqv_symm hfx) (Dyad.eqv_refl _)).mp
    exact Dyad.subOne_le_iff.mpr ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.ofNat_succ_eqv (m + 1))).mp hym)
theorem pureContracting_deflationary {dag : List DAGGate} (hwf : DAGWF dag) (hcon : PureContractingDAG dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel → ∀ x : Dyad, Dyad.Lt Dyad.zero x →
      Dyad.Le ((evalDAGAux dag fuel v).fwd x) x := by
  intro fuel; induction fuel with
  | zero => intro _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf x hx; have hgate := hwf v hv; have his := hcon v hv; unfold evalDAGAux
    cases hg : dag.getD v .id with
    | id => exact Dyad.le_refl x
    | genX => exact genX_deflationary hx
    | lift u =>
      rw [hg] at hgate; dsimp only [DyadHomeo.lift]
      cases hleb : Dyad.leb x Dyad.one with
      | true => simp only [ite_true]; exact Dyad.le_refl x
      | false =>
        simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
        have hsp : Dyad.Lt Dyad.zero x.subOne := by
          rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
        exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.subOne_addOne x)).mp (Dyad.addOne_le_addOne.mpr (ih u (by omega) (by omega) x.subOne hsp))
    | bfBridge u =>
      rw [hg] at hgate; dsimp only [DyadHomeo.betaFreeBridge, DyadHomeo.comp]
      have hlift_le : Dyad.Le ((DyadHomeo.lift (evalDAGAux dag f u)).fwd x) x := by
        dsimp only [DyadHomeo.lift]
        cases hleb : Dyad.leb x Dyad.one with
        | true => simp only [ite_true]; exact Dyad.le_refl x
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsp : Dyad.Lt Dyad.zero x.subOne := by
            rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
          exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.subOne_addOne x)).mp (Dyad.addOne_le_addOne.mpr (ih u (by omega) (by omega) x.subOne hsp))
      have hlp : Dyad.Lt Dyad.zero ((DyadHomeo.lift (evalDAGAux dag f u)).fwd x) := lift_pos (evalDAG_pos hwf f u (by omega) (by omega)) hx
      exact Dyad.le_trans (genX_deflationary hlp) hlift_le
    | cat u w =>
      rw [hg] at hgate; dsimp only [DyadHomeo.comp]; have h1 := ih u (by omega) (by omega) x hx
      have hp1 := evalDAG_pos hwf f u (by omega) (by omega) x hx; exact Dyad.le_trans (ih w (by omega) (by omega) _ hp1) h1
    | genx => rw [hg] at his; cases his
    | nbBridge _ => rw [hg] at his; cases his
def conTopPairAux (dag : List DAGGate) : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | fuel + 1, v =>
    match dag.getD v .id with
    | .id => (0, 0)
    | .genX => (2, 1)
    | .lift u => let p := conTopPairAux dag fuel u; (p.1 + 1, p.2)
    | .bfBridge u => let p := conTopPairAux dag fuel u; (max (p.1 + 1) (2 + p.2), p.2 + 1)
    | .cat u w => let p1 := conTopPairAux dag fuel u; let p2 := conTopPairAux dag fuel w; (max p1.1 (p2.1 + p1.2), p1.2 + p2.2)
    | _ => (0, 0)
def conTopRay (dag : List DAGGate) (v : Nat) : Nat := (conTopPairAux dag (v + 1) v).1
def conTopShift (dag : List DAGGate) (v : Nat) : Nat := (conTopPairAux dag (v + 1) v).2
theorem conTopPairAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (f1 f2 v : Nat), v < dag.length → v < f1 → v < f2 → conTopPairAux dag f1 v = conTopPairAux dag f2 v := by
  intro f1; induction f1 with
  | zero => intro _ _ _ h1; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 v hv h1 h2; cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf v hv; unfold conTopPairAux
      cases hg : dag.getD v .id with
      | lift u | bfBridge u => rw [hg] at hgate; dsimp only; rw [ih f2' u (by omega) (by omega) (by omega)]
      | cat u w =>
        rw [hg] at hgate; dsimp only; rw [ih f2' u (by omega) (by omega) (by omega), ih f2' w (by omega) (by omega) (by omega)]
      | _ => rfl
theorem conTopPair_spec {dag : List DAGGate} (hwf : DAGWF dag) (hcon : PureContractingDAG dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel →
      let p := conTopPairAux dag fuel v
      (p.2 ≤ p.1 ∧ p.1 - p.2 ≤ countLiftsLt dag (v + 1) + 1) ∧
      (∀ x, Dyad.Lt (Dyad.ofNat p.1) x → Dyad.Eqv ((evalDAGAux dag fuel v).fwd x) (Dyad.sub x (Dyad.ofNat p.2))) ∧
      (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.ofNat p.1) →
        Dyad.Le ((evalDAGAux dag fuel v).fwd x) (Dyad.ofNat (countLiftsLt dag (v + 1) + 1))) := by
  intro fuel; induction fuel with
  | zero => intro _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf; have hgate := hwf v hv; have his := hcon v hv; dsimp only; unfold conTopPairAux evalDAGAux
    cases hg : dag.getD v .id with
    | id =>
      dsimp only [DyadHomeo.id]
      refine ⟨⟨by omega, by omega⟩, fun x _ => by unfold Dyad.Eqv Dyad.sub Dyad.ofNat; dsimp only; simp,
        fun x _ hx0 => Dyad.le_trans hx0 (Dyad.ofNat_le_iff.mpr (by omega))⟩
    | genX =>
      dsimp only
      refine ⟨⟨by omega, by omega⟩, fun x hx2 => Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hx2) (Dyad.subOne_eqv_sub_one x),
        fun x hx hx2 => ?_⟩
      have hfx := DyadHomeo.genX_of_le_two hx2
      have hh : Dyad.Le (Dyad.half x) Dyad.one := by
        unfold Dyad.Le Dyad.ofNat at hx2; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hx2 ⊢; simp only [Int.pow_zero, Int.mul_one, Int.pow_succ] at hx2 ⊢; omega
      exact Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm hfx) (Dyad.eqv_refl _)).mp hh) (Dyad.one_le_ofNat (by omega))
    | lift u =>
      rw [hg] at hgate; dsimp only; have hu_lt : u < dag.length := by omega
      have hih := ih u hu_lt (by omega); have hstep := countLiftsLt_step_of_lift dag hgate hg; refine ⟨⟨by omega, by omega⟩, fun x hxR => ?_, fun x hx hxR => ?_⟩
      · have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (by omega)) hxR
        have hsubR : Dyad.Lt (Dyad.ofNat (conTopPairAux dag f u).1) x.subOne :=
          Dyad.lt_subOne_iff.mpr ((Dyad.lt_congr (Dyad.ofNat_succ_eqv _) (Dyad.eqv_refl _)).mp hxR)
        exact Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hx1)
          (Dyad.eqv_trans (Dyad.addOne_congr (hih.2.1 x.subOne hsubR)) (Dyad.addOne_sub_ofNat_subOne x _))
      · cases hleb : Dyad.leb x Dyad.one with
        | true =>
          have hx1 := Dyad.leb_true_iff.mp hleb
          exact Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ hx1)) (Dyad.eqv_refl _)).mp hx1)
            (Dyad.one_le_ofNat (by omega))
        | false =>
          have hx1 := Dyad.leb_false_iff.mp hleb
          have hsp : Dyad.Lt Dyad.zero x.subOne := by
            rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
          have hsle : Dyad.Le x.subOne (Dyad.ofNat (conTopPairAux dag f u).1) :=
            Dyad.subOne_le_iff.mpr ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.ofNat_succ_eqv _)).mp hxR)
          have h1 := Dyad.addOne_le_addOne.mpr (hih.2.2 x.subOne hsp hsle)
          exact Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hx1)) (Dyad.eqv_symm (Dyad.ofNat_succ_eqv _))).mp h1)
            (Dyad.ofNat_le_iff.mpr (by omega))
    | bfBridge u =>
      rw [hg] at hgate; dsimp only [DyadHomeo.betaFreeBridge, DyadHomeo.comp]; have hu_lt : u < dag.length := by omega
      have hih := ih u hu_lt (by omega); have hmu := countLiftsLt_mono dag (a := u + 1) (b := v + 1) (by omega)
      refine ⟨⟨by have := Nat.le_max_right ((conTopPairAux dag f u).1 + 1) (2 + (conTopPairAux dag f u).2); omega,
        by have hle : max ((conTopPairAux dag f u).1 + 1) (2 + (conTopPairAux dag f u).2) ≤ (conTopPairAux dag f u).2 + 1 + (countLiftsLt dag (v + 1) + 1) :=
            Nat.max_le.mpr ⟨by omega, by omega⟩; omega⟩,
        fun x hxR => ?_, fun x hx hxR => ?_⟩
      · have hxRu : Dyad.Lt (Dyad.ofNat ((conTopPairAux dag f u).1 + 1)) x :=
          Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (Nat.le_max_left _ _)) hxR
        have hxsh : Dyad.Lt (Dyad.ofNat (2 + (conTopPairAux dag f u).2)) x := Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (Nat.le_max_right _ _)) hxR
        have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (by omega)) hxRu
        have hsubR : Dyad.Lt (Dyad.ofNat (conTopPairAux dag f u).1) x.subOne :=
          Dyad.lt_subOne_iff.mpr ((Dyad.lt_congr (Dyad.ofNat_succ_eqv _) (Dyad.eqv_refl _)).mp hxRu)
        have hlift_eq : Dyad.Eqv ((DyadHomeo.lift (evalDAGAux dag f u)).fwd x) (Dyad.sub x (Dyad.ofNat (conTopPairAux dag f u).2)) :=
          Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hx1)
            (Dyad.eqv_trans (Dyad.addOne_congr (hih.2.1 x.subOne hsubR)) (Dyad.addOne_sub_ofNat_subOne x _))
        have hy2 : Dyad.Lt Dyad.two ((DyadHomeo.lift (evalDAGAux dag f u)).fwd x) :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hlift_eq)).mp (Dyad.lt_sub_ofNat_iff.mpr hxsh)
        exact Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hy2)
          (Dyad.eqv_trans (Dyad.subOne_congr hlift_eq) (Dyad.subOne_sub_ofNat x _))
      · cases hleb : Dyad.leb x Dyad.one with
        | true =>
          have hx1 := Dyad.leb_true_iff.mp hleb; have hfx := DyadHomeo.betaFreeBridge_of_le_one (evalDAGAux dag f u) hx1
          have hh : Dyad.Le (Dyad.half x) Dyad.one := by
            unfold Dyad.Le Dyad.one at hx1; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hx1 ⊢
            simp only [Int.pow_zero, Int.mul_one, Int.pow_succ] at hx1 ⊢; have := Dyad.pow2_pos_int x.exp; omega
          exact Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm hfx) (Dyad.eqv_refl _)).mp hh) (Dyad.one_le_ofNat (by omega))
        | false =>
          have hx1 := Dyad.leb_false_iff.mp hleb
          have hsp : Dyad.Lt Dyad.zero x.subOne := by
            rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
          by_cases hleRu : Dyad.Le x (Dyad.ofNat ((conTopPairAux dag f u).1 + 1))
          · have hsle : Dyad.Le x.subOne (Dyad.ofNat (conTopPairAux dag f u).1) :=
              Dyad.subOne_le_iff.mpr ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.ofNat_succ_eqv _)).mp hleRu)
            have hy_le : Dyad.Le ((DyadHomeo.lift (evalDAGAux dag f u)).fwd x) (Dyad.ofNat (countLiftsLt dag (v + 1) + 2)) :=
              Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hx1)) (Dyad.eqv_symm (Dyad.ofNat_succ_eqv _))).mp
                (Dyad.addOne_le_addOne.mpr (hih.2.2 x.subOne hsp hsle))) (Dyad.ofNat_le_iff.mpr (by omega))
            exact genX_le_of_le_add_two hy_le
          · have hgtRu : Dyad.Lt (Dyad.ofNat ((conTopPairAux dag f u).1 + 1)) x := by
              cases h : Dyad.leb x (Dyad.ofNat ((conTopPairAux dag f u).1 + 1)) with
              | false => exact Dyad.leb_false_iff.mp h | true => exact False.elim (hleRu (Dyad.leb_true_iff.mp h))
            have hle_sh : Dyad.Le x (Dyad.ofNat (2 + (conTopPairAux dag f u).2)) := by
              have hlt3 := Dyad.ofNat_lt_iff.mp (Dyad.lt_of_lt_of_le hgtRu hxR)
              have hlt : (conTopPairAux dag f u).1 + 1 < 2 + (conTopPairAux dag f u).2 := by
                by_cases hcmp : (conTopPairAux dag f u).1 + 1 ≤ 2 + (conTopPairAux dag f u).2
                · rw [Nat.max_eq_right hcmp] at hlt3; exact hlt3
                · rw [Nat.max_eq_left (by omega)] at hlt3; omega
              rw [Nat.max_eq_right (by omega)] at hxR; exact hxR
            have hsubR : Dyad.Lt (Dyad.ofNat (conTopPairAux dag f u).1) x.subOne :=
              Dyad.lt_subOne_iff.mpr ((Dyad.lt_congr (Dyad.ofNat_succ_eqv _) (Dyad.eqv_refl _)).mp hgtRu)
            have hlift_eq : Dyad.Eqv ((DyadHomeo.lift (evalDAGAux dag f u)).fwd x) (Dyad.sub x (Dyad.ofNat (conTopPairAux dag f u).2)) :=
              Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hx1)
                (Dyad.eqv_trans (Dyad.addOne_congr (hih.2.1 x.subOne hsubR)) (Dyad.addOne_sub_ofNat_subOne x _))
            have hy_le2 : Dyad.Le ((DyadHomeo.lift (evalDAGAux dag f u)).fwd x) (Dyad.ofNat (countLiftsLt dag (v + 1) + 2)) :=
              Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm hlift_eq) (Dyad.eqv_refl _)).mp (Dyad.sub_ofNat_le_iff.mpr hle_sh))
                (Dyad.ofNat_le_iff.mpr (by omega))
            exact genX_le_of_le_add_two hy_le2
    | cat u w =>
      rw [hg] at hgate; dsimp only [DyadHomeo.comp]; have hu_lt : u < dag.length := by omega
      have hw_lt : w < dag.length := by omega
      have ih1 := ih u hu_lt (by omega); have ih2 := ih w hw_lt (by omega); have hmu := countLiftsLt_mono dag (a := u + 1) (b := v + 1) (by omega)
      have hmw := countLiftsLt_mono dag (a := w + 1) (b := v + 1) (by omega)
      refine ⟨⟨by have := Nat.le_max_right (conTopPairAux dag f u).1 ((conTopPairAux dag f w).1 + (conTopPairAux dag f u).2); omega,
        by have hle : max (conTopPairAux dag f u).1 ((conTopPairAux dag f w).1 + (conTopPairAux dag f u).2) ≤
            (conTopPairAux dag f u).2 + (conTopPairAux dag f w).2 + (countLiftsLt dag (v + 1) + 1) :=
            Nat.max_le.mpr ⟨by omega, by omega⟩; omega⟩,
        fun x hxR => ?_, fun x hx hxR => ?_⟩
      · have hx1 := Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (Nat.le_max_left _ _)) hxR
        have hx2 := Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (Nat.le_max_right _ _)) hxR; have hy_eq := ih1.2.1 x hx1
        have hy_gt : Dyad.Lt (Dyad.ofNat (conTopPairAux dag f w).1) ((evalDAGAux dag f u).fwd x) :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hy_eq)).mp (Dyad.lt_sub_ofNat_iff.mpr hx2)
        exact Dyad.eqv_trans (ih2.2.1 _ hy_gt) (Dyad.eqv_trans (Dyad.sub_congr hy_eq (Dyad.eqv_refl _)) (Dyad.sub_ofNat_sub_ofNat x _ _))
      · have hy_pos := evalDAG_pos hwf f u hu_lt (by omega) x hx
        by_cases hle1 : Dyad.Le x (Dyad.ofNat (conTopPairAux dag f u).1)
        · exact Dyad.le_trans (pureContracting_deflationary hwf hcon f w hw_lt (by omega) _ hy_pos)
            (Dyad.le_trans (ih1.2.2 x hx hle1) (Dyad.ofNat_le_iff.mpr (by omega)))
        · have hgt1 : Dyad.Lt (Dyad.ofNat (conTopPairAux dag f u).1) x := by
            cases h : Dyad.leb x (Dyad.ofNat (conTopPairAux dag f u).1) with
            | false => exact Dyad.leb_false_iff.mp h | true => exact False.elim (hle1 (Dyad.leb_true_iff.mp h))
          have hle2 : Dyad.Le x (Dyad.ofNat ((conTopPairAux dag f w).1 + (conTopPairAux dag f u).2)) := by
            have hlt := Dyad.ofNat_lt_iff.mp (Dyad.lt_of_lt_of_le hgt1 hxR)
            have hlt' : (conTopPairAux dag f u).1 < (conTopPairAux dag f w).1 + (conTopPairAux dag f u).2 := by
              by_cases hcmp : (conTopPairAux dag f u).1 ≤ (conTopPairAux dag f w).1 + (conTopPairAux dag f u).2
              · rw [Nat.max_eq_right hcmp] at hlt; exact hlt
              · rw [Nat.max_eq_left (by omega)] at hlt; omega
            rw [Nat.max_eq_right (by omega)] at hxR; exact hxR
          have hy_le : Dyad.Le ((evalDAGAux dag f u).fwd x) (Dyad.ofNat (conTopPairAux dag f w).1) :=
            (Dyad.le_congr (Dyad.eqv_symm (ih1.2.1 x hgt1)) (Dyad.eqv_refl _)).mp (Dyad.sub_ofNat_le_iff.mpr hle2)
          exact Dyad.le_trans (ih2.2.2 _ hy_pos hy_le) (Dyad.ofNat_le_iff.mpr (by omega))
    | genx => rw [hg] at his; cases his
    | nbBridge _ => rw [hg] at his; cases his
def conStayAux (dag : List DAGGate) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, v, k =>
    match dag.getD v .id with
    | .id => true
    | .genX => k == 0
    | .bfBridge _ => k == 0
    | .lift u => if k == 0 then true else conStayAux dag fuel u (k - 1)
    | .cat u w => conStayAux dag fuel u k && conStayAux dag fuel w k
    | _ => false
def conStay (dag : List DAGGate) (v k : Nat) : Bool := conStayAux dag (v + 1) v k
theorem conStayAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (f1 f2 v k : Nat), v < dag.length → v < f1 → v < f2 → conStayAux dag f1 v k = conStayAux dag f2 v k := by
  intro f1; induction f1 with
  | zero => intro _ _ _ _ h1; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 v k hv h1 h2; cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf v hv; unfold conStayAux
      cases hg : dag.getD v .id with
      | lift u => rw [hg] at hgate; dsimp only; split; rfl; exact ih f2' u (k - 1) (by omega) (by omega) (by omega)
      | cat u w =>
        rw [hg] at hgate; dsimp only; rw [ih f2' u k (by omega) (by omega) (by omega), ih f2' w k (by omega) (by omega) (by omega)]
      | _ => rfl
theorem conStay_zero {dag : List DAGGate} (hwf : DAGWF dag) (hcon : PureContractingDAG dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel → conStayAux dag fuel v 0 = true := by
  intro fuel; induction fuel with
  | zero => intro _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v hv hf; have hgate := hwf v hv; have his := hcon v hv; unfold conStayAux
    cases hg : dag.getD v .id with
    | id | genX | bfBridge _ | lift _ => rfl
    | cat u w => rw [hg] at hgate; dsimp only; rw [ih u (by omega) (by omega), ih w (by omega) (by omega)]; rfl
    | genx => rw [hg] at his; cases his
    | nbBridge _ => rw [hg] at his; cases his
theorem conStay_spec {dag : List DAGGate} (hwf : DAGWF dag) (hcon : PureContractingDAG dag) :
    ∀ (fuel v k : Nat), v < dag.length → v < fuel →
      ∀ x, Dyad.Lt (Dyad.ofNat k) x → Dyad.Le x (Dyad.ofNat (k + 1)) →
      if conStayAux dag fuel v k then
        Dyad.Lt (Dyad.ofNat k) ((evalDAGAux dag fuel v).fwd x) ∧ Dyad.Le ((evalDAGAux dag fuel v).fwd x) (Dyad.ofNat (k + 1))
      else
        Dyad.Le ((evalDAGAux dag fuel v).fwd x) (Dyad.ofNat k) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro v k hv hf x hkx hxk1; have hgate := hwf v hv; have his := hcon v hv; have hx_pos : Dyad.Lt Dyad.zero x := Dyad.lt_of_le_of_lt (Dyad.zero_le_ofNat k) hkx
    have hdef : Dyad.Le ((evalDAGAux dag (f + 1) v).fwd x) (Dyad.ofNat (k + 1)) :=
      Dyad.le_trans (pureContracting_deflationary hwf hcon (f + 1) v hv hf x hx_pos) hxk1
    unfold conStayAux evalDAGAux
    cases hg : dag.getD v .id with
    | id => exact ⟨hkx, hxk1⟩
    | genX =>
      cases k with
      | zero => exact ⟨genX_pos hx_pos, Dyad.le_trans (genX_deflationary hx_pos) hxk1⟩
      | succ k' =>
        have hb : (k' + 1 == 0) = false := rfl; dsimp only; rw [hb]; simp only [Bool.false_eq_true, ite_false]
        exact genX_le_of_le_add_two hxk1
    | bfBridge u =>
      rw [hg] at hgate; dsimp only [DyadHomeo.betaFreeBridge, DyadHomeo.comp]
      cases k with
      | zero =>
        have h00 : ((0 : Nat) == 0) = true := rfl; rw [h00]; simp only [ite_true]; have hp := evalDAG_pos hwf (f + 1) v hv hf x hx_pos
        unfold evalDAGAux at hp; rw [hg] at hp; exact ⟨hp, by unfold evalDAGAux at hdef; rw [hg] at hdef; exact hdef⟩
      | succ k' =>
        have hb : (k' + 1 == 0) = false := rfl; rw [hb]; simp only [Bool.false_eq_true, ite_false]
        have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (by omega)) hkx
        have hsp : Dyad.Lt Dyad.zero x.subOne := by
          rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
        have hlift_le : Dyad.Le ((DyadHomeo.lift (evalDAGAux dag f u)).fwd x) (Dyad.ofNat (k' + 2)) :=
          Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hx1)) (Dyad.subOne_addOne x)).mp
            (Dyad.addOne_le_addOne.mpr (pureContracting_deflationary hwf hcon f u (by omega) (by omega) x.subOne hsp))) hxk1
        exact genX_le_of_le_add_two hlift_le
    | lift u =>
      rw [hg] at hgate; dsimp only
      cases k with
      | zero =>
        have h00 : ((0 : Nat) == 0) = true := rfl; rw [h00]; simp only [ite_true]
        exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ hxk1))).mp hkx,
          (Dyad.le_congr (Dyad.eqv_symm (DyadHomeo.lift_of_le_one _ hxk1)) (Dyad.eqv_refl _)).mp hxk1⟩
      | succ k' =>
        have hb : (k' + 1 == 0) = false := rfl; rw [hb]; simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
        have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (by omega)) hkx
        have hsk : Dyad.Lt (Dyad.ofNat k') x.subOne := Dyad.lt_subOne_iff.mpr ((Dyad.lt_congr (Dyad.ofNat_succ_eqv k') (Dyad.eqv_refl _)).mp hkx)
        have hsk1 : Dyad.Le x.subOne (Dyad.ofNat (k' + 1)) := Dyad.subOne_le_iff.mpr ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.ofNat_succ_eqv (k' + 1))).mp hxk1)
        have hih := ih u k' (by omega) (by omega) x.subOne hsk hsk1; have hfx := DyadHomeo.lift_of_gt_one (evalDAGAux dag f u) hx1
        cases hs : conStayAux dag f u k' with
        | true =>
          rw [hs] at hih; simp only [ite_true] at hih ⊢
          exact ⟨(Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv k')) (Dyad.eqv_symm hfx)).mp (Dyad.addOne_lt_addOne.mpr hih.1),
            (Dyad.le_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm (Dyad.ofNat_succ_eqv (k' + 1)))).mp (Dyad.addOne_le_addOne.mpr hih.2)⟩
        | false =>
          rw [hs] at hih; simp only [Bool.false_eq_true, ite_false] at hih ⊢
          exact (Dyad.le_congr (Dyad.eqv_symm hfx) (Dyad.eqv_symm (Dyad.ofNat_succ_eqv k'))).mp (Dyad.addOne_le_addOne.mpr hih)
    | cat u w =>
      rw [hg] at hgate; dsimp only [DyadHomeo.comp]; have hu_lt : u < dag.length := by omega
      have hw_lt : w < dag.length := by omega
      have ihu := ih u k hu_lt (by omega) x hkx hxk1
      cases hsu : conStayAux dag f u k with
      | false =>
        rw [hsu] at ihu; simp only [Bool.false_and, Bool.false_eq_true, ite_false] at ihu ⊢
        exact Dyad.le_trans (pureContracting_deflationary hwf hcon f w hw_lt (by omega) _ (evalDAG_pos hwf f u hu_lt (by omega) x hx_pos)) ihu
      | true =>
        rw [hsu] at ihu; simp only [Bool.true_and, ite_true] at ihu ⊢; exact ih w k hw_lt (by omega) _ ihu.1 ihu.2
    | genx => rw [hg] at his; cases his
    | nbBridge _ => rw [hg] at his; cases his
def isConRayPiece (R sh : Nat) (pc : MergedBitPiece) : Bool :=
  Dyad.leb pc.lo (Dyad.ofNat R) && pc.hi.isNone && (pc.slope == 0) && Dyad.eqb pc.offset (Dyad.ofInt (-(sh : Int)))
def coversConStayPiece (k : Nat) (pc : MergedBitPiece) : Bool :=
  Dyad.leb pc.lo (Dyad.ofNat k) &&
  (match pc.hi with | none => true | some b => Dyad.leb (Dyad.ofNat (k + 1)) b) &&
  Dyad.leb (Dyad.ofNat k) (pc.apply (Dyad.ofNat k))
def conRayMissing (dag : List DAGGate) (c : DAGCache) (v : Nat) : Nat := flagMissing (isConRayPiece (conTopRay dag v) (conTopShift dag v)) (c v)
def conStayMissing (dag : List DAGGate) (c : DAGCache) (v : Nat) : Nat :=
  slotMissing (fun k => conStay dag v k) (fun k pc => coversConStayPiece k pc) (c v) (countLiftsLt dag (v + 1) + 1)
theorem isConRayPiece_inDom {R sh : Nat} {pc : MergedBitPiece}
    (h : isConRayPiece R sh pc = true) {x : Dyad} (hx : Dyad.Lt (Dyad.ofNat R) x) : pc.InDom x := by
  unfold isConRayPiece at h; simp only [Bool.and_eq_true, Dyad.leb_true_iff, Dyad.eqb_true_iff, beq_iff_eq] at h
  cases hh : pc.hi with
  | none => exact ⟨Dyad.lt_of_le_of_lt h.1.1.1 hx, by rw [hh]; trivial⟩
  | some _ => rw [hh] at h; simp at h
theorem isConRayPiece_apply_eqv {R sh : Nat} {pc : MergedBitPiece}
    (h : isConRayPiece R sh pc = true) (x : Dyad) : Dyad.Eqv (pc.apply x) (Dyad.sub x (Dyad.ofNat sh)) := by
  unfold isConRayPiece at h; simp only [Bool.and_eq_true, Dyad.leb_true_iff, Dyad.eqb_true_iff, beq_iff_eq] at h; rcases h with ⟨⟨⟨_, _⟩, hsl⟩, hoff⟩
  refine Dyad.eqv_trans (pc.apply_eqv_std x) (by rw [hsl]; exact Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero x) hoff) (Dyad.add_ofInt_neg x sh))
theorem coversConStayPiece_inDom {k : Nat} {pc : MergedBitPiece}
    (h : coversConStayPiece k pc = true) {x : Dyad}
    (h1 : Dyad.Lt (Dyad.ofNat k) x) (h2 : Dyad.Le x (Dyad.ofNat (k + 1))) : pc.InDom x := by
  unfold coversConStayPiece at h; simp only [Bool.and_eq_true, Dyad.leb_true_iff] at h; refine ⟨Dyad.lt_of_le_of_lt h.1.1 h1, ?_⟩
  cases hh : pc.hi with
  | none => trivial
  | some b => rw [hh] at h; exact Dyad.le_trans h2 (Dyad.leb_true_iff.mp h.1.2)
def ConCacheOK (dag : List DAGGate) (c : DAGCache) : Prop :=
  ∀ v, v < dag.length → ∀ pc ∈ c v,
    (∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag v)) z → pc.InDom z → isConRayPiece (conTopRay dag v) (conTopShift dag v) pc = true) ∧
    (∀ k, conStay dag v k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) →
      pc.InDom z → coversConStayPiece k pc = true)
theorem conCacheOK_empty (dag : List DAGGate) : ConCacheOK dag emptyCache := fun _ _ _ hm => by cases hm
theorem conCacheOK_insertAt {dag : List DAGGate} {c : DAGCache} {v : Nat} {pc : MergedBitPiece}
    (hok : ConCacheOK dag c)
    (hray : ∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag v)) z → pc.InDom z → isConRayPiece (conTopRay dag v) (conTopShift dag v) pc = true)
    (hstay : ∀ k, conStay dag v k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) →
      pc.InDom z → coversConStayPiece k pc = true) :
    ConCacheOK dag (insertAt c v pc) := by
  intro w hw q hq; unfold insertAt at hq
  by_cases h : w = v
  · subst h; simp only [ite_true] at hq
    cases hq with | head => exact ⟨hray, hstay⟩ | tail _ ht => exact hok w hw q ht
  · simp only [h, ite_false] at hq; exact hok w hw q hq
theorem isConRayPiece_lift {R sh : Nat} {p : MergedBitPiece} (h : isConRayPiece R sh p = true) :
    isConRayPiece (R + 1) sh (MergedBitPiece.liftPiece p) = true := by
  unfold isConRayPiece at h ⊢; simp only [Bool.and_eq_true, Dyad.leb_true_iff, Dyad.eqb_true_iff, beq_iff_eq] at h ⊢; rcases h with ⟨⟨⟨hlo, hhi⟩, hsl⟩, hoff⟩
  cases ph : p.hi with
  | none =>
    unfold MergedBitPiece.liftPiece; rw [ph, hsl]; dsimp only
    refine ⟨⟨⟨Dyad.maxD_le_iff.mpr ⟨Dyad.one_le_ofNat (by omega),
      (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.ofNat_succ_eqv R))).mp (Dyad.addOne_le_addOne.mpr hlo)⟩, rfl⟩, rfl⟩, ?_⟩
    have ho : Dyad.Eqv (Dyad.addAlign (Dyad.subAlign Dyad.one (Dyad.scale2Align Dyad.one 0)) p.offset) p.offset := by
      refine Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _)
        (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_zero _)))) (Dyad.eqv_refl _)) ?_)
      have h0 : Dyad.Eqv (Dyad.sub Dyad.one Dyad.one) Dyad.zero := by unfold Dyad.Eqv Dyad.sub Dyad.one Dyad.zero; dsimp only; simp
      exact Dyad.eqv_trans (Dyad.add_congr h0 (Dyad.eqv_refl _)) (Dyad.zero_add _)
    exact Dyad.eqv_trans ho hoff
  | some _ => rw [ph] at hhi; simp at hhi
theorem isConRayPiece_comp {R1 sh1 R2 sh2 : Nat} {p1 p2 : MergedBitPiece}
    (h1 : isConRayPiece R1 sh1 p1 = true) (h2 : isConRayPiece R2 sh2 p2 = true) :
    isConRayPiece (max R1 (R2 + sh1)) (sh1 + sh2) (MergedBitPiece.comp p1 p2) = true := by
  have happ1 := isConRayPiece_apply_eqv h1 (Dyad.ofNat (max R1 (R2 + sh1)))
  unfold isConRayPiece at h1 h2 ⊢; simp only [Bool.and_eq_true, Dyad.leb_true_iff, Dyad.eqb_true_iff, beq_iff_eq] at h1 h2 ⊢
  rcases h1 with ⟨⟨⟨hlo1, hhi1⟩, hsl1⟩, hoff1⟩; rcases h2 with ⟨⟨⟨hlo2, hhi2⟩, hsl2⟩, hoff2⟩
  cases ph1 : p1.hi <;> cases ph2 : p2.hi
  · unfold MergedBitPiece.comp; rw [ph1, ph2, hsl1, hsl2]; dsimp only
    refine ⟨⟨⟨Dyad.maxD_le_iff.mpr ⟨Dyad.le_trans hlo1 (Dyad.ofNat_le_iff.mpr (Nat.le_max_left _ _)), ?_⟩, rfl⟩, rfl⟩, ?_⟩
    · rw [MergedBitPiece.pullback_le_iff_le_apply]
      apply (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm happ1)).mp
      refine Dyad.le_trans hlo2 ?_
      unfold Dyad.Le Dyad.sub Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero]
      have hm : R2 + sh1 ≤ max R1 (R2 + sh1) := Nat.le_max_right R1 (R2 + sh1); omega
    · have ho := Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _)
        (Dyad.add_congr (Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.eqv_trans (Dyad.scale2_zero _) hoff1)) hoff2)
      refine Dyad.eqv_trans ho ?_
      unfold Dyad.Eqv Dyad.add Dyad.ofInt; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.natCast_add]; omega
  · rw [ph2] at hhi2; simp at hhi2
  · rw [ph1] at hhi1; simp at hhi1
  · rw [ph1] at hhi1; simp at hhi1
theorem evalGate_conCacheOK {dag : List DAGGate} (hwf : DAGWF dag) (hcon : PureContractingDAG dag) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad),
      v < dag.length → v < fuel → Dyad.Lt Dyad.zero x →
      CacheSound dag c → CacheNoDup c → ConCacheOK dag c →
      let r := evalGate dag C0 fuel c v x
      ConCacheOK dag r.cache ∧
      (∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag v)) z → r.piece.InDom z → isConRayPiece (conTopRay dag v) (conTopShift dag v) r.piece = true) ∧
      (∀ k, conStay dag v k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) →
        r.piece.InDom z → coversConStayPiece k r.piece = true) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x hv hf hx hc hnd hok; have hgate := hwf v hv; have his := hcon v hv
    have hP_eq := conTopPairAux_fuel_irrel hwf (v + 1) (f + 1) v hv (Nat.lt_succ_self v) hf
    have hS_eq := fun k => conStayAux_fuel_irrel hwf (v + 1) (f + 1) v k hv (Nat.lt_succ_self v) hf; dsimp only; unfold evalGate
    cases hfind : findCoveringPiece (c v) x with
    | some pc =>
      have hm := (findCoveringPiece_spec hfind).1; exact ⟨hok, (hok v hv pc hm).1, (hok v hv pc hm).2⟩
    | none =>
      cases hg : dag.getD v .id with
      | id =>
        have hP : conTopRay dag v = 0 ∧ conTopShift dag v = 0 := by unfold conTopRay conTopShift; rw [hP_eq]; unfold conTopPairAux; rw [hg]; exact ⟨rfl, rfl⟩
        have hray : ∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag v)) z → MergedBitPiece.pieceId.InDom z →
            isConRayPiece (conTopRay dag v) (conTopShift dag v) MergedBitPiece.pieceId = true := fun _ _ _ => by
          rw [hP.1, hP.2]; decide
        have hstay : ∀ k, conStay dag v k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) →
            MergedBitPiece.pieceId.InDom z → coversConStayPiece k MergedBitPiece.pieceId = true := fun k _ _ _ _ _ => by
          unfold coversConStayPiece MergedBitPiece.pieceId; simp only [Bool.and_true, Bool.and_eq_true, Dyad.leb_true_iff]
          exact ⟨Dyad.zero_le_ofNat k, (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.eqv_trans (MergedBitPiece.pieceId.apply_eqv_std _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero _) (Dyad.eqv_refl _)) (Dyad.add_zero _))))).mp (Dyad.le_refl _)⟩
        exact ⟨conCacheOK_insertAt hok hray hstay, hray, hstay⟩
      | genX =>
        have hP : conTopRay dag v = 2 ∧ conTopShift dag v = 1 := by unfold conTopRay conTopShift; rw [hP_eq]; unfold conTopPairAux; rw [hg]; exact ⟨rfl, rfl⟩
        have hray : ∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag v)) z → (MergedBitPiece.pieceGenX x).InDom z →
            isConRayPiece (conTopRay dag v) (conTopShift dag v) (MergedBitPiece.pieceGenX x) = true := by
          intro z hz hdom; rw [hP.1] at hz; rw [hP.1, hP.2]; unfold MergedBitPiece.pieceGenX at hdom ⊢
          cases hleb : Dyad.leb x Dyad.two with
          | true => simp only [hleb, ite_true] at hdom; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hz hdom.2))
          | false => simp only [Bool.false_eq_true, ite_false]; rfl
        have hstay : ∀ k, conStay dag v k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) →
            (MergedBitPiece.pieceGenX x).InDom z → coversConStayPiece k (MergedBitPiece.pieceGenX x) = true := by
          intro k hst z _ hz1 hdom; unfold conStay at hst; rw [hS_eq k] at hst; unfold conStayAux at hst; rw [hg] at hst
          have hk0 : k = 0 := beq_iff_eq.mp hst; subst hk0; unfold MergedBitPiece.pieceGenX at hdom ⊢
          cases hleb : Dyad.leb x Dyad.two with
          | true => simp only [ite_true]; decide
          | false =>
            simp only [hleb, Bool.false_eq_true, ite_false] at hdom
            exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hdom.1 (Dyad.le_trans hz1 (Dyad.leb_true_iff.mp (by decide)))))
        exact ⟨conCacheOK_insertAt hok hray hstay, hray, hstay⟩
      | lift u =>
        rw [hg] at hgate; have hu_lt : u < dag.length := by omega
        have hu_f : u < f := by omega
        have hP : conTopRay dag v = conTopRay dag u + 1 ∧ conTopShift dag v = conTopShift dag u := by
          unfold conTopRay conTopShift; rw [hP_eq]; unfold conTopPairAux; rw [hg]; dsimp only
          rw [conTopPairAux_fuel_irrel hwf f (u + 1) u hu_lt hu_f (Nat.lt_succ_self u)]; exact ⟨rfl, rfl⟩
        dsimp only
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hray : ∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag v)) z → MergedBitPiece.pieceLiftLow.InDom z →
              isConRayPiece (conTopRay dag v) (conTopShift dag v) MergedBitPiece.pieceLiftLow = true := by
            intro z hz hdom; rw [hP.1] at hz; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (by omega)) hz) hdom.2))
          have hstay : ∀ k, conStay dag v k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) →
              MergedBitPiece.pieceLiftLow.InDom z → coversConStayPiece k MergedBitPiece.pieceLiftLow = true := by
            intro k _ z hkz _ hdom
            cases k with
            | zero => decide
            | succ k' => exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (by omega)) hkz) hdom.2))
          exact ⟨conCacheOK_insertAt hok hray hstay, hray, hstay⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsp : Dyad.Lt Dyad.zero x.subOne := by
            rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
          have hih1 := ih c u x.subOne hu_lt hu_f hsp hc hnd hok
          generalize hr1 : evalGate dag C0 f c u x.subOne = r1 at hih1 ⊢
          rcases hih1 with ⟨hok1, hray1, hstay1⟩
          have hray : ∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag v)) z → (MergedBitPiece.liftPiece r1.piece).InDom z →
              isConRayPiece (conTopRay dag v) (conTopShift dag v) (MergedBitPiece.liftPiece r1.piece) = true := by
            intro z hz hdom; rw [hP.1] at hz; rw [hP.1, hP.2]; rcases (MergedBitPiece.liftPiece_inDom_iff r1.piece z).mp hdom with ⟨_, hsd⟩
            exact isConRayPiece_lift (hray1 z.subOne (Dyad.lt_subOne_iff.mpr ((Dyad.lt_congr (Dyad.ofNat_succ_eqv _) (Dyad.eqv_refl _)).mp hz)) hsd)
          have hstay : ∀ k, conStay dag v k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) →
              (MergedBitPiece.liftPiece r1.piece).InDom z → coversConStayPiece k (MergedBitPiece.liftPiece r1.piece) = true := by
            intro k hst z hkz hzk1 hdom; rcases (MergedBitPiece.liftPiece_inDom_iff r1.piece z).mp hdom with ⟨hz1, hsd⟩
            cases k with
            | zero => exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hz1 hzk1))
            | succ k' =>
              have hstu : conStay dag u k' = true := by
                unfold conStay at hst ⊢; rw [hS_eq (k' + 1)] at hst; unfold conStayAux at hst; rw [hg] at hst; dsimp only at hst
                have hb : (k' + 1 == 0) = false := rfl
                rw [hb] at hst; simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at hst
                rw [conStayAux_fuel_irrel hwf f (u + 1) u k' hu_lt hu_f (Nat.lt_succ_self u)] at hst; exact hst
              have hc1 := hstay1 k' hstu z.subOne
                (Dyad.lt_subOne_iff.mpr ((Dyad.lt_congr (Dyad.ofNat_succ_eqv k') (Dyad.eqv_refl _)).mp hkz))
                (Dyad.subOne_le_iff.mpr ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.ofNat_succ_eqv (k' + 1))).mp hzk1)) hsd
              unfold coversConStayPiece at hc1 ⊢; simp only [Bool.and_eq_true, Dyad.leb_true_iff] at hc1 ⊢; rcases hc1 with ⟨⟨hlo1, hhi1⟩, hap1⟩
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · unfold MergedBitPiece.liftPiece; dsimp only
                exact Dyad.maxD_le_iff.mpr ⟨Dyad.one_le_ofNat (by omega),
                  (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.ofNat_succ_eqv k'))).mp (Dyad.addOne_le_addOne.mpr hlo1)⟩
              · unfold MergedBitPiece.liftPiece; dsimp only
                cases ph : r1.piece.hi with
                | none => rfl
                | some b =>
                  rw [ph] at hhi1; exact Dyad.leb_true_iff.mpr
                    ((Dyad.le_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv (k' + 1))) (Dyad.eqv_refl _)).mp (Dyad.addOne_le_addOne.mpr (Dyad.leb_true_iff.mp hhi1)))
              · have hlp := liftPiece_apply_eqv r1.piece (Dyad.ofNat (k' + 1))
                have hsk := Dyad.eqv_trans (Dyad.subOne_congr (Dyad.ofNat_succ_eqv k')) (Dyad.addOne_subOne _)
                exact (Dyad.le_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv k')) (Dyad.eqv_symm (Dyad.eqv_trans hlp (Dyad.addOne_congr (r1.piece.apply_congr hsk))))).mp (Dyad.addOne_le_addOne.mpr hap1)
          exact ⟨conCacheOK_insertAt hok1 hray hstay, hray, hstay⟩
      | bfBridge u =>
        rw [hg] at hgate; have hu_lt : u < dag.length := by omega
        have hu_f : u < f := by omega
        have hP : conTopRay dag v = max (conTopRay dag u + 1) (2 + conTopShift dag u) ∧ conTopShift dag v = conTopShift dag u + 1 := by
          unfold conTopRay conTopShift; rw [hP_eq]; unfold conTopPairAux; rw [hg]; dsimp only
          rw [conTopPairAux_fuel_irrel hwf f (u + 1) u hu_lt hu_f (Nat.lt_succ_self u)]; exact ⟨rfl, rfl⟩
        dsimp only
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hray : ∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag v)) z → MergedBitPiece.pieceBFFirewall.InDom z →
              isConRayPiece (conTopRay dag v) (conTopShift dag v) MergedBitPiece.pieceBFFirewall = true := by
            intro z hz hdom; rw [hP.1] at hz
            have h1 : Dyad.Lt Dyad.one z := Dyad.lt_of_le_of_lt (Dyad.one_le_ofNat (Nat.le_trans (by omega) (Nat.le_max_left _ _))) hz
            exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h1 hdom.2))
          have hstay : ∀ k, conStay dag v k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) →
              MergedBitPiece.pieceBFFirewall.InDom z → coversConStayPiece k MergedBitPiece.pieceBFFirewall = true := by
            intro k hst _ _ _ _; unfold conStay at hst; rw [hS_eq k] at hst; unfold conStayAux at hst; rw [hg] at hst
            have hk0 : k = 0 := beq_iff_eq.mp hst; subst hk0; decide
          exact ⟨conCacheOK_insertAt hok hray hstay, hray, hstay⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsp : Dyad.Lt Dyad.zero x.subOne := by
            rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
          have hih1 := ih c u x.subOne hu_lt hu_f hsp hc hnd hok
          generalize hr1 : evalGate dag C0 f c u x.subOne = r1 at hih1 ⊢
          rcases hih1 with ⟨hok1, hray1, _⟩
          let pLift := MergedBitPiece.liftPiece r1.piece
          let pX := MergedBitPiece.pieceGenX (pLift.apply x)
          have hray : ∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag v)) z → (MergedBitPiece.comp pLift pX).InDom z →
              isConRayPiece (conTopRay dag v) (conTopShift dag v) (MergedBitPiece.comp pLift pX) = true := by
            intro z hz hdom; rw [hP.1] at hz; rw [hP.1, hP.2]; rcases (MergedBitPiece.comp_inDom_iff pLift pX z).mp hdom with ⟨hd1, hd2⟩
            rcases (MergedBitPiece.liftPiece_inDom_iff r1.piece z).mp hd1 with ⟨_, hsd⟩
            have hzRu := Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (Nat.le_max_left _ _)) hz
            have hpl := isConRayPiece_lift (hray1 z.subOne (Dyad.lt_subOne_iff.mpr ((Dyad.lt_congr (Dyad.ofNat_succ_eqv _) (Dyad.eqv_refl _)).mp hzRu)) hsd)
            have hz_sh := Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (Nat.le_max_right _ _)) hz
            have hy2 : Dyad.Lt Dyad.two (pLift.apply z) :=
              (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (isConRayPiece_apply_eqv hpl z))).mp (Dyad.lt_sub_ofNat_iff.mpr hz_sh)
            have hpX : isConRayPiece 2 1 pX = true := by
              unfold pX MergedBitPiece.pieceGenX at hd2 ⊢
              cases hly : Dyad.leb (pLift.apply x) Dyad.two with
              | true => simp only [hly, ite_true] at hd2; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hy2 hd2.2))
              | false => simp only [Bool.false_eq_true, ite_false]; rfl
            exact isConRayPiece_comp hpl hpX
          have hstay : ∀ k, conStay dag v k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) →
              (MergedBitPiece.comp pLift pX).InDom z → coversConStayPiece k (MergedBitPiece.comp pLift pX) = true := by
            intro k hst z _ hz1 hdom; unfold conStay at hst; rw [hS_eq k] at hst; unfold conStayAux at hst; rw [hg] at hst
            have hk0 : k = 0 := beq_iff_eq.mp hst; subst hk0; rcases (MergedBitPiece.comp_inDom_iff pLift pX z).mp hdom with ⟨hd1, _⟩
            rcases (MergedBitPiece.liftPiece_inDom_iff r1.piece z).mp hd1 with ⟨hzgt1, _⟩; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hzgt1 hz1))
          exact ⟨conCacheOK_insertAt hok1 hray hstay, hray, hstay⟩
      | cat u w =>
        rw [hg] at hgate; have hu_lt : u < dag.length := by omega
        have hw_lt : w < dag.length := by omega
        have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have hP : conTopRay dag v = max (conTopRay dag u) (conTopRay dag w + conTopShift dag u) ∧
            conTopShift dag v = conTopShift dag u + conTopShift dag w := by
          unfold conTopRay conTopShift; rw [hP_eq]; unfold conTopPairAux; rw [hg]; dsimp only
          rw [conTopPairAux_fuel_irrel hwf f (u + 1) u hu_lt hu_f (Nat.lt_succ_self u),
              conTopPairAux_fuel_irrel hwf f (w + 1) w hw_lt hw_f (Nat.lt_succ_self w)]; exact ⟨rfl, rfl⟩
        dsimp only; have hih1 := ih c u x hu_lt hu_f hx hc hnd hok; have hsp1 := evalGate_spec hwf C0 f c u x hu_lt hu_f hx hc hnd
        generalize hr1 : evalGate dag C0 f c u x = r1 at hih1 hsp1 ⊢
        rcases hih1 with ⟨hok1, hray1, hstay1⟩
        have hy1_pos : Dyad.Lt Dyad.zero r1.out :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos hwf (u + 1) u hu_lt (Nat.lt_succ_self u) x hx)
        have hih2 := ih r1.cache w r1.out hw_lt hw_f hy1_pos hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1 hok1
        generalize hr2 : evalGate dag C0 f r1.cache w r1.out = r2 at hih2 ⊢
        rcases hih2 with ⟨hok2, hray2, hstay2⟩
        have hray : ∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag v)) z → (MergedBitPiece.comp r1.piece r2.piece).InDom z →
            isConRayPiece (conTopRay dag v) (conTopShift dag v) (MergedBitPiece.comp r1.piece r2.piece) = true := by
          intro z hz hdom; rw [hP.1] at hz; rw [hP.1, hP.2]; rcases (MergedBitPiece.comp_inDom_iff r1.piece r2.piece z).mp hdom with ⟨hd1, hd2⟩
          have hz_u := Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (Nat.le_max_left _ _)) hz
          have hz_w := Dyad.lt_of_le_of_lt (Dyad.ofNat_le_iff.mpr (Nat.le_max_right _ _)) hz; have h1ok := hray1 z hz_u hd1
          have hy_gt : Dyad.Lt (Dyad.ofNat (conTopRay dag w)) (r1.piece.apply z) :=
            (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (isConRayPiece_apply_eqv h1ok z))).mp (Dyad.lt_sub_ofNat_iff.mpr hz_w)
          exact isConRayPiece_comp h1ok (hray2 _ hy_gt hd2)
        have hstay : ∀ k, conStay dag v k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) →
            (MergedBitPiece.comp r1.piece r2.piece).InDom z → coversConStayPiece k (MergedBitPiece.comp r1.piece r2.piece) = true := by
          intro k hst z hkz hzk1 hdom; rcases (MergedBitPiece.comp_inDom_iff r1.piece r2.piece z).mp hdom with ⟨hd1, hd2⟩
          unfold conStay at hst; rw [hS_eq k] at hst; unfold conStayAux at hst; rw [hg] at hst; dsimp only at hst
          rw [conStayAux_fuel_irrel hwf f (u + 1) u k hu_lt hu_f (Nat.lt_succ_self u),
              conStayAux_fuel_irrel hwf f (w + 1) w k hw_lt hw_f (Nat.lt_succ_self w)] at hst
          rcases Bool.and_eq_true_iff.mp hst with ⟨hsu, hsw⟩; have hc1 := hstay1 k hsu z hkz hzk1 hd1
          have hspec_u := conStay_spec hwf hcon (u + 1) u k hu_lt (Nat.lt_succ_self u) z hkz hzk1; rw [hsu] at hspec_u; simp only [ite_true] at hspec_u
          have hy_k : Dyad.Lt (Dyad.ofNat k) (r1.piece.apply z) := (Dyad.lt_congr (Dyad.eqv_refl _) (hsp1.1 z hd1)).mp hspec_u.1
          have hy_k1 : Dyad.Le (r1.piece.apply z) (Dyad.ofNat (k + 1)) := (Dyad.le_congr (hsp1.1 z hd1) (Dyad.eqv_refl _)).mp hspec_u.2
          have hc2 := hstay2 k hsw (r1.piece.apply z) hy_k hy_k1 hd2
          have hdom_k1 : r1.piece.InDom (Dyad.ofNat (k + 1)) := coversConStayPiece_inDom hc1 (Dyad.ofNat_lt_iff.mpr (by omega)) (Dyad.le_refl _)
          have hp1_k1 : Dyad.Le (r1.piece.apply (Dyad.ofNat (k + 1))) (Dyad.ofNat (k + 1)) :=
            (Dyad.le_congr (hsp1.1 _ hdom_k1) (Dyad.eqv_refl _)).mp
              (pureContracting_deflationary hwf hcon (u + 1) u hu_lt (Nat.lt_succ_self u) _ (by rw [← Dyad.ofNat_zero]; exact Dyad.ofNat_lt_iff.mpr (by omega)))
          unfold coversConStayPiece at hc1 hc2 ⊢; simp only [Bool.and_eq_true, Dyad.leb_true_iff] at hc1 hc2 ⊢
          rcases hc1 with ⟨⟨hlo1, hhi1⟩, hap1⟩; rcases hc2 with ⟨⟨hlo2, hhi2⟩, hap2⟩; unfold MergedBitPiece.comp; dsimp only
          refine ⟨⟨Dyad.maxD_le_iff.mpr ⟨hlo1, (MergedBitPiece.pullback_le_iff_le_apply _ _ _).mpr (Dyad.le_trans hlo2 hap1)⟩, ?_⟩, ?_⟩
          · cases ph1 : r1.piece.hi <;> cases ph2 : r2.piece.hi
            · rfl
            · rw [ph2] at hhi2; dsimp only; exact Dyad.leb_true_iff.mpr ((MergedBitPiece.apply_le_iff_le_pullback _ _ _).mp
                (Dyad.le_trans hp1_k1 (Dyad.leb_true_iff.mp hhi2)))
            · rw [ph1] at hhi1; exact hhi1
            · rw [ph1] at hhi1; rw [ph2] at hhi2; dsimp only; apply Dyad.leb_true_iff.mpr; apply Dyad.le_minD_iff.mpr
              exact ⟨Dyad.leb_true_iff.mp hhi1, (MergedBitPiece.apply_le_iff_le_pullback _ _ _).mp (Dyad.le_trans hp1_k1 (Dyad.leb_true_iff.mp hhi2))⟩
          · exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (MergedBitPiece.comp_apply_eqv r1.piece r2.piece _))).mp
              (Dyad.le_trans hap2 (r2.piece.apply_mono hap1))
        exact ⟨conCacheOK_insertAt hok2 hray hstay, hray, hstay⟩
      | genx => rw [hg] at his; cases his
      | nbBridge _ => rw [hg] at his; cases his
theorem evalGate_pureContracting_potential {dag : List DAGGate} (hwf : DAGWF dag) (hcon : PureContractingDAG dag)
    (C0 tgt : Nat) (htgt : tgt < dag.length) :
    let M := countLiftsBridges dag + 1
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad) (ld : Nat),
      v < dag.length → v < fuel → Dyad.Lt Dyad.zero x →
      ld + countLiftsBridgesLt dag (v + 1) ≤ countLiftsBridges dag →
      CacheSound dag c → CacheNoDup c → ConCacheOK dag c →
      let r := evalGate dag C0 fuel c v x
      Dyad.ceilSub1 r.out + ld ≤ Dyad.ceilSub1 x + ld ∧
      (r.cache tgt).length + conRayMissing dag r.cache tgt + conStayMissing dag r.cache tgt +
        Nat.min M (Dyad.ceilSub1 r.out + ld) ≤
      (c tgt).length + conRayMissing dag c tgt + conStayMissing dag c tgt +
        Nat.min M (Dyad.ceilSub1 x + ld) := by
  intro M fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x ld hv hf hx hld hc hnd hok; have hgate := hwf v hv; have his := hcon v hv; have hsp := evalGate_spec hwf C0 (f + 1) c v x hv hf hx hc hnd
    have hy_pos_v : Dyad.Lt Dyad.zero (evalGate dag C0 (f + 1) c v x).out :=
      (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp.2.2.1)).mp (evalDAG_pos hwf (v + 1) v hv (Nat.lt_succ_self v) x hx)
    have hdef_v : Dyad.Le (evalGate dag C0 (f + 1) c v x).out x :=
      (Dyad.le_congr (Dyad.eqv_symm hsp.2.2.1) (Dyad.eqv_refl x)).mp (pureContracting_deflationary hwf hcon (v + 1) v hv (Nat.lt_succ_self v) x hx)
    have hphi_mono : Dyad.ceilSub1 (evalGate dag C0 (f + 1) c v x).out + ld ≤ Dyad.ceilSub1 x + ld := by have := Dyad.ceilSub1_mono hy_pos_v hdef_v; omega
    have hmin_mono : Nat.min M (Dyad.ceilSub1 (evalGate dag C0 (f + 1) c v x).out + ld) ≤ Nat.min M (Dyad.ceilSub1 x + ld) := nat_min_mono hphi_mono
    refine ⟨hphi_mono, ?_⟩
    have hself_miss : ∀ (c' : DAGCache) (pc : MergedBitPiece),
        c' tgt = c tgt → findCoveringPiece (c tgt) x = none →
        pc.Sound (evalDAG dag tgt) → pc.InDom x →
        (∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag tgt)) z → pc.InDom z → isConRayPiece (conTopRay dag tgt) (conTopShift dag tgt) pc = true) →
        (∀ k, conStay dag tgt k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) → pc.InDom z → coversConStayPiece k pc = true) →
        ld + countLiftsBridgesLt dag (tgt + 1) ≤ countLiftsBridges dag →
        (insertAt c' tgt pc tgt).length + conRayMissing dag (insertAt c' tgt pc) tgt + conStayMissing dag (insertAt c' tgt pc) tgt +
          Nat.min M (Dyad.ceilSub1 (pc.apply x) + ld) ≤
        (c' tgt).length + conRayMissing dag c' tgt + conStayMissing dag c' tgt + Nat.min M (Dyad.ceilSub1 x + ld) := by
      intro c' pc hceq hnone hps hdom hray_p hstay_p hld_t; have hins_len : (insertAt c' tgt pc tgt).length = (c' tgt).length + 1 := by simp [insertAt]
      have hsub_t : ∀ q ∈ c' tgt, q ∈ insertAt c' tgt pc tgt := fun q hq => by simp [insertAt, hq]
      have hrm : conRayMissing dag (insertAt c' tgt pc) tgt ≤ conRayMissing dag c' tgt := flagMissing_mono hsub_t
      have hsm : conStayMissing dag (insertAt c' tgt pc) tgt ≤ conStayMissing dag c' tgt := slotMissing_mono _ _ hsub_t _
      have hy_pos : Dyad.Lt Dyad.zero (pc.apply x) :=
        (Dyad.lt_congr (Dyad.eqv_refl _) (hps x hdom)).mp (evalDAG_pos hwf (tgt + 1) tgt htgt (Nat.lt_succ_self tgt) x hx)
      have hdef_p : Dyad.Le (pc.apply x) x :=
        (Dyad.le_congr (hps x hdom) (Dyad.eqv_refl x)).mp (pureContracting_deflationary hwf hcon (tgt + 1) tgt htgt (Nat.lt_succ_self tgt) x hx)
      have hmin_p := nat_min_mono (M := M) (by have := Dyad.ceilSub1_mono hy_pos hdef_p; omega : Dyad.ceilSub1 (pc.apply x) + ld ≤ Dyad.ceilSub1 x + ld)
      rw [hins_len]
      by_cases hgtR : Dyad.Lt (Dyad.ofNat (conTopRay dag tgt)) x
      · have hgood := hray_p x hgtR hdom
        have hfalse : (c' tgt).any (isConRayPiece (conTopRay dag tgt) (conTopShift dag tgt)) = false := by
          cases ha : (c' tgt).any (isConRayPiece (conTopRay dag tgt) (conTopShift dag tgt)) with
          | false => rfl
          | true =>
            rcases List.any_eq_true.mp ha with ⟨q, hqm, hqp⟩; rw [hceq] at hqm
            exact False.elim (findCoveringPiece_none_iff.mp hnone q hqm (isConRayPiece_inDom hqp hgtR))
        have hdrop : conRayMissing dag (insertAt c' tgt pc) tgt + 1 = conRayMissing dag c' tgt := by
          unfold conRayMissing; simp only [insertAt, ite_true]; exact flagMissing_drop_cons _ _ _ hfalse hgood
        omega
      · have hleR : Dyad.Le x (Dyad.ofNat (conTopRay dag tgt)) := by
          cases h : Dyad.ltb (Dyad.ofNat (conTopRay dag tgt)) x with
          | false => exact Dyad.ltb_false_iff.mp h | true => exact False.elim (hgtR (Dyad.ltb_true_iff.mp h))
        let k := Dyad.ceilSub1 x
        have hkx : Dyad.Lt (Dyad.ofNat k) x := Dyad.ceilSub1_lt hx; have hxk1 : Dyad.Le x (Dyad.ofNat (k + 1)) := Dyad.ceilSub1_le hx
        have hL_le_B := countLiftsLt_le_bridgesLt dag (tgt + 1)
        by_cases hk_gt_L : countLiftsLt dag (tgt + 1) < k
        · have hout_le : Dyad.Le (pc.apply x) (Dyad.ofNat (countLiftsLt dag (tgt + 1) + 1)) :=
            (Dyad.le_congr (hps x hdom) (Dyad.eqv_refl _)).mp ((conTopPair_spec hwf hcon (tgt + 1) tgt htgt (Nat.lt_succ_self tgt)).2.2 x hx hleR)
          have hslot_lt : Dyad.ceilSub1 (pc.apply x) < countLiftsLt dag (tgt + 1) + 1 := (Dyad.ceilSub1_lt_iff hy_pos).mpr hout_le
          have hstep := nat_min_step (M := M) (a := Dyad.ceilSub1 (pc.apply x) + ld) (b := k + ld) (by omega) (by dsimp only [M]; omega)
          dsimp only [k] at hstep; omega
        · have hk_lt_S : k < countLiftsLt dag (tgt + 1) + 1 := by omega
          have hspec := conStay_spec hwf hcon (tgt + 1) tgt k htgt (Nat.lt_succ_self tgt) x hkx hxk1
          cases hst : conStay dag tgt k with
          | true =>
            have hgood := hstay_p k hst x hkx hxk1 hdom
            have hfalse : (c' tgt).any (coversConStayPiece k) = false := by
              cases ha : (c' tgt).any (coversConStayPiece k) with
              | false => rfl
              | true =>
                rcases List.any_eq_true.mp ha with ⟨q, hqm, hqp⟩; rw [hceq] at hqm
                exact False.elim (findCoveringPiece_none_iff.mp hnone q hqm (coversConStayPiece_inDom hqp hkx hxk1))
            have hdrop : conStayMissing dag (insertAt c' tgt pc) tgt + 1 ≤ conStayMissing dag c' tgt := by
              unfold conStayMissing; simp only [insertAt, ite_true]; exact slotMissing_drop_cons _ _ (c' tgt) pc k hst hfalse hgood _ hk_lt_S
            omega
          | false =>
            unfold conStay at hst; rw [hst] at hspec; simp only [Bool.false_eq_true, ite_false] at hspec
            have hout_le : Dyad.Le (pc.apply x) (Dyad.ofNat k) := (Dyad.le_congr (hps x hdom) (Dyad.eqv_refl _)).mp hspec
            have hslot_lt : Dyad.ceilSub1 (pc.apply x) < k := (Dyad.ceilSub1_lt_iff hy_pos).mpr hout_le
            have hstep := nat_min_step (M := M) (a := Dyad.ceilSub1 (pc.apply x) + ld) (b := k + ld) (by omega) (by dsimp only [M]; omega)
            dsimp only [k] at hstep; omega
    have hok_res := evalGate_conCacheOK hwf hcon C0 (f + 1) c v x hv hf hx hc hnd hok
    have hne_eq : ∀ (c' : DAGCache) (pc : MergedBitPiece), v ≠ tgt → insertAt c' v pc tgt = c' tgt := fun _ _ hne => by
      unfold insertAt; simp [Ne.symm hne]
    dsimp only at hsp hok_res hmin_mono ⊢; unfold evalGate at hsp hok_res hmin_mono ⊢
    cases hfind : findCoveringPiece (c v) x with
    | some pc => simp only [hfind] at hmin_mono ⊢; omega
    | none =>
      simp only [hfind] at hsp hok_res hmin_mono ⊢
      cases hg : dag.getD v .id with
      | id =>
        simp only [hg] at hsp hok_res hmin_mono ⊢
        by_cases hvt : v = tgt
        · subst hvt; exact hself_miss c MergedBitPiece.pieceId rfl hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
        · have heq := hne_eq c MergedBitPiece.pieceId hvt; unfold conRayMissing conStayMissing; rw [heq]; omega
      | genX =>
        simp only [hg] at hsp hok_res hmin_mono ⊢
        by_cases hvt : v = tgt
        · subst hvt; exact hself_miss c (MergedBitPiece.pieceGenX x) rfl hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
        · have heq := hne_eq c (MergedBitPiece.pieceGenX x) hvt; unfold conRayMissing conStayMissing; rw [heq]; omega
      | lift u =>
        rw [hg] at hgate; simp only [hg] at hsp hok_res hmin_mono ⊢; have hu_lt : u < dag.length := by omega
        have hu_f : u < f := by omega
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [hleb, ite_true] at hsp hok_res hmin_mono ⊢
          by_cases hvt : v = tgt
          · subst hvt; exact hself_miss c MergedBitPiece.pieceLiftLow rfl hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
          · have heq := hne_eq c MergedBitPiece.pieceLiftLow hvt; unfold conRayMissing conStayMissing; rw [heq]; omega
        | false =>
          simp only [hleb, Bool.false_eq_true, ite_false] at hsp hok_res hmin_mono ⊢; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero x.subOne := by
            rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
          have hstepB := countLiftsBridgesLt_step_of_lift dag hgate hg; have hsp1 := evalGate_spec hwf C0 f c u x.subOne hu_lt hu_f hsub_pos hc hnd
          have hih1 := ih c u x.subOne (ld + 1) hu_lt hu_f hsub_pos (by omega) hc hnd hok
          have hpres1 := evalGate_preserves_gt hwf C0 f c u v x.subOne hu_lt hu_f hgate
          generalize hr1 : evalGate dag C0 f c u x.subOne = r1 at hsp1 hih1 hpres1 hsp hok_res ⊢
          have hcs_in : Dyad.ceilSub1 x.subOne + (ld + 1) = Dyad.ceilSub1 x + ld := by
            have := Dyad.ceilSub1_subOne hx1; have := (Dyad.le_ceilSub1_iff hx).mpr hx1; omega
          by_cases hvt : v = tgt
          · subst hvt
            have hself := hself_miss r1.cache (MergedBitPiece.liftPiece r1.piece) hpres1 hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
            unfold conRayMissing conStayMissing at hself ⊢; rw [hpres1] at hself; exact hself
          · have heq := hne_eq r1.cache (MergedBitPiece.liftPiece r1.piece) hvt
            have hout_eqv : Dyad.Eqv ((MergedBitPiece.liftPiece r1.piece).apply x) (Dyad.addOne r1.out) :=
              Dyad.eqv_trans (liftPiece_apply_eqv r1.piece x) (Dyad.addOne_congr (Dyad.eqv_trans (Dyad.eqv_symm (hsp1.1 _ hsp1.2.1)) (Dyad.eqv_symm hsp1.2.2.1)))
            have hr1_pos : Dyad.Lt Dyad.zero r1.out :=
              (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos hwf (u + 1) u hu_lt (Nat.lt_succ_self u) _ hsub_pos)
            have hp2 : Dyad.Lt Dyad.zero (Dyad.addOne r1.out) :=
              Dyad.lt_trans hr1_pos (by unfold Dyad.Lt Dyad.addOne; dsimp only; exact Int.mul_lt_mul_of_pos_right (by have := Dyad.pow2_pos_int r1.out.exp; omega) (Dyad.pow2_pos_int r1.out.exp))
            have hcs_out : Dyad.ceilSub1 ((MergedBitPiece.liftPiece r1.piece).apply x) + ld = Dyad.ceilSub1 r1.out + (ld + 1) := by
              rw [Dyad.ceilSub1_congr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout_eqv)).mp hp2) hout_eqv, Dyad.ceilSub1_addOne hr1_pos]; omega
            unfold conRayMissing conStayMissing at hih1 ⊢; rw [heq, hcs_out]; rw [hcs_in] at hih1; omega
      | bfBridge u =>
        rw [hg] at hgate; simp only [hg] at hsp hok_res hmin_mono ⊢; have hu_lt : u < dag.length := by omega
        have hu_f : u < f := by omega
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [hleb, ite_true] at hsp hok_res hmin_mono ⊢
          by_cases hvt : v = tgt
          · subst hvt; exact hself_miss c MergedBitPiece.pieceBFFirewall rfl hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
          · have heq := hne_eq c MergedBitPiece.pieceBFFirewall hvt; unfold conRayMissing conStayMissing; rw [heq]; omega
        | false =>
          simp only [hleb, Bool.false_eq_true, ite_false] at hsp hok_res hmin_mono ⊢; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero x.subOne := by
            rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
          have hstepB := countLiftsBridgesLt_step_of_bfBridge dag hgate hg; have hsp1 := evalGate_spec hwf C0 f c u x.subOne hu_lt hu_f hsub_pos hc hnd
          have hih1 := ih c u x.subOne (ld + 1) hu_lt hu_f hsub_pos (by omega) hc hnd hok
          have hpres1 := evalGate_preserves_gt hwf C0 f c u v x.subOne hu_lt hu_f hgate
          generalize hr1 : evalGate dag C0 f c u x.subOne = r1 at hsp1 hih1 hpres1 hsp hok_res ⊢
          have hcs_in : Dyad.ceilSub1 x.subOne + (ld + 1) = Dyad.ceilSub1 x + ld := by
            have := Dyad.ceilSub1_subOne hx1; have := (Dyad.le_ceilSub1_iff hx).mpr hx1; omega
          by_cases hvt : v = tgt
          · subst hvt
            have hself := hself_miss r1.cache _ hpres1 hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
            unfold conRayMissing conStayMissing at hself ⊢; rw [hpres1] at hself; exact hself
          · have heq := hne_eq r1.cache (MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))) hvt
            have hr1_pos : Dyad.Lt Dyad.zero r1.out :=
              (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos hwf (u + 1) u hu_lt (Nat.lt_succ_self u) _ hsub_pos)
            have hp2 : Dyad.Lt Dyad.zero (Dyad.addOne r1.out) :=
              Dyad.lt_trans hr1_pos (by unfold Dyad.Lt Dyad.addOne; dsimp only; exact Int.mul_lt_mul_of_pos_right (by have := Dyad.pow2_pos_int r1.out.exp; omega) (Dyad.pow2_pos_int r1.out.exp))
            have hl_eqv : Dyad.Eqv ((MergedBitPiece.liftPiece r1.piece).apply x) (Dyad.addOne r1.out) :=
              Dyad.eqv_trans (liftPiece_apply_eqv r1.piece x) (Dyad.addOne_congr (Dyad.eqv_trans (Dyad.eqv_symm (hsp1.1 _ hsp1.2.1)) (Dyad.eqv_symm hsp1.2.2.1)))
            have hout_le : Dyad.Le ((MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))).apply x) (Dyad.addOne r1.out) := by
              have hcomp := MergedBitPiece.comp_apply_eqv (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x)) x
              have hy_p : Dyad.Lt Dyad.zero ((MergedBitPiece.liftPiece r1.piece).apply x) := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hl_eqv)).mp hp2
              have hgx := MergedBitPiece.pieceGenX_sound ((MergedBitPiece.liftPiece r1.piece).apply x) _ (MergedBitPiece.pieceGenX_inDom hy_p)
              have hdefX := genX_deflationary hy_p; exact (Dyad.le_congr (Dyad.eqv_symm hcomp) hl_eqv).mp ((Dyad.le_congr hgx (Dyad.eqv_refl _)).mp hdefX)
            have hcs_out : Dyad.ceilSub1 ((MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))).apply x) + ld ≤ Dyad.ceilSub1 r1.out + (ld + 1) := by
              have hpos_out : Dyad.Lt Dyad.zero ((MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))).apply x) :=
                (Dyad.lt_congr (Dyad.eqv_refl _) (hsp.1 x hsp.2.1)).mp (evalDAG_pos hwf (v + 1) v hv (Nat.lt_succ_self v) x hx)
              have := Dyad.ceilSub1_mono hpos_out hout_le; rw [Dyad.ceilSub1_addOne hr1_pos] at this; omega
            have hmin_step := nat_min_mono (M := M) hcs_out; unfold conRayMissing conStayMissing at hih1 ⊢; rw [heq]; rw [hcs_in] at hih1; omega
      | cat u w =>
        rw [hg] at hgate; simp only [hg] at hsp hok_res hmin_mono ⊢; have hu_lt : u < dag.length := by omega
        have hw_lt : w < dag.length := by omega
        have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have hmu := countLiftsBridgesLt_mono dag (a := u + 1) (b := v + 1) (by omega); have hmw := countLiftsBridgesLt_mono dag (a := w + 1) (b := v + 1) (by omega)
        have hsp1 := evalGate_spec hwf C0 f c u x hu_lt hu_f hx hc hnd; have hok1 := (evalGate_conCacheOK hwf hcon C0 f c u x hu_lt hu_f hx hc hnd hok).1
        have hih1 := ih c u x ld hu_lt hu_f hx (by omega) hc hnd hok; have hpres1 := evalGate_preserves_gt hwf C0 f c u v x hu_lt hu_f hgate.1
        generalize hr1 : evalGate dag C0 f c u x = r1 at hsp1 hok1 hih1 hpres1 hsp hok_res ⊢
        have hy1_pos : Dyad.Lt Dyad.zero r1.out :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos hwf (u + 1) u hu_lt (Nat.lt_succ_self u) x hx)
        have hsp2 := evalGate_spec hwf C0 f r1.cache w r1.out hw_lt hw_f hy1_pos hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1
        have hih2 := ih r1.cache w r1.out ld hw_lt hw_f hy1_pos (by omega) hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1 hok1
        have hpres2 := evalGate_preserves_gt hwf C0 f r1.cache w v r1.out hw_lt hw_f hgate.2
        generalize hr2 : evalGate dag C0 f r1.cache w r1.out = r2 at hsp2 hih2 hpres2 hsp hok_res ⊢
        by_cases hvt : v = tgt
        · subst hvt
          have h12 : r2.cache v = c v := by rw [hpres2, hpres1]
          have hself := hself_miss r2.cache (MergedBitPiece.comp r1.piece r2.piece) h12 hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2 hld
          unfold conRayMissing conStayMissing at hself ⊢; rw [h12] at hself; exact hself
        · have heq := hne_eq r2.cache (MergedBitPiece.comp r1.piece r2.piece) hvt
          have hout_eqv := evalGate_cat_out_eqv hsp1.1 hsp1.2.1 hsp1.2.2.1 hsp2.1 hsp2.2.1 hsp2.2.2.1
          have hy2_pos : Dyad.Lt Dyad.zero r2.out :=
            (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp2.2.2.1)).mp (evalDAG_pos hwf (w + 1) w hw_lt (Nat.lt_succ_self w) r1.out hy1_pos)
          have hcs := Dyad.ceilSub1_congr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout_eqv)).mp hy2_pos) hout_eqv
          unfold conRayMissing conStayMissing at hih1 hih2 ⊢; rw [heq, hcs]; omega
      | genx => rw [hg] at his; cases his
      | nbBridge _ => rw [hg] at his; cases his

theorem theorem_pureContracting_linear_width {dag : List DAGGate} (hwf : DAGWF dag) (hcon : PureContractingDAG dag)
    (C0 : Nat) (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs) :
    let res := runDAGQueriesCT dag C0 emptyCache qs
    let S := dag.length
    let Q := qs.length
    let L := countLiftsBridges dag
    (∀ v, v < S →
      (res.cache v).length ≤ (L + 2) + Q * (L + 1) ∧
      ∀ qLog ∈ res.queryLogs, misses1Q qLog v ≤ 2 * L + 3 ∧ strahler1Q qLog v ≤ natLog2 (2 * L + 3)) ∧
    maxWidth res.cache S ≤ (L + 2) + Q * (L + 1) ∧
    maxWidth res.cache S ≤ (Q + 1) * S + 1 := by
  dsimp only
  have hbatch : ∀ (qs' : List (Nat × Dyad)) (c : DAGCache) (v : Nat),
      v < dag.length → QueriesValid dag.length qs' → CacheSound dag c → CacheNoDup c → ConCacheOK dag c →
      let r := runDAGQueriesCT dag C0 c qs'
      (r.cache v).length + conRayMissing dag r.cache v + conStayMissing dag r.cache v ≤
        (c v).length + conRayMissing dag c v + conStayMissing dag c v + qs'.length * (countLiftsBridges dag + 1) ∧
      (∀ qLog ∈ r.queryLogs, misses1Q qLog v ≤ 2 * countLiftsBridges dag + 3) := by
    intro qs'; induction qs' with
    | nil => intro _ _ _ _ _ _ _; exact ⟨by simp [runDAGQueriesCT], fun _ h => by cases h⟩
    | cons q rest ih =>
      rcases q with ⟨r, x⟩; intro c v hv ⟨hr, hx, hrest⟩ hc hnd hok; unfold runDAGQueriesCT; dsimp only [List.length_cons]
      have hld0 : 0 + countLiftsBridgesLt dag (r + 1) ≤ countLiftsBridges dag := by
        have := countLiftsBridgesLt_mono dag (a := r + 1) (b := dag.length) (by omega); unfold countLiftsBridges; omega
      have hpot := (evalGate_pureContracting_potential hwf hcon C0 v hv (r + 1) c r x 0 hr (Nat.lt_succ_self r) hx hld0 hc hnd hok).2
      have hpar := evalGateCT_eq_evalGate dag C0 (r + 1) c r x 0; have hsp := evalGate_spec hwf C0 (r + 1) c r x hr (Nat.lt_succ_self r) hx hc hnd
      have hok1 := (evalGate_conCacheOK hwf hcon C0 (r + 1) c r x hr (Nat.lt_succ_self r) hx hc hnd hok).1
      have hinv := evalGateCT_invariants hwf C0 (r + 1) c r v x 0 hr (Nat.lt_succ_self r)
      have hc1 : CacheSound dag (evalGateCT dag C0 (r + 1) c r x 0).cache := by rw [hpar.2.2.1]; exact hsp.2.2.2.1
      have hnd1 : CacheNoDup (evalGateCT dag C0 (r + 1) c r x 0).cache := by rw [hpar.2.2.1]; exact hsp.2.2.2.2.2.2.1
      have hok1' : ConCacheOK dag (evalGateCT dag C0 (r + 1) c r x 0).cache := by rw [hpar.2.2.1]; exact hok1
      have h2 := ih (evalGateCT dag C0 (r + 1) c r x 0).cache v hv hrest hc1 hnd1 hok1'
      have hminM : Nat.min (countLiftsBridges dag + 1) (Dyad.ceilSub1 x + 0) ≤ countLiftsBridges dag + 1 := Nat.min_le_left _ _
      have hmul : (rest.length + 1) * (countLiftsBridges dag + 1) = rest.length * (countLiftsBridges dag + 1) + (countLiftsBridges dag + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← hpar.2.2.1] at hpot; refine ⟨by omega, ?_⟩; intro qLog hmem; cases hmem with
      | head =>
        have hr1 : conRayMissing dag c v ≤ 1 := flagMissing_le_one _ _; have hs1 : conStayMissing dag c v ≤ countLiftsLt dag (v + 1) + 1 := slotMissing_le _ _ _ _
        have hLB := countLiftsLt_le_bridgesLt dag (v + 1)
        have hBm : countLiftsBridgesLt dag (v + 1) ≤ countLiftsBridges dag := countLiftsBridgesLt_mono dag (by omega)
        have hlv := hinv.2.1; unfold misses1Q; dsimp only at hlv ⊢; omega
      | tail _ ht => exact h2.2 qLog ht
  have hall : ∀ v, v < dag.length →
      ((runDAGQueriesCT dag C0 emptyCache qs).cache v).length ≤ (countLiftsBridges dag + 2) + qs.length * (countLiftsBridges dag + 1) ∧
      ∀ qLog ∈ (runDAGQueriesCT dag C0 emptyCache qs).queryLogs,
        misses1Q qLog v ≤ 2 * countLiftsBridges dag + 3 ∧ strahler1Q qLog v ≤ natLog2 (2 * countLiftsBridges dag + 3) := by
    intro v hv; have hb := hbatch qs emptyCache v hv hq (cacheSound_empty dag) cacheNoDup_empty (conCacheOK_empty dag)
    have hr0 : conRayMissing dag emptyCache v ≤ 1 := flagMissing_le_one _ _
    have hs0 : conStayMissing dag emptyCache v ≤ countLiftsLt dag (v + 1) + 1 := slotMissing_le _ _ _ _; have hLB := countLiftsLt_le_bridgesLt dag (v + 1)
    have hBm : countLiftsBridgesLt dag (v + 1) ≤ countLiftsBridges dag := countLiftsBridgesLt_mono dag (by omega); have hc0 : (emptyCache v).length = 0 := rfl
    refine ⟨by omega, ?_⟩
    intro qLog hmem; have hm := hb.2 qLog hmem; have hprop := ((runDAGQueriesCT_width_eq_sumLeaves hwf C0 qs emptyCache v hq).2 qLog hmem).1; refine ⟨hm, ?_⟩
    by_cases hm0 : misses1Q qLog v = 0
    · have hemp := (MissTree.leaves_eq_zero_iff hprop).mp hm0; unfold strahler1Q; rw [hemp]; exact Nat.zero_le _
    · exact le_natLog2_of_pow2_le (Nat.le_trans (MissTree.two_pow_strahler_le_leaves hprop (fun he => by unfold misses1Q at hm0; rw [he] at hm0; simp [MissTree.leaves] at hm0)) hm)
  have hW1 := maxWidth_le_of_all_le _ _ _ (fun v hv => (hall v hv).1)
  have hW2 : maxWidth (runDAGQueriesCT dag C0 emptyCache qs).cache dag.length ≤ (qs.length + 1) * dag.length + 1 := by
    cases hd : dag.length with
    | zero => exact Nat.le_trans (by simp [maxWidth]) (Nat.zero_le _)
    | succ s' =>
      have hL_lt : countLiftsBridges dag ≤ s' := by
        have h00 : isLiftOrBridgeGate (dag.getD 0 .id) = 0 := by
          have hg0 := hwf 0 (by omega)
          cases hg : dag.getD 0 .id <;> rw [hg] at hg0 <;> first | rfl | omega
        have aux : ∀ n, 1 ≤ n → countLiftsBridgesLt dag n ≤ n - 1 := by
          intro n; induction n with
          | zero => intro hk; exact False.elim (by omega)
          | succ k ihk =>
            intro hk; cases k with
            | zero =>
              have hs : countLiftsBridgesLt dag (0 + 1) = 0 + isLiftOrBridgeGate (dag.getD 0 .id) := rfl; omega
            | succ k' =>
              have hi := ihk (by omega); have hg := isLiftOrBridgeGate_le_one (dag.getD (k' + 1) .id)
              have hs : countLiftsBridgesLt dag (k' + 1 + 1) = countLiftsBridgesLt dag (k' + 1) + isLiftOrBridgeGate (dag.getD (k' + 1) .id) := rfl; omega
        unfold countLiftsBridges; rw [hd]; have := aux (s' + 1) (by omega); omega
      have hmul : qs.length * (countLiftsBridges dag + 1) ≤ qs.length * (s' + 1) := Nat.mul_le_mul_left qs.length (by omega)
      have hmul2 : (qs.length + 1) * (s' + 1) = qs.length * (s' + 1) + (s' + 1) := by rw [Nat.add_mul, Nat.one_mul]
      rw [hd] at hW1; omega
  exact ⟨hall, hW1, hW2⟩

-- -----------------------------------------------------------------------------
-- 3.4 `PureConvexBFDAG` (`L = 0`, arbitrary `.bfBridge`) ⇒ `strahler1Q ≤ 1`
--     & Grand Unified Theorem 2 (`theorem_monotone_convex_or_concave_fslp_strahler_le_1`)
-- -----------------------------------------------------------------------------
def bfPhi (x : Dyad) : Nat := if Dyad.leb x Dyad.one then 0 else 1
theorem bfPhi_le_one (x : Dyad) : bfPhi x ≤ 1 := by unfold bfPhi; split <;> omega
theorem bfPhi_mono {x y : Dyad} (hxy : Dyad.Le x y) : bfPhi x ≤ bfPhi y := by
  unfold bfPhi
  cases hx : Dyad.leb x Dyad.one <;> cases hy : Dyad.leb y Dyad.one <;> simp
  exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (Dyad.leb_false_iff.mp hx) (Dyad.le_trans hxy (Dyad.leb_true_iff.mp hy))))
theorem bfPhi_congr {x y : Dyad} (hxy : Dyad.Eqv x y) : bfPhi x = bfPhi y :=
  Nat.le_antisymm (bfPhi_mono (Dyad.le_of_eqv hxy)) (bfPhi_mono (Dyad.le_of_eqv (Dyad.eqv_symm hxy)))
theorem evalGate_pureConvexBF_potential {dag : List DAGGate} (hwf : DAGWF dag) (hbf : PureConvexBFDAG dag)
    (C0 tgt : Nat) (htgt : tgt < dag.length) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad),
      v < dag.length → v < fuel → Dyad.Lt Dyad.zero x →
      CacheSound dag c → CacheNoDup c → ConCacheOK dag c →
      let r := evalGate dag C0 fuel c v x
      (r.cache tgt).length + conRayMissing dag r.cache tgt + conStayMissing dag r.cache tgt + bfPhi r.out ≤
      (c tgt).length + conRayMissing dag c tgt + conStayMissing dag c tgt + bfPhi x := by
  have hcon := pureConvexBF_is_contracting hbf; intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro c v x hv hf hx hc hnd hok; have hgate := hwf v hv; have his := hbf v hv; have hsp := evalGate_spec hwf C0 (f + 1) c v x hv hf hx hc hnd
    have hdef_v : Dyad.Le (evalGate dag C0 (f + 1) c v x).out x :=
      (Dyad.le_congr (Dyad.eqv_symm hsp.2.2.1) (Dyad.eqv_refl x)).mp (pureContracting_deflationary hwf hcon (v + 1) v hv (Nat.lt_succ_self v) x hx)
    have hbf_mono : bfPhi (evalGate dag C0 (f + 1) c v x).out ≤ bfPhi x := bfPhi_mono hdef_v
    have hself_miss : ∀ (c' : DAGCache) (pc : MergedBitPiece),
        c' tgt = c tgt → findCoveringPiece (c tgt) x = none →
        pc.Sound (evalDAG dag tgt) → pc.InDom x →
        (∀ z, Dyad.Lt (Dyad.ofNat (conTopRay dag tgt)) z → pc.InDom z → isConRayPiece (conTopRay dag tgt) (conTopShift dag tgt) pc = true) →
        (∀ k, conStay dag tgt k = true → ∀ z, Dyad.Lt (Dyad.ofNat k) z → Dyad.Le z (Dyad.ofNat (k + 1)) → pc.InDom z → coversConStayPiece k pc = true) →
        (insertAt c' tgt pc tgt).length + conRayMissing dag (insertAt c' tgt pc) tgt + conStayMissing dag (insertAt c' tgt pc) tgt + bfPhi (pc.apply x) ≤
        (c' tgt).length + conRayMissing dag c' tgt + conStayMissing dag c' tgt + bfPhi x := by
      intro c' pc hceq hnone hps hdom hray_p hstay_p; have hins_len : (insertAt c' tgt pc tgt).length = (c' tgt).length + 1 := by simp [insertAt]
      have hsub_t : ∀ q ∈ c' tgt, q ∈ insertAt c' tgt pc tgt := fun q hq => by simp [insertAt, hq]
      have hrm : conRayMissing dag (insertAt c' tgt pc) tgt ≤ conRayMissing dag c' tgt := flagMissing_mono hsub_t
      have hsm : conStayMissing dag (insertAt c' tgt pc) tgt ≤ conStayMissing dag c' tgt := slotMissing_mono _ _ hsub_t _
      have hdef_p : Dyad.Le (pc.apply x) x :=
        (Dyad.le_congr (hps x hdom) (Dyad.eqv_refl x)).mp (pureContracting_deflationary hwf hcon (tgt + 1) tgt htgt (Nat.lt_succ_self tgt) x hx)
      have hbm := bfPhi_mono hdef_p; rw [hins_len]
      by_cases hgtR : Dyad.Lt (Dyad.ofNat (conTopRay dag tgt)) x
      · have hgood := hray_p x hgtR hdom
        have hfalse : (c' tgt).any (isConRayPiece (conTopRay dag tgt) (conTopShift dag tgt)) = false := by
          cases ha : (c' tgt).any (isConRayPiece (conTopRay dag tgt) (conTopShift dag tgt)) with
          | false => rfl
          | true =>
            rcases List.any_eq_true.mp ha with ⟨q, hqm, hqp⟩; rw [hceq] at hqm
            exact False.elim (findCoveringPiece_none_iff.mp hnone q hqm (isConRayPiece_inDom hqp hgtR))
        have hdrop : conRayMissing dag (insertAt c' tgt pc) tgt + 1 = conRayMissing dag c' tgt := by
          unfold conRayMissing; simp only [insertAt, ite_true]; exact flagMissing_drop_cons _ _ _ hfalse hgood
        omega
      · have hleR : Dyad.Le x (Dyad.ofNat (conTopRay dag tgt)) := by
          cases h : Dyad.ltb (Dyad.ofNat (conTopRay dag tgt)) x with
          | false => exact Dyad.ltb_false_iff.mp h | true => exact False.elim (hgtR (Dyad.ltb_true_iff.mp h))
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          have hx1 := Dyad.leb_true_iff.mp hleb; have hst0 : conStay dag tgt 0 = true := conStay_zero hwf hcon (tgt + 1) tgt htgt (Nat.lt_succ_self tgt)
          have hgood := hstay_p 0 hst0 x hx hx1 hdom
          have hfalse : (c' tgt).any (coversConStayPiece 0) = false := by
            cases ha : (c' tgt).any (coversConStayPiece 0) with
            | false => rfl
            | true =>
              rcases List.any_eq_true.mp ha with ⟨q, hqm, hqp⟩; rw [hceq] at hqm
              exact False.elim (findCoveringPiece_none_iff.mp hnone q hqm (coversConStayPiece_inDom hqp hx hx1))
          have hdrop : conStayMissing dag (insertAt c' tgt pc) tgt + 1 ≤ conStayMissing dag c' tgt := by
            unfold conStayMissing; simp only [insertAt, ite_true]; exact slotMissing_drop_cons _ _ (c' tgt) pc 0 hst0 hfalse hgood _ (by omega)
          omega
        | false =>
          have hL0 := pureConvexBF_countLifts_zero hbf (tgt + 1) htgt
          have hout_le : Dyad.Le (pc.apply x) Dyad.one := by
            have hdrop := (conTopPair_spec hwf hcon (tgt + 1) tgt htgt (Nat.lt_succ_self tgt)).2.2 x hx hleR
            rw [hL0] at hdrop; exact (Dyad.le_congr (hps x hdom) (Dyad.eqv_refl _)).mp hdrop
          have hbf0 : bfPhi (pc.apply x) = 0 := by unfold bfPhi; rw [Dyad.leb_true_iff.mpr hout_le]; rfl
          have hbf1 : bfPhi x = 1 := by unfold bfPhi; rw [hleb]; rfl
          omega
    have hok_res := evalGate_conCacheOK hwf hcon C0 (f + 1) c v x hv hf hx hc hnd hok
    have hne_eq : ∀ (c' : DAGCache) (pc : MergedBitPiece), v ≠ tgt → insertAt c' v pc tgt = c' tgt := fun _ _ hne => by
      unfold insertAt; simp [Ne.symm hne]
    dsimp only at hsp hok_res hbf_mono ⊢; unfold evalGate at hsp hok_res hbf_mono ⊢
    cases hfind : findCoveringPiece (c v) x with
    | some pc => simp only [hfind] at hbf_mono ⊢; omega
    | none =>
      simp only [hfind] at hsp hok_res hbf_mono ⊢
      cases hg : dag.getD v .id with
      | id =>
        simp only [hg] at hsp hok_res hbf_mono ⊢
        by_cases hvt : v = tgt
        · subst hvt; exact hself_miss c MergedBitPiece.pieceId rfl hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2
        · have heq := hne_eq c MergedBitPiece.pieceId hvt; unfold conRayMissing conStayMissing; rw [heq]; omega
      | genX =>
        simp only [hg] at hsp hok_res hbf_mono ⊢
        by_cases hvt : v = tgt
        · subst hvt; exact hself_miss c (MergedBitPiece.pieceGenX x) rfl hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2
        · have heq := hne_eq c (MergedBitPiece.pieceGenX x) hvt; unfold conRayMissing conStayMissing; rw [heq]; omega
      | bfBridge u =>
        rw [hg] at hgate; simp only [hg] at hsp hok_res hbf_mono ⊢; have hu_lt : u < dag.length := by omega
        have hu_f : u < f := by omega
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [hleb, ite_true] at hsp hok_res hbf_mono ⊢
          by_cases hvt : v = tgt
          · subst hvt; exact hself_miss c MergedBitPiece.pieceBFFirewall rfl hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2
          · have heq := hne_eq c MergedBitPiece.pieceBFFirewall hvt; unfold conRayMissing conStayMissing; rw [heq]; omega
        | false =>
          simp only [hleb, Bool.false_eq_true, ite_false] at hsp hok_res hbf_mono ⊢; have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero x.subOne := by
            rw [← Dyad.ofNat_zero, Dyad.lt_subOne_iff]; exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 0)) (Dyad.eqv_refl _)).mp hx1
          have hsp1 := evalGate_spec hwf C0 f c u x.subOne hu_lt hu_f hsub_pos hc hnd; have hih1 := ih c u x.subOne hu_lt hu_f hsub_pos hc hnd hok
          have hpres1 := evalGate_preserves_gt hwf C0 f c u v x.subOne hu_lt hu_f hgate
          generalize hr1 : evalGate dag C0 f c u x.subOne = r1 at hsp1 hih1 hpres1 hsp hok_res ⊢
          by_cases hvt : v = tgt
          · subst hvt
            have hself := hself_miss r1.cache _ hpres1 hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2
            unfold conRayMissing conStayMissing at hself ⊢; rw [hpres1] at hself; exact hself
          · have heq := hne_eq r1.cache (MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))) hvt
            have hr1_pos : Dyad.Lt Dyad.zero r1.out :=
              (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos hwf (u + 1) u hu_lt (Nat.lt_succ_self u) _ hsub_pos)
            have hp2 : Dyad.Lt Dyad.zero (Dyad.addOne r1.out) :=
              Dyad.lt_trans hr1_pos (by unfold Dyad.Lt Dyad.addOne; dsimp only; exact Int.mul_lt_mul_of_pos_right (by have := Dyad.pow2_pos_int r1.out.exp; omega) (Dyad.pow2_pos_int r1.out.exp))
            have hl_eqv : Dyad.Eqv ((MergedBitPiece.liftPiece r1.piece).apply x) (Dyad.addOne r1.out) :=
              Dyad.eqv_trans (liftPiece_apply_eqv r1.piece x) (Dyad.addOne_congr (Dyad.eqv_trans (Dyad.eqv_symm (hsp1.1 _ hsp1.2.1)) (Dyad.eqv_symm hsp1.2.2.1)))
            have hbf_x1 : bfPhi x = 1 := by unfold bfPhi; rw [hleb]; rfl
            have hbf_bridge : bfPhi ((MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))).apply x) + bfPhi x.subOne ≤ bfPhi r1.out + bfPhi x := by
              cases hr1le : Dyad.leb r1.out Dyad.one with
              | true =>
                have hr1_1 := Dyad.leb_true_iff.mp hr1le
                have hadd_le2 : Dyad.Le (Dyad.addOne r1.out) Dyad.two :=
                  (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.ofNat_succ_eqv 1))).mp (Dyad.addOne_le_addOne.mpr hr1_1)
                have hgx_le1 : Dyad.Le (DyadHomeo.genX.fwd ((MergedBitPiece.liftPiece r1.piece).apply x)) Dyad.one :=
                  genX_le_of_le_add_two ((Dyad.le_congr (Dyad.eqv_symm hl_eqv) (Dyad.eqv_refl _)).mp hadd_le2)
                have hcomp := MergedBitPiece.comp_apply_eqv (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x)) x
                have hy_p : Dyad.Lt Dyad.zero ((MergedBitPiece.liftPiece r1.piece).apply x) := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hl_eqv)).mp hp2
                have hgx_eq := MergedBitPiece.pieceGenX_sound ((MergedBitPiece.liftPiece r1.piece).apply x) _ (MergedBitPiece.pieceGenX_inDom hy_p)
                have hout_le1 : Dyad.Le ((MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))).apply x) Dyad.one :=
                  (Dyad.le_congr (Dyad.eqv_symm (Dyad.eqv_trans hcomp (Dyad.eqv_symm hgx_eq))) (Dyad.eqv_refl _)).mp hgx_le1
                have hbf0 : bfPhi ((MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))).apply x) = 0 := by
                  unfold bfPhi; rw [Dyad.leb_true_iff.mpr hout_le1]; rfl
                have hle1 := bfPhi_le_one x.subOne; omega
              | false =>
                have hbf_r1 : bfPhi r1.out = 1 := by unfold bfPhi; rw [hr1le]; rfl
                have hle1 := bfPhi_le_one ((MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece) (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))).apply x)
                have hle2 := bfPhi_le_one x.subOne; omega
            unfold conRayMissing conStayMissing at hih1 ⊢; rw [heq]; omega
      | cat u w =>
        rw [hg] at hgate; simp only [hg] at hsp hok_res hbf_mono ⊢; have hu_lt : u < dag.length := by omega
        have hw_lt : w < dag.length := by omega
        have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have hsp1 := evalGate_spec hwf C0 f c u x hu_lt hu_f hx hc hnd; have hok1 := (evalGate_conCacheOK hwf hcon C0 f c u x hu_lt hu_f hx hc hnd hok).1
        have hih1 := ih c u x hu_lt hu_f hx hc hnd hok; have hpres1 := evalGate_preserves_gt hwf C0 f c u v x hu_lt hu_f hgate.1
        generalize hr1 : evalGate dag C0 f c u x = r1 at hsp1 hok1 hih1 hpres1 hsp hok_res ⊢
        have hy1_pos : Dyad.Lt Dyad.zero r1.out :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp (evalDAG_pos hwf (u + 1) u hu_lt (Nat.lt_succ_self u) x hx)
        have hsp2 := evalGate_spec hwf C0 f r1.cache w r1.out hw_lt hw_f hy1_pos hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1
        have hih2 := ih r1.cache w r1.out hw_lt hw_f hy1_pos hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1 hok1
        have hpres2 := evalGate_preserves_gt hwf C0 f r1.cache w v r1.out hw_lt hw_f hgate.2
        generalize hr2 : evalGate dag C0 f r1.cache w r1.out = r2 at hsp2 hih2 hpres2 hsp hok_res ⊢
        by_cases hvt : v = tgt
        · subst hvt
          have h12 : r2.cache v = c v := by rw [hpres2, hpres1]
          have hself := hself_miss r2.cache (MergedBitPiece.comp r1.piece r2.piece) h12 hfind hsp.1 hsp.2.1 hok_res.2.1 hok_res.2.2
          unfold conRayMissing conStayMissing at hself ⊢; rw [h12] at hself; exact hself
        · have heq := hne_eq r2.cache (MergedBitPiece.comp r1.piece r2.piece) hvt
          have hout_eqv := evalGate_cat_out_eqv hsp1.1 hsp1.2.1 hsp1.2.2.1 hsp2.1 hsp2.2.1 hsp2.2.2.1
          unfold conRayMissing conStayMissing at hih1 hih2 ⊢; rw [heq, bfPhi_congr hout_eqv]; omega
      | genx => rw [hg] at his; cases his
      | lift _ => rw [hg] at his; cases his
      | nbBridge _ => rw [hg] at his; cases his

theorem theorem_pureConvexBF_strahler_le_1 {dag : List DAGGate} (hwf : DAGWF dag) (hbf : PureConvexBFDAG dag)
    (C0 : Nat) (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs) :
    let res := runDAGQueriesCT dag C0 emptyCache qs
    let S := dag.length
    let Q := qs.length
    (∀ v, v < S →
      (res.cache v).length ≤ Q + 2 ∧
      ∀ qLog ∈ res.queryLogs, misses1Q qLog v ≤ 3 ∧ strahler1Q qLog v ≤ 1) ∧
    maxWidth res.cache S ≤ Q + 2 := by
  have hcon := pureConvexBF_is_contracting hbf; dsimp only
  have hbatch : ∀ (qs' : List (Nat × Dyad)) (c : DAGCache) (v : Nat),
      v < dag.length → QueriesValid dag.length qs' → CacheSound dag c → CacheNoDup c → ConCacheOK dag c →
      let r := runDAGQueriesCT dag C0 c qs'
      (r.cache v).length + conRayMissing dag r.cache v + conStayMissing dag r.cache v ≤
        (c v).length + conRayMissing dag c v + conStayMissing dag c v + qs'.length ∧
      (∀ qLog ∈ r.queryLogs, misses1Q qLog v ≤ 3) := by
    intro qs'; induction qs' with
    | nil => intro _ _ _ _ _ _ _; exact ⟨by simp [runDAGQueriesCT], fun _ h => by cases h⟩
    | cons q rest ih =>
      rcases q with ⟨r, x⟩; intro c v hv ⟨hr, hx, hrest⟩ hc hnd hok; unfold runDAGQueriesCT; dsimp only [List.length_cons]
      have hpot := evalGate_pureConvexBF_potential hwf hbf C0 v hv (r + 1) c r x hr (Nat.lt_succ_self r) hx hc hnd hok
      have hpar := evalGateCT_eq_evalGate dag C0 (r + 1) c r x 0; have hsp := evalGate_spec hwf C0 (r + 1) c r x hr (Nat.lt_succ_self r) hx hc hnd
      have hok1 := (evalGate_conCacheOK hwf hcon C0 (r + 1) c r x hr (Nat.lt_succ_self r) hx hc hnd hok).1
      have hinv := evalGateCT_invariants hwf C0 (r + 1) c r v x 0 hr (Nat.lt_succ_self r)
      have hc1 : CacheSound dag (evalGateCT dag C0 (r + 1) c r x 0).cache := by rw [hpar.2.2.1]; exact hsp.2.2.2.1
      have hnd1 : CacheNoDup (evalGateCT dag C0 (r + 1) c r x 0).cache := by rw [hpar.2.2.1]; exact hsp.2.2.2.2.2.2.1
      have hok1' : ConCacheOK dag (evalGateCT dag C0 (r + 1) c r x 0).cache := by rw [hpar.2.2.1]; exact hok1
      have h2 := ih (evalGateCT dag C0 (r + 1) c r x 0).cache v hv hrest hc1 hnd1 hok1'; have hbf1 := bfPhi_le_one x
      dsimp only at hpot; rw [← hpar.2.2.1] at hpot; refine ⟨by omega, ?_⟩; intro qLog hmem; cases hmem with
      | head =>
        have hr1 : conRayMissing dag c v ≤ 1 := flagMissing_le_one _ _; have hs1 : conStayMissing dag c v ≤ countLiftsLt dag (v + 1) + 1 := slotMissing_le _ _ _ _
        have hL0 := pureConvexBF_countLifts_zero hbf (v + 1) hv; have hlv := hinv.2.1; unfold misses1Q; dsimp only at hlv ⊢; omega
      | tail _ ht => exact h2.2 qLog ht
  have hall : ∀ v, v < dag.length →
      ((runDAGQueriesCT dag C0 emptyCache qs).cache v).length ≤ qs.length + 2 ∧
      ∀ qLog ∈ (runDAGQueriesCT dag C0 emptyCache qs).queryLogs, misses1Q qLog v ≤ 3 ∧ strahler1Q qLog v ≤ 1 := by
    intro v hv; have hb := hbatch qs emptyCache v hv hq (cacheSound_empty dag) cacheNoDup_empty (conCacheOK_empty dag)
    have hr0 : conRayMissing dag emptyCache v ≤ 1 := flagMissing_le_one _ _
    have hs0 : conStayMissing dag emptyCache v ≤ countLiftsLt dag (v + 1) + 1 := slotMissing_le _ _ _ _; have hL0 := pureConvexBF_countLifts_zero hbf (v + 1) hv
    have hc0 : (emptyCache v).length = 0 := rfl; refine ⟨by omega, ?_⟩
    intro qLog hmem; have hm3 := hb.2 qLog hmem; have hprop := ((runDAGQueriesCT_width_eq_sumLeaves hwf C0 qs emptyCache v hq).2 qLog hmem).1; refine ⟨hm3, ?_⟩
    by_cases hm0 : misses1Q qLog v = 0
    · have hemp := (MissTree.leaves_eq_zero_iff hprop).mp hm0; unfold strahler1Q; rw [hemp]; exact Nat.zero_le 1
    · exact le_one_of_pow2_le_three (Nat.le_trans (MissTree.two_pow_strahler_le_leaves hprop (fun he => by unfold misses1Q at hm0; rw [he] at hm0; simp [MissTree.leaves] at hm0)) hm3)
  exact ⟨hall, maxWidth_le_of_all_le _ _ _ (fun v hv => (hall v hv).1)⟩

/-- **THEOREM 2 (`theorem_monotone_convex_or_concave_fslp_strahler_le_1`)**:
    Grand Unified Monotone Polarity Conservation Theorem (100% constructive, zero trace hypotheses). -/
theorem theorem_monotone_convex_or_concave_fslp_strahler_le_1
    {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs) :
    let res := runDAGQueriesCT dag C0 emptyCache qs
    let S := dag.length
    let Q := qs.length
    (PureConcaveDAG dag →
      (∀ v, v < S → ∀ qLog ∈ res.queryLogs, misses1Q qLog v ≤ 3 ∧ strahler1Q qLog v ≤ 1) ∧
      maxWidth res.cache S ≤ Q + 2) ∧
    (PureConvexBFDAG dag →
      (∀ v, v < S → ∀ qLog ∈ res.queryLogs, misses1Q qLog v ≤ 3 ∧ strahler1Q qLog v ≤ 1) ∧
      maxWidth res.cache S ≤ Q + 2) ∧
    (PureExpandingDAG dag →
      let L := countLifts dag
      (∀ v, v < S → ∀ qLog ∈ res.queryLogs, misses1Q qLog v ≤ 2 * L + 3 ∧ strahler1Q qLog v ≤ natLog2 (2 * L + 3)) ∧
      maxWidth res.cache S ≤ (L + 2) + Q * (L + 1) ∧
      maxWidth res.cache S ≤ (Q + 1) * S + 1) ∧
    (PureContractingDAG dag →
      let L := countLiftsBridges dag
      (∀ v, v < S → ∀ qLog ∈ res.queryLogs, misses1Q qLog v ≤ 2 * L + 3 ∧ strahler1Q qLog v ≤ natLog2 (2 * L + 3)) ∧
      maxWidth res.cache S ≤ (L + 2) + Q * (L + 1) ∧
      maxWidth res.cache S ≤ (Q + 1) * S + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hconc
    rcases pureConcave_is_expanding hconc with ⟨hexp, hL0⟩; have hE := theorem_pureExpanding_linear_width hwf hexp C0 qs hq
    refine ⟨fun v hv qLog hm => ((hE.1 v hv).2 qLog hm).2.2 hL0, ?_⟩
    have hW := hE.2.1; rw [hL0] at hW; omega
  · intro hbf
    have hB := theorem_pureConvexBF_strahler_le_1 hwf hbf C0 qs hq; exact ⟨fun v hv qLog hm => (hB.1 v hv).2 qLog hm, hB.2⟩
  · intro hexp
    have hE := theorem_pureExpanding_linear_width hwf hexp C0 qs hq
    exact ⟨fun v hv qLog hm => ⟨((hE.1 v hv).2 qLog hm).1, ((hE.1 v hv).2 qLog hm).2.1⟩, hE.2.1, hE.2.2⟩
  · intro hcon
    have hC := theorem_pureContracting_linear_width hwf hcon C0 qs hq; exact ⟨fun v hv qLog hm => (hC.1 v hv).2 qLog hm, hC.2.1, hC.2.2⟩

-- =============================================================================
-- SECTION 4: THEOREM 3 — PURE-KERNEL `∅`-POSTULATE WITNESSES & GRAND CAPSTONE
-- =============================================================================

/-- Concrete `PureConcaveDAG` (`k + 1` gates, `L = 0`, `2^k` static paths via iterated squaring of `x_0`). -/
def pureConcavePowDAG (k : Nat) : List DAGGate := buildList (fun i => if i = 0 then .genx else .cat (i - 1) (i - 1)) (k + 1)

/-- Concrete `PureConvexBFDAG` (`10` gates, `L = 0`, two nested `.bfBridge` firewalls + `6` squarings). -/
def pureConvexBFBridgeDAG : List DAGGate := [.genX, .bfBridge 0, .cat 1 1, .bfBridge 2, .cat 3 3, .cat 4 4, .cat 5 5, .cat 6 6, .cat 7 7, .cat 8 8]

/-- Concrete 8-gate `PureExpandingDAG` (`L = 1` single `.lift`, ZERO `.genX`/`.bfBridge`):
    proves `.lift` alone can reach `strahler1Q = 2` while STILL obeying linear width `W_1Q = 4 ≤ 2*1 + 3 = 5`! -/
def pureExpandingLift1Strahler2DAG : List DAGGate := [.genx, .lift 0, .cat 1 1, .cat 2 2, .cat 2 0, .cat 4 2, .cat 3 0, .cat 5 6]

/-- Sprint `64B`/`66B` `CascadingSplitDAG k` (`6 * k + 7` gates, `L = 2` lifts + alternating `.genx`/`.genX`
    conjugations): achieves exact `W(Comb_k) = 2^k` and `strahler1Q(Comb_k) = k` on `Q = 1` at `5/2`! -/
def xPowGate : Nat → Nat
  | 0 => 0
  | j + 1 => 6 + 2 * j
def XPowGate : Nat → Nat
  | 0 => 1
  | j + 1 => 7 + 2 * j
def combGate (k : Nat) : Nat → Nat
  | 0 => 4
  | j + 1 => 6 + 2 * k + 3 * j + 2
def stepGate (k : Nat) : Nat := 6 + 5 * k
def iterGate (k : Nat) : Nat → Nat
  | 0 => stepGate k
  | j + 1 => stepGate k + j + 1
def cascadingSplitGate (k i : Nat) : DAGGate :=
  if i = 0 then .genx
  else if i = 1 then .genX
  else if i = 2 then .lift 1
  else if i = 3 then .cat 0 2
  else if i = 4 then .lift 3
  else if i = 5 then .cat 0 0
  else if i < 6 + 2 * k then
    let d := i - 6
    let j := d / 2
    if d % 2 = 0 then .cat (xPowGate j) (xPowGate j) else .cat (XPowGate j) (XPowGate j)
  else if i < 6 + 5 * k then
    let d := i - (6 + 2 * k)
    let j := d / 3
    let r := d % 3
    if r = 0 then .cat (XPowGate (j + 1)) (combGate k j)
    else if r = 1 then .cat (6 + 2 * k + 3 * j) (xPowGate (j + 1))
    else .cat (combGate k j) (6 + 2 * k + 3 * j + 1)
  else if i = 6 + 5 * k then
    .cat (combGate k k) 5
  else
    let j := i - (6 + 5 * k + 1)
    .cat (iterGate k j) (iterGate k j)
def cascadingSplitDAG (k : Nat) : List DAGGate := buildList (cascadingSplitGate k) (6 * k + 7)

/-- 7-level unbalanced linear comb (`29` gates) built on top of `Comb_3` (gate `20`) & `Step_3` (gate `21`):
    achieves `callTreeDepth1Q = 7` (exceeding `CascadingSplitDAG 4`'s depth `4` from Witness 4!), yet
    `twoSidedOrder1Q = 0`, `strahler1Q = 1`, and `misses1Q = 8` (linear)! -/
def linearComb7OnComb3DAG : List DAGGate := buildList (fun i => if i < 22 then cascadingSplitGate 3 i else .cat (i - 1) 21) 29
def maxStrahlerBatch (dagLen : Nat) (logs : List QueryCTLog) : Nat := (List.range dagLen).foldl (fun acc v => Nat.max acc (maxStrahler1Q v logs)) 0
def maxMissesBatch (dagLen : Nat) (logs : List QueryCTLog) : Nat :=
  (List.range dagLen).foldl (fun acc v =>
    logs.foldl (fun a2 q => Nat.max a2 (misses1Q q v)) acc) 0
def maxReentriesBatch (dagLen : Nat) (logs : List QueryCTLog) : Nat :=
  (List.range dagLen).foldl (fun acc v =>
    logs.foldl (fun a2 q => Nat.max a2 (bandTraceStats (q.missTrace v)).reentries) acc) 0

/-- Pure-kernel witness checker 1: `PureConcaveDAG` (`11` gates, `2^{10} = 1,024` static paths, `L = 0`):
    exact `strahler1Q ≤ 1`, `misses1Q ≤ 3`, `bandReentries = 0`, and tight `maxWidth = 4 = Q + 2`! -/
def checkPureConcavePow1024 : Bool :=
  let dag := pureConcavePowDAG 10
  let qs : List (Nat × Dyad) := [(10, ⟨1, 4⟩), (10, ⟨3, 3⟩)]
  let res := runDAGQueriesCT dag 4 emptyCache qs
  (dag.length == 11) && (countLifts dag == 0) &&
  (maxStrahlerBatch dag.length res.queryLogs == 1) &&
  (maxMissesBatch dag.length res.queryLogs ≤ 3) &&
  (maxReentriesBatch dag.length res.queryLogs == 0) &&
  (maxWidth res.cache dag.length == 4)

/-- Pure-kernel witness checker 2: `PureConvexBFDAG` (`10` gates, `2` nested `.bfBridge`, `L = 0`, `Q = 3`):
    tight `misses1Q = 3`, `strahler1Q = 1`, `bandReentries = 0`, and `maxWidth = 4 ≤ Q + 2 = 5`! -/
def checkPureConvexBFBridge : Bool :=
  let dag := pureConvexBFBridgeDAG
  let qs : List (Nat × Dyad) := [(9, ⟨100, 0⟩), (9, ⟨5, 1⟩), (9, ⟨1, 1⟩)]
  let res := runDAGQueriesCT dag 4 emptyCache qs
  (dag.length == 10) && (countLifts dag == 0) &&
  (maxStrahlerBatch dag.length res.queryLogs == 1) &&
  (maxMissesBatch dag.length res.queryLogs == 3) &&
  (maxReentriesBatch dag.length res.queryLogs == 0) &&
  (maxWidth res.cache dag.length == 4)

/-- Pure-kernel witness checker 3: 8-gate `PureExpandingDAG` (`L = 1` single `.lift`, `0` `.genX`/`.bfBridge`):
    gate `2` reaches `strahler1Q = 2` (`twoSidedOrder1Q = 1`) via a single `.lift`, while STILL obeying
    our exact monotone linear-width bound `misses1Q = 4 ≤ 2 * L + 3 = 5` and `maxWidth = 4 ≤ (L + 2) + Q * (L + 1) = 5`! -/
def checkPureExpandingLift1Strahler2 : Bool :=
  let dag := pureExpandingLift1Strahler2DAG
  let res := runDAGQueriesCT dag 4 emptyCache [(7, ⟨5, 3⟩)]
  match res.queryLogs with
  | [q] =>
    (dag.length == 8) && (countLifts dag == 1) &&
    (misses1Q q 2 == 4) && (strahler1Q q 2 == 2) &&
    (callTreeDepth1Q q 2 == 2) && (twoSidedOrder1Q q 2 == 1) &&
    (maxWidth res.cache dag.length == 4) &&
    (misses1Q q 2 ≤ 2 * countLifts dag + 3) &&
    (strahler1Q q 2 ≤ natLog2 (2 * countLifts dag + 3))
  | _ => false

/-- Pure-kernel witness checker 4: `CascadingSplitDAG 4` (`31` gates, `L = 2` lifts + alternating `.genx`/`.genX`):
    single query at `5/2` achieves `W(Comb_4) = 16 > 2 * 2 + 3 = 7`, `strahler1Q = 4 > natLog2 7 = 2`,
    and `twoSidedOrder1Q = 3`, proving expand↔contract alternation strictly breaks the monotone ceiling! -/
def checkCascadingSplitK4AltSeparation : Bool :=
  let dag := cascadingSplitDAG 4
  let root := iterGate 4 4
  let comb := combGate 4 4
  let res := runDAGQueriesCT dag 4 emptyCache [(root, ⟨5, 1⟩)]
  match res.queryLogs with
  | [q] =>
    (dag.length == 31) && (countLifts dag == 2) &&
    ((res.cache comb).length == 16) &&
    (misses1Q q comb == 16) && (strahler1Q q comb == 4) &&
    (callTreeDepth1Q q comb == 4) && (twoSidedOrder1Q q comb == 3) &&
    (2 * countLifts dag + 3 < misses1Q q comb) &&
    (natLog2 (2 * countLifts dag + 3) < strahler1Q q comb)
  | _ => false

/-- Pure-kernel witness checker 5: 7-level unbalanced linear comb (`29` gates) built on `Comb_3`:
    `callTreeDepth1Q = 7` (exceeding `CascadingSplitDAG 4`'s depth `4` from Witness 4!), YET
    `twoSidedOrder1Q = 0`, `strahler1Q = 1`, and `misses1Q = 8` (linear in depth, vs `16` in Witness 4)! -/
def checkLinearCombVsBalancedDoubling : Bool :=
  let dagL := linearComb7OnComb3DAG
  let resL := runDAGQueriesCT dagL 4 emptyCache [(28, ⟨5, 1⟩)]
  match resL.queryLogs with
  | [qL] =>
    (dagL.length == 29) &&
    (callTreeDepth1Q qL 20 == 7) &&
    (twoSidedOrder1Q qL 20 == 0) &&
    (strahler1Q qL 20 == 1) &&
    (misses1Q qL 20 == 8) &&
    (misses1Q qL 20 ≤ callTreeDepth1Q qL 20 + 1)
  | _ => false

theorem witness_pureConcave_pow1024_strahler_le_1 : checkPureConcavePow1024 = true := by decide +kernel
theorem witness_pureConvexBF_bridge_strahler_le_1 : checkPureConvexBFBridge = true := by decide +kernel
theorem witness_pureExpanding_lift1_linearW_vs_strahler2 : checkPureExpandingLift1Strahler2 = true := by decide +kernel
theorem witness_cascadingSplitDAG_k4_alt_separation : checkCascadingSplitK4AltSeparation = true := by decide +kernel
theorem witness_linearComb_vs_balancedDoubling : checkLinearCombVsBalancedDoubling = true := by decide +kernel

/-- **TRACK 67B3 GRAND MASTER CAPSTONE (`track67b3_dyadic_strahler_conservation_master`)**:
    Unifies all three Pillars of the machine-verified Dyadic Strahler Conservation Law:
    1. **Theorem 1 (`theorem_monotone_band_or_oneSided_affine_caps_strahler`)**:
       Exact call-tree/Strahler conservation, polynomial width `Q · (S + 1)^r` under `strahler1Q ≤ r`
       with arbitrary linear combs, One-Sided Affine Linearity (`twoSidedOrder1Q ≤ r_nl ⇒ strahler1Q ≤ r_nl + 1`),
       and Bounded Band Re-Entry (`distinct ≤ B, reentries ≤ r_re, runLen ≤ c ⇒ W_online ≤ Q · c · (B + r_re)`);
    2. **Theorem 2 (`theorem_monotone_convex_or_concave_fslp_strahler_le_1`)**:
       Complete 4-fragment monotone polarity law:
       - `PureConcaveDAG` (`L = 0`) & `PureConvexBFDAG` (`L = 0`, arbitrary `.bfBridge`) ⇒ `strahler1Q ≤ 1`, `W_1Q ≤ 3`, `W_online ≤ Q + 2`;
       - `PureExpandingDAG` & `PureContractingDAG` (arbitrary `.lift`/`.bfBridge`) ⇒ `W_1Q ≤ 2L + 3`, `W_online ≤ (L + 2) + Q(L + 1) ≤ (Q + 1)S + 1`;
    3. **Theorem 3 (Five `∅`-Postulate `by decide +kernel` Witnesses)**:
       Tight `L = 0` witnesses, `L = 1` `.lift` `strahler1Q = 2` linear-width witness,
       `CascadingSplitDAG 4` expand↔contract separation (`W = 16 > 7`, `strahler1Q = 4 > 2`),
       and `callTreeDepth1Q = 7` linear comb vs `strahler1Q = 4` balanced doubling contrast! -/
theorem track67b3_dyadic_strahler_conservation_master :
    -- (1) Theorem 1: General Call-Tree, One-Sided Affine, & Bounded Band Re-Entry Conservation
    (∀ (dag : List DAGGate), DAGWF dag → ∀ (C0 : Nat) (qs : List (Nat × Dyad)), QueriesValid dag.length qs →
      let res := runDAGQueriesCT dag C0 emptyCache qs
      let S := dag.length
      let Q := qs.length
      res.cache = (runDAGQueries dag C0 emptyCache qs).cache ∧
      OutputsSound dag qs res.outputs ∧
      (∀ r : Nat,
        (∀ v, v < S → ∀ qLog ∈ res.queryLogs, strahler1Q qLog v ≤ r) →
        maxWidth res.cache S ≤ Q * (S + 1) ^ r ∧ res.totalMisses ≤ S * (Q * (S + 1) ^ r)) ∧
      (∀ r_nl : Nat,
        (∀ v, v < S → ∀ qLog ∈ res.queryLogs, twoSidedOrder1Q qLog v ≤ r_nl) →
        (∀ v, v < S → ∀ qLog ∈ res.queryLogs, strahler1Q qLog v ≤ r_nl + 1) ∧
        maxWidth res.cache S ≤ Q * (S + 1) ^ (r_nl + 1)) ∧
      (∀ B r_re c : Nat,
        (∀ v, v < S → ∀ qLog ∈ res.queryLogs,
          let st := bandTraceStats (qLog.missTrace v)
          st.distinct ≤ B ∧ st.reentries ≤ r_re ∧ st.maxRunLen ≤ c) →
        (∀ v, v < S → ∀ qLog ∈ res.queryLogs,
          misses1Q qLog v ≤ c * (B + r_re) ∧ strahler1Q qLog v ≤ natLog2 (c * (B + r_re))) ∧
        maxWidth res.cache S ≤ Q * (c * (B + r_re)))) ∧
    -- (2) Theorem 2: All 4 Monotone Polarity Fragments (`0`-Alternation ⇒ `strahler1Q ≤ 1` or Linear Width)
    (∀ (dag : List DAGGate), DAGWF dag → ∀ (C0 : Nat) (qs : List (Nat × Dyad)), QueriesValid dag.length qs →
      let res := runDAGQueriesCT dag C0 emptyCache qs
      let S := dag.length
      let Q := qs.length
      (PureConcaveDAG dag →
        (∀ v, v < S → ∀ qLog ∈ res.queryLogs, misses1Q qLog v ≤ 3 ∧ strahler1Q qLog v ≤ 1) ∧
        maxWidth res.cache S ≤ Q + 2) ∧
      (PureConvexBFDAG dag →
        (∀ v, v < S → ∀ qLog ∈ res.queryLogs, misses1Q qLog v ≤ 3 ∧ strahler1Q qLog v ≤ 1) ∧
        maxWidth res.cache S ≤ Q + 2) ∧
      (PureExpandingDAG dag →
        let L := countLifts dag
        (∀ v, v < S → ∀ qLog ∈ res.queryLogs, misses1Q qLog v ≤ 2 * L + 3 ∧ strahler1Q qLog v ≤ natLog2 (2 * L + 3)) ∧
        maxWidth res.cache S ≤ (L + 2) + Q * (L + 1) ∧ maxWidth res.cache S ≤ (Q + 1) * S + 1) ∧
      (PureContractingDAG dag →
        let L := countLiftsBridges dag
        (∀ v, v < S → ∀ qLog ∈ res.queryLogs, misses1Q qLog v ≤ 2 * L + 3 ∧ strahler1Q qLog v ≤ natLog2 (2 * L + 3)) ∧
        maxWidth res.cache S ≤ (L + 2) + Q * (L + 1) ∧ maxWidth res.cache S ≤ (Q + 1) * S + 1)) ∧
    -- (3) Theorem 3: Five Pure-Kernel `∅`-Postulate Witnesses
    (checkPureConcavePow1024 = true ∧
     checkPureConvexBFBridge = true ∧
     checkPureExpandingLift1Strahler2 = true ∧
     checkCascadingSplitK4AltSeparation = true ∧
     checkLinearCombVsBalancedDoubling = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro dag hwf C0 qs hq
    have h1 := theorem_monotone_band_or_oneSided_affine_caps_strahler hwf C0 qs hq; exact ⟨h1.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
  · intro dag hwf C0 qs hq
    exact theorem_monotone_convex_or_concave_fslp_strahler_le_1 hwf C0 qs hq
  · exact ⟨witness_pureConcave_pow1024_strahler_le_1,
           witness_pureConvexBF_bridge_strahler_le_1,
           witness_pureExpanding_lift1_linearW_vs_strahler2,
           witness_cascadingSplitDAG_k4_alt_separation,
           witness_linearComb_vs_balancedDoubling⟩

end S8S10.DyadicStrahlerConservation
