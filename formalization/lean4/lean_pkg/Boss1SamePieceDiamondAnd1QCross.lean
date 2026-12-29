/-!
# Sprint 66 — Track 66B (`s8s10-cdd101`):
# Boss-1 Unshielded `SamePieceMerged` Diamond Collapse,
# Per-Query `activeCrossDepth1Q` Exponential Separation from Cumulative `activeCrossDepth`,
# 5-Tier Hierarchy & Direct `65C` Degree-5 / `W · log W` Conjecture A Near-Linear Bridge

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens across code and comments
- 100% constructive and choice-free across every declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all pure-kernel `by decide +kernel` witnesses + observational parity theorems
   depend on zero foundational postulates).
-/

namespace S8S10.Boss1SamePieceDiamondAnd1QCross

-- =============================================================================
-- SECTION 0: Constructive Signed Dyadic Rationals `Dyad`, `DyadHomeo`,
--            `MergedBitPiece`, Executable `CompDAG` Engine, & Branch-Indexed
--            Active-Crossing Primitives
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

def Eqv (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)

def Le (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)

def Lt (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)

def eqb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int))

def leb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int))

def ltb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int))

theorem eqb_true_iff {a b : Dyad} : eqb a b = true ↔ Eqv a b := by
  unfold eqb Eqv; exact decide_eq_true_iff

theorem eqb_false_iff {a b : Dyad} : eqb a b = false ↔ ¬ Eqv a b := by
  unfold eqb Eqv; exact decide_eq_false_iff_not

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

theorem eqv_refl (a : Dyad) : Eqv a a := rfl
theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  simp only [Eqv] at h1 h2 ⊢
  apply int_mul_cancel_right_pos (pow2_pos_int b.exp)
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
  simp only [Le] at h1 h2 ⊢
  apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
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
  unfold Le at h1; simp only [Lt] at h2 ⊢
  apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_lt_mul_of_pos_right h2 (pow2_pos_int a.exp)
  have e1 : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  have e2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
  have e3 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  omega

theorem lt_of_lt_of_le {a b c : Dyad} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  simp only [Lt] at h1 ⊢; unfold Le at h2
  apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_lt_mul_of_pos_right h1 (pow2_pos_int c.exp)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  have e1 : a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  have e2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
  have e3 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  omega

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
    rw [Int.pow_add, Int.add_mul, Int.add_mul]
    have hsplit : b.exp = (b.exp - a.exp) + a.exp := by omega
    have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by
      rw [← Int.pow_add, ← hsplit]
    congr 1
    · calc
        a.num * (2 ^ (b.exp - a.exp) : Int) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int))
            = a.num * ((2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int)) * (2 ^ b.exp : Int) := by
              simp only [Int.mul_assoc]
        _ = a.num * (2 ^ b.exp : Int) * (2 ^ b.exp : Int) := by rw [hpow]
    · rw [Int.mul_assoc]
  · simp only [h, ite_false]
    rw [Int.pow_add, Int.add_mul, Int.add_mul]
    have hsplit : a.exp = (a.exp - b.exp) + b.exp := by omega
    have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by
      rw [← Int.pow_add, ← hsplit]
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
    rw [Int.pow_add, Int.sub_mul, Int.sub_mul]
    have hsplit : b.exp = (b.exp - a.exp) + a.exp := by omega
    have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by
      rw [← Int.pow_add, ← hsplit]
    congr 1
    · calc
        a.num * (2 ^ (b.exp - a.exp) : Int) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int))
            = a.num * ((2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int)) * (2 ^ b.exp : Int) := by
              simp only [Int.mul_assoc]
        _ = a.num * (2 ^ b.exp : Int) * (2 ^ b.exp : Int) := by rw [hpow]
    · rw [Int.mul_assoc]
  · simp only [h, ite_false]
    rw [Int.pow_add, Int.sub_mul, Int.sub_mul]
    have hsplit : a.exp = (a.exp - b.exp) + b.exp := by omega
    have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by
      rw [← Int.pow_add, ← hsplit]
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

theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  simp only [Eqv, add] at ha hb ⊢
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have t1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm (2 ^ b1.exp : Int)]
      _ = (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by rw [ha]
      _ = a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ b1.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
  have t2 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
      _ = (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by rw [hb]
      _ = b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int), Int.mul_left_comm (2 ^ b1.exp : Int),
                Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
  rw [t1, t2]

theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (sub a1 b1) (sub a2 b2) := by
  simp only [Eqv, sub] at ha hb ⊢
  rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul]
  have t1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm (2 ^ b1.exp : Int)]
      _ = (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by rw [ha]
      _ = a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ b1.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
  have t2 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
    calc
      b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int))
          = (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), Int.mul_left_comm (2 ^ a1.exp : Int)]
      _ = (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by rw [hb]
      _ = b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
            simp only [Int.mul_assoc]; congr 1
            rw [Int.mul_comm (2 ^ a1.exp : Int) (2 ^ a2.exp : Int), Int.mul_left_comm (2 ^ b1.exp : Int),
                Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
  rw [t1, t2]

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

theorem sub_add_cancel_right (a b c : Dyad) : Eqv (sub (add a c) (add b c)) (sub a b) := by
  have h1 := add_sub_cancel (add a c) (add b c)
  have h2 : Eqv (add (sub a b) (add b c)) (add a c) :=
    eqv_trans (eqv_symm (add_assoc (sub a b) b c)) (add_congr (add_sub_cancel a b) (eqv_refl c))
  have h3 := sub_congr (eqv_trans h1 (eqv_symm h2)) (eqv_refl (add b c))
  exact eqv_trans (eqv_symm (sub_add_cancel _ (add b c))) (eqv_trans h3 (sub_add_cancel (sub a b) (add b c)))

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

theorem dbl_half (a : Dyad) : Eqv (dbl (half a)) a := by
  unfold Eqv dbl half; dsimp only; rw [Int.pow_succ, Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm 2]

theorem addOne_subOne (a : Dyad) : Eqv (addOne (subOne a)) a := by
  unfold Eqv addOne subOne; dsimp only; congr 1; omega

theorem subOne_addOne (a : Dyad) : Eqv (subOne (addOne a)) a := by
  unfold Eqv subOne addOne; dsimp only; congr 1; omega

theorem scale2_zero (a : Dyad) : Eqv (scale2 a 0) a := by unfold scale2 Eqv; dsimp only; simp
theorem scale2_one (a : Dyad) : Eqv (scale2 a 1) (dbl a) := by
  unfold scale2 dbl Eqv; dsimp only
  have h21 : (2 ^ 1 : Int) = 2 := rfl
  rw [h21, Int.mul_comm a.num 2]
theorem scale2_neg_one (a : Dyad) : Eqv (scale2 a (-1)) (half a) := by
  change Eqv ⟨a.num, a.exp + 0 + 1⟩ ⟨a.num, a.exp + 1⟩; rfl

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
    unfold scale2 Lt; dsimp only
    have hp := pow2_pos_int k
    have e1 : a.num * (2 ^ k : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ k : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int), ← Int.mul_assoc]
    have e2 : b.num * (2 ^ k : Int) * (2 ^ a.exp : Int) = b.num * (2 ^ a.exp : Int) * (2 ^ k : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int), ← Int.mul_assoc]
    rw [e1, e2]
    exact ⟨int_mul_lt_cancel_right_pos hp, fun h => Int.mul_lt_mul_of_pos_right h hp⟩
  | negSucc k =>
    unfold scale2 Lt; dsimp only
    have hp := pow2_pos_int (k + 1)
    have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; rfl
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; rfl
    rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc]
    exact ⟨int_mul_lt_cancel_right_pos hp, fun h => Int.mul_lt_mul_of_pos_right h hp⟩

theorem scale2_le_iff (s : Int) {a b : Dyad} : Le (scale2 a s) (scale2 b s) ↔ Le a b := by
  cases s with
  | ofNat k =>
    unfold scale2 Le; dsimp only
    have hp := pow2_pos_int k
    have e1 : a.num * (2 ^ k : Int) * (2 ^ b.exp : Int) = a.num * (2 ^ b.exp : Int) * (2 ^ k : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int), ← Int.mul_assoc]
    have e2 : b.num * (2 ^ k : Int) * (2 ^ a.exp : Int) = b.num * (2 ^ a.exp : Int) * (2 ^ k : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int), ← Int.mul_assoc]
    rw [e1, e2]
    exact ⟨int_mul_le_cancel_right_pos hp, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩
  | negSucc k =>
    unfold scale2 Le; dsimp only
    have hp := pow2_pos_int (k + 1)
    have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; rfl
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; rfl
    rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc]
    exact ⟨int_mul_le_cancel_right_pos hp, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩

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
    have h2 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; rfl
    have h3 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; rfl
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
    have h2 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; rfl
    have h3 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; rfl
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
      unfold scale2 Eqv; dsimp only
      have hp1 : (2 ^ j : Int) = (2 ^ (j - (r' + 1)) : Int) * (2 ^ (r' + 1) : Int) := by
        rw [← Int.pow_add]; congr 1; omega
      have hp2 : (2 ^ (a.exp + r' + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (r' + 1) : Int) := by
        rw [← Int.pow_add]; rfl
      rw [hp1, hp2]; simp only [Int.mul_assoc]; congr 1; congr 1; exact Int.mul_comm _ _
  · cases r with
    | zero => exact False.elim (by omega)
    | succ r' =>
      have hdiff : (j : Int) - ((r' + 1 : Nat) : Int) = Int.negSucc (r' - j) := by
        change (j : Int) - ((r' + 1 : Nat) : Int) = -((r' - j + 1 : Nat) : Int); omega
      rw [hdiff]
      change Eqv (scale2 (scale2 a (Int.ofNat j)) (Int.negSucc r')) (scale2 a (Int.negSucc (r' - j)))
      unfold scale2 Eqv; dsimp only
      have hp : (2 ^ (a.exp + r' + 1) : Int) = (2 ^ (a.exp + (r' - j) + 1) : Int) * (2 ^ j : Int) := by
        rw [← Int.pow_add]; congr 1; omega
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
  rw [hz] at h
  exact eqv_trans h (scale2_zero a)

theorem scale2_lt_of_lt_slope {a : Dyad} (ha : Lt zero a) {s1 s2 : Int} (hs : s1 < s2) :
    Lt (scale2 a s1) (scale2 a s2) := by
  have hpos : (0 : Int) < a.num := by unfold Lt zero at ha; dsimp only at ha; omega
  have h1 : Eqv (scale2 (scale2 a s1) (-s1)) a := scale2_scale2_neg a s1
  have h2 : Eqv (scale2 (scale2 a s2) (-s1)) (scale2 a (s2 - s1)) := by
    have he : s2 + -s1 = s2 - s1 := by omega
    rw [← he]; exact scale2_scale2 a s2 (-s1)
  rw [← scale2_lt_iff (-s1)]
  apply (lt_congr (eqv_symm h1) (eqv_symm h2)).mp
  have hdiff : ∃ k : Nat, s2 - s1 = Int.ofNat (k + 1) :=
    ⟨(s2 - s1 - 1).toNat, by change s2 - s1 = (((s2 - s1 - 1).toNat + 1 : Nat) : Int); omega⟩
  rcases hdiff with ⟨k, hk⟩
  rw [hk]; unfold scale2 Lt; dsimp only
  have h2k : (1 : Int) < (2 ^ (k + 1) : Int) := by
    rw [Int.pow_succ]; have := pow2_pos_int k; omega
  have hmul := Int.mul_lt_mul_of_pos_left h2k hpos
  rw [Int.mul_one] at hmul
  exact Int.mul_lt_mul_of_pos_right hmul (pow2_pos_int a.exp)

theorem scale2_slope_lt_zero {a b : Dyad} (ha : Lt zero a) (hab : Lt b a) {s : Int}
    (h : Eqv (scale2 a s) b) : s < 0 := by
  by_cases hs : s < 0
  · exact hs
  · have hge : (0 : Int) ≤ s := by omega
    by_cases h0 : s = 0
    · subst h0
      have heq : Eqv a b := eqv_trans (eqv_symm (scale2_zero a)) h
      exact False.elim (lt_irrefl ((lt_congr heq (eqv_refl a)).mpr hab))
    · have hgt : (0 : Int) < s := by omega
      have hlt := scale2_lt_of_lt_slope ha hgt
      have hlt' : Lt a b := (lt_congr (scale2_zero a) h).mp hlt
      exact False.elim (lt_irrefl (lt_trans hab hlt'))

theorem scale2_slope_gt_zero {a b : Dyad} (ha : Lt zero a) (hab : Lt a b) {s : Int}
    (h : Eqv (scale2 a s) b) : 0 < s := by
  by_cases hs : 0 < s
  · exact hs
  · by_cases h0 : s = 0
    · subst h0
      have heq : Eqv a b := eqv_trans (eqv_symm (scale2_zero a)) h
      exact False.elim (lt_irrefl ((lt_congr heq (eqv_refl _)).mp hab))
    · have hlt_s : s < 0 := by omega
      have hlt := scale2_lt_of_lt_slope ha hlt_s
      have hlt' : Lt b a := (lt_congr h (scale2_zero a)).mp hlt
      exact False.elim (lt_irrefl (lt_trans hab hlt'))

end Dyad

-- =============================================================================
-- Dyadic Thompson-`F` Homeomorphisms, `MergedBitPiece`, & Executable `CompDAG`
-- =============================================================================

structure DyadHomeo where
  fwd : Dyad → Dyad
  congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)

def HomeoEqv (u v : DyadHomeo) : Prop := ∀ x : Dyad, Dyad.Eqv (u.fwd x) (v.fwd x)

theorem homeoEqv_refl (u : DyadHomeo) : HomeoEqv u u := fun x => Dyad.eqv_refl (u.fwd x)
theorem homeoEqv_symm {u v : DyadHomeo} (h : HomeoEqv u v) : HomeoEqv v u := fun x => Dyad.eqv_symm (h x)
theorem homeoEqv_trans {u v w : DyadHomeo} (h1 : HomeoEqv u v) (h2 : HomeoEqv v w) : HomeoEqv u w :=
  fun x => Dyad.eqv_trans (h1 x) (h2 x)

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

theorem iter_comp_add (h : DyadHomeo) (a b : Nat) :
    HomeoEqv (comp (iter h a) (iter h b)) (iter h (a + b)) := by
  induction b with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    intro x
    have h1 := h.congr (ih x)
    have hadd : a + (m + 1) = (a + m) + 1 := by omega
    rw [hadd]; exact h1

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
  unfold betaFreeBridge comp; dsimp only
  have h1 := lift_of_le_one w hx
  have hx2 : Dyad.Le x Dyad.two := Dyad.le_trans hx (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  exact Dyad.eqv_trans (genX.congr h1) (genX_of_le_two hx2)

theorem genx_genX_id (x : Dyad) : Dyad.Eqv (genx.fwd (genX.fwd x)) x := by
  cases h2 : Dyad.leb x Dyad.two with
  | true =>
    have hx2 := Dyad.leb_true_iff.mp h2
    have hX := genX_of_le_two hx2
    have hhalf1 : Dyad.Le (Dyad.half x) Dyad.one := by
      unfold Dyad.Le Dyad.two at hx2; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hx2 ⊢
      rw [Int.pow_succ]; omega
    exact Dyad.eqv_trans (genx.congr hX) (Dyad.eqv_trans (genx_of_le_one hhalf1) (Dyad.dbl_half x))
  | false =>
    have hx2 := Dyad.leb_false_iff.mp h2
    have hX := genX_of_gt_two hx2
    have hsub1 : Dyad.Lt Dyad.one (Dyad.subOne x) := by
      unfold Dyad.Lt Dyad.two at hx2; unfold Dyad.Lt Dyad.subOne Dyad.one; dsimp only at hx2 ⊢; omega
    exact Dyad.eqv_trans (genx.congr hX) (Dyad.eqv_trans (genx_of_gt_one hsub1) (Dyad.addOne_subOne x))

end DyadHomeo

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

theorem inDom_between (pc : MergedBitPiece) {a b c : Dyad}
    (ha : pc.InDom a) (hc : pc.InDom c) (hab : Dyad.Le a b) (hbc : Dyad.Le b c) :
    pc.InDom b := by
  refine ⟨Dyad.lt_of_lt_of_le ha.1 hab, ?_⟩
  cases hhi : pc.hi with
  | none => trivial
  | some u =>
    have hcu : Dyad.Le c u := by have h := hc.2; rw [hhi] at h; exact h
    exact Dyad.le_trans hbc hcu

def apply (pc : MergedBitPiece) (x : Dyad) : Dyad :=
  Dyad.addAlign (Dyad.scale2Align x pc.slope) pc.offset

theorem apply_eqv_std (pc : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv (pc.apply x) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) :=
  Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 x pc.slope) (Dyad.eqv_refl _))

theorem apply_congr (pc : MergedBitPiece) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (pc.apply x) (pc.apply y) :=
  Dyad.eqv_trans (pc.apply_eqv_std x)
    (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_congr pc.slope h) (Dyad.eqv_refl _)) (Dyad.eqv_symm (pc.apply_eqv_std y)))

theorem apply_sub_eqv (pc : MergedBitPiece) (x y : Dyad) :
    Dyad.Eqv (Dyad.sub (pc.apply y) (pc.apply x)) (Dyad.scale2 (Dyad.sub y x) pc.slope) := by
  have h1 := Dyad.sub_congr (pc.apply_eqv_std y) (pc.apply_eqv_std x)
  have h2 := Dyad.sub_add_cancel_right (Dyad.scale2 y pc.slope) (Dyad.scale2 x pc.slope) pc.offset
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_symm (Dyad.scale2_sub_dyad y x pc.slope)))

def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop :=
  ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)

def pullbackPt (pc : MergedBitPiece) (y : Dyad) : Dyad :=
  Dyad.scale2Align (Dyad.subAlign y pc.offset) (-pc.slope)

theorem pullbackPt_eqv (pc : MergedBitPiece) (y : Dyad) :
    Dyad.Eqv (pc.pullbackPt y) (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) :=
  Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_congr _ (Dyad.subAlign_eqv_sub _ _))

theorem lt_apply_iff_pullback_lt (pc : MergedBitPiece) (y x : Dyad) :
    Dyad.Lt y (pc.apply x) ↔ Dyad.Lt (pc.pullbackPt y) x := by
  have h1 : Dyad.Lt y (pc.apply x) ↔ Dyad.Lt y (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) :=
    Dyad.lt_congr (Dyad.eqv_refl y) (pc.apply_eqv_std x)
  rw [h1, Dyad.add_lt_iff_lt_sub]
  have h2 : Dyad.Lt (Dyad.sub y pc.offset) (Dyad.scale2 x pc.slope) ↔
            Dyad.Lt (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) (Dyad.scale2 (Dyad.scale2 x pc.slope) (-pc.slope)) :=
    (Dyad.scale2_lt_iff (-pc.slope)).symm
  rw [h2]
  exact Dyad.lt_congr (Dyad.eqv_symm (pc.pullbackPt_eqv y)) (Dyad.scale2_scale2_neg x pc.slope)

theorem apply_le_iff_le_pullback (pc : MergedBitPiece) (x y : Dyad) :
    Dyad.Le (pc.apply x) y ↔ Dyad.Le x (pc.pullbackPt y) := by
  have h1 : Dyad.Le (pc.apply x) y ↔ Dyad.Le (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) y :=
    Dyad.le_congr (pc.apply_eqv_std x) (Dyad.eqv_refl y)
  rw [h1, Dyad.add_le_iff_le_sub]
  have h2 : Dyad.Le (Dyad.scale2 x pc.slope) (Dyad.sub y pc.offset) ↔
            Dyad.Le (Dyad.scale2 (Dyad.scale2 x pc.slope) (-pc.slope)) (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) :=
    (Dyad.scale2_le_iff (-pc.slope)).symm
  rw [h2]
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
  unfold comp InDom; dsimp only
  rw [Dyad.lt_maxD_iff, ← lt_apply_iff_pullback_lt]
  cases h1 : p1.hi <;> cases h2 : p2.hi
  · exact ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨⟨a, trivial⟩, b, trivial⟩, fun ⟨⟨a, _⟩, b, _⟩ => ⟨⟨a, b⟩, trivial⟩⟩
  · simp only [apply_le_iff_le_pullback, and_true]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  · simp only [and_true]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  · simp only [Dyad.le_minD_iff, apply_le_iff_le_pullback]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

theorem comp_apply_eqv (p1 p2 : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv ((comp p1 p2).apply x) (p2.apply (p1.apply x)) := by
  have hL := (comp p1 p2).apply_eqv_std x
  have hR1 := p2.apply_eqv_std (p1.apply x)
  have hR2 := Dyad.add_congr (Dyad.scale2_congr p2.slope (p1.apply_eqv_std x)) (Dyad.eqv_refl p2.offset)
  have hR3 := Dyad.add_congr (Dyad.scale2_add_dyad (Dyad.scale2 x p1.slope) p1.offset p2.slope) (Dyad.eqv_refl p2.offset)
  have hR4 := Dyad.add_assoc (Dyad.scale2 (Dyad.scale2 x p1.slope) p2.slope) (Dyad.scale2 p1.offset p2.slope) p2.offset
  have hR5 := Dyad.add_congr (Dyad.scale2_scale2 x p1.slope p2.slope) (Dyad.eqv_refl (Dyad.add (Dyad.scale2 p1.offset p2.slope) p2.offset))
  have hoff : Dyad.Eqv (comp p1 p2).offset (Dyad.add (Dyad.scale2 p1.offset p2.slope) p2.offset) :=
    Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.eqv_refl _))
  have hL' := Dyad.eqv_trans hL (Dyad.add_congr (Dyad.eqv_refl _) hoff)
  have hR' := Dyad.eqv_trans hR1 (Dyad.eqv_trans hR2 (Dyad.eqv_trans hR3 (Dyad.eqv_trans hR4 hR5)))
  exact Dyad.eqv_trans hL' (Dyad.eqv_symm hR')

theorem comp_sound {p1 p2 : MergedBitPiece} {u v : DyadHomeo}
    (hs1 : p1.Sound u) (hs2 : p2.Sound v) : (comp p1 p2).Sound (DyadHomeo.comp u v) := by
  intro x hx
  rcases (comp_inDom_iff p1 p2 x).mp hx with ⟨hx1, hx2⟩
  exact Dyad.eqv_trans (v.congr (hs1 x hx1)) (Dyad.eqv_trans (hs2 (p1.apply x) hx2) (Dyad.eqv_symm (comp_apply_eqv p1 p2 x)))

def liftPiece (pu : MergedBitPiece) : MergedBitPiece where
  lo := Dyad.maxD Dyad.one (Dyad.addOne pu.lo)
  hi := pu.hi.map Dyad.addOne
  slope := pu.slope
  offset := Dyad.addAlign (Dyad.subAlign Dyad.one (Dyad.scale2Align Dyad.one pu.slope)) pu.offset

theorem liftPiece_inDom_iff (pu : MergedBitPiece) (x : Dyad) :
    (liftPiece pu).InDom x ↔ Dyad.Lt Dyad.one x ∧ pu.InDom (Dyad.subOne x) := by
  unfold liftPiece InDom; dsimp only
  rw [Dyad.lt_maxD_iff]
  have hlo : Dyad.Lt (Dyad.addOne pu.lo) x ↔ Dyad.Lt pu.lo (Dyad.subOne x) := by
    have h1 := Dyad.lt_congr (Dyad.addOne_eqv_add_one pu.lo) (Dyad.eqv_refl x)
    have h2 := Dyad.lt_congr (Dyad.eqv_refl pu.lo) (Dyad.subOne_eqv_sub_one x)
    rw [h1, h2]; unfold Dyad.Lt Dyad.add Dyad.sub Dyad.one; dsimp only
    simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]
    rw [Int.add_mul, Int.sub_mul, Int.mul_comm (2 ^ pu.lo.exp : Int) (2 ^ x.exp : Int)]
    exact ⟨fun h => by omega, fun h => by omega⟩
  rw [hlo]
  cases hhi : pu.hi with
  | none => exact ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨a, b, trivial⟩, fun ⟨a, b, _⟩ => ⟨⟨a, b⟩, trivial⟩⟩
  | some u =>
    simp only [Option.map_some]
    have hhi_iff : Dyad.Le x (Dyad.addOne u) ↔ Dyad.Le (Dyad.subOne x) u := by
      have h1 := Dyad.le_congr (Dyad.eqv_refl x) (Dyad.addOne_eqv_add_one u)
      have h2 := Dyad.le_congr (Dyad.subOne_eqv_sub_one x) (Dyad.eqv_refl u)
      rw [h1, h2]; unfold Dyad.Le Dyad.add Dyad.sub Dyad.one; dsimp only
      simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]
      rw [Int.add_mul, Int.sub_mul, Int.mul_comm (2 ^ u.exp : Int) (2 ^ x.exp : Int)]
      exact ⟨fun h => by omega, fun h => by omega⟩
    rw [hhi_iff]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem liftPiece_sound {pu : MergedBitPiece} {u : DyadHomeo}
    (hs : pu.Sound u) : (liftPiece pu).Sound (DyadHomeo.lift u) := by
  intro x hx
  rcases (liftPiece_inDom_iff pu x).mp hx with ⟨hx1, hsub⟩
  have h1 := DyadHomeo.lift_of_gt_one u hx1
  have h2 := Dyad.addOne_congr (hs (Dyad.subOne x) hsub)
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
  intro x _; refine Dyad.eqv_symm (Dyad.eqv_trans (pieceId.apply_eqv_std x) ?_)
  exact Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x)

theorem pieceGenxLow_sound : pieceGenxLow.Sound DyadHomeo.genx := by
  intro x hx
  exact Dyad.eqv_trans (DyadHomeo.genx_of_le_one hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_one x))))

theorem pieceGenxHigh_sound : pieceGenxHigh.Sound DyadHomeo.genx := by
  intro x hx
  have h1 := DyadHomeo.genx_of_gt_one hx.1
  have h2 := Dyad.eqv_trans (pieceGenxHigh.apply_eqv_std x)
    (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl Dyad.one))
  exact Dyad.eqv_trans (Dyad.eqv_trans h1 (Dyad.addOne_eqv_add_one x)) (Dyad.eqv_symm h2)

theorem pieceGenXLow_sound : pieceGenXLow.Sound DyadHomeo.genX := by
  intro x hx
  exact Dyad.eqv_trans (DyadHomeo.genX_of_le_two hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))))

theorem pieceGenXHigh_sound : pieceGenXHigh.Sound DyadHomeo.genX := by
  intro x hx
  have h1 := DyadHomeo.genX_of_gt_two hx.1
  have h2 := Dyad.eqv_trans (pieceGenXHigh.apply_eqv_std x)
    (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl Dyad.negOne))
  have h3 : Dyad.Eqv (Dyad.subOne x) (Dyad.add x Dyad.negOne) := by
    unfold Dyad.Eqv Dyad.subOne Dyad.add Dyad.negOne; dsimp only; simp
    have hsub : x.num - (2 ^ x.exp : Int) = x.num + -(2 ^ x.exp : Int) := by omega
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
    simp only [Bool.false_eq_true, ite_false, Dyad.Lt, Dyad.zero, Dyad.two, Dyad.subOne] at h2 ⊢
    have := Dyad.pow2_pos_int x.exp; omega
  · simp only [ite_true, Dyad.Lt, Dyad.zero, Dyad.half] at hx ⊢; omega

theorem lift_pos {u : DyadHomeo} (hu : ∀ y, Dyad.Lt Dyad.zero y → Dyad.Lt Dyad.zero (u.fwd y))
    {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero ((DyadHomeo.lift u).fwd x) := by
  unfold DyadHomeo.lift; dsimp only
  cases h : Dyad.leb x Dyad.one
  · have h1 := Dyad.leb_false_iff.mp h
    have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
      simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at h1 ⊢; omega
    have hu_pos := hu (Dyad.subOne x) hsub_pos
    simp only [Bool.false_eq_true, ite_false, Dyad.Lt, Dyad.zero, Dyad.addOne] at hu_pos ⊢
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
      have hgate := hwf v hv
      unfold evalDAGAux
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
    intro v hv hf x hx
    have hgate := hwf v hv
    unfold evalDAGAux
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
    unfold maxWidth
    exact Nat.max_le.mpr ⟨maxWidth_le_of_all_le c B n (fun v hv => h v (by omega)), h n (Nat.lt_succ_self n)⟩

theorem sumWidths_le_mul_maxWidth (c : DAGCache) :
    ∀ S : Nat, sumWidths c S ≤ S * maxWidth c S
  | 0 => by simp [sumWidths]
  | n + 1 => by
    have ih := sumWidths_le_mul_maxWidth c n
    have h1 : maxWidth c n ≤ maxWidth c (n + 1) := Nat.le_max_left _ _
    have h2 : (c n).length ≤ maxWidth c (n + 1) := Nat.le_max_right _ _
    have h3 : n * maxWidth c n ≤ n * maxWidth c (n + 1) := Nat.mul_le_mul_left n h1
    have h4 : (n + 1) * maxWidth c (n + 1) = n * maxWidth c (n + 1) + maxWidth c (n + 1) := Nat.succ_mul _ _
    unfold sumWidths; omega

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
    unfold maxWidth
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_trans (hm n) (Nat.le_max_right _ _)⟩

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
      rw [hb] at h; simp only [ite_true, Option.some.injEq] at h; subst h
      exact ⟨List.Mem.head _, (p.inDomBool_true_iff x).mp hb⟩
    | false =>
      rw [hb] at h; simp only [Bool.false_eq_true, ite_false] at h
      rcases ih h with ⟨hm, hd⟩; exact ⟨List.Mem.tail _ hm, hd⟩

theorem findCoveringPiece_none_iff {tbl : List MergedBitPiece} {x : Dyad} :
    findCoveringPiece tbl x = none ↔ ∀ pc ∈ tbl, ¬ pc.InDom x := by
  induction tbl with
  | nil =>
    refine ⟨(fun _ _ hm => by cases hm), fun _ => rfl⟩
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

theorem findCoveringPiece_some_of_mem {tbl : List MergedBitPiece} {x : Dyad} {pc : MergedBitPiece}
    (hm : pc ∈ tbl) (hd : pc.InDom x) : findCoveringPiece tbl x ≠ none := fun hnone =>
  (findCoveringPiece_none_iff.mp hnone pc hm) hd

def CacheSound (dag : List DAGGate) (c : DAGCache) : Prop :=
  ∀ v : Nat, v < dag.length → ∀ pc ∈ c v, pc.Sound (evalDAG dag v)

theorem cacheSound_empty (dag : List DAGGate) : CacheSound dag emptyCache := by
  intro _ _ _ h; cases h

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
    intro c v w x hv hf hvw
    have hgate := hwf v hv
    unfold evalGate; dsimp only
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
    intro c v x hv hf hx hc hnd
    have hgate := hwf v hv
    have hdagEq : evalDAG dag v = evalDAGAux dag (f + 1) v := (evalDAG_eq_of_lt_fuel hwf hv hf).symm
    have hscan_le : ∀ c', CacheMono c c' → (c v).length + C0 ≤ maxWidth c' dag.length + C0 := fun c' hm => by
      have h1 := width_le_maxWidth c dag.length v hv
      have h2 := maxWidth_mono hm dag.length
      omega
    unfold evalGate; dsimp only
    cases hfind : findCoveringPiece (c v) x with
    | some pc =>
      dsimp only
      rcases findCoveringPiece_spec hfind with ⟨hmem, hdom⟩
      have hps : pc.Sound (evalDAG dag v) := hc v hv pc hmem
      have hle := width_le_maxWidth c dag.length v hv
      refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), hc, cacheMono_refl c, cacheSub_refl c, hnd,
        by omega, by omega, ?_⟩
      simp only [Nat.one_mul]; omega
    | none =>
      dsimp only
      have hnone := findCoveringPiece_none_iff.mp hfind
      cases hg : dag.getD v .id with
      | id =>
        dsimp only
        have hsem : evalDAG dag v = DyadHomeo.id := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have hps : MergedBitPiece.pieceId.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceId_sound
        have hdom : MergedBitPiece.pieceId.InDom x := ⟨hx, trivial⟩
        have hnot : MergedBitPiece.pieceId ∉ c v := fun hm => hnone _ hm hdom
        have hm := cacheMono_insertAt c v MergedBitPiece.pieceId
        have hsum := sumWidths_insertAt c v MergedBitPiece.pieceId dag.length hv
        have hsc := hscan_le _ hm
        refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm,
          cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
        simp only [Nat.one_mul]; omega
      | genx =>
        dsimp only
        have hsem : evalDAG dag v = DyadHomeo.genx := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have hps : (MergedBitPiece.pieceGenx x).Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceGenx_sound x
        have hdom := MergedBitPiece.pieceGenx_inDom hx
        have hnot : MergedBitPiece.pieceGenx x ∉ c v := fun hm => hnone _ hm hdom
        have hm := cacheMono_insertAt c v (MergedBitPiece.pieceGenx x)
        have hsum := sumWidths_insertAt c v (MergedBitPiece.pieceGenx x) dag.length hv
        have hsc := hscan_le _ hm
        refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm,
          cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
        simp only [Nat.one_mul]; omega
      | genX =>
        dsimp only
        have hsem : evalDAG dag v = DyadHomeo.genX := by rw [hdagEq]; unfold evalDAGAux; rw [hg]
        have hps : (MergedBitPiece.pieceGenX x).Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.pieceGenX_sound x
        have hdom := MergedBitPiece.pieceGenX_inDom hx
        have hnot : MergedBitPiece.pieceGenX x ∉ c v := fun hm => hnone _ hm hdom
        have hm := cacheMono_insertAt c v (MergedBitPiece.pieceGenX x)
        have hsum := sumWidths_insertAt c v (MergedBitPiece.pieceGenX x) dag.length hv
        have hsc := hscan_le _ hm
        refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm,
          cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
        simp only [Nat.one_mul]; omega
      | lift u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        have hu_lt : u < dag.length := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.lift (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hps : MergedBitPiece.pieceLiftLow.Sound (evalDAG dag v) := by
            rw [hsem]; exact MergedBitPiece.pieceLiftLow_sound _
          have hdom : MergedBitPiece.pieceLiftLow.InDom x := ⟨hx, Dyad.leb_true_iff.mp hleb⟩
          have hnot : MergedBitPiece.pieceLiftLow ∉ c v := fun hm => hnone _ hm hdom
          have hm := cacheMono_insertAt c v MergedBitPiece.pieceLiftLow
          have hsum := sumWidths_insertAt c v MergedBitPiece.pieceLiftLow dag.length hv
          have hsc := hscan_le _ hm
          refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm,
            cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
          simp only [Nat.one_mul]; omega
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
          have hih := ih c u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd
          have hpres := evalGate_preserves_gt hwf C0 f c u v (Dyad.subOne x) hu_lt hu_f hgate
          generalize hr1eq : evalGate dag C0 f c u (Dyad.subOne x) = r1 at hih hpres ⊢
          rcases hih with ⟨hp1, hd1, _, hc1, hm1, hsub1, hnd1, hsum1, hcalls1, hram1⟩
          let pc := MergedBitPiece.liftPiece r1.piece
          have hps : pc.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.liftPiece_sound hp1
          have hdom : pc.InDom x := (MergedBitPiece.liftPiece_inDom_iff r1.piece x).mpr ⟨hx1, hd1⟩
          have hnot : pc ∉ r1.cache v := by rw [hpres]; exact fun hm => hnone _ hm hdom
          have hm_ins := cacheMono_insertAt r1.cache v pc
          have hm := cacheMono_trans hm1 hm_ins
          have hsum2 := sumWidths_insertAt r1.cache v pc dag.length hv
          have hWmono := maxWidth_mono hm_ins dag.length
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
        rw [hg] at hgate; dsimp only at hgate ⊢
        have hu_lt : u < dag.length := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.betaFreeBridge (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          have hps : MergedBitPiece.pieceBFFirewall.Sound (evalDAG dag v) := by
            rw [hsem]; exact MergedBitPiece.pieceBFFirewall_sound _
          have hdom : MergedBitPiece.pieceBFFirewall.InDom x := ⟨hx, Dyad.leb_true_iff.mp hleb⟩
          have hnot : MergedBitPiece.pieceBFFirewall ∉ c v := fun hm => hnone _ hm hdom
          have hm := cacheMono_insertAt c v MergedBitPiece.pieceBFFirewall
          have hsum := sumWidths_insertAt c v MergedBitPiece.pieceBFFirewall dag.length hv
          have hsc := hscan_le _ hm
          refine ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), cacheSound_insertAt hc hps, hm,
            cacheSub_insertAt c v _, cacheNoDup_insertAt hnd hnot, by omega, by omega, ?_⟩
          simp only [Nat.one_mul]; omega
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
          have hih := ih c u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd
          have hpres := evalGate_preserves_gt hwf C0 f c u v (Dyad.subOne x) hu_lt hu_f hgate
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
          have hps : pc.Sound (evalDAG dag v) := by
            rw [hsem]; exact MergedBitPiece.comp_sound hpLift_s (MergedBitPiece.pieceGenX_sound y1)
          have hdom : pc.InDom x := (MergedBitPiece.comp_inDom_iff pLift pX x).mpr ⟨hpLift_d, MergedBitPiece.pieceGenX_inDom hy1_pos⟩
          have hnot : pc ∉ r1.cache v := by rw [hpres]; exact fun hm => hnone _ hm hdom
          have hm_ins := cacheMono_insertAt r1.cache v pc
          have hm := cacheMono_trans hm1 hm_ins
          have hsum2 := sumWidths_insertAt r1.cache v pc dag.length hv
          have hWmono := maxWidth_mono hm_ins dag.length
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
        rw [hg] at hgate; dsimp only at hgate ⊢
        have hu_lt : u < dag.length := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.nativeBetaBridge (evalDAG dag u) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only; rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]
        let pX := MergedBitPiece.pieceGenX x
        let y1 := pX.apply x
        have hpX_s := MergedBitPiece.pieceGenX_sound x
        have hpX_d := MergedBitPiece.pieceGenX_inDom hx
        have hy1_pos : Dyad.Lt Dyad.zero y1 :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (hpX_s x hpX_d)).mp (genX_pos hx)
        have hih := ih c u y1 hu_lt hu_f hy1_pos hc hnd
        have hpres := evalGate_preserves_gt hwf C0 f c u v y1 hu_lt hu_f hgate
        generalize hr1eq : evalGate dag C0 f c u ((MergedBitPiece.pieceGenX x).apply x) = r1 at hih hpres ⊢
        rcases hih with ⟨hp1, hd1, _, hc1, hm1, hsub1, hnd1, hsum1, hcalls1, hram1⟩
        let pc := MergedBitPiece.comp pX r1.piece
        have hps : pc.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.comp_sound hpX_s hp1
        have hdom : pc.InDom x := (MergedBitPiece.comp_inDom_iff pX r1.piece x).mpr ⟨hpX_d, hd1⟩
        have hnot : pc ∉ r1.cache v := by rw [hpres]; exact fun hm => hnone _ hm hdom
        have hm_ins := cacheMono_insertAt r1.cache v pc
        have hm := cacheMono_trans hm1 hm_ins
        have hsum2 := sumWidths_insertAt r1.cache v pc dag.length hv
        have hWmono := maxWidth_mono hm_ins dag.length
        have hram1' : r1.ramOps ≤ r1.calls * (maxWidth (insertAt r1.cache v pc) dag.length + C0) :=
          Nat.le_trans hram1 (Nat.mul_le_mul_left r1.calls (by omega))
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
        rw [hg] at hgate; dsimp only at hgate ⊢
        have hu_lt : u < dag.length := Nat.lt_trans hgate.1 hv
        have hw_lt : w < dag.length := Nat.lt_trans hgate.2 hv
        have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have hsem : evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
          rw [hdagEq]; unfold evalDAGAux; rw [hg]; dsimp only
          rw [evalDAG_eq_of_lt_fuel hwf hu_lt hu_f, evalDAG_eq_of_lt_fuel hwf hw_lt hw_f]
        have hih1 := ih c u x hu_lt hu_f hx hc hnd
        have hpres1 := evalGate_preserves_gt hwf C0 f c u v x hu_lt hu_f hgate.1
        generalize hr1eq : evalGate dag C0 f c u x = r1 at hih1 hpres1 ⊢
        rcases hih1 with ⟨hp1, hd1, hout1, hc1, hm1, hsub1, hnd1, hsum1, hcalls1, hram1⟩
        have hy1_pos : Dyad.Lt Dyad.zero r1.out := by
          have hupos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd x) := by
            rw [← evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]; exact evalDAG_pos hwf f u hu_lt hu_f x hx
          exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout1)).mp hupos
        have hih2 := ih r1.cache w r1.out hw_lt hw_f hy1_pos hc1 hnd1
        have hpres2 := evalGate_preserves_gt hwf C0 f r1.cache w v r1.out hw_lt hw_f hgate.2
        generalize hr2eq : evalGate dag C0 f r1.cache w r1.out = r2 at hih2 hpres2 ⊢
        rcases hih2 with ⟨hp2, hd2, _, hc2, hm2, hsub2, hnd2, hsum2, hcalls2, hram2⟩
        let pc := MergedBitPiece.comp r1.piece r2.piece
        have hps : pc.Sound (evalDAG dag v) := by rw [hsem]; exact MergedBitPiece.comp_sound hp1 hp2
        have hout1_eqv : Dyad.Eqv r1.out (r1.piece.apply x) := Dyad.eqv_trans hout1 (hp1 x hd1)
        have hd2' : r2.piece.InDom (r1.piece.apply x) := (r2.piece.inDom_congr hout1_eqv).mp hd2
        have hdom : pc.InDom x := (MergedBitPiece.comp_inDom_iff r1.piece r2.piece x).mpr ⟨hd1, hd2'⟩
        have hnot : pc ∉ r2.cache v := by rw [hpres2, hpres1]; exact fun hm => hnone _ hm hdom
        have hm_ins := cacheMono_insertAt r2.cache v pc
        have hm12 := cacheMono_trans hm1 hm2
        have hm := cacheMono_trans hm12 hm_ins
        have hsum3 := sumWidths_insertAt r2.cache v pc dag.length hv
        have hW1 := maxWidth_mono (cacheMono_trans hm2 hm_ins) dag.length
        have hW2 := maxWidth_mono hm_ins dag.length
        have hram1' : r1.ramOps ≤ r1.calls * (maxWidth (insertAt r2.cache v pc) dag.length + C0) :=
          Nat.le_trans hram1 (Nat.mul_le_mul_left r1.calls (by omega))
        have hram2' : r2.ramOps ≤ r2.calls * (maxWidth (insertAt r2.cache v pc) dag.length + C0) :=
          Nat.le_trans hram2 (Nat.mul_le_mul_left r2.calls (by omega))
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
    intro c0 _ hc0 hnd0
    dsimp only [runDAGQueries, List.length_nil]
    exact ⟨trivial, hc0, cacheMono_refl c0, hnd0, by omega, by omega, by simp⟩
  | cons q rest ih =>
    rcases q with ⟨v, x⟩
    intro c0 ⟨hv, hx, hrest⟩ hc0 hnd0
    unfold runDAGQueries; dsimp only
    have hs1 := evalGate_spec hwf C0 (v + 1) c0 v x hv (Nat.lt_succ_self v) hx hc0 hnd0
    generalize hr1eq : evalGate dag C0 (v + 1) c0 v x = r1 at hs1 ⊢
    rcases hs1 with ⟨_, _, hout1, hc1, hm1, _, hnd1, hsum1, hcalls1, hram1⟩
    have hs2 := ih r1.cache hrest hc1 hnd1
    generalize hr2eq : runDAGQueries dag C0 r1.cache rest = r2 at hs2 ⊢
    rcases hs2 with ⟨houts2, hc2, hm2, hnd2, hsum2, hcalls2, hram2⟩
    have hWmono := maxWidth_mono hm2 dag.length
    have hram1' : r1.ramOps ≤ r1.calls * (maxWidth r2.cache dag.length + C0) :=
      Nat.le_trans hram1 (Nat.mul_le_mul_left r1.calls (by omega))
    have hmul : (r1.calls + r2.totalCalls) * (maxWidth r2.cache dag.length + C0) =
        r1.calls * (maxWidth r2.cache dag.length + C0) +
        r2.totalCalls * (maxWidth r2.cache dag.length + C0) := Nat.add_mul _ _ _
    refine ⟨⟨hout1, houts2⟩, hc2, cacheMono_trans hm1 hm2, hnd2, by omega, ?_, by omega⟩
    simp only [List.length_cons]; omega


-- =============================================================================
-- SECTION 1: Branch-Indexed Active-Crossing Telemetry (`evalGateCrossLog`),
--            4-Tier Monotone Depth Hierarchy, & Exact Width Conservation
-- =============================================================================

/-- General list utility lemmas (100% constructive, choice-free). -/
def buildList {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => buildList f n ++ [f n]

theorem buildList_length {α : Type} (f : Nat → α) : ∀ n : Nat, (buildList f n).length = n
  | 0 => rfl
  | n + 1 => by simp [buildList, buildList_length f n]

theorem list_getD_append_left {α : Type} :
    ∀ (l1 l2 : List α) (i : Nat) (d : α), i < l1.length → (l1 ++ l2).getD i d = l1.getD i d
  | [], _, _, _, h => by simp at h
  | _ :: _, _, 0, _, _ => rfl
  | _ :: t1, l2, i + 1, d, h => by
    simp only [List.cons_append, List.getD_cons_succ]
    exact list_getD_append_left t1 l2 i d (by simp at h; omega)

theorem list_getD_append_right {α : Type} :
    ∀ (l1 l2 : List α) (i : Nat) (d : α), l1.length ≤ i → (l1 ++ l2).getD i d = l2.getD (i - l1.length) d
  | [], _, _, _, _ => rfl
  | _ :: t1, l2, i + 1, d, h => by
    simp only [List.cons_append, List.getD_cons_succ, List.length_cons, Nat.succ_sub_succ_eq_sub]
    exact list_getD_append_right t1 l2 i d (Nat.le_of_succ_le_succ h)
  | _ :: _, _, 0, _, h => False.elim (Nat.not_succ_le_zero _ h)

theorem buildList_getD {α : Type} (f : Nat → α) (d : α) :
    ∀ (n i : Nat), i < n → (buildList f n).getD i d = f i
  | 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, i, hi =>
    match Nat.decLt i n with
    | isTrue hlt => by
      unfold buildList
      rw [list_getD_append_left (buildList f n) [f n] i d (by rw [buildList_length]; exact hlt)]
      exact buildList_getD f d n i hlt
    | isFalse hge => by
      have heq : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hge)
      subst heq
      unfold buildList
      rw [list_getD_append_right (buildList f i) [f i] i d (by rw [buildList_length]; exact Nat.le_refl i)]
      rw [buildList_length, Nat.sub_self]; rfl

private theorem nodup_remove_one {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α), a ∈ l →
      ∃ l' : List α, l'.length + 1 = l.length ∧ ∀ x, x ∈ l → x ≠ a → x ∈ l'
  | [], hm => by cases hm
  | b :: rest, hm => by
    by_cases hba : b = a
    · subst hba
      refine ⟨rest, by simp, fun x hx hne => ?_⟩
      cases hx with
      | head => exact False.elim (hne rfl)
      | tail _ ht => exact ht
    · have hmem : a ∈ rest := by
        cases hm with
        | head => exact False.elim (hba rfl)
        | tail _ ht => exact ht
      rcases nodup_remove_one a rest hmem with ⟨rest', hlen, hsub⟩
      refine ⟨b :: rest', by simp; omega, fun x hx hne => ?_⟩
      cases hx with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (hsub x ht hne)

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, ys, hnd, hsub => by
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have ha_ys : a ∈ ys := hsub a (List.Mem.head _)
    rcases nodup_remove_one a ys ha_ys with ⟨ys', hlen, hrem⟩
    have hsub_r : ∀ x ∈ rest, x ∈ ys' := fun x hx =>
      hrem x (hsub x (List.Mem.tail _ hx)) (fun heq => ha_not (heq ▸ hx))
    have ih := nodup_length_le_of_subset rest ys' hnd_r hsub_r
    simp only [List.length_cons]; omega

theorem filter_length_le_self {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: rest => by
    unfold List.filter
    cases p a with
    | true => simp only [List.length_cons]; exact Nat.succ_le_succ (filter_length_le_self p rest)
    | false => exact Nat.le_trans (filter_length_le_self p rest) (Nat.le_succ _)

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], hnd => hnd
  | a :: rest, hnd => by
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    unfold List.filter
    cases p a with
    | false => exact nodup_filter p hnd_r
    | true =>
      exact List.nodup_cons.mpr ⟨fun hm => ha_not (List.mem_filter.mp hm).1, nodup_filter p hnd_r⟩

theorem nodup_count_eq_le_one {α : Type} [DecidableEq α] (target : α) :
    ∀ (l : List α), l.Nodup → (l.filter (fun x => decide (x = target))).length ≤ 1
  | [], _ => Nat.zero_le 1
  | a :: rest, hnd => by
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    unfold List.filter
    by_cases h : a = target
    · subst h
      simp only [decide_true, List.length_cons]
      have hzero : (rest.filter (fun x => decide (x = a))).length = 0 := by
        clear hnd_r hnd
        induction rest with
        | nil => rfl
        | cons b tl ih =>
          have hba : b ≠ a := fun heq => ha_not (heq ▸ List.Mem.head _)
          have hnot_tl : a ∉ tl := fun hm => ha_not (List.Mem.tail _ hm)
          unfold List.filter
          have hdec : decide (b = a) = false := decide_eq_false hba
          rw [hdec]
          exact ih hnot_tl
      omega
    · have hdec : decide (a = target) = false := decide_eq_false h
      rw [hdec]
      exact nodup_count_eq_le_one target rest hnd_r

theorem length_eq_filter_add_filter_not {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.length = (l.filter p).length + (l.filter (fun x => !(p x))).length
  | [] => rfl
  | a :: rest => by
    have ih := length_eq_filter_add_filter_not p rest
    unfold List.filter
    cases p a with
    | true => simp only [Bool.not_true, List.length_cons]; omega
    | false => simp only [Bool.not_false, List.length_cons]; omega

/-- Branch-indexed directed edge table `(parent, isRightBranch, child) → Bool`.
    Distinguishing `br = false` (left/unary child) from `br = true` (right child of `.cat`)
    is essential for squaring diamonds `.cat u u`: if the left branch misses and the right
    branch hits the newly cached piece (`SamePieceMerged`), ONLY `(p, false, u)` is an
    active crossing edge while `(p, true, u)` remains `false`! -/
abbrev BranchEdge := Nat → Bool → Nat → Bool

def emptyBranchEdge : BranchEdge := fun _ _ _ => false

def BranchEdgeMono (e1 e2 : BranchEdge) : Prop :=
  ∀ p br c, e1 p br c = true → e2 p br c = true

theorem branchEdgeMono_refl (e : BranchEdge) : BranchEdgeMono e e := fun _ _ _ h => h

theorem branchEdgeMono_trans {e1 e2 e3 : BranchEdge}
    (h1 : BranchEdgeMono e1 e2) (h2 : BranchEdgeMono e2 e3) : BranchEdgeMono e1 e3 :=
  fun p br c h => h2 p br c (h1 p br c h)

def setBranchEdge (e : BranchEdge) (p : Nat) (br : Bool) (c : Nat) : BranchEdge :=
  fun p' br' c' => if p' == p && br' == br && c' == c then true else e p' br' c'

private theorem nat_beq_self (n : Nat) : (n == n) = true := decide_eq_true rfl

theorem setBranchEdge_self (e : BranchEdge) (p : Nat) (br : Bool) (c : Nat) :
    setBranchEdge e p br c p br c = true := by
  unfold setBranchEdge
  have hp : (p == p) = true := nat_beq_self p
  have hb : (br == br) = true := by cases br <;> rfl
  have hc : (c == c) = true := nat_beq_self c
  rw [hp, hb, hc]; rfl

theorem branchEdgeMono_setBranchEdge (e : BranchEdge) (p : Nat) (br : Bool) (c : Nat) :
    BranchEdgeMono e (setBranchEdge e p br c) := by
  intro p' br' c' h; unfold setBranchEdge
  cases (p' == p && br' == br && c' == c) <;> simp [h]

theorem setBranchEdge_ne {e : BranchEdge} {p p' : Nat} {br br' : Bool} {c c' : Nat}
    (hne : ¬ (p' = p ∧ br' = br ∧ c' = c)) :
    setBranchEdge e p br c p' br' c' = e p' br' c' := by
  unfold setBranchEdge
  cases h : (p' == p && br' == br && c' == c) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact False.elim (hne ⟨h.1.1, h.1.2, h.2⟩)

/-- All static structural edges of a `CompDAG`. -/
def staticEdge (dag : List DAGGate) (p : Nat) (br : Bool) (c : Nat) : Bool :=
  match dag.getD p .id with
  | .id | .genx | .genX => false
  | .lift u | .bfBridge u | .nbBridge u => (!br) && (c == u)
  | .cat u w => if br then c == w else c == u

/-- True iff calling gate `c` at `y` lands strictly inside a shielded `1`-piece region
    (`LiftShielded`: `.lift` on `(0, 1]`, or `BFContracted`: `.bfBridge` on `(0, 1]`),
    outside the non-linear support `(1, ∞)`! -/
def isShieldedGateCall (dag : List DAGGate) (c : Nat) (y : Dyad) : Bool :=
  match dag.getD c .id with
  | .lift _ | .bfBridge _ => Dyad.leb y Dyad.one
  | _ => false

/-- True iff piece `pc` at gate `v` is the canonical shielded `1`-piece (`pieceLiftLow` for
    `.lift` or `pieceBFFirewall` for `.bfBridge`). -/
def isShieldedPiece (dag : List DAGGate) (v : Nat) (pc : MergedBitPiece) : Bool :=
  match dag.getD v .id with
  | .lift _ => decide (pc = MergedBitPiece.pieceLiftLow)
  | .bfBridge _ => decide (pc = MergedBitPiece.pieceBFFirewall)
  | _ => false

/-- Number of non-shielded (active non-linear) pieces cached at gate `v`. -/
def nonShieldedWidth (dag : List DAGGate) (c : DAGCache) (v : Nat) : Nat :=
  ((c v).filter (fun pc => !(isShieldedPiece dag v pc))).length

theorem nonShieldedWidth_empty (dag : List DAGGate) (v : Nat) :
    nonShieldedWidth dag emptyCache v = 0 := rfl

theorem width_le_one_add_nonShieldedWidth (dag : List DAGGate) {c : DAGCache}
    (hnd : CacheNoDup c) (v : Nat) :
    (c v).length ≤ 1 + nonShieldedWidth dag c v := by
  have hsplit := length_eq_filter_add_filter_not (isShieldedPiece dag v) (c v)
  have hsh : ((c v).filter (isShieldedPiece dag v)).length ≤ 1 := by
    unfold isShieldedPiece
    cases dag.getD v .id with
    | lift _ => exact nodup_count_eq_le_one MergedBitPiece.pieceLiftLow (c v) (hnd v)
    | bfBridge _ => exact nodup_count_eq_le_one MergedBitPiece.pieceBFFirewall (c v) (hnd v)
    | id | genx | genX | nbBridge _ | cat _ _ =>
      have hnil : (c v).filter (fun _ => false) = [] := by
        induction (c v) with | nil => rfl | cons _ tl ih => simp [List.filter, ih]
      rw [hnil]; exact Nat.zero_le 1
  unfold nonShieldedWidth; omega

theorem nonShieldedWidth_insertAt_ne (dag : List DAGGate) (c : DAGCache) {v w : Nat}
    (pc : MergedBitPiece) (hne : w ≠ v) :
    nonShieldedWidth dag (insertAt c v pc) w = nonShieldedWidth dag c w := by
  unfold nonShieldedWidth insertAt; simp [hne]

theorem nonShieldedWidth_insertAt_self_le (dag : List DAGGate) (c : DAGCache) (v : Nat)
    (pc : MergedBitPiece) :
    nonShieldedWidth dag (insertAt c v pc) v ≤ nonShieldedWidth dag c v + 1 := by
  unfold nonShieldedWidth insertAt; simp only [ite_true, List.filter]
  cases isShieldedPiece dag v pc <;> simp

theorem nonShieldedWidth_insertAt_self_shielded (dag : List DAGGate) (c : DAGCache) (v : Nat)
    {pc : MergedBitPiece} (hsh : isShieldedPiece dag v pc = true) :
    nonShieldedWidth dag (insertAt c v pc) v = nonShieldedWidth dag c v := by
  unfold nonShieldedWidth insertAt; simp only [ite_true, List.filter, hsh, Bool.not_true]

theorem nonShieldedWidth_mono_insertAt (dag : List DAGGate) (c : DAGCache) (v w : Nat)
    (pc : MergedBitPiece) :
    nonShieldedWidth dag c w ≤ nonShieldedWidth dag (insertAt c v pc) w := by
  by_cases h : w = v
  · subst h; unfold nonShieldedWidth insertAt; simp only [ite_true, List.filter]
    cases isShieldedPiece dag w pc <;> simp
  · rw [nonShieldedWidth_insertAt_ne dag c pc h]; exact Nat.le_refl _

/-- Branch-indexed active-crossing telemetry state tracked alongside exact `evalGate`. -/
structure CrossQueryState where
  cache           : DAGCache
  actEdge         : BranchEdge
  activeCrossEdge : BranchEdge
  strictCrossEdge : BranchEdge

def emptyCrossState : CrossQueryState :=
  ⟨emptyCache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩

def insertCacheCross (st : CrossQueryState) (v : Nat) (pc : MergedBitPiece) : CrossQueryState :=
  ⟨insertAt st.cache v pc, st.actEdge, st.activeCrossEdge, st.strictCrossEdge⟩

/-- Records a dynamic call from parent `p` (branch `br`) to child `c` at probe `y`:
    - `actEdge`: ALWAYS records the call (matches 64B `splitDepth`, already excluding
      un-traversed `LiftShielded`/`BFContracted` child edges `(lift -> u)` / `(bfBridge -> u)`);
    - `activeCrossEdge`: records ONLY when child `c` GENUINELY MISSES (ignoring ALL
      `SamePieceMerged` cache hits!);
    - `strictCrossEdge`: records ONLY when child `c` genuinely misses AND `y` lands strictly
      inside the non-linear active support (`!isShieldedGateCall dag c y`, ignoring
      `LiftShielded`, `BFContracted`, AND `SamePieceMerged`!). -/
def recordCallEdges (dag : List DAGGate) (st : CrossQueryState) (p : Nat) (br : Bool) (c : Nat)
    (y : Dyad) : CrossQueryState :=
  let isMiss := (findCoveringPiece (st.cache c) y).isNone
  let isStrict := isMiss && !(isShieldedGateCall dag c y)
  ⟨st.cache,
   setBranchEdge st.actEdge p br c,
   if isMiss then setBranchEdge st.activeCrossEdge p br c else st.activeCrossEdge,
   if isStrict then setBranchEdge st.strictCrossEdge p br c else st.strictCrossEdge⟩

structure CrossEvalRes where
  piece  : MergedBitPiece
  out    : Dyad
  state  : CrossQueryState
  misses : Nat
  calls  : Nat
  ramOps : Nat

/-- Instrumented branch-indexed `CompDAG` evaluator producing bit-exact `evalGate` results
    while tracking `actEdge`, `activeCrossEdge`, and `strictCrossEdge`. -/
def evalGateCrossLog (dag : List DAGGate) (C0 : Nat) :
    Nat → CrossQueryState → Nat → Dyad → CrossEvalRes
  | 0, st, _, x => ⟨MergedBitPiece.pieceId, x, st, 0, 1, C0⟩
  | fuel + 1, st, v, x =>
    let scanCost := (st.cache v).length + C0
    match findCoveringPiece (st.cache v) x with
    | some pc => ⟨pc, pc.apply x, st, 0, 1, scanCost⟩
    | none =>
      match dag.getD v .id with
      | .id =>
        let pc := MergedBitPiece.pieceId
        ⟨pc, pc.apply x, insertCacheCross st v pc, 1, 1, scanCost⟩
      | .genx =>
        let pc := MergedBitPiece.pieceGenx x
        ⟨pc, pc.apply x, insertCacheCross st v pc, 1, 1, scanCost⟩
      | .genX =>
        let pc := MergedBitPiece.pieceGenX x
        ⟨pc, pc.apply x, insertCacheCross st v pc, 1, 1, scanCost⟩
      | .lift u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceLiftLow
          ⟨pc, pc.apply x, insertCacheCross st v pc, 1, 1, scanCost⟩
        else
          let y1 := Dyad.subOne x
          let st1 := recordCallEdges dag st v false u y1
          let r1 := evalGateCrossLog dag C0 fuel st1 u y1
          let pc := MergedBitPiece.liftPiece r1.piece
          ⟨pc, pc.apply x, insertCacheCross r1.state v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .bfBridge u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceBFFirewall
          ⟨pc, pc.apply x, insertCacheCross st v pc, 1, 1, scanCost⟩
        else
          let y1 := Dyad.subOne x
          let st1 := recordCallEdges dag st v false u y1
          let r1 := evalGateCrossLog dag C0 fuel st1 u y1
          let pLift := MergedBitPiece.liftPiece r1.piece
          let z1 := pLift.apply x
          let pX := MergedBitPiece.pieceGenX z1
          let pc := MergedBitPiece.comp pLift pX
          ⟨pc, pc.apply x, insertCacheCross r1.state v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .nbBridge u =>
        let pX := MergedBitPiece.pieceGenX x
        let y1 := pX.apply x
        let st1 := recordCallEdges dag st v false u y1
        let r1 := evalGateCrossLog dag C0 fuel st1 u y1
        let pc := MergedBitPiece.comp pX r1.piece
        ⟨pc, pc.apply x, insertCacheCross r1.state v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .cat u w =>
        let st1 := recordCallEdges dag st v false u x
        let r1 := evalGateCrossLog dag C0 fuel st1 u x
        let st2 := recordCallEdges dag r1.state v true w r1.out
        let r2 := evalGateCrossLog dag C0 fuel st2 w r1.out
        let pc := MergedBitPiece.comp r1.piece r2.piece
        ⟨pc, pc.apply x, insertCacheCross r2.state v pc, r1.misses + r2.misses + 1, r1.calls + r2.calls + 1,
          scanCost + r1.ramOps + r2.ramOps⟩

structure CrossBatchRes where
  outputs     : List Dyad
  state       : CrossQueryState
  totalMisses : Nat
  totalCalls  : Nat
  totalRamOps : Nat

def runDAGQueriesCrossLog (dag : List DAGGate) (C0 : Nat) :
    CrossQueryState → List (Nat × Dyad) → CrossBatchRes
  | st, [] => ⟨[], st, 0, 0, 0⟩
  | st, (v, x) :: rest =>
    let r1 := evalGateCrossLog dag C0 (v + 1) st v x
    let r2 := runDAGQueriesCrossLog dag C0 r1.state rest
    ⟨r1.out :: r2.outputs, r2.state, r1.misses + r2.totalMisses,
     r1.calls + r2.totalCalls, r1.ramOps + r2.totalRamOps⟩

/-- Exact bit-for-bit parity between `evalGateCrossLog` and `evalGate` (`∅` postulates!). -/
theorem evalGateCrossLog_eq_evalGate (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (v : Nat) (x : Dyad),
      let rL := evalGateCrossLog dag C0 fuel st v x
      let rE := evalGate dag C0 fuel st.cache v x
      rL.piece = rE.piece ∧ rL.out = rE.out ∧ rL.state.cache = rE.cache ∧
      rL.misses = rE.misses ∧ rL.calls = rE.calls ∧ rL.ramOps = rE.ramOps := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ f ih =>
    intro st v x
    unfold evalGateCrossLog evalGate; dsimp only [insertCacheCross, recordCallEdges]
    cases findCoveringPiece (st.cache v) x with
    | some _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | none =>
      dsimp only
      cases dag.getD v .id with
      | id | genx | genX => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | lift u =>
        cases Dyad.leb x Dyad.one with
        | true => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | false =>
          dsimp only
          have h1 := ih (recordCallEdges dag st v false u (Dyad.subOne x)) u (Dyad.subOne x)
          dsimp only [recordCallEdges] at h1
          rcases h1 with ⟨hp, ho, hc, hm, hcl, hr⟩
          rw [hp, hc, hm, hcl, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | bfBridge u =>
        cases Dyad.leb x Dyad.one with
        | true => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | false =>
          dsimp only
          have h1 := ih (recordCallEdges dag st v false u (Dyad.subOne x)) u (Dyad.subOne x)
          dsimp only [recordCallEdges] at h1
          rcases h1 with ⟨hp, ho, hc, hm, hcl, hr⟩
          rw [hp, hc, hm, hcl, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | nbBridge u =>
        dsimp only
        have h1 := ih (recordCallEdges dag st v false u ((MergedBitPiece.pieceGenX x).apply x)) u
          ((MergedBitPiece.pieceGenX x).apply x)
        dsimp only [recordCallEdges] at h1
        rcases h1 with ⟨hp, ho, hc, hm, hcl, hr⟩
        rw [hp, hc, hm, hcl, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | cat u w =>
        dsimp only
        have h1 := ih (recordCallEdges dag st v false u x) u x
        dsimp only [recordCallEdges] at h1
        rcases h1 with ⟨hp1, ho1, hc1, hm1, hcl1, hr1⟩
        have h2 := ih (recordCallEdges dag (evalGateCrossLog dag C0 f (recordCallEdges dag st v false u x) u x).state
          v true w (evalGateCrossLog dag C0 f (recordCallEdges dag st v false u x) u x).out) w
          (evalGateCrossLog dag C0 f (recordCallEdges dag st v false u x) u x).out
        dsimp only [recordCallEdges] at h2
        rcases h2 with ⟨hp2, ho2, hc2, hm2, hcl2, hr2⟩
        rw [hp1, hp2, hc2, hm1, hm2, hcl1, hcl2, hr1, hr2, hc1, ho1]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem runDAGQueriesCrossLog_eq_runDAGQueries (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      let rL := runDAGQueriesCrossLog dag C0 st qs
      let rE := runDAGQueries dag C0 st.cache qs
      rL.outputs = rE.outputs ∧ rL.state.cache = rE.cache ∧
      rL.totalMisses = rE.totalMisses ∧ rL.totalCalls = rE.totalCalls ∧ rL.totalRamOps = rE.totalRamOps := by
  intro qs
  induction qs with
  | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons q rest ih =>
    rcases q with ⟨v, x⟩
    intro st
    unfold runDAGQueriesCrossLog runDAGQueries; dsimp only
    have h1 := evalGateCrossLog_eq_evalGate dag C0 (v + 1) st v x
    rcases h1 with ⟨_, ho1, hc1, hm1, hcl1, hr1⟩
    have h2 := ih (evalGateCrossLog dag C0 (v + 1) st v x).state
    rcases h2 with ⟨ho2, hc2, hm2, hcl2, hr2⟩
    rw [ho2, hc2, hm2, hcl2, hr2, ho1, hc1, hm1, hcl1, hr1]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Monotonicity of all three edge tables under `evalGateCrossLog` and `runDAGQueriesCrossLog`. -/
def CrossEdgesMono (s1 s2 : CrossQueryState) : Prop :=
  BranchEdgeMono s1.actEdge s2.actEdge ∧
  BranchEdgeMono s1.activeCrossEdge s2.activeCrossEdge ∧
  BranchEdgeMono s1.strictCrossEdge s2.strictCrossEdge

theorem crossEdgesMono_refl (s : CrossQueryState) : CrossEdgesMono s s :=
  ⟨branchEdgeMono_refl _, branchEdgeMono_refl _, branchEdgeMono_refl _⟩

theorem crossEdgesMono_trans {s1 s2 s3 : CrossQueryState}
    (h1 : CrossEdgesMono s1 s2) (h2 : CrossEdgesMono s2 s3) : CrossEdgesMono s1 s3 :=
  ⟨branchEdgeMono_trans h1.1 h2.1, branchEdgeMono_trans h1.2.1 h2.2.1, branchEdgeMono_trans h1.2.2 h2.2.2⟩

theorem crossEdgesMono_recordCallEdges (dag : List DAGGate) (st : CrossQueryState)
    (p : Nat) (br : Bool) (c : Nat) (y : Dyad) :
    CrossEdgesMono st (recordCallEdges dag st p br c y) := by
  unfold recordCallEdges; dsimp only
  refine ⟨branchEdgeMono_setBranchEdge _ _ _ _, ?_, ?_⟩
  · cases (findCoveringPiece (st.cache c) y).isNone with
    | true => exact branchEdgeMono_setBranchEdge _ _ _ _
    | false => exact branchEdgeMono_refl _
  · cases ((findCoveringPiece (st.cache c) y).isNone && !(isShieldedGateCall dag c y)) with
    | true => exact branchEdgeMono_setBranchEdge _ _ _ _
    | false => exact branchEdgeMono_refl _

theorem evalGateCrossLog_edgesMono (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (v : Nat) (x : Dyad),
      CrossEdgesMono st (evalGateCrossLog dag C0 fuel st v x).state := by
  intro fuel
  induction fuel with
  | zero => intro st _ _; exact crossEdgesMono_refl st
  | succ f ih =>
    intro st v x
    unfold evalGateCrossLog; dsimp only
    cases findCoveringPiece (st.cache v) x with
    | some _ => exact crossEdgesMono_refl st
    | none =>
      dsimp only
      cases dag.getD v .id with
      | id | genx | genX => exact crossEdgesMono_refl st
      | lift u | bfBridge u =>
        cases Dyad.leb x Dyad.one with
        | true => exact crossEdgesMono_refl st
        | false =>
          exact crossEdgesMono_trans (crossEdgesMono_recordCallEdges dag st v false u _)
            (ih (recordCallEdges dag st v false u _) u _)
      | nbBridge u =>
        exact crossEdgesMono_trans (crossEdgesMono_recordCallEdges dag st v false u _)
          (ih (recordCallEdges dag st v false u _) u _)
      | cat u w =>
        let r1 := evalGateCrossLog dag C0 f (recordCallEdges dag st v false u x) u x
        have h1 := crossEdgesMono_trans (crossEdgesMono_recordCallEdges dag st v false u x)
          (ih (recordCallEdges dag st v false u x) u x)
        have h2 := crossEdgesMono_trans (crossEdgesMono_recordCallEdges dag r1.state v true w r1.out)
          (ih (recordCallEdges dag r1.state v true w r1.out) w r1.out)
        exact crossEdgesMono_trans h1 h2

theorem runDAGQueriesCrossLog_edgesMono (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      CrossEdgesMono st (runDAGQueriesCrossLog dag C0 st qs).state
  | [], st => crossEdgesMono_refl st
  | (v, x) :: rest, st => by
    unfold runDAGQueriesCrossLog; dsimp only
    exact crossEdgesMono_trans (evalGateCrossLog_edgesMono dag C0 (v + 1) st v x)
      (runDAGQueriesCrossLog_edgesMono dag C0 rest _)

/-- Exact 4-tier edge containment invariant:
    `strictCrossEdge ⊆ activeCrossEdge ⊆ actEdge ⊆ staticEdge dag`. -/
def CrossEdgeHierarchy (dag : List DAGGate) (st : CrossQueryState) : Prop :=
  BranchEdgeMono st.strictCrossEdge st.activeCrossEdge ∧
  BranchEdgeMono st.activeCrossEdge st.actEdge ∧
  BranchEdgeMono st.actEdge (staticEdge dag)

theorem crossEdgeHierarchy_empty (dag : List DAGGate) : CrossEdgeHierarchy dag emptyCrossState :=
  ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

theorem crossEdgeHierarchy_recordCallEdges {dag : List DAGGate} {st : CrossQueryState}
    (hh : CrossEdgeHierarchy dag st) {p : Nat} {br : Bool} {c : Nat} (y : Dyad)
    (hstat : staticEdge dag p br c = true) :
    CrossEdgeHierarchy dag (recordCallEdges dag st p br c y) := by
  unfold recordCallEdges; dsimp only
  rcases hh with ⟨hsa, haa, has⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p' br' c' h
    cases hm : (findCoveringPiece (st.cache c) y).isNone with
    | false =>
      simp only [hm, Bool.false_and, Bool.false_eq_true, ite_false] at h ⊢
      exact hsa p' br' c' h
    | true =>
      simp only [hm, Bool.true_and, ite_true] at h ⊢
      cases hs : !(isShieldedGateCall dag c y) with
      | false =>
        simp only [hs, Bool.false_eq_true, ite_false] at h
        exact branchEdgeMono_setBranchEdge _ _ _ _ p' br' c' (hsa p' br' c' h)
      | true =>
        simp only [hs, ite_true] at h
        unfold setBranchEdge at h ⊢
        cases hc : (p' == p && br' == br && c' == c) with
        | true => simp only [ite_true]
        | false => simp only [hc, Bool.false_eq_true, ite_false] at h ⊢; exact hsa p' br' c' h
  · intro p' br' c' h
    cases hm : (findCoveringPiece (st.cache c) y).isNone with
    | false =>
      simp only [hm, Bool.false_eq_true, ite_false] at h
      exact branchEdgeMono_setBranchEdge _ _ _ _ p' br' c' (haa p' br' c' h)
    | true =>
      simp only [hm, ite_true] at h
      unfold setBranchEdge at h ⊢
      cases hc : (p' == p && br' == br && c' == c) with
      | true => simp only [hc, ite_true]
      | false => simp only [hc, Bool.false_eq_true, ite_false] at h ⊢; exact haa p' br' c' h
  · intro p' br' c' h
    unfold setBranchEdge at h
    cases hc : (p' == p && br' == br && c' == c) with
    | true =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨hp, hb⟩, hcc⟩; subst hp; subst hb; subst hcc; exact hstat
    | false =>
      simp only [hc, Bool.false_eq_true, ite_false] at h; exact has p' br' c' h

theorem evalGateCrossLog_hierarchy (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (v : Nat) (x : Dyad),
      CrossEdgeHierarchy dag st →
      CrossEdgeHierarchy dag (evalGateCrossLog dag C0 fuel st v x).state := by
  intro fuel
  induction fuel with
  | zero => intro st _ _ hh; exact hh
  | succ f ih =>
    intro st v x hh
    unfold evalGateCrossLog; dsimp only
    cases findCoveringPiece (st.cache v) x with
    | some _ => exact hh
    | none =>
      dsimp only
      cases hg : dag.getD v .id with
      | id | genx | genX => exact hh
      | lift u =>
        cases Dyad.leb x Dyad.one with
        | true => exact hh
        | false =>
          have hst : staticEdge dag v false u = true := by unfold staticEdge; rw [hg]; exact nat_beq_self u
          exact ih _ u _ (crossEdgeHierarchy_recordCallEdges hh _ hst)
      | bfBridge u =>
        cases Dyad.leb x Dyad.one with
        | true => exact hh
        | false =>
          have hst : staticEdge dag v false u = true := by unfold staticEdge; rw [hg]; exact nat_beq_self u
          exact ih _ u _ (crossEdgeHierarchy_recordCallEdges hh _ hst)
      | nbBridge u =>
        have hst : staticEdge dag v false u = true := by unfold staticEdge; rw [hg]; exact nat_beq_self u
        exact ih _ u _ (crossEdgeHierarchy_recordCallEdges hh _ hst)
      | cat u w =>
        have hstu : staticEdge dag v false u = true := by unfold staticEdge; rw [hg]; simp only [Bool.false_eq_true, ite_false]; exact nat_beq_self u
        have hstw : staticEdge dag v true w = true := by unfold staticEdge; rw [hg]; simp only [ite_true]; exact nat_beq_self w
        have h1 := ih _ u x (crossEdgeHierarchy_recordCallEdges hh x hstu)
        exact ih _ w _ (crossEdgeHierarchy_recordCallEdges h1 _ hstw)

theorem runDAGQueriesCrossLog_hierarchy (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      CrossEdgeHierarchy dag st →
      CrossEdgeHierarchy dag (runDAGQueriesCrossLog dag C0 st qs).state
  | [], _, hh => hh
  | (v, x) :: rest, st, hh => by
    unfold runDAGQueriesCrossLog; dsimp only
    exact runDAGQueriesCrossLog_hierarchy dag C0 rest _ (evalGateCrossLog_hierarchy dag C0 (v + 1) st v x hh)

-- =============================================================================
-- Branch-Indexed `branchPathsTo` & `branchSplitDepth` + Exact 4-Tier Hierarchy
-- =============================================================================

def branchPathsToAux (dag : List DAGGate) (edge : BranchEdge) (v : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, p =>
    if p = v then 1
    else if p < v then 0
    else
      match dag.getD p .id with
      | .id | .genx | .genX => 0
      | .lift u | .bfBridge u | .nbBridge u =>
        if edge p false u then branchPathsToAux dag edge v fuel u else 0
      | .cat u w =>
        (if edge p false u then branchPathsToAux dag edge v fuel u else 0) +
        (if edge p true w then branchPathsToAux dag edge v fuel w else 0)

def branchPathsTo (dag : List DAGGate) (edge : BranchEdge) (v p : Nat) : Nat :=
  branchPathsToAux dag edge v (p + 1) p

def branchSplitDepthAux (dag : List DAGGate) (edge : BranchEdge) (v : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, p =>
    if p = v then 0
    else if p < v then 0
    else
      match dag.getD p .id with
      | .id | .genx | .genX => 0
      | .lift u | .bfBridge u | .nbBridge u =>
        if edge p false u then branchSplitDepthAux dag edge v fuel u else 0
      | .cat u w =>
        let pu := if edge p false u then branchPathsToAux dag edge v fuel u else 0
        let pw := if edge p true w then branchPathsToAux dag edge v fuel w else 0
        let du := if edge p false u then branchSplitDepthAux dag edge v fuel u else 0
        let dw := if edge p true w then branchSplitDepthAux dag edge v fuel w else 0
        if pu > 0 && pw > 0 then 1 + Nat.max du dw
        else if pu > 0 then du
        else if pw > 0 then dw
        else 0

def branchSplitDepth (dag : List DAGGate) (edge : BranchEdge) (v p : Nat) : Nat :=
  branchSplitDepthAux dag edge v (p + 1) p

/-- Named 4-tier path & depth metrics:
    1. `staticPathsTo` / `staticDiamondDepth` (`staticEdge dag`)
    2. `splitDepth` (`actEdge`: dynamically traversed edges, ignoring un-traversed shields)
    3. `activeCrossPathsTo` / `activeCrossDepth` (`activeCrossEdge`: ignoring `SamePieceMerged` hits too!)
    4. `strictActiveCrossDepth` (`strictCrossEdge`: ALSO ignoring incoming shielded misses `y ≤ 1`!) -/
def staticPathsTo (dag : List DAGGate) (v p : Nat) : Nat :=
  branchPathsTo dag (staticEdge dag) v p

def staticDiamondDepth (dag : List DAGGate) (v p : Nat) : Nat :=
  branchSplitDepth dag (staticEdge dag) v p

def splitDepth (dag : List DAGGate) (actEdge : BranchEdge) (v p : Nat) : Nat :=
  branchSplitDepth dag actEdge v p

def activeCrossPathsTo (dag : List DAGGate) (crossEdge : BranchEdge) (v p : Nat) : Nat :=
  branchPathsTo dag crossEdge v p

def activeCrossDepth (dag : List DAGGate) (crossEdge : BranchEdge) (v p : Nat) : Nat :=
  branchSplitDepth dag crossEdge v p

def strictActiveCrossDepth (dag : List DAGGate) (strictEdge : BranchEdge) (v p : Nat) : Nat :=
  branchSplitDepth dag strictEdge v p

theorem branchPathsToAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) (edge : BranchEdge) (v : Nat) :
    ∀ (f1 f2 p : Nat), p < dag.length → p < f1 → p < f2 →
      branchPathsToAux dag edge v f1 p = branchPathsToAux dag edge v f2 p := by
  intro f1
  induction f1 with
  | zero => intro _ p _ h1 _; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 p hp h1 h2
    cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf p hp
      unfold branchPathsToAux
      by_cases hpv : p = v
      · simp [hpv]
      · by_cases hlt : p < v
        · simp [hpv, hlt]
        · simp only [hpv, hlt, ite_false]
          cases hg : dag.getD p .id with
          | id | genx | genX => rfl
          | lift u | bfBridge u | nbBridge u =>
            rw [hg] at hgate
            cases edge p false u <;> simp [ih f2' u (Nat.lt_trans hgate hp) (by omega) (by omega)]
          | cat u w =>
            rw [hg] at hgate
            have h1u := ih f2' u (Nat.lt_trans hgate.1 hp) (by omega) (by omega)
            have h1w := ih f2' w (Nat.lt_trans hgate.2 hp) (by omega) (by omega)
            cases edge p false u <;> cases edge p true w <;> simp [h1u, h1w]

theorem branchPathsTo_eq_of_lt_fuel {dag : List DAGGate} (hwf : DAGWF dag) (edge : BranchEdge)
    {v p fuel : Nat} (hp : p < dag.length) (hf : p < fuel) :
    branchPathsToAux dag edge v fuel p = branchPathsTo dag edge v p :=
  branchPathsToAux_fuel_irrel hwf edge v fuel (p + 1) p hp hf (Nat.lt_succ_self p)

theorem branchSplitDepthAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) (edge : BranchEdge) (v : Nat) :
    ∀ (f1 f2 p : Nat), p < dag.length → p < f1 → p < f2 →
      branchSplitDepthAux dag edge v f1 p = branchSplitDepthAux dag edge v f2 p := by
  intro f1
  induction f1 with
  | zero => intro _ p _ h1 _; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 p hp h1 h2
    cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf p hp
      unfold branchSplitDepthAux
      by_cases hpv : p = v
      · simp [hpv]
      · by_cases hlt : p < v
        · simp [hpv, hlt]
        · simp only [hpv, hlt, ite_false]
          cases hg : dag.getD p .id with
          | id | genx | genX => rfl
          | lift u | bfBridge u | nbBridge u =>
            rw [hg] at hgate
            cases edge p false u <;> simp [ih f2' u (Nat.lt_trans hgate hp) (by omega) (by omega)]
          | cat u w =>
            rw [hg] at hgate
            have hpu := branchPathsToAux_fuel_irrel hwf edge v f1' f2' u (Nat.lt_trans hgate.1 hp) (by omega) (by omega)
            have hpw := branchPathsToAux_fuel_irrel hwf edge v f1' f2' w (Nat.lt_trans hgate.2 hp) (by omega) (by omega)
            have hdu := ih f2' u (Nat.lt_trans hgate.1 hp) (by omega) (by omega)
            have hdw := ih f2' w (Nat.lt_trans hgate.2 hp) (by omega) (by omega)
            cases edge p false u <;> cases edge p true w <;> simp [hpu, hpw, hdu, hdw]

theorem branchSplitDepth_eq_of_lt_fuel {dag : List DAGGate} (hwf : DAGWF dag) (edge : BranchEdge)
    {v p fuel : Nat} (hp : p < dag.length) (hf : p < fuel) :
    branchSplitDepthAux dag edge v fuel p = branchSplitDepth dag edge v p :=
  branchSplitDepthAux_fuel_irrel hwf edge v fuel (p + 1) p hp hf (Nat.lt_succ_self p)

theorem branchPathsTo_mono_edge {dag : List DAGGate} (hwf : DAGWF dag) {e1 e2 : BranchEdge}
    (hm : BranchEdgeMono e1 e2) (v : Nat) :
    ∀ (fuel p : Nat), p < dag.length → p < fuel →
      branchPathsToAux dag e1 v fuel p ≤ branchPathsToAux dag e2 v fuel p := by
  intro fuel
  induction fuel with
  | zero => intro p _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro p hp hf
    have hgate := hwf p hp
    unfold branchPathsToAux
    by_cases hpv : p = v
    · simp [hpv]
    · by_cases hlt : p < v
      · simp [hpv, hlt]
      · simp only [hpv, hlt, ite_false]
        cases hg : dag.getD p .id with
        | id | genx | genX => exact Nat.le_refl 0
        | lift u | bfBridge u | nbBridge u =>
          rw [hg] at hgate; dsimp only at hgate ⊢
          cases h1 : e1 p false u with
          | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
          | true => rw [hm p false u h1]; simp only [ite_true]; exact ih u (Nat.lt_trans hgate hp) (by omega)
        | cat u w =>
          rw [hg] at hgate; dsimp only at hgate ⊢
          have hu : (if e1 p false u then branchPathsToAux dag e1 v f u else 0) ≤
                    (if e2 p false u then branchPathsToAux dag e2 v f u else 0) := by
            cases h1 : e1 p false u with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => rw [hm p false u h1]; simp only [ite_true]; exact ih u (Nat.lt_trans hgate.1 hp) (by omega)
          have hw : (if e1 p true w then branchPathsToAux dag e1 v f w else 0) ≤
                    (if e2 p true w then branchPathsToAux dag e2 v f w else 0) := by
            cases h1 : e1 p true w with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => rw [hm p true w h1]; simp only [ite_true]; exact ih w (Nat.lt_trans hgate.2 hp) (by omega)
          omega

/-- Exact monotonicity of `branchSplitDepth` in `BranchEdgeMono`! -/
theorem branchSplitDepth_mono_edge {dag : List DAGGate} (hwf : DAGWF dag) {e1 e2 : BranchEdge}
    (hm : BranchEdgeMono e1 e2) (v : Nat) :
    ∀ (fuel p : Nat), p < dag.length → p < fuel →
      branchSplitDepthAux dag e1 v fuel p ≤ branchSplitDepthAux dag e2 v fuel p := by
  intro fuel
  induction fuel with
  | zero => intro p _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro p hp hf
    have hgate := hwf p hp
    unfold branchSplitDepthAux
    by_cases hpv : p = v
    · simp [hpv]
    · by_cases hlt : p < v
      · simp [hpv, hlt]
      · simp only [hpv, hlt, ite_false]
        cases hg : dag.getD p .id with
        | id | genx | genX => exact Nat.le_refl 0
        | lift u | bfBridge u | nbBridge u =>
          rw [hg] at hgate; dsimp only at hgate ⊢
          cases h1 : e1 p false u with
          | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
          | true => rw [hm p false u h1]; simp only [ite_true]; exact ih u (Nat.lt_trans hgate hp) (by omega)
        | cat u w =>
          rw [hg] at hgate; dsimp only at hgate ⊢
          have hpu : (if e1 p false u then branchPathsToAux dag e1 v f u else 0) ≤
                     (if e2 p false u then branchPathsToAux dag e2 v f u else 0) := by
            cases h1 : e1 p false u with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => rw [hm p false u h1]; simp only [ite_true]; exact branchPathsTo_mono_edge hwf hm v f u (Nat.lt_trans hgate.1 hp) (by omega)
          have hpw : (if e1 p true w then branchPathsToAux dag e1 v f w else 0) ≤
                     (if e2 p true w then branchPathsToAux dag e2 v f w else 0) := by
            cases h1 : e1 p true w with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => rw [hm p true w h1]; simp only [ite_true]; exact branchPathsTo_mono_edge hwf hm v f w (Nat.lt_trans hgate.2 hp) (by omega)
          have hdu : (if e1 p false u then branchSplitDepthAux dag e1 v f u else 0) ≤
                     (if e2 p false u then branchSplitDepthAux dag e2 v f u else 0) := by
            cases h1 : e1 p false u with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => rw [hm p false u h1]; simp only [ite_true]; exact ih u (Nat.lt_trans hgate.1 hp) (by omega)
          have hdw : (if e1 p true w then branchSplitDepthAux dag e1 v f w else 0) ≤
                     (if e2 p true w then branchSplitDepthAux dag e2 v f w else 0) := by
            cases h1 : e1 p true w with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => rw [hm p true w h1]; simp only [ite_true]; exact ih w (Nat.lt_trans hgate.2 hp) (by omega)
          let pu1 := if e1 p false u then branchPathsToAux dag e1 v f u else 0
          let pw1 := if e1 p true w then branchPathsToAux dag e1 v f w else 0
          let du1 := if e1 p false u then branchSplitDepthAux dag e1 v f u else 0
          let dw1 := if e1 p true w then branchSplitDepthAux dag e1 v f w else 0
          let pu2 := if e2 p false u then branchPathsToAux dag e2 v f u else 0
          let pw2 := if e2 p true w then branchPathsToAux dag e2 v f w else 0
          let du2 := if e2 p false u then branchSplitDepthAux dag e2 v f u else 0
          let dw2 := if e2 p true w then branchSplitDepthAux dag e2 v f w else 0
          change pu1 ≤ pu2 at hpu; change pw1 ≤ pw2 at hpw
          change du1 ≤ du2 at hdu; change dw1 ≤ dw2 at hdw
          change (if pu1 > 0 && pw1 > 0 then 1 + Nat.max du1 dw1 else if pu1 > 0 then du1 else if pw1 > 0 then dw1 else 0) ≤
                 (if pu2 > 0 && pw2 > 0 then 1 + Nat.max du2 dw2 else if pu2 > 0 then du2 else if pw2 > 0 then dw2 else 0)
          by_cases h1u : pu1 > 0 <;> by_cases h1w : pw1 > 0
          · have h2u : pu2 > 0 := by omega
            have h2w : pw2 > 0 := by omega
            simp only [h1u, h1w, h2u, h2w, decide_true, Bool.and_self, ite_true]
            have hmax : Nat.max du1 dw1 ≤ Nat.max du2 dw2 :=
              Nat.max_le.mpr ⟨Nat.le_trans hdu (Nat.le_max_left _ _), Nat.le_trans hdw (Nat.le_max_right _ _)⟩
            omega
          · have h2u : pu2 > 0 := by omega
            simp only [h1u, h1w, h2u, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
            by_cases h2w : pw2 > 0
            · simp only [h2w, decide_true, Bool.and_self, ite_true]
              exact Nat.le_trans (Nat.le_trans hdu (Nat.le_max_left du2 dw2)) (Nat.le_add_left _ 1)
            · simp only [h2w, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]; omega
          · have h2w : pw2 > 0 := by omega
            simp only [h1u, h1w, h2w, decide_true, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
            by_cases h2u : pu2 > 0
            · simp only [h2u, decide_true, Bool.and_self, ite_true]
              exact Nat.le_trans (Nat.le_trans hdw (Nat.le_max_right du2 dw2)) (Nat.le_add_left _ 1)
            · simp only [h2u, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]; omega
          · simp only [h1u, h1w, decide_false, Bool.and_self, Bool.false_eq_true, ite_false]
            exact Nat.zero_le _

/-- Exact 4-Tier Monotone Depth Hierarchy Theorem:
    `strictActiveCrossDepth ≤ activeCrossDepth ≤ splitDepth ≤ staticDiamondDepth`! -/
theorem theorem_four_tier_depth_hierarchy {dag : List DAGGate} (hwf : DAGWF dag)
    {st : CrossQueryState} (hh : CrossEdgeHierarchy dag st) {v p : Nat} (hp : p < dag.length) :
    strictActiveCrossDepth dag st.strictCrossEdge v p ≤ activeCrossDepth dag st.activeCrossEdge v p ∧
    activeCrossDepth dag st.activeCrossEdge v p ≤ splitDepth dag st.actEdge v p ∧
    splitDepth dag st.actEdge v p ≤ staticDiamondDepth dag v p :=
  ⟨branchSplitDepth_mono_edge hwf hh.1 v (p + 1) p hp (Nat.lt_succ_self p),
   branchSplitDepth_mono_edge hwf hh.2.1 v (p + 1) p hp (Nat.lt_succ_self p),
   branchSplitDepth_mono_edge hwf hh.2.2 v (p + 1) p hp (Nat.lt_succ_self p)⟩

theorem nat_pow_mono_exp {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsp : e2 = e1 + (e2 - e1) := by omega
  rw [hsp, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := Nat.one_le_pow _ _ (by omega)
  simpa [Nat.mul_one] using Nat.mul_le_mul_left (b ^ e1) hpos

theorem nat_pow_mono_base {b1 b2 k : Nat} (h : b1 ≤ b2) : b1 ^ k ≤ b2 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h

theorem nat_mul_pow_eq (a b k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    rw [Nat.mul_assoc, Nat.mul_left_comm (b ^ m) a b, ← Nat.mul_assoc]

theorem nat_pow_mul_eq (a b c : Nat) : a ^ (b * c) = (a ^ b) ^ c := by
  induction c with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, Nat.pow_add, Nat.pow_succ, ih]

/-- Exact Branch Path-to-Depth Inequality: `branchPathsTo dag edge v p ≤ 2 ^ (branchSplitDepth dag edge v p)`! -/
theorem branchPathsTo_le_two_pow_depth {dag : List DAGGate} (hwf : DAGWF dag) (edge : BranchEdge) (v : Nat) :
    ∀ (fuel p : Nat), p < dag.length → p < fuel →
      branchPathsToAux dag edge v fuel p ≤ 2 ^ (branchSplitDepthAux dag edge v fuel p) := by
  intro fuel
  induction fuel with
  | zero => intro p _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro p hp hf
    have hgate := hwf p hp
    unfold branchPathsToAux branchSplitDepthAux
    by_cases hpv : p = v
    · simp [hpv]
    · by_cases hlt : p < v
      · simp [hpv, hlt]
      · simp only [hpv, hlt, ite_false]
        cases hg : dag.getD p .id with
        | id | genx | genX => exact Nat.zero_le _
        | lift u | bfBridge u | nbBridge u =>
          rw [hg] at hgate; dsimp only at hgate ⊢
          cases edge p false u with
          | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
          | true => simp only [ite_true]; exact ih u (Nat.lt_trans hgate hp) (by omega)
        | cat u w =>
          rw [hg] at hgate; dsimp only at hgate ⊢
          have hu_le : (if edge p false u then branchPathsToAux dag edge v f u else 0) ≤
              2 ^ (if edge p false u then branchSplitDepthAux dag edge v f u else 0) := by
            cases edge p false u with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => simp only [ite_true]; exact ih u (Nat.lt_trans hgate.1 hp) (by omega)
          have hw_le : (if edge p true w then branchPathsToAux dag edge v f w else 0) ≤
              2 ^ (if edge p true w then branchSplitDepthAux dag edge v f w else 0) := by
            cases edge p true w with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => simp only [ite_true]; exact ih w (Nat.lt_trans hgate.2 hp) (by omega)
          let pu := if edge p false u then branchPathsToAux dag edge v f u else 0
          let pw := if edge p true w then branchPathsToAux dag edge v f w else 0
          let du := if edge p false u then branchSplitDepthAux dag edge v f u else 0
          let dw := if edge p true w then branchSplitDepthAux dag edge v f w else 0
          change pu + pw ≤ 2 ^ (if pu > 0 && pw > 0 then 1 + Nat.max du dw
                                else if pu > 0 then du else if pw > 0 then dw else 0)
          change pu ≤ 2 ^ du at hu_le; change pw ≤ 2 ^ dw at hw_le
          by_cases hpu : pu > 0 <;> by_cases hpw : pw > 0
          · simp only [hpu, hpw, decide_true, Bool.and_self, ite_true]
            have h1 : 2 ^ du ≤ 2 ^ (Nat.max du dw) := nat_pow_mono_exp (by omega) (Nat.le_max_left du dw)
            have h2 : 2 ^ dw ≤ 2 ^ (Nat.max du dw) := nat_pow_mono_exp (by omega) (Nat.le_max_right du dw)
            have hpow : 2 ^ (1 + Nat.max du dw) = 2 ^ (Nat.max du dw) + 2 ^ (Nat.max du dw) := by
              rw [Nat.add_comm, Nat.pow_succ]; omega
            omega
          · simp only [hpu, hpw, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]; omega
          · simp only [hpu, hpw, decide_true, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]; omega
          · simp only [hpu, hpw, decide_false, Bool.and_self, Bool.false_eq_true, ite_false]; omega

theorem evalGateCrossLog_preserves_gt {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (p w : Nat) (x : Dyad),
      p < dag.length → p < fuel → p < w →
      (evalGateCrossLog dag C0 fuel st p x).state.cache w = st.cache w := by
  intro fuel st p w x hp hf hpw
  have heq := evalGateCrossLog_eq_evalGate dag C0 fuel st p x
  rw [heq.2.2.1]
  exact evalGate_preserves_gt hwf C0 fuel st.cache p w x hp hf hpw

/-- **SHARP SINGLE-QUERY ACTIVE-CROSSING WIDTH DELTA BOUND**:
    For ANY `DAGWF` `CompDAG`, ANY query `(p, x)`, and ANY gate `v < S`:
    `(r.state.cache v).length - (st.cache v).length ≤ activeCrossPathsTo dag r.state.activeCrossEdge v p`!
    Crucially, `SamePieceMerged` cache hits contribute `0` width delta and NEVER require
    setting `activeCrossEdge`! -/
theorem evalGateCrossLog_width_delta_le_activeCrossPathsTo {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (p v : Nat) (x : Dyad),
      p < dag.length → p < fuel → v < dag.length → Dyad.Lt Dyad.zero x →
      CacheSound dag st.cache → CacheNoDup st.cache →
      let r := evalGateCrossLog dag C0 fuel st p x
      (r.state.cache v).length - (st.cache v).length ≤ activeCrossPathsTo dag r.state.activeCrossEdge v p := by
  intro fuel
  induction fuel with
  | zero => intro _ p _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro st p v x hp hf hv hx hc hnd
    have hgate := hwf p hp
    have heq_f : ∀ e, activeCrossPathsTo dag e v p = branchPathsToAux dag e v (f + 1) p := fun e =>
      (branchPathsTo_eq_of_lt_fuel hwf e hp hf).symm
    unfold evalGateCrossLog; dsimp only
    cases hfind : findCoveringPiece (st.cache p) x with
    | some _ => dsimp only; rw [Nat.sub_self]; exact Nat.zero_le _
    | none =>
      dsimp only
      by_cases hpv : p = v
      · subst hpv
        rw [heq_f]; unfold branchPathsToAux; simp only [ite_true]
        cases hg : dag.getD p .id with
        | id | genx | genX => simp [insertCacheCross, insertAt]
        | lift u | bfBridge u =>
          rw [hg] at hgate
          cases Dyad.leb x Dyad.one with
          | true => simp [insertCacheCross, insertAt]
          | false =>
            simp only [Bool.false_eq_true, ite_false, insertCacheCross, insertAt, ite_true, List.length_cons]
            have hpr := evalGateCrossLog_preserves_gt hwf C0 f (recordCallEdges dag st p false u (Dyad.subOne x))
              u p (Dyad.subOne x) (Nat.lt_trans hgate hp) (by omega) hgate
            rw [hpr]; dsimp only [recordCallEdges]; omega
        | nbBridge u =>
          rw [hg] at hgate
          simp only [insertCacheCross, insertAt, ite_true, List.length_cons]
          have hpr := evalGateCrossLog_preserves_gt hwf C0 f
            (recordCallEdges dag st p false u ((MergedBitPiece.pieceGenX x).apply x))
            u p ((MergedBitPiece.pieceGenX x).apply x) (Nat.lt_trans hgate hp) (by omega) hgate
          rw [hpr]; dsimp only [recordCallEdges]; omega
        | cat u w =>
          rw [hg] at hgate
          simp only [insertCacheCross, insertAt, ite_true, List.length_cons]
          have hpr1 := evalGateCrossLog_preserves_gt hwf C0 f (recordCallEdges dag st p false u x)
            u p x (Nat.lt_trans hgate.1 hp) (by omega) hgate.1
          have hpr2 := evalGateCrossLog_preserves_gt hwf C0 f
            (recordCallEdges dag (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).state
              p true w (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).out)
            w p (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).out
            (Nat.lt_trans hgate.2 hp) (by omega) hgate.2
          rw [hpr2]; dsimp only [recordCallEdges] at hpr1 ⊢; rw [hpr1]; omega
      · by_cases hlt : p < v
        · have hpr := evalGateCrossLog_preserves_gt hwf C0 (f + 1) st p v x hp hf hlt
          unfold evalGateCrossLog at hpr; rw [hfind] at hpr; dsimp only at hpr
          rw [hpr]; omega
        · have hne : v ≠ p := fun h => hpv h.symm
          -- Helper for a single child call `(st_in, child, br, y)`!
          have stepChild : ∀ (st0 : CrossQueryState) (br : Bool) (c : Nat) (y : Dyad),
              c < dag.length → c < f → Dyad.Lt Dyad.zero y →
              CacheSound dag st0.cache → CacheNoDup st0.cache →
              let st1 := recordCallEdges dag st0 p br c y
              let r1 := evalGateCrossLog dag C0 f st1 c y
              (r1.state.cache v).length - (st0.cache v).length ≤
                (if r1.state.activeCrossEdge p br c then activeCrossPathsTo dag r1.state.activeCrossEdge v c else 0) := by
            intro st0 br c y hc_lt hc_f hy hcs hnd0
            dsimp only
            cases hfc : findCoveringPiece (st0.cache c) y with
            | some pc =>
              have hhit : (evalGateCrossLog dag C0 f (recordCallEdges dag st0 p br c y) c y).state.cache = st0.cache := by
                have hf_pos : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
                rcases hf_pos with ⟨f', hf'⟩
                subst hf'
                unfold evalGateCrossLog; dsimp only [recordCallEdges]
                rw [hfc]
              rw [hhit]; omega
            | none =>
              have hmiss_set : (recordCallEdges dag st0 p br c y).activeCrossEdge p br c = true := by
                unfold recordCallEdges; dsimp only; rw [hfc]; dsimp only [Option.isNone]
                exact setBranchEdge_self _ _ _ _
              have hact : (evalGateCrossLog dag C0 f (recordCallEdges dag st0 p br c y) c y).state.activeCrossEdge p br c = true :=
                (evalGateCrossLog_edgesMono dag C0 f _ c y).2.1 p br c hmiss_set
              rw [hact]; simp only [ite_true]
              have hih := ih (recordCallEdges dag st0 p br c y) c v y hc_lt hc_f hv hy hcs hnd0
              dsimp only [recordCallEdges] at hih; exact hih
          cases hg : dag.getD p .id with
          | id | genx | genX => simp [insertCacheCross, insertAt, hne]
          | lift u =>
            rw [hg] at hgate
            cases hleb : Dyad.leb x Dyad.one with
            | true => simp [insertCacheCross, insertAt, hne]
            | false =>
              simp only [Bool.false_eq_true, ite_false, insertCacheCross, insertAt, hne]
              have hx1 := Dyad.leb_false_iff.mp hleb
              have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
                simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
              have hu_lt : u < dag.length := Nat.lt_trans hgate hp
              have hu_f : u < f := by omega
              have hsc := stepChild st false u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd
              rw [heq_f]; unfold branchPathsToAux; simp only [hpv, hlt, ite_false, hg]
              rw [branchPathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f]
              exact hsc
          | bfBridge u =>
            rw [hg] at hgate
            cases hleb : Dyad.leb x Dyad.one with
            | true => simp [insertCacheCross, insertAt, hne]
            | false =>
              simp only [Bool.false_eq_true, ite_false, insertCacheCross, insertAt, hne]
              have hx1 := Dyad.leb_false_iff.mp hleb
              have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
                simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
              have hu_lt : u < dag.length := Nat.lt_trans hgate hp
              have hu_f : u < f := by omega
              have hsc := stepChild st false u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd
              rw [heq_f]; unfold branchPathsToAux; simp only [hpv, hlt, ite_false, hg]
              rw [branchPathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f]
              exact hsc
          | nbBridge u =>
            rw [hg] at hgate
            simp only [insertCacheCross, insertAt, hne, ite_false]
            have hu_lt : u < dag.length := Nat.lt_trans hgate hp
            have hu_f : u < f := by omega
            have hy1_pos : Dyad.Lt Dyad.zero ((MergedBitPiece.pieceGenX x).apply x) :=
              (Dyad.lt_congr (Dyad.eqv_refl _) (MergedBitPiece.pieceGenX_sound x x (MergedBitPiece.pieceGenX_inDom hx))).mp (genX_pos hx)
            have hsc := stepChild st false u ((MergedBitPiece.pieceGenX x).apply x) hu_lt hu_f hy1_pos hc hnd
            rw [heq_f]; unfold branchPathsToAux; simp only [hpv, hlt, ite_false, hg]
            rw [branchPathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f]
            exact hsc
          | cat u w =>
            rw [hg] at hgate
            simp only [insertCacheCross, insertAt, hne, ite_false]
            have hu_lt : u < dag.length := Nat.lt_trans hgate.1 hp
            have hw_lt : w < dag.length := Nat.lt_trans hgate.2 hp
            have hu_f : u < f := by omega
            have hw_f : w < f := by omega
            have hsc1 := stepChild st false u x hu_lt hu_f hx hc hnd
            have heq1 := evalGateCrossLog_eq_evalGate dag C0 f (recordCallEdges dag st p false u x) u x
            have hsp1 := evalGate_spec hwf C0 f st.cache u x hu_lt hu_f hx hc hnd
            generalize hr1eq : evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x = r1 at hsc1 heq1 ⊢
            have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
            have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
            have hy1_pos : Dyad.Lt Dyad.zero r1.out := by
              rw [heq1.2.1]
              have hupos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd x) := by
                rw [← evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]; exact evalDAG_pos hwf f u hu_lt hu_f x hx
              exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp hupos
            have hsc2 := stepChild r1.state true w r1.out hw_lt hw_f hy1_pos hc1 hnd1
            generalize hr2eq : evalGateCrossLog dag C0 f (recordCallEdges dag r1.state p true w r1.out) w r1.out = r2 at hsc2 ⊢
            have hm_12 : BranchEdgeMono r1.state.activeCrossEdge r2.state.activeCrossEdge := by
              rw [← hr2eq]
              exact branchEdgeMono_trans (crossEdgesMono_recordCallEdges dag r1.state p true w r1.out).2.1
                (evalGateCrossLog_edgesMono dag C0 f _ w r1.out).2.1
            have hmono1 : (st.cache v).length ≤ (r1.state.cache v).length := by
              rw [heq1.2.2.1]; exact hsp1.2.2.2.2.1 v
            have hterm1 : (if r1.state.activeCrossEdge p false u then activeCrossPathsTo dag r1.state.activeCrossEdge v u else 0) ≤
                          (if r2.state.activeCrossEdge p false u then activeCrossPathsTo dag r2.state.activeCrossEdge v u else 0) := by
              cases h1 : r1.state.activeCrossEdge p false u with
              | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
              | true =>
                rw [hm_12 p false u h1]; simp only [ite_true]
                exact branchPathsTo_mono_edge hwf hm_12 v (u + 1) u hu_lt (Nat.lt_succ_self u)
            rw [heq_f]; unfold branchPathsToAux; simp only [hpv, hlt, ite_false, hg]
            rw [branchPathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f, branchPathsTo_eq_of_lt_fuel hwf _ hw_lt hw_f]
            change (r2.state.cache v).length - (st.cache v).length ≤
              (if r2.state.activeCrossEdge p false u then activeCrossPathsTo dag r2.state.activeCrossEdge v u else 0) +
              (if r2.state.activeCrossEdge p true w then activeCrossPathsTo dag r2.state.activeCrossEdge v w else 0)
            dsimp only at hsc1 hsc2
            rw [hr1eq] at hsc1; rw [hr2eq] at hsc2
            omega

/-- **STRICT ACTIVE-CROSSING NON-SHIELDED WIDTH DELTA BOUND**:
    Ignoring `LiftShielded` (`lift` on `y ≤ 1`), `BFContracted` (`bfBridge` on `y ≤ 1`),
    AND `SamePieceMerged` cache hits, the non-shielded piece count at EVERY gate `v < S`
    increases by at most `branchPathsTo dag r.state.strictCrossEdge v p`! -/
theorem evalGateCrossLog_nonShielded_delta_le_strictCrossPathsTo {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (p v : Nat) (x : Dyad),
      p < dag.length → p < fuel → v < dag.length → Dyad.Lt Dyad.zero x →
      CacheSound dag st.cache → CacheNoDup st.cache →
      let r := evalGateCrossLog dag C0 fuel st p x
      nonShieldedWidth dag r.state.cache v - nonShieldedWidth dag st.cache v ≤
        branchPathsTo dag r.state.strictCrossEdge v p := by
  intro fuel
  induction fuel with
  | zero => intro _ p _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro st p v x hp hf hv hx hc hnd
    have hgate := hwf p hp
    have heq_f : ∀ e, branchPathsTo dag e v p = branchPathsToAux dag e v (f + 1) p := fun e =>
      (branchPathsTo_eq_of_lt_fuel hwf e hp hf).symm
    unfold evalGateCrossLog; dsimp only
    cases hfind : findCoveringPiece (st.cache p) x with
    | some _ => dsimp only; rw [Nat.sub_self]; exact Nat.zero_le _
    | none =>
      dsimp only
      by_cases hpv : p = v
      · subst hpv
        rw [heq_f]; unfold branchPathsToAux; simp only [ite_true]
        cases hg : dag.getD p .id with
        | id | genx | genX =>
          dsimp only [insertCacheCross]
          exact Nat.sub_le_of_le_add (by simpa [Nat.add_comm] using nonShieldedWidth_insertAt_self_le dag st.cache p _)
        | lift u | bfBridge u =>
          rw [hg] at hgate
          cases Dyad.leb x Dyad.one with
          | true =>
            simp only [ite_true, insertCacheCross]
            exact Nat.sub_le_of_le_add (by simpa [Nat.add_comm] using nonShieldedWidth_insertAt_self_le dag st.cache p _)
          | false =>
            simp only [Bool.false_eq_true, ite_false, insertCacheCross]
            have hpr := evalGateCrossLog_preserves_gt hwf C0 f (recordCallEdges dag st p false u (Dyad.subOne x))
              u p (Dyad.subOne x) (Nat.lt_trans hgate hp) (by omega) hgate
            have hle := nonShieldedWidth_insertAt_self_le dag
              (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u (Dyad.subOne x)) u (Dyad.subOne x)).state.cache p
            have hpr' : (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u (Dyad.subOne x)) u (Dyad.subOne x)).state.cache p = st.cache p := hpr
            unfold nonShieldedWidth at hle ⊢; rw [hpr'] at hle
            exact Nat.sub_le_of_le_add (by simpa [Nat.add_comm] using hle _)
        | nbBridge u =>
          rw [hg] at hgate; dsimp only [insertCacheCross]
          have hpr := evalGateCrossLog_preserves_gt hwf C0 f
            (recordCallEdges dag st p false u ((MergedBitPiece.pieceGenX x).apply x))
            u p ((MergedBitPiece.pieceGenX x).apply x) (Nat.lt_trans hgate hp) (by omega) hgate
          have hle := nonShieldedWidth_insertAt_self_le dag
            (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u ((MergedBitPiece.pieceGenX x).apply x))
              u ((MergedBitPiece.pieceGenX x).apply x)).state.cache p
          have hpr' : (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u ((MergedBitPiece.pieceGenX x).apply x))
            u ((MergedBitPiece.pieceGenX x).apply x)).state.cache p = st.cache p := hpr
          unfold nonShieldedWidth at hle ⊢; rw [hpr'] at hle
          exact Nat.sub_le_of_le_add (by simpa [Nat.add_comm] using hle _)
        | cat u w =>
          rw [hg] at hgate; dsimp only [insertCacheCross]
          have hpr1 := evalGateCrossLog_preserves_gt hwf C0 f (recordCallEdges dag st p false u x)
            u p x (Nat.lt_trans hgate.1 hp) (by omega) hgate.1
          have hpr2 := evalGateCrossLog_preserves_gt hwf C0 f
            (recordCallEdges dag (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).state
              p true w (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).out)
            w p (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).out
            (Nat.lt_trans hgate.2 hp) (by omega) hgate.2
          have hle := nonShieldedWidth_insertAt_self_le dag
            (evalGateCrossLog dag C0 f
              (recordCallEdges dag (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).state
                p true w (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).out)
              w (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).out).state.cache p
          have hpr1' : (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).state.cache p = st.cache p := hpr1
          have hpr2' : (evalGateCrossLog dag C0 f
              (recordCallEdges dag (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).state
                p true w (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).out)
              w (evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x).out).state.cache p = st.cache p :=
            Eq.trans hpr2 hpr1'
          unfold nonShieldedWidth at hle ⊢; rw [hpr2'] at hle
          exact Nat.sub_le_of_le_add (by simpa [Nat.add_comm] using hle _)
      · by_cases hlt : p < v
        · have hpr := evalGateCrossLog_preserves_gt hwf C0 (f + 1) st p v x hp hf hlt
          unfold evalGateCrossLog at hpr; rw [hfind] at hpr; dsimp only at hpr
          unfold nonShieldedWidth; rw [hpr]; omega
        · have hne : v ≠ p := fun h => hpv h.symm
          have stepChildStrict : ∀ (st0 : CrossQueryState) (br : Bool) (c : Nat) (y : Dyad),
              c < dag.length → c < f → Dyad.Lt Dyad.zero y →
              CacheSound dag st0.cache → CacheNoDup st0.cache →
              let st1 := recordCallEdges dag st0 p br c y
              let r1 := evalGateCrossLog dag C0 f st1 c y
              nonShieldedWidth dag r1.state.cache v - nonShieldedWidth dag st0.cache v ≤
                (if r1.state.strictCrossEdge p br c then branchPathsTo dag r1.state.strictCrossEdge v c else 0) := by
            intro st0 br c y hc_lt hc_f hy hcs hnd0
            dsimp only
            cases hfc : findCoveringPiece (st0.cache c) y with
            | some _ =>
              have hhit : (evalGateCrossLog dag C0 f (recordCallEdges dag st0 p br c y) c y).state.cache = st0.cache := by
                have hf_pos : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
                rcases hf_pos with ⟨f', hf'⟩; subst hf'
                unfold evalGateCrossLog; dsimp only [recordCallEdges]; rw [hfc]
              rw [hhit]; omega
            | none =>
              cases hsh : isShieldedGateCall dag c y with
              | true =>
                -- Shielded miss at `c` (`lift` or `bfBridge` with `y ≤ 1`): inserts ONLY a shielded piece at `c`,
                -- does NOT recurse, so `nonShieldedWidth` is UNCHANGED at EVERY gate `v`!
                have hf_pos : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
                rcases hf_pos with ⟨f', hf'⟩; subst hf'
                unfold isShieldedGateCall at hsh
                cases hgc : dag.getD c .id with
                | id | genx | genX | nbBridge _ | cat _ _ => rw [hgc] at hsh; cases hsh
                | lift u' =>
                  rw [hgc] at hsh; dsimp only at hsh
                  have hns : nonShieldedWidth dag (evalGateCrossLog dag C0 (f' + 1) (recordCallEdges dag st0 p br c y) c y).state.cache v =
                             nonShieldedWidth dag st0.cache v := by
                    unfold evalGateCrossLog; dsimp only [recordCallEdges]; rw [hfc, hgc, hsh]
                    simp only [ite_true, insertCacheCross]
                    by_cases hvc : v = c
                    · subst hvc
                      exact nonShieldedWidth_insertAt_self_shielded dag st0.cache v (by unfold isShieldedPiece; rw [hgc]; dsimp only; decide)
                    · exact nonShieldedWidth_insertAt_ne dag st0.cache _ hvc
                  rw [hns]; omega
                | bfBridge u' =>
                  rw [hgc] at hsh; dsimp only at hsh
                  have hns : nonShieldedWidth dag (evalGateCrossLog dag C0 (f' + 1) (recordCallEdges dag st0 p br c y) c y).state.cache v =
                             nonShieldedWidth dag st0.cache v := by
                    unfold evalGateCrossLog; dsimp only [recordCallEdges]; rw [hfc, hgc, hsh]
                    simp only [ite_true, insertCacheCross]
                    by_cases hvc : v = c
                    · subst hvc
                      exact nonShieldedWidth_insertAt_self_shielded dag st0.cache v (by unfold isShieldedPiece; rw [hgc]; dsimp only; decide)
                    · exact nonShieldedWidth_insertAt_ne dag st0.cache _ hvc
                  rw [hns]; omega
              | false =>
                have hset : (recordCallEdges dag st0 p br c y).strictCrossEdge p br c = true := by
                  unfold recordCallEdges; dsimp only; rw [hfc, hsh]; dsimp only [Option.isNone]
                  exact setBranchEdge_self _ _ _ _
                have hact : (evalGateCrossLog dag C0 f (recordCallEdges dag st0 p br c y) c y).state.strictCrossEdge p br c = true :=
                  (evalGateCrossLog_edgesMono dag C0 f _ c y).2.2 p br c hset
                rw [hact]; simp only [ite_true]
                have hih := ih (recordCallEdges dag st0 p br c y) c v y hc_lt hc_f hv hy hcs hnd0
                dsimp only [recordCallEdges] at hih; exact hih
          cases hg : dag.getD p .id with
          | id | genx | genX =>
            dsimp only [insertCacheCross]; rw [nonShieldedWidth_insertAt_ne dag st.cache _ hne]; omega
          | lift u =>
            rw [hg] at hgate
            cases hleb : Dyad.leb x Dyad.one with
            | true =>
              simp only [ite_true, insertCacheCross]; rw [nonShieldedWidth_insertAt_ne dag st.cache _ hne]; omega
            | false =>
              simp only [Bool.false_eq_true, ite_false, insertCacheCross]; rw [nonShieldedWidth_insertAt_ne dag _ _ hne]
              have hx1 := Dyad.leb_false_iff.mp hleb
              have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
                simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
              have hu_lt : u < dag.length := Nat.lt_trans hgate hp
              have hu_f : u < f := by omega
              have hsc := stepChildStrict st false u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd
              rw [heq_f]; unfold branchPathsToAux; simp only [hpv, hlt, ite_false, hg]
              rw [branchPathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f]; exact hsc
          | bfBridge u =>
            rw [hg] at hgate
            cases hleb : Dyad.leb x Dyad.one with
            | true =>
              simp only [ite_true, insertCacheCross]; rw [nonShieldedWidth_insertAt_ne dag st.cache _ hne]; omega
            | false =>
              simp only [Bool.false_eq_true, ite_false, insertCacheCross]; rw [nonShieldedWidth_insertAt_ne dag _ _ hne]
              have hx1 := Dyad.leb_false_iff.mp hleb
              have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
                simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
              have hu_lt : u < dag.length := Nat.lt_trans hgate hp
              have hu_f : u < f := by omega
              have hsc := stepChildStrict st false u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd
              rw [heq_f]; unfold branchPathsToAux; simp only [hpv, hlt, ite_false, hg]
              rw [branchPathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f]; exact hsc
          | nbBridge u =>
            rw [hg] at hgate
            dsimp only [insertCacheCross]; rw [nonShieldedWidth_insertAt_ne dag _ _ hne]
            have hu_lt : u < dag.length := Nat.lt_trans hgate hp
            have hu_f : u < f := by omega
            have hy1_pos : Dyad.Lt Dyad.zero ((MergedBitPiece.pieceGenX x).apply x) :=
              (Dyad.lt_congr (Dyad.eqv_refl _) (MergedBitPiece.pieceGenX_sound x x (MergedBitPiece.pieceGenX_inDom hx))).mp (genX_pos hx)
            have hsc := stepChildStrict st false u ((MergedBitPiece.pieceGenX x).apply x) hu_lt hu_f hy1_pos hc hnd
            rw [heq_f]; unfold branchPathsToAux; simp only [hpv, hlt, ite_false, hg]
            rw [branchPathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f]; exact hsc
          | cat u w =>
            rw [hg] at hgate
            dsimp only [insertCacheCross]; rw [nonShieldedWidth_insertAt_ne dag _ _ hne]
            have hu_lt : u < dag.length := Nat.lt_trans hgate.1 hp
            have hw_lt : w < dag.length := Nat.lt_trans hgate.2 hp
            have hu_f : u < f := by omega
            have hw_f : w < f := by omega
            have hsc1 := stepChildStrict st false u x hu_lt hu_f hx hc hnd
            have heq1 := evalGateCrossLog_eq_evalGate dag C0 f (recordCallEdges dag st p false u x) u x
            have hsp1 := evalGate_spec hwf C0 f st.cache u x hu_lt hu_f hx hc hnd
            generalize hr1eq : evalGateCrossLog dag C0 f (recordCallEdges dag st p false u x) u x = r1 at hsc1 heq1 ⊢
            have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
            have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
            have hy1_pos : Dyad.Lt Dyad.zero r1.out := by
              rw [heq1.2.1]
              have hupos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd x) := by
                rw [← evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]; exact evalDAG_pos hwf f u hu_lt hu_f x hx
              exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp hupos
            have hsc2 := stepChildStrict r1.state true w r1.out hw_lt hw_f hy1_pos hc1 hnd1
            generalize hr2eq : evalGateCrossLog dag C0 f (recordCallEdges dag r1.state p true w r1.out) w r1.out = r2 at hsc2 ⊢
            have hm_12 : BranchEdgeMono r1.state.strictCrossEdge r2.state.strictCrossEdge := by
              rw [← hr2eq]
              exact branchEdgeMono_trans (crossEdgesMono_recordCallEdges dag r1.state p true w r1.out).2.2
                (evalGateCrossLog_edgesMono dag C0 f _ w r1.out).2.2
            have hns_mono1 : nonShieldedWidth dag st.cache v ≤ nonShieldedWidth dag r1.state.cache v := by
              have hsub1 : CacheSub st.cache r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.1
              have hnd_f : ((st.cache v).filter (fun pc => !(isShieldedPiece dag v pc))).Nodup :=
                nodup_filter _ (hnd v)
              exact nodup_length_le_of_subset _ _ hnd_f (fun pc hmem => by
                rw [List.mem_filter] at hmem ⊢
                exact ⟨hsub1 v pc hmem.1, hmem.2⟩)
            have hterm1 : (if r1.state.strictCrossEdge p false u then branchPathsTo dag r1.state.strictCrossEdge v u else 0) ≤
                          (if r2.state.strictCrossEdge p false u then branchPathsTo dag r2.state.strictCrossEdge v u else 0) := by
              cases h1 : r1.state.strictCrossEdge p false u with
              | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
              | true =>
                rw [hm_12 p false u h1]; simp only [ite_true]
                exact branchPathsTo_mono_edge hwf hm_12 v (u + 1) u hu_lt (Nat.lt_succ_self u)
            rw [heq_f]; unfold branchPathsToAux; simp only [hpv, hlt, ite_false, hg]
            rw [branchPathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f, branchPathsTo_eq_of_lt_fuel hwf _ hw_lt hw_f]
            dsimp only at hsc1 hsc2
            rw [hr1eq] at hsc1; rw [hr2eq] at hsc2
            omega

def sumBranchRootPaths (dag : List DAGGate) (edge : BranchEdge) (v : Nat) : List (Nat × Dyad) → Nat
  | [] => 0
  | (r, _) :: rest => branchPathsTo dag edge v r + sumBranchRootPaths dag edge v rest

/-- Number of root queries in `qs` that have at least one active path under `edge` down to `v`. -/
def activeRootCount (dag : List DAGGate) (edge : BranchEdge) (v : Nat) : List (Nat × Dyad) → Nat
  | [] => 0
  | (r, _) :: rest => (if 0 < branchPathsTo dag edge v r then 1 else 0) + activeRootCount dag edge v rest

theorem activeRootCount_le_length (dag : List DAGGate) (edge : BranchEdge) (v : Nat) :
    ∀ qs : List (Nat × Dyad), activeRootCount dag edge v qs ≤ qs.length
  | [] => Nat.le_refl 0
  | (r, _) :: rest => by
    unfold activeRootCount; simp only [List.length_cons]
    have ih := activeRootCount_le_length dag edge v rest
    by_cases h : 0 < branchPathsTo dag edge v r <;> simp [h] <;> omega

theorem sumBranchRootPaths_le_activeRootCount_mul_two_pow {dag : List DAGGate} (hwf : DAGWF dag)
    (edge : BranchEdge) (v d : Nat) :
    ∀ qs : List (Nat × Dyad), QueriesValid dag.length qs →
      (∀ q ∈ qs, branchSplitDepth dag edge v q.1 ≤ d) →
      sumBranchRootPaths dag edge v qs ≤ activeRootCount dag edge v qs * 2 ^ d
  | [], _, _ => Nat.zero_le _
  | (r, x) :: rest, ⟨hr, _, hrest⟩, hd => by
    unfold sumBranchRootPaths activeRootCount
    have ih := sumBranchRootPaths_le_activeRootCount_mul_two_pow hwf edge v d rest hrest
      (fun q hq => hd q (List.Mem.tail _ hq))
    have hp := branchPathsTo_le_two_pow_depth hwf edge v (r + 1) r hr (Nat.lt_succ_self r)
    change branchPathsTo dag edge v r ≤ 2 ^ branchSplitDepth dag edge v r at hp
    have hpow : 2 ^ branchSplitDepth dag edge v r ≤ 2 ^ d :=
      nat_pow_mono_exp (by omega) (hd (r, x) (List.Mem.head _))
    by_cases hpos : 0 < branchPathsTo dag edge v r
    · simp only [hpos, ite_true, Nat.add_mul, Nat.one_mul]; omega
    · simp only [hpos, ite_false, Nat.zero_add]; omega

theorem runDAGQueriesCrossLog_width_le_sumActiveCrossPaths {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState) (v : Nat),
      v < dag.length → QueriesValid dag.length qs → CacheSound dag st.cache → CacheNoDup st.cache →
      let res := runDAGQueriesCrossLog dag C0 st qs
      (res.state.cache v).length - (st.cache v).length ≤
        sumBranchRootPaths dag res.state.activeCrossEdge v qs := by
  intro qs
  induction qs with
  | nil => intro _ _ _ _ _ _; dsimp only [runDAGQueriesCrossLog, sumBranchRootPaths]; omega
  | cons q rest ih =>
    rcases q with ⟨r, x⟩
    intro st v hv ⟨hr, hx, hrest⟩ hc hnd
    unfold runDAGQueriesCrossLog sumBranchRootPaths; dsimp only
    have h1 := evalGateCrossLog_width_delta_le_activeCrossPathsTo hwf C0 (r + 1) st r v x hr (Nat.lt_succ_self r) hv hx hc hnd
    have heq1 := evalGateCrossLog_eq_evalGate dag C0 (r + 1) st r x
    have hsp1 := evalGate_spec hwf C0 (r + 1) st.cache r x hr (Nat.lt_succ_self r) hx hc hnd
    generalize hr1eq : evalGateCrossLog dag C0 (r + 1) st r x = r1 at h1 heq1 ⊢
    have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
    have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
    have h2 := ih r1.state v hv hrest hc1 hnd1
    have hm := (runDAGQueriesCrossLog_edgesMono dag C0 rest r1.state).2.1
    have hp_mono : activeCrossPathsTo dag r1.state.activeCrossEdge v r ≤
        activeCrossPathsTo dag (runDAGQueriesCrossLog dag C0 r1.state rest).state.activeCrossEdge v r :=
      branchPathsTo_mono_edge hwf hm v (r + 1) r hr (Nat.lt_succ_self r)
    have hmono1 : (st.cache v).length ≤ (r1.state.cache v).length := by
      rw [heq1.2.2.1]; exact hsp1.2.2.2.2.1 v
    unfold activeCrossPathsTo at h1 hp_mono
    omega

theorem runDAGQueriesCrossLog_nonShielded_le_sumStrictCrossPaths {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState) (v : Nat),
      v < dag.length → QueriesValid dag.length qs → CacheSound dag st.cache → CacheNoDup st.cache →
      let res := runDAGQueriesCrossLog dag C0 st qs
      nonShieldedWidth dag res.state.cache v - nonShieldedWidth dag st.cache v ≤
        sumBranchRootPaths dag res.state.strictCrossEdge v qs := by
  intro qs
  induction qs with
  | nil => intro _ _ _ _ _ _; dsimp only [runDAGQueriesCrossLog, sumBranchRootPaths]; omega
  | cons q rest ih =>
    rcases q with ⟨r, x⟩
    intro st v hv ⟨hr, hx, hrest⟩ hc hnd
    unfold runDAGQueriesCrossLog sumBranchRootPaths; dsimp only
    have h1 := evalGateCrossLog_nonShielded_delta_le_strictCrossPathsTo hwf C0 (r + 1) st r v x hr (Nat.lt_succ_self r) hv hx hc hnd
    have heq1 := evalGateCrossLog_eq_evalGate dag C0 (r + 1) st r x
    have hsp1 := evalGate_spec hwf C0 (r + 1) st.cache r x hr (Nat.lt_succ_self r) hx hc hnd
    generalize hr1eq : evalGateCrossLog dag C0 (r + 1) st r x = r1 at h1 heq1 ⊢
    have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
    have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
    have h2 := ih r1.state v hv hrest hc1 hnd1
    have hm := (runDAGQueriesCrossLog_edgesMono dag C0 rest r1.state).2.2
    have hp_mono : branchPathsTo dag r1.state.strictCrossEdge v r ≤
        branchPathsTo dag (runDAGQueriesCrossLog dag C0 r1.state rest).state.strictCrossEdge v r :=
      branchPathsTo_mono_edge hwf hm v (r + 1) r hr (Nat.lt_succ_self r)
    have hns_mono1 : nonShieldedWidth dag st.cache v ≤ nonShieldedWidth dag r1.state.cache v := by
      have hsub1 : CacheSub st.cache r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.1
      have hnd_f : ((st.cache v).filter (fun pc => !(isShieldedPiece dag v pc))).Nodup :=
        nodup_filter _ (hnd v)
      exact nodup_length_le_of_subset _ _ hnd_f (fun pc hmem => by
        rw [List.mem_filter] at hmem ⊢
        exact ⟨hsub1 v pc hmem.1, hmem.2⟩)
    omega


-- =============================================================================
-- SECTION 1: Per-Query 1Q Active-Crossing Engine (`runDAGQueries1QLog`),
--            Exact 5-Tier Monotone Hierarchy, & Per-Query Width Conservation
-- =============================================================================

/-- Pointwise union of two branch-indexed edge tables. -/
def unionBranchEdge (e1 e2 : BranchEdge) : BranchEdge :=
  fun p br c => e1 p br c || e2 p br c

theorem branchEdgeMono_union_left (e1 e2 : BranchEdge) :
    BranchEdgeMono e1 (unionBranchEdge e1 e2) := by
  intro p br c h; unfold unionBranchEdge; rw [h]; rfl

theorem branchEdgeMono_union_right (e1 e2 : BranchEdge) :
    BranchEdgeMono e2 (unionBranchEdge e1 e2) := by
  intro p br c h; unfold unionBranchEdge; rw [h]; exact Bool.or_true _

theorem branchEdgeMono_union_lub {e1 e2 e : BranchEdge}
    (h1 : BranchEdgeMono e1 e) (h2 : BranchEdgeMono e2 e) :
    BranchEdgeMono (unionBranchEdge e1 e2) e := by
  intro p br c h; unfold unionBranchEdge at h
  cases h1c : e1 p br c with
  | true => exact h1 p br c h1c
  | false =>
    rw [h1c, Bool.false_or] at h
    exact h2 p br c h

theorem unionBranchEdge_false_of_both {e1 e2 : BranchEdge} {p : Nat} {br : Bool} {c : Nat}
    (h1 : e1 p br c = false) (h2 : e2 p br c = false) :
    unionBranchEdge e1 e2 p br c = false := by
  unfold unionBranchEdge; rw [h1, h2]; rfl

/-- Per-query trace recording a SINGLE root query's fresh branch-indexed edge tables
    (started from `emptyBranchEdge` while keeping the live online `DAGCache` across queries!). -/
structure PerQueryTrace where
  root          : Nat
  probe         : Dyad
  actEdge1Q     : BranchEdge
  activeCross1Q : BranchEdge
  strictCross1Q : BranchEdge

/-- Combined batch result tracking BOTH the cumulative edge tables (`state`) AND every
    individual root query's fresh edge trace (`perQueryLogs`). -/
structure PerQueryBatchRes where
  outputs      : List Dyad
  state        : CrossQueryState
  perQueryLogs : List PerQueryTrace
  totalMisses  : Nat
  totalCalls   : Nat
  totalRamOps  : Nat

def unionCrossState (st qState : CrossQueryState) : CrossQueryState :=
  ⟨qState.cache,
   unionBranchEdge st.actEdge qState.actEdge,
   unionBranchEdge st.activeCrossEdge qState.activeCrossEdge,
   unionBranchEdge st.strictCrossEdge qState.strictCrossEdge⟩

/-- Per-query instrumented `CompDAG` batch runner:
    - Evaluates each query `(r, x)` on the live shared `st.cache`, starting from FRESH
      `emptyBranchEdge` tables to record exact single-query `actEdge1Q`, `activeCross1Q`,
      and `strictCross1Q`;
    - Unions each query's edge tables into the cumulative `CrossQueryState`;
    - Bit-for-bit identical in `outputs`, `state.cache`, `totalMisses`, `totalCalls`,
      and `totalRamOps` to core `runDAGQueries` (`∅` postulates!). -/
def runDAGQueries1QLog (dag : List DAGGate) (C0 : Nat) :
    CrossQueryState → List (Nat × Dyad) → PerQueryBatchRes
  | st, [] => ⟨[], st, [], 0, 0, 0⟩
  | st, (r, x) :: rest =>
    let stFresh : CrossQueryState := ⟨st.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩
    let r1 := evalGateCrossLog dag C0 (r + 1) stFresh r x
    let qLog : PerQueryTrace := ⟨r, x, r1.state.actEdge, r1.state.activeCrossEdge, r1.state.strictCrossEdge⟩
    let stNext := unionCrossState st r1.state
    let r2 := runDAGQueries1QLog dag C0 stNext rest
    ⟨r1.out :: r2.outputs, r2.state, qLog :: r2.perQueryLogs,
     r1.misses + r2.totalMisses, r1.calls + r2.totalCalls, r1.ramOps + r2.totalRamOps⟩

/-- Exact zero-overhead observational parity between `runDAGQueries1QLog` and `runDAGQueries` (`∅` postulates!). -/
theorem runDAGQueries1QLog_eq_runDAGQueries (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      let r1Q := runDAGQueries1QLog dag C0 st qs
      let rE := runDAGQueries dag C0 st.cache qs
      r1Q.outputs = rE.outputs ∧ r1Q.state.cache = rE.cache ∧
      r1Q.totalMisses = rE.totalMisses ∧ r1Q.totalCalls = rE.totalCalls ∧ r1Q.totalRamOps = rE.totalRamOps := by
  intro qs
  induction qs with
  | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons q rest ih =>
    rcases q with ⟨r, x⟩
    intro st
    unfold runDAGQueries1QLog runDAGQueries; dsimp only [unionCrossState]
    let stFresh : CrossQueryState := ⟨st.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩
    have h1 := evalGateCrossLog_eq_evalGate dag C0 (r + 1) stFresh r x
    dsimp only [stFresh] at h1
    rcases h1 with ⟨_, ho1, hc1, hm1, hcl1, hr1⟩
    have h2 := ih (unionCrossState st (evalGateCrossLog dag C0 (r + 1) stFresh r x).state)
    dsimp only [unionCrossState, stFresh] at h2
    rcases h2 with ⟨ho2, hc2, hm2, hcl2, hr2⟩
    rw [ho2, hc2, hm2, hcl2, hr2, ho1, hc1, hm1, hcl1, hr1]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem runDAGQueries1QLog_perQueryLogs_length (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      (runDAGQueries1QLog dag C0 st qs).perQueryLogs.length = qs.length
  | [], _ => rfl
  | (_, _) :: rest, st => by
    unfold runDAGQueries1QLog; dsimp only [List.length_cons]
    rw [runDAGQueries1QLog_perQueryLogs_length dag C0 rest _]

theorem crossEdgesMono_unionCrossState_left (st qState : CrossQueryState) :
    CrossEdgesMono st (unionCrossState st qState) :=
  ⟨branchEdgeMono_union_left _ _, branchEdgeMono_union_left _ _, branchEdgeMono_union_left _ _⟩

theorem crossEdgesMono_unionCrossState_right (st qState : CrossQueryState) :
    CrossEdgesMono qState (unionCrossState st qState) :=
  ⟨branchEdgeMono_union_right _ _, branchEdgeMono_union_right _ _, branchEdgeMono_union_right _ _⟩

theorem runDAGQueries1QLog_edgesMono (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      CrossEdgesMono st (runDAGQueries1QLog dag C0 st qs).state
  | [], st => crossEdgesMono_refl st
  | (_, _) :: rest, st => by
    unfold runDAGQueries1QLog; dsimp only
    exact crossEdgesMono_trans (crossEdgesMono_unionCrossState_left st _)
      (runDAGQueries1QLog_edgesMono dag C0 rest _)

theorem crossEdgeHierarchy_union {dag : List DAGGate} {s1 s2 : CrossQueryState}
    (h1 : CrossEdgeHierarchy dag s1) (h2 : CrossEdgeHierarchy dag s2) :
    CrossEdgeHierarchy dag (unionCrossState s1 s2) := by
  unfold unionCrossState CrossEdgeHierarchy; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact branchEdgeMono_union_lub
      (branchEdgeMono_trans h1.1 (branchEdgeMono_union_left _ _))
      (branchEdgeMono_trans h2.1 (branchEdgeMono_union_right _ _))
  · exact branchEdgeMono_union_lub
      (branchEdgeMono_trans h1.2.1 (branchEdgeMono_union_left _ _))
      (branchEdgeMono_trans h2.2.1 (branchEdgeMono_union_right _ _))
  · exact branchEdgeMono_union_lub h1.2.2 h2.2.2

/-- Full 5-tier edge containment invariant for `runDAGQueries1QLog`:
    both cumulative `CrossEdgeHierarchy` AND per-query containment inside cumulative edges! -/
theorem runDAGQueries1QLog_hierarchy (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      CrossEdgeHierarchy dag st →
      let res := runDAGQueries1QLog dag C0 st qs
      CrossEdgeHierarchy dag res.state ∧
      (∀ qLog ∈ res.perQueryLogs,
        BranchEdgeMono qLog.strictCross1Q qLog.activeCross1Q ∧
        BranchEdgeMono qLog.activeCross1Q qLog.actEdge1Q ∧
        BranchEdgeMono qLog.actEdge1Q (staticEdge dag) ∧
        BranchEdgeMono qLog.strictCross1Q res.state.strictCrossEdge ∧
        BranchEdgeMono qLog.activeCross1Q res.state.activeCrossEdge ∧
        BranchEdgeMono qLog.actEdge1Q res.state.actEdge) := by
  intro qs
  induction qs with
  | nil =>
    intro st hh
    exact ⟨hh, fun _ h => by cases h⟩
  | cons q rest ih =>
    rcases q with ⟨r, x⟩
    intro st hh
    unfold runDAGQueries1QLog; dsimp only
    let stFresh : CrossQueryState := ⟨st.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩
    have hhFresh : CrossEdgeHierarchy dag stFresh :=
      ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    have hh1 := evalGateCrossLog_hierarchy dag C0 (r + 1) stFresh r x hhFresh
    have hhNext := crossEdgeHierarchy_union hh hh1
    have hrest := ih (unionCrossState st (evalGateCrossLog dag C0 (r + 1) stFresh r x).state) hhNext
    refine ⟨hrest.1, ?_⟩
    intro qLog hmem
    cases hmem with
    | head =>
      have hmono := runDAGQueries1QLog_edgesMono dag C0 rest
        (unionCrossState st (evalGateCrossLog dag C0 (r + 1) stFresh r x).state)
      have hmr := crossEdgesMono_unionCrossState_right st (evalGateCrossLog dag C0 (r + 1) stFresh r x).state
      have htot := crossEdgesMono_trans hmr hmono
      exact ⟨hh1.1, hh1.2.1, hh1.2.2, htot.2.2, htot.2.1, htot.1⟩
    | tail _ ht => exact hrest.2 qLog ht

theorem runDAGQueries1QLog_roots_valid (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      QueriesValid dag.length qs →
      ∀ qLog ∈ (runDAGQueries1QLog dag C0 st qs).perQueryLogs, qLog.root < dag.length
  | [], _, _, _, hm => by cases hm
  | (_, _) :: rest, st, ⟨hr, _, hrest⟩, qLog, hm => by
    unfold runDAGQueries1QLog at hm; dsimp only at hm
    cases hm with
    | head => exact hr
    | tail _ ht => exact runDAGQueries1QLog_roots_valid dag C0 rest _ hrest qLog ht

/-- Per-query active-crossing depth metrics (`Tier 1` & `Tier 2` of the 5-tier hierarchy!). -/
def strictActiveCrossDepth1Q (dag : List DAGGate) (qLog : PerQueryTrace) (v : Nat) : Nat :=
  strictActiveCrossDepth dag qLog.strictCross1Q v qLog.root

def activeCrossDepth1Q (dag : List DAGGate) (qLog : PerQueryTrace) (v : Nat) : Nat :=
  activeCrossDepth dag qLog.activeCross1Q v qLog.root

def maxActiveCrossDepth1Q (dag : List DAGGate) (v : Nat) : List PerQueryTrace → Nat
  | [] => 0
  | qLog :: rest => Nat.max (activeCrossDepth1Q dag qLog v) (maxActiveCrossDepth1Q dag v rest)

def maxStrictActiveCrossDepth1Q (dag : List DAGGate) (v : Nat) : List PerQueryTrace → Nat
  | [] => 0
  | qLog :: rest => Nat.max (strictActiveCrossDepth1Q dag qLog v) (maxStrictActiveCrossDepth1Q dag v rest)

theorem activeCrossDepth1Q_le_max (dag : List DAGGate) (v : Nat) :
    ∀ (qLogs : List PerQueryTrace) (qLog : PerQueryTrace),
      qLog ∈ qLogs → activeCrossDepth1Q dag qLog v ≤ maxActiveCrossDepth1Q dag v qLogs
  | [], _, hm => by cases hm
  | q :: rest, qLog, hm => by
    unfold maxActiveCrossDepth1Q
    cases hm with
    | head => exact Nat.le_max_left _ _
    | tail _ ht => exact Nat.le_trans (activeCrossDepth1Q_le_max dag v rest qLog ht) (Nat.le_max_right _ _)

theorem maxActiveCrossDepth1Q_le_of_all (dag : List DAGGate) (v d : Nat) :
    ∀ qLogs : List PerQueryTrace,
      (∀ qLog ∈ qLogs, activeCrossDepth1Q dag qLog v ≤ d) →
      maxActiveCrossDepth1Q dag v qLogs ≤ d
  | [], _ => Nat.zero_le d
  | q :: rest, hall => by
    unfold maxActiveCrossDepth1Q
    exact Nat.max_le.mpr ⟨hall q (List.Mem.head _),
      maxActiveCrossDepth1Q_le_of_all dag v d rest (fun q' hq' => hall q' (List.Mem.tail _ hq'))⟩

/-- **EXACT 5-TIER MONOTONE DEPTH HIERARCHY THEOREM**:
    For EVERY well-formed `CompDAG`, EVERY valid query batch `qs`, EVERY query log
    `qLog ∈ res.perQueryLogs`, and EVERY target gate `v`:
    `strictActiveCrossDepth1Q ≤ activeCrossDepth1Q ≤ activeCrossDepth ≤ splitDepth ≤ staticDiamondDepth`! -/
theorem theorem_five_tier_depth_hierarchy {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs) :
    let res := runDAGQueries1QLog dag C0 emptyCrossState qs
    ∀ qLog ∈ res.perQueryLogs, ∀ v : Nat,
      strictActiveCrossDepth1Q dag qLog v ≤ activeCrossDepth1Q dag qLog v ∧
      activeCrossDepth1Q dag qLog v ≤ activeCrossDepth dag res.state.activeCrossEdge v qLog.root ∧
      activeCrossDepth dag res.state.activeCrossEdge v qLog.root ≤ splitDepth dag res.state.actEdge v qLog.root ∧
      splitDepth dag res.state.actEdge v qLog.root ≤ staticDiamondDepth dag v qLog.root := by
  dsimp only
  have hh := runDAGQueries1QLog_hierarchy dag C0 qs emptyCrossState (crossEdgeHierarchy_empty dag)
  have hval := runDAGQueries1QLog_roots_valid dag C0 qs emptyCrossState hq
  intro qLog hmem v
  have hr := hval qLog hmem
  have hqH := hh.2 qLog hmem
  exact ⟨branchSplitDepth_mono_edge hwf hqH.1 v (qLog.root + 1) qLog.root hr (Nat.lt_succ_self _),
         branchSplitDepth_mono_edge hwf hqH.2.2.2.2.1 v (qLog.root + 1) qLog.root hr (Nat.lt_succ_self _),
         branchSplitDepth_mono_edge hwf hh.1.2.1 v (qLog.root + 1) qLog.root hr (Nat.lt_succ_self _),
         branchSplitDepth_mono_edge hwf hh.1.2.2 v (qLog.root + 1) qLog.root hr (Nat.lt_succ_self _)⟩

/-- Per-query path, exponential-ceiling, and active-root counters. -/
def sum1QActiveCrossPaths (dag : List DAGGate) (v : Nat) : List PerQueryTrace → Nat
  | [] => 0
  | qLog :: rest => activeCrossPathsTo dag qLog.activeCross1Q v qLog.root + sum1QActiveCrossPaths dag v rest

def sum1QStrictCrossPaths (dag : List DAGGate) (v : Nat) : List PerQueryTrace → Nat
  | [] => 0
  | qLog :: rest => branchPathsTo dag qLog.strictCross1Q v qLog.root + sum1QStrictCrossPaths dag v rest

def sum1QTwoPowDepth (dag : List DAGGate) (v : Nat) : List PerQueryTrace → Nat
  | [] => 0
  | qLog :: rest =>
    (if 0 < activeCrossPathsTo dag qLog.activeCross1Q v qLog.root then 2 ^ activeCrossDepth1Q dag qLog v else 0) +
    sum1QTwoPowDepth dag v rest

def sum1QTwoPowDepthAll (dag : List DAGGate) (v : Nat) : List PerQueryTrace → Nat
  | [] => 0
  | qLog :: rest => 2 ^ activeCrossDepth1Q dag qLog v + sum1QTwoPowDepthAll dag v rest

def activeRootCount1Q (dag : List DAGGate) (v : Nat) : List PerQueryTrace → Nat
  | [] => 0
  | qLog :: rest =>
    (if 0 < activeCrossPathsTo dag qLog.activeCross1Q v qLog.root then 1 else 0) +
    activeRootCount1Q dag v rest

theorem activeRootCount1Q_le_length (dag : List DAGGate) (v : Nat) :
    ∀ qLogs : List PerQueryTrace, activeRootCount1Q dag v qLogs ≤ qLogs.length
  | [] => Nat.le_refl 0
  | qLog :: rest => by
    unfold activeRootCount1Q; simp only [List.length_cons]
    have ih := activeRootCount1Q_le_length dag v rest
    by_cases h : 0 < activeCrossPathsTo dag qLog.activeCross1Q v qLog.root <;> simp [h] <;> omega

theorem sum1QActiveCrossPaths_le_twoPow {dag : List DAGGate} (hwf : DAGWF dag) (v : Nat) :
    ∀ qLogs : List PerQueryTrace,
      (∀ qLog ∈ qLogs, qLog.root < dag.length) →
      sum1QActiveCrossPaths dag v qLogs ≤ sum1QTwoPowDepth dag v qLogs ∧
      sum1QTwoPowDepth dag v qLogs ≤ sum1QTwoPowDepthAll dag v qLogs
  | [], _ => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | qLog :: rest, hval => by
    have ih := sum1QActiveCrossPaths_le_twoPow hwf v rest (fun q hq => hval q (List.Mem.tail _ hq))
    have hr := hval qLog (List.Mem.head _)
    have hp := branchPathsTo_le_two_pow_depth hwf qLog.activeCross1Q v (qLog.root + 1) qLog.root hr (Nat.lt_succ_self _)
    change activeCrossPathsTo dag qLog.activeCross1Q v qLog.root ≤ 2 ^ activeCrossDepth1Q dag qLog v at hp
    unfold sum1QActiveCrossPaths sum1QTwoPowDepth sum1QTwoPowDepthAll
    by_cases hpos : 0 < activeCrossPathsTo dag qLog.activeCross1Q v qLog.root
    · simp only [hpos, ite_true]; exact ⟨by omega, by omega⟩
    · simp only [hpos, ite_false]; exact ⟨by omega, by omega⟩

theorem sum1QTwoPowDepth_le_activeRootCount1Q_mul {dag : List DAGGate} (v d : Nat) :
    ∀ qLogs : List PerQueryTrace,
      (∀ qLog ∈ qLogs, activeCrossDepth1Q dag qLog v ≤ d) →
      sum1QTwoPowDepth dag v qLogs ≤ activeRootCount1Q dag v qLogs * 2 ^ d
  | [], _ => Nat.zero_le _
  | qLog :: rest, hd => by
    have ih := sum1QTwoPowDepth_le_activeRootCount1Q_mul v d rest (fun q hq => hd q (List.Mem.tail _ hq))
    have hpow : 2 ^ activeCrossDepth1Q dag qLog v ≤ 2 ^ d :=
      nat_pow_mono_exp (by omega) (hd qLog (List.Mem.head _))
    unfold sum1QTwoPowDepth activeRootCount1Q
    by_cases hpos : 0 < activeCrossPathsTo dag qLog.activeCross1Q v qLog.root
    · simp only [hpos, ite_true, Nat.add_mul, Nat.one_mul]; omega
    · simp only [hpos, ite_false, Nat.zero_add]; omega

theorem sum1QStrictCrossPaths_le_length_mul {dag : List DAGGate} (hwf : DAGWF dag) (v d_s : Nat) :
    ∀ qLogs : List PerQueryTrace,
      (∀ qLog ∈ qLogs, qLog.root < dag.length) →
      (∀ qLog ∈ qLogs, strictActiveCrossDepth1Q dag qLog v ≤ d_s) →
      sum1QStrictCrossPaths dag v qLogs ≤ qLogs.length * 2 ^ d_s
  | [], _, _ => Nat.zero_le _
  | qLog :: rest, hval, hds => by
    have ih := sum1QStrictCrossPaths_le_length_mul hwf v d_s rest
      (fun q hq => hval q (List.Mem.tail _ hq)) (fun q hq => hds q (List.Mem.tail _ hq))
    have hr := hval qLog (List.Mem.head _)
    have hp := branchPathsTo_le_two_pow_depth hwf qLog.strictCross1Q v (qLog.root + 1) qLog.root hr (Nat.lt_succ_self _)
    change branchPathsTo dag qLog.strictCross1Q v qLog.root ≤ 2 ^ strictActiveCrossDepth1Q dag qLog v at hp
    have hpow : 2 ^ strictActiveCrossDepth1Q dag qLog v ≤ 2 ^ d_s :=
      nat_pow_mono_exp (by omega) (hds qLog (List.Mem.head _))
    unfold sum1QStrictCrossPaths; simp only [List.length_cons, Nat.succ_mul]; omega

/-- **EXACT PER-QUERY WIDTH CONSERVATION THEOREM**:
    For ANY `DAGWF` `CompDAG`, ANY valid query batch `qs`, and ANY gate `v < S`:
    `(res.state.cache v).length - (st.cache v).length ≤ sum1QActiveCrossPaths dag res.perQueryLogs v`!
    Strictly sharper than cumulative `sumBranchRootPaths`: cross-query edge unions NEVER inflate this bound! -/
theorem runDAGQueries1QLog_width_le_sum1QActiveCrossPaths {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState) (v : Nat),
      v < dag.length → QueriesValid dag.length qs → CacheSound dag st.cache → CacheNoDup st.cache →
      let res := runDAGQueries1QLog dag C0 st qs
      (res.state.cache v).length - (st.cache v).length ≤ sum1QActiveCrossPaths dag v res.perQueryLogs := by
  intro qs
  induction qs with
  | nil => intro _ _ _ _ _ _; dsimp only [runDAGQueries1QLog, sum1QActiveCrossPaths]; omega
  | cons q rest ih =>
    rcases q with ⟨r, x⟩
    intro st v hv ⟨hr, hx, hrest⟩ hc hnd
    unfold runDAGQueries1QLog; dsimp only [sum1QActiveCrossPaths]
    let stFresh : CrossQueryState := ⟨st.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩
    have h1 := evalGateCrossLog_width_delta_le_activeCrossPathsTo hwf C0 (r + 1) stFresh r v x
      hr (Nat.lt_succ_self r) hv hx hc hnd
    have heq1 := evalGateCrossLog_eq_evalGate dag C0 (r + 1) stFresh r x
    have hsp1 := evalGate_spec hwf C0 (r + 1) st.cache r x hr (Nat.lt_succ_self r) hx hc hnd
    dsimp only [stFresh] at h1 heq1
    generalize hr1eq : evalGateCrossLog dag C0 (r + 1) ⟨st.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩ r x = r1 at h1 heq1 ⊢
    have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
    have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
    have h2 := ih (unionCrossState st r1.state) v hv hrest hc1 hnd1
    dsimp only [unionCrossState] at h2 ⊢
    have hmono1 : (st.cache v).length ≤ (r1.state.cache v).length := by
      rw [heq1.2.2.1]; exact hsp1.2.2.2.2.1 v
    omega

/-- **EXACT STRICT PER-QUERY NON-SHIELDED WIDTH CONSERVATION THEOREM**! -/
theorem runDAGQueries1QLog_nonShielded_le_sum1QStrictCrossPaths {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState) (v : Nat),
      v < dag.length → QueriesValid dag.length qs → CacheSound dag st.cache → CacheNoDup st.cache →
      let res := runDAGQueries1QLog dag C0 st qs
      nonShieldedWidth dag res.state.cache v - nonShieldedWidth dag st.cache v ≤
        sum1QStrictCrossPaths dag v res.perQueryLogs := by
  intro qs
  induction qs with
  | nil => intro _ _ _ _ _ _; dsimp only [runDAGQueries1QLog, sum1QStrictCrossPaths]; omega
  | cons q rest ih =>
    rcases q with ⟨r, x⟩
    intro st v hv ⟨hr, hx, hrest⟩ hc hnd
    unfold runDAGQueries1QLog; dsimp only [sum1QStrictCrossPaths]
    let stFresh : CrossQueryState := ⟨st.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩
    have h1 := evalGateCrossLog_nonShielded_delta_le_strictCrossPathsTo hwf C0 (r + 1) stFresh r v x
      hr (Nat.lt_succ_self r) hv hx hc hnd
    have heq1 := evalGateCrossLog_eq_evalGate dag C0 (r + 1) stFresh r x
    have hsp1 := evalGate_spec hwf C0 (r + 1) st.cache r x hr (Nat.lt_succ_self r) hx hc hnd
    dsimp only [stFresh] at h1 heq1
    generalize hr1eq : evalGateCrossLog dag C0 (r + 1) ⟨st.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩ r x = r1 at h1 heq1 ⊢
    have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
    have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
    have h2 := ih (unionCrossState st r1.state) v hv hrest hc1 hnd1
    dsimp only [unionCrossState] at h2 ⊢
    have hns_mono1 : nonShieldedWidth dag st.cache v ≤ nonShieldedWidth dag r1.state.cache v := by
      have hsub1 : CacheSub st.cache r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.1
      have hnd_f : ((st.cache v).filter (fun pc => !(isShieldedPiece dag v pc))).Nodup :=
        nodup_filter _ (hnd v)
      exact nodup_length_le_of_subset _ _ hnd_f (fun pc hmem => by
        rw [List.mem_filter] at hmem ⊢
        exact ⟨hsub1 v pc hmem.1, hmem.2⟩)
    omega

-- =============================================================================
-- SECTION 2: THEOREM 1 — UNSHIELDED `SamePieceMergedDiamondDAG k` COLLAPSE
--            (`2^k` Unshielded Static Paths, ZERO `.lift`/`.bfBridge` Shielding,
--             `splitDepth = k`, YET `activeCrossDepth1Q = activeCrossDepth = 0`,
--             `maxWidth ≤ 2`, `totalMisses ≤ 2*(k+1)`)
-- =============================================================================

/-- `k`-level **100% UNSHIELDED** `SamePieceMerged` Diamond `CompDAG` (`k + 1` gates):
    - Gate `0`: `.genX` (pure non-linear Thompson-`F` generator: `x/2` on `(0, 2]`, `x - 1` on `(2, ∞)`);
    - Gate `j + 1` (`0 ≤ j < k`): `.cat j j` (unshielded squaring diamond doubling static paths!).
    Contains ZERO `.lift`, ZERO `.bfBridge`, ZERO `.nbBridge`, ZERO `.id`!
    Root = `k`, Leaf = `0`, exact static paths = `2 ^ k`, `staticDiamondDepth = k`. -/
def samePieceMergedGate (i : Nat) : DAGGate :=
  if i = 0 then .genX else .cat (i - 1) (i - 1)

def samePieceMergedDiamondDAG (k : Nat) : List DAGGate :=
  buildList samePieceMergedGate (k + 1)

theorem samePieceMergedDiamondDAG_length (k : Nat) : (samePieceMergedDiamondDAG k).length = k + 1 :=
  buildList_length samePieceMergedGate (k + 1)

theorem samePieceMergedDiamondDAG_getD (k i : Nat) (hi : i < k + 1) :
    (samePieceMergedDiamondDAG k).getD i .id = samePieceMergedGate i :=
  buildList_getD samePieceMergedGate .id (k + 1) i hi

theorem samePieceMergedDiamondDAG_wf (k : Nat) : DAGWF (samePieceMergedDiamondDAG k) := by
  intro i hi
  rw [samePieceMergedDiamondDAG_length] at hi
  rw [samePieceMergedDiamondDAG_getD k i hi]
  unfold samePieceMergedGate
  by_cases h0 : i = 0
  · simp [h0]
  · simp only [h0, ite_false]; exact ⟨by omega, by omega⟩

theorem samePieceMergedDiamondDAG_gate_zero (k : Nat) :
    (samePieceMergedDiamondDAG k).getD 0 .id = .genX := by
  rw [samePieceMergedDiamondDAG_getD k 0 (by omega)]; rfl

theorem samePieceMergedDiamondDAG_gate_succ (k j : Nat) (hj : j < k) :
    (samePieceMergedDiamondDAG k).getD (j + 1) .id = .cat j j := by
  rw [samePieceMergedDiamondDAG_getD k (j + 1) (by omega)]; rfl

/-- **100% UNSHIELDED**: NO gate call on `samePieceMergedDiamondDAG k` is ever `LiftShielded` or `BFContracted`! -/
theorem samePieceMergedDiamondDAG_unshielded (k c : Nat) (y : Dyad) :
    isShieldedGateCall (samePieceMergedDiamondDAG k) c y = false := by
  unfold isShieldedGateCall
  by_cases hc : c < k + 1
  · rw [samePieceMergedDiamondDAG_getD k c hc]; unfold samePieceMergedGate
    by_cases h0 : c = 0 <;> simp [h0]
  · have hge : (samePieceMergedDiamondDAG k).length ≤ c := by rw [samePieceMergedDiamondDAG_length]; omega
    have hdef : (samePieceMergedDiamondDAG k).getD c .id = .id := by
      simp [List.getD, List.getElem?_eq_none hge]
    rw [hdef]

/-- Exact static path count `2 ^ j` and `staticDiamondDepth = j` for `samePieceMergedDiamondDAG k`
    under ANY edge table containing all `k` diamond pairs `(i+1, false, i)` and `(i+1, true, i)`! -/
theorem samePieceMerged_fullEdge_paths_and_depth (k : Nat) {e : BranchEdge}
    (hfull : ∀ i, i < k → e (i + 1) false i = true ∧ e (i + 1) true i = true) :
    ∀ j, j ≤ k →
      branchPathsTo (samePieceMergedDiamondDAG k) e 0 j = 2 ^ j ∧
      branchSplitDepth (samePieceMergedDiamondDAG k) e 0 j = j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro hmk
    have hwf := samePieceMergedDiamondDAG_wf k
    have hlen := samePieceMergedDiamondDAG_length k
    rcases ih (by omega) with ⟨ihp, ihd⟩
    have hg := samePieceMergedDiamondDAG_gate_succ k m (by omega)
    rcases hfull m (by omega) with ⟨hL, hR⟩
    have h2pos : 0 < 2 ^ m := Nat.one_le_pow m 2 (by decide)
    constructor
    · unfold branchPathsTo branchPathsToAux
      simp only [show m + 1 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg, hL, hR, ite_true]
      rw [branchPathsTo_eq_of_lt_fuel hwf e (by rw [hlen]; omega) (by omega)]
      change branchPathsTo (samePieceMergedDiamondDAG k) e 0 m +
             branchPathsTo (samePieceMergedDiamondDAG k) e 0 m = 2 ^ (m + 1)
      rw [ihp, Nat.pow_succ]; omega
    · unfold branchSplitDepth branchSplitDepthAux
      simp only [show m + 1 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg, hL, hR, ite_true]
      rw [branchPathsTo_eq_of_lt_fuel hwf e (by rw [hlen]; omega) (by omega)]
      rw [branchSplitDepth_eq_of_lt_fuel hwf e (by rw [hlen]; omega) (by omega)]
      change (if branchPathsTo (samePieceMergedDiamondDAG k) e 0 m > 0 &&
                 branchPathsTo (samePieceMergedDiamondDAG k) e 0 m > 0
              then 1 + Nat.max (branchSplitDepth (samePieceMergedDiamondDAG k) e 0 m)
                               (branchSplitDepth (samePieceMergedDiamondDAG k) e 0 m)
              else _) = m + 1
      rw [ihp, ihd]
      simp only [h2pos, decide_true, Bool.and_self, ite_true, Nat.max_self]; omega

theorem samePieceMergedDiamondDAG_staticPaths_and_depth (k : Nat) :
    staticPathsTo (samePieceMergedDiamondDAG k) 0 k = 2 ^ k ∧
    staticDiamondDepth (samePieceMergedDiamondDAG k) 0 k = k := by
  refine samePieceMerged_fullEdge_paths_and_depth k ?_ k (Nat.le_refl k)
  intro i hi
  have hg := samePieceMergedDiamondDAG_gate_succ k i hi
  constructor
  · unfold staticEdge; rw [hg]; simp only [Bool.false_eq_true, ite_false]; exact nat_beq_self i
  · unfold staticEdge; rw [hg]; simp only [ite_true]; exact nat_beq_self i

/-- Zero-depth collapsing lemma: if an edge table NEVER activates right branches (`br = true`)
    (OR NEVER activates left branches (`br = false`)), then `branchSplitDepth = 0` everywhere
    on `samePieceMergedDiamondDAG k`! -/
theorem samePieceMerged_oneSided_depth_zero (k : Nat) {e : BranchEdge}
    (hone : (∀ i, i < k → e (i + 1) true i = false) ∨ (∀ i, i < k → e (i + 1) false i = false))
    (v : Nat) :
    ∀ j, j ≤ k → branchSplitDepth (samePieceMergedDiamondDAG k) e v j = 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    unfold branchSplitDepth branchSplitDepthAux
    by_cases h0v : 0 = v
    · simp [h0v]
    · have hlt : 0 < v := by omega
      simp [h0v, hlt]
  | succ m ih =>
    intro hmk
    have hwf := samePieceMergedDiamondDAG_wf k
    have hlen := samePieceMergedDiamondDAG_length k
    have ih0 := ih (by omega)
    have hg := samePieceMergedDiamondDAG_gate_succ k m (by omega)
    unfold branchSplitDepth branchSplitDepthAux
    by_cases hmv : m + 1 = v
    · simp [hmv]
    · by_cases hlt : m + 1 < v
      · simp [hmv, hlt]
      · simp only [hmv, hlt, ite_false, hg]
        rw [branchSplitDepth_eq_of_lt_fuel hwf e (by rw [hlen]; omega) (by omega)]
        change (if (if e (m + 1) false m then branchPathsToAux (samePieceMergedDiamondDAG k) e v (m + 1) m else 0) > 0 &&
                   (if e (m + 1) true m then branchPathsToAux (samePieceMergedDiamondDAG k) e v (m + 1) m else 0) > 0
                then 1 + Nat.max (if e (m + 1) false m then branchSplitDepth (samePieceMergedDiamondDAG k) e v m else 0)
                                 (if e (m + 1) true m then branchSplitDepth (samePieceMergedDiamondDAG k) e v m else 0)
                else if (if e (m + 1) false m then branchPathsToAux (samePieceMergedDiamondDAG k) e v (m + 1) m else 0) > 0
                then (if e (m + 1) false m then branchSplitDepth (samePieceMergedDiamondDAG k) e v m else 0)
                else if (if e (m + 1) true m then branchPathsToAux (samePieceMergedDiamondDAG k) e v (m + 1) m else 0) > 0
                then (if e (m + 1) true m then branchSplitDepth (samePieceMergedDiamondDAG k) e v m else 0)
                else 0) = 0
        rw [ih0]
        cases hone with
        | inl hnoR =>
          rw [hnoR m (by omega)]
          cases e (m + 1) false m <;> simp
        | inr hnoL =>
          rw [hnoL m (by omega)]
          cases e (m + 1) true m <;> simp

theorem samePieceMerged_oneSided_paths_one (k : Nat) {e : BranchEdge}
    (h1 : (∀ i, i < k → e (i + 1) false i = true ∧ e (i + 1) true i = false) ∨
          (∀ i, i < k → e (i + 1) false i = false ∧ e (i + 1) true i = true)) :
    ∀ j, j ≤ k → branchPathsTo (samePieceMergedDiamondDAG k) e 0 j = 1 := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ m ih =>
    intro hmk
    have hwf := samePieceMergedDiamondDAG_wf k
    have hlen := samePieceMergedDiamondDAG_length k
    have ih1 := ih (by omega)
    have hg := samePieceMergedDiamondDAG_gate_succ k m (by omega)
    unfold branchPathsTo branchPathsToAux
    simp only [show m + 1 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg]
    rw [branchPathsTo_eq_of_lt_fuel hwf e (by rw [hlen]; omega) (by omega)]
    cases h1 with
    | inl hL =>
      rcases hL m (by omega) with ⟨ht, hf⟩
      rw [ht, hf]; simp only [ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]; exact ih1
    | inr hR =>
      rcases hR m (by omega) with ⟨hf, ht⟩
      rw [hf, ht]; simp only [ite_true, Bool.false_eq_true, ite_false, Nat.zero_add]; exact ih1

-- Canonical unshielded pieces for `SamePieceMergedDiamondDAG k`!
private theorem dyad_sub_ofNat_sub_ofNat (x : Dyad) (a b : Nat) :
    Dyad.Eqv (Dyad.sub (Dyad.sub x (Dyad.ofNat a)) (Dyad.ofNat b)) (Dyad.sub x (Dyad.ofNat (a + b))) := by
  unfold Dyad.Eqv Dyad.sub Dyad.ofNat; dsimp only
  simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
  congr 1
  have hab : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by omega
  rw [hab, Int.add_mul]
  omega

private theorem dyad_ofNat_lt_sub_ofNat_iff (a b : Nat) (x : Dyad) :
    Dyad.Lt (Dyad.ofNat a) (Dyad.sub x (Dyad.ofNat b)) ↔ Dyad.Lt (Dyad.ofNat (a + b)) x := by
  unfold Dyad.Lt Dyad.sub Dyad.ofNat; dsimp only
  simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
  have hab : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by omega
  rw [hab, Int.add_mul]
  exact ⟨fun h => by omega, fun h => by omega⟩

private theorem dyad_ofNat_lt_of_le {a b : Nat} {x : Dyad} (hab : a ≤ b) (h : Dyad.Lt (Dyad.ofNat b) x) :
    Dyad.Lt (Dyad.ofNat a) x := by
  unfold Dyad.Lt Dyad.ofNat at h ⊢; dsimp only at h ⊢
  simp only [Int.pow_zero, Int.mul_one] at h ⊢
  have h1 : (a : Int) ≤ (b : Int) := by omega
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Dyad.pow2_pos_int x.exp))
  omega

private theorem dyad_two_lt_of_ofNat_ge2 {n : Nat} {x : Dyad} (hn : 2 ≤ n) (h : Dyad.Lt (Dyad.ofNat n) x) :
    Dyad.Lt Dyad.two x :=
  dyad_ofNat_lt_of_le hn h

private theorem dyad_zero_lt_of_two_lt {x : Dyad} (h : Dyad.Lt Dyad.two x) : Dyad.Lt Dyad.zero x :=
  Dyad.lt_trans (by unfold Dyad.Lt Dyad.zero Dyad.two; decide) h

/-- Unshielded dyadic-contraction canonical piece on `(0, 2]`: `x ↦ x / 2^{2^j}`. -/
def samePieceXLo : Nat → MergedBitPiece
  | 0 => MergedBitPiece.pieceGenXLow
  | j + 1 => MergedBitPiece.comp (samePieceXLo j) (samePieceXLo j)

/-- Unshielded translation canonical piece on `(2^j + 1, ∞)`: `x ↦ x - 2^j`. -/
def samePieceXHi : Nat → MergedBitPiece
  | 0 => MergedBitPiece.pieceGenXHigh
  | j + 1 => MergedBitPiece.comp (samePieceXHi j) (samePieceXHi j)

theorem samePieceXLo_spec : ∀ j : Nat,
    (∀ x, (samePieceXLo j).InDom x ↔ Dyad.Lt Dyad.zero x ∧ Dyad.Le x Dyad.two) ∧
    (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.two →
      Dyad.Lt Dyad.zero ((samePieceXLo j).apply x) ∧ Dyad.Le ((samePieceXLo j).apply x) Dyad.two) := by
  intro j
  induction j with
  | zero =>
    constructor
    · intro x; unfold samePieceXLo MergedBitPiece.InDom MergedBitPiece.pieceGenXLow; rfl
    · intro x hx0 hx2
      have hhalf : Dyad.Eqv (MergedBitPiece.pieceGenXLow.apply x) (Dyad.half x) := by
        have h1 := MergedBitPiece.pieceGenXLow.apply_eqv_std x
        dsimp only [MergedBitPiece.pieceGenXLow] at h1
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))
      refine ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hhalf)).mp ?_,
              (Dyad.le_congr (Dyad.eqv_symm hhalf) (Dyad.eqv_refl _)).mp ?_⟩
      · unfold Dyad.Lt Dyad.zero at hx0; unfold Dyad.Lt Dyad.zero Dyad.half; dsimp only at hx0 ⊢; omega
      · unfold Dyad.Le Dyad.two at hx2; unfold Dyad.Le Dyad.two Dyad.half; dsimp only at hx2 ⊢
        rw [Int.pow_succ]; have := Dyad.pow2_pos_int x.exp; omega
  | succ m ih =>
    rcases ih with ⟨ihDom, ihMap⟩
    constructor
    · intro x; unfold samePieceXLo
      rw [MergedBitPiece.comp_inDom_iff, ihDom, ihDom]
      exact ⟨fun ⟨h, _⟩ => h, fun ⟨h0, h2⟩ => ⟨⟨h0, h2⟩, ihMap x h0 h2⟩⟩
    · intro x hx0 hx2
      unfold samePieceXLo
      have heqv := MergedBitPiece.comp_apply_eqv (samePieceXLo m) (samePieceXLo m) x
      rcases ihMap x hx0 hx2 with ⟨hy0, hy2⟩
      rcases ihMap _ hy0 hy2 with ⟨hz0, hz2⟩
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heqv)).mp hz0,
             (Dyad.le_congr (Dyad.eqv_symm heqv) (Dyad.eqv_refl _)).mp hz2⟩

theorem samePieceXHi_spec : ∀ j : Nat,
    (∀ x, (samePieceXHi j).InDom x ↔ Dyad.Lt (Dyad.ofNat (2 ^ j + 1)) x) ∧
    (∀ x, Dyad.Eqv ((samePieceXHi j).apply x) (Dyad.sub x (Dyad.ofNat (2 ^ j)))) := by
  intro j
  induction j with
  | zero =>
    constructor
    · intro x; unfold samePieceXHi MergedBitPiece.InDom MergedBitPiece.pieceGenXHigh
      dsimp only [Dyad.ofNat, Dyad.two]; simp
    · intro x
      have h1 := MergedBitPiece.pieceGenXHigh.apply_eqv_std x
      dsimp only [MergedBitPiece.pieceGenXHigh] at h1
      have h2 := Dyad.eqv_trans h1 (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl Dyad.negOne))
      have h3 : Dyad.Eqv (Dyad.add x Dyad.negOne) (Dyad.sub x (Dyad.ofNat (2 ^ 0))) := by
        unfold Dyad.Eqv Dyad.add Dyad.sub Dyad.negOne Dyad.ofNat; dsimp only; simp
        have : (x.num + -(2 ^ x.exp : Int)) = x.num - (2 ^ x.exp : Int) := by omega
        rw [this]
      exact Dyad.eqv_trans h2 h3
  | succ m ih =>
    rcases ih with ⟨ihDom, ihApp⟩
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    constructor
    · intro x; unfold samePieceXHi
      rw [MergedBitPiece.comp_inDom_iff, ihDom, MergedBitPiece.inDom_congr _ (ihApp x), ihDom,
          dyad_ofNat_lt_sub_ofNat_iff]
      have hsum : (2 ^ m + 1) + 2 ^ m = 2 ^ (m + 1) + 1 := by omega
      have hle_pow : 2 ^ m + 1 ≤ 2 ^ (m + 1) + 1 := by rw [hpow]; exact Nat.add_le_add_right (Nat.le_add_right _ _) 1
      rw [hsum]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨dyad_ofNat_lt_of_le hle_pow h, h⟩⟩
    · intro x; unfold samePieceXHi
      have h1 := MergedBitPiece.comp_apply_eqv (samePieceXHi m) (samePieceXHi m) x
      have h2 := ihApp ((samePieceXHi m).apply x)
      have h3 := Dyad.sub_congr (ihApp x) (Dyad.eqv_refl (Dyad.ofNat (2 ^ m)))
      have h4 := dyad_sub_ofNat_sub_ofNat x (2 ^ m) (2 ^ m)
      rw [← hpow] at h4
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 h4))

/-- Disjointness of the two canonical pieces: `samePieceXLo j` lives on `(0, 2]` while
    `samePieceXHi j` lives on `(2^j + 1, ∞)` (`2^j + 1 ≥ 2`)! -/
theorem samePieceXHi_not_inDom_of_le_two (j : Nat) {x : Dyad} (hx2 : Dyad.Le x Dyad.two) :
    ¬ (samePieceXHi j).InDom x := by
  intro hdom
  have hgt := (samePieceXHi_spec j).1 x |>.mp hdom
  have h2lt : Dyad.Lt Dyad.two x := dyad_two_lt_of_ofNat_ge2 (by have := Nat.one_le_pow j 2 (by decide); omega) hgt
  exact Dyad.lt_irrefl (Dyad.lt_of_lt_of_le h2lt hx2)

theorem samePieceXLo_not_inDom_of_gt_two (j : Nat) {x : Dyad} (hx2 : Dyad.Lt Dyad.two x) :
    ¬ (samePieceXLo j).InDom x := by
  intro hdom
  have hle := ((samePieceXLo_spec j).1 x |>.mp hdom).2
  exact Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hx2 hle)

/-- Mixed unshielded query predicate on `samePieceMergedDiamondDAG k`:
    allows ANY mixture of `(0, 2]` (including strictly non-linear `(1, 2]`!) and `(2^k + 1, ∞)`. -/
def QueriesSamePieceMixed (k : Nat) : List (Nat × Dyad) → Prop
  | [] => True
  | (v, x) :: rest =>
    v = k ∧
    ((Dyad.Lt Dyad.zero x ∧ Dyad.Le x Dyad.two) ∨ Dyad.Lt (Dyad.ofNat (2 ^ k + 1)) x) ∧
    QueriesSamePieceMixed k rest

theorem queriesSamePieceMixed_valid (k : Nat) :
    ∀ qs : List (Nat × Dyad), QueriesSamePieceMixed k qs → QueriesValid (k + 1) qs
  | [], _ => trivial
  | (v, x) :: rest, ⟨hv, hor, hrest⟩ => by
    refine ⟨by omega, ?_, queriesSamePieceMixed_valid k rest hrest⟩
    cases hor with
    | inl hlo => exact hlo.1
    | inr hhi =>
      have h2 := dyad_two_lt_of_ofNat_ge2 (by have := Nat.one_le_pow k 2 (by decide); omega) hhi
      exact dyad_zero_lt_of_two_lt h2

def SamePieceCacheInv (k : Nat) (c : DAGCache) : Prop :=
  CacheNoDup c ∧
  ∀ j, j ≤ k → ∀ pc ∈ c j, pc = samePieceXLo j ∨ pc = samePieceXHi j

theorem samePieceCacheInv_empty (k : Nat) : SamePieceCacheInv k emptyCache :=
  ⟨cacheNoDup_empty, fun _ _ _ h => by cases h⟩

private theorem findCoveringPiece_samePiece_lo {k j : Nat} {c : DAGCache} (hinv : SamePieceCacheInv k c)
    (hj : j ≤ k) {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx2 : Dyad.Le x Dyad.two) :
    (samePieceXLo j ∈ c j → findCoveringPiece (c j) x = some (samePieceXLo j)) ∧
    (samePieceXLo j ∉ c j → findCoveringPiece (c j) x = none) := by
  have hall := hinv.2 j hj
  have hdLo : (samePieceXLo j).inDomBool x = true :=
    ((samePieceXLo j).inDomBool_true_iff x).mpr (((samePieceXLo_spec j).1 x).mpr ⟨hx0, hx2⟩)
  have hdHi : (samePieceXHi j).inDomBool x = false := by
    cases hb : (samePieceXHi j).inDomBool x with
    | false => rfl
    | true => exact False.elim (samePieceXHi_not_inDom_of_le_two j hx2 (((samePieceXHi j).inDomBool_true_iff x).mp hb))
  have aux : ∀ l : List MergedBitPiece,
      (∀ pc ∈ l, pc = samePieceXLo j ∨ pc = samePieceXHi j) →
      (samePieceXLo j ∈ l → findCoveringPiece l x = some (samePieceXLo j)) ∧
      (samePieceXLo j ∉ l → findCoveringPiece l x = none) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨(fun h => by cases h), fun _ => rfl⟩
    | cons p rest ih =>
      intro hl
      have hp := hl p (List.Mem.head _)
      have ihr := ih (fun q hq => hl q (List.Mem.tail _ hq))
      cases hp with
      | inl hEq =>
        subst hEq; unfold findCoveringPiece; rw [hdLo]; simp
      | inr hEq =>
        subst hEq; unfold findCoveringPiece; rw [hdHi]; simp only [Bool.false_eq_true, ite_false]
        constructor
        · intro hmem
          rw [List.mem_cons] at hmem
          cases hmem with
          | inl hEq2 =>
            have : (samePieceXHi j).inDomBool x = true := hEq2 ▸ hdLo
            rw [hdHi] at this; cases this
          | inr ht => exact ihr.1 ht
        · intro hnot
          exact ihr.2 (fun ht => hnot (List.Mem.tail _ ht))
  exact aux (c j) hall

private theorem findCoveringPiece_samePiece_hi {k j : Nat} {c : DAGCache} (hinv : SamePieceCacheInv k c)
    (hj : j ≤ k) {x : Dyad} (hx : Dyad.Lt (Dyad.ofNat (2 ^ j + 1)) x) :
    (samePieceXHi j ∈ c j → findCoveringPiece (c j) x = some (samePieceXHi j)) ∧
    (samePieceXHi j ∉ c j → findCoveringPiece (c j) x = none) := by
  have hall := hinv.2 j hj
  have hx2 : Dyad.Lt Dyad.two x := dyad_two_lt_of_ofNat_ge2 (by have := Nat.one_le_pow j 2 (by decide); omega) hx
  have hdHi : (samePieceXHi j).inDomBool x = true :=
    ((samePieceXHi j).inDomBool_true_iff x).mpr (((samePieceXHi_spec j).1 x).mpr hx)
  have hdLo : (samePieceXLo j).inDomBool x = false := by
    cases hb : (samePieceXLo j).inDomBool x with
    | false => rfl
    | true => exact False.elim (samePieceXLo_not_inDom_of_gt_two j hx2 (((samePieceXLo j).inDomBool_true_iff x).mp hb))
  have aux : ∀ l : List MergedBitPiece,
      (∀ pc ∈ l, pc = samePieceXLo j ∨ pc = samePieceXHi j) →
      (samePieceXHi j ∈ l → findCoveringPiece l x = some (samePieceXHi j)) ∧
      (samePieceXHi j ∉ l → findCoveringPiece l x = none) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨(fun h => by cases h), fun _ => rfl⟩
    | cons p rest ih =>
      intro hl
      have hp := hl p (List.Mem.head _)
      have ihr := ih (fun q hq => hl q (List.Mem.tail _ hq))
      cases hp with
      | inr hEq =>
        subst hEq; unfold findCoveringPiece; rw [hdHi]; simp
      | inl hEq =>
        subst hEq; unfold findCoveringPiece; rw [hdLo]; simp only [Bool.false_eq_true, ite_false]
        constructor
        · intro hmem
          rw [List.mem_cons] at hmem
          cases hmem with
          | inl hEq2 =>
            have : (samePieceXLo j).inDomBool x = true := hEq2 ▸ hdHi
            rw [hdLo] at this; cases this
          | inr ht => exact ihr.1 ht
        · intro hnot
          exact ihr.2 (fun ht => hnot (List.Mem.tail _ ht))
  exact aux (c j) hall

/-- Single-query low-regime (`x ∈ (0, 2]`) evaluation invariant on unshielded `samePieceMergedDiamondDAG k`:
    EVERY diamond `.cat m m` misses left (if uncached) and ALWAYS hits `samePieceXLo m` on right! -/
private theorem samePiece_eval_lo (k C0 : Nat) :
    ∀ (fuel j : Nat) (st : CrossQueryState) (x : Dyad),
      j ≤ k → j < fuel → Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.two →
      SamePieceCacheInv k st.cache →
      (∀ i, i < k → st.activeCrossEdge (i + 1) true i = false) →
      let r := evalGateCrossLog (samePieceMergedDiamondDAG k) C0 fuel st j x
      r.piece = samePieceXLo j ∧
      Dyad.Lt Dyad.zero r.out ∧ Dyad.Le r.out Dyad.two ∧
      samePieceXLo j ∈ r.state.cache j ∧
      SamePieceCacheInv k r.state.cache ∧
      (∀ i, i < k → r.state.activeCrossEdge (i + 1) true i = false) ∧
      ((∀ i, i ≤ j → samePieceXLo i ∉ st.cache i) →
        ∀ i, i < j → r.state.actEdge (i + 1) false i = true ∧ r.state.actEdge (i + 1) true i = true) := by
  intro fuel
  induction fuel with
  | zero => intro j _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro j st x hjk hf hx0 hx2 hinv hnoR
    have hfind := findCoveringPiece_samePiece_lo hinv hjk hx0 hx2
    unfold evalGateCrossLog; dsimp only
    by_cases hmem : samePieceXLo j ∈ st.cache j
    · rw [hfind.1 hmem]; dsimp only
      rcases (samePieceXLo_spec j).2 x hx0 hx2 with ⟨hy0, hy2⟩
      exact ⟨rfl, hy0, hy2, hmem, hinv, hnoR, fun hall => False.elim (hall j (Nat.le_refl j) hmem)⟩
    · rw [hfind.2 hmem]; dsimp only
      cases j with
      | zero =>
        rw [samePieceMergedDiamondDAG_gate_zero k]; dsimp only
        have hleb : Dyad.leb x Dyad.two = true := Dyad.leb_true_iff.mpr hx2
        have hpc : MergedBitPiece.pieceGenX x = samePieceXLo 0 := by
          unfold MergedBitPiece.pieceGenX samePieceXLo; rw [hleb]; rfl
        rw [hpc]
        rcases (samePieceXLo_spec 0).2 x hx0 hx2 with ⟨hy0, hy2⟩
        refine ⟨rfl, hy0, hy2, ?_, ?_, hnoR, fun _ _ hi => by omega⟩
        · unfold insertCacheCross insertAt; simp
        · refine ⟨cacheNoDup_insertAt hinv.1 hmem, fun i hik pc hpc_m => ?_⟩
          unfold insertCacheCross insertAt at hpc_m
          by_cases hi0 : i = 0
          · subst hi0; simp only [ite_true, List.mem_cons] at hpc_m
            cases hpc_m with | inl he => exact Or.inl he | inr ht => exact hinv.2 0 hik pc ht
          · simp only [hi0, ite_false] at hpc_m; exact hinv.2 i hik pc hpc_m
      | succ m =>
        rw [samePieceMergedDiamondDAG_gate_succ k m (by omega)]; dsimp only
        let st1 := recordCallEdges (samePieceMergedDiamondDAG k) st (m + 1) false m x
        have hnoR1 : ∀ i, i < k → st1.activeCrossEdge (i + 1) true i = false := by
          intro i hi; dsimp only [st1]; unfold recordCallEdges; dsimp only
          cases (findCoveringPiece (st.cache m) x).isNone with
          | false => exact hnoR i hi
          | true => simp only [ite_true]; rw [setBranchEdge_ne (fun h => by cases h.2.1)]; exact hnoR i hi
        have hr1 := ih m st1 x (by omega) (by omega) hx0 hx2 hinv hnoR1
        generalize hr1eq : evalGateCrossLog (samePieceMergedDiamondDAG k) C0 f st1 m x = r1 at hr1 ⊢
        rcases hr1 with ⟨hp1, hy0, hy2, hmem1, hinv1, hnoR_r1, hact1⟩
        -- Right branch ALWAYS HITS `samePieceXLo m ∈ r1.state.cache m`!
        have hfindR := (findCoveringPiece_samePiece_lo hinv1 (by omega) hy0 hy2).1 hmem1
        let st2 := recordCallEdges (samePieceMergedDiamondDAG k) r1.state (m + 1) true m r1.out
        have hst2_cache : st2.cache = r1.state.cache := rfl
        have hst2_cr : st2.activeCrossEdge = r1.state.activeCrossEdge := by
          dsimp only [st2]; unfold recordCallEdges; dsimp only; rw [hfindR]; rfl
        have hr2_eq : evalGateCrossLog (samePieceMergedDiamondDAG k) C0 f st2 m r1.out =
            ⟨samePieceXLo m, (samePieceXLo m).apply r1.out, st2, 0, 1, (st2.cache m).length + C0⟩ := by
          have hfpos : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          rcases hfpos with ⟨f', hf'⟩; subst hf'
          unfold evalGateCrossLog; rw [hst2_cache, hfindR]
        rw [hr2_eq]; dsimp only
        have hcomp : MergedBitPiece.comp r1.piece (samePieceXLo m) = samePieceXLo (m + 1) := by
          rw [hp1]; rfl
        rw [hcomp]
        have hpres : r1.state.cache (m + 1) = st.cache (m + 1) := by
          rw [← hr1eq]
          have := evalGateCrossLog_preserves_gt (samePieceMergedDiamondDAG_wf k) C0 f st1 m (m + 1) x
            (by rw [samePieceMergedDiamondDAG_length]; omega) (by omega) (by omega)
          exact this
        have hnot1 : samePieceXLo (m + 1) ∉ st2.cache (m + 1) := by rw [hst2_cache, hpres]; exact hmem
        rcases (samePieceXLo_spec (m + 1)).2 x hx0 hx2 with ⟨hz0, hz2⟩
        refine ⟨rfl, hz0, hz2, ?_, ?_, ?_, ?_⟩
        · unfold insertCacheCross insertAt; simp
        · refine ⟨cacheNoDup_insertAt hinv1.1 hnot1, fun i hik pc hpc_m => ?_⟩
          unfold insertCacheCross insertAt at hpc_m; rw [hst2_cache] at hpc_m
          by_cases him : i = m + 1
          · subst him; simp only [ite_true, List.mem_cons] at hpc_m
            cases hpc_m with | inl he => exact Or.inl he | inr ht => exact hinv1.2 (m + 1) hik pc ht
          · simp only [him, ite_false] at hpc_m; exact hinv1.2 i hik pc hpc_m
        · intro i hi; unfold insertCacheCross; dsimp only; rw [hst2_cr]; exact hnoR_r1 i hi
        · intro hall i hi
          have hactL_set : st1.actEdge (m + 1) false m = true := setBranchEdge_self _ _ _ _
          have hactL_r1 : r1.state.actEdge (m + 1) false m = true := by
            rw [← hr1eq]; exact (evalGateCrossLog_edgesMono _ C0 f st1 m x).1 _ _ _ hactL_set
          have hactL_st2 : st2.actEdge (m + 1) false m = true :=
            (crossEdgesMono_recordCallEdges _ r1.state (m + 1) true m r1.out).1 _ _ _ hactL_r1
          have hactR_st2 : st2.actEdge (m + 1) true m = true := setBranchEdge_self _ _ _ _
          by_cases him : i = m
          · subst him; exact ⟨hactL_st2, hactR_st2⟩
          · have hsub := hact1 (fun t ht => hall t (by omega)) i (by omega)
            have hmono := (crossEdgesMono_recordCallEdges (samePieceMergedDiamondDAG k) r1.state (m + 1) true m r1.out).1
            exact ⟨hmono _ _ _ hsub.1, hmono _ _ _ hsub.2⟩

/-- Single-query high-regime (`x > 2^j + 1`) evaluation invariant on unshielded `samePieceMergedDiamondDAG k`:
    EVERY diamond `.cat m m` misses left (if uncached) and ALWAYS hits `samePieceXHi m` on right! -/
private theorem samePiece_eval_hi (k C0 : Nat) :
    ∀ (fuel j : Nat) (st : CrossQueryState) (x : Dyad),
      j ≤ k → j < fuel → Dyad.Lt (Dyad.ofNat (2 ^ j + 1)) x →
      SamePieceCacheInv k st.cache →
      (∀ i, i < k → st.activeCrossEdge (i + 1) true i = false) →
      let r := evalGateCrossLog (samePieceMergedDiamondDAG k) C0 fuel st j x
      r.piece = samePieceXHi j ∧
      Dyad.Eqv r.out (Dyad.sub x (Dyad.ofNat (2 ^ j))) ∧
      samePieceXHi j ∈ r.state.cache j ∧
      SamePieceCacheInv k r.state.cache ∧
      (∀ i, i < k → r.state.activeCrossEdge (i + 1) true i = false) ∧
      ((∀ i, i ≤ j → samePieceXHi i ∉ st.cache i) →
        ∀ i, i < j → r.state.actEdge (i + 1) false i = true ∧ r.state.actEdge (i + 1) true i = true) := by
  intro fuel
  induction fuel with
  | zero => intro j _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro j st x hjk hf hx hinv hnoR
    have hfind := findCoveringPiece_samePiece_hi hinv hjk hx
    unfold evalGateCrossLog; dsimp only
    by_cases hmem : samePieceXHi j ∈ st.cache j
    · rw [hfind.1 hmem]; dsimp only
      exact ⟨rfl, (samePieceXHi_spec j).2 x, hmem, hinv, hnoR, fun hall => False.elim (hall j (Nat.le_refl j) hmem)⟩
    · rw [hfind.2 hmem]; dsimp only
      cases j with
      | zero =>
        rw [samePieceMergedDiamondDAG_gate_zero k]; dsimp only
        have hx2 : Dyad.Lt Dyad.two x := dyad_two_lt_of_ofNat_ge2 (by omega) hx
        have hleb : Dyad.leb x Dyad.two = false := Dyad.leb_false_iff.mpr hx2
        have hpc : MergedBitPiece.pieceGenX x = samePieceXHi 0 := by
          unfold MergedBitPiece.pieceGenX samePieceXHi; rw [hleb]; rfl
        rw [hpc]
        refine ⟨rfl, (samePieceXHi_spec 0).2 x, ?_, ?_, hnoR, fun _ _ hi => by omega⟩
        · unfold insertCacheCross insertAt; simp
        · refine ⟨cacheNoDup_insertAt hinv.1 hmem, fun i hik pc hpc_m => ?_⟩
          unfold insertCacheCross insertAt at hpc_m
          by_cases hi0 : i = 0
          · subst hi0; simp only [ite_true, List.mem_cons] at hpc_m
            cases hpc_m with | inl he => exact Or.inr he | inr ht => exact hinv.2 0 hik pc ht
          · simp only [hi0, ite_false] at hpc_m; exact hinv.2 i hik pc hpc_m
      | succ m =>
        rw [samePieceMergedDiamondDAG_gate_succ k m (by omega)]; dsimp only
        have hxm : Dyad.Lt (Dyad.ofNat (2 ^ m + 1)) x :=
          dyad_ofNat_lt_of_le (by rw [Nat.pow_succ]; have := Nat.one_le_pow m 2 (by decide); omega) hx
        let st1 := recordCallEdges (samePieceMergedDiamondDAG k) st (m + 1) false m x
        have hnoR1 : ∀ i, i < k → st1.activeCrossEdge (i + 1) true i = false := by
          intro i hi; dsimp only [st1]; unfold recordCallEdges; dsimp only
          cases (findCoveringPiece (st.cache m) x).isNone with
          | false => exact hnoR i hi
          | true => simp only [ite_true]; rw [setBranchEdge_ne (fun h => by cases h.2.1)]; exact hnoR i hi
        have hr1 := ih m st1 x (by omega) (by omega) hxm hinv hnoR1
        generalize hr1eq : evalGateCrossLog (samePieceMergedDiamondDAG k) C0 f st1 m x = r1 at hr1 ⊢
        rcases hr1 with ⟨hp1, hout1, hmem1, hinv1, hnoR_r1, hact1⟩
        have hy_gt : Dyad.Lt (Dyad.ofNat (2 ^ m + 1)) r1.out := by
          have hsub : Dyad.Lt (Dyad.ofNat (2 ^ m + 1)) (Dyad.sub x (Dyad.ofNat (2 ^ m))) := by
            rw [dyad_ofNat_lt_sub_ofNat_iff]
            have hpow : (2 ^ m + 1) + 2 ^ m = 2 ^ (m + 1) + 1 := by rw [Nat.pow_succ]; omega
            rwa [hpow]
          exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout1)).mp hsub
        have hfindR := (findCoveringPiece_samePiece_hi hinv1 (by omega) hy_gt).1 hmem1
        let st2 := recordCallEdges (samePieceMergedDiamondDAG k) r1.state (m + 1) true m r1.out
        have hst2_cache : st2.cache = r1.state.cache := rfl
        have hst2_cr : st2.activeCrossEdge = r1.state.activeCrossEdge := by
          dsimp only [st2]; unfold recordCallEdges; dsimp only; rw [hfindR]; rfl
        have hr2_eq : evalGateCrossLog (samePieceMergedDiamondDAG k) C0 f st2 m r1.out =
            ⟨samePieceXHi m, (samePieceXHi m).apply r1.out, st2, 0, 1, (st2.cache m).length + C0⟩ := by
          have hfpos : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          rcases hfpos with ⟨f', hf'⟩; subst hf'
          unfold evalGateCrossLog; rw [hst2_cache, hfindR]
        rw [hr2_eq]; dsimp only
        have hcomp : MergedBitPiece.comp r1.piece (samePieceXHi m) = samePieceXHi (m + 1) := by
          rw [hp1]; rfl
        rw [hcomp]
        have hpres : r1.state.cache (m + 1) = st.cache (m + 1) := by
          rw [← hr1eq]
          exact evalGateCrossLog_preserves_gt (samePieceMergedDiamondDAG_wf k) C0 f st1 m (m + 1) x
            (by rw [samePieceMergedDiamondDAG_length]; omega) (by omega) (by omega)
        have hnot1 : samePieceXHi (m + 1) ∉ st2.cache (m + 1) := by rw [hst2_cache, hpres]; exact hmem
        refine ⟨rfl, (samePieceXHi_spec (m + 1)).2 x, ?_, ?_, ?_, ?_⟩
        · unfold insertCacheCross insertAt; simp
        · refine ⟨cacheNoDup_insertAt hinv1.1 hnot1, fun i hik pc hpc_m => ?_⟩
          unfold insertCacheCross insertAt at hpc_m; rw [hst2_cache] at hpc_m
          by_cases him : i = m + 1
          · subst him; simp only [ite_true, List.mem_cons] at hpc_m
            cases hpc_m with | inl he => exact Or.inr he | inr ht => exact hinv1.2 (m + 1) hik pc ht
          · simp only [him, ite_false] at hpc_m; exact hinv1.2 i hik pc hpc_m
        · intro i hi; unfold insertCacheCross; dsimp only; rw [hst2_cr]; exact hnoR_r1 i hi
        · intro hall i hi
          have hactL_set : st1.actEdge (m + 1) false m = true := setBranchEdge_self _ _ _ _
          have hactL_r1 : r1.state.actEdge (m + 1) false m = true := by
            rw [← hr1eq]; exact (evalGateCrossLog_edgesMono _ C0 f st1 m x).1 _ _ _ hactL_set
          have hactL_st2 : st2.actEdge (m + 1) false m = true :=
            (crossEdgesMono_recordCallEdges _ r1.state (m + 1) true m r1.out).1 _ _ _ hactL_r1
          have hactR_st2 : st2.actEdge (m + 1) true m = true := setBranchEdge_self _ _ _ _
          by_cases him : i = m
          · subst him; exact ⟨hactL_st2, hactR_st2⟩
          · have hsub := hact1 (fun t ht => hall t (by omega)) i (by omega)
            have hmono := (crossEdgesMono_recordCallEdges (samePieceMergedDiamondDAG k) r1.state (m + 1) true m r1.out).1
            exact ⟨hmono _ _ _ hsub.1, hmono _ _ _ hsub.2⟩

private theorem samePiece_run1Q_mixed_inv (k C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      QueriesSamePieceMixed k qs →
      SamePieceCacheInv k st.cache →
      (∀ i, i < k → st.activeCrossEdge (i + 1) true i = false) →
      let res := runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 st qs
      SamePieceCacheInv k res.state.cache ∧
      (∀ i, i < k → res.state.activeCrossEdge (i + 1) true i = false) ∧
      (∀ qLog ∈ res.perQueryLogs, ∀ i, i < k → qLog.activeCross1Q (i + 1) true i = false) := by
  intro qs
  induction qs with
  | nil => intro st _ hinv hnoR; exact ⟨hinv, hnoR, fun _ h => by cases h⟩
  | cons q rest ih =>
    rcases q with ⟨v, x⟩
    intro st ⟨hv, hor, hrest⟩ hinv hnoR
    subst v
    unfold runDAGQueries1QLog; dsimp only
    let stFresh : CrossQueryState := ⟨st.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩
    have hnoR_fr : ∀ i, i < k → stFresh.activeCrossEdge (i + 1) true i = false := fun _ _ => rfl
    have hstep : SamePieceCacheInv k (evalGateCrossLog (samePieceMergedDiamondDAG k) C0 (k + 1) stFresh k x).state.cache ∧
                 (∀ i, i < k → (evalGateCrossLog (samePieceMergedDiamondDAG k) C0 (k + 1) stFresh k x).state.activeCrossEdge (i + 1) true i = false) := by
      cases hor with
      | inl hlo =>
        have h := samePiece_eval_lo k C0 (k + 1) k stFresh x (Nat.le_refl k) (Nat.lt_succ_self k) hlo.1 hlo.2 hinv hnoR_fr
        exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
      | inr hhi =>
        have h := samePiece_eval_hi k C0 (k + 1) k stFresh x (Nat.le_refl k) (Nat.lt_succ_self k) hhi hinv hnoR_fr
        exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
    have hnoR_next : ∀ i, i < k → (unionCrossState st (evalGateCrossLog (samePieceMergedDiamondDAG k) C0 (k + 1) stFresh k x).state).activeCrossEdge (i + 1) true i = false :=
      fun i hi => unionBranchEdge_false_of_both (hnoR i hi) (hstep.2 i hi)
    have hres := ih (unionCrossState st (evalGateCrossLog (samePieceMergedDiamondDAG k) C0 (k + 1) stFresh k x).state)
      hrest hstep.1 hnoR_next
    refine ⟨hres.1, hres.2.1, ?_⟩
    intro qLog hm i hi
    cases hm with
    | head => exact hstep.2 i hi
    | tail _ ht => exact hres.2.2 qLog ht i hi

private theorem sumWidths_le_two_mul_succ (c : DAGCache) :
    ∀ n : Nat, (∀ j, j < n → (c j).length ≤ 2) → sumWidths c n ≤ 2 * n
  | 0, _ => Nat.le_refl 0
  | m + 1, h => by
    unfold sumWidths
    have ih := sumWidths_le_two_mul_succ c m (fun j hj => h j (by omega))
    have hm := h m (Nat.lt_succ_self m)
    omega

/-- **HEADLINE THEOREM 1 (`theorem_samePieceMerged_diamond_collapse` — 100% Choice-Free)**:
    Proves an **EXPONENTIAL `2^k` vs `≤ 2` separation purely from `SamePieceMerged`**
    on the **100% UNSHIELDED** `k`-level diamond `CompDAG` (`samePieceMergedDiamondDAG k`,
    ZERO `.lift` gates, ZERO `.bfBridge` gates, `isShieldedGateCall = false` everywhere!):
    1. `DAGWF`, `length = k + 1`, `staticPathsTo 0 k = 2 ^ k`, `staticDiamondDepth 0 k = k`;
    2. For ANY batch `qs` of `Q` queries mixing `(0, 2]` (including `(1, 2]`) and `(2^k + 1, ∞)`:
       - Exact `OutputsSound`;
       - **Per-Query**: `∀ qLog ∈ res.perQueryLogs, ∀ v < k + 1, activeCrossDepth1Q = 0 ∧ strictActiveCrossDepth1Q = 0`;
       - **Cumulative**: `∀ v < k + 1, activeCrossDepth = 0 ∧ strictActiveCrossDepth = 0`;
       - **Full Unshielded Traversal**: if `qs ≠ []`, **`splitDepth dag res.state.actEdge 0 k = k`**
         (ALL `k` diamond levels and ALL `2^k` paths genuinely traversed!);
       - **`maxWidth ≤ 2`** (`O(1)` vs `2 ^ k`!);
       - **`totalMisses ≤ 2 * (k + 1)`** (`O(k)` vs `2 ^ k`!) and `totalCalls ≤ Q + 4 * (k + 1)`! -/
theorem theorem_samePieceMerged_diamond_collapse (k C0 : Nat) :
    DAGWF (samePieceMergedDiamondDAG k) ∧
    (samePieceMergedDiamondDAG k).length = k + 1 ∧
    (∀ c y, isShieldedGateCall (samePieceMergedDiamondDAG k) c y = false) ∧
    staticPathsTo (samePieceMergedDiamondDAG k) 0 k = 2 ^ k ∧
    staticDiamondDepth (samePieceMergedDiamondDAG k) 0 k = k ∧
    (∀ qs : List (Nat × Dyad), QueriesSamePieceMixed k qs →
      let dag := samePieceMergedDiamondDAG k
      let res := runDAGQueries1QLog dag C0 emptyCrossState qs
      OutputsSound dag qs res.outputs ∧
      (∀ qLog ∈ res.perQueryLogs, ∀ v, v < dag.length →
        activeCrossDepth1Q dag qLog v = 0 ∧ strictActiveCrossDepth1Q dag qLog v = 0) ∧
      (∀ v, v < dag.length →
        activeCrossDepth dag res.state.activeCrossEdge v k = 0 ∧
        strictActiveCrossDepth dag res.state.strictCrossEdge v k = 0) ∧
      (qs ≠ [] → splitDepth dag res.state.actEdge 0 k = k) ∧
      maxWidth res.state.cache dag.length ≤ 2 ∧
      res.totalMisses ≤ 2 * (k + 1) ∧
      res.totalCalls ≤ qs.length + 4 * (k + 1)) := by
  have hwf := samePieceMergedDiamondDAG_wf k
  have hlen := samePieceMergedDiamondDAG_length k
  have hst := samePieceMergedDiamondDAG_staticPaths_and_depth k
  refine ⟨hwf, hlen, samePieceMergedDiamondDAG_unshielded k, hst.1, hst.2, ?_⟩
  intro qs hmix
  dsimp only
  have hval : QueriesValid (samePieceMergedDiamondDAG k).length qs := by
    rw [hlen]; exact queriesSamePieceMixed_valid k qs hmix
  have heq := runDAGQueries1QLog_eq_runDAGQueries (samePieceMergedDiamondDAG k) C0 qs emptyCrossState
  have hsp := runDAGQueries_spec hwf C0 qs emptyCache hval (cacheSound_empty _) cacheNoDup_empty
  have hinv := samePiece_run1Q_mixed_inv k C0 qs emptyCrossState hmix (samePieceCacheInv_empty k) (fun _ _ => rfl)
  rcases hinv with ⟨hcacheInv, hcumNoR, hqNoR⟩
  have hhier := theorem_five_tier_depth_hierarchy hwf C0 qs hval
  have hroot_eq : ∀ qLog ∈ (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).perQueryLogs, qLog.root = k := by
    have aux : ∀ (l : List (Nat × Dyad)) (st : CrossQueryState), QueriesSamePieceMixed k l →
        ∀ qLog ∈ (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 st l).perQueryLogs, qLog.root = k := by
      intro l
      induction l with
      | nil => intro _ _ _ h; cases h
      | cons hd tl ih =>
        rcases hd with ⟨v, x⟩
        intro st ⟨hv, _, htl⟩ qLog hm
        unfold runDAGQueries1QLog at hm; dsimp only at hm
        cases hm with
        | head => exact hv
        | tail _ ht => exact ih _ htl qLog ht
    exact aux qs emptyCrossState hmix
  have h1q0 : ∀ qLog ∈ (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).perQueryLogs,
      ∀ v, v < (samePieceMergedDiamondDAG k).length →
        activeCrossDepth1Q (samePieceMergedDiamondDAG k) qLog v = 0 ∧
        strictActiveCrossDepth1Q (samePieceMergedDiamondDAG k) qLog v = 0 := by
    intro qLog hm v _
    have hd0 : activeCrossDepth1Q (samePieceMergedDiamondDAG k) qLog v = 0 := by
      unfold activeCrossDepth1Q activeCrossDepth
      rw [hroot_eq qLog hm]
      exact samePieceMerged_oneSided_depth_zero k (Or.inl (hqNoR qLog hm)) v k (Nat.le_refl k)
    have hle := (hhier qLog hm v).1
    exact ⟨hd0, by omega⟩
  have hcum0 : ∀ v, v < (samePieceMergedDiamondDAG k).length →
      activeCrossDepth (samePieceMergedDiamondDAG k) (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).state.activeCrossEdge v k = 0 ∧
      strictActiveCrossDepth (samePieceMergedDiamondDAG k) (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).state.strictCrossEdge v k = 0 := by
    intro v _
    have hd0 : activeCrossDepth (samePieceMergedDiamondDAG k)
        (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).state.activeCrossEdge v k = 0 :=
      samePieceMerged_oneSided_depth_zero k (Or.inl hcumNoR) v k (Nat.le_refl k)
    have hh := (runDAGQueries1QLog_hierarchy (samePieceMergedDiamondDAG k) C0 qs emptyCrossState (crossEdgeHierarchy_empty _)).1
    have hle : strictActiveCrossDepth (samePieceMergedDiamondDAG k)
        (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).state.strictCrossEdge v k ≤
        activeCrossDepth (samePieceMergedDiamondDAG k)
        (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).state.activeCrossEdge v k :=
      branchSplitDepth_mono_edge hwf hh.1 v (k + 1) k (by rw [hlen]; omega) (Nat.lt_succ_self k)
    exact ⟨hd0, by omega⟩
  have hact_k : qs ≠ [] → splitDepth (samePieceMergedDiamondDAG k)
      (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).state.actEdge 0 k = k := by
    intro hne
    cases qs with
    | nil => exact False.elim (hne rfl)
    | cons q0 rest =>
      rcases q0 with ⟨v0, x0⟩
      rcases hmix with ⟨hv0, hor0, _⟩
      subst v0
      unfold runDAGQueries1QLog; dsimp only
      have hfull1 : ∀ i, i < k →
          (evalGateCrossLog (samePieceMergedDiamondDAG k) C0 (k + 1) emptyCrossState k x0).state.actEdge (i + 1) false i = true ∧
          (evalGateCrossLog (samePieceMergedDiamondDAG k) C0 (k + 1) emptyCrossState k x0).state.actEdge (i + 1) true i = true := by
        cases hor0 with
        | inl hlo =>
          have h := samePiece_eval_lo k C0 (k + 1) k emptyCrossState x0 (Nat.le_refl k) (Nat.lt_succ_self k)
            hlo.1 hlo.2 (samePieceCacheInv_empty k) (fun _ _ => rfl)
          exact h.2.2.2.2.2.2 (fun _ _ hm => by cases hm)
        | inr hhi =>
          have h := samePiece_eval_hi k C0 (k + 1) k emptyCrossState x0 (Nat.le_refl k) (Nat.lt_succ_self k)
            hhi (samePieceCacheInv_empty k) (fun _ _ => rfl)
          exact h.2.2.2.2.2 (fun _ _ hm => by cases hm)
      let st1 := (evalGateCrossLog (samePieceMergedDiamondDAG k) C0 (k + 1) emptyCrossState k x0).state
      have hmono := crossEdgesMono_trans (crossEdgesMono_unionCrossState_right emptyCrossState st1)
        (runDAGQueries1QLog_edgesMono (samePieceMergedDiamondDAG k) C0 rest (unionCrossState emptyCrossState st1))
      have hfullFin : ∀ i, i < k →
          (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0
            (unionCrossState emptyCrossState (evalGateCrossLog (samePieceMergedDiamondDAG k) C0 (k + 1) emptyCrossState k x0).state) rest).state.actEdge (i + 1) false i = true ∧
          (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0
            (unionCrossState emptyCrossState (evalGateCrossLog (samePieceMergedDiamondDAG k) C0 (k + 1) emptyCrossState k x0).state) rest).state.actEdge (i + 1) true i = true :=
        fun i hi => ⟨hmono.1 _ _ _ (hfull1 i hi).1, hmono.1 _ _ _ (hfull1 i hi).2⟩
      exact (samePieceMerged_fullEdge_paths_and_depth k hfullFin k (Nat.le_refl k)).2
  have hlen_le2 : ∀ j, j < k + 1 →
      ((runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).state.cache j).length ≤ 2 := by
    intro j hj
    have hsub : ∀ pc ∈ (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).state.cache j,
        pc ∈ [samePieceXLo j, samePieceXHi j] := by
      intro pc hpc
      cases hcacheInv.2 j (by omega) pc hpc with
      | inl h => subst h; exact List.Mem.head _
      | inr h => subst h; exact List.Mem.tail _ (List.Mem.head _)
    exact nodup_length_le_of_subset _ _ (hcacheInv.1 j) hsub
  have hW2 : maxWidth (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).state.cache
      (samePieceMergedDiamondDAG k).length ≤ 2 := by
    rw [hlen]; exact maxWidth_le_of_all_le _ 2 (k + 1) hlen_le2
  have hmiss : (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).totalMisses ≤ 2 * (k + 1) := by
    have hm := hsp.2.2.2.2.1
    dsimp only [emptyCrossState] at heq ⊢
    rw [← heq.2.2.1, ← heq.2.1, hlen, sumWidths_empty, Nat.add_zero] at hm
    rw [hm]; exact sumWidths_le_two_mul_succ _ (k + 1) hlen_le2
  have hcalls : (runDAGQueries1QLog (samePieceMergedDiamondDAG k) C0 emptyCrossState qs).totalCalls ≤ qs.length + 4 * (k + 1) := by
    have hc := hsp.2.2.2.2.2.1
    dsimp only [emptyCrossState] at heq ⊢
    rw [← heq.2.2.2.1, ← heq.2.2.1] at hc
    dsimp only [emptyCrossState] at hmiss; omega
  exact ⟨by rw [heq.1]; exact hsp.1, h1q0, hcum0, hact_k, hW2, hmiss, hcalls⟩

-- =============================================================================
-- SECTION 3: THEOREM 2 — `multiQueryStaggeredDAG k` EXPONENTIAL SEPARATION
--            BETWEEN PER-QUERY `activeCrossDepth1Q` (`= 0 ≤ 1`) AND
--            CUMULATIVE `activeCrossDepth` (`= k`, CEILING `2^k`)
-- =============================================================================

/-- `k`-level unshielded staggered diamond `CompDAG` (`k + 1` gates, `2^k` static paths). -/
def multiQueryStaggeredDAG (k : Nat) : List DAGGate :=
  samePieceMergedDiamondDAG k

/-- Minimal 2-query staggered batch triggering ALL `k` left miss-edges on Query 1 (`2^k + 2`)
    and ALL `k` right miss-edges on Query 2 (`2^k + 1`)! -/
def staggeredPairQueries (k : Nat) : List (Nat × Dyad) :=
  [(k, Dyad.ofNat (2 ^ k + 2)), (k, Dyad.ofNat (2 ^ k + 1))]

/-- Exact `k`-query distinct staggered batch (`length = k` for `k ≥ 2`, all `k` distinct points!). -/
def staggeredKQueries (k : Nat) : List (Nat × Dyad) :=
  (k, Dyad.ofNat (2 ^ k + 2)) :: (k, Dyad.ofNat (2 ^ k + 1)) ::
    buildList (fun j => (k, Dyad.ofNat (2 ^ k + 3 + j))) (k - 2)

/-- Transition piece built by Query 2 (`x_2 = 2^k + 1`) at each stage `j ≤ k`. -/
def staggeredTrPiece : Nat → MergedBitPiece
  | 0 => MergedBitPiece.pieceGenXLow
  | j + 1 => MergedBitPiece.comp (samePieceXHi j) (staggeredTrPiece j)

private theorem staggered_query1_exact (k C0 : Nat) :
    ∀ (fuel j : Nat) (st : CrossQueryState) (x : Dyad),
      j ≤ k → j < fuel → Dyad.Lt (Dyad.ofNat (2 ^ j + 1)) x →
      (∀ i, i ≤ j → st.cache i = []) →
      (∀ i, i < k → st.activeCrossEdge (i + 1) true i = false) →
      let r := evalGateCrossLog (multiQueryStaggeredDAG k) C0 fuel st j x
      r.piece = samePieceXHi j ∧
      Dyad.Eqv r.out (Dyad.sub x (Dyad.ofNat (2 ^ j))) ∧
      (∀ i, i ≤ j → r.state.cache i = [samePieceXHi i]) ∧
      (∀ i, j < i → r.state.cache i = st.cache i) ∧
      (∀ i, i < j → r.state.activeCrossEdge (i + 1) false i = true ∧
                     r.state.strictCrossEdge (i + 1) false i = true) ∧
      (∀ i, i < k → r.state.activeCrossEdge (i + 1) true i = false) ∧
      r.misses = j + 1 := by
  unfold multiQueryStaggeredDAG
  intro fuel
  induction fuel with
  | zero => intro j _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro j st x hjk hf hx hempty hnoR
    unfold evalGateCrossLog; dsimp only
    rw [hempty j (Nat.le_refl j)]; dsimp only [findCoveringPiece]
    cases j with
    | zero =>
      rw [samePieceMergedDiamondDAG_gate_zero k]; dsimp only
      have hx2 : Dyad.Lt Dyad.two x := dyad_two_lt_of_ofNat_ge2 (by omega) hx
      have hleb : Dyad.leb x Dyad.two = false := Dyad.leb_false_iff.mpr hx2
      have hpc : MergedBitPiece.pieceGenX x = samePieceXHi 0 := by
        unfold MergedBitPiece.pieceGenX samePieceXHi; rw [hleb]; rfl
      rw [hpc]
      refine ⟨rfl, (samePieceXHi_spec 0).2 x, ?_, ?_, fun _ hi => by omega, hnoR, rfl⟩
      · intro i hi; have h0 : i = 0 := by omega
        subst h0; unfold insertCacheCross insertAt; simp [hempty 0 (Nat.le_refl 0)]
      · intro i hi; unfold insertCacheCross insertAt; simp [show i ≠ 0 by omega]
    | succ m =>
      rw [samePieceMergedDiamondDAG_gate_succ k m (by omega)]; dsimp only
      have hxm : Dyad.Lt (Dyad.ofNat (2 ^ m + 1)) x :=
        dyad_ofNat_lt_of_le (by rw [Nat.pow_succ]; have := Nat.one_le_pow m 2 (by decide); omega) hx
      let st1 := recordCallEdges (samePieceMergedDiamondDAG k) st (m + 1) false m x
      have hst1_crL : st1.activeCrossEdge (m + 1) false m = true := by
        dsimp only [st1]; unfold recordCallEdges; rw [hempty m (by omega)]
        dsimp only [findCoveringPiece, Option.isNone]; exact setBranchEdge_self _ _ _ _
      have hst1_stL : st1.strictCrossEdge (m + 1) false m = true := by
        dsimp only [st1]; unfold recordCallEdges; rw [hempty m (by omega), samePieceMergedDiamondDAG_unshielded]
        dsimp only [findCoveringPiece, Option.isNone]; exact setBranchEdge_self _ _ _ _
      have hnoR1 : ∀ i, i < k → st1.activeCrossEdge (i + 1) true i = false := by
        intro i hi; dsimp only [st1]; unfold recordCallEdges; dsimp only
        cases (findCoveringPiece (st.cache m) x).isNone with
        | false => exact hnoR i hi
        | true => simp only [ite_true]; rw [setBranchEdge_ne (fun h => by cases h.2.1)]; exact hnoR i hi
      have hr1 := ih m st1 x (by omega) (by omega) hxm (fun i hi => hempty i (by omega)) hnoR1
      generalize hr1eq : evalGateCrossLog (samePieceMergedDiamondDAG k) C0 f st1 m x = r1 at hr1 ⊢
      rcases hr1 with ⟨hp1, hout1, hc1_le, hc1_gt, hcr1, hnoR_r1, hm1⟩
      have hy_gt : Dyad.Lt (Dyad.ofNat (2 ^ m + 1)) r1.out := by
        have hsub : Dyad.Lt (Dyad.ofNat (2 ^ m + 1)) (Dyad.sub x (Dyad.ofNat (2 ^ m))) := by
          rw [dyad_ofNat_lt_sub_ofNat_iff]
          have hpow : (2 ^ m + 1) + 2 ^ m = 2 ^ (m + 1) + 1 := by rw [Nat.pow_succ]; omega
          rwa [hpow]
        exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hout1)).mp hsub
      have hdHi : (samePieceXHi m).inDomBool r1.out = true :=
        ((samePieceXHi m).inDomBool_true_iff r1.out).mpr (((samePieceXHi_spec m).1 r1.out).mpr hy_gt)
      have hfindR : findCoveringPiece (r1.state.cache m) r1.out = some (samePieceXHi m) := by
        rw [hc1_le m (Nat.le_refl m)]; unfold findCoveringPiece; rw [hdHi]; rfl
      let st2 := recordCallEdges (samePieceMergedDiamondDAG k) r1.state (m + 1) true m r1.out
      have hst2_cache : st2.cache = r1.state.cache := rfl
      have hst2_cr : st2.activeCrossEdge = r1.state.activeCrossEdge := by
        dsimp only [st2]; unfold recordCallEdges; dsimp only; rw [hfindR]; rfl
      have hst2_st : st2.strictCrossEdge = r1.state.strictCrossEdge := by
        dsimp only [st2]; unfold recordCallEdges; dsimp only; rw [hfindR]; rfl
      have hr2_eq : evalGateCrossLog (samePieceMergedDiamondDAG k) C0 f st2 m r1.out =
          ⟨samePieceXHi m, (samePieceXHi m).apply r1.out, st2, 0, 1, (st2.cache m).length + C0⟩ := by
        have hfpos : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rcases hfpos with ⟨f', hf'⟩; subst hf'
        unfold evalGateCrossLog; rw [hst2_cache, hfindR]
      rw [hr2_eq]; dsimp only
      have hcomp : MergedBitPiece.comp r1.piece (samePieceXHi m) = samePieceXHi (m + 1) := by rw [hp1]; rfl
      rw [hcomp]
      have hmono_r1 := evalGateCrossLog_edgesMono (samePieceMergedDiamondDAG k) C0 f st1 m x
      rw [hr1eq] at hmono_r1
      refine ⟨rfl, (samePieceXHi_spec (m + 1)).2 x, ?_, ?_, ?_, ?_, by omega⟩
      · intro i hi; unfold insertCacheCross insertAt; rw [hst2_cache]
        by_cases him : i = m + 1
        · subst him; simp only [ite_true]; rw [hc1_gt (m + 1) (by omega)]; dsimp only [st1, recordCallEdges]
          rw [hempty (m + 1) (Nat.le_refl _)]
        · simp only [him, ite_false]; exact hc1_le i (by omega)
      · intro i hi; unfold insertCacheCross insertAt; rw [hst2_cache]
        simp only [show i ≠ m + 1 by omega, ite_false]; exact hc1_gt i (by omega)
      · intro i hi; unfold insertCacheCross; dsimp only; rw [hst2_cr, hst2_st]
        by_cases him : i = m
        · subst him; exact ⟨hmono_r1.2.1 _ _ _ hst1_crL, hmono_r1.2.2 _ _ _ hst1_stL⟩
        · exact hcr1 i (by omega)
      · intro i hi; unfold insertCacheCross; dsimp only; rw [hst2_cr]; exact hnoR_r1 i hi

private theorem staggered_query2_exact (k C0 : Nat) :
    ∀ (fuel j : Nat) (st : CrossQueryState) (x : Dyad),
      j ≤ k → j < fuel → Dyad.Eqv x (Dyad.ofNat (2 ^ j + 1)) →
      (∀ i, i ≤ j → st.cache i = [samePieceXHi i]) →
      (∀ i, i < k → st.activeCrossEdge (i + 1) false i = false) →
      let r := evalGateCrossLog (multiQueryStaggeredDAG k) C0 fuel st j x
      r.piece = staggeredTrPiece j ∧
      (∀ i, i ≤ j → r.state.cache i = [staggeredTrPiece i, samePieceXHi i]) ∧
      (∀ i, j < i → r.state.cache i = st.cache i) ∧
      (∀ i, i < j → r.state.activeCrossEdge (i + 1) true i = true ∧
                     r.state.strictCrossEdge (i + 1) true i = true) ∧
      (∀ i, i < k → r.state.activeCrossEdge (i + 1) false i = false) ∧
      r.misses = j + 1 := by
  unfold multiQueryStaggeredDAG
  intro fuel
  induction fuel with
  | zero => intro j _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro j st x hjk hf hxEq hcache hnoL
    have hnotHi : (samePieceXHi j).inDomBool x = false := by
      cases hb : (samePieceXHi j).inDomBool x with
      | false => rfl
      | true =>
        have hlt := ((samePieceXHi_spec j).1 x).mp (((samePieceXHi j).inDomBool_true_iff x).mp hb)
        have hself := (Dyad.lt_congr (Dyad.eqv_refl _) hxEq).mp hlt
        exact False.elim (Dyad.lt_irrefl hself)
    unfold evalGateCrossLog; dsimp only
    rw [hcache j (Nat.le_refl j)]; dsimp only [findCoveringPiece]; rw [hnotHi]
    simp only [Bool.false_eq_true, ite_false]
    cases j with
    | zero =>
      rw [samePieceMergedDiamondDAG_gate_zero k]; dsimp only
      have hx2 : Dyad.Le x Dyad.two :=
        (Dyad.le_congr (Dyad.eqv_symm hxEq) (Dyad.eqv_refl Dyad.two)).mp (Dyad.le_refl Dyad.two)
      have hleb : Dyad.leb x Dyad.two = true := Dyad.leb_true_iff.mpr hx2
      have hpc : MergedBitPiece.pieceGenX x = staggeredTrPiece 0 := by
        unfold MergedBitPiece.pieceGenX staggeredTrPiece; rw [hleb]; rfl
      rw [hpc]
      refine ⟨rfl, ?_, ?_, fun _ hi => by omega, hnoL, rfl⟩
      · intro i hi; have h0 : i = 0 := by omega
        subst h0; unfold insertCacheCross insertAt; simp [hcache 0 (Nat.le_refl 0)]
      · intro i hi; unfold insertCacheCross insertAt; simp [show i ≠ 0 by omega]
    | succ m =>
      rw [samePieceMergedDiamondDAG_gate_succ k m (by omega)]; dsimp only
      have hxm_lt : Dyad.Lt (Dyad.ofNat (2 ^ m + 1)) x := by
        have hltNat : Dyad.Lt (Dyad.ofNat (2 ^ m + 1)) (Dyad.ofNat (2 ^ (m + 1) + 1)) := by
          unfold Dyad.Lt Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]
          have := Nat.one_le_pow m 2 (by decide); rw [Nat.pow_succ]; omega
        exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hxEq)).mp hltNat
      have hdHi_m : (samePieceXHi m).inDomBool x = true :=
        ((samePieceXHi m).inDomBool_true_iff x).mpr (((samePieceXHi_spec m).1 x).mpr hxm_lt)
      have hfindL : findCoveringPiece (st.cache m) x = some (samePieceXHi m) := by
        rw [hcache m (by omega)]; unfold findCoveringPiece; rw [hdHi_m]; rfl
      -- Left branch ALWAYS HITS `samePieceXHi m` (NEVER sets `(m+1, false, m)`!)
      let st1 := recordCallEdges (samePieceMergedDiamondDAG k) st (m + 1) false m x
      have hst1_cache : st1.cache = st.cache := rfl
      have hst1_cr : st1.activeCrossEdge = st.activeCrossEdge := by
        dsimp only [st1]; unfold recordCallEdges; dsimp only; rw [hfindL]; rfl
      have hr1_eq : evalGateCrossLog (samePieceMergedDiamondDAG k) C0 f st1 m x =
          ⟨samePieceXHi m, (samePieceXHi m).apply x, st1, 0, 1, (st1.cache m).length + C0⟩ := by
        have hfpos : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rcases hfpos with ⟨f', hf'⟩; subst hf'
        unfold evalGateCrossLog; rw [hst1_cache, hfindL]
      rw [hr1_eq]; dsimp only
      -- Output `y1 = (samePieceXHi m).apply x ≈ 2^m + 1`, so Right branch ALWAYS MISSES!
      have hy1_eqv : Dyad.Eqv ((samePieceXHi m).apply x) (Dyad.ofNat (2 ^ m + 1)) := by
        have h1 := (samePieceXHi_spec m).2 x
        have h2 := Dyad.sub_congr hxEq (Dyad.eqv_refl (Dyad.ofNat (2 ^ m)))
        have h3 : Dyad.Eqv (Dyad.sub (Dyad.ofNat (2 ^ (m + 1) + 1)) (Dyad.ofNat (2 ^ m))) (Dyad.ofNat (2 ^ m + 1)) := by
          unfold Dyad.Eqv Dyad.sub Dyad.ofNat; dsimp only
          simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
          rw [Nat.pow_succ]; omega
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 h3)
      have hnotHi_m : (samePieceXHi m).inDomBool ((samePieceXHi m).apply x) = false := by
        cases hb : (samePieceXHi m).inDomBool ((samePieceXHi m).apply x) with
        | false => rfl
        | true =>
          have hlt := ((samePieceXHi_spec m).1 _).mp (((samePieceXHi m).inDomBool_true_iff _).mp hb)
          exact False.elim (Dyad.lt_irrefl ((Dyad.lt_congr (Dyad.eqv_refl _) hy1_eqv).mp hlt))
      have hfindR : findCoveringPiece (st1.cache m) ((samePieceXHi m).apply x) = none := by
        rw [hst1_cache, hcache m (by omega)]; unfold findCoveringPiece; rw [hnotHi_m]; rfl
      let st2 := recordCallEdges (samePieceMergedDiamondDAG k) st1 (m + 1) true m ((samePieceXHi m).apply x)
      have hst2_crR : st2.activeCrossEdge (m + 1) true m = true := by
        dsimp only [st2]; unfold recordCallEdges; dsimp only; rw [hfindR]
        exact setBranchEdge_self _ _ _ _
      have hst2_stR : st2.strictCrossEdge (m + 1) true m = true := by
        dsimp only [st2]; unfold recordCallEdges; dsimp only; rw [hfindR, samePieceMergedDiamondDAG_unshielded]
        exact setBranchEdge_self _ _ _ _
      have hnoL2 : ∀ i, i < k → st2.activeCrossEdge (i + 1) false i = false := by
        intro i hi; dsimp only [st2]; unfold recordCallEdges; dsimp only; rw [hfindR]
        dsimp only [Option.isNone]; simp only [ite_true]
        rw [setBranchEdge_ne (fun h => by cases h.2.1), hst1_cr]; exact hnoL i hi
      have hr2 := ih m st2 ((samePieceXHi m).apply x) (by omega) (by omega) hy1_eqv
        (fun i hi => hcache i (by omega)) hnoL2
      generalize hr2eq : evalGateCrossLog (samePieceMergedDiamondDAG k) C0 f st2 m ((samePieceXHi m).apply x) = r2 at hr2 ⊢
      rcases hr2 with ⟨hp2, hc2_le, hc2_gt, hcr2, hnoL_r2, hm2⟩
      have hcomp : MergedBitPiece.comp (samePieceXHi m) r2.piece = staggeredTrPiece (m + 1) := by rw [hp2]; rfl
      rw [hcomp]
      have hmono_r2 := evalGateCrossLog_edgesMono (samePieceMergedDiamondDAG k) C0 f st2 m ((samePieceXHi m).apply x)
      rw [hr2eq] at hmono_r2
      refine ⟨rfl, ?_, ?_, ?_, hnoL_r2, by omega⟩
      · intro i hi; unfold insertCacheCross insertAt
        by_cases him : i = m + 1
        · subst him; simp only [ite_true]; rw [hc2_gt (m + 1) (by omega)]; exact congrArg _ (hcache (m + 1) (Nat.le_refl _))
        · simp only [him, ite_false]; exact hc2_le i (by omega)
      · intro i hi; unfold insertCacheCross insertAt
        simp only [show i ≠ m + 1 by omega, ite_false]; exact hc2_gt i (by omega)
      · intro i hi; unfold insertCacheCross; dsimp only
        by_cases him : i = m
        · subst him; exact ⟨hmono_r2.2.1 _ _ _ hst2_crR, hmono_r2.2.2 _ _ _ hst2_stR⟩
        · exact hcr2 i (by omega)

private theorem staggered_tail_hits_all (k C0 : Nat) :
    ∀ (m : Nat) (st : CrossQueryState),
      st.cache k = [staggeredTrPiece k, samePieceXHi k] →
      let tail := buildList (fun j => (k, Dyad.ofNat (2 ^ k + 3 + j))) m
      let res := runDAGQueries1QLog (multiQueryStaggeredDAG k) C0 st tail
      res.state.cache = st.cache ∧
      res.totalMisses = 0 ∧
      CrossEdgesMono st res.state ∧
      (∀ qLog ∈ res.perQueryLogs, qLog.root = k ∧ ∀ p br c, qLog.activeCross1Q p br c = false) := by
  -- Prove for ANY list of queries `(k, Dyad.ofNat (2 ^ k + 3 + j))`!
  have aux : ∀ (l : List (Nat × Dyad)) (st : CrossQueryState),
      st.cache k = [staggeredTrPiece k, samePieceXHi k] →
      (∀ q ∈ l, q.1 = k ∧ Dyad.Lt (Dyad.ofNat (2 ^ k + 1)) q.2) →
      let res := runDAGQueries1QLog (multiQueryStaggeredDAG k) C0 st l
      res.state.cache = st.cache ∧
      res.totalMisses = 0 ∧
      CrossEdgesMono st res.state ∧
      (∀ qLog ∈ res.perQueryLogs, qLog.root = k ∧ ∀ p br c, qLog.activeCross1Q p br c = false) := by
    intro l
    induction l with
    | nil => intro st _ _; exact ⟨rfl, rfl, crossEdgesMono_refl st, fun _ h => by cases h⟩
    | cons hd tl ih =>
      rcases hd with ⟨v, x⟩
      intro st hck hall
      rcases hall (v, x) (List.Mem.head _) with ⟨hv, hx⟩
      dsimp only at hv hx
      subst v
      unfold runDAGQueries1QLog; dsimp only
      have hdHi : (samePieceXHi k).inDomBool x = true :=
        ((samePieceXHi k).inDomBool_true_iff x).mpr (((samePieceXHi_spec k).1 x).mpr hx)
      have hhit : ∃ pc, findCoveringPiece (st.cache k) x = some pc := by
        rw [hck]; unfold findCoveringPiece
        cases (staggeredTrPiece k).inDomBool x with
        | true => exact ⟨staggeredTrPiece k, rfl⟩
        | false => simp only [Bool.false_eq_true, ite_false]; unfold findCoveringPiece; rw [hdHi]; exact ⟨samePieceXHi k, rfl⟩
      rcases hhit with ⟨pc, hpc⟩
      let stFresh : CrossQueryState := ⟨st.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩
      have hev : evalGateCrossLog (multiQueryStaggeredDAG k) C0 (k + 1) stFresh k x =
          ⟨pc, pc.apply x, stFresh, 0, 1, (st.cache k).length + C0⟩ := by
        unfold evalGateCrossLog; dsimp only [stFresh]; rw [hpc]
      rw [hev]; dsimp only
      have hnext_ck : (unionCrossState st stFresh).cache k = [staggeredTrPiece k, samePieceXHi k] := hck
      have hih := ih (unionCrossState st stFresh) hnext_ck (fun q hq => hall q (List.Mem.tail _ hq))
      refine ⟨hih.1, by omega, crossEdgesMono_trans (crossEdgesMono_unionCrossState_left st stFresh) hih.2.2.1, ?_⟩
      intro qLog hm
      cases hm with
      | head => exact ⟨rfl, fun _ _ _ => rfl⟩
      | tail _ ht => exact hih.2.2.2 qLog ht
  intro m st hck
  refine aux _ st hck ?_
  intro q hq
  -- Extract index from `buildList` membership via a tiny lemma
  have hmem_build : ∀ (f : Nat → Nat × Dyad) (n : Nat) (y : Nat × Dyad),
      y ∈ buildList f n → ∃ j, j < n ∧ y = f j := by
    intro f n
    induction n with
    | zero => intro _ h; cases h
    | succ r ihr =>
      intro y h
      have hcat : buildList f (r + 1) = buildList f r ++ [f r] := rfl
      rw [hcat, List.mem_append] at h
      cases h with
      | inl hl =>
        rcases ihr y hl with ⟨j, hj, hy⟩; exact ⟨j, by omega, hy⟩
      | inr hr =>
        cases hr with
        | head => exact ⟨r, Nat.lt_succ_self r, rfl⟩
        | tail _ ht => cases ht
  rcases hmem_build _ m q hq with ⟨j, _, hqeq⟩
  rw [hqeq]; dsimp only
  refine ⟨rfl, ?_⟩
  unfold Dyad.Lt Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; omega

/-- **HEADLINE THEOREM 2 (`theorem_multiQuery_staggered_separates_1Q_from_cumulative` — 100% Choice-Free)**:
    Proves an **EXPONENTIAL separation between per-query `activeCrossDepth1Q` (`= 0 ≤ 1`)
    and cumulative `activeCrossDepth` (`= k`, ceiling `2^k`)** on `multiQueryStaggeredDAG k`
    (`k + 1` unshielded gates, `2^k` static paths), formally capturing `Cpl4` & `Comm4_Sq × L^32`'s
    `65B` diagnostic:
    1. **Minimal 2-Query Staggered Batch (`staggeredPairQueries k`, ∀ `k : Nat`)**:
       - Cumulative `activeCrossDepth = k`, `strictActiveCrossDepth = k`, `activeCrossPathsTo = 2 ^ k`
         (`sumBranchRootPaths = 2 * 2^k` — exponential!);
       - YET EVERY individual query `qLog ∈ res.perQueryLogs` has **`activeCrossDepth1Q = 0 ≤ 1`**
         AND `activeCrossPathsTo = 1` (`sum1QActiveCrossPaths = 2`!);
       - **`maxWidth ≤ 2`** AND `totalMisses = 2 * (k + 1)`!
    2. **Exact `k`-Query Distinct Staggered Batch (`staggeredKQueries k`, ∀ `k ≥ 2`)**:
       - `qs.length = k`, `OutputsSound`;
       - Cumulative `activeCrossDepth = k` (`activeCrossPathsTo = 2 ^ k`, cumulative ceiling `k · 2^k`);
       - YET EVERY individual query has **`activeCrossDepth1Q = 0 ≤ 1`**;
       - **`maxWidth ≤ 2`** AND `totalMisses = 2 * (k + 1)`! -/
theorem theorem_multiQuery_staggered_separates_1Q_from_cumulative (k C0 : Nat) :
    let dag := multiQueryStaggeredDAG k
    DAGWF dag ∧
    staticPathsTo dag 0 k = 2 ^ k ∧
    staticDiamondDepth dag 0 k = k ∧
    -- (1) Minimal 2-query staggered separation (∀ k : Nat)
    (let res2 := runDAGQueries1QLog dag C0 emptyCrossState (staggeredPairQueries k)
     OutputsSound dag (staggeredPairQueries k) res2.outputs ∧
     activeCrossDepth dag res2.state.activeCrossEdge 0 k = k ∧
     strictActiveCrossDepth dag res2.state.strictCrossEdge 0 k = k ∧
     activeCrossPathsTo dag res2.state.activeCrossEdge 0 k = 2 ^ k ∧
     (∀ qLog ∈ res2.perQueryLogs, activeCrossDepth1Q dag qLog 0 = 0 ∧ activeCrossDepth1Q dag qLog 0 ≤ 1) ∧
     sum1QActiveCrossPaths dag 0 res2.perQueryLogs = 2 ∧
     maxWidth res2.state.cache dag.length ≤ 2 ∧
     res2.totalMisses = 2 * (k + 1)) ∧
    -- (2) Exact k-query distinct staggered batch (∀ k ≥ 2)
    (2 ≤ k →
     let qsK := staggeredKQueries k
     let resK := runDAGQueries1QLog dag C0 emptyCrossState qsK
     qsK.length = k ∧
     OutputsSound dag qsK resK.outputs ∧
     activeCrossDepth dag resK.state.activeCrossEdge 0 k = k ∧
     strictActiveCrossDepth dag resK.state.strictCrossEdge 0 k = k ∧
     activeCrossPathsTo dag resK.state.activeCrossEdge 0 k = 2 ^ k ∧
     (∀ qLog ∈ resK.perQueryLogs, activeCrossDepth1Q dag qLog 0 = 0 ∧ activeCrossDepth1Q dag qLog 0 ≤ 1) ∧
     maxWidth resK.state.cache dag.length ≤ 2 ∧
     resK.totalMisses = 2 * (k + 1)) := by
  dsimp only
  have hwf := samePieceMergedDiamondDAG_wf k
  have hlen := samePieceMergedDiamondDAG_length k
  have hst := samePieceMergedDiamondDAG_staticPaths_and_depth k
  -- Shared 2-query computation
  have hx1_gt : Dyad.Lt (Dyad.ofNat (2 ^ k + 1)) (Dyad.ofNat (2 ^ k + 2)) := by
    unfold Dyad.Lt Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; omega
  have hq1 := staggered_query1_exact k C0 (k + 1) k emptyCrossState (Dyad.ofNat (2 ^ k + 2))
    (Nat.le_refl k) (Nat.lt_succ_self k) hx1_gt (fun _ _ => rfl) (fun _ _ => rfl)
  generalize hr1eq : evalGateCrossLog (multiQueryStaggeredDAG k) C0 (k + 1) emptyCrossState k (Dyad.ofNat (2 ^ k + 2)) = r1 at hq1
  rcases hq1 with ⟨_, _, hc1_le, _, hcr1, hnoR1, hm1⟩
  let st1Next := unionCrossState emptyCrossState r1.state
  let st2Fresh : CrossQueryState := ⟨st1Next.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩
  have hq2 := staggered_query2_exact k C0 (k + 1) k st2Fresh (Dyad.ofNat (2 ^ k + 1))
    (Nat.le_refl k) (Nat.lt_succ_self k) (Dyad.eqv_refl _) hc1_le (fun _ _ => rfl)
  generalize hr2eq : evalGateCrossLog (multiQueryStaggeredDAG k) C0 (k + 1) st2Fresh k (Dyad.ofNat (2 ^ k + 1)) = r2 at hq2
  rcases hq2 with ⟨_, hc2_le, _, hcr2, hnoL2, hm2⟩
  let st2Next := unionCrossState st1Next r2.state
  -- Full cumulative edges after Query 1 + Query 2!
  have hfull_cr : ∀ i, i < k → st2Next.activeCrossEdge (i + 1) false i = true ∧ st2Next.activeCrossEdge (i + 1) true i = true := by
    intro i hi
    dsimp only [st2Next, st1Next, unionCrossState]
    constructor
    · exact branchEdgeMono_union_left _ _ _ _ _ (branchEdgeMono_union_right _ _ _ _ _ (hcr1 i hi).1)
    · exact branchEdgeMono_union_right _ _ _ _ _ (hcr2 i hi).1
  have hfull_st : ∀ i, i < k → st2Next.strictCrossEdge (i + 1) false i = true ∧ st2Next.strictCrossEdge (i + 1) true i = true := by
    intro i hi
    dsimp only [st2Next, st1Next, unionCrossState]
    constructor
    · exact branchEdgeMono_union_left _ _ _ _ _ (branchEdgeMono_union_right _ _ _ _ _ (hcr1 i hi).2)
    · exact branchEdgeMono_union_right _ _ _ _ _ (hcr2 i hi).2
  have hW_st2 : maxWidth st2Next.cache (multiQueryStaggeredDAG k).length ≤ 2 := by
    change maxWidth r2.state.cache (samePieceMergedDiamondDAG k).length ≤ 2
    rw [hlen]; apply maxWidth_le_of_all_le; intro j hj; rw [hc2_le j (by omega)]; exact Nat.le_refl 2
  have h1q_q1_d : activeCrossDepth (multiQueryStaggeredDAG k) r1.state.activeCrossEdge 0 k = 0 :=
    samePieceMerged_oneSided_depth_zero k (Or.inl hnoR1) 0 k (Nat.le_refl k)
  have h1q_q2_d : activeCrossDepth (multiQueryStaggeredDAG k) r2.state.activeCrossEdge 0 k = 0 :=
    samePieceMerged_oneSided_depth_zero k (Or.inr hnoL2) 0 k (Nat.le_refl k)
  have h1q_q1_p : activeCrossPathsTo (multiQueryStaggeredDAG k) r1.state.activeCrossEdge 0 k = 1 :=
    samePieceMerged_oneSided_paths_one k (Or.inl (fun i hi => ⟨(hcr1 i hi).1, hnoR1 i hi⟩)) k (Nat.le_refl k)
  have h1q_q2_p : activeCrossPathsTo (multiQueryStaggeredDAG k) r2.state.activeCrossEdge 0 k = 1 :=
    samePieceMerged_oneSided_paths_one k (Or.inr (fun i hi => ⟨hnoL2 i hi, (hcr2 i hi).1⟩)) k (Nat.le_refl k)
  have hpos_ofNat : ∀ n, 1 ≤ n → Dyad.Lt Dyad.zero (Dyad.ofNat n) := by
    intro n hn; unfold Dyad.Lt Dyad.zero Dyad.ofNat; dsimp only; simp only [Int.pow_zero, Int.mul_one]; omega
  refine ⟨hwf, hst.1, hst.2, ?_, ?_⟩
  · -- (1) Minimal 2-query staggered separation
    have hval2 : QueriesValid (multiQueryStaggeredDAG k).length (staggeredPairQueries k) := by
      unfold multiQueryStaggeredDAG staggeredPairQueries; rw [hlen]
      exact ⟨by omega, hpos_ofNat _ (by omega), ⟨by omega, hpos_ofNat _ (by omega), trivial⟩⟩
    have heq2 := runDAGQueries1QLog_eq_runDAGQueries (multiQueryStaggeredDAG k) C0 (staggeredPairQueries k) emptyCrossState
    have hsp2 := runDAGQueries_spec hwf C0 (staggeredPairQueries k) emptyCache hval2 (cacheSound_empty _) cacheNoDup_empty
    have hres2_eq : runDAGQueries1QLog (multiQueryStaggeredDAG k) C0 emptyCrossState (staggeredPairQueries k) =
        ⟨[r1.out, r2.out], st2Next,
         [⟨k, Dyad.ofNat (2 ^ k + 2), r1.state.actEdge, r1.state.activeCrossEdge, r1.state.strictCrossEdge⟩,
          ⟨k, Dyad.ofNat (2 ^ k + 1), r2.state.actEdge, r2.state.activeCrossEdge, r2.state.strictCrossEdge⟩],
         r1.misses + (r2.misses + 0), r1.calls + (r2.calls + 0), r1.ramOps + (r2.ramOps + 0)⟩ := by
      unfold staggeredPairQueries
      unfold runDAGQueries1QLog; dsimp only
      have h1 : evalGateCrossLog (multiQueryStaggeredDAG k) C0 (k + 1)
          ⟨emptyCrossState.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩ k (Dyad.ofNat (2 ^ k + 2)) = r1 := hr1eq
      rw [h1]
      unfold runDAGQueries1QLog; dsimp only
      have h2 : evalGateCrossLog (multiQueryStaggeredDAG k) C0 (k + 1)
          ⟨(unionCrossState emptyCrossState r1.state).cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩ k (Dyad.ofNat (2 ^ k + 1)) = r2 := hr2eq
      rw [h2]
      unfold runDAGQueries1QLog; dsimp only
    have hcum_cr := samePieceMerged_fullEdge_paths_and_depth k hfull_cr k (Nat.le_refl k)
    have hcum_st := samePieceMerged_fullEdge_paths_and_depth k hfull_st k (Nat.le_refl k)
    refine ⟨by rw [heq2.1]; exact hsp2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hres2_eq]; exact hcum_cr.2
    · rw [hres2_eq]; exact hcum_st.2
    · rw [hres2_eq]; exact hcum_cr.1
    · rw [hres2_eq]; intro qLog hm
      cases hm with
      | head => exact ⟨h1q_q1_d, Nat.le_trans (Nat.le_of_eq h1q_q1_d) (Nat.zero_le 1)⟩
      | tail _ ht =>
        cases ht with
        | head => exact ⟨h1q_q2_d, Nat.le_trans (Nat.le_of_eq h1q_q2_d) (Nat.zero_le 1)⟩
        | tail _ ht2 => cases ht2
    · rw [hres2_eq]; unfold sum1QActiveCrossPaths; unfold sum1QActiveCrossPaths; unfold sum1QActiveCrossPaths
      dsimp only; rw [h1q_q1_p, h1q_q2_p]
    · rw [hres2_eq]; exact hW_st2
    · rw [hres2_eq]; dsimp only; omega
  · -- (2) Exact k-query distinct staggered batch (`2 ≤ k`)
    intro hk2
    have hlenK : (staggeredKQueries k).length = k := by
      unfold staggeredKQueries; simp only [List.length_cons, buildList_length]; omega
    have hvalK : QueriesValid (multiQueryStaggeredDAG k).length (staggeredKQueries k) := by
      unfold multiQueryStaggeredDAG staggeredKQueries; rw [hlen]
      refine ⟨by omega, hpos_ofNat _ (by omega), ⟨by omega, hpos_ofNat _ (by omega), ?_⟩⟩
      have auxV : ∀ m, QueriesValid (k + 1) (buildList (fun j => (k, Dyad.ofNat (2 ^ k + 3 + j))) m) := by
        intro m; induction m with
        | zero => trivial
        | succ r ihr =>
          have hcat : buildList (fun j => (k, Dyad.ofNat (2 ^ k + 3 + j))) (r + 1) =
              buildList (fun j => (k, Dyad.ofNat (2 ^ k + 3 + j))) r ++ [(k, Dyad.ofNat (2 ^ k + 3 + r))] := rfl
          rw [hcat]
          have hApp : ∀ l1 l2, QueriesValid (k + 1) l1 → QueriesValid (k + 1) l2 → QueriesValid (k + 1) (l1 ++ l2) := by
            intro l1; induction l1 with
            | nil => intro _ _ h2; exact h2
            | cons a t ih1 =>
              rcases a with ⟨va, xa⟩; intro l2 ⟨hva, hxa, ht⟩ h2; exact ⟨hva, hxa, ih1 l2 ht h2⟩
          exact hApp _ _ ihr ⟨by omega, hpos_ofNat _ (by omega), trivial⟩
      exact auxV (k - 2)
    have heqK := runDAGQueries1QLog_eq_runDAGQueries (multiQueryStaggeredDAG k) C0 (staggeredKQueries k) emptyCrossState
    have hspK := runDAGQueries_spec hwf C0 (staggeredKQueries k) emptyCache hvalK (cacheSound_empty _) cacheNoDup_empty
    have htail := staggered_tail_hits_all k C0 (k - 2) st2Next (hc2_le k (Nat.le_refl k))
    dsimp only at htail
    generalize hresTeq : runDAGQueries1QLog (multiQueryStaggeredDAG k) C0 st2Next
      (buildList (fun j => (k, Dyad.ofNat (2 ^ k + 3 + j))) (k - 2)) = resT at htail
    rcases htail with ⟨htCache, htMiss, htMono, htLogs⟩
    have hresK_eq : runDAGQueries1QLog (multiQueryStaggeredDAG k) C0 emptyCrossState (staggeredKQueries k) =
        ⟨r1.out :: r2.out :: resT.outputs, resT.state,
         ⟨k, Dyad.ofNat (2 ^ k + 2), r1.state.actEdge, r1.state.activeCrossEdge, r1.state.strictCrossEdge⟩ ::
         ⟨k, Dyad.ofNat (2 ^ k + 1), r2.state.actEdge, r2.state.activeCrossEdge, r2.state.strictCrossEdge⟩ ::
         resT.perQueryLogs,
         r1.misses + (r2.misses + resT.totalMisses),
         r1.calls + (r2.calls + resT.totalCalls),
         r1.ramOps + (r2.ramOps + resT.totalRamOps)⟩ := by
      unfold staggeredKQueries
      unfold runDAGQueries1QLog; dsimp only
      have h1 : evalGateCrossLog (multiQueryStaggeredDAG k) C0 (k + 1)
          ⟨emptyCrossState.cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩ k (Dyad.ofNat (2 ^ k + 2)) = r1 := hr1eq
      rw [h1]
      unfold runDAGQueries1QLog; dsimp only
      have h2 : evalGateCrossLog (multiQueryStaggeredDAG k) C0 (k + 1)
          ⟨(unionCrossState emptyCrossState r1.state).cache, emptyBranchEdge, emptyBranchEdge, emptyBranchEdge⟩ k (Dyad.ofNat (2 ^ k + 1)) = r2 := hr2eq
      rw [h2]
      have h3 : runDAGQueries1QLog (multiQueryStaggeredDAG k) C0 (unionCrossState (unionCrossState emptyCrossState r1.state) r2.state)
          (buildList (fun j => (k, Dyad.ofNat (2 ^ k + 3 + j))) (k - 2)) = resT := hresTeq
      rw [h3]
    have hfull_crK : ∀ i, i < k → resT.state.activeCrossEdge (i + 1) false i = true ∧ resT.state.activeCrossEdge (i + 1) true i = true :=
      fun i hi => ⟨htMono.2.1 _ _ _ (hfull_cr i hi).1, htMono.2.1 _ _ _ (hfull_cr i hi).2⟩
    have hfull_stK : ∀ i, i < k → resT.state.strictCrossEdge (i + 1) false i = true ∧ resT.state.strictCrossEdge (i + 1) true i = true :=
      fun i hi => ⟨htMono.2.2 _ _ _ (hfull_st i hi).1, htMono.2.2 _ _ _ (hfull_st i hi).2⟩
    have hcum_crK := samePieceMerged_fullEdge_paths_and_depth k hfull_crK k (Nat.le_refl k)
    have hcum_stK := samePieceMerged_fullEdge_paths_and_depth k hfull_stK k (Nat.le_refl k)
    refine ⟨hlenK, by rw [heqK.1]; exact hspK.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hresK_eq]; exact hcum_crK.2
    · rw [hresK_eq]; exact hcum_stK.2
    · rw [hresK_eq]; exact hcum_crK.1
    · rw [hresK_eq]; intro qLog hm
      cases hm with
      | head => exact ⟨h1q_q1_d, Nat.le_trans (Nat.le_of_eq h1q_q1_d) (Nat.zero_le 1)⟩
      | tail _ ht =>
        cases ht with
        | head => exact ⟨h1q_q2_d, Nat.le_trans (Nat.le_of_eq h1q_q2_d) (Nat.zero_le 1)⟩
        | tail _ ht2 =>
          rcases htLogs qLog ht2 with ⟨hrk, hzero⟩
          have hd0 : activeCrossDepth1Q (multiQueryStaggeredDAG k) qLog 0 = 0 := by
            unfold activeCrossDepth1Q activeCrossDepth; rw [hrk]
            exact samePieceMerged_oneSided_depth_zero k (Or.inl (fun i _ => hzero (i + 1) true i)) 0 k (Nat.le_refl k)
          exact ⟨hd0, Nat.le_trans (Nat.le_of_eq hd0) (Nat.zero_le 1)⟩
    · rw [hresK_eq]; dsimp only; rw [htCache]; exact hW_st2
    · rw [hresK_eq]; dsimp only; omega

-- =============================================================================
-- SECTION 4: THEOREM 3 — PER-QUERY `1Q` ACTIVE-CROSSING WIDTH BOUND,
--            5-TIER HIERARCHY, & DIRECT `65C` DEGREE-`5(c+1)` /
--            `O(N^{4(c+1)} · log^2 N · log log N)` / `W · log W` CONJECTURE A BRIDGE
-- =============================================================================

/-- Constructive `natLog2` matching Sprint `64C` (`LowDegreeNearLinearOnlineOpNet.lean`) bit-for-bit. -/
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + natLog2Aux fuel (n / 2)

def natLog2 (n : Nat) : Nat :=
  natLog2Aux n n

private theorem natLog2Aux_pow_bound : ∀ (fuel n : Nat), n ≤ fuel → n < 2 ^ (natLog2Aux fuel n + 1) := by
  intro fuel
  induction fuel with
  | zero => intro n hn; simp [natLog2Aux]; omega
  | succ f ih =>
    intro n hn
    unfold natLog2Aux
    by_cases h1 : n ≤ 1
    · rw [if_pos h1]; simp; omega
    · rw [if_neg h1]
      have hsub := ih (n / 2) (by omega)
      have hpow : 2 ^ (1 + natLog2Aux f (n / 2) + 1) = 2 ^ (natLog2Aux f (n / 2) + 1) * 2 := by
        rw [show 1 + natLog2Aux f (n / 2) + 1 = (natLog2Aux f (n / 2) + 1) + 1 by omega, Nat.pow_succ]
      rw [hpow]; omega

theorem natLog2_pow_bound (n : Nat) : n < 2 ^ (natLog2 n + 1) :=
  natLog2Aux_pow_bound n n (Nat.le_refl n)

private theorem natLog2Aux_pow_lower : ∀ (fuel n : Nat), n ≤ fuel → 1 ≤ n → 2 ^ (natLog2Aux fuel n) ≤ n := by
  intro fuel
  induction fuel with
  | zero => intro n hn h1; omega
  | succ f ih =>
    intro n hn h1
    unfold natLog2Aux
    by_cases hle1 : n ≤ 1
    · rw [if_pos hle1]; simp; omega
    · rw [if_neg hle1]
      have hsub := ih (n / 2) (by omega) (by omega)
      have hpow : 2 ^ (1 + natLog2Aux f (n / 2)) = 2 ^ (natLog2Aux f (n / 2)) * 2 := by
        rw [Nat.add_comm, Nat.pow_succ]
      rw [hpow]; omega

theorem natLog2_pow_lower {n : Nat} (h1 : 1 ≤ n) : 2 ^ (natLog2 n) ≤ n :=
  natLog2Aux_pow_lower n n (Nat.le_refl n) h1

private theorem natLog2Aux_mono : ∀ (fuel1 fuel2 a b : Nat), a ≤ fuel1 → b ≤ fuel2 → a ≤ b →
    natLog2Aux fuel1 a ≤ natLog2Aux fuel2 b := by
  intro fuel1
  induction fuel1 with
  | zero => intro _ a _ ha _ _; simp [natLog2Aux]
  | succ f1 ih =>
    intro fuel2 a b ha hb hab
    cases fuel2 with
    | zero => unfold natLog2Aux; rw [if_pos (by omega)]; exact Nat.zero_le _
    | succ f2 =>
      unfold natLog2Aux
      by_cases ha1 : a ≤ 1
      · rw [if_pos ha1]; exact Nat.zero_le _
      · have hb1 : ¬ b ≤ 1 := by omega
        rw [if_neg ha1, if_neg hb1]
        have hsub := ih f2 (a / 2) (b / 2) (by omega) (by omega) (by omega)
        omega

theorem natLog2_mono {a b : Nat} (h : a ≤ b) : natLog2 a ≤ natLog2 b :=
  natLog2Aux_mono a b a b (Nat.le_refl _) (Nat.le_refl _) h

theorem natLog2_le_self (n : Nat) : natLog2 n ≤ n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ m =>
    have hlow := natLog2_pow_lower (n := m + 1) (by omega)
    have hlin : ∀ k : Nat, k < 2 ^ k := by
      intro k; induction k with
      | zero => decide
      | succ r ihr => rw [Nat.pow_succ]; omega
    have := hlin (natLog2 (m + 1)); omega

theorem natLog2_mul_le (a b : Nat) : natLog2 (a * b) ≤ natLog2 a + natLog2 b + 1 := by
  by_cases hab : a * b = 0
  · rw [hab]; exact Nat.zero_le _
  · have ha := natLog2_pow_bound a
    have hb := natLog2_pow_bound b
    have hmul : a * b < 2 ^ (natLog2 a + 1) * 2 ^ (natLog2 b + 1) := by
      have h1 : a * b < 2 ^ (natLog2 a + 1) * b :=
        Nat.mul_lt_mul_of_pos_right ha (by cases b with | zero => simp at hab | succ _ => omega)
      have h2 : 2 ^ (natLog2 a + 1) * b < 2 ^ (natLog2 a + 1) * 2 ^ (natLog2 b + 1) :=
        Nat.mul_lt_mul_of_pos_left hb (Nat.one_le_pow _ 2 (by decide))
      exact Nat.lt_trans h1 h2
    rw [← Nat.pow_add] at hmul
    have hlo : 2 ^ natLog2 (a * b) ≤ a * b := natLog2_pow_lower (by omega)
    by_cases hok : natLog2 (a * b) ≤ natLog2 a + natLog2 b + 1
    · exact hok
    · have hp : 2 ^ (natLog2 a + 1 + (natLog2 b + 1)) ≤ 2 ^ natLog2 (a * b) :=
        nat_pow_mono_exp (by decide) (by omega)
      omega

theorem natLog2_pow_le (a : Nat) : ∀ k : Nat, natLog2 (a ^ k) ≤ k * (natLog2 a + 1)
  | 0 => by simp [natLog2, natLog2Aux]
  | k + 1 => by
    rw [Nat.pow_succ, Nat.succ_mul]
    have h1 := natLog2_mul_le (a ^ k) a
    have ih := natLog2_pow_le a k
    omega


/-- Sprint `65C` (`SubQuarticAndBinarySearchOnlineOpNet.lean`) exact uniform RAM cost envelopes:
    - Pure Degree `D = 5`: `C_grand * (n + u + W + 1) ^ 5` (`15×` collapse from `63C`'s `D = 75`!)
    - Sharp Sub-Quintic `O(M^4 · log^2 M · log log M)`:
      `C_ll * M ^ 4 * (natLog2 M + 1) ^ 2 * (natLog2 (natLog2 M + 1) + 1)`
    - Clean Polylog Sub-Quintic `O(M^4 · log^3 M)`: `C_pl * M ^ 4 * (natLog2 M + 1) ^ 3`
    - Binary-Search `W · log W` Conjecture A Bridge (`O(N · W · log W · H^2 · log NA · log log NA)`):
      `C_conjA * (n + u + 1) * (W + 1) * natLog2 (W + 2) * (H + 1) ^ 2 * (natLog2 NA + 1) * (natLog2 (natLog2 NA + 1) + 1)` -/
def subqGrandDeg65C : Nat := 5

def onlineGrandBound65C (C_grand n u W : Nat) : Nat :=
  C_grand * (n + u + W + 1) ^ subqGrandDeg65C

def onlineSubqLogLogBound65C (C_ll n u W : Nat) : Nat :=
  let M := n + u + W + 1
  let LM := natLog2 M + 1
  C_ll * M ^ 4 * LM ^ 2 * (natLog2 LM + 1)

def onlineSubqPolylogBound65C (C_pl n u W : Nat) : Nat :=
  let M := n + u + W + 1
  C_pl * M ^ 4 * (natLog2 M + 1) ^ 3

def onlineConjALogLogBound65C (C_conjA n u W H : Nat) : Nat :=
  let NA := n + u + W + H + 1
  let LA := natLog2 NA + 1
  C_conjA * (n + u + 1) * (W + 1) * natLog2 (W + 2) * (H + 1) ^ 2 * LA * (natLog2 LA + 1)

/-- Explicit quadratic-near-linear `65C` coefficient (`Q ≤ B0 * N`, `max1Q = d = O(1)`, `H = O(log N)`):
    collapses `65B`'s cubic `N^3 · log^5 N` down to **quadratic `N^2 · log^4 N · log log N`**! -/
def conjA65CQuadCoeff (C_conjA B0 C_H d : Nat) : Nat :=
  let K_W := natLog2 (B0 * 2 ^ d + 2) + 2
  let K_A := natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 3
  C_conjA * (B0 * 2 ^ d + 1) * K_W * (C_H + 1) ^ 2 * K_A * (natLog2 K_A + 2)

/-- Explicit ultra-sharp `65C` Conjecture A near-linear coefficient for `O(N · log^{a+3} N · (log log N)^2)`
    (100% independent of `n` and `u`!). -/
def conjA65CSharpCoeff (C_conjA C_q C_H d a : Nat) : Nat :=
  let K_W := natLog2 (C_q * 2 ^ d + 2) + a + 1
  let K_A := natLog2 (1 + C_q * 2 ^ (d + a) + 2 * C_H) + a + 3
  C_conjA * (C_q * 2 ^ d + 1) * K_W * (C_H + 1) ^ 2 * K_A * (natLog2 K_A + 2)

/-- Explicit headline `65C` Conjecture A near-linear coefficient for `O(N · log^{a+4} N · log log N)`
    (100% independent of `n` and `u`!). -/
def conjA65CNearLinCoeff (C_conjA C_q C_H d a : Nat) : Nat :=
  2 * conjA65CSharpCoeff C_conjA C_q C_H d a

private theorem natLog2_succ_mul_bound {K L : Nat} (hL : 1 ≤ L) :
    natLog2 (K * L) + 1 ≤ (natLog2 K + 2) * (natLog2 L + 1) := by
  have h1 := natLog2_mul_le K L
  have h2 : natLog2 K + 2 ≤ (natLog2 K + 2) * (natLog2 L + 1) := by
    simpa [Nat.mul_one] using Nat.mul_le_mul_left (natLog2 K + 2) (by omega : 1 ≤ natLog2 L + 1)
  have h3 : natLog2 L + 1 ≤ 2 * (natLog2 L + 1) := by omega
  have hsp : (natLog2 K + 2) * (natLog2 L + 1) = natLog2 K * (natLog2 L + 1) + 2 * (natLog2 L + 1) := Nat.add_mul _ _ _
  have h4 : natLog2 K ≤ natLog2 K * (natLog2 L + 1) := by
    simpa [Nat.mul_one] using Nat.mul_le_mul_left (natLog2 K) (by omega : 1 ≤ natLog2 L + 1)
  have _ := hL
  omega

/-- **HEADLINE THEOREM 3 (`theorem_per_query_1Q_cross_bound_and_deg5_plugin` — 100% Choice-Free)**:
    For ANY well-formed `S`-gate `CompDAG`, ANY `Q` valid queries `qs` (`S, Q ≤ B0 · N`, `N = n + u + 1`),
    and ANY per-query active-crossing depth ceiling `d` (`∀ v < S, ∀ qLog ∈ res.perQueryLogs, activeCrossDepth1Q ≤ d`):
    1. **Exact 5-Tier Monotone Depth Hierarchy**:
       `strictActiveCrossDepth1Q ≤ activeCrossDepth1Q ≤ activeCrossDepth ≤ splitDepth ≤ staticDiamondDepth`;
    2. **Exact Per-Query Width Conservation & Bounds**:
       `(res.state.cache v).length ≤ sum1QActiveCrossPaths ≤ sum1QTwoPowDepth ≤ sum1QTwoPowDepthAll`,
       `(res.state.cache v).length ≤ activeRootCount1Q * 2 ^ d ≤ qs.length * 2 ^ d`,
       `W_online ≤ Q * 2 ^ d`, `totalMisses ≤ S * (Q * 2 ^ d)`,
       plus strict-1Q non-shielded analog `nonShieldedWidth v ≤ Q * 2 ^ d_s`;
    3. **Direct Plug-In into `65C`'s NEW Degree-`5` & `O(N^4 · log^2 N · log log N)` `DetPolyRAM`**:
       - Constant `max1Q ≤ d`: `onlineGrandBound65C ≤ C_grand * (B0 * 2^d + 1)^5 * N^5`;
       - Logarithmic `max1Q ≤ c * L` (`2^L ≤ N`):
         - `W_online ≤ B0 * N ^ (c + 1)`, `totalMisses ≤ B0^2 * N ^ (c + 2)`,
         - **`onlineGrandBound65C ≤ C_grand * (B0 + 1) ^ 5 * N ^ (5 * (c + 1))`** (`75(c+1) → 7(c+1) → 5(c+1)`!),
         - **`onlineSubqLogLogBound65C ≤ C_ll * (B0 + 1) ^ 4 * K1 ^ 2 * (natLog2 K1 + 2) * N ^ (4 * (c + 1)) * L_N ^ 2 * (natLog2 L_N + 1)`**,
         - **`onlineSubqPolylogBound65C ≤ C_pl * (B0 + 1) ^ 4 * K1 ^ 3 * N ^ (4 * (c + 1)) * L_N ^ 3`**;
    4. **Direct Plug-In into `65C`'s `W · log W` Conjecture A Near-Linear Bridge (`max1Q = O(1) ∧ H_max = O(log N)`)**:
       - Arbitrary `Q ≤ B0 * N`: **Quadratic-Near-Linear `O(N^2 · log^4 N · log log N)`** (down from `65B`'s cubic `N^3 · log^5 N`!);
       - Polylog `activeRootCount1Q ≤ C_q * L_N ^ a`:
         - `W_online ≤ C_q * 2 ^ d * L_N ^ a`,
         - Ultra-sharp: **`O(N · log^{a+3} N · (log log N)^2)`**,
         - Headline: **`O(N · log^{a+4} N · log log N)`** (`conjA65CNearLinCoeff * N * L_N^(a+4) * (natLog2 L_N + 1)`)! -/
theorem theorem_per_query_1Q_cross_bound_and_deg5_plugin
    (dag : List DAGGate) (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs)
    (n u B0 C_grand C_ll C_pl C_conjA d : Nat)
    (hS : dag.length ≤ B0 * (n + u + 1))
    (hQ : qs.length ≤ B0 * (n + u + 1))
    (hdepth1Q : ∀ v : Nat, v < dag.length →
      ∀ qLog ∈ (runDAGQueries1QLog dag C0 emptyCrossState qs).perQueryLogs,
        activeCrossDepth1Q dag qLog v ≤ d) :
    let res := runDAGQueries1QLog dag C0 emptyCrossState qs
    let W_online := maxWidth res.state.cache dag.length
    let N := n + u + 1
    let L_N := natLog2 N + 1
    let LL_N := natLog2 L_N + 1
    -- (1) Soundness + 5-Tier Hierarchy + Exact Per-Query Width Conservation
    OutputsSound dag qs res.outputs ∧
    (∀ qLog ∈ res.perQueryLogs, ∀ v : Nat,
      strictActiveCrossDepth1Q dag qLog v ≤ activeCrossDepth1Q dag qLog v ∧
      activeCrossDepth1Q dag qLog v ≤ activeCrossDepth dag res.state.activeCrossEdge v qLog.root ∧
      activeCrossDepth dag res.state.activeCrossEdge v qLog.root ≤ splitDepth dag res.state.actEdge v qLog.root ∧
      splitDepth dag res.state.actEdge v qLog.root ≤ staticDiamondDepth dag v qLog.root) ∧
    (∀ v, v < dag.length →
      (res.state.cache v).length ≤ sum1QActiveCrossPaths dag v res.perQueryLogs ∧
      sum1QActiveCrossPaths dag v res.perQueryLogs ≤ sum1QTwoPowDepth dag v res.perQueryLogs ∧
      sum1QTwoPowDepth dag v res.perQueryLogs ≤ sum1QTwoPowDepthAll dag v res.perQueryLogs ∧
      (res.state.cache v).length ≤ activeRootCount1Q dag v res.perQueryLogs * 2 ^ d ∧
      (res.state.cache v).length ≤ qs.length * 2 ^ d) ∧
    (∀ d_s : Nat, (∀ v, v < dag.length → ∀ qLog ∈ res.perQueryLogs,
        strictActiveCrossDepth1Q dag qLog v ≤ d_s) →
      ∀ v, v < dag.length →
        nonShieldedWidth dag res.state.cache v ≤ qs.length * 2 ^ d_s ∧
        (res.state.cache v).length ≤ 1 + qs.length * 2 ^ d_s) ∧
    -- (2) Global `W_online`, Misses, & `65C` Degree-5 / Sub-Quintic Plug-In
    W_online ≤ qs.length * 2 ^ d ∧
    res.totalMisses ≤ dag.length * (qs.length * 2 ^ d) ∧
    onlineGrandBound65C C_grand n u W_online ≤ C_grand * (B0 * 2 ^ d + 1) ^ 5 * N ^ 5 ∧
    (∀ c L : Nat, d ≤ c * L → 2 ^ L ≤ N →
      let K1 := natLog2 (B0 + 1) + c + 3
      W_online ≤ B0 * N ^ (c + 1) ∧
      res.totalMisses ≤ B0 * B0 * N ^ (c + 2) ∧
      onlineGrandBound65C C_grand n u W_online ≤ C_grand * (B0 + 1) ^ 5 * N ^ (5 * (c + 1)) ∧
      onlineSubqLogLogBound65C C_ll n u W_online ≤
        C_ll * (B0 + 1) ^ 4 * K1 ^ 2 * (natLog2 K1 + 2) * N ^ (4 * (c + 1)) * L_N ^ 2 * LL_N ∧
      onlineSubqPolylogBound65C C_pl n u W_online ≤
        C_pl * (B0 + 1) ^ 4 * K1 ^ 3 * N ^ (4 * (c + 1)) * L_N ^ 3) ∧
    -- (3) Direct `65C` `W · log W` Conjecture A Near-Linear Bridge (`max1Q = O(1) ∧ H_max = O(log N)`)
    (∀ H_max C_H : Nat, H_max ≤ C_H * L_N →
      onlineConjALogLogBound65C C_conjA n u W_online H_max ≤
        conjA65CQuadCoeff C_conjA B0 C_H d * N ^ 2 * L_N ^ 4 * LL_N) ∧
    (∀ H_max C_H C_q a : Nat,
      H_max ≤ C_H * L_N →
      (∀ v, v < dag.length → activeRootCount1Q dag v res.perQueryLogs ≤ C_q * L_N ^ a) →
      W_online ≤ C_q * 2 ^ d * L_N ^ a ∧
      onlineConjALogLogBound65C C_conjA n u W_online H_max ≤
        conjA65CSharpCoeff C_conjA C_q C_H d a * N * L_N ^ (a + 3) * LL_N ^ 2 ∧
      onlineConjALogLogBound65C C_conjA n u W_online H_max ≤
        conjA65CNearLinCoeff C_conjA C_q C_H d a * N * L_N ^ (a + 4) * LL_N) := by
  dsimp only
  let res := runDAGQueries1QLog dag C0 emptyCrossState qs
  let W_online := maxWidth res.state.cache dag.length
  let N := n + u + 1
  let L_N := natLog2 N + 1
  let LL_N := natLog2 L_N + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hLN1 : 1 ≤ L_N := by dsimp only [L_N]; omega
  have hLN_le_2N : L_N ≤ 2 * N := by have := natLog2_le_self N; dsimp only [L_N]; omega
  have heq := runDAGQueries1QLog_eq_runDAGQueries dag C0 qs emptyCrossState
  have hsp := runDAGQueries_spec hwf C0 qs emptyCache hq (cacheSound_empty dag) cacheNoDup_empty
  have hnd : CacheNoDup res.state.cache := by dsimp only [res]; rw [heq.2.1]; exact hsp.2.2.2.1
  have hlenQ : res.perQueryLogs.length = qs.length := runDAGQueries1QLog_perQueryLogs_length dag C0 qs emptyCrossState
  have hroots := runDAGQueries1QLog_roots_valid dag C0 qs emptyCrossState hq
  have h5 := theorem_five_tier_depth_hierarchy hwf C0 qs hq
  have hper : ∀ v, v < dag.length →
      (res.state.cache v).length ≤ sum1QActiveCrossPaths dag v res.perQueryLogs ∧
      sum1QActiveCrossPaths dag v res.perQueryLogs ≤ sum1QTwoPowDepth dag v res.perQueryLogs ∧
      sum1QTwoPowDepth dag v res.perQueryLogs ≤ sum1QTwoPowDepthAll dag v res.perQueryLogs ∧
      (res.state.cache v).length ≤ activeRootCount1Q dag v res.perQueryLogs * 2 ^ d ∧
      (res.state.cache v).length ≤ qs.length * 2 ^ d := by
    intro v hv
    have hw := runDAGQueries1QLog_width_le_sum1QActiveCrossPaths hwf C0 qs emptyCrossState v hv hq
      (cacheSound_empty dag) cacheNoDup_empty
    dsimp only [emptyCrossState, emptyCache] at hw; rw [List.length_nil, Nat.sub_zero] at hw
    have htp := sum1QActiveCrossPaths_le_twoPow hwf v res.perQueryLogs hroots
    have harc := sum1QTwoPowDepth_le_activeRootCount1Q_mul v d res.perQueryLogs (hdepth1Q v hv)
    have h1 := Nat.le_trans hw (Nat.le_trans htp.1 harc)
    have h2 := Nat.le_trans h1 (Nat.mul_le_mul_right (2 ^ d)
      (Nat.le_trans (activeRootCount1Q_le_length dag v res.perQueryLogs) (by rw [hlenQ]; exact Nat.le_refl _)))
    exact ⟨hw, htp.1, htp.2, h1, h2⟩
  have hstrict : ∀ d_s : Nat, (∀ v, v < dag.length → ∀ qLog ∈ res.perQueryLogs,
      strictActiveCrossDepth1Q dag qLog v ≤ d_s) →
      ∀ v, v < dag.length →
        nonShieldedWidth dag res.state.cache v ≤ qs.length * 2 ^ d_s ∧
        (res.state.cache v).length ≤ 1 + qs.length * 2 ^ d_s := by
    intro d_s hds v hv
    have hw := runDAGQueries1QLog_nonShielded_le_sum1QStrictCrossPaths hwf C0 qs emptyCrossState v hv hq
      (cacheSound_empty dag) cacheNoDup_empty
    dsimp only [emptyCrossState] at hw; rw [nonShieldedWidth_empty, Nat.sub_zero] at hw
    have hs := sum1QStrictCrossPaths_le_length_mul hwf v d_s res.perQueryLogs hroots (hds v hv)
    rw [hlenQ] at hs
    have hns := Nat.le_trans hw hs
    have htot := width_le_one_add_nonShieldedWidth dag hnd v
    dsimp only [res, emptyCrossState] at htot ⊢
    exact ⟨hns, by omega⟩
  have hW_q : W_online ≤ qs.length * 2 ^ d :=
    maxWidth_le_of_all_le _ _ dag.length (fun v hv => (hper v hv).2.2.2.2)
  have hW_const : W_online ≤ B0 * 2 ^ d * N := by
    have h1 := Nat.le_trans hW_q (Nat.mul_le_mul_right (2 ^ d) hQ)
    have h2 : B0 * N * 2 ^ d = B0 * 2 ^ d * N := by ac_rfl
    rwa [h2] at h1
  have hmiss : res.totalMisses ≤ dag.length * (qs.length * 2 ^ d) := by
    have hm := hsp.2.2.2.2.1
    dsimp only [res, emptyCrossState] at heq ⊢
    rw [← heq.2.2.1, ← heq.2.1, sumWidths_empty, Nat.add_zero] at hm
    rw [hm]
    exact Nat.le_trans (sumWidths_le_mul_maxWidth _ dag.length) (Nat.mul_le_mul_left dag.length hW_q)
  have hdeg5_const : onlineGrandBound65C C_grand n u W_online ≤ C_grand * (B0 * 2 ^ d + 1) ^ 5 * N ^ 5 := by
    unfold onlineGrandBound65C subqGrandDeg65C
    have hbase : n + u + W_online + 1 ≤ (B0 * 2 ^ d + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hW_const ⊢; omega
    have hpow := Nat.mul_le_mul_left C_grand (nat_pow_mono_base (k := 5) hbase)
    rw [nat_mul_pow_eq, ← Nat.mul_assoc] at hpow; exact hpow
  -- Logarithmic `max1Q ≤ c * L` (`2^L ≤ N`) direct `65C` plug-in!
  have hlog_plugin : ∀ c L : Nat, d ≤ c * L → 2 ^ L ≤ N →
      let K1 := natLog2 (B0 + 1) + c + 3
      W_online ≤ B0 * N ^ (c + 1) ∧
      res.totalMisses ≤ B0 * B0 * N ^ (c + 2) ∧
      onlineGrandBound65C C_grand n u W_online ≤ C_grand * (B0 + 1) ^ 5 * N ^ (5 * (c + 1)) ∧
      onlineSubqLogLogBound65C C_ll n u W_online ≤
        C_ll * (B0 + 1) ^ 4 * K1 ^ 2 * (natLog2 K1 + 2) * N ^ (4 * (c + 1)) * L_N ^ 2 * LL_N ∧
      onlineSubqPolylogBound65C C_pl n u W_online ≤
        C_pl * (B0 + 1) ^ 4 * K1 ^ 3 * N ^ (4 * (c + 1)) * L_N ^ 3 := by
    intro c L hd_le h2L
    dsimp only
    let K1 := natLog2 (B0 + 1) + c + 3
    have h2d_le : 2 ^ d ≤ N ^ c := by
      have h1 : 2 ^ d ≤ 2 ^ (c * L) := nat_pow_mono_exp (by decide) hd_le
      have h2 : 2 ^ (c * L) = (2 ^ L) ^ c := by rw [Nat.mul_comm c L, nat_pow_mul_eq]
      rw [h2] at h1; exact Nat.le_trans h1 (nat_pow_mono_base h2L)
    have hNc_pos : 1 ≤ N ^ c := Nat.one_le_pow c N hN1
    have hW_log : W_online ≤ B0 * N ^ (c + 1) := by
      have h1 := Nat.le_trans hW_const (Nat.mul_le_mul_right N (Nat.mul_le_mul_left B0 h2d_le))
      have h2 : B0 * N ^ c * N = B0 * N ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
      rwa [h2] at h1
    have hmiss_log : res.totalMisses ≤ B0 * B0 * N ^ (c + 2) := by
      have h1 : qs.length * 2 ^ d ≤ B0 * N ^ (c + 1) := by
        have ha := Nat.mul_le_mul_right (2 ^ d) hQ
        have hb : B0 * N * 2 ^ d = B0 * 2 ^ d * N := by ac_rfl
        rw [hb] at ha
        have hc := Nat.le_trans ha (Nat.mul_le_mul_right N (Nat.mul_le_mul_left B0 h2d_le))
        have hd : B0 * N ^ c * N = B0 * N ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
        rwa [hd] at hc
      have hSW := Nat.mul_le_mul hS h1
      have heqM : (B0 * N) * (B0 * N ^ (c + 1)) = B0 * B0 * N ^ (c + 2) := by
        have hNp : N * N ^ (c + 1) = N ^ (c + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        calc (B0 * N) * (B0 * N ^ (c + 1))
            = B0 * B0 * (N * N ^ (c + 1)) := by ac_rfl
          _ = B0 * B0 * N ^ (c + 2) := by rw [hNp]
      rw [heqM] at hSW; exact Nat.le_trans hmiss hSW
    have hN_le : N ≤ N ^ (c + 1) := by
      rw [Nat.pow_succ]; simpa [Nat.one_mul] using Nat.mul_le_mul_right N hNc_pos
    have hbase : n + u + W_online + 1 ≤ (B0 + 1) * N ^ (c + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hN_le hW_log ⊢; omega
    have hdeg5_log : onlineGrandBound65C C_grand n u W_online ≤ C_grand * (B0 + 1) ^ 5 * N ^ (5 * (c + 1)) := by
      unfold onlineGrandBound65C subqGrandDeg65C
      have hpow := Nat.mul_le_mul_left C_grand (nat_pow_mono_base (k := 5) hbase)
      rw [nat_mul_pow_eq, ← nat_pow_mul_eq, Nat.mul_comm (c + 1) 5, ← Nat.mul_assoc] at hpow
      exact hpow
    have hpow4 : (n + u + W_online + 1) ^ 4 ≤ (B0 + 1) ^ 4 * N ^ (4 * (c + 1)) := by
      have h1 := nat_pow_mono_base (k := 4) hbase
      rw [nat_mul_pow_eq, ← nat_pow_mul_eq, Nat.mul_comm (c + 1) 4] at h1; exact h1
    have hLM_le : natLog2 (n + u + W_online + 1) + 1 ≤ K1 * L_N := by
      have h1 := Nat.le_trans (natLog2_mono hbase) (natLog2_mul_le (B0 + 1) (N ^ (c + 1)))
      have h2 := natLog2_pow_le N (c + 1)
      have h3 : natLog2 (B0 + 1) + 2 ≤ (natLog2 (B0 + 1) + 2) * L_N := by
        simpa [Nat.mul_one] using Nat.mul_le_mul_left (natLog2 (B0 + 1) + 2) hLN1
      have hsp : K1 * L_N = (natLog2 (B0 + 1) + 2) * L_N + (c + 1) * L_N := by
        dsimp only [K1]; rw [show natLog2 (B0 + 1) + c + 3 = (natLog2 (B0 + 1) + 2) + (c + 1) by omega, Nat.add_mul]
      dsimp only [L_N] at h2 h3 hsp ⊢; omega
    have hsubq_ll : onlineSubqLogLogBound65C C_ll n u W_online ≤
        C_ll * (B0 + 1) ^ 4 * K1 ^ 2 * (natLog2 K1 + 2) * N ^ (4 * (c + 1)) * L_N ^ 2 * LL_N := by
      unfold onlineSubqLogLogBound65C; dsimp only
      have hLM2 : (natLog2 (n + u + W_online + 1) + 1) ^ 2 ≤ K1 ^ 2 * L_N ^ 2 := by
        have := nat_pow_mono_base (k := 2) hLM_le; rwa [nat_mul_pow_eq] at this
      have hLLM : natLog2 (natLog2 (n + u + W_online + 1) + 1) + 1 ≤ (natLog2 K1 + 2) * LL_N :=
        Nat.le_trans (Nat.add_le_add_right (natLog2_mono hLM_le) 1) (natLog2_succ_mul_bound hLN1)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C_ll hpow4) hLM2) hLLM
      have heqR : C_ll * ((B0 + 1) ^ 4 * N ^ (4 * (c + 1))) * (K1 ^ 2 * L_N ^ 2) * ((natLog2 K1 + 2) * LL_N) =
                  C_ll * (B0 + 1) ^ 4 * K1 ^ 2 * (natLog2 K1 + 2) * N ^ (4 * (c + 1)) * L_N ^ 2 * LL_N := by ac_rfl
      rwa [heqR] at hm
    have hsubq_pl : onlineSubqPolylogBound65C C_pl n u W_online ≤
        C_pl * (B0 + 1) ^ 4 * K1 ^ 3 * N ^ (4 * (c + 1)) * L_N ^ 3 := by
      unfold onlineSubqPolylogBound65C; dsimp only
      have hLM3 : (natLog2 (n + u + W_online + 1) + 1) ^ 3 ≤ K1 ^ 3 * L_N ^ 3 := by
        have := nat_pow_mono_base (k := 3) hLM_le; rwa [nat_mul_pow_eq] at this
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left C_pl hpow4) hLM3
      have heqR : C_pl * ((B0 + 1) ^ 4 * N ^ (4 * (c + 1))) * (K1 ^ 3 * L_N ^ 3) =
                  C_pl * (B0 + 1) ^ 4 * K1 ^ 3 * N ^ (4 * (c + 1)) * L_N ^ 3 := by ac_rfl
      rwa [heqR] at hm
    exact ⟨hW_log, hmiss_log, hdeg5_log, hsubq_ll, hsubq_pl⟩
  -- Quadratic-near-linear `65C` plug-in (`Q ≤ B0 * N`, `max1Q = O(1)`, `H_max ≤ C_H * L_N`)
  have hquad : ∀ H_max C_H : Nat, H_max ≤ C_H * L_N →
      onlineConjALogLogBound65C C_conjA n u W_online H_max ≤
        conjA65CQuadCoeff C_conjA B0 C_H d * N ^ 2 * L_N ^ 4 * LL_N := by
    intro H_max C_H hH
    unfold onlineConjALogLogBound65C conjA65CQuadCoeff; dsimp only
    let K_W := natLog2 (B0 * 2 ^ d + 2) + 2
    let K_A := natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 3
    have hW1 : W_online + 1 ≤ (B0 * 2 ^ d + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hW_const ⊢; omega
    have hW2 : W_online + 2 ≤ (B0 * 2 ^ d + 2) * N := by
      rw [Nat.add_mul]; dsimp only [N] at hW_const ⊢; omega
    have hlogW : natLog2 (W_online + 2) ≤ K_W * L_N := by
      have h1 := Nat.le_trans (natLog2_mono hW2) (natLog2_mul_le (B0 * 2 ^ d + 2) N)
      have h2 : natLog2 (B0 * 2 ^ d + 2) + 1 ≤ (natLog2 (B0 * 2 ^ d + 2) + 1) * L_N := by
        simpa [Nat.mul_one] using Nat.mul_le_mul_left (natLog2 (B0 * 2 ^ d + 2) + 1) hLN1
      have hsp : K_W * L_N = (natLog2 (B0 * 2 ^ d + 2) + 1) * L_N + L_N := by
        dsimp only [K_W]; rw [show natLog2 (B0 * 2 ^ d + 2) + 2 = (natLog2 (B0 * 2 ^ d + 2) + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      dsimp only [L_N] at h2 hsp ⊢; omega
    have hH1 : H_max + 1 ≤ (C_H + 1) * L_N := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hH2 : (H_max + 1) ^ 2 ≤ (C_H + 1) ^ 2 * L_N ^ 2 := by
      have := nat_pow_mono_base (k := 2) hH1; rwa [nat_mul_pow_eq] at this
    have hH_2N : H_max ≤ 2 * C_H * N := by
      have hm := Nat.mul_le_mul_left C_H hLN_le_2N
      rw [← Nat.mul_assoc, Nat.mul_comm C_H 2] at hm; exact Nat.le_trans hH hm
    have hArg : n + u + W_online + H_max + 1 ≤ (1 + B0 * 2 ^ d + 2 * C_H) * N := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; dsimp only [N] at hW_const hH_2N ⊢; omega
    have hLA : natLog2 (n + u + W_online + H_max + 1) + 1 ≤ K_A * L_N := by
      have h1 := Nat.le_trans (natLog2_mono hArg) (natLog2_mul_le (1 + B0 * 2 ^ d + 2 * C_H) N)
      have h2 : natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 2 ≤ (natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 2) * L_N := by
        simpa [Nat.mul_one] using Nat.mul_le_mul_left _ hLN1
      have hsp : K_A * L_N = (natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 2) * L_N + L_N := by
        dsimp only [K_A]; rw [show natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 3 = (natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      dsimp only [L_N] at h2 hsp ⊢; omega
    have hLLA : natLog2 (natLog2 (n + u + W_online + H_max + 1) + 1) + 1 ≤ (natLog2 K_A + 2) * LL_N :=
      Nat.le_trans (Nat.add_le_add_right (natLog2_mono hLA) 1) (natLog2_succ_mul_bound hLN1)
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (C_conjA * N) hW1) hlogW) hH2) hLA) hLLA
    have hN2 : N * N = N ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
    have hL4 : L_N * L_N ^ 2 * L_N = L_N ^ 4 := by
      rw [show L_N ^ 2 = L_N * L_N by rw [Nat.pow_succ, Nat.pow_one],
          show L_N ^ 4 = L_N * L_N * L_N * L_N by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]]
      ac_rfl
    have heqR : C_conjA * N * ((B0 * 2 ^ d + 1) * N) * (K_W * L_N) * ((C_H + 1) ^ 2 * L_N ^ 2) * (K_A * L_N) * ((natLog2 K_A + 2) * LL_N) =
                C_conjA * (B0 * 2 ^ d + 1) * K_W * (C_H + 1) ^ 2 * K_A * (natLog2 K_A + 2) * N ^ 2 * L_N ^ 4 * LL_N := by
      rw [← hN2, ← hL4]; ac_rfl
    rwa [heqR] at hcomb
  -- Conjecture A Near-Linear `65C` `W · log W` Bridge (`activeRootCount1Q ≤ C_q * L_N ^ a`)
  have hconjA : ∀ H_max C_H C_q a : Nat,
      H_max ≤ C_H * L_N →
      (∀ v, v < dag.length → activeRootCount1Q dag v res.perQueryLogs ≤ C_q * L_N ^ a) →
      W_online ≤ C_q * 2 ^ d * L_N ^ a ∧
      onlineConjALogLogBound65C C_conjA n u W_online H_max ≤
        conjA65CSharpCoeff C_conjA C_q C_H d a * N * L_N ^ (a + 3) * LL_N ^ 2 ∧
      onlineConjALogLogBound65C C_conjA n u W_online H_max ≤
        conjA65CNearLinCoeff C_conjA C_q C_H d a * N * L_N ^ (a + 4) * LL_N := by
    intro H_max C_H C_q a hH hQeff
    have hW_polylog : W_online ≤ C_q * 2 ^ d * L_N ^ a := by
      apply maxWidth_le_of_all_le; intro v hv
      have h1 := Nat.le_trans (hper v hv).2.2.2.1 (Nat.mul_le_mul_right (2 ^ d) (hQeff v hv))
      have h2 : C_q * L_N ^ a * 2 ^ d = C_q * 2 ^ d * L_N ^ a := by ac_rfl
      rwa [h2] at h1
    have hLa1 : 1 ≤ L_N ^ a := Nat.one_le_pow a L_N hLN1
    let K_W := natLog2 (C_q * 2 ^ d + 2) + a + 1
    let K_A := natLog2 (1 + C_q * 2 ^ (d + a) + 2 * C_H) + a + 3
    have hW1 : W_online + 1 ≤ (C_q * 2 ^ d + 1) * L_N ^ a := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hW2 : W_online + 2 ≤ (C_q * 2 ^ d + 2) * L_N ^ a := by rw [Nat.add_mul]; omega
    have hlogW : natLog2 (W_online + 2) ≤ K_W * LL_N := by
      have h1 := Nat.le_trans (natLog2_mono hW2) (natLog2_mul_le (C_q * 2 ^ d + 2) (L_N ^ a))
      have h2 := natLog2_pow_le L_N a
      have h3 : natLog2 (C_q * 2 ^ d + 2) + 1 ≤ (natLog2 (C_q * 2 ^ d + 2) + 1) * LL_N := by
        simpa [Nat.mul_one] using Nat.mul_le_mul_left _ (by dsimp only [LL_N]; omega : 1 ≤ LL_N)
      have hsp : K_W * LL_N = (natLog2 (C_q * 2 ^ d + 2) + 1) * LL_N + a * LL_N := by
        dsimp only [K_W]; rw [show natLog2 (C_q * 2 ^ d + 2) + a + 1 = (natLog2 (C_q * 2 ^ d + 2) + 1) + a by omega, Nat.add_mul]
      dsimp only [LL_N] at h2 h3 hsp ⊢; omega
    have hH1 : H_max + 1 ≤ (C_H + 1) * L_N := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hH2 : (H_max + 1) ^ 2 ≤ (C_H + 1) ^ 2 * L_N ^ 2 := by
      have := nat_pow_mono_base (k := 2) hH1; rwa [nat_mul_pow_eq] at this
    have hW_N : W_online ≤ C_q * 2 ^ (d + a) * N ^ (a + 1) := by
      have hL_pow : L_N ^ a ≤ (2 * N) ^ a := nat_pow_mono_base hLN_le_2N
      rw [nat_mul_pow_eq] at hL_pow
      have hNa : N ^ a ≤ N ^ (a + 1) := by
        rw [Nat.pow_succ]; simpa [Nat.mul_one] using Nat.mul_le_mul_left (N ^ a) hN1
      have h1 := Nat.le_trans hW_polylog (Nat.mul_le_mul_left (C_q * 2 ^ d) (Nat.le_trans hL_pow (Nat.mul_le_mul_left (2 ^ a) hNa)))
      have h2 : C_q * 2 ^ d * (2 ^ a * N ^ (a + 1)) = C_q * 2 ^ (d + a) * N ^ (a + 1) := by
        rw [Nat.pow_add 2 d a]; simp only [Nat.mul_assoc]
      rwa [h2] at h1
    have hN_pow : N ≤ N ^ (a + 1) := by
      rw [Nat.pow_succ]; simpa [Nat.one_mul] using Nat.mul_le_mul_right N (Nat.one_le_pow a N hN1)
    have hH_N : H_max ≤ 2 * C_H * N ^ (a + 1) := by
      have hm := Nat.mul_le_mul_left C_H hLN_le_2N
      rw [← Nat.mul_assoc, Nat.mul_comm C_H 2] at hm
      exact Nat.le_trans hH (Nat.le_trans hm (Nat.mul_le_mul_left (2 * C_H) hN_pow))
    have hArg : n + u + W_online + H_max + 1 ≤ (1 + C_q * 2 ^ (d + a) + 2 * C_H) * N ^ (a + 1) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; dsimp only [N] at hN_pow hW_N hH_N ⊢; omega
    have hLA : natLog2 (n + u + W_online + H_max + 1) + 1 ≤ K_A * L_N := by
      have h1 := Nat.le_trans (natLog2_mono hArg) (natLog2_mul_le (1 + C_q * 2 ^ (d + a) + 2 * C_H) (N ^ (a + 1)))
      have h2 := natLog2_pow_le N (a + 1)
      let K0 := natLog2 (1 + C_q * 2 ^ (d + a) + 2 * C_H)
      have hK0 : K0 + 2 ≤ (K0 + 2) * L_N := by simpa [Nat.mul_one] using Nat.mul_le_mul_left (K0 + 2) hLN1
      have hsp : K_A * L_N = (K0 + 2) * L_N + (a + 1) * L_N := by
        dsimp only [K_A, K0]; rw [show natLog2 (1 + C_q * 2 ^ (d + a) + 2 * C_H) + a + 3 = (natLog2 (1 + C_q * 2 ^ (d + a) + 2 * C_H) + 2) + (a + 1) by omega, Nat.add_mul]
      dsimp only [K0, L_N] at hK0 hsp h2 ⊢; omega
    have hLLA : natLog2 (natLog2 (n + u + W_online + H_max + 1) + 1) + 1 ≤ (natLog2 K_A + 2) * LL_N :=
      Nat.le_trans (Nat.add_le_add_right (natLog2_mono hLA) 1) (natLog2_succ_mul_bound hLN1)
    have hSharp : onlineConjALogLogBound65C C_conjA n u W_online H_max ≤
        conjA65CSharpCoeff C_conjA C_q C_H d a * N * L_N ^ (a + 3) * LL_N ^ 2 := by
      unfold onlineConjALogLogBound65C conjA65CSharpCoeff; dsimp only
      have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (C_conjA * N) hW1) hlogW) hH2) hLA) hLLA
      have hLa3 : L_N ^ a * L_N ^ 2 * L_N = L_N ^ (a + 3) := by
        rw [Nat.pow_add, Nat.pow_succ L_N 2]; ac_rfl
      have hLL2 : LL_N * LL_N = LL_N ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
      have heqR : C_conjA * N * ((C_q * 2 ^ d + 1) * L_N ^ a) * (K_W * LL_N) * ((C_H + 1) ^ 2 * L_N ^ 2) * (K_A * L_N) * ((natLog2 K_A + 2) * LL_N) =
                  C_conjA * (C_q * 2 ^ d + 1) * K_W * (C_H + 1) ^ 2 * K_A * (natLog2 K_A + 2) * N * L_N ^ (a + 3) * LL_N ^ 2 := by
        rw [← hLa3, ← hLL2]; ac_rfl
      rwa [heqR] at hcomb
    have hNearLin : onlineConjALogLogBound65C C_conjA n u W_online H_max ≤
        conjA65CNearLinCoeff C_conjA C_q C_H d a * N * L_N ^ (a + 4) * LL_N := by
      have hLL_le : LL_N ≤ 2 * L_N := by have := natLog2_le_self L_N; dsimp only [LL_N]; omega
      have hLL2_le : LL_N ^ 2 ≤ 2 * L_N * LL_N := by
        rw [Nat.pow_succ, Nat.pow_one]; exact Nat.mul_le_mul_right LL_N hLL_le
      have hm := Nat.mul_le_mul_left (conjA65CSharpCoeff C_conjA C_q C_H d a * N * L_N ^ (a + 3)) hLL2_le
      have heqR : conjA65CSharpCoeff C_conjA C_q C_H d a * N * L_N ^ (a + 3) * (2 * L_N * LL_N) =
                  conjA65CNearLinCoeff C_conjA C_q C_H d a * N * L_N ^ (a + 4) * LL_N := by
        unfold conjA65CNearLinCoeff
        rw [show L_N ^ (a + 4) = L_N ^ (a + 3) * L_N by rw [Nat.pow_succ]]; ac_rfl
      rw [heqR] at hm; exact Nat.le_trans hSharp hm
    exact ⟨hW_polylog, hSharp, hNearLin⟩
  exact ⟨by rw [heq.1]; exact hsp.1, h5, hper, hstrict, hW_q, hmiss, hdeg5_const, hlog_plugin, hquad, hconjA⟩

-- =============================================================================
-- SECTION 5: THEOREM 4 — PURE-KERNEL `∅`-POSTULATE `by decide +kernel` WITNESSES,
--            STRICT SEPARATIONS AT EVERY TIER OF THE 5-TIER HIERARCHY,
--            & TRACK 66B GRAND MASTER CAPSTONE
-- =============================================================================

/-- 5-gate witness strictly separating Tier 1 (`strictActiveCrossDepth1Q = 0`) from
    Tier 2 (`activeCrossDepth1Q = 1`) on single query `(4, 5/4)`! -/
def strictVsActive1QSepDAG : List DAGGate :=
  [.genx, .lift 0, .genX, .cat 1 2, .cat 3 1]

def liftShieldedDiamondGate (i : Nat) : DAGGate :=
  if i = 0 then .genx
  else if i % 2 = 1 then .lift (i - 1)
  else .cat (i - 1) (i - 1)

def liftShieldedDiamondDAG (k : Nat) : List DAGGate :=
  buildList liftShieldedDiamondGate (2 * k + 1)


/-- Sprint `64B` `CascadingSplitDAG k` (`6 * k + 7` gates, `Q = 1` at `5 / 2` → exact `W = 2 ^ k`,
    `activeCrossDepth = k`) included standalone for direct pure-kernel contrast! -/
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
    if d % 2 = 0 then .cat (xPowGate j) (xPowGate j)
    else .cat (XPowGate j) (XPowGate j)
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

def cascadingSplitDAG (k : Nat) : List DAGGate :=
  buildList (cascadingSplitGate k) (6 * k + 7)


/-- Pure-kernel witness checker 1 (`SamePieceMergedDiamondDAG 10` — 100% UNSHIELDED!):
    `11` gates, **EXACT `2^{10} = 1,024` static DAG paths** (`staticDiamondDepth = 10`, ZERO `.lift`/`.bfBridge`!),
    mixed unshielded batch strictly inside non-linear support `(1, 2] ∪ (1025, ∞)`:
    - `splitDepth(actEdge) = 10` (ALL `10` diamond levels traversed!),
    - YET **`activeCrossDepth1Q = 0`** on EVERY query, **`activeCrossDepth = 0`** cumulatively,
      **`maxWidth = 2`**, **`totalMisses = 22 = 2 * 11`**! -/
def checkSamePieceMergedDiamondK10 : Bool :=
  let dag := samePieceMergedDiamondDAG 10
  let qs : List (Nat × Dyad) := [(10, ⟨3, 1⟩), (10, ⟨2, 0⟩), (10, ⟨1026, 0⟩), (10, ⟨1027, 0⟩)]
  let res := runDAGQueries1QLog dag 4 emptyCrossState qs
  (dag.length == 11) &&
  (staticPathsTo dag 0 10 == 1024) &&
  (staticDiamondDepth dag 0 10 == 10) &&
  (splitDepth dag res.state.actEdge 0 10 == 10) &&
  (maxActiveCrossDepth1Q dag 0 res.perQueryLogs == 0) &&
  (activeCrossDepth dag res.state.activeCrossEdge 0 10 == 0) &&
  (strictActiveCrossDepth dag res.state.strictCrossEdge 0 10 == 0) &&
  (maxWidth res.state.cache dag.length == 2) &&
  (res.totalMisses == 22)

/-- Pure-kernel witness checker 2 (`MultiQueryStaggeredDAG 4` — `max1Q = 0 ≤ 1` vs `cumul = 4`!):
    Tests BOTH the minimal 2-query staggered batch `[(4, 18), (4, 17)]` AND the exact `k = 4`-query
    distinct batch `[(4, 18), (4, 17), (4, 19), (4, 20)]`:
    - Cumulative **`activeCrossDepth = 4`**, `activeCrossPathsTo = 16 = 2^4` (`W_bound = 32` / `64`!),
    - YET **`maxActiveCrossDepth1Q = 0 ≤ 1`**, `sum1QActiveCrossPaths = 2`, **`maxWidth = 2`**, **`misses = 10`**! -/
def checkMultiQueryStaggeredK4 : Bool :=
  let dag := multiQueryStaggeredDAG 4
  let res2 := runDAGQueries1QLog dag 4 emptyCrossState (staggeredPairQueries 4)
  let qs4 := staggeredKQueries 4
  let res4 := runDAGQueries1QLog dag 4 emptyCrossState qs4
  (dag.length == 5) &&
  (staticPathsTo dag 0 4 == 16) &&
  (activeCrossDepth dag res2.state.activeCrossEdge 0 4 == 4) &&
  (strictActiveCrossDepth dag res2.state.strictCrossEdge 0 4 == 4) &&
  (activeCrossPathsTo dag res2.state.activeCrossEdge 0 4 == 16) &&
  (maxActiveCrossDepth1Q dag 0 res2.perQueryLogs == 0) &&
  (sum1QActiveCrossPaths dag 0 res2.perQueryLogs == 2) &&
  (maxWidth res2.state.cache dag.length == 2) &&
  (res2.totalMisses == 10) &&
  (qs4.length == 4) &&
  (activeCrossDepth dag res4.state.activeCrossEdge 0 4 == 4) &&
  (maxActiveCrossDepth1Q dag 0 res4.perQueryLogs == 0) &&
  (maxWidth res4.state.cache dag.length == 2) &&
  (res4.totalMisses == 10)

/-- Pure-kernel witness checker 3 (`CascadingSplitDAG 4` — True `max1Q = 4`, `W = 16` Contrast!):
    Single query `(root, 5/2)` achieves exact **`maxActiveCrossDepth1Q = 4`**,
    **`maxStrictActiveCrossDepth1Q = 4`**, **`W(Comb_4) = W(Step_4) = 16 = 2^4`**,
    **`sum1QActiveCrossPaths = 16`**! -/
def checkCascadingSplitK41QContrast : Bool :=
  let dag := cascadingSplitDAG 4
  let root := iterGate 4 4
  let comb := combGate 4 4
  let step := stepGate 4
  let res := runDAGQueries1QLog dag 4 emptyCrossState [(root, ⟨5, 1⟩)]
  (dag.length == 31) &&
  ((res.state.cache comb).length == 16) &&
  ((res.state.cache step).length == 16) &&
  (maxActiveCrossDepth1Q dag comb res.perQueryLogs == 4) &&
  (maxStrictActiveCrossDepth1Q dag comb res.perQueryLogs == 4) &&
  (activeCrossDepth dag res.state.activeCrossEdge comb root == 4) &&
  (sum1QActiveCrossPaths dag comb res.perQueryLogs == 16)

/-- Pure-kernel witness checker 4: Certifies ALL 5 tiers of the hierarchy, strict separation at
    ALL 4 adjacent tier boundaries (`0 < 1`, `0 < 4`, `0 < 10`, `0 < 10`), AND exact per-query
    width conservation `(cache v).length ≤ sum1QActiveCrossPaths ≤ sum1QTwoPowDepth` across
    EVERY gate of `SamePieceMergedDiamondDAG 10`, `MultiQueryStaggeredDAG 4`, and `CascadingSplitDAG 3`! -/
def checkFiveTierHierarchyAndStrictSeps : Bool :=
  -- Tier 1 < Tier 2: `0 = strictActiveCrossDepth1Q < 1 = activeCrossDepth1Q` on `strictVsActive1QSepDAG`
  let r12 := runDAGQueries1QLog strictVsActive1QSepDAG 4 emptyCrossState [(4, ⟨5, 2⟩)]
  let sep12 := (maxStrictActiveCrossDepth1Q strictVsActive1QSepDAG 1 r12.perQueryLogs == 0) &&
               (maxActiveCrossDepth1Q strictVsActive1QSepDAG 1 r12.perQueryLogs == 1)
  -- Tier 2 < Tier 3: `0 = activeCrossDepth1Q < 4 = activeCrossDepth` on `multiQueryStaggeredDAG 4`
  let dag23 := multiQueryStaggeredDAG 4
  let r23 := runDAGQueries1QLog dag23 4 emptyCrossState (staggeredPairQueries 4)
  let sep23 := (maxActiveCrossDepth1Q dag23 0 r23.perQueryLogs == 0) &&
               (activeCrossDepth dag23 r23.state.activeCrossEdge 0 4 == 4)
  -- Tier 3 < Tier 4: `0 = activeCrossDepth < 10 = splitDepth` on `samePieceMergedDiamondDAG 10`
  let dag34 := samePieceMergedDiamondDAG 10
  let r34 := runDAGQueries1QLog dag34 4 emptyCrossState [(10, ⟨3, 1⟩), (10, ⟨1026, 0⟩)]
  let sep34 := (activeCrossDepth dag34 r34.state.activeCrossEdge 0 10 == 0) &&
               (splitDepth dag34 r34.state.actEdge 0 10 == 10)
  -- Tier 4 < Tier 5: `0 = splitDepth < 10 = staticDiamondDepth` on `liftShieldedDiamondDAG 10` low
  let dag45 := liftShieldedDiamondDAG 10
  let r45 := runDAGQueries1QLog dag45 4 emptyCrossState [(20, ⟨1, 2⟩)]
  let sep45 := (splitDepth dag45 r45.state.actEdge 0 20 == 0) &&
               (staticDiamondDepth dag45 0 20 == 10)
  -- All-gate 5-tier hierarchy + exact 1Q width conservation on `SamePieceMerged 10`, `Staggered 4`, `Cascading 3`
  let checkAll (dag : List DAGGate) (res : PerQueryBatchRes) (root : Nat) : Bool :=
    (List.range dag.length).all (fun v =>
      let ds1 := maxStrictActiveCrossDepth1Q dag v res.perQueryLogs
      let d1  := maxActiveCrossDepth1Q dag v res.perQueryLogs
      let dc  := activeCrossDepth dag res.state.activeCrossEdge v root
      let da  := splitDepth dag res.state.actEdge v root
      let dt  := staticDiamondDepth dag v root
      let w   := (res.state.cache v).length
      let sp  := sum1QActiveCrossPaths dag v res.perQueryLogs
      let s2  := sum1QTwoPowDepth dag v res.perQueryLogs
      (ds1 ≤ d1) && (d1 ≤ dc) && (dc ≤ da) && (da ≤ dt) && (w ≤ sp) && (sp ≤ s2))
  let dagC := cascadingSplitDAG 3
  let rC := iterGate 3 3
  let resC := runDAGQueries1QLog dagC 4 emptyCrossState [(rC, ⟨5, 1⟩)]
  sep12 && sep23 && sep34 && sep45 &&
  checkAll dag34 r34 10 && checkAll dag23 r23 4 && checkAll dagC resC rC

/-- Pure-kernel (`∅` postulates) witness: Unshielded `SamePieceMergedDiamondDAG 10` (`1,024` paths → `W = 2`, `activeCrossDepth1Q = 0`)! -/
theorem witness_samePieceMergedDiamondDAG_k10_collapse : checkSamePieceMergedDiamondK10 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: `MultiQueryStaggeredDAG 4` (`max1Q = 0 ≤ 1` vs `cumul = 4`, `W = 2`)! -/
theorem witness_multiQueryStaggeredDAG_k4_1Q_vs_cumul : checkMultiQueryStaggeredK4 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: Unshielded `CascadingSplitDAG 4` (`max1Q = 4`, `W = 16 = 2^4`)! -/
theorem witness_cascadingSplitDAG_k4_1Q_contrast : checkCascadingSplitK41QContrast = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: 5-tier hierarchy, all 4 strict adjacent separations,
    and all-gate per-query width conservation across `SamePieceMerged 10`, `Staggered 4`, and `Cascading 3`! -/
theorem witness_fiveTier_hierarchy_and_strict_separations : checkFiveTierHierarchyAndStrictSeps = true := by decide +kernel

/-- **TRACK 66B GRAND MASTER CAPSTONE (`track66b_boss1_samepiece_diamond_and_1q_cross_master` — 100% Choice-Free)**:
    Unifies ALL FOUR machine-verified Track 66B breakthroughs in one constructive theorem:
    1. **Theorem 1 (`theorem_samePieceMerged_diamond_collapse`)**:
       Unshielded `samePieceMergedDiamondDAG k` (`0` `.lift`/`.bfBridge` gates, `2^k` static paths,
       `splitDepth = k`) collapses purely via `SamePieceMerged` to `activeCrossDepth1Q = 0`,
       `activeCrossDepth = 0`, `maxWidth ≤ 2`, and `totalMisses ≤ 2 * (k + 1)`;
    2. **Theorem 2 (`theorem_multiQuery_staggered_separates_1Q_from_cumulative`)**:
       Exponential separation between per-query `activeCrossDepth1Q` (`= 0 ≤ 1`) and cumulative
       `activeCrossDepth` (`= k`, ceiling `2^k`) on `multiQueryStaggeredDAG k` across BOTH
       the minimal 2-query batch AND exact `k`-query distinct batches (`k ≥ 2`);
    3. **Theorem 3 (`theorem_per_query_1Q_cross_bound_and_deg5_plugin`)**:
       Exact 5-tier hierarchy, exact per-query width conservation `W_online(v) ≤ ∑ 2^{activeCrossDepth1Q} ≤ Q · 2^{max1Q}`,
       direct `65C` Degree-`5(c+1)` (`75(c+1) → 7(c+1) → 5(c+1)`!) & `O(N^{4(c+1)} · log^2 N · log log N)` plug-in,
       AND `65C` `W · log W` Conjecture A Near-Linear Bridge `O(N · log^{a+4} N · log log N)`
       (and ultra-sharp `O(N · log^{a+3} N · (log log N)^2)`)!;
    4. **Theorem 4 (`∅`-Postulate `by decide +kernel` Witnesses)**:
       `SamePieceMergedDiamondDAG 10` (`1,024` paths → `W = 2`, `1Q = 0`),
       `MultiQueryStaggeredDAG 4` (`max1Q = 0 ≤ 1` vs `cumul = 4`),
       `CascadingSplitDAG 4` (`max1Q = 4`, `W = 16`),
       plus all 4 strict adjacent 5-tier separations! -/
theorem track66b_boss1_samepiece_diamond_and_1q_cross_master :
    -- (1) Theorem 1: Unshielded SamePieceMerged Exponential Collapse (∀ k C0)
    (∀ k C0 : Nat,
      DAGWF (samePieceMergedDiamondDAG k) ∧
      (∀ c y, isShieldedGateCall (samePieceMergedDiamondDAG k) c y = false) ∧
      staticPathsTo (samePieceMergedDiamondDAG k) 0 k = 2 ^ k ∧
      staticDiamondDepth (samePieceMergedDiamondDAG k) 0 k = k ∧
      (∀ qs : List (Nat × Dyad), QueriesSamePieceMixed k qs →
        let dag := samePieceMergedDiamondDAG k
        let res := runDAGQueries1QLog dag C0 emptyCrossState qs
        OutputsSound dag qs res.outputs ∧
        (∀ qLog ∈ res.perQueryLogs, ∀ v, v < dag.length → activeCrossDepth1Q dag qLog v = 0) ∧
        (∀ v, v < dag.length → activeCrossDepth dag res.state.activeCrossEdge v k = 0) ∧
        (qs ≠ [] → splitDepth dag res.state.actEdge 0 k = k) ∧
        maxWidth res.state.cache dag.length ≤ 2 ∧
        res.totalMisses ≤ 2 * (k + 1))) ∧
    -- (2) Theorem 2: Exponential Separation Between `activeCrossDepth1Q` (`≤ 1`) & Cumulative `activeCrossDepth` (`= k`)
    (∀ k C0 : Nat,
      let dag := multiQueryStaggeredDAG k
      let res2 := runDAGQueries1QLog dag C0 emptyCrossState (staggeredPairQueries k)
      activeCrossDepth dag res2.state.activeCrossEdge 0 k = k ∧
      (∀ qLog ∈ res2.perQueryLogs, activeCrossDepth1Q dag qLog 0 ≤ 1) ∧
      maxWidth res2.state.cache dag.length ≤ 2 ∧
      (2 ≤ k →
        let qsK := staggeredKQueries k
        let resK := runDAGQueries1QLog dag C0 emptyCrossState qsK
        qsK.length = k ∧
        activeCrossDepth dag resK.state.activeCrossEdge 0 k = k ∧
        (∀ qLog ∈ resK.perQueryLogs, activeCrossDepth1Q dag qLog 0 ≤ 1) ∧
        maxWidth resK.state.cache dag.length ≤ 2)) ∧
    -- (3) Theorem 3: 5-Tier Hierarchy + Per-Query Width Bound + `65C` Degree-`5(c+1)` & `W · log W` Conjecture A Bridge
    (∀ (dag : List DAGGate), DAGWF dag → ∀ (C0 : Nat) (qs : List (Nat × Dyad)), QueriesValid dag.length qs →
      ∀ (n u B0 C_grand C_ll C_pl C_conjA d : Nat),
        dag.length ≤ B0 * (n + u + 1) → qs.length ≤ B0 * (n + u + 1) →
        (∀ v, v < dag.length → ∀ qLog ∈ (runDAGQueries1QLog dag C0 emptyCrossState qs).perQueryLogs,
          activeCrossDepth1Q dag qLog v ≤ d) →
        let res := runDAGQueries1QLog dag C0 emptyCrossState qs
        let W := maxWidth res.state.cache dag.length
        let N := n + u + 1
        let L_N := natLog2 N + 1
        let LL_N := natLog2 L_N + 1
        (∀ qLog ∈ res.perQueryLogs, ∀ v,
          strictActiveCrossDepth1Q dag qLog v ≤ activeCrossDepth1Q dag qLog v ∧
          activeCrossDepth1Q dag qLog v ≤ activeCrossDepth dag res.state.activeCrossEdge v qLog.root ∧
          activeCrossDepth dag res.state.activeCrossEdge v qLog.root ≤ splitDepth dag res.state.actEdge v qLog.root ∧
          splitDepth dag res.state.actEdge v qLog.root ≤ staticDiamondDepth dag v qLog.root) ∧
        (∀ v, v < dag.length → (res.state.cache v).length ≤ sum1QTwoPowDepthAll dag v res.perQueryLogs) ∧
        W ≤ qs.length * 2 ^ d ∧
        (∀ c L : Nat, d ≤ c * L → 2 ^ L ≤ N →
          let K1 := natLog2 (B0 + 1) + c + 3
          W ≤ B0 * N ^ (c + 1) ∧
          onlineGrandBound65C C_grand n u W ≤ C_grand * (B0 + 1) ^ 5 * N ^ (5 * (c + 1)) ∧
          onlineSubqLogLogBound65C C_ll n u W ≤
            C_ll * (B0 + 1) ^ 4 * K1 ^ 2 * (natLog2 K1 + 2) * N ^ (4 * (c + 1)) * L_N ^ 2 * LL_N ∧
          onlineSubqPolylogBound65C C_pl n u W ≤
            C_pl * (B0 + 1) ^ 4 * K1 ^ 3 * N ^ (4 * (c + 1)) * L_N ^ 3) ∧
        (∀ H_max C_H C_q a : Nat,
          H_max ≤ C_H * L_N →
          (∀ v, v < dag.length → activeRootCount1Q dag v res.perQueryLogs ≤ C_q * L_N ^ a) →
          onlineConjALogLogBound65C C_conjA n u W H_max ≤
            conjA65CNearLinCoeff C_conjA C_q C_H d a * N * L_N ^ (a + 4) * LL_N)) ∧
    -- (4) Theorem 4: Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses
    (checkSamePieceMergedDiamondK10 = true ∧
     checkMultiQueryStaggeredK4 = true ∧
     checkCascadingSplitK41QContrast = true ∧
     checkFiveTierHierarchyAndStrictSeps = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k C0
    have h1 := theorem_samePieceMerged_diamond_collapse k C0
    refine ⟨h1.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, ?_⟩
    intro qs hmix
    have hm := h1.2.2.2.2.2 qs hmix
    exact ⟨hm.1, fun qLog hq v hv => (hm.2.1 qLog hq v hv).1, fun v hv => (hm.2.2.1 v hv).1,
           hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩
  · intro k C0
    have h2 := theorem_multiQuery_staggered_separates_1Q_from_cumulative k C0
    refine ⟨h2.2.2.2.1.2.1, fun qLog hq => (h2.2.2.2.1.2.2.2.2.1 qLog hq).2, h2.2.2.2.1.2.2.2.2.2.2.1, ?_⟩
    intro hk2
    have hK := h2.2.2.2.2 hk2
    exact ⟨hK.1, hK.2.2.1, fun qLog hq => (hK.2.2.2.2.2.1 qLog hq).2, hK.2.2.2.2.2.2.1⟩
  · intro dag hwf C0 qs hq n u B0 C_grand C_ll C_pl C_conjA d hS hQ hd1q
    have h3 := theorem_per_query_1Q_cross_bound_and_deg5_plugin dag hwf C0 qs hq n u B0 C_grand C_ll C_pl C_conjA d hS hQ hd1q
    refine ⟨h3.2.1, ?_, h3.2.2.2.2.1, ?_, ?_⟩
    · intro v hv
      have hp := h3.2.2.1 v hv
      exact Nat.le_trans hp.1 (Nat.le_trans hp.2.1 hp.2.2.1)
    · intro c L hcl h2L
      have hl := h3.2.2.2.2.2.2.2.1 c L hcl h2L
      exact ⟨hl.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2⟩
    · intro H_max C_H C_q a hH hQeff
      exact (h3.2.2.2.2.2.2.2.2.2 H_max C_H C_q a hH hQeff).2.2
  · exact ⟨witness_samePieceMergedDiamondDAG_k10_collapse,
           witness_multiQueryStaggeredDAG_k4_1Q_vs_cumul,
           witness_cascadingSplitDAG_k4_1Q_contrast,
           witness_fiveTier_hierarchy_and_strict_separations⟩

end S8S10.Boss1SamePieceDiamondAnd1QCross
