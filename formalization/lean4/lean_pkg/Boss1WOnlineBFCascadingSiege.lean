/-!
# Sprint 64 — Track 64B (`s8s10-cdd101`):
# Boss-1 `W_online(BF)` Query-Splitting Dichotomy, Sharp `CascadingSplitDAG`
# Exponential Lower Bound (`W_online ≥ 2^k`), Bounded Split-Cascade `DetPolyRAM`
# Theorem, & `BF`-Firewall Shell Collapse

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens in code or comments
- 100% constructive and choice-free across every declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all pure-kernel `by decide` witnesses depend on zero foundational postulates).
-/

namespace S8S10.Boss1WOnlineBFCascadingSiege

-- =============================================================================
-- SECTION 0: Constructive Signed Dyadic Rationals `Dyad`, `DyadHomeo`,
--            `MergedBitPiece`, & Executable `CompDAG` Engine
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
-- SECTION 1: THEOREM 1 — Exact Incoming-Point, Parent-Miss, Breakpoint, &
--            Active-Path Width Conservation + Necessary Condition for Blow-Up
-- =============================================================================

/-- Constructive membership modulo dyadic equivalence `Dyad.Eqv`. -/
def MemEqv (x : Dyad) (xs : List Dyad) : Prop :=
  ∃ y ∈ xs, Dyad.Eqv x y

def memEqvBool (x : Dyad) : List Dyad → Bool
  | [] => false
  | y :: rest => if Dyad.eqb x y then true else memEqvBool x rest

theorem memEqvBool_true_iff (x : Dyad) (xs : List Dyad) :
    memEqvBool x xs = true ↔ MemEqv x xs := by
  induction xs with
  | nil =>
    refine ⟨(fun h => by cases h), (fun ⟨_, hm, _⟩ => by cases hm)⟩
  | cons y rest ih =>
    unfold memEqvBool
    cases hxy : Dyad.eqb x y with
    | true =>
      simp only [ite_true]
      exact ⟨fun _ => ⟨y, List.Mem.head _, Dyad.eqb_true_iff.mp hxy⟩, fun _ => trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, ih]
      refine ⟨fun ⟨z, hm, heq⟩ => ⟨z, List.Mem.tail _ hm, heq⟩, fun ⟨z, hm, heq⟩ => ?_⟩
      cases hm with
      | head => exact False.elim ((Dyad.eqb_false_iff.mp hxy) heq)
      | tail _ ht => exact ⟨z, ht, heq⟩

theorem memEqvBool_false_iff (x : Dyad) (xs : List Dyad) :
    memEqvBool x xs = false ↔ ¬ MemEqv x xs := by
  cases hb : memEqvBool x xs with
  | true =>
    have hmem := (memEqvBool_true_iff x xs).mp hb
    exact ⟨(fun h => by cases h), fun hnot => False.elim (hnot hmem)⟩
  | false =>
    exact ⟨(fun _ hmem => by have ht := (memEqvBool_true_iff x xs).mpr hmem; rw [hb] at ht; cases ht), fun _ => rfl⟩

/-- Constructive deduplicated insertion modulo `Dyad.Eqv`. -/
def insertUniqueDyad (x : Dyad) (xs : List Dyad) : List Dyad :=
  if memEqvBool x xs then xs else x :: xs

theorem insertUniqueDyad_length_le (x : Dyad) (xs : List Dyad) :
    (insertUniqueDyad x xs).length ≤ xs.length + 1 := by
  unfold insertUniqueDyad
  cases memEqvBool x xs with
  | true => simp
  | false => simp

theorem insertUniqueDyad_length_ge (x : Dyad) (xs : List Dyad) :
    xs.length ≤ (insertUniqueDyad x xs).length := by
  unfold insertUniqueDyad
  cases memEqvBool x xs with
  | true => simp
  | false => simp

theorem insertUniqueDyad_length_fresh {x : Dyad} {xs : List Dyad} (hnot : ¬ MemEqv x xs) :
    (insertUniqueDyad x xs).length = xs.length + 1 := by
  unfold insertUniqueDyad
  rw [(memEqvBool_false_iff x xs).mpr hnot]
  rfl

theorem mem_insertUniqueDyad_cases {x z : Dyad} {xs : List Dyad}
    (hz : z ∈ insertUniqueDyad x xs) : z = x ∨ z ∈ xs := by
  unfold insertUniqueDyad at hz
  cases hb : memEqvBool x xs with
  | true => rw [hb] at hz; simp only [ite_true] at hz; exact Or.inr hz
  | false =>
    rw [hb] at hz; simp only [Bool.false_eq_true, ite_false, List.mem_cons] at hz; exact hz

/-- Structural parent-to-child edge multiplicity in a `CompDAG`. -/
def edgeMult (dag : List DAGGate) (p v : Nat) : Nat :=
  match dag.getD p .id with
  | .id | .genx | .genX => 0
  | .lift u | .bfBridge u | .nbBridge u => if u = v then 1 else 0
  | .cat u w => (if u = v then 1 else 0) + (if w = v then 1 else 0)

def sumParentWeightedWidths (dag : List DAGGate) (c : DAGCache) (v : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumParentWeightedWidths dag c v n + edgeMult dag n v * (c n).length

theorem sumParentWeightedWidths_empty (dag : List DAGGate) (v : Nat) :
    ∀ S : Nat, sumParentWeightedWidths dag emptyCache v S = 0
  | 0 => rfl
  | n + 1 => by simp [sumParentWeightedWidths, emptyCache, sumParentWeightedWidths_empty dag v n]

theorem sumParentWeightedWidths_insertAt (dag : List DAGGate) (c : DAGCache) (p v : Nat) (pc : MergedBitPiece) :
    ∀ S : Nat, p < S →
      sumParentWeightedWidths dag (insertAt c p pc) v S =
      sumParentWeightedWidths dag c v S + edgeMult dag p v := by
  intro S
  induction S with
  | zero => intro hp; omega
  | succ n ih =>
    intro hp; unfold sumParentWeightedWidths
    by_cases hpn : p = n
    · subst hpn
      have aux : ∀ k, k ≤ p → sumParentWeightedWidths dag (insertAt c p pc) v k = sumParentWeightedWidths dag c v k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm; unfold sumParentWeightedWidths
          have hne : m ≠ p := by omega
          have hm_eq : insertAt c p pc m = c m := by unfold insertAt; simp [hne]
          rw [hm_eq, ihm (by omega)]
      have hpre := aux p (Nat.le_refl p)
      have hcur : (insertAt c p pc p).length = (c p).length + 1 := by simp [insertAt]
      rw [hpre, hcur, Nat.mul_succ]; omega
    · have hne : n ≠ p := fun h => hpn h.symm
      have hcur : insertAt c p pc n = c n := by simp [insertAt, hne]
      rw [ih (by omega), hcur]; omega

def rootCount (qs : List (Nat × Dyad)) (v : Nat) : Nat :=
  match qs with
  | [] => 0
  | (r, _) :: rest => (if r = v then 1 else 0) + rootCount rest v

/-- Full query-splitting telemetry state updated alongside exact `evalGate`. -/
structure QueryState where
  cache     : DAGCache
  incPts    : Nat → List Dyad
  actEdge   : Nat → Nat → Bool

def emptyQueryState : QueryState :=
  ⟨emptyCache, fun _ => [], fun _ _ => false⟩

def recordPt (st : QueryState) (v : Nat) (x : Dyad) : QueryState :=
  ⟨st.cache, fun i => if i = v then insertUniqueDyad x (st.incPts i) else st.incPts i, st.actEdge⟩

def recordEdge (st : QueryState) (p c : Nat) : QueryState :=
  ⟨st.cache, st.incPts, fun a b => if a = p && b = c then true else st.actEdge a b⟩

def insertCacheSt (st : QueryState) (v : Nat) (pc : MergedBitPiece) : QueryState :=
  ⟨insertAt st.cache v pc, st.incPts, st.actEdge⟩

structure LogEvalRes where
  piece  : MergedBitPiece
  out    : Dyad
  state  : QueryState
  misses : Nat
  calls  : Nat
  ramOps : Nat

/-- Instrumented logged `CompDAG` evaluator producing the exact same cache/output/counters as `evalGate`
    while logging deduplicated incoming points `incPts` and traversed call edges `actEdge`. -/
def evalGateLog (dag : List DAGGate) (C0 : Nat) : Nat → QueryState → Nat → Dyad → LogEvalRes
  | 0, st, _, x => ⟨MergedBitPiece.pieceId, x, st, 0, 1, C0⟩
  | fuel + 1, st, v, x =>
    let scanCost := (st.cache v).length + C0
    match findCoveringPiece (st.cache v) x with
    | some pc => ⟨pc, pc.apply x, recordPt st v x, 0, 1, scanCost⟩
    | none =>
      match dag.getD v .id with
      | .id =>
        let pc := MergedBitPiece.pieceId
        ⟨pc, pc.apply x, insertCacheSt (recordPt st v x) v pc, 1, 1, scanCost⟩
      | .genx =>
        let pc := MergedBitPiece.pieceGenx x
        ⟨pc, pc.apply x, insertCacheSt (recordPt st v x) v pc, 1, 1, scanCost⟩
      | .genX =>
        let pc := MergedBitPiece.pieceGenX x
        ⟨pc, pc.apply x, insertCacheSt (recordPt st v x) v pc, 1, 1, scanCost⟩
      | .lift u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceLiftLow
          ⟨pc, pc.apply x, insertCacheSt (recordPt st v x) v pc, 1, 1, scanCost⟩
        else
          let st1 := recordEdge st v u
          let r1 := evalGateLog dag C0 fuel st1 u (Dyad.subOne x)
          let pc := MergedBitPiece.liftPiece r1.piece
          ⟨pc, pc.apply x, insertCacheSt (recordPt r1.state v x) v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .bfBridge u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceBFFirewall
          ⟨pc, pc.apply x, insertCacheSt (recordPt st v x) v pc, 1, 1, scanCost⟩
        else
          let st1 := recordEdge st v u
          let r1 := evalGateLog dag C0 fuel st1 u (Dyad.subOne x)
          let pLift := MergedBitPiece.liftPiece r1.piece
          let y1 := pLift.apply x
          let pX := MergedBitPiece.pieceGenX y1
          let pc := MergedBitPiece.comp pLift pX
          ⟨pc, pc.apply x, insertCacheSt (recordPt r1.state v x) v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .nbBridge u =>
        let pX := MergedBitPiece.pieceGenX x
        let y1 := pX.apply x
        let st1 := recordEdge st v u
        let r1 := evalGateLog dag C0 fuel st1 u y1
        let pc := MergedBitPiece.comp pX r1.piece
        ⟨pc, pc.apply x, insertCacheSt (recordPt r1.state v x) v pc, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .cat u w =>
        let st1 := recordEdge st v u
        let r1 := evalGateLog dag C0 fuel st1 u x
        let st2 := recordEdge r1.state v w
        let r2 := evalGateLog dag C0 fuel st2 w r1.out
        let pc := MergedBitPiece.comp r1.piece r2.piece
        ⟨pc, pc.apply x, insertCacheSt (recordPt r2.state v x) v pc, r1.misses + r2.misses + 1, r1.calls + r2.calls + 1,
          scanCost + r1.ramOps + r2.ramOps⟩

structure LogBatchRes where
  outputs     : List Dyad
  state       : QueryState
  totalMisses : Nat
  totalCalls  : Nat
  totalRamOps : Nat

def runDAGQueriesLog (dag : List DAGGate) (C0 : Nat) : QueryState → List (Nat × Dyad) → LogBatchRes
  | st, [] => ⟨[], st, 0, 0, 0⟩
  | st, (v, x) :: rest =>
    let r1 := evalGateLog dag C0 (v + 1) st v x
    let r2 := runDAGQueriesLog dag C0 r1.state rest
    ⟨r1.out :: r2.outputs, r2.state, r1.misses + r2.totalMisses,
     r1.calls + r2.totalCalls, r1.ramOps + r2.totalRamOps⟩

/-- Exact bit-for-bit parity between `evalGateLog` and `evalGate`. -/
theorem evalGateLog_eq_evalGate (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (st : QueryState) (v : Nat) (x : Dyad),
      let rL := evalGateLog dag C0 fuel st v x
      let rE := evalGate dag C0 fuel st.cache v x
      rL.piece = rE.piece ∧ rL.out = rE.out ∧ rL.state.cache = rE.cache ∧
      rL.misses = rE.misses ∧ rL.calls = rE.calls ∧ rL.ramOps = rE.ramOps := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ f ih =>
    intro st v x
    unfold evalGateLog evalGate; dsimp only [recordPt, recordEdge, insertCacheSt]
    cases findCoveringPiece (st.cache v) x with
    | some pc => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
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
          dsimp only
          have h1 := ih (recordEdge st v u) u (Dyad.subOne x)
          dsimp only [recordEdge] at h1
          rcases h1 with ⟨hp, ho, hc, hm, hcl, hr⟩
          rw [hp, hc, hm, hcl, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | bfBridge u =>
        cases Dyad.leb x Dyad.one with
        | true => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | false =>
          dsimp only
          have h1 := ih (recordEdge st v u) u (Dyad.subOne x)
          dsimp only [recordEdge] at h1
          rcases h1 with ⟨hp, ho, hc, hm, hcl, hr⟩
          rw [hp, hc, hm, hcl, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | nbBridge u =>
        dsimp only
        have h1 := ih (recordEdge st v u) u ((MergedBitPiece.pieceGenX x).apply x)
        dsimp only [recordEdge] at h1
        rcases h1 with ⟨hp, ho, hc, hm, hcl, hr⟩
        rw [hp, hc, hm, hcl, hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | cat u w =>
        dsimp only
        have h1 := ih (recordEdge st v u) u x
        dsimp only [recordEdge] at h1
        rcases h1 with ⟨hp1, ho1, hc1, hm1, hcl1, hr1⟩
        have h2 := ih (recordEdge (evalGateLog dag C0 f (recordEdge st v u) u x).state v w) w
          (evalGateLog dag C0 f (recordEdge st v u) u x).out
        dsimp only [recordEdge] at h2
        rcases h2 with ⟨hp2, ho2, hc2, hm2, hcl2, hr2⟩
        rw [hp1, hp2, hc2, hm1, hm2, hcl1, hcl2, hr1, hr2, hc1, ho1]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem runDAGQueriesLog_eq_runDAGQueries (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : QueryState),
      let rL := runDAGQueriesLog dag C0 st qs
      let rE := runDAGQueries dag C0 st.cache qs
      rL.outputs = rE.outputs ∧ rL.state.cache = rE.cache ∧
      rL.totalMisses = rE.totalMisses ∧ rL.totalCalls = rE.totalCalls ∧ rL.totalRamOps = rE.totalRamOps := by
  intro qs
  induction qs with
  | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons q rest ih =>
    rcases q with ⟨v, x⟩
    intro st
    unfold runDAGQueriesLog runDAGQueries; dsimp only
    have h1 := evalGateLog_eq_evalGate dag C0 (v + 1) st v x
    rcases h1 with ⟨_, ho1, hc1, hm1, hcl1, hr1⟩
    have h2 := ih (evalGateLog dag C0 (v + 1) st v x).state
    rw [hc1] at h2
    rcases h2 with ⟨ho2, hc2, hm2, hcl2, hr2⟩
    rw [ho1, ho2, hc2, hm1, hm2, hcl1, hcl2, hr1, hr2]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every logged incoming point at every gate is covered by some piece in that gate's cache! -/
def CoveredByCache (st : QueryState) : Prop :=
  ∀ v : Nat, ∀ y ∈ st.incPts v, ∃ pc ∈ st.cache v, pc.InDom y

theorem coveredByCache_empty : CoveredByCache emptyQueryState := by
  intro _ _ hm; cases hm

theorem coveredByCache_recordEdge {st : QueryState} (h : CoveredByCache st) (p c : Nat) :
    CoveredByCache (recordEdge st p c) := h

theorem coveredByCache_insertCacheSt {st : QueryState} (h : CoveredByCache st) (v : Nat) (pc : MergedBitPiece) :
    CoveredByCache (insertCacheSt st v pc) := by
  intro w y hy
  rcases h w y hy with ⟨q, hqm, hqd⟩
  exact ⟨q, cacheSub_insertAt st.cache v pc w q hqm, hqd⟩

theorem fresh_miss_not_memEqv {st : QueryState} (hcov : CoveredByCache st) {v : Nat} {x : Dyad}
    (hnone : findCoveringPiece (st.cache v) x = none) : ¬ MemEqv x (st.incPts v) := by
  intro ⟨y, hym, heqv⟩
  rcases hcov v y hym with ⟨pc, hpcm, hpcd⟩
  have hxdom : pc.InDom x := (pc.inDom_congr (Dyad.eqv_symm heqv)).mp hpcd
  exact findCoveringPiece_none_iff.mp hnone pc hpcm hxdom

/-- Fundamental gate-by-gate conservation invariants:
    1. `W_online(v) = (st.cache v).length ≤ (st.incPts v).length` (every miss consumes a fresh incoming point);
    2. `CoveredByCache st` (every seen incoming point is covered by the cache);
    3. `∀ g, (st.incPts g).length` grows by at most `+1` at the queried gate `v` plus `edgeMult dag p g` per parent miss! -/
def IncPtsConserved (st : QueryState) : Prop :=
  (∀ g : Nat, (st.cache g).length ≤ (st.incPts g).length) ∧ CoveredByCache st

theorem incPtsConserved_empty : IncPtsConserved emptyQueryState :=
  ⟨fun _ => Nat.le_refl 0, coveredByCache_empty⟩

def EdgeMono (e1 e2 : Nat → Nat → Bool) : Prop :=
  ∀ p c, e1 p c = true → e2 p c = true

theorem edgeMono_refl (e : Nat → Nat → Bool) : EdgeMono e e := fun _ _ h => h
theorem edgeMono_trans {e1 e2 e3} (h1 : EdgeMono e1 e2) (h2 : EdgeMono e2 e3) : EdgeMono e1 e3 :=
  fun p c h => h2 p c (h1 p c h)
theorem edgeMono_recordEdge (st : QueryState) (p c : Nat) : EdgeMono st.actEdge (recordEdge st p c).actEdge := by
  intro a b h; unfold recordEdge; dsimp only
  cases (a = p && b = c) <;> simp [h]

theorem evalGateLog_preserves_gt {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (st : QueryState) (v w : Nat) (x : Dyad),
      v < dag.length → v < fuel → v < w →
      (evalGateLog dag C0 fuel st v x).state.cache w = st.cache w ∧
      (evalGateLog dag C0 fuel st v x).state.incPts w = st.incPts w := by
  intro fuel
  induction fuel with
  | zero => intro _ v _ _ _ hf _; exact False.elim (by omega)
  | succ f ih =>
    intro st v w x hv hf hvw
    have hgate := hwf v hv
    have hne : w ≠ v := by omega
    unfold evalGateLog; dsimp only
    cases findCoveringPiece (st.cache v) x with
    | some _ => simp [recordPt, hne]
    | none =>
      dsimp only
      cases hg : dag.getD v .id with
      | id => simp [insertCacheSt, recordPt, insertAt, hne]
      | genx => simp [insertCacheSt, recordPt, insertAt, hne]
      | genX => simp [insertCacheSt, recordPt, insertAt, hne]
      | lift u =>
        rw [hg] at hgate
        cases Dyad.leb x Dyad.one with
        | true => simp [insertCacheSt, recordPt, insertAt, hne]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          dsimp only [insertCacheSt, recordPt, insertAt]
          simp only [hne, ite_false]
          exact ih (recordEdge st v u) u w (Dyad.subOne x) (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvw)
      | bfBridge u =>
        rw [hg] at hgate
        cases Dyad.leb x Dyad.one with
        | true => simp [insertCacheSt, recordPt, insertAt, hne]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          dsimp only [insertCacheSt, recordPt, insertAt]
          simp only [hne, ite_false]
          exact ih (recordEdge st v u) u w (Dyad.subOne x) (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvw)
      | nbBridge u =>
        rw [hg] at hgate
        dsimp only [insertCacheSt, recordPt, insertAt]
        simp only [hne, ite_false]
        exact ih (recordEdge st v u) u w _ (Nat.lt_trans hgate hv) (by omega) (Nat.lt_trans hgate hvw)
      | cat u z =>
        rw [hg] at hgate
        dsimp only [insertCacheSt, recordPt, insertAt]
        simp only [hne, ite_false]
        have h1 := ih (recordEdge st v u) u w x (Nat.lt_trans hgate.1 hv) (by omega) (Nat.lt_trans hgate.1 hvw)
        have h2 := ih (recordEdge (evalGateLog dag C0 f (recordEdge st v u) u x).state v z) z w
          (evalGateLog dag C0 f (recordEdge st v u) u x).out (Nat.lt_trans hgate.2 hv) (by omega) (Nat.lt_trans hgate.2 hvw)
        dsimp only [recordEdge] at h1 h2
        exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem incPts_mono_evalGateLog (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (st : QueryState) (v g : Nat) (x : Dyad),
      (st.incPts g).length ≤ ((evalGateLog dag C0 fuel st v x).state.incPts g).length := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; exact Nat.le_refl _
  | succ f ih =>
    intro st v g x
    have hrecPt : ∀ (s : QueryState), (s.incPts g).length ≤ ((recordPt s v x).incPts g).length := fun s => by
      unfold recordPt; dsimp only
      by_cases hgv : g = v
      · subst hgv; simp only [ite_true]; exact insertUniqueDyad_length_ge x _
      · simp only [hgv, ite_false]; exact Nat.le_refl _
    unfold evalGateLog; dsimp only
    cases findCoveringPiece (st.cache v) x with
    | some _ => exact hrecPt st
    | none =>
      dsimp only
      cases dag.getD v .id with
      | id | genx | genX => exact hrecPt st
      | lift u | bfBridge u =>
        cases Dyad.leb x Dyad.one with
        | true => exact hrecPt st
        | false =>
          dsimp only [insertCacheSt]
          exact Nat.le_trans (ih (recordEdge st v u) u g (Dyad.subOne x)) (hrecPt _)
      | nbBridge u =>
        dsimp only [insertCacheSt]
        exact Nat.le_trans (ih (recordEdge st v u) u g _) (hrecPt _)
      | cat u w =>
        dsimp only [insertCacheSt]
        have h1 := ih (recordEdge st v u) u g x
        have h2 := ih (recordEdge (evalGateLog dag C0 f (recordEdge st v u) u x).state v w) w g
          (evalGateLog dag C0 f (recordEdge st v u) u x).out
        exact Nat.le_trans (Nat.le_trans h1 h2) (hrecPt _)

theorem sumParentWeightedWidths_mono (dag : List DAGGate) {c1 c2 : DAGCache} (hm : CacheMono c1 c2) (g : Nat) :
    ∀ S : Nat, sumParentWeightedWidths dag c1 g S ≤ sumParentWeightedWidths dag c2 g S
  | 0 => Nat.le_refl 0
  | n + 1 => by
    unfold sumParentWeightedWidths
    have h1 := sumParentWeightedWidths_mono dag hm g n
    have h2 := Nat.mul_le_mul_left (edgeMult dag n g) (hm n)
    omega

theorem evalGateLog_conservation {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (st : QueryState) (v : Nat) (x : Dyad),
      v < dag.length → v < fuel → Dyad.Lt Dyad.zero x →
      CacheSound dag st.cache → CacheNoDup st.cache → IncPtsConserved st →
      let r := evalGateLog dag C0 fuel st v x
      IncPtsConserved r.state ∧
      EdgeMono st.actEdge r.state.actEdge ∧
      ∀ g : Nat, g < dag.length →
        (r.state.incPts g).length - (st.incPts g).length ≤
          (if g = v then 1 else 0) +
          (sumParentWeightedWidths dag r.state.cache g dag.length -
           sumParentWeightedWidths dag st.cache g dag.length) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro st v x hv hf hx hc hnd ⟨hle_in, hcov_in⟩
    have hgate := hwf v hv
    -- Helper: closing a fresh miss at `v` after child state `stEnd` that preserved `cache v` & `incPts v`
    have close_miss : ∀ (stEnd : QueryState) (pc : MergedBitPiece),
        IncPtsConserved stEnd →
        stEnd.cache v = st.cache v →
        stEnd.incPts v = st.incPts v →
        findCoveringPiece (st.cache v) x = none →
        pc.InDom x →
        IncPtsConserved (insertCacheSt (recordPt stEnd v x) v pc) := by
      intro stEnd pc ⟨hle_e, hcov_e⟩ hcv hptv hfind hdom
      have hfind_e : findCoveringPiece (stEnd.cache v) x = none := by rw [hcv]; exact hfind
      have hfresh := fresh_miss_not_memEqv hcov_e hfind_e
      have hfresh_len := insertUniqueDyad_length_fresh hfresh
      refine ⟨fun g => ?_, fun g y hy => ?_⟩
      · unfold insertCacheSt recordPt insertAt; dsimp only
        by_cases hgv : g = v
        · subst hgv; simp only [ite_true, List.length_cons]; rw [hfresh_len]; have := hle_e g; omega
        · simp only [hgv, ite_false]; exact hle_e g
      · unfold insertCacheSt recordPt at hy ⊢; dsimp only at hy ⊢
        by_cases hgv : g = v
        · subst hgv; simp only [ite_true] at hy
          cases mem_insertUniqueDyad_cases hy with
          | inl heq => subst heq; exact ⟨pc, by unfold insertAt; simp, hdom⟩
          | inr hold =>
            rcases hcov_e g y hold with ⟨q, hqm, hqd⟩
            exact ⟨q, cacheSub_insertAt stEnd.cache g pc g q hqm, hqd⟩
        · simp only [hgv, ite_false] at hy
          rcases hcov_e g y hy with ⟨q, hqm, hqd⟩
          exact ⟨q, cacheSub_insertAt stEnd.cache v pc g q hqm, hqd⟩
    unfold evalGateLog; dsimp only
    cases hfind : findCoveringPiece (st.cache v) x with
    | some pc =>
      dsimp only
      rcases findCoveringPiece_spec hfind with ⟨hpcm, hpcd⟩
      have hle' : ∀ g, ((recordPt st v x).cache g).length ≤ ((recordPt st v x).incPts g).length := by
        intro g; unfold recordPt; dsimp only
        by_cases hgv : g = v
        · subst hgv; simp only [ite_true]; exact Nat.le_trans (hle_in g) (insertUniqueDyad_length_ge x _)
        · simp only [hgv, ite_false]; exact hle_in g
      have hcov' : CoveredByCache (recordPt st v x) := by
        intro g y hy; unfold recordPt at hy; dsimp only at hy
        by_cases hgv : g = v
        · subst hgv; simp only [ite_true] at hy
          cases mem_insertUniqueDyad_cases hy with
          | inl heq => subst heq; exact ⟨pc, hpcm, hpcd⟩
          | inr hold => exact hcov_in g y hold
        · simp only [hgv, ite_false] at hy; exact hcov_in g y hy
      refine ⟨⟨hle', hcov'⟩, edgeMono_refl _, fun g _ => ?_⟩
      unfold recordPt; dsimp only
      by_cases hgv : g = v
      · subst hgv; simp only [ite_true]; have := insertUniqueDyad_length_le x (st.incPts g); omega
      · simp only [hgv, ite_false]; omega
    | none =>
      dsimp only
      have mk_leaf : ∀ (pc : MergedBitPiece), pc.InDom x →
          IncPtsConserved (insertCacheSt (recordPt st v x) v pc) ∧
          EdgeMono st.actEdge (insertCacheSt (recordPt st v x) v pc).actEdge ∧
          ∀ g, g < dag.length →
            ((insertCacheSt (recordPt st v x) v pc).incPts g).length - (st.incPts g).length ≤
              (if g = v then 1 else 0) +
              (sumParentWeightedWidths dag (insertCacheSt (recordPt st v x) v pc).cache g dag.length -
               sumParentWeightedWidths dag st.cache g dag.length) := fun pc hdom => by
        refine ⟨close_miss st pc ⟨hle_in, hcov_in⟩ rfl rfl hfind hdom, edgeMono_refl _, fun g _ => ?_⟩
        unfold insertCacheSt recordPt; dsimp only
        by_cases hgv : g = v
        · subst hgv; simp only [ite_true]; have := insertUniqueDyad_length_le x (st.incPts g); omega
        · simp only [hgv, ite_false]; omega
      cases hg : dag.getD v .id with
      | id => exact mk_leaf MergedBitPiece.pieceId ⟨hx, trivial⟩
      | genx => exact mk_leaf (MergedBitPiece.pieceGenx x) (MergedBitPiece.pieceGenx_inDom hx)
      | genX => exact mk_leaf (MergedBitPiece.pieceGenX x) (MergedBitPiece.pieceGenX_inDom hx)
      | lift u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        have hu_lt : u < dag.length := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          exact mk_leaf MergedBitPiece.pieceLiftLow ⟨hx, Dyad.leb_true_iff.mp hleb⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
          have hih := ih (recordEdge st v u) u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd ⟨hle_in, hcov_in⟩
          have hpres := evalGateLog_preserves_gt hwf C0 f (recordEdge st v u) u v (Dyad.subOne x) hu_lt hu_f hgate
          have heqE := evalGateLog_eq_evalGate dag C0 f (recordEdge st v u) u (Dyad.subOne x)
          have hspE := evalGate_spec hwf C0 f st.cache u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd
          generalize hr1eq : evalGateLog dag C0 f (recordEdge st v u) u (Dyad.subOne x) = r1 at hih hpres heqE ⊢
          rcases hih with ⟨hcons1, hedge1, hbound1⟩
          have hdom_pc : (MergedBitPiece.liftPiece r1.piece).InDom x := by
            rw [heqE.1]; exact (MergedBitPiece.liftPiece_inDom_iff _ x).mpr ⟨hx1, hspE.2.1⟩
          refine ⟨close_miss r1.state _ hcons1 hpres.1 hpres.2 hfind hdom_pc,
                  edgeMono_trans (edgeMono_recordEdge st v u) hedge1, fun g hg_lt => ?_⟩
          have hsw_ins := sumParentWeightedWidths_insertAt dag r1.state.cache v g (MergedBitPiece.liftPiece r1.piece) dag.length hv
          have hem : edgeMult dag v g = (if u = g then 1 else 0) := by unfold edgeMult; rw [hg]
          have hmono1 : CacheMono st.cache r1.state.cache := by rw [heqE.2.2.1]; exact hspE.2.2.2.2.1
          have hsw_le := sumParentWeightedWidths_mono dag hmono1 g dag.length
          have hpt_le := incPts_mono_evalGateLog dag C0 f (recordEdge st v u) u g (Dyad.subOne x)
          rw [hr1eq] at hpt_le; dsimp only [recordEdge] at hpt_le
          have hb1 := hbound1 g hg_lt; dsimp only [recordEdge] at hb1
          unfold insertCacheSt recordPt; dsimp only
          rw [hsw_ins, hem]
          by_cases hgv : g = v
          · subst hgv; simp only [ite_true]
            have hne : u ≠ g := by omega
            simp only [hne, ite_false] at hb1 ⊢
            have hlen := insertUniqueDyad_length_le x (r1.state.incPts g)
            have hptv := hpres.2; dsimp only [recordEdge] at hptv; rw [hptv] at hlen ⊢; omega
          · simp only [hgv, ite_false]
            by_cases hgu : g = u
            · subst hgu; simp only [ite_true] at hb1 ⊢; omega
            · have hug : u ≠ g := fun h => hgu h.symm
              simp only [hgu, hug, ite_false] at hb1 ⊢; omega
      | bfBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        have hu_lt : u < dag.length := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]
          exact mk_leaf MergedBitPiece.pieceBFFirewall ⟨hx, Dyad.leb_true_iff.mp hleb⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hx1 := Dyad.leb_false_iff.mp hleb
          have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
            simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
          have hih := ih (recordEdge st v u) u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd ⟨hle_in, hcov_in⟩
          have hpres := evalGateLog_preserves_gt hwf C0 f (recordEdge st v u) u v (Dyad.subOne x) hu_lt hu_f hgate
          have heqE := evalGateLog_eq_evalGate dag C0 f (recordEdge st v u) u (Dyad.subOne x)
          have hspE := evalGate_spec hwf C0 f st.cache u (Dyad.subOne x) hu_lt hu_f hsub_pos hc hnd
          generalize hr1eq : evalGateLog dag C0 f (recordEdge st v u) u (Dyad.subOne x) = r1 at hih hpres heqE ⊢
          rcases hih with ⟨hcons1, hedge1, hbound1⟩
          have hdom_pc : (MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece)
              (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))).InDom x := by
            rw [heqE.1]
            let pL := MergedBitPiece.liftPiece (evalGate dag C0 f st.cache u (Dyad.subOne x)).piece
            have hpLd : pL.InDom x := (MergedBitPiece.liftPiece_inDom_iff _ x).mpr ⟨hx1, hspE.2.1⟩
            have hpLs : pL.Sound (DyadHomeo.lift (evalDAG dag u)) := MergedBitPiece.liftPiece_sound hspE.1
            have hy1_pos : Dyad.Lt Dyad.zero (pL.apply x) := by
              have hupos : ∀ z, Dyad.Lt Dyad.zero z → Dyad.Lt Dyad.zero ((evalDAG dag u).fwd z) := fun z hz => by
                rw [← evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]; exact evalDAG_pos hwf f u hu_lt hu_f z hz
              exact (Dyad.lt_congr (Dyad.eqv_refl _) (hpLs x hpLd)).mp (lift_pos hupos hx)
            exact (MergedBitPiece.comp_inDom_iff pL _ x).mpr ⟨hpLd, MergedBitPiece.pieceGenX_inDom hy1_pos⟩
          refine ⟨close_miss r1.state _ hcons1 hpres.1 hpres.2 hfind hdom_pc,
                  edgeMono_trans (edgeMono_recordEdge st v u) hedge1, fun g hg_lt => ?_⟩
          have hsw_ins := sumParentWeightedWidths_insertAt dag r1.state.cache v g
            (MergedBitPiece.comp (MergedBitPiece.liftPiece r1.piece)
              (MergedBitPiece.pieceGenX ((MergedBitPiece.liftPiece r1.piece).apply x))) dag.length hv
          have hem : edgeMult dag v g = (if u = g then 1 else 0) := by unfold edgeMult; rw [hg]
          have hmono1 : CacheMono st.cache r1.state.cache := by rw [heqE.2.2.1]; exact hspE.2.2.2.2.1
          have hsw_le := sumParentWeightedWidths_mono dag hmono1 g dag.length
          have hpt_le := incPts_mono_evalGateLog dag C0 f (recordEdge st v u) u g (Dyad.subOne x)
          rw [hr1eq] at hpt_le; dsimp only [recordEdge] at hpt_le
          have hb1 := hbound1 g hg_lt; dsimp only [recordEdge] at hb1
          unfold insertCacheSt recordPt; dsimp only
          rw [hsw_ins, hem]
          by_cases hgv : g = v
          · subst hgv; simp only [ite_true]
            have hne : u ≠ g := by omega
            simp only [hne, ite_false] at hb1 ⊢
            have hlen := insertUniqueDyad_length_le x (r1.state.incPts g)
            have hptv := hpres.2; dsimp only [recordEdge] at hptv; rw [hptv] at hlen ⊢; omega
          · simp only [hgv, ite_false]
            by_cases hgu : g = u
            · subst hgu; simp only [ite_true] at hb1 ⊢; omega
            · have hug : u ≠ g := fun h => hgu h.symm
              simp only [hgu, hug, ite_false] at hb1 ⊢; omega
      | nbBridge u =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        have hu_lt : u < dag.length := Nat.lt_trans hgate hv
        have hu_f : u < f := by omega
        let pX := MergedBitPiece.pieceGenX x
        let y1 := pX.apply x
        have hpX_s := MergedBitPiece.pieceGenX_sound x
        have hpX_d := MergedBitPiece.pieceGenX_inDom hx
        have hy1_pos : Dyad.Lt Dyad.zero y1 :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (hpX_s x hpX_d)).mp (genX_pos hx)
        have hih := ih (recordEdge st v u) u y1 hu_lt hu_f hy1_pos hc hnd ⟨hle_in, hcov_in⟩
        have hpres := evalGateLog_preserves_gt hwf C0 f (recordEdge st v u) u v y1 hu_lt hu_f hgate
        have heqE := evalGateLog_eq_evalGate dag C0 f (recordEdge st v u) u y1
        have hspE := evalGate_spec hwf C0 f st.cache u y1 hu_lt hu_f hy1_pos hc hnd
        generalize hr1eq : evalGateLog dag C0 f (recordEdge st v u) u y1 = r1 at hih hpres heqE ⊢
        rcases hih with ⟨hcons1, hedge1, hbound1⟩
        have hdom_pc : (MergedBitPiece.comp pX r1.piece).InDom x := by
          rw [heqE.1]; exact (MergedBitPiece.comp_inDom_iff pX _ x).mpr ⟨hpX_d, hspE.2.1⟩
        refine ⟨close_miss r1.state _ hcons1 hpres.1 hpres.2 hfind hdom_pc,
                edgeMono_trans (edgeMono_recordEdge st v u) hedge1, fun g hg_lt => ?_⟩
        have hsw_ins := sumParentWeightedWidths_insertAt dag r1.state.cache v g
          (MergedBitPiece.comp pX r1.piece) dag.length hv
        have hem : edgeMult dag v g = (if u = g then 1 else 0) := by unfold edgeMult; rw [hg]
        have hmono1 : CacheMono st.cache r1.state.cache := by rw [heqE.2.2.1]; exact hspE.2.2.2.2.1
        have hsw_le := sumParentWeightedWidths_mono dag hmono1 g dag.length
        have hpt_le := incPts_mono_evalGateLog dag C0 f (recordEdge st v u) u g y1
        rw [hr1eq] at hpt_le; dsimp only [recordEdge] at hpt_le
        have hb1 := hbound1 g hg_lt; dsimp only [recordEdge] at hb1
        unfold insertCacheSt recordPt; dsimp only
        rw [hsw_ins, hem]
        by_cases hgv : g = v
        · subst hgv; simp only [ite_true]
          have hne : u ≠ g := by omega
          simp only [hne, ite_false] at hb1 ⊢
          have hlen := insertUniqueDyad_length_le x (r1.state.incPts g)
          have hptv := hpres.2; dsimp only [recordEdge] at hptv; rw [hptv] at hlen ⊢; omega
        · simp only [hgv, ite_false]
          by_cases hgu : g = u
          · subst hgu; simp only [ite_true] at hb1 ⊢; omega
          · have hug : u ≠ g := fun h => hgu h.symm
            simp only [hgu, hug, ite_false] at hb1 ⊢; omega
      | cat u w =>
        rw [hg] at hgate; dsimp only at hgate ⊢
        have hu_lt : u < dag.length := Nat.lt_trans hgate.1 hv
        have hw_lt : w < dag.length := Nat.lt_trans hgate.2 hv
        have hu_f : u < f := by omega
        have hw_f : w < f := by omega
        have hih1 := ih (recordEdge st v u) u x hu_lt hu_f hx hc hnd ⟨hle_in, hcov_in⟩
        have hpres1 := evalGateLog_preserves_gt hwf C0 f (recordEdge st v u) u v x hu_lt hu_f hgate.1
        have heq1 := evalGateLog_eq_evalGate dag C0 f (recordEdge st v u) u x
        have hsp1 := evalGate_spec hwf C0 f st.cache u x hu_lt hu_f hx hc hnd
        generalize hr1eq : evalGateLog dag C0 f (recordEdge st v u) u x = r1 at hih1 hpres1 heq1 ⊢
        rcases hih1 with ⟨hcons1, hedge1, hbound1⟩
        have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
        have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
        have hy1_pos : Dyad.Lt Dyad.zero r1.out := by
          rw [heq1.2.1]
          have hupos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd x) := by
            rw [← evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]; exact evalDAG_pos hwf f u hu_lt hu_f x hx
          exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp hupos
        have hih2 := ih (recordEdge r1.state v w) w r1.out hw_lt hw_f hy1_pos hc1 hnd1 hcons1
        have hpres2 := evalGateLog_preserves_gt hwf C0 f (recordEdge r1.state v w) w v r1.out hw_lt hw_f hgate.2
        have heq2 := evalGateLog_eq_evalGate dag C0 f (recordEdge r1.state v w) w r1.out
        have hsp2 := evalGate_spec hwf C0 f r1.state.cache w r1.out hw_lt hw_f hy1_pos hc1 hnd1
        generalize hr2eq : evalGateLog dag C0 f (recordEdge r1.state v w) w r1.out = r2 at hih2 hpres2 heq2 ⊢
        rcases hih2 with ⟨hcons2, hedge2, hbound2⟩
        have hdom_pc : (MergedBitPiece.comp r1.piece r2.piece).InDom x := by
          have hr1_p : r1.piece.Sound (evalDAG dag u) := by rw [heq1.1]; exact hsp1.1
          have hr1_d : r1.piece.InDom x := by rw [heq1.1]; exact hsp1.2.1
          have hr1_o : Dyad.Eqv r1.out (r1.piece.apply x) := by
            rw [heq1.2.1, heq1.1]; exact Dyad.eqv_trans hsp1.2.2.1 (hsp1.1 x hsp1.2.1)
          have hr2_d : r2.piece.InDom r1.out := by rw [heq2.1]; exact hsp2.2.1
          exact (MergedBitPiece.comp_inDom_iff r1.piece r2.piece x).mpr ⟨hr1_d, (r2.piece.inDom_congr hr1_o).mp hr2_d⟩
        have hpres_c : r2.state.cache v = st.cache v := hpres2.1.trans hpres1.1
        have hpres_p : r2.state.incPts v = st.incPts v := hpres2.2.trans hpres1.2
        refine ⟨close_miss r2.state _ hcons2 hpres_c hpres_p hfind hdom_pc,
                edgeMono_trans (edgeMono_recordEdge st v u)
                  (edgeMono_trans hedge1 (edgeMono_trans (edgeMono_recordEdge r1.state v w) hedge2)),
                fun g hg_lt => ?_⟩
        have hsw_ins := sumParentWeightedWidths_insertAt dag r2.state.cache v g (MergedBitPiece.comp r1.piece r2.piece) dag.length hv
        have hem : edgeMult dag v g = (if u = g then 1 else 0) + (if w = g then 1 else 0) := by
          unfold edgeMult; rw [hg]
        have hmono1 : CacheMono st.cache r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.1
        have hmono2 : CacheMono r1.state.cache r2.state.cache := by rw [heq2.2.2.1]; exact hsp2.2.2.2.2.1
        have hsw1 := sumParentWeightedWidths_mono dag hmono1 g dag.length
        have hsw2 := sumParentWeightedWidths_mono dag hmono2 g dag.length
        have hpt1 := incPts_mono_evalGateLog dag C0 f (recordEdge st v u) u g x
        rw [hr1eq] at hpt1; dsimp only [recordEdge] at hpt1
        have hpt2 := incPts_mono_evalGateLog dag C0 f (recordEdge r1.state v w) w g r1.out
        rw [hr2eq] at hpt2; dsimp only [recordEdge] at hpt2
        have hb1 := hbound1 g hg_lt; dsimp only [recordEdge] at hb1
        have hb2 := hbound2 g hg_lt; dsimp only [recordEdge] at hb2
        unfold insertCacheSt recordPt; dsimp only
        rw [hsw_ins, hem]
        by_cases hgv : g = v
        · subst hgv; simp only [ite_true]
          have hlen := insertUniqueDyad_length_le x (r2.state.incPts g)
          rw [hpres_p] at hlen ⊢; omega
        · simp only [hgv, ite_false]
          have h1_if : (if g = u then 1 else 0) = (if u = g then 1 else 0) := by
            by_cases h : g = u
            · subst h; simp
            · have h' : u ≠ g := fun e => h e.symm; simp [h, h']
          have h2_if : (if g = w then 1 else 0) = (if w = g then 1 else 0) := by
            by_cases h : g = w
            · subst h; simp
            · have h' : w ≠ g := fun e => h e.symm; simp [h, h']
          rw [h1_if] at hb1; rw [h2_if] at hb2
          omega

theorem runDAGQueriesLog_conservation {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : QueryState),
      QueriesValid dag.length qs → CacheSound dag st.cache → CacheNoDup st.cache → IncPtsConserved st →
      let res := runDAGQueriesLog dag C0 st qs
      IncPtsConserved res.state ∧
      EdgeMono st.actEdge res.state.actEdge ∧
      ∀ g : Nat, g < dag.length →
        (res.state.incPts g).length - (st.incPts g).length ≤
          rootCount qs g +
          (sumParentWeightedWidths dag res.state.cache g dag.length -
           sumParentWeightedWidths dag st.cache g dag.length) := by
  intro qs
  induction qs with
  | nil =>
    intro st _ _ _ hcons
    dsimp only [runDAGQueriesLog, rootCount]
    exact ⟨hcons, edgeMono_refl _, fun _ _ => by omega⟩
  | cons q rest ih =>
    rcases q with ⟨v, x⟩
    intro st ⟨hv, hx, hrest⟩ hc hnd hcons
    unfold runDAGQueriesLog; dsimp only
    have hs1 := evalGateLog_conservation hwf C0 (v + 1) st v x hv (Nat.lt_succ_self v) hx hc hnd hcons
    have heq1 := evalGateLog_eq_evalGate dag C0 (v + 1) st v x
    have hsp1 := evalGate_spec hwf C0 (v + 1) st.cache v x hv (Nat.lt_succ_self v) hx hc hnd
    generalize hr1eq : evalGateLog dag C0 (v + 1) st v x = r1 at hs1 heq1 ⊢
    rcases hs1 with ⟨hcons1, hedge1, hbound1⟩
    have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
    have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
    have hs2 := ih r1.state hrest hc1 hnd1 hcons1
    have heq2 := runDAGQueriesLog_eq_runDAGQueries dag C0 rest r1.state
    have hsp2 := runDAGQueries_spec hwf C0 rest r1.state.cache hrest hc1 hnd1
    generalize hr2eq : runDAGQueriesLog dag C0 r1.state rest = r2 at hs2 heq2 ⊢
    rcases hs2 with ⟨hcons2, hedge2, hbound2⟩
    have hmono1 : CacheMono st.cache r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.1
    have hmono2 : CacheMono r1.state.cache r2.state.cache := by rw [heq2.2.1]; exact hsp2.2.2.1
    refine ⟨hcons2, edgeMono_trans hedge1 hedge2, fun g hg => ?_⟩
    have hsw1 := sumParentWeightedWidths_mono dag hmono1 g dag.length
    have hsw2 := sumParentWeightedWidths_mono dag hmono2 g dag.length
    have hpt1 := incPts_mono_evalGateLog dag C0 (v + 1) st v g x
    rw [hr1eq] at hpt1
    have hb1 := hbound1 g hg
    have hb2 := hbound2 g hg
    unfold rootCount
    have hgv_if : (if g = v then 1 else 0) = (if v = g then 1 else 0) := by
      by_cases h : g = v
      · subst h; simp
      · have h' : v ≠ g := fun e => h e.symm; simp [h, h']
    rw [hgv_if] at hb1
    omega

/-- Constructive first-occurrence erasure (ZERO non-constructive choice!). -/
def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: rest => if x = a then rest else x :: eraseFirst a rest

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ l : List α, x ∈ l → x ∈ eraseFirst a l
  | [], hm => by cases hm
  | y :: rest, hm => by
    unfold eraseFirst
    by_cases hya : y = a
    · subst hya; simp only [ite_true]
      cases hm with
      | head => exact False.elim (hne rfl)
      | tail _ ht => exact ht
    · simp only [hya, ite_false]
      cases hm with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (mem_eraseFirst_of_ne hne rest ht)

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ l : List α, a ∈ l → (eraseFirst a l).length + 1 = l.length
  | [], hm => by cases hm
  | y :: rest, hm => by
    unfold eraseFirst
    by_cases hya : y = a
    · subst hya; simp only [ite_true, List.length_cons]
    · simp only [hya, ite_false, List.length_cons]
      cases hm with
      | head => exact False.elim (hya rfl)
      | tail _ ht =>
        have ih := length_eraseFirst_of_mem rest ht
        omega

/-- Constructive `Nodup` subset cardinality bound (ZERO non-constructive choice!). -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, l2, hnd, hsub => by
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_rest⟩
    have ha_in : a ∈ l2 := hsub a (List.Mem.head _)
    have hsub_er : ∀ x ∈ rest, x ∈ eraseFirst a l2 := fun x hx => by
      have hne : x ≠ a := fun h => hnot (h ▸ hx)
      exact mem_eraseFirst_of_ne hne l2 (hsub x (List.Mem.tail _ hx))
    have hih := nodup_length_le_of_subset rest (eraseFirst a l2) hnd_rest hsub_er
    have hlen_er := length_eraseFirst_of_mem l2 ha_in
    simp only [List.length_cons]
    omega

/-- Active directed path count `pathsTo dag actEdge v p` from gate `p` down to target `v`,
    and exact Active Diamond-Split Depth `splitDepth dag actEdge v p` (counting `cat u w`
    gates where BOTH `u` and `w` actively reach `v`). -/
def pathsToAux (dag : List DAGGate) (actEdge : Nat → Nat → Bool) (v : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, p =>
    if p = v then 1
    else if p < v then 0
    else
      match dag.getD p .id with
      | .id | .genx | .genX => 0
      | .lift u | .bfBridge u | .nbBridge u =>
        if actEdge p u then pathsToAux dag actEdge v fuel u else 0
      | .cat u w =>
        (if actEdge p u then pathsToAux dag actEdge v fuel u else 0) +
        (if actEdge p w then pathsToAux dag actEdge v fuel w else 0)

def pathsTo (dag : List DAGGate) (actEdge : Nat → Nat → Bool) (v p : Nat) : Nat :=
  pathsToAux dag actEdge v (p + 1) p

def splitDepthAux (dag : List DAGGate) (actEdge : Nat → Nat → Bool) (v : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, p =>
    if p = v then 0
    else if p < v then 0
    else
      match dag.getD p .id with
      | .id | .genx | .genX => 0
      | .lift u | .bfBridge u | .nbBridge u =>
        if actEdge p u then splitDepthAux dag actEdge v fuel u else 0
      | .cat u w =>
        let pu := if actEdge p u then pathsToAux dag actEdge v fuel u else 0
        let pw := if actEdge p w then pathsToAux dag actEdge v fuel w else 0
        let du := if actEdge p u then splitDepthAux dag actEdge v fuel u else 0
        let dw := if actEdge p w then splitDepthAux dag actEdge v fuel w else 0
        if pu > 0 && pw > 0 then 1 + Nat.max du dw
        else if pu > 0 then du
        else if pw > 0 then dw
        else 0

def splitDepth (dag : List DAGGate) (actEdge : Nat → Nat → Bool) (v p : Nat) : Nat :=
  splitDepthAux dag actEdge v (p + 1) p

theorem pathsToAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) (actEdge : Nat → Nat → Bool) (v : Nat) :
    ∀ (f1 f2 p : Nat), p < dag.length → p < f1 → p < f2 →
      pathsToAux dag actEdge v f1 p = pathsToAux dag actEdge v f2 p := by
  intro f1
  induction f1 with
  | zero => intro _ p _ h1 _; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 p hp h1 h2
    cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf p hp
      unfold pathsToAux
      by_cases hpv : p = v
      · simp [hpv]
      · by_cases hlt : p < v
        · simp [hpv, hlt]
        · simp only [hpv, hlt, ite_false]
          cases hg : dag.getD p .id with
          | id | genx | genX => rfl
          | lift u | bfBridge u | nbBridge u =>
            rw [hg] at hgate
            cases actEdge p u <;> simp [ih f2' u (Nat.lt_trans hgate hp) (by omega) (by omega)]
          | cat u w =>
            rw [hg] at hgate
            have h1u := ih f2' u (Nat.lt_trans hgate.1 hp) (by omega) (by omega)
            have h1w := ih f2' w (Nat.lt_trans hgate.2 hp) (by omega) (by omega)
            cases actEdge p u <;> cases actEdge p w <;> simp [h1u, h1w]

theorem pathsTo_eq_of_lt_fuel {dag : List DAGGate} (hwf : DAGWF dag) (actEdge : Nat → Nat → Bool) {v p fuel : Nat}
    (hp : p < dag.length) (hf : p < fuel) :
    pathsToAux dag actEdge v fuel p = pathsTo dag actEdge v p :=
  pathsToAux_fuel_irrel hwf actEdge v fuel (p + 1) p hp hf (Nat.lt_succ_self p)

theorem pathsTo_mono_edge {dag : List DAGGate} (hwf : DAGWF dag) {e1 e2 : Nat → Nat → Bool}
    (hm : EdgeMono e1 e2) (v : Nat) :
    ∀ (fuel p : Nat), p < dag.length → p < fuel →
      pathsToAux dag e1 v fuel p ≤ pathsToAux dag e2 v fuel p := by
  intro fuel
  induction fuel with
  | zero => intro p _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro p hp hf
    have hgate := hwf p hp
    unfold pathsToAux
    by_cases hpv : p = v
    · simp [hpv]
    · by_cases hlt : p < v
      · simp [hpv, hlt]
      · simp only [hpv, hlt, ite_false]
        cases hg : dag.getD p .id with
        | id | genx | genX => exact Nat.le_refl 0
        | lift u | bfBridge u | nbBridge u =>
          rw [hg] at hgate; dsimp only at hgate ⊢
          cases h1 : e1 p u with
          | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
          | true =>
            rw [hm p u h1]; simp only [ite_true]
            exact ih u (Nat.lt_trans hgate hp) (by omega)
        | cat u w =>
          rw [hg] at hgate; dsimp only at hgate ⊢
          have hu_le : (if e1 p u then pathsToAux dag e1 v f u else 0) ≤
                       (if e2 p u then pathsToAux dag e2 v f u else 0) := by
            cases h1 : e1 p u with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => rw [hm p u h1]; simp only [ite_true]; exact ih u (Nat.lt_trans hgate.1 hp) (by omega)
          have hw_le : (if e1 p w then pathsToAux dag e1 v f w else 0) ≤
                       (if e2 p w then pathsToAux dag e2 v f w else 0) := by
            cases h1 : e1 p w with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => rw [hm p w h1]; simp only [ite_true]; exact ih w (Nat.lt_trans hgate.2 hp) (by omega)
          omega

theorem evalGateLog_edgeMono (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (st : QueryState) (v : Nat) (x : Dyad),
      EdgeMono st.actEdge (evalGateLog dag C0 fuel st v x).state.actEdge := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; exact edgeMono_refl _
  | succ f ih =>
    intro st v x
    unfold evalGateLog; dsimp only
    cases findCoveringPiece (st.cache v) x with
    | some _ => exact edgeMono_refl _
    | none =>
      dsimp only
      cases dag.getD v .id with
      | id | genx | genX => exact edgeMono_refl _
      | lift u | bfBridge u =>
        cases Dyad.leb x Dyad.one with
        | true => exact edgeMono_refl _
        | false =>
          exact edgeMono_trans (edgeMono_recordEdge st v u) (ih (recordEdge st v u) u (Dyad.subOne x))
      | nbBridge u =>
        exact edgeMono_trans (edgeMono_recordEdge st v u) (ih (recordEdge st v u) u _)
      | cat u w =>
        have h1 := edgeMono_trans (edgeMono_recordEdge st v u) (ih (recordEdge st v u) u x)
        have h2 := edgeMono_trans (edgeMono_recordEdge _ v w)
          (ih (recordEdge (evalGateLog dag C0 f (recordEdge st v u) u x).state v w) w
            (evalGateLog dag C0 f (recordEdge st v u) u x).out)
        exact edgeMono_trans h1 h2

theorem recordEdge_self (st : QueryState) (p c : Nat) : (recordEdge st p c).actEdge p c = true := by
  unfold recordEdge; simp

/-- Exact Single-Query Active-Path Width Bound:
    for ANY gate `v < S` and ANY query `(p, x)`,
    `(r.state.cache v).length - (st.cache v).length ≤ pathsTo dag r.state.actEdge v p`! -/
theorem evalGateLog_width_delta_le_pathsTo {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (st : QueryState) (p v : Nat) (x : Dyad),
      p < dag.length → p < fuel → v < dag.length → Dyad.Lt Dyad.zero x →
      CacheSound dag st.cache → CacheNoDup st.cache →
      let r := evalGateLog dag C0 fuel st p x
      (r.state.cache v).length - (st.cache v).length ≤ pathsTo dag r.state.actEdge v p := by
  intro fuel
  induction fuel with
  | zero => intro _ p _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro st p v x hp hf hv hx hc hnd
    have hgate := hwf p hp
    have heq_f : ∀ e, pathsTo dag e v p = pathsToAux dag e v (f + 1) p := fun e =>
      (pathsTo_eq_of_lt_fuel hwf e hp hf).symm
    unfold evalGateLog; dsimp only
    cases hfind : findCoveringPiece (st.cache p) x with
    | some _ => dsimp only [recordPt]; omega
    | none =>
      dsimp only
      by_cases hpv : p = v
      · subst hpv
        rw [heq_f]; unfold pathsToAux; simp only [ite_true]
        cases hg : dag.getD p .id with
        | id | genx | genX => simp [insertCacheSt, recordPt, insertAt]
        | lift u | bfBridge u =>
          rw [hg] at hgate
          cases Dyad.leb x Dyad.one with
          | true => simp [insertCacheSt, recordPt, insertAt]
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            dsimp only [insertCacheSt, recordPt, insertAt]; simp only [ite_true, List.length_cons]
            have hpr := evalGateLog_preserves_gt hwf C0 f (recordEdge st p u) u p (Dyad.subOne x)
              (Nat.lt_trans hgate hp) (by omega) hgate
            rw [hpr.1]; dsimp only [recordEdge]; omega
        | nbBridge u =>
          rw [hg] at hgate
          dsimp only [insertCacheSt, recordPt, insertAt]; simp only [ite_true, List.length_cons]
          have hpr := evalGateLog_preserves_gt hwf C0 f (recordEdge st p u) u p ((MergedBitPiece.pieceGenX x).apply x)
            (Nat.lt_trans hgate hp) (by omega) hgate
          rw [hpr.1]; dsimp only [recordEdge]; omega
        | cat u w =>
          rw [hg] at hgate
          dsimp only [insertCacheSt, recordPt, insertAt]; simp only [ite_true, List.length_cons]
          have hpr1 := evalGateLog_preserves_gt hwf C0 f (recordEdge st p u) u p x
            (Nat.lt_trans hgate.1 hp) (by omega) hgate.1
          have hpr2 := evalGateLog_preserves_gt hwf C0 f (recordEdge (evalGateLog dag C0 f (recordEdge st p u) u x).state p w)
            w p (evalGateLog dag C0 f (recordEdge st p u) u x).out (Nat.lt_trans hgate.2 hp) (by omega) hgate.2
          rw [hpr2.1]; dsimp only [recordEdge] at hpr1 ⊢; rw [hpr1.1]; omega
      · by_cases hlt : p < v
        · have hpr := evalGateLog_preserves_gt hwf C0 (f + 1) st p v x hp hf hlt
          unfold evalGateLog at hpr; rw [hfind] at hpr; dsimp only at hpr
          rw [hpr.1]; omega
        · have hne : v ≠ p := fun h => hpv h.symm
          cases hg : dag.getD p .id with
          | id | genx | genX => simp [insertCacheSt, recordPt, insertAt, hne]
          | lift u =>
            rw [hg] at hgate
            cases hleb : Dyad.leb x Dyad.one with
            | true => simp [insertCacheSt, recordPt, insertAt, hne]
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hx1 := Dyad.leb_false_iff.mp hleb
              have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
                simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
              have hu_lt : u < dag.length := Nat.lt_trans hgate hp
              have hu_f : u < f := by omega
              have hih := ih (recordEdge st p u) u v (Dyad.subOne x) hu_lt hu_f hv hsub_pos hc hnd
              have hact : (evalGateLog dag C0 f (recordEdge st p u) u (Dyad.subOne x)).state.actEdge p u = true :=
                evalGateLog_edgeMono dag C0 f (recordEdge st p u) u (Dyad.subOne x) p u (recordEdge_self st p u)
              dsimp only [insertCacheSt, recordPt, insertAt]; simp only [hne, ite_false]
              rw [heq_f]; unfold pathsToAux; simp only [hpv, hlt, ite_false, hg, hact, ite_true]
              rw [pathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f]; exact hih
          | bfBridge u =>
            rw [hg] at hgate
            cases hleb : Dyad.leb x Dyad.one with
            | true => simp [insertCacheSt, recordPt, insertAt, hne]
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hx1 := Dyad.leb_false_iff.mp hleb
              have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
                simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
              have hu_lt : u < dag.length := Nat.lt_trans hgate hp
              have hu_f : u < f := by omega
              have hih := ih (recordEdge st p u) u v (Dyad.subOne x) hu_lt hu_f hv hsub_pos hc hnd
              have hact : (evalGateLog dag C0 f (recordEdge st p u) u (Dyad.subOne x)).state.actEdge p u = true :=
                evalGateLog_edgeMono dag C0 f (recordEdge st p u) u (Dyad.subOne x) p u (recordEdge_self st p u)
              dsimp only [insertCacheSt, recordPt, insertAt]; simp only [hne, ite_false]
              rw [heq_f]; unfold pathsToAux; simp only [hpv, hlt, ite_false, hg, hact, ite_true]
              rw [pathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f]; exact hih
          | nbBridge u =>
            rw [hg] at hgate
            have hu_lt : u < dag.length := Nat.lt_trans hgate hp
            have hu_f : u < f := by omega
            have hy1_pos : Dyad.Lt Dyad.zero ((MergedBitPiece.pieceGenX x).apply x) :=
              (Dyad.lt_congr (Dyad.eqv_refl _) (MergedBitPiece.pieceGenX_sound x x (MergedBitPiece.pieceGenX_inDom hx))).mp (genX_pos hx)
            have hih := ih (recordEdge st p u) u v ((MergedBitPiece.pieceGenX x).apply x) hu_lt hu_f hv hy1_pos hc hnd
            have hact : (evalGateLog dag C0 f (recordEdge st p u) u ((MergedBitPiece.pieceGenX x).apply x)).state.actEdge p u = true :=
              evalGateLog_edgeMono dag C0 f (recordEdge st p u) u ((MergedBitPiece.pieceGenX x).apply x) p u (recordEdge_self st p u)
            dsimp only [insertCacheSt, recordPt, insertAt]; simp only [hne, ite_false]
            rw [heq_f]; unfold pathsToAux; simp only [hpv, hlt, ite_false, hg]
            rw [hact]; simp only [ite_true]
            rw [pathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f]; exact hih
          | cat u w =>
            rw [hg] at hgate
            have hu_lt : u < dag.length := Nat.lt_trans hgate.1 hp
            have hw_lt : w < dag.length := Nat.lt_trans hgate.2 hp
            have hu_f : u < f := by omega
            have hw_f : w < f := by omega
            have hih1 := ih (recordEdge st p u) u v x hu_lt hu_f hv hx hc hnd
            have heq1 := evalGateLog_eq_evalGate dag C0 f (recordEdge st p u) u x
            have hsp1 := evalGate_spec hwf C0 f st.cache u x hu_lt hu_f hx hc hnd
            generalize hr1eq : evalGateLog dag C0 f (recordEdge st p u) u x = r1 at hih1 heq1 ⊢
            have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
            have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
            have hy1_pos : Dyad.Lt Dyad.zero r1.out := by
              rw [heq1.2.1]
              have hupos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd x) := by
                rw [← evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]; exact evalDAG_pos hwf f u hu_lt hu_f x hx
              exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp hupos
            have hih2 := ih (recordEdge r1.state p w) w v r1.out hw_lt hw_f hv hy1_pos hc1 hnd1
            generalize hr2eq : evalGateLog dag C0 f (recordEdge r1.state p w) w r1.out = r2 at hih2 ⊢
            have hm_12 : EdgeMono r1.state.actEdge r2.state.actEdge := by
              rw [← hr2eq]
              exact edgeMono_trans (edgeMono_recordEdge r1.state p w) (evalGateLog_edgeMono dag C0 f _ w r1.out)
            have hact_u1 : r1.state.actEdge p u = true := by
              rw [← hr1eq]
              exact evalGateLog_edgeMono dag C0 f (recordEdge st p u) u x p u (recordEdge_self st p u)
            have hact_u2 : r2.state.actEdge p u = true := hm_12 p u hact_u1
            have hact_w2 : r2.state.actEdge p w = true := by
              rw [← hr2eq]
              exact evalGateLog_edgeMono dag C0 f (recordEdge r1.state p w) w r1.out p w (recordEdge_self r1.state p w)
            have hmono1 : (st.cache v).length ≤ (r1.state.cache v).length := by
              rw [heq1.2.2.1]; exact hsp1.2.2.2.2.1 v
            have hpu_mono : pathsTo dag r1.state.actEdge v u ≤ pathsTo dag r2.state.actEdge v u := by
              unfold pathsTo; exact pathsTo_mono_edge hwf hm_12 v (u + 1) u hu_lt (Nat.lt_succ_self u)
            dsimp only [insertCacheSt, recordPt, insertAt]; simp only [hne, ite_false]
            rw [hr1eq, hr2eq]
            rw [heq_f]; unfold pathsToAux; simp only [hpv, hlt, ite_false, hg]
            rw [hact_u2, hact_w2]; simp only [ite_true]
            rw [pathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f, pathsTo_eq_of_lt_fuel hwf _ hw_lt hw_f]
            dsimp only [recordEdge] at hih1 hih2
            omega

def sumRootPaths (dag : List DAGGate) (actEdge : Nat → Nat → Bool) (v : Nat) : List (Nat × Dyad) → Nat
  | [] => 0
  | (r, _) :: rest => pathsTo dag actEdge v r + sumRootPaths dag actEdge v rest

theorem sumRootPaths_mono_edge {dag : List DAGGate} (hwf : DAGWF dag) {e1 e2 : Nat → Nat → Bool}
    (hm : EdgeMono e1 e2) (v : Nat) :
    ∀ qs : List (Nat × Dyad), QueriesValid dag.length qs →
      sumRootPaths dag e1 v qs ≤ sumRootPaths dag e2 v qs
  | [], _ => Nat.le_refl 0
  | (r, _) :: rest, ⟨hr, _, hrest⟩ => by
    unfold sumRootPaths
    have h1 : pathsTo dag e1 v r ≤ pathsTo dag e2 v r :=
      pathsTo_mono_edge hwf hm v (r + 1) r hr (Nat.lt_succ_self r)
    have h2 := sumRootPaths_mono_edge hwf hm v rest hrest
    omega

theorem runDAGQueriesLog_width_le_sumRootPaths {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : QueryState) (v : Nat),
      v < dag.length → QueriesValid dag.length qs → CacheSound dag st.cache → CacheNoDup st.cache →
      let res := runDAGQueriesLog dag C0 st qs
      (res.state.cache v).length - (st.cache v).length ≤ sumRootPaths dag res.state.actEdge v qs := by
  intro qs
  induction qs with
  | nil => intro _ _ _ _ _ _; dsimp only [runDAGQueriesLog, sumRootPaths]; omega
  | cons q rest ih =>
    rcases q with ⟨r, x⟩
    intro st v hv ⟨hr, hx, hrest⟩ hc hnd
    unfold runDAGQueriesLog sumRootPaths; dsimp only
    have h1 := evalGateLog_width_delta_le_pathsTo hwf C0 (r + 1) st r v x hr (Nat.lt_succ_self r) hv hx hc hnd
    have heq1 := evalGateLog_eq_evalGate dag C0 (r + 1) st r x
    have hsp1 := evalGate_spec hwf C0 (r + 1) st.cache r x hr (Nat.lt_succ_self r) hx hc hnd
    generalize hr1eq : evalGateLog dag C0 (r + 1) st r x = r1 at h1 heq1 ⊢
    have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
    have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
    have h2 := ih r1.state v hv hrest hc1 hnd1
    have hcons_e : EdgeMono r1.state.actEdge (runDAGQueriesLog dag C0 r1.state rest).state.actEdge := by
      clear h1 h2 ih heq1 hsp1 hr1eq hc hnd hc1 hnd1 hrest hr hx hv
      induction rest generalizing r1 with
      | nil => exact edgeMono_refl _
      | cons q' rs ihr =>
        rcases q' with ⟨r', x'⟩
        unfold runDAGQueriesLog; dsimp only
        have hm1 := evalGateLog_edgeMono dag C0 (r' + 1) r1.state r' x'
        exact edgeMono_trans hm1 (ihr (evalGateLog dag C0 (r' + 1) r1.state r' x'))
    have hp_mono : pathsTo dag r1.state.actEdge v r ≤
        pathsTo dag (runDAGQueriesLog dag C0 r1.state rest).state.actEdge v r :=
      pathsTo_mono_edge hwf hcons_e v (r + 1) r hr (Nat.lt_succ_self r)
    have hmono1 : (st.cache v).length ≤ (r1.state.cache v).length := by
      rw [heq1.2.2.1]; exact hsp1.2.2.2.2.1 v
    omega

theorem splitDepthAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) (actEdge : Nat → Nat → Bool) (v : Nat) :
    ∀ (f1 f2 p : Nat), p < dag.length → p < f1 → p < f2 →
      splitDepthAux dag actEdge v f1 p = splitDepthAux dag actEdge v f2 p := by
  intro f1
  induction f1 with
  | zero => intro _ p _ h1 _; exact False.elim (by omega)
  | succ f1' ih =>
    intro f2 p hp h1 h2
    cases f2 with
    | zero => exact False.elim (by omega)
    | succ f2' =>
      have hgate := hwf p hp
      unfold splitDepthAux
      by_cases hpv : p = v
      · simp [hpv]
      · by_cases hlt : p < v
        · simp [hpv, hlt]
        · simp only [hpv, hlt, ite_false]
          cases hg : dag.getD p .id with
          | id | genx | genX => rfl
          | lift u | bfBridge u | nbBridge u =>
            rw [hg] at hgate
            cases actEdge p u <;> simp [ih f2' u (Nat.lt_trans hgate hp) (by omega) (by omega)]
          | cat u w =>
            rw [hg] at hgate
            have hpu := pathsToAux_fuel_irrel hwf actEdge v f1' f2' u (Nat.lt_trans hgate.1 hp) (by omega) (by omega)
            have hpw := pathsToAux_fuel_irrel hwf actEdge v f1' f2' w (Nat.lt_trans hgate.2 hp) (by omega) (by omega)
            have hdu := ih f2' u (Nat.lt_trans hgate.1 hp) (by omega) (by omega)
            have hdw := ih f2' w (Nat.lt_trans hgate.2 hp) (by omega) (by omega)
            cases actEdge p u <;> cases actEdge p w <;> simp [hpu, hpw, hdu, hdw]

theorem splitDepth_eq_of_lt_fuel {dag : List DAGGate} (hwf : DAGWF dag) (actEdge : Nat → Nat → Bool) {v p fuel : Nat}
    (hp : p < dag.length) (hf : p < fuel) :
    splitDepthAux dag actEdge v fuel p = splitDepth dag actEdge v p :=
  splitDepthAux_fuel_irrel hwf actEdge v fuel (p + 1) p hp hf (Nat.lt_succ_self p)

theorem nat_pow_mono_exp {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsp : e2 = e1 + (e2 - e1) := by omega
  rw [hsp, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := Nat.one_le_pow _ _ (by omega)
  simpa [Nat.mul_one] using Nat.mul_le_mul_left (b ^ e1) hpos

theorem nat_pow_mono_base {b1 b2 k : Nat} (h : b1 ≤ b2) : b1 ^ k ≤ b2 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h

/-- Exact Path-to-SplitDepth Inequality: `pathsTo dag actEdge v p ≤ 2 ^ (splitDepth dag actEdge v p)`! -/
theorem pathsTo_le_two_pow_splitDepth {dag : List DAGGate} (hwf : DAGWF dag) (actEdge : Nat → Nat → Bool) (v : Nat) :
    ∀ (fuel p : Nat), p < dag.length → p < fuel →
      pathsToAux dag actEdge v fuel p ≤ 2 ^ (splitDepthAux dag actEdge v fuel p) := by
  intro fuel
  induction fuel with
  | zero => intro p _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro p hp hf
    have hgate := hwf p hp
    unfold pathsToAux splitDepthAux
    by_cases hpv : p = v
    · simp [hpv]
    · by_cases hlt : p < v
      · simp [hpv, hlt]
      · simp only [hpv, hlt, ite_false]
        cases hg : dag.getD p .id with
        | id | genx | genX => exact Nat.zero_le _
        | lift u | bfBridge u | nbBridge u =>
          rw [hg] at hgate; dsimp only at hgate ⊢
          cases actEdge p u with
          | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
          | true => simp only [ite_true]; exact ih u (Nat.lt_trans hgate hp) (by omega)
        | cat u w =>
          rw [hg] at hgate; dsimp only at hgate ⊢
          have hu_le : (if actEdge p u then pathsToAux dag actEdge v f u else 0) ≤
              2 ^ (if actEdge p u then splitDepthAux dag actEdge v f u else 0) := by
            cases actEdge p u with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => simp only [ite_true]; exact ih u (Nat.lt_trans hgate.1 hp) (by omega)
          have hw_le : (if actEdge p w then pathsToAux dag actEdge v f w else 0) ≤
              2 ^ (if actEdge p w then splitDepthAux dag actEdge v f w else 0) := by
            cases actEdge p w with
            | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
            | true => simp only [ite_true]; exact ih w (Nat.lt_trans hgate.2 hp) (by omega)
          let pu := if actEdge p u then pathsToAux dag actEdge v f u else 0
          let pw := if actEdge p w then pathsToAux dag actEdge v f w else 0
          let du := if actEdge p u then splitDepthAux dag actEdge v f u else 0
          let dw := if actEdge p w then splitDepthAux dag actEdge v f w else 0
          change pu + pw ≤ 2 ^ (if pu > 0 && pw > 0 then 1 + Nat.max du dw
                                else if pu > 0 then du else if pw > 0 then dw else 0)
          change pu ≤ 2 ^ du at hu_le
          change pw ≤ 2 ^ dw at hw_le
          cases hpu : decide (pu > 0) with
          | true =>
            have hpu' : pu > 0 := of_decide_eq_true hpu
            cases hpw : decide (pw > 0) with
            | true =>
              simp only [Bool.and_self, ite_true]
              have h1 : 2 ^ du ≤ 2 ^ (Nat.max du dw) := nat_pow_mono_exp (by omega) (Nat.le_max_left du dw)
              have h2 : 2 ^ dw ≤ 2 ^ (Nat.max du dw) := nat_pow_mono_exp (by omega) (Nat.le_max_right du dw)
              have hpow : 2 ^ (1 + Nat.max du dw) = 2 ^ (Nat.max du dw) + 2 ^ (Nat.max du dw) := by
                rw [Nat.add_comm, Nat.pow_succ]; omega
              omega
            | false =>
              have hpw0 : pw = 0 := by
                have hn : ¬ (pw > 0) := of_decide_eq_false hpw; omega
              simp only [Bool.and_false, Bool.false_eq_true, ite_false, hpu', ite_true]; omega
          | false =>
            have hpu0 : pu = 0 := by
              have hn : ¬ (pu > 0) := of_decide_eq_false hpu; omega
            simp only [Bool.false_and, Bool.false_eq_true, ite_false, hpu0, Nat.lt_irrefl]
            cases hpw : decide (pw > 0) with
            | true =>
              have hpw' : pw > 0 := of_decide_eq_true hpw
              simp only [hpw', ite_true]; omega
            | false =>
              have hpw0 : pw = 0 := by
                have hn : ¬ (pw > 0) := of_decide_eq_false hpw; omega
              simp only [hpw0, Nat.lt_irrefl, ite_false]; omega

theorem pathsTo_le_pow_splitDepth {dag : List DAGGate} (hwf : DAGWF dag) (actEdge : Nat → Nat → Bool)
    {v p B d : Nat} (hp : p < dag.length) (hB : d = 0 ∨ 2 ≤ B) (hd : splitDepth dag actEdge v p ≤ d) :
    pathsTo dag actEdge v p ≤ B ^ d := by
  have h2 := pathsTo_le_two_pow_splitDepth hwf actEdge v (p + 1) p hp (Nat.lt_succ_self p)
  change pathsTo dag actEdge v p ≤ 2 ^ splitDepth dag actEdge v p at h2
  cases hB with
  | inl hd0 =>
    subst hd0
    have hsd0 : splitDepth dag actEdge v p = 0 := by omega
    rw [hsd0] at h2; simp only [Nat.pow_zero] at h2 ⊢; exact h2
  | inr hB2 =>
    have hstep1 : 2 ^ splitDepth dag actEdge v p ≤ 2 ^ d := nat_pow_mono_exp (by omega) hd
    have hstep2 : 2 ^ d ≤ B ^ d := nat_pow_mono_base hB2
    exact Nat.le_trans h2 (Nat.le_trans hstep1 hstep2)

/-- Constructive search witness: if `sumRootPaths > Q * 2^d`, finds a concrete query `(r, x) ∈ qs`
    whose `splitDepth dag actEdge v r > d` (ZERO non-constructive choice!). -/
theorem exists_query_high_splitDepth_of_sumRootPaths_gt {dag : List DAGGate} (hwf : DAGWF dag)
    (actEdge : Nat → Nat → Bool) (v d : Nat) :
    ∀ qs : List (Nat × Dyad), QueriesValid dag.length qs →
      qs.length * 2 ^ d < sumRootPaths dag actEdge v qs →
      ∃ q ∈ qs, d < splitDepth dag actEdge v q.1
  | [], _, hgt => by simp [sumRootPaths] at hgt
  | (r, x) :: rest, ⟨hr, _, hrest⟩, hgt => by
    unfold sumRootPaths at hgt; simp only [List.length_cons, Nat.succ_mul] at hgt
    by_cases hdr : d < splitDepth dag actEdge v r
    · exact ⟨(r, x), List.Mem.head _, hdr⟩
    · have hle : pathsTo dag actEdge v r ≤ 2 ^ d :=
        pathsTo_le_pow_splitDepth hwf actEdge hr (Or.inr (Nat.le_refl 2)) (by omega)
      have hgt_rest : rest.length * 2 ^ d < sumRootPaths dag actEdge v rest := by omega
      rcases exists_query_high_splitDepth_of_sumRootPaths_gt hwf actEdge v d rest hrest hgt_rest with ⟨q, hqm, hqd⟩
      exact ⟨q, List.Mem.tail _ hqm, hqd⟩

/-- **HEADLINE THEOREM 1 (`theorem_exact_gate_width_conservation_and_necessary_condition` — 100% Choice-Free)**:
    For ANY well-formed `S`-gate `CompDAG`, ANY `Q` valid queries `qs` starting from `emptyQueryState`,
    and ANY gate `v < S`:
    1. **Exact Incoming-Point & Parent-Miss Conservation**:
       `W_online(v) = (res.state.cache v).length ≤ (res.state.incPts v).length ≤ rootCount qs v + ∑_{p < S} edgeMult dag p v * W_online(p)`;
    2. **Exact Breakpoint / Canonical-Piece Conservation**:
       For ANY finite piece library `F_v` containing all pieces synthesized at `v`, `W_online(v) ≤ F_v.length`
       (so `W_online(v) ≤ min (rootCount qs v + sumParentWeightedWidths, F_v.length)`);
    3. **Exact Active-Path Conservation**:
       `W_online(v) ≤ sumRootPaths dag res.state.actEdge v qs`;
    4. **Exact Necessary Condition for Super-Linear / Super-`2^d` Width**:
       `W_online(v) > Q * 2 ^ d → ∃ q ∈ qs, splitDepth dag res.state.actEdge v q.1 > d`!
       In particular, `W_online(v) > Q` REQUIRES at least one active diamond/squaring split (`splitDepth ≥ 1`),
       and super-polynomial width `W_online(v) > Q * 2^d` REQUIRES cascading split depth `> d`! -/
theorem theorem_exact_gate_width_conservation_and_necessary_condition
    (dag : List DAGGate) (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs)
    (v : Nat) (hv : v < dag.length) :
    let res := runDAGQueriesLog dag C0 emptyQueryState qs
    (res.state.cache v).length ≤ (res.state.incPts v).length ∧
    (res.state.incPts v).length ≤ rootCount qs v + sumParentWeightedWidths dag res.state.cache v dag.length ∧
    (∀ Fv : List MergedBitPiece, (∀ pc ∈ res.state.cache v, pc ∈ Fv) →
      (res.state.cache v).length ≤ Nat.min (rootCount qs v + sumParentWeightedWidths dag res.state.cache v dag.length) Fv.length) ∧
    (res.state.cache v).length ≤ sumRootPaths dag res.state.actEdge v qs ∧
    (∀ d : Nat, qs.length * 2 ^ d < (res.state.cache v).length →
      ∃ q ∈ qs, d < splitDepth dag res.state.actEdge v q.1) := by
  dsimp only
  have hcons := runDAGQueriesLog_conservation hwf C0 qs emptyQueryState hq
    (cacheSound_empty dag) cacheNoDup_empty incPtsConserved_empty
  have hpaths := runDAGQueriesLog_width_le_sumRootPaths hwf C0 qs emptyQueryState v hv hq
    (cacheSound_empty dag) cacheNoDup_empty
  have heq := runDAGQueriesLog_eq_runDAGQueries dag C0 qs emptyQueryState
  have hsp := runDAGQueries_spec hwf C0 qs emptyCache hq (cacheSound_empty dag) cacheNoDup_empty
  have hnd : CacheNoDup (runDAGQueriesLog dag C0 emptyQueryState qs).state.cache := by
    rw [heq.2.1]; exact hsp.2.2.2.1
  have h1 : ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache v).length ≤
            ((runDAGQueriesLog dag C0 emptyQueryState qs).state.incPts v).length := hcons.1.1 v
  have h2 : ((runDAGQueriesLog dag C0 emptyQueryState qs).state.incPts v).length ≤
            rootCount qs v + sumParentWeightedWidths dag (runDAGQueriesLog dag C0 emptyQueryState qs).state.cache v dag.length := by
    have hb := hcons.2.2 v hv
    dsimp only [emptyQueryState] at hb
    rw [List.length_nil, sumParentWeightedWidths_empty, Nat.sub_zero, Nat.sub_zero] at hb
    exact hb
  have h3 : ∀ Fv : List MergedBitPiece,
      (∀ pc ∈ (runDAGQueriesLog dag C0 emptyQueryState qs).state.cache v, pc ∈ Fv) →
      ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache v).length ≤
        Nat.min (rootCount qs v + sumParentWeightedWidths dag (runDAGQueriesLog dag C0 emptyQueryState qs).state.cache v dag.length) Fv.length := by
    intro Fv hsub
    have hfv := nodup_length_le_of_subset _ Fv (hnd v) hsub
    exact Nat.le_min.mpr ⟨Nat.le_trans h1 h2, hfv⟩
  have h4 : ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache v).length ≤
            sumRootPaths dag (runDAGQueriesLog dag C0 emptyQueryState qs).state.actEdge v qs := by
    dsimp only [emptyQueryState, emptyCache] at hpaths
    rw [List.length_nil, Nat.sub_zero] at hpaths
    exact hpaths
  have h5 : ∀ d : Nat, qs.length * 2 ^ d < ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache v).length →
      ∃ q ∈ qs, d < splitDepth dag (runDAGQueriesLog dag C0 emptyQueryState qs).state.actEdge v q.1 := by
    intro d hgt
    exact exists_query_high_splitDepth_of_sumRootPaths_gt hwf _ v d qs hq (Nat.lt_of_lt_of_le hgt h4)
  exact ⟨h1, h2, h3, h4, h5⟩

-- =============================================================================
-- SECTION 2: THEOREM 2 — Sharp Abstract Exponential Splitting Lower Bound
--            (`CascadingSplitDAG k` → `W_online = 2^k` from a Single Query!)
-- =============================================================================

namespace Dyad

def pow2Inv (e : Nat) : Dyad := ⟨1, e⟩

theorem pow2Inv_pos (e : Nat) : Lt zero (pow2Inv e) := by
  unfold Lt zero pow2Inv; dsimp only; simp

theorem pow2Inv_half (e : Nat) : Eqv (half (pow2Inv e)) (pow2Inv (e + 1)) := rfl

theorem pow2Inv_dbl (e : Nat) : Eqv (dbl (pow2Inv (e + 1))) (pow2Inv e) := by
  unfold Eqv dbl pow2Inv; dsimp only
  rw [Int.pow_succ]; omega

theorem pow2Inv_lt_of_gt {e1 e2 : Nat} (h : e2 < e1) : Lt (pow2Inv e1) (pow2Inv e2) := by
  unfold Lt pow2Inv; dsimp only; simp only [Int.one_mul]
  have hsp : e1 = e2 + (e1 - e2) := by omega
  have hge : 1 ≤ e1 - e2 := by omega
  have hpow : (2 ^ e1 : Int) = (2 ^ e2 : Int) * (2 ^ (e1 - e2) : Int) := by rw [← Int.pow_add, ← hsp]
  have hgt1 : (1 : Int) < (2 ^ (e1 - e2) : Int) := by
    have hk : e1 - e2 = (e1 - e2 - 1) + 1 := by omega
    rw [hk, Int.pow_succ]; have := pow2_pos_int (e1 - e2 - 1); omega
  have hpos := pow2_pos_int e2
  have hm := Int.mul_lt_mul_of_pos_left hgt1 hpos
  rw [Int.mul_one, ← hpow] at hm; exact hm

theorem pow2Inv_le_of_ge {e1 e2 : Nat} (h : e2 ≤ e1) : Le (pow2Inv e1) (pow2Inv e2) := by
  by_cases heq : e1 = e2
  · subst heq; exact le_refl _
  · exact le_of_lt (pow2Inv_lt_of_gt (by omega))

theorem sub_zero (a : Dyad) : Eqv (sub a zero) a := by
  unfold Eqv sub zero; dsimp only; simp

theorem ofNat_add (a b : Nat) : Eqv (add (ofNat a) (ofNat b)) (ofNat (a + b)) := by
  unfold Eqv add ofNat; dsimp only; simp

theorem ofNat_sub {a b : Nat} (h : b ≤ a) : Eqv (sub (ofNat a) (ofNat b)) (ofNat (a - b)) := by
  unfold Eqv sub ofNat; dsimp only; simp; omega

theorem ofNat_lt_iff {a b : Nat} : Lt (ofNat a) (ofNat b) ↔ a < b := by
  unfold Lt ofNat; dsimp only; simp

theorem ofNat_le_iff {a b : Nat} : Le (ofNat a) (ofNat b) ↔ a ≤ b := by
  unfold Le ofNat; dsimp only; simp

theorem add_lt_add_left (c : Dyad) {a b : Dyad} (h : Lt a b) : Lt (add c a) (add c b) := by
  have hlt : Lt (add a c) (add b c) := by
    rw [add_lt_iff_lt_sub]
    exact (lt_congr (sub_add_cancel a c) (eqv_refl b)).mpr h
  exact (lt_congr (add_comm a c) (add_comm b c)).mp hlt

theorem add_le_add_left (c : Dyad) {a b : Dyad} (h : Le a b) : Le (add c a) (add c b) := by
  have hle : Le (add a c) (add b c) := by
    rw [add_le_iff_le_sub]
    exact (le_congr (eqv_refl a) (eqv_symm (sub_add_cancel b c))).mp h
  exact (le_congr (add_comm a c) (add_comm b c)).mp hle

theorem add_lt_add_right (c : Dyad) {a b : Dyad} (h : Lt a b) : Lt (add a c) (add b c) :=
  (lt_congr (add_comm c a) (add_comm c b)).mp (add_lt_add_left c h)

theorem add_le_add_right (c : Dyad) {a b : Dyad} (h : Le a b) : Le (add a c) (add b c) :=
  (le_congr (add_comm c a) (add_comm c b)).mp (add_le_add_left c h)

theorem sub_add_left_cancel (a b : Dyad) : Eqv (sub (add a b) a) b :=
  eqv_trans (sub_congr (add_comm a b) (eqv_refl a)) (sub_add_cancel b a)

theorem sub_sub_cancel (a b c : Dyad) : Eqv (sub (add a b) (add a c)) (sub b c) :=
  eqv_trans (sub_congr (add_comm a b) (add_comm a c)) (sub_add_cancel_right b c a)

theorem sub_lt_iff_lt_add {a b c : Dyad} : Lt (sub a b) c ↔ Lt a (add c b) :=
  add_lt_iff_lt_sub.symm

theorem sub_eqv_of_add_eqv {a b c : Dyad} (h : Eqv a (add b c)) : Eqv (sub a c) b :=
  eqv_trans (sub_congr h (eqv_refl c)) (sub_add_cancel b c)

theorem lt_sub_iff_add_lt {a b c : Dyad} : Lt a (sub b c) ↔ Lt (add a c) b := by
  unfold Lt add sub; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]
  have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc]
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]
  have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]
  rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem dbl_eqv_add_self (a : Dyad) : Eqv (dbl a) (add a a) := by
  unfold Eqv dbl add; dsimp only; rw [Int.pow_add, Int.add_mul, ← Int.two_mul, Int.mul_assoc, Int.mul_assoc]

end Dyad

/-- Constructive list builder of length `n` with `i`-th element `f i`. -/
def buildList {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => buildList f n ++ [f n]

theorem buildList_length {α : Type} (f : Nat → α) : ∀ n : Nat, (buildList f n).length = n
  | 0 => rfl
  | n + 1 => by unfold buildList; simp [buildList_length f n]

theorem list_getD_append_left {α : Type} :
    ∀ (l1 l2 : List α) (i : Nat) (d : α), i < l1.length → (l1 ++ l2).getD i d = l1.getD i d
  | [], _, _, _, hi => by simp at hi
  | a :: rest, l2, 0, d, _ => rfl
  | a :: rest, l2, i + 1, d, hi => by
    simp only [List.cons_append, List.getD_cons_succ]
    exact list_getD_append_left rest l2 i d (by simp at hi; omega)

theorem list_getD_append_right {α : Type} :
    ∀ (l1 l2 : List α) (i : Nat) (d : α), l1.length ≤ i → (l1 ++ l2).getD i d = l2.getD (i - l1.length) d
  | [], l2, i, d, _ => by simp only [List.nil_append, List.length_nil, Nat.sub_zero]
  | a :: rest, _, 0, _, hi => False.elim (Nat.not_succ_le_zero rest.length hi)
  | a :: rest, l2, i + 1, d, hi => by
    simp only [List.cons_append, List.getD_cons_succ, List.length_cons] at hi ⊢
    rw [Nat.succ_sub_succ]
    exact list_getD_append_right rest l2 i d (Nat.le_of_succ_le_succ hi)

theorem buildList_getD {α : Type} (f : Nat → α) (d : α) :
    ∀ (n i : Nat), i < n → (buildList f n).getD i d = f i
  | 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, i, hi => by
    unfold buildList
    by_cases hlt : i < n
    · rw [list_getD_append_left _ _ _ _ (by rw [buildList_length]; exact hlt)]
      exact buildList_getD f d n i hlt
    · have heq : i = n := by omega
      subst heq
      rw [list_getD_append_right _ _ _ _ (by rw [buildList_length]; exact Nat.le_refl _)]
      rw [buildList_length, Nat.sub_self]; rfl

-- Exact gate indices of `CascadingSplitDAG k` (`6 * k + 7` pure Thompson-`F` gates)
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

/-- Pure Thompson-`F` (`{genx, genX, lift, cat}`) `O(k)`-gate DAG realizing
    exact `2^k` non-monotone query splitting from a single query `yPt 0 = 5/2`! -/
def cascadingSplitDAG (k : Nat) : List DAGGate :=
  buildList (cascadingSplitGate k) (6 * k + 7)

theorem cascadingSplitDAG_length (k : Nat) : (cascadingSplitDAG k).length = 6 * k + 7 :=
  buildList_length (cascadingSplitGate k) (6 * k + 7)

theorem cascadingSplitDAG_getD (k i : Nat) (hi : i < 6 * k + 7) :
    (cascadingSplitDAG k).getD i .id = cascadingSplitGate k i :=
  buildList_getD (cascadingSplitGate k) .id (6 * k + 7) i hi

theorem xPowGate_lt {j : Nat} : xPowGate j < 6 + 2 * j := by
  cases j with | zero => dsimp only [xPowGate]; omega | succ m => dsimp only [xPowGate]; omega

theorem XPowGate_lt {j : Nat} : XPowGate j < 7 + 2 * j := by
  cases j with | zero => dsimp only [XPowGate]; omega | succ m => dsimp only [XPowGate]; omega

theorem combGate_lt {k j : Nat} : combGate k j < 6 + 2 * k + 3 * j := by
  cases j <;> simp [combGate] <;> omega

theorem combGate_le_stepGate (k j : Nat) (hj : j ≤ k) : combGate k j < stepGate k := by
  cases j <;> simp [combGate, stepGate] <;> omega

theorem iterGate_lt_len (k j : Nat) (hj : j ≤ k) : iterGate k j < 6 * k + 7 := by
  cases j <;> simp [iterGate, stepGate] <;> omega

theorem iterGate_eq (k j : Nat) : iterGate k j = stepGate k + j := by
  cases j <;> simp [iterGate, stepGate] <;> omega

theorem cascadingSplitDAG_wf (k : Nat) : DAGWF (cascadingSplitDAG k) := by
  intro i hi
  rw [cascadingSplitDAG_length] at hi
  rw [cascadingSplitDAG_getD k i hi]
  unfold cascadingSplitGate
  by_cases h0 : i = 0
  · simp [h0]
  · simp only [h0, ite_false]
    by_cases h1 : i = 1
    · simp [h1]
    · simp only [h1, ite_false]
      by_cases h2 : i = 2
      · simp [h2]
      · simp only [h2, ite_false]
        by_cases h3 : i = 3
        · simp [h3]
        · simp only [h3, ite_false]
          by_cases h4 : i = 4
          · simp [h4]
          · simp only [h4, ite_false]
            by_cases h5 : i = 5
            · simp [h5]
            · simp only [h5, ite_false]
              by_cases h6 : i < 6 + 2 * k
              · simp only [h6, ite_true]
                by_cases hev : (i - 6) % 2 = 0
                · simp only [hev, ite_true]
                  have hx := @xPowGate_lt ((i - 6) / 2)
                  exact ⟨by omega, by omega⟩
                · simp only [hev, ite_false]
                  have hX := @XPowGate_lt ((i - 6) / 2)
                  exact ⟨by omega, by omega⟩
              · simp only [h6, ite_false]
                by_cases h7 : i < 6 + 5 * k
                · simp only [h7, ite_true]
                  by_cases hr0 : (i - (6 + 2 * k)) % 3 = 0
                  · simp only [hr0, ite_true]
                    have hc := @combGate_lt k ((i - (6 + 2 * k)) / 3)
                    simp only [XPowGate]; exact ⟨by omega, by omega⟩
                  · simp only [hr0, ite_false]
                    by_cases hr1 : (i - (6 + 2 * k)) % 3 = 1
                    · simp only [hr1, ite_true]
                      simp only [xPowGate]; exact ⟨by omega, by omega⟩
                    · simp only [hr1, ite_false]
                      have hc := @combGate_lt k ((i - (6 + 2 * k)) / 3)
                      exact ⟨by omega, by omega⟩
                · simp only [h7, ite_false]
                  by_cases h8 : i = 6 + 5 * k
                  · simp only [h8, ite_true]
                    have hc := combGate_le_stepGate k k (Nat.le_refl k)
                    unfold stepGate at hc; exact ⟨by omega, by omega⟩
                  · simp only [h8, ite_false]
                    rw [iterGate_eq]; unfold stepGate; exact ⟨by omega, by omega⟩

-- Exact `getD` accessors for every gate family of `cascadingSplitDAG k`
theorem cs_getD_0 (k : Nat) : (cascadingSplitDAG k).getD 0 .id = .genx := by
  rw [cascadingSplitDAG_getD k 0 (by omega)]; rfl
theorem cs_getD_1 (k : Nat) : (cascadingSplitDAG k).getD 1 .id = .genX := by
  rw [cascadingSplitDAG_getD k 1 (by omega)]; rfl
theorem cs_getD_2 (k : Nat) : (cascadingSplitDAG k).getD 2 .id = .lift 1 := by
  rw [cascadingSplitDAG_getD k 2 (by omega)]; rfl
theorem cs_getD_3 (k : Nat) : (cascadingSplitDAG k).getD 3 .id = .cat 0 2 := by
  rw [cascadingSplitDAG_getD k 3 (by omega)]; rfl
theorem cs_getD_4 (k : Nat) : (cascadingSplitDAG k).getD 4 .id = .lift 3 := by
  rw [cascadingSplitDAG_getD k 4 (by omega)]; rfl
theorem cs_getD_5 (k : Nat) : (cascadingSplitDAG k).getD 5 .id = .cat 0 0 := by
  rw [cascadingSplitDAG_getD k 5 (by omega)]; rfl

theorem cs_getD_xPow (k j : Nat) (hj : j < k) :
    (cascadingSplitDAG k).getD (xPowGate (j + 1)) .id = .cat (xPowGate j) (xPowGate j) := by
  rw [cascadingSplitDAG_getD k (xPowGate (j + 1)) (by simp [xPowGate]; omega)]
  unfold xPowGate cascadingSplitGate
  have h10 : 6 + 2 * j ≠ 0 := by omega
  have h11 : 6 + 2 * j ≠ 1 := by omega
  have h12 : 6 + 2 * j ≠ 2 := by omega
  have h13 : 6 + 2 * j ≠ 3 := by omega
  have h14 : 6 + 2 * j ≠ 4 := by omega
  have h15 : 6 + 2 * j ≠ 5 := by omega
  have h2 : 6 + 2 * j < 6 + 2 * k := by omega
  have h3 : (6 + 2 * j - 6) % 2 = 0 := by omega
  have h4 : (6 + 2 * j - 6) / 2 = j := by omega
  simp only [h10, h11, h12, h13, h14, h15, h2, h3, h4, ite_false, ite_true]; rfl

theorem cs_getD_XPow (k j : Nat) (hj : j < k) :
    (cascadingSplitDAG k).getD (XPowGate (j + 1)) .id = .cat (XPowGate j) (XPowGate j) := by
  rw [cascadingSplitDAG_getD k (XPowGate (j + 1)) (by simp [XPowGate]; omega)]
  unfold XPowGate cascadingSplitGate
  have h10 : 7 + 2 * j ≠ 0 := by omega
  have h11 : 7 + 2 * j ≠ 1 := by omega
  have h12 : 7 + 2 * j ≠ 2 := by omega
  have h13 : 7 + 2 * j ≠ 3 := by omega
  have h14 : 7 + 2 * j ≠ 4 := by omega
  have h15 : 7 + 2 * j ≠ 5 := by omega
  have h2 : 7 + 2 * j < 6 + 2 * k := by omega
  have h3 : (7 + 2 * j - 6) % 2 ≠ 0 := by omega
  have h4 : (7 + 2 * j - 6) / 2 = j := by omega
  simp only [h10, h11, h12, h13, h14, h15, h2, h3, h4, ite_false, ite_true]; rfl

theorem cs_getD_combT1 (k j : Nat) (hj : j < k) :
    (cascadingSplitDAG k).getD (6 + 2 * k + 3 * j) .id = .cat (XPowGate (j + 1)) (combGate k j) := by
  rw [cascadingSplitDAG_getD k (6 + 2 * k + 3 * j) (by omega)]
  unfold cascadingSplitGate
  have h10 : 6 + 2 * k + 3 * j ≠ 0 := by omega
  have h11 : 6 + 2 * k + 3 * j ≠ 1 := by omega
  have h12 : 6 + 2 * k + 3 * j ≠ 2 := by omega
  have h13 : 6 + 2 * k + 3 * j ≠ 3 := by omega
  have h14 : 6 + 2 * k + 3 * j ≠ 4 := by omega
  have h15 : 6 + 2 * k + 3 * j ≠ 5 := by omega
  have h16 : ¬ (6 + 2 * k + 3 * j < 6 + 2 * k) := by omega
  have h2 : 6 + 2 * k + 3 * j < 6 + 5 * k := by omega
  have h3 : (6 + 2 * k + 3 * j - (6 + 2 * k)) % 3 = 0 := by omega
  have h4 : (6 + 2 * k + 3 * j - (6 + 2 * k)) / 3 = j := by omega
  simp only [h10, h11, h12, h13, h14, h15, h16, h2, h3, h4, ite_false, ite_true]

theorem cs_getD_combSh (k j : Nat) (hj : j < k) :
    (cascadingSplitDAG k).getD (6 + 2 * k + 3 * j + 1) .id = .cat (6 + 2 * k + 3 * j) (xPowGate (j + 1)) := by
  rw [cascadingSplitDAG_getD k (6 + 2 * k + 3 * j + 1) (by omega)]
  unfold cascadingSplitGate
  have h10 : 6 + 2 * k + 3 * j + 1 ≠ 0 := by omega
  have h11 : 6 + 2 * k + 3 * j + 1 ≠ 1 := by omega
  have h12 : 6 + 2 * k + 3 * j + 1 ≠ 2 := by omega
  have h13 : 6 + 2 * k + 3 * j + 1 ≠ 3 := by omega
  have h14 : 6 + 2 * k + 3 * j + 1 ≠ 4 := by omega
  have h15 : 6 + 2 * k + 3 * j + 1 ≠ 5 := by omega
  have h16 : ¬ (6 + 2 * k + 3 * j + 1 < 6 + 2 * k) := by omega
  have h2 : 6 + 2 * k + 3 * j + 1 < 6 + 5 * k := by omega
  have h3b : (6 + 2 * k + 3 * j + 1 - (6 + 2 * k)) % 3 = 1 := by omega
  have hne10 : (1 : Nat) ≠ 0 := by omega
  have h4 : (6 + 2 * k + 3 * j + 1 - (6 + 2 * k)) / 3 = j := by omega
  simp only [h10, h11, h12, h13, h14, h15, h16, h2, h3b, hne10, h4, ite_false, ite_true]

theorem cs_getD_combSucc (k j : Nat) (hj : j < k) :
    (cascadingSplitDAG k).getD (combGate k (j + 1)) .id = .cat (combGate k j) (6 + 2 * k + 3 * j + 1) := by
  rw [cascadingSplitDAG_getD k (combGate k (j + 1)) (by simp [combGate]; omega)]
  unfold combGate cascadingSplitGate
  have h10 : 6 + 2 * k + 3 * j + 2 ≠ 0 := by omega
  have h11 : 6 + 2 * k + 3 * j + 2 ≠ 1 := by omega
  have h12 : 6 + 2 * k + 3 * j + 2 ≠ 2 := by omega
  have h13 : 6 + 2 * k + 3 * j + 2 ≠ 3 := by omega
  have h14 : 6 + 2 * k + 3 * j + 2 ≠ 4 := by omega
  have h15 : 6 + 2 * k + 3 * j + 2 ≠ 5 := by omega
  have h16 : ¬ (6 + 2 * k + 3 * j + 2 < 6 + 2 * k) := by omega
  have h2 : 6 + 2 * k + 3 * j + 2 < 6 + 5 * k := by omega
  have h3 : (6 + 2 * k + 3 * j + 2 - (6 + 2 * k)) % 3 ≠ 0 := by omega
  have h3b : (6 + 2 * k + 3 * j + 2 - (6 + 2 * k)) % 3 ≠ 1 := by omega
  have h4 : (6 + 2 * k + 3 * j + 2 - (6 + 2 * k)) / 3 = j := by omega
  simp only [h10, h11, h12, h13, h14, h15, h16, h2, h3, h3b, h4, ite_false, ite_true]; rfl

theorem cs_getD_step (k : Nat) :
    (cascadingSplitDAG k).getD (stepGate k) .id = .cat (combGate k k) 5 := by
  rw [cascadingSplitDAG_getD k (stepGate k) (by simp [stepGate]; omega)]
  unfold stepGate cascadingSplitGate
  have h10 : 6 + 5 * k ≠ 0 := by omega
  have h11 : 6 + 5 * k ≠ 1 := by omega
  have h12 : 6 + 5 * k ≠ 2 := by omega
  have h13 : 6 + 5 * k ≠ 3 := by omega
  have h14 : 6 + 5 * k ≠ 4 := by omega
  have h15 : 6 + 5 * k ≠ 5 := by omega
  have h16 : ¬ (6 + 5 * k < 6 + 2 * k) := by omega
  have h17 : ¬ (6 + 5 * k < 6 + 5 * k) := by omega
  simp only [h10, h11, h12, h13, h14, h15, h16, h17, ite_false, ite_true]

theorem cs_getD_iterSucc (k j : Nat) (hj : j < k) :
    (cascadingSplitDAG k).getD (iterGate k (j + 1)) .id = .cat (iterGate k j) (iterGate k j) := by
  rw [cascadingSplitDAG_getD k (iterGate k (j + 1)) (by simp [iterGate, stepGate]; omega)]
  unfold iterGate stepGate cascadingSplitGate
  have h10 : 6 + 5 * k + j + 1 ≠ 0 := by omega
  have h11 : 6 + 5 * k + j + 1 ≠ 1 := by omega
  have h12 : 6 + 5 * k + j + 1 ≠ 2 := by omega
  have h13 : 6 + 5 * k + j + 1 ≠ 3 := by omega
  have h14 : 6 + 5 * k + j + 1 ≠ 4 := by omega
  have h15 : 6 + 5 * k + j + 1 ≠ 5 := by omega
  have h16 : ¬ (6 + 5 * k + j + 1 < 6 + 2 * k) := by omega
  have h17 : ¬ (6 + 5 * k + j + 1 < 6 + 5 * k) := by omega
  have h18 : 6 + 5 * k + j + 1 ≠ 6 + 5 * k := by omega
  have hsub : 6 + 5 * k + j + 1 - (6 + 5 * k + 1) = j := by omega
  simp only [h10, h11, h12, h13, h14, h15, h16, h17, h18, hsub, ite_false]; rfl

-- Exact `evalDAG` unfolding helper for `.cat` gates
theorem evalDAG_cat {dag : List DAGGate} (hwf : DAGWF dag) {v u w : Nat}
    (hv : v < dag.length) (hg : dag.getD v .id = .cat u w) :
    evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
  have hgate := hwf v hv; rw [hg] at hgate
  change evalDAGAux dag (v + 1) v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag w)
  unfold evalDAGAux; rw [hg]; dsimp only
  rw [evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate.1 hv) hgate.1,
      evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate.2 hv) hgate.2]

theorem evalDAG_lift {dag : List DAGGate} (hwf : DAGWF dag) {v u : Nat}
    (hv : v < dag.length) (hg : dag.getD v .id = .lift u) :
    evalDAG dag v = DyadHomeo.lift (evalDAG dag u) := by
  have hgate := hwf v hv; rw [hg] at hgate
  change evalDAGAux dag (v + 1) v = DyadHomeo.lift (evalDAG dag u)
  unfold evalDAGAux; rw [hg]; dsimp only
  rw [evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hgate hv) hgate]

-- Exact semantics of `uStep`, `genx^n`, `genX^n`, `Comb_j`, `Step_k`, `Iter_j`
def uStep : DyadHomeo := DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genX)

theorem uStep_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (uStep.fwd x) :=
  lift_pos (fun _ hz => genX_pos hz) (genx_pos hx)

theorem uStep_of_gt_two {x : Dyad} (hx : Dyad.Lt Dyad.two x) : Dyad.Eqv (uStep.fwd x) x := by
  unfold uStep DyadHomeo.comp; dsimp only
  have hx1 : Dyad.Lt Dyad.one x := Dyad.lt_trans (by unfold Dyad.Lt Dyad.one Dyad.two; decide) hx
  have hgx := DyadHomeo.genx_of_gt_one hx1
  have hgt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by
    unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.one Dyad.addOne; dsimp only at hx1 ⊢
    have := Dyad.pow2_pos_int x.exp; omega
  have hl := DyadHomeo.lift_of_gt_one DyadHomeo.genX hgt1
  have hsub := Dyad.subOne_addOne x
  have hX := DyadHomeo.genX_of_gt_two hx
  have hcomb : Dyad.Eqv ((DyadHomeo.lift DyadHomeo.genX).fwd (Dyad.addOne x)) x :=
    Dyad.eqv_trans hl
      (Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genX.congr hsub) hX)) (Dyad.addOne_subOne x))
  exact Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr hgx) hcomb

theorem uStep_of_le_half {x : Dyad} (hx : Dyad.Le x Dyad.halfOne) :
    Dyad.Eqv (uStep.fwd x) (Dyad.dbl x) := by
  unfold uStep DyadHomeo.comp; dsimp only
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hx (by unfold Dyad.Le Dyad.halfOne Dyad.one; decide)
  have hgx := DyadHomeo.genx_of_le_one hx1
  have hdbl1 : Dyad.Le (Dyad.dbl x) Dyad.one := by
    unfold Dyad.Le Dyad.halfOne at hx; unfold Dyad.Le Dyad.dbl Dyad.one; dsimp only at hx ⊢; omega
  exact Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr hgx) (DyadHomeo.lift_of_le_one _ hdbl1)

theorem uStep_of_gt_one_le_two {x : Dyad} (h1 : Dyad.Lt Dyad.one x) (h2 : Dyad.Le x Dyad.two) :
    Dyad.Eqv (uStep.fwd x) (Dyad.addOne (Dyad.half x)) := by
  unfold uStep DyadHomeo.comp; dsimp only
  have hgx := DyadHomeo.genx_of_gt_one h1
  have hgt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by
    unfold Dyad.Lt Dyad.one at h1; unfold Dyad.Lt Dyad.one Dyad.addOne; dsimp only at h1 ⊢
    have := Dyad.pow2_pos_int x.exp; omega
  have hl := DyadHomeo.lift_of_gt_one DyadHomeo.genX hgt1
  have hsub := Dyad.subOne_addOne x
  have hX := DyadHomeo.genX_of_le_two h2
  exact Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr hgx)
    (Dyad.eqv_trans hl (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genX.congr hsub) hX)))

theorem uStep_two : Dyad.Eqv (uStep.fwd Dyad.two) Dyad.two := by
  have h := uStep_of_gt_one_le_two (by unfold Dyad.Lt Dyad.one Dyad.two; decide) (Dyad.le_refl Dyad.two)
  exact Dyad.eqv_trans h (by unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.two; decide)

theorem uStep_sub_pow2Inv (e : Nat) :
    Dyad.Eqv (uStep.fwd (Dyad.sub Dyad.two (Dyad.pow2Inv (e + 1))))
             (Dyad.sub Dyad.two (Dyad.pow2Inv (e + 2))) := by
  have h1 : Dyad.Lt Dyad.one (Dyad.sub Dyad.two (Dyad.pow2Inv (e + 1))) := by
    unfold Dyad.Lt Dyad.one Dyad.sub Dyad.two Dyad.pow2Inv; dsimp only
    rw [Int.pow_succ]; have := Dyad.pow2_pos_int e; simp; omega
  have h2 : Dyad.Le (Dyad.sub Dyad.two (Dyad.pow2Inv (e + 1))) Dyad.two := by
    unfold Dyad.Le Dyad.sub Dyad.two Dyad.pow2Inv; dsimp only; simp; omega
  have hu := uStep_of_gt_one_le_two h1 h2
  refine Dyad.eqv_trans hu ?_
  unfold Dyad.Eqv Dyad.addOne Dyad.half Dyad.sub Dyad.two Dyad.pow2Inv; dsimp only
  simp only [Nat.zero_add, Int.pow_zero, Int.mul_one]
  rw [Int.pow_succ 2 (e + 1)]
  congr 1; omega

theorem uStep_le_two {x : Dyad} (hx : Dyad.Le x Dyad.two) : Dyad.Le (uStep.fwd x) Dyad.two := by
  cases h1 : Dyad.leb x Dyad.one with
  | false =>
    have hgt := Dyad.leb_false_iff.mp h1
    have hu := uStep_of_gt_one_le_two hgt hx
    refine (Dyad.le_congr (Dyad.eqv_symm hu) (Dyad.eqv_refl Dyad.two)).mp ?_
    unfold Dyad.Le Dyad.two at hx; unfold Dyad.Le Dyad.addOne Dyad.half Dyad.two; dsimp only at hx ⊢
    rw [Int.pow_succ]; omega
  | true =>
    have hle1 := Dyad.leb_true_iff.mp h1
    cases hh : Dyad.leb x Dyad.halfOne with
    | true =>
      have hu := uStep_of_le_half (Dyad.leb_true_iff.mp hh)
      refine (Dyad.le_congr (Dyad.eqv_symm hu) (Dyad.eqv_refl Dyad.two)).mp ?_
      unfold Dyad.Le Dyad.one at hle1; unfold Dyad.Le Dyad.dbl Dyad.two; dsimp only at hle1 ⊢; omega
    | false =>
      have hgt := Dyad.leb_false_iff.mp hh
      unfold uStep DyadHomeo.comp; dsimp only
      have hgx := DyadHomeo.genx_of_le_one hle1
      have hdbl_gt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := by
        unfold Dyad.Lt Dyad.halfOne at hgt; unfold Dyad.Lt Dyad.one Dyad.dbl; dsimp only at hgt ⊢; omega
      have hdbl_le2 : Dyad.Le (Dyad.dbl x) Dyad.two := by
        unfold Dyad.Le Dyad.one at hle1; unfold Dyad.Le Dyad.dbl Dyad.two; dsimp only at hle1 ⊢; omega
      have hsub_le2 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.two := by
        unfold Dyad.Le Dyad.dbl Dyad.two at hdbl_le2
        unfold Dyad.Le Dyad.subOne Dyad.dbl Dyad.two; dsimp only at hdbl_le2 ⊢
        have := Dyad.pow2_pos_int x.exp; omega
      have hl := DyadHomeo.lift_of_gt_one DyadHomeo.genX hdbl_gt1
      have hX := DyadHomeo.genX_of_le_two hsub_le2
      have hu := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr hgx)
        (Dyad.eqv_trans hl (Dyad.addOne_congr hX))
      refine (Dyad.le_congr (Dyad.eqv_symm hu) (Dyad.eqv_refl Dyad.two)).mp ?_
      unfold Dyad.Le Dyad.one at hle1
      unfold Dyad.Le Dyad.addOne Dyad.half Dyad.subOne Dyad.dbl Dyad.two; dsimp only at hle1 ⊢
      have := Dyad.pow2_pos_int x.exp; rw [Int.pow_succ]; omega

theorem iter_genx_genX_id (n : Nat) (x : Dyad) :
    Dyad.Eqv ((DyadHomeo.iter DyadHomeo.genx n).fwd ((DyadHomeo.iter DyadHomeo.genX n).fwd x)) x := by
  induction n generalizing x with
  | zero => exact Dyad.eqv_refl x
  | succ m ih =>
    have hX : Dyad.Eqv ((DyadHomeo.iter DyadHomeo.genX (m + 1)).fwd x)
                       ((DyadHomeo.iter DyadHomeo.genX m).fwd (DyadHomeo.genX.fwd x)) := by
      have h := DyadHomeo.iter_comp_add DyadHomeo.genX 1 m x
      have hadd : 1 + m = m + 1 := by omega
      rw [hadd] at h; exact Dyad.eqv_symm h
    have h1 := (DyadHomeo.iter DyadHomeo.genx (m + 1)).congr hX
    have h2 : Dyad.Eqv ((DyadHomeo.iter DyadHomeo.genx (m + 1)).fwd
                         ((DyadHomeo.iter DyadHomeo.genX m).fwd (DyadHomeo.genX.fwd x)))
                       (DyadHomeo.genx.fwd (DyadHomeo.genX.fwd x)) :=
      DyadHomeo.genx.congr (ih (DyadHomeo.genX.fwd x))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (DyadHomeo.genx_genX_id x))

theorem iter_genx_of_gt_one (n : Nat) :
    ∀ {x : Dyad}, Dyad.Lt Dyad.one x →
      Dyad.Eqv ((DyadHomeo.iter DyadHomeo.genx n).fwd x) (Dyad.add x (Dyad.ofNat n)) := by
  induction n with
  | zero => intro x _; exact Dyad.eqv_symm (Dyad.add_zero x)
  | succ m ih =>
    intro x hx
    have h1 := ih hx
    have hgt : Dyad.Lt Dyad.one (Dyad.add x (Dyad.ofNat m)) := by
      have hle : Dyad.Le x (Dyad.add x (Dyad.ofNat m)) := by
        unfold Dyad.Le Dyad.add Dyad.ofNat; dsimp only; simp
        have := Dyad.pow2_pos_int x.exp
        have hm : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
        have hmul := Int.mul_nonneg hm (Int.le_of_lt this)
        have hmul2 := Int.mul_nonneg hmul (Int.le_of_lt this)
        rw [Int.add_mul]; omega
      exact Dyad.lt_of_lt_of_le hx hle
    have h2 := Dyad.eqv_trans (DyadHomeo.genx.congr h1) (DyadHomeo.genx_of_gt_one hgt)
    have h3 : Dyad.Eqv (Dyad.addOne (Dyad.add x (Dyad.ofNat m))) (Dyad.add x (Dyad.ofNat (m + 1))) :=
      Dyad.eqv_trans (Dyad.addOne_eqv_add_one _)
        (Dyad.eqv_trans (Dyad.add_assoc x (Dyad.ofNat m) Dyad.one)
          (Dyad.add_congr (Dyad.eqv_refl x) (Dyad.ofNat_add m 1)))
    exact Dyad.eqv_trans h2 h3

theorem iter_genX_of_gt (n : Nat) :
    ∀ {x : Dyad}, Dyad.Lt (Dyad.ofNat (n + 1)) x →
      Dyad.Eqv ((DyadHomeo.iter DyadHomeo.genX n).fwd x) (Dyad.sub x (Dyad.ofNat n)) := by
  induction n with
  | zero => intro x _; exact Dyad.eqv_symm (Dyad.sub_zero x)
  | succ m ih =>
    intro x hx
    have hgt_m : Dyad.Lt (Dyad.ofNat (m + 1)) x :=
      Dyad.lt_trans (Dyad.ofNat_lt_iff.mpr (by omega)) hx
    have h1 := ih hgt_m
    have hgt2 : Dyad.Lt Dyad.two (Dyad.sub x (Dyad.ofNat m)) := by
      rw [Dyad.lt_sub_iff_add_lt]
      have hsum : Dyad.Eqv (Dyad.add Dyad.two (Dyad.ofNat m)) (Dyad.ofNat (m + 2)) := by
        have := Dyad.ofNat_add 2 m
        have hcomm : 2 + m = m + 2 := by omega
        rw [hcomm] at this; exact this
      exact (Dyad.lt_congr (Dyad.eqv_symm hsum) (Dyad.eqv_refl x)).mp hx
    have h2 := Dyad.eqv_trans (DyadHomeo.genX.congr h1) (DyadHomeo.genX_of_gt_two hgt2)
    have h3 : Dyad.Eqv (Dyad.subOne (Dyad.sub x (Dyad.ofNat m))) (Dyad.sub x (Dyad.ofNat (m + 1))) := by
      have hsub1 := Dyad.subOne_eqv_sub_one (Dyad.sub x (Dyad.ofNat m))
      have heqv : Dyad.Eqv (Dyad.sub (Dyad.sub x (Dyad.ofNat m)) Dyad.one) (Dyad.sub x (Dyad.ofNat (m + 1))) := by
        apply Dyad.sub_eqv_of_add_eqv
        have hsum : Dyad.Eqv (Dyad.add (Dyad.sub x (Dyad.ofNat (m + 1))) (Dyad.ofNat (m + 1))) x :=
          Dyad.add_sub_cancel x (Dyad.ofNat (m + 1))
        have hsplit : Dyad.Eqv (Dyad.ofNat (m + 1)) (Dyad.add Dyad.one (Dyad.ofNat m)) := by
          have := Dyad.ofNat_add 1 m; have hc : 1 + m = m + 1 := by omega
          rw [hc] at this; exact Dyad.eqv_symm this
        have hback : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub x (Dyad.ofNat (m + 1))) Dyad.one) (Dyad.ofNat m)) x :=
          Dyad.eqv_trans (Dyad.add_assoc _ _ _)
            (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsplit)) hsum)
        exact Dyad.sub_eqv_of_add_eqv (Dyad.eqv_symm hback)
      exact Dyad.eqv_trans hsub1 heqv
    exact Dyad.eqv_trans h2 h3

theorem iter_genX_le_one_of_le (n : Nat) :
    ∀ {x : Dyad}, Dyad.Le x (Dyad.ofNat (n + 1)) →
      Dyad.Le ((DyadHomeo.iter DyadHomeo.genX n).fwd x) Dyad.one := by
  induction n with
  | zero => intro x hx; exact hx
  | succ m ih =>
    intro x hx
    have hsplit : Dyad.Eqv ((DyadHomeo.iter DyadHomeo.genX (m + 1)).fwd x)
                           ((DyadHomeo.iter DyadHomeo.genX m).fwd (DyadHomeo.genX.fwd x)) := by
      have h := DyadHomeo.iter_comp_add DyadHomeo.genX 1 m x
      have hadd : 1 + m = m + 1 := by omega
      rw [hadd] at h; exact Dyad.eqv_symm h
    refine (Dyad.le_congr (Dyad.eqv_symm hsplit) (Dyad.eqv_refl Dyad.one)).mp ?_
    apply ih
    cases h2 : Dyad.leb x Dyad.two with
    | true =>
      have hx2 := Dyad.leb_true_iff.mp h2
      have hX := DyadHomeo.genX_of_le_two hx2
      have hhalf : Dyad.Le (Dyad.half x) Dyad.one := by
        unfold Dyad.Le Dyad.two at hx2; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at hx2 ⊢
        rw [Int.pow_succ]; omega
      exact (Dyad.le_congr (Dyad.eqv_symm hX) (Dyad.eqv_refl _)).mp
        (Dyad.le_trans hhalf ((Dyad.ofNat_le_iff (a := 1) (b := m + 1)).mpr (by omega)))
    | false =>
      have hx2 := Dyad.leb_false_iff.mp h2
      have hX := DyadHomeo.genX_of_gt_two hx2
      refine (Dyad.le_congr (Dyad.eqv_symm hX) (Dyad.eqv_refl _)).mp ?_
      have h1 := Dyad.subOne_eqv_sub_one x
      refine (Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp ?_
      have hle : Dyad.Le x (Dyad.add (Dyad.ofNat (m + 1)) Dyad.one) :=
        (Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm (Dyad.ofNat_add (m + 1) 1))).mp hx
      have := (Dyad.add_le_iff_le_sub (a := Dyad.add (Dyad.ofNat (m + 1)) Dyad.one) (b := Dyad.sub x Dyad.one) (c := Dyad.one))
      have hadd : Dyad.Le (Dyad.add (Dyad.sub x Dyad.one) Dyad.one) (Dyad.add (Dyad.ofNat (m + 1)) Dyad.one) :=
        (Dyad.le_congr (Dyad.eqv_symm (Dyad.add_sub_cancel x Dyad.one)) (Dyad.eqv_refl _)).mp hle
      have hfin := this.mp hadd
      exact (Dyad.le_congr (Dyad.eqv_refl _) (Dyad.sub_add_cancel (Dyad.ofNat (m + 1)) Dyad.one)).mp hfin

-- Exact `evalDAG` characterizations of `cascadingSplitDAG k` gates
theorem evalDAG_cs_0 (k : Nat) : evalDAG (cascadingSplitDAG k) 0 = DyadHomeo.genx := by
  unfold evalDAG evalDAGAux; rw [cs_getD_0]
theorem evalDAG_cs_1 (k : Nat) : evalDAG (cascadingSplitDAG k) 1 = DyadHomeo.genX := by
  unfold evalDAG evalDAGAux; rw [cs_getD_1]
theorem evalDAG_cs_2 (k : Nat) : evalDAG (cascadingSplitDAG k) 2 = DyadHomeo.lift DyadHomeo.genX := by
  rw [evalDAG_lift (cascadingSplitDAG_wf k) (by rw [cascadingSplitDAG_length]; omega) (cs_getD_2 k), evalDAG_cs_1]
theorem evalDAG_cs_3 (k : Nat) : evalDAG (cascadingSplitDAG k) 3 = uStep := by
  rw [evalDAG_cat (cascadingSplitDAG_wf k) (by rw [cascadingSplitDAG_length]; omega) (cs_getD_3 k),
      evalDAG_cs_0, evalDAG_cs_2]; rfl
theorem evalDAG_cs_4 (k : Nat) : evalDAG (cascadingSplitDAG k) 4 = DyadHomeo.lift uStep := by
  rw [evalDAG_lift (cascadingSplitDAG_wf k) (by rw [cascadingSplitDAG_length]; omega) (cs_getD_4 k), evalDAG_cs_3]
theorem evalDAG_cs_5 (k : Nat) :
    HomeoEqv (evalDAG (cascadingSplitDAG k) 5) (DyadHomeo.iter DyadHomeo.genx 2) := by
  rw [evalDAG_cat (cascadingSplitDAG_wf k) (by rw [cascadingSplitDAG_length]; omega) (cs_getD_5 k), evalDAG_cs_0]
  intro x; exact Dyad.eqv_refl _

theorem evalDAG_cs_xPow (k j : Nat) (hj : j ≤ k) :
    HomeoEqv (evalDAG (cascadingSplitDAG k) (xPowGate j)) (DyadHomeo.iter DyadHomeo.genx (2 ^ j)) := by
  induction j with
  | zero => dsimp only [xPowGate]; rw [evalDAG_cs_0]; intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    have hlt : xPowGate (m + 1) < (cascadingSplitDAG k).length := by
      rw [cascadingSplitDAG_length]; simp [xPowGate]; omega
    rw [evalDAG_cat (cascadingSplitDAG_wf k) hlt (cs_getD_xPow k m (by omega))]
    have hcomp := DyadHomeo.homeoEqv_comp (ih (by omega)) (ih (by omega))
    have hadd := DyadHomeo.iter_comp_add DyadHomeo.genx (2 ^ m) (2 ^ m)
    have hpow : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    rw [hpow] at hadd
    exact homeoEqv_trans hcomp hadd

theorem evalDAG_cs_XPow (k j : Nat) (hj : j ≤ k) :
    HomeoEqv (evalDAG (cascadingSplitDAG k) (XPowGate j)) (DyadHomeo.iter DyadHomeo.genX (2 ^ j)) := by
  induction j with
  | zero => dsimp only [XPowGate]; rw [evalDAG_cs_1]; intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    have hlt : XPowGate (m + 1) < (cascadingSplitDAG k).length := by
      rw [cascadingSplitDAG_length]; simp [XPowGate]; omega
    rw [evalDAG_cat (cascadingSplitDAG_wf k) hlt (cs_getD_XPow k m (by omega))]
    have hcomp := DyadHomeo.homeoEqv_comp (ih (by omega)) (ih (by omega))
    have hadd := DyadHomeo.iter_comp_add DyadHomeo.genX (2 ^ m) (2 ^ m)
    have hpow : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    rw [hpow] at hadd
    exact homeoEqv_trans hcomp hadd

theorem evalDAG_cs_iter (k j : Nat) (hj : j ≤ k) :
    HomeoEqv (evalDAG (cascadingSplitDAG k) (iterGate k j))
             (DyadHomeo.iter (evalDAG (cascadingSplitDAG k) (stepGate k)) (2 ^ j)) := by
  induction j with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    have hlt : iterGate k (m + 1) < (cascadingSplitDAG k).length := by
      rw [cascadingSplitDAG_length]; exact iterGate_lt_len k (m + 1) hj
    rw [evalDAG_cat (cascadingSplitDAG_wf k) hlt (cs_getD_iterSucc k m (by omega))]
    have hcomp := DyadHomeo.homeoEqv_comp (ih (by omega)) (ih (by omega))
    have hadd := DyadHomeo.iter_comp_add (evalDAG (cascadingSplitDAG k) (stepGate k)) (2 ^ m) (2 ^ m)
    have hpow : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    rw [hpow] at hadd
    exact homeoEqv_trans hcomp hadd

/-- Exact 4-part inductive characterization of `Comb_j = evalDAG (cascadingSplitDAG k) (combGate k j)`! -/
theorem evalDAG_cs_comb_spec (k j : Nat) (hj : j ≤ k) :
    let C := evalDAG (cascadingSplitDAG k) (combGate k j)
    (∀ x, Dyad.Le x Dyad.one → Dyad.Eqv (C.fwd x) x) ∧
    (∀ x, Dyad.Lt (Dyad.ofNat (2 ^ (j + 1) + 1)) x → Dyad.Eqv (C.fwd x) x) ∧
    (∀ x, Dyad.Lt Dyad.one x → Dyad.Lt Dyad.one (C.fwd x)) ∧
    (∀ m, m < 2 ^ j → ∀ t, Dyad.Lt Dyad.zero t → Dyad.Le t Dyad.two →
      Dyad.Eqv (C.fwd (Dyad.add (Dyad.ofNat (2 * m + 1)) t))
               (Dyad.add (Dyad.ofNat (2 * m + 1)) (uStep.fwd t))) := by
  induction j with
  | zero =>
    dsimp only [combGate]
    rw [evalDAG_cs_4]
    refine ⟨fun x hx => DyadHomeo.lift_of_le_one uStep hx, fun x hx => ?_, fun x hx => ?_, fun m hm t ht0 ht2 => ?_⟩
    · have h1 : Dyad.Lt Dyad.one x := Dyad.lt_trans ((Dyad.ofNat_lt_iff (a := 1) (b := 3)).mpr (by omega)) hx
      have hsub2 : Dyad.Lt Dyad.two (Dyad.subOne x) := by
        have h3 : Dyad.Lt (Dyad.ofNat 3) x := hx
        have hsub := Dyad.subOne_eqv_sub_one x
        refine (Dyad.lt_congr (Dyad.eqv_refl Dyad.two) (Dyad.eqv_symm hsub)).mp ?_
        rw [Dyad.lt_sub_iff_add_lt]
        exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.ofNat_add 2 1)) (Dyad.eqv_refl x)).mp h3
      exact Dyad.eqv_trans (DyadHomeo.lift_of_gt_one uStep h1)
        (Dyad.eqv_trans (Dyad.addOne_congr (uStep_of_gt_two hsub2)) (Dyad.addOne_subOne x))
    · have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
        simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx ⊢; omega
      have hu := uStep_pos hsub_pos
      have hl := DyadHomeo.lift_of_gt_one uStep hx
      refine (Dyad.lt_congr (Dyad.eqv_refl Dyad.one) (Dyad.eqv_symm hl)).mp ?_
      simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.addOne] at hu ⊢; omega
    · have hm0 : m = 0 := by omega
      subst hm0
      have hgt1 : Dyad.Lt Dyad.one (Dyad.add Dyad.one t) := by
        have := Dyad.add_lt_add_left Dyad.one ht0
        exact (Dyad.lt_congr (Dyad.add_zero Dyad.one) (Dyad.eqv_refl _)).mp this
      have hsub : Dyad.Eqv (Dyad.subOne (Dyad.add Dyad.one t)) t :=
        Dyad.eqv_trans (Dyad.subOne_eqv_sub_one _) (Dyad.sub_add_left_cancel Dyad.one t)
      exact Dyad.eqv_trans (DyadHomeo.lift_of_gt_one uStep hgt1)
        (Dyad.eqv_trans (Dyad.addOne_eqv_add_one _)
          (Dyad.eqv_trans (Dyad.add_comm _ Dyad.one)
            (Dyad.add_congr (Dyad.eqv_refl Dyad.one) (uStep.congr hsub))))
  | succ r ih =>
    rcases ih (by omega) with ⟨hfix1, hfixHi, hgt1, htooth⟩
    let C := evalDAG (cascadingSplitDAG k) (combGate k r)
    let M := 2 ^ (r + 1)
    let shGate := 6 + 2 * k + 3 * r + 1
    let t1Gate := 6 + 2 * k + 3 * r
    have hlt_c : combGate k (r + 1) < (cascadingSplitDAG k).length := by
      rw [cascadingSplitDAG_length]; simp [combGate]; omega
    have hlt_sh : shGate < (cascadingSplitDAG k).length := by
      rw [cascadingSplitDAG_length]; dsimp only [shGate]; omega
    have hlt_t1 : t1Gate < (cascadingSplitDAG k).length := by
      rw [cascadingSplitDAG_length]; dsimp only [t1Gate]; omega
    have hCsucc : evalDAG (cascadingSplitDAG k) (combGate k (r + 1)) =
        DyadHomeo.comp C (evalDAG (cascadingSplitDAG k) shGate) :=
      evalDAG_cat (cascadingSplitDAG_wf k) hlt_c (cs_getD_combSucc k r (by omega))
    have hsh_eq : HomeoEqv (evalDAG (cascadingSplitDAG k) shGate)
        (DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter DyadHomeo.genX M) C) (DyadHomeo.iter DyadHomeo.genx M)) := by
      rw [evalDAG_cat (cascadingSplitDAG_wf k) hlt_sh (cs_getD_combSh k r (by omega)),
          evalDAG_cat (cascadingSplitDAG_wf k) hlt_t1 (cs_getD_combT1 k r (by omega))]
      exact DyadHomeo.homeoEqv_comp
        (DyadHomeo.homeoEqv_comp (evalDAG_cs_XPow k (r + 1) hj) (homeoEqv_refl C))
        (evalDAG_cs_xPow k (r + 1) hj)
    -- Two key facts about `sh`: fixes `(0, M + 1]`, and shifts `C` by `+M` on `(M + 1, ∞)`!
    have hsh_le : ∀ y, Dyad.Le y (Dyad.ofNat (M + 1)) →
        Dyad.Eqv ((evalDAG (cascadingSplitDAG k) shGate).fwd y) y := fun y hy => by
      have h1 := hsh_eq y
      dsimp only [DyadHomeo.comp] at h1
      have hXy_le1 : Dyad.Le ((DyadHomeo.iter DyadHomeo.genX M).fwd y) Dyad.one :=
        iter_genX_le_one_of_le M hy
      have hCfix := hfix1 _ hXy_le1
      have hx_back := (DyadHomeo.iter DyadHomeo.genx M).congr hCfix
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans hx_back (iter_genx_genX_id M y))
    have hsh_gt : ∀ y, Dyad.Lt (Dyad.ofNat (M + 1)) y →
        Dyad.Eqv ((evalDAG (cascadingSplitDAG k) shGate).fwd y)
                 (Dyad.add (C.fwd (Dyad.sub y (Dyad.ofNat M))) (Dyad.ofNat M)) := fun y hy => by
      have h1 := hsh_eq y
      dsimp only [DyadHomeo.comp] at h1
      have hXy := iter_genX_of_gt M hy
      have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.sub y (Dyad.ofNat M)) := by
        rw [Dyad.lt_sub_iff_add_lt]
        have hsum : Dyad.Eqv (Dyad.add Dyad.one (Dyad.ofNat M)) (Dyad.ofNat (M + 1)) := by
          have := Dyad.ofNat_add 1 M
          have hc : 1 + M = M + 1 := by omega
          rw [hc] at this; exact this
        exact (Dyad.lt_congr (Dyad.eqv_symm hsum) (Dyad.eqv_refl y)).mp hy
      have hC_gt1 : Dyad.Lt Dyad.one (C.fwd (Dyad.sub y (Dyad.ofNat M))) := hgt1 _ hsub_gt1
      have hstep1 := (DyadHomeo.iter DyadHomeo.genx M).congr (C.congr hXy)
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans hstep1 (iter_genx_of_gt_one M hC_gt1))
    dsimp only
    rw [hCsucc]
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun m hm t ht0 ht2 => ?_⟩
    · -- `(0, 1]`-fixed
      have hCx := hfix1 x hx
      have hleM : Dyad.Le x (Dyad.ofNat (M + 1)) := Dyad.le_trans hx ((Dyad.ofNat_le_iff (a := 1) (b := M + 1)).mpr (Nat.le_add_left 1 M))
      exact Dyad.eqv_trans ((evalDAG (cascadingSplitDAG k) shGate).congr hCx) (hsh_le x hleM)
    · -- `(2^(r+2) + 1, ∞)`-fixed
      have hM2 : 2 ^ (r + 1 + 1) + 1 = M + M + 1 := by dsimp only [M]; rw [Nat.pow_succ]; omega
      rw [hM2] at hx
      have hgtM1 : Dyad.Lt (Dyad.ofNat (M + 1)) x := Dyad.lt_trans (Dyad.ofNat_lt_iff.mpr (by dsimp only [M]; have := Nat.one_le_two_pow (n := r + 1); omega)) hx
      have hCx := hfixHi x hgtM1
      have hsub_gt : Dyad.Lt (Dyad.ofNat (M + 1)) (Dyad.sub x (Dyad.ofNat M)) := by
        rw [Dyad.lt_sub_iff_add_lt]
        have hsum : Dyad.Eqv (Dyad.add (Dyad.ofNat (M + 1)) (Dyad.ofNat M)) (Dyad.ofNat (M + M + 1)) := by
          have := Dyad.ofNat_add (M + 1) M
          have hc : M + 1 + M = M + M + 1 := by omega
          rw [hc] at this; exact this
        exact (Dyad.lt_congr (Dyad.eqv_symm hsum) (Dyad.eqv_refl x)).mp hx
      have hCsub := hfixHi _ hsub_gt
      exact Dyad.eqv_trans ((evalDAG (cascadingSplitDAG k) shGate).congr hCx)
        (Dyad.eqv_trans (hsh_gt x hgtM1)
          (Dyad.eqv_trans (Dyad.add_congr hCsub (Dyad.eqv_refl _)) (Dyad.add_sub_cancel x (Dyad.ofNat M))))
    · -- `(1, ∞)`-preserving
      have hCy : Dyad.Lt Dyad.one (C.fwd x) := hgt1 x hx
      cases hle : Dyad.leb (C.fwd x) (Dyad.ofNat (M + 1)) with
      | true =>
        have hsh := hsh_le (C.fwd x) (Dyad.leb_true_iff.mp hle)
        exact (Dyad.lt_congr (Dyad.eqv_refl Dyad.one) (Dyad.eqv_symm hsh)).mp hCy
      | false =>
        have hgtM := Dyad.leb_false_iff.mp hle
        have hsh := hsh_gt (C.fwd x) hgtM
        have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.sub (C.fwd x) (Dyad.ofNat M)) := by
          rw [Dyad.lt_sub_iff_add_lt]
          have hsum : Dyad.Eqv (Dyad.add Dyad.one (Dyad.ofNat M)) (Dyad.ofNat (M + 1)) := by
            have := Dyad.ofNat_add 1 M
            have hc : 1 + M = M + 1 := by omega
            rw [hc] at this; exact this
          exact (Dyad.lt_congr (Dyad.eqv_symm hsum) (Dyad.eqv_refl _)).mp hgtM
        have hC2 := hgt1 _ hsub_gt1
        have hle_add : Dyad.Le (C.fwd (Dyad.sub (C.fwd x) (Dyad.ofNat M)))
                               (Dyad.add (C.fwd (Dyad.sub (C.fwd x) (Dyad.ofNat M))) (Dyad.ofNat M)) := by
          have := Dyad.add_le_add_left (C.fwd (Dyad.sub (C.fwd x) (Dyad.ofNat M))) (Dyad.ofNat_le_iff.mpr (Nat.zero_le M))
          exact (Dyad.le_congr (Dyad.add_zero _) (Dyad.eqv_refl _)).mp this
        exact (Dyad.lt_congr (Dyad.eqv_refl Dyad.one) (Dyad.eqv_symm hsh)).mp (Dyad.lt_of_lt_of_le hC2 hle_add)
    · -- Tooth action on `(2m + 1, 2m + 3]` for `m < 2^(r + 1)`
      by_cases hmlt : m < 2 ^ r
      · -- Lower half `m < 2^r`: `C` applies `uStep`, `sh` fixes it!
        have hCt := htooth m hmlt t ht0 ht2
        have hu2 : Dyad.Le (uStep.fwd t) Dyad.two := uStep_le_two ht2
        have hleM : Dyad.Le (Dyad.add (Dyad.ofNat (2 * m + 1)) (uStep.fwd t)) (Dyad.ofNat (M + 1)) := by
          have h1 := Dyad.add_le_add_left (Dyad.ofNat (2 * m + 1)) hu2
          have h2 : Dyad.Eqv (Dyad.add (Dyad.ofNat (2 * m + 1)) Dyad.two) (Dyad.ofNat (2 * m + 3)) :=
            Dyad.ofNat_add (2 * m + 1) 2
          have h3 : Dyad.Le (Dyad.ofNat (2 * m + 3)) (Dyad.ofNat (M + 1)) := by
            apply Dyad.ofNat_le_iff.mpr; dsimp only [M]; rw [Nat.pow_succ]; omega
          exact Dyad.le_trans h1 ((Dyad.le_congr h2 (Dyad.eqv_refl _)).mpr h3)
        exact Dyad.eqv_trans ((evalDAG (cascadingSplitDAG k) shGate).congr hCt) (hsh_le _ hleM)
      · -- Upper half `2^r ≤ m < 2^(r+1)`: `C` fixes it, `sh` applies shifted `uStep`!
        let m' := m - 2 ^ r
        have hm'_lt : m' < 2 ^ r := by dsimp only [m']; rw [Nat.pow_succ] at hm; omega
        have hm_eq : 2 * m + 1 = M + (2 * m' + 1) := by dsimp only [M, m']; rw [Nat.pow_succ]; omega
        have hgtM1 : Dyad.Lt (Dyad.ofNat (M + 1)) (Dyad.add (Dyad.ofNat (2 * m + 1)) t) := by
          have hle1 : Dyad.Le (Dyad.ofNat (M + 1)) (Dyad.ofNat (2 * m + 1)) :=
            Dyad.ofNat_le_iff.mpr (by omega)
          have hlt2 := Dyad.add_lt_add_left (Dyad.ofNat (2 * m + 1)) ht0
          exact Dyad.lt_of_le_of_lt hle1 ((Dyad.lt_congr (Dyad.add_zero _) (Dyad.eqv_refl _)).mp hlt2)
        have hCx := hfixHi _ hgtM1
        have hsub_eq : Dyad.Eqv (Dyad.sub (Dyad.add (Dyad.ofNat (2 * m + 1)) t) (Dyad.ofNat M))
                                (Dyad.add (Dyad.ofNat (2 * m' + 1)) t) := by
          have hsp : Dyad.Eqv (Dyad.ofNat (2 * m + 1)) (Dyad.add (Dyad.ofNat (2 * m' + 1)) (Dyad.ofNat M)) := by
            rw [hm_eq]; have hc : M + (2 * m' + 1) = (2 * m' + 1) + M := by omega
            rw [hc]; exact Dyad.eqv_symm (Dyad.ofNat_add (2 * m' + 1) M)
          have hre : Dyad.Eqv (Dyad.add (Dyad.ofNat (2 * m + 1)) t)
                              (Dyad.add (Dyad.add (Dyad.ofNat (2 * m' + 1)) t) (Dyad.ofNat M)) :=
            Dyad.eqv_trans (Dyad.add_congr hsp (Dyad.eqv_refl t))
              (Dyad.eqv_trans (Dyad.add_assoc _ _ _)
                (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _))
                  (Dyad.eqv_symm (Dyad.add_assoc _ _ _))))
          exact Dyad.sub_eqv_of_add_eqv hre
        have hCt := Dyad.eqv_trans (C.congr hsub_eq) (htooth m' hm'_lt t ht0 ht2)
        have hfinal : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.ofNat (2 * m' + 1)) (uStep.fwd t)) (Dyad.ofNat M))
                               (Dyad.add (Dyad.ofNat (2 * m + 1)) (uStep.fwd t)) := by
          have hsum : Dyad.Eqv (Dyad.add (Dyad.ofNat (2 * m' + 1)) (Dyad.ofNat M)) (Dyad.ofNat (2 * m + 1)) := by
            have := Dyad.ofNat_add (2 * m' + 1) M
            have hc : 2 * m' + 1 + M = 2 * m + 1 := by omega
            rw [hc] at this; exact this
          exact Dyad.eqv_trans (Dyad.add_assoc _ _ _)
            (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _))
              (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _))
                (Dyad.add_congr hsum (Dyad.eqv_refl _))))
        exact Dyad.eqv_trans ((evalDAG (cascadingSplitDAG k) shGate).congr hCx)
          (Dyad.eqv_trans (hsh_gt _ hgtM1) (Dyad.eqv_trans (Dyad.add_congr hCt (Dyad.eqv_refl _)) hfinal))

-- Orbit points `yPt m = 2m + 3 - 2^{-(m+1)}` (with `yPt 0 = 5/2`)
def yPt (m : Nat) : Dyad := ⟨(2 * (m : Int) + 3) * (2 ^ (m + 1) : Int) - 1, m + 1⟩

theorem yPt_eqv_sub (m : Nat) :
    Dyad.Eqv (yPt m) (Dyad.sub (Dyad.ofNat (2 * m + 3)) (Dyad.pow2Inv (m + 1))) := by
  unfold Dyad.Eqv yPt Dyad.sub Dyad.ofNat Dyad.pow2Inv; dsimp only; simp

theorem yPt_eqv_tooth (m : Nat) :
    Dyad.Eqv (yPt m) (Dyad.add (Dyad.ofNat (2 * m + 1)) (Dyad.sub Dyad.two (Dyad.pow2Inv (m + 1)))) := by
  have h1 := yPt_eqv_sub m
  have h2 : Dyad.Eqv (Dyad.ofNat (2 * m + 3)) (Dyad.add (Dyad.ofNat (2 * m + 1)) Dyad.two) :=
    Dyad.eqv_symm (Dyad.ofNat_add (2 * m + 1) 2)
  have h3 : Dyad.Eqv (Dyad.sub (Dyad.add (Dyad.ofNat (2 * m + 1)) Dyad.two) (Dyad.pow2Inv (m + 1)))
                     (Dyad.add (Dyad.ofNat (2 * m + 1)) (Dyad.sub Dyad.two (Dyad.pow2Inv (m + 1)))) := by
    apply Dyad.sub_eqv_of_add_eqv
    exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_assoc _ _ _)
      (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_sub_cancel _ _)))
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.sub_congr h2 (Dyad.eqv_refl _)) h3)

theorem yPt_pos (m : Nat) : Dyad.Lt Dyad.zero (yPt m) := by
  unfold Dyad.Lt Dyad.zero yPt; dsimp only; simp
  have hpos := Dyad.pow2_pos_int (m + 1)
  have hge : (3 : Int) ≤ 2 * (m : Int) + 3 := by omega
  have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hpos)
  omega

theorem yPt_lt_knot (m : Nat) : Dyad.Lt (yPt m) (Dyad.ofNat (2 * m + 3)) := by
  unfold Dyad.Lt yPt Dyad.ofNat; dsimp only; simp; omega

theorem knot_add_pow2Inv_lt_yPt_succ (m e : Nat) (he : 1 ≤ e) :
    Dyad.Lt (Dyad.add (Dyad.ofNat (2 * m + 3)) (Dyad.pow2Inv e)) (yPt (m + 1)) := by
  have hle1 : Dyad.Le (Dyad.pow2Inv e) (Dyad.pow2Inv 1) := Dyad.pow2Inv_le_of_ge he
  have hle2 : Dyad.Le (Dyad.add (Dyad.ofNat (2 * m + 3)) (Dyad.pow2Inv e))
                      (Dyad.add (Dyad.ofNat (2 * m + 3)) (Dyad.pow2Inv 1)) :=
    Dyad.add_le_add_left _ hle1
  refine Dyad.lt_of_le_of_lt hle2 ?_
  unfold Dyad.Lt Dyad.add Dyad.ofNat Dyad.pow2Inv yPt; dsimp only
  simp only [Nat.zero_add, Int.pow_zero, Int.mul_one]
  have h2m : (2 ^ (m + 2) : Int) = 2 * (2 ^ (m + 1) : Int) := by rw [Int.pow_succ]; omega
  have hpos := Dyad.pow2_pos_int (m + 1)
  have h4 : (2 ^ 1 : Int) = 2 := rfl
  rw [h4]
  have h2m2 : (4 : Int) ≤ (2 ^ (m + 2) : Int) := by
    rw [h2m, Int.pow_succ]; have := Dyad.pow2_pos_int m; omega
  have hmul : ((2 * m + 3 : Nat) : Int) * 2 + 1 = 4 * (m : Int) + 7 := by omega
  have hrhs : (2 * ((m + 1 : Nat) : Int) + 3) = 2 * (m : Int) + 5 := by omega
  rw [hmul, hrhs, Int.sub_mul]
  have hdiff : ((2 * (m : Int) + 5) * (2 ^ (m + 2) : Int)) * 2 - (4 * (m : Int) + 7) * (2 ^ (m + 2) : Int) =
               3 * (2 ^ (m + 2) : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ (m + 2) : Int) 2, ← Int.mul_assoc, ← Int.sub_mul]; omega
  change (4 * (m : Int) + 7) * (2 ^ (m + 2) : Int) < ((2 * (m : Int) + 5) * (2 ^ (m + 2) : Int)) * 2 - 1 * 2
  omega

theorem yPt_strictMono {a b : Nat} (h : a < b) : Dyad.Lt (yPt a) (yPt b) := by
  have hstep : ∀ n : Nat, Dyad.Lt (yPt n) (yPt (n + 1)) := fun n => by
    have h1 := yPt_lt_knot n
    have h2 : Dyad.Lt (Dyad.ofNat (2 * n + 3)) (Dyad.add (Dyad.ofNat (2 * n + 3)) (Dyad.pow2Inv 1)) :=
      (Dyad.lt_congr (Dyad.add_zero _) (Dyad.eqv_refl _)).mp (Dyad.add_lt_add_left _ (Dyad.pow2Inv_pos 1))
    exact Dyad.lt_trans (Dyad.lt_trans h1 h2) (knot_add_pow2Inv_lt_yPt_succ n 1 (Nat.le_refl 1))
  have hsp : b = a + (b - a) := by omega
  have hge : 1 ≤ b - a := by omega
  rw [hsp]
  generalize hk : b - a = d at hge ⊢
  clear hk hsp h b
  induction d with
  | zero => exact False.elim (by omega)
  | succ r ih =>
    cases r with
    | zero => exact hstep a
    | succ r' => exact Dyad.lt_trans (ih (by omega)) (hstep (a + (r' + 1)))

theorem yPt_le_of_le {a b : Nat} (h : a ≤ b) : Dyad.Le (yPt a) (yPt b) := by
  by_cases heq : a = b
  · subst heq; exact Dyad.le_refl _
  · exact Dyad.le_of_lt (yPt_strictMono (by omega))

-- Exact `Comb_k` and `Step_k` actions on `yPt m`, `2m + 3`, and `2m + 1 + 2^{-e}`
theorem combK_yPt {k m : Nat} (hm : m < 2 ^ k) :
    Dyad.Eqv ((evalDAG (cascadingSplitDAG k) (combGate k k)).fwd (yPt m))
             (Dyad.sub (Dyad.ofNat (2 * m + 3)) (Dyad.pow2Inv (m + 2))) := by
  have hspec := (evalDAG_cs_comb_spec k k (Nat.le_refl k)).2.2.2 m hm
    (Dyad.sub Dyad.two (Dyad.pow2Inv (m + 1)))
    (by unfold Dyad.Lt Dyad.zero Dyad.sub Dyad.two Dyad.pow2Inv; dsimp only; simp; rw [Int.pow_succ]; have := Dyad.pow2_pos_int m; omega)
    (by unfold Dyad.Le Dyad.sub Dyad.two Dyad.pow2Inv; dsimp only; simp; omega)
  have h1 := Dyad.eqv_trans ((evalDAG (cascadingSplitDAG k) (combGate k k)).congr (yPt_eqv_tooth m)) hspec
  have h2 := Dyad.add_congr (Dyad.eqv_refl (Dyad.ofNat (2 * m + 1))) (uStep_sub_pow2Inv m)
  have h3 : Dyad.Eqv (Dyad.add (Dyad.ofNat (2 * m + 1)) (Dyad.sub Dyad.two (Dyad.pow2Inv (m + 2))))
                     (Dyad.sub (Dyad.ofNat (2 * m + 3)) (Dyad.pow2Inv (m + 2))) := by
    have hsum : Dyad.Eqv (Dyad.add (Dyad.ofNat (2 * m + 1)) Dyad.two) (Dyad.ofNat (2 * m + 3)) :=
      Dyad.ofNat_add (2 * m + 1) 2
    apply Dyad.eqv_symm; apply Dyad.sub_eqv_of_add_eqv
    exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_assoc _ _ _)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_sub_cancel _ _)) hsum))
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 h3)

theorem combK_knot {k m : Nat} (hm : m < 2 ^ k) :
    Dyad.Eqv ((evalDAG (cascadingSplitDAG k) (combGate k k)).fwd (Dyad.ofNat (2 * m + 3)))
             (Dyad.ofNat (2 * m + 3)) := by
  have hsum : Dyad.Eqv (Dyad.ofNat (2 * m + 3)) (Dyad.add (Dyad.ofNat (2 * m + 1)) Dyad.two) :=
    Dyad.eqv_symm (Dyad.ofNat_add (2 * m + 1) 2)
  have hspec := (evalDAG_cs_comb_spec k k (Nat.le_refl k)).2.2.2 m hm Dyad.two
    (by unfold Dyad.Lt Dyad.zero Dyad.two; decide) (Dyad.le_refl Dyad.two)
  exact Dyad.eqv_trans ((evalDAG (cascadingSplitDAG k) (combGate k k)).congr hsum)
    (Dyad.eqv_trans hspec
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) uStep_two) (Dyad.eqv_symm hsum)))

theorem combK_tooth_plus {k m e : Nat} (hm : m < 2 ^ k) (he : 1 ≤ e) :
    Dyad.Eqv ((evalDAG (cascadingSplitDAG k) (combGate k k)).fwd
               (Dyad.add (Dyad.ofNat (2 * m + 1)) (Dyad.pow2Inv e)))
             (Dyad.add (Dyad.ofNat (2 * m + 1)) (Dyad.pow2Inv (e - 1))) := by
  have hle_half : Dyad.Le (Dyad.pow2Inv e) Dyad.halfOne := Dyad.pow2Inv_le_of_ge he
  have hle2 : Dyad.Le (Dyad.pow2Inv e) Dyad.two :=
    Dyad.le_trans hle_half (by unfold Dyad.Le Dyad.halfOne Dyad.two; decide)
  have hspec := (evalDAG_cs_comb_spec k k (Nat.le_refl k)).2.2.2 m hm (Dyad.pow2Inv e) (Dyad.pow2Inv_pos e) hle2
  have hu := uStep_of_le_half hle_half
  have hdbl : Dyad.Eqv (Dyad.dbl (Dyad.pow2Inv e)) (Dyad.pow2Inv (e - 1)) := by
    have hsp : e = (e - 1) + 1 := by omega
    rw [hsp]; exact Dyad.pow2Inv_dbl (e - 1)
  exact Dyad.eqv_trans hspec (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_trans hu hdbl))

theorem evalDAG_cs_step_eq (k : Nat) :
    evalDAG (cascadingSplitDAG k) (stepGate k) =
    DyadHomeo.comp (evalDAG (cascadingSplitDAG k) (combGate k k)) (evalDAG (cascadingSplitDAG k) 5) :=
  evalDAG_cat (cascadingSplitDAG_wf k) (by rw [cascadingSplitDAG_length]; simp [stepGate]; omega) (cs_getD_step k)

theorem stepK_yPt {k m : Nat} (hm : m < 2 ^ k) :
    Dyad.Eqv ((evalDAG (cascadingSplitDAG k) (stepGate k)).fwd (yPt m)) (yPt (m + 1)) := by
  rw [evalDAG_cs_step_eq]; dsimp only [DyadHomeo.comp]
  have h1 := (evalDAG (cascadingSplitDAG k) 5).congr (combK_yPt hm)
  have h5 := evalDAG_cs_5 k (Dyad.sub (Dyad.ofNat (2 * m + 3)) (Dyad.pow2Inv (m + 2)))
  have hgt1 : Dyad.Lt Dyad.one (Dyad.sub (Dyad.ofNat (2 * m + 3)) (Dyad.pow2Inv (m + 2))) := by
    unfold Dyad.Lt Dyad.one Dyad.sub Dyad.ofNat Dyad.pow2Inv; dsimp only; simp
    have hpos := Dyad.pow2_pos_int (m + 2)
    have hge : (3 : Int) ≤ 2 * (m : Int) + 3 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hpos)
    omega
  have hgx := iter_genx_of_gt_one 2 hgt1
  have hfin : Dyad.Eqv (Dyad.add (Dyad.sub (Dyad.ofNat (2 * m + 3)) (Dyad.pow2Inv (m + 2))) (Dyad.ofNat 2))
                       (yPt (m + 1)) := by
    refine Dyad.eqv_trans ?_ (Dyad.eqv_symm (yPt_eqv_sub (m + 1)))
    have hsum : Dyad.Eqv (Dyad.add (Dyad.ofNat (2 * m + 3)) (Dyad.ofNat 2)) (Dyad.ofNat (2 * (m + 1) + 3)) := by
      have := Dyad.ofNat_add (2 * m + 3) 2; have hc : 2 * m + 3 + 2 = 2 * (m + 1) + 3 := by omega
      rw [hc] at this; exact this
    apply Dyad.eqv_symm; apply Dyad.sub_eqv_of_add_eqv
    exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_assoc _ _ _)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _))
        (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _))
          (Dyad.eqv_trans (Dyad.add_congr (Dyad.add_sub_cancel _ _) (Dyad.eqv_refl _)) hsum))))
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h5 (Dyad.eqv_trans hgx hfin))

theorem stepK_knot {k m : Nat} (hm : m < 2 ^ k) :
    Dyad.Eqv ((evalDAG (cascadingSplitDAG k) (stepGate k)).fwd (Dyad.ofNat (2 * m + 3)))
             (Dyad.ofNat (2 * (m + 1) + 3)) := by
  rw [evalDAG_cs_step_eq]; dsimp only [DyadHomeo.comp]
  have h1 := (evalDAG (cascadingSplitDAG k) 5).congr (combK_knot hm)
  have h5 := evalDAG_cs_5 k (Dyad.ofNat (2 * m + 3))
  have hgt1 : Dyad.Lt Dyad.one (Dyad.ofNat (2 * m + 3)) := (Dyad.ofNat_lt_iff (a := 1) (b := 2 * m + 3)).mpr (by omega)
  have hgx := iter_genx_of_gt_one 2 hgt1
  have hsum : Dyad.Eqv (Dyad.add (Dyad.ofNat (2 * m + 3)) (Dyad.ofNat 2)) (Dyad.ofNat (2 * (m + 1) + 3)) := by
    have := Dyad.ofNat_add (2 * m + 3) 2; have hc : 2 * m + 3 + 2 = 2 * (m + 1) + 3 := by omega
    rw [hc] at this; exact this
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h5 (Dyad.eqv_trans hgx hsum))

theorem stepK_tooth_plus {k m e : Nat} (hm : m < 2 ^ k) (he : 1 ≤ e) :
    Dyad.Eqv ((evalDAG (cascadingSplitDAG k) (stepGate k)).fwd
               (Dyad.add (Dyad.ofNat (2 * m + 1)) (Dyad.pow2Inv e)))
             (Dyad.add (Dyad.ofNat (2 * (m + 1) + 1)) (Dyad.pow2Inv (e - 1))) := by
  rw [evalDAG_cs_step_eq]; dsimp only [DyadHomeo.comp]
  have h1 := (evalDAG (cascadingSplitDAG k) 5).congr (combK_tooth_plus hm he)
  have h5 := evalDAG_cs_5 k (Dyad.add (Dyad.ofNat (2 * m + 1)) (Dyad.pow2Inv (e - 1)))
  have hgt1 : Dyad.Lt Dyad.one (Dyad.add (Dyad.ofNat (2 * m + 1)) (Dyad.pow2Inv (e - 1))) := by
    have hle : Dyad.Le Dyad.one (Dyad.ofNat (2 * m + 1)) := (Dyad.ofNat_le_iff (a := 1) (b := 2 * m + 1)).mpr (by omega)
    have hlt := Dyad.add_lt_add_left (Dyad.ofNat (2 * m + 1)) (Dyad.pow2Inv_pos (e - 1))
    exact Dyad.lt_of_le_of_lt hle ((Dyad.lt_congr (Dyad.add_zero _) (Dyad.eqv_refl _)).mp hlt)
  have hgx := iter_genx_of_gt_one 2 hgt1
  have hfin : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.ofNat (2 * m + 1)) (Dyad.pow2Inv (e - 1))) (Dyad.ofNat 2))
                       (Dyad.add (Dyad.ofNat (2 * (m + 1) + 1)) (Dyad.pow2Inv (e - 1))) := by
    have hsum : Dyad.Eqv (Dyad.add (Dyad.ofNat (2 * m + 1)) (Dyad.ofNat 2)) (Dyad.ofNat (2 * (m + 1) + 1)) := by
      have := Dyad.ofNat_add (2 * m + 1) 2; have hc : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
      rw [hc] at this; exact this
    exact Dyad.eqv_trans (Dyad.add_assoc _ _ _)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _))
        (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _))
          (Dyad.add_congr hsum (Dyad.eqv_refl _))))
  exact Dyad.eqv_trans h1 (Dyad.eqv_trans h5 (Dyad.eqv_trans hgx hfin))

theorem stepK_iter_yPt (k t : Nat) :
    ∀ a : Nat, a + t ≤ 2 ^ k →
      Dyad.Eqv ((DyadHomeo.iter (evalDAG (cascadingSplitDAG k) (stepGate k)) t).fwd (yPt a)) (yPt (a + t)) := by
  induction t with
  | zero => intro a _; exact Dyad.eqv_refl _
  | succ r ih =>
    intro a ha
    have h1 := ih a (by omega)
    have h2 := stepK_yPt (k := k) (m := a + r) (by omega)
    have heq : a + r + 1 = a + (r + 1) := by omega
    rw [heq] at h2
    exact Dyad.eqv_trans ((evalDAG (cascadingSplitDAG k) (stepGate k)).congr h1) h2

theorem stepK_iter_knot (k t : Nat) :
    ∀ a : Nat, a + t ≤ 2 ^ k →
      Dyad.Eqv ((DyadHomeo.iter (evalDAG (cascadingSplitDAG k) (stepGate k)) t).fwd (Dyad.ofNat (2 * a + 3)))
               (Dyad.ofNat (2 * (a + t) + 3)) := by
  induction t with
  | zero => intro a _; exact Dyad.eqv_refl _
  | succ r ih =>
    intro a ha
    have h1 := ih a (by omega)
    have h2 := stepK_knot (k := k) (m := a + r) (by omega)
    have heq : a + r + 1 = a + (r + 1) := by omega
    rw [heq] at h2
    exact Dyad.eqv_trans ((evalDAG (cascadingSplitDAG k) (stepGate k)).congr h1) h2

theorem stepK_iter_tooth_plus (k t : Nat) :
    ∀ a : Nat, a + t ≤ 2 ^ k →
      Dyad.Eqv ((DyadHomeo.iter (evalDAG (cascadingSplitDAG k) (stepGate k)) t).fwd
                 (Dyad.add (Dyad.ofNat (2 * a + 1)) (Dyad.pow2Inv t)))
               (Dyad.add (Dyad.ofNat (2 * (a + t) + 1)) Dyad.one) := by
  induction t with
  | zero => intro a _; exact Dyad.eqv_refl _
  | succ r ih =>
    intro a ha
    have hsplit : Dyad.Eqv ((DyadHomeo.iter (evalDAG (cascadingSplitDAG k) (stepGate k)) (r + 1)).fwd
                              (Dyad.add (Dyad.ofNat (2 * a + 1)) (Dyad.pow2Inv (r + 1))))
                           ((DyadHomeo.iter (evalDAG (cascadingSplitDAG k) (stepGate k)) r).fwd
                              ((evalDAG (cascadingSplitDAG k) (stepGate k)).fwd
                                (Dyad.add (Dyad.ofNat (2 * a + 1)) (Dyad.pow2Inv (r + 1))))) := by
      have h := DyadHomeo.iter_comp_add (evalDAG (cascadingSplitDAG k) (stepGate k)) 1 r
        (Dyad.add (Dyad.ofNat (2 * a + 1)) (Dyad.pow2Inv (r + 1)))
      have hc : 1 + r = r + 1 := by omega
      rw [hc] at h; exact Dyad.eqv_symm h
    have h1 := stepK_tooth_plus (k := k) (m := a) (e := r + 1) (by omega) (by omega)
    have h2 := ih (a + 1) (by omega)
    have heq : a + 1 + r = a + (r + 1) := by omega
    rw [heq] at h2
    exact Dyad.eqv_trans hsplit
      (Dyad.eqv_trans ((DyadHomeo.iter (evalDAG (cascadingSplitDAG k) (stepGate k)) r).congr h1) h2)

/-- **3-Point Secant Contradiction for `Comb_k`**:
    NO sound `MergedBitPiece` of `Comb_k` can simultaneously cover TWO distinct orbit points `yPt a, yPt b` (`a < b < 2^k`)! -/
theorem combK_piece_unique_yPt {k a b : Nat} {pc : MergedBitPiece}
    (hs : pc.Sound (evalDAG (cascadingSplitDAG k) (combGate k k)))
    (hab : a < b) (hb : b < 2 ^ k)
    (ha : pc.InDom (yPt a)) (hb_d : pc.InDom (yPt b)) : False := by
  let C := evalDAG (cascadingSplitDAG k) (combGate k k)
  let p1 := Dyad.ofNat (2 * a + 3)
  let p2 := Dyad.add (Dyad.ofNat (2 * a + 3)) (Dyad.pow2Inv 1)
  have hp1_dom : pc.InDom p1 := pc.inDom_between ha hb_d
    (Dyad.le_of_lt (yPt_lt_knot a))
    (Dyad.le_trans (Dyad.le_of_lt (Dyad.lt_trans
      ((Dyad.lt_congr (Dyad.add_zero p1) (Dyad.eqv_refl _)).mp (Dyad.add_lt_add_left p1 (Dyad.pow2Inv_pos 1)))
      (knot_add_pow2Inv_lt_yPt_succ a 1 (Nat.le_refl 1)))) (yPt_le_of_le (by omega)))
  have hp2_dom : pc.InDom p2 := pc.inDom_between ha hb_d
    (Dyad.le_of_lt (Dyad.lt_trans (yPt_lt_knot a)
      ((Dyad.lt_congr (Dyad.add_zero p1) (Dyad.eqv_refl _)).mp (Dyad.add_lt_add_left p1 (Dyad.pow2Inv_pos 1)))))
    (Dyad.le_trans (Dyad.le_of_lt (knot_add_pow2Inv_lt_yPt_succ a 1 (Nat.le_refl 1))) (yPt_le_of_le (by omega)))
  -- Secant 1 (`yPt a` to `p1 = 2a + 3`): input diff `2^{-(a+1)}`, output diff `2^{-(a+2)}` → `pc.slope < 0`!
  have hdx1 : Dyad.Eqv (Dyad.sub p1 (yPt a)) (Dyad.pow2Inv (a + 1)) := by
    have h1 := Dyad.sub_congr (Dyad.eqv_refl p1) (yPt_eqv_sub a)
    have h2 : Dyad.Eqv (Dyad.sub p1 (Dyad.sub p1 (Dyad.pow2Inv (a + 1)))) (Dyad.pow2Inv (a + 1)) := by
      apply Dyad.sub_eqv_of_add_eqv
      exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_sub_cancel p1 (Dyad.pow2Inv (a + 1)))) (Dyad.add_comm _ _)
    exact Dyad.eqv_trans h1 h2
  have hdy1 : Dyad.Eqv (Dyad.sub (pc.apply p1) (pc.apply (yPt a))) (Dyad.pow2Inv (a + 2)) := by
    have h1 := Dyad.sub_congr (Dyad.eqv_symm (hs p1 hp1_dom)) (Dyad.eqv_symm (hs (yPt a) ha))
    have h2 := Dyad.sub_congr (combK_knot (k := k) (m := a) (by omega)) (combK_yPt (k := k) (m := a) (by omega))
    have h3 : Dyad.Eqv (Dyad.sub p1 (Dyad.sub p1 (Dyad.pow2Inv (a + 2)))) (Dyad.pow2Inv (a + 2)) := by
      apply Dyad.sub_eqv_of_add_eqv
      exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_sub_cancel p1 (Dyad.pow2Inv (a + 2)))) (Dyad.add_comm _ _)
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 h3)
  have hsc1 : Dyad.Eqv (Dyad.scale2 (Dyad.pow2Inv (a + 1)) pc.slope) (Dyad.pow2Inv (a + 2)) :=
    Dyad.eqv_trans (Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdx1))
      (Dyad.eqv_trans (Dyad.eqv_symm (pc.apply_sub_eqv (yPt a) p1)) hdy1)
  have hsl_neg : pc.slope < 0 :=
    Dyad.scale2_slope_lt_zero (Dyad.pow2Inv_pos (a + 1)) (Dyad.pow2Inv_lt_of_gt (by omega)) hsc1
  -- Secant 2 (`p1` to `p2 = 2(a+1) + 1 + 1/2`): input diff `1/2`, output diff `1` → `0 < pc.slope`!
  have hdx2 : Dyad.Eqv (Dyad.sub p2 p1) (Dyad.pow2Inv 1) := Dyad.sub_add_left_cancel p1 (Dyad.pow2Inv 1)
  have hp2_eq : p2 = Dyad.add (Dyad.ofNat (2 * (a + 1) + 1)) (Dyad.pow2Inv 1) := by
    dsimp only [p2, p1]; congr 2
  have hdy2 : Dyad.Eqv (Dyad.sub (pc.apply p2) (pc.apply p1)) Dyad.one := by
    have h1 := Dyad.sub_congr (Dyad.eqv_symm (hs p2 hp2_dom)) (Dyad.eqv_symm (hs p1 hp1_dom))
    have hCp2 : Dyad.Eqv (C.fwd p2) (Dyad.add p1 Dyad.one) := by
      rw [hp2_eq]; exact combK_tooth_plus (k := k) (m := a + 1) (e := 1) (by omega) (Nat.le_refl 1)
    have h2 := Dyad.sub_congr hCp2 (combK_knot (k := k) (m := a) (by omega))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.sub_add_left_cancel p1 Dyad.one))
  have hsc2 : Dyad.Eqv (Dyad.scale2 (Dyad.pow2Inv 1) pc.slope) Dyad.one :=
    Dyad.eqv_trans (Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdx2))
      (Dyad.eqv_trans (Dyad.eqv_symm (pc.apply_sub_eqv p1 p2)) hdy2)
  have hsl_pos : 0 < pc.slope :=
    Dyad.scale2_slope_gt_zero (Dyad.pow2Inv_pos 1) (Dyad.pow2Inv_lt_of_gt (e1 := 1) (e2 := 0) (by omega)) hsc2
  omega

/-- **3-Point Secant Contradiction for `Iter_j` (`Step_k^{2^j}`)**:
    NO sound `MergedBitPiece` of `iterGate k j` (`j ≤ k`) can cover TWO distinct `yPt a, yPt b` (`a < b`, `b + 2^j ≤ 2^k`)! -/
theorem iterJ_piece_unique_yPt {k j a b : Nat} {pc : MergedBitPiece}
    (hj : j ≤ k)
    (hs : pc.Sound (evalDAG (cascadingSplitDAG k) (iterGate k j)))
    (hab : a < b) (hb : b + 2 ^ j ≤ 2 ^ k)
    (ha : pc.InDom (yPt a)) (hb_d : pc.InDom (yPt b)) : False := by
  let t := 2 ^ j
  have ht_pos : 1 ≤ t := Nat.one_le_two_pow
  let p1 := Dyad.ofNat (2 * a + 3)
  let p2 := Dyad.add (Dyad.ofNat (2 * a + 3)) (Dyad.pow2Inv t)
  have hp1_dom : pc.InDom p1 := pc.inDom_between ha hb_d
    (Dyad.le_of_lt (yPt_lt_knot a))
    (Dyad.le_trans (Dyad.le_of_lt (Dyad.lt_trans
      ((Dyad.lt_congr (Dyad.add_zero p1) (Dyad.eqv_refl _)).mp (Dyad.add_lt_add_left p1 (Dyad.pow2Inv_pos t)))
      (knot_add_pow2Inv_lt_yPt_succ a t ht_pos))) (yPt_le_of_le (by omega)))
  have hp2_dom : pc.InDom p2 := pc.inDom_between ha hb_d
    (Dyad.le_of_lt (Dyad.lt_trans (yPt_lt_knot a)
      ((Dyad.lt_congr (Dyad.add_zero p1) (Dyad.eqv_refl _)).mp (Dyad.add_lt_add_left p1 (Dyad.pow2Inv_pos t)))))
    (Dyad.le_trans (Dyad.le_of_lt (knot_add_pow2Inv_lt_yPt_succ a t ht_pos)) (yPt_le_of_le (by omega)))
  -- Secant 1 (`yPt a` to `p1`): input diff `2^{-(a+1)}`, output diff `2^{-(a+t+1)}` → `pc.slope < 0`!
  have hdx1 : Dyad.Eqv (Dyad.sub p1 (yPt a)) (Dyad.pow2Inv (a + 1)) := by
    have h1 := Dyad.sub_congr (Dyad.eqv_refl p1) (yPt_eqv_sub a)
    have h2 : Dyad.Eqv (Dyad.sub p1 (Dyad.sub p1 (Dyad.pow2Inv (a + 1)))) (Dyad.pow2Inv (a + 1)) := by
      apply Dyad.sub_eqv_of_add_eqv
      exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_sub_cancel p1 (Dyad.pow2Inv (a + 1)))) (Dyad.add_comm _ _)
    exact Dyad.eqv_trans h1 h2
  have hdy1 : Dyad.Eqv (Dyad.sub (pc.apply p1) (pc.apply (yPt a))) (Dyad.pow2Inv (a + t + 1)) := by
    have h1 := Dyad.sub_congr (Dyad.eqv_symm (hs p1 hp1_dom)) (Dyad.eqv_symm (hs (yPt a) ha))
    have h2 := Dyad.sub_congr (evalDAG_cs_iter k j hj p1) (evalDAG_cs_iter k j hj (yPt a))
    have h3 := Dyad.sub_congr (stepK_iter_knot k t a (by dsimp only [t]; omega))
      (Dyad.eqv_trans (stepK_iter_yPt k t a (by dsimp only [t]; omega)) (yPt_eqv_sub (a + t)))
    have h4 : Dyad.Eqv (Dyad.sub (Dyad.ofNat (2 * (a + t) + 3))
                                 (Dyad.sub (Dyad.ofNat (2 * (a + t) + 3)) (Dyad.pow2Inv (a + t + 1))))
                       (Dyad.pow2Inv (a + t + 1)) := by
      apply Dyad.sub_eqv_of_add_eqv
      exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_sub_cancel _ (Dyad.pow2Inv (a + t + 1)))) (Dyad.add_comm _ _)
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 h4))
  have hsc1 : Dyad.Eqv (Dyad.scale2 (Dyad.pow2Inv (a + 1)) pc.slope) (Dyad.pow2Inv (a + t + 1)) :=
    Dyad.eqv_trans (Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdx1))
      (Dyad.eqv_trans (Dyad.eqv_symm (pc.apply_sub_eqv (yPt a) p1)) hdy1)
  have hsl_neg : pc.slope < 0 :=
    Dyad.scale2_slope_lt_zero (Dyad.pow2Inv_pos (a + 1)) (Dyad.pow2Inv_lt_of_gt (by omega)) hsc1
  -- Secant 2 (`p1` to `p2 = 2(a+1) + 1 + 2^{-t}`): input diff `2^{-t}`, output diff `1` → `0 < pc.slope`!
  have hdx2 : Dyad.Eqv (Dyad.sub p2 p1) (Dyad.pow2Inv t) := Dyad.sub_add_left_cancel p1 (Dyad.pow2Inv t)
  have hp2_eq : p2 = Dyad.add (Dyad.ofNat (2 * (a + 1) + 1)) (Dyad.pow2Inv t) := by
    dsimp only [p2, p1]; congr 2
  have hdy2 : Dyad.Eqv (Dyad.sub (pc.apply p2) (pc.apply p1)) Dyad.one := by
    have h1 := Dyad.sub_congr (Dyad.eqv_symm (hs p2 hp2_dom)) (Dyad.eqv_symm (hs p1 hp1_dom))
    have h2 := Dyad.sub_congr (evalDAG_cs_iter k j hj p2) (evalDAG_cs_iter k j hj p1)
    have hIp2 : Dyad.Eqv ((DyadHomeo.iter (evalDAG (cascadingSplitDAG k) (stepGate k)) t).fwd p2)
                         (Dyad.add (Dyad.ofNat (2 * (a + t) + 3)) Dyad.one) := by
      rw [hp2_eq]
      have htmp := stepK_iter_tooth_plus k t (a + 1) (by dsimp only [t]; omega)
      have heq : 2 * (a + 1 + t) + 1 = 2 * (a + t) + 3 := by omega
      rw [heq] at htmp; exact htmp
    have h3 := Dyad.sub_congr hIp2 (stepK_iter_knot k t a (by dsimp only [t]; omega))
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 (Dyad.sub_add_left_cancel _ Dyad.one)))
  have hsc2 : Dyad.Eqv (Dyad.scale2 (Dyad.pow2Inv t) pc.slope) Dyad.one :=
    Dyad.eqv_trans (Dyad.scale2_congr pc.slope (Dyad.eqv_symm hdx2))
      (Dyad.eqv_trans (Dyad.eqv_symm (pc.apply_sub_eqv p1 p2)) hdy2)
  have hsl_pos : 0 < pc.slope :=
    Dyad.scale2_slope_gt_zero (Dyad.pow2Inv_pos t) (Dyad.pow2Inv_lt_of_gt (e1 := t) (e2 := 0) (by omega)) hsc2
  omega

/-- Every piece returned by `evalGate` is present in the output cache at the queried gate! -/
theorem evalGate_piece_mem_cache (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad),
      v < fuel → (evalGate dag C0 fuel c v x).piece ∈ (evalGate dag C0 fuel c v x).cache v := by
  intro fuel
  cases fuel with
  | zero => intro _ _ _ hf; omega
  | succ f =>
    intro c v x _
    unfold evalGate; dsimp only
    cases hfind : findCoveringPiece (c v) x with
    | some pc => exact (findCoveringPiece_spec hfind).1
    | none =>
      dsimp only
      cases dag.getD v .id with
      | id | genx | genX | nbBridge _ | cat _ _ =>
        unfold insertAt; simp
      | lift _ | bfBridge _ =>
        cases Dyad.leb x Dyad.one <;> (unfold insertAt; simp)

/-- Cache isolation invariant: no piece cached at `iterGate k j'` (`j' ≤ j`) covers any `yPt b` with `b ≥ a`. -/
def UnseenAbove (k : Nat) (c : DAGCache) (j a : Nat) : Prop :=
  ∀ j' : Nat, j' ≤ j → ∀ pc ∈ c (iterGate k j'), ∀ b : Nat, a ≤ b → b + 2 ^ j' ≤ 2 ^ k → ¬ pc.InDom (yPt b)

theorem unseenAbove_empty (k j a : Nat) : UnseenAbove k emptyCache j a := by
  intro _ _ _ hm; cases hm

/-- **Trace-Coverage & Doubling-Ladder Induction on `CascadingSplitDAG k`**:
    Evaluating `iterGate k j` on ANY `x ≈ yPt a` (`a + 2^j ≤ 2^k`) under `UnseenAbove k c j a`
    synthesizes pieces covering EVERY `yPt m` (`m ∈ [a, a + 2^j)`) at `combGate k k`,
    EVERY strided `yPt (a + t * 2^j0)` at EVERY `iterGate k j0` (`j0 ≤ j`),
    AND preserves `UnseenAbove k r.cache j (a + 2^j)`! -/
theorem evalGate_cascadingSplit_covers (k C0 : Nat) :
    ∀ (j : Nat), j ≤ k →
      ∀ (fuel : Nat) (c : DAGCache) (a : Nat) (x : Dyad),
        iterGate k j < fuel →
        a + 2 ^ j ≤ 2 ^ k →
        Dyad.Eqv x (yPt a) →
        CacheSound (cascadingSplitDAG k) c →
        CacheNoDup c →
        UnseenAbove k c j a →
        let r := evalGate (cascadingSplitDAG k) C0 fuel c (iterGate k j) x
        (∀ m, a ≤ m → m < a + 2 ^ j → ∃ pc ∈ r.cache (combGate k k), pc.InDom (yPt m)) ∧
        (∀ j0, j0 ≤ j → ∀ t, t * 2 ^ j0 < 2 ^ j →
          ∃ pc ∈ r.cache (iterGate k j0), pc.InDom (yPt (a + t * 2 ^ j0))) ∧
        UnseenAbove k r.cache j (a + 2 ^ j) := by
  intro j
  induction j with
  | zero =>
    intro hj fuel c a x hf ha hxy hc hnd hunseen
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f =>
      have hv_lt : stepGate k < (cascadingSplitDAG k).length := by
        rw [cascadingSplitDAG_length]; exact iterGate_lt_len k 0 hj
      have hx_pos : Dyad.Lt Dyad.zero x :=
        (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hxy)).mp (yPt_pos a)
      have hfind_none : findCoveringPiece (c (stepGate k)) x = none := by
        apply findCoveringPiece_none_iff.mpr
        intro pc hpcm hpcd
        have hya : pc.InDom (yPt a) := (pc.inDom_congr hxy).mp hpcd
        exact hunseen 0 (Nat.le_refl 0) pc hpcm a (Nat.le_refl a) ha hya
      have hsp := evalGate_spec (cascadingSplitDAG_wf k) C0 (f + 1) c (stepGate k) x hv_lt hf hx_pos hc hnd
      have hcomb_lt : combGate k k < (cascadingSplitDAG k).length := by
        rw [cascadingSplitDAG_length]; exact Nat.lt_trans (combGate_le_stepGate k k (Nat.le_refl k)) (by simp [stepGate]; omega)
      have hcomb_f : combGate k k < f := by
        have := combGate_le_stepGate k k (Nat.le_refl k); simp [iterGate] at hf; omega
      have h5_lt : 5 < (cascadingSplitDAG k).length := by rw [cascadingSplitDAG_length]; omega
      have h5_f : 5 < f := by simp [iterGate, stepGate] at hf; omega
      dsimp only [iterGate]
      unfold evalGate; rw [hfind_none]; dsimp only
      rw [cs_getD_step k]; dsimp only
      have hsp1 := evalGate_spec (cascadingSplitDAG_wf k) C0 f c (combGate k k) x hcomb_lt hcomb_f hx_pos hc hnd
      have hmem1 := evalGate_piece_mem_cache (cascadingSplitDAG k) C0 f c (combGate k k) x hcomb_f
      have hpres1 := evalGate_preserves_gt (cascadingSplitDAG_wf k) C0 f c (combGate k k) (stepGate k) x
        hcomb_lt hcomb_f (combGate_le_stepGate k k (Nat.le_refl k))
      generalize hr1eq : evalGate (cascadingSplitDAG k) C0 f c (combGate k k) x = r1 at hsp1 hmem1 hpres1 ⊢
      have hy1_pos : Dyad.Lt Dyad.zero r1.out := by
        have hupos : Dyad.Lt Dyad.zero ((evalDAG (cascadingSplitDAG k) (combGate k k)).fwd x) := by
          rw [← evalDAG_eq_of_lt_fuel (cascadingSplitDAG_wf k) hcomb_lt hcomb_f]
          exact evalDAG_pos (cascadingSplitDAG_wf k) f (combGate k k) hcomb_lt hcomb_f x hx_pos
        exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp hupos
      have hsp2 := evalGate_spec (cascadingSplitDAG_wf k) C0 f r1.cache 5 r1.out h5_lt h5_f hy1_pos hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1
      have hpres2 := evalGate_preserves_gt (cascadingSplitDAG_wf k) C0 f r1.cache 5 (stepGate k) r1.out
        h5_lt h5_f (by simp [stepGate]; omega)
      generalize hr2eq : evalGate (cascadingSplitDAG k) C0 f r1.cache 5 r1.out = r2 at hsp2 hpres2 ⊢
      let pcTop := MergedBitPiece.comp r1.piece r2.piece
      have htop_sound : pcTop.Sound (evalDAG (cascadingSplitDAG k) (stepGate k)) := by
        rw [evalDAG_cs_step_eq]; exact MergedBitPiece.comp_sound hsp1.1 hsp2.1
      have htop_dom_x : pcTop.InDom x := by
        have ho1 : Dyad.Eqv r1.out (r1.piece.apply x) := Dyad.eqv_trans hsp1.2.2.1 (hsp1.1 x hsp1.2.1)
        exact (MergedBitPiece.comp_inDom_iff r1.piece r2.piece x).mpr ⟨hsp1.2.1, (r2.piece.inDom_congr ho1).mp hsp2.2.1⟩
      have htop_dom_a : pcTop.InDom (yPt a) := (pcTop.inDom_congr hxy).mp htop_dom_x
      refine ⟨fun m h1 h2 => ?_, fun j0 hj0 t ht => ?_, fun j' hj' pc hpcm b hb1 hb2 hdomb => ?_⟩
      · have hm : m = a := by omega
        subst hm
        exact ⟨r1.piece, cacheSub_insertAt r2.cache (stepGate k) pcTop (combGate k k) r1.piece
          (hsp2.2.2.2.2.2.1 (combGate k k) r1.piece hmem1), (r1.piece.inDom_congr hxy).mp hsp1.2.1⟩
      · have hj0' : j0 = 0 := by omega
        have ht0 : t = 0 := by subst hj0'; simp at ht; omega
        subst hj0'; subst ht0
        simp only [Nat.zero_mul, Nat.add_zero]
        exact ⟨pcTop, by unfold insertAt; simp [pcTop], htop_dom_a⟩
      · have hj'0 : j' = 0 := by omega
        subst hj'0
        simp only [iterGate, insertAt, ite_true] at hpcm
        cases hpcm with
        | head => exact iterJ_piece_unique_yPt (j := 0) hj htop_sound (by omega) hb2 htop_dom_a hdomb
        | tail _ hold =>
          rw [hpres2, hpres1] at hold
          exact hunseen 0 (Nat.le_refl 0) pc hold b (by omega) hb2 hdomb
  | succ r ih =>
    intro hj fuel c a x hf ha hxy hc hnd hunseen
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f =>
      have hv_lt : iterGate k (r + 1) < (cascadingSplitDAG k).length := by
        rw [cascadingSplitDAG_length]; exact iterGate_lt_len k (r + 1) hj
      have hu_lt : iterGate k r < (cascadingSplitDAG k).length := by
        rw [cascadingSplitDAG_length]; exact iterGate_lt_len k r (by omega)
      have hu_f : iterGate k r < f := by
        rw [iterGate_eq] at hf ⊢; omega
      have hu_lt_v : iterGate k r < iterGate k (r + 1) := by
        rw [iterGate_eq, iterGate_eq]; omega
      have hx_pos : Dyad.Lt Dyad.zero x :=
        (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hxy)).mp (yPt_pos a)
      have hfind_none : findCoveringPiece (c (iterGate k (r + 1))) x = none := by
        apply findCoveringPiece_none_iff.mpr
        intro pc hpcm hpcd
        have hya : pc.InDom (yPt a) := (pc.inDom_congr hxy).mp hpcd
        exact hunseen (r + 1) (Nat.le_refl (r + 1)) pc hpcm a (Nat.le_refl a) ha hya
      have hpow_sp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      have hpow_pos : 0 < 2 ^ r := Nat.two_pow_pos r
      have hunseen_r : UnseenAbove k c r a := fun j' hj' => hunseen j' (Nat.le_trans hj' (Nat.le_succ r))
      unfold evalGate; rw [hfind_none]; dsimp only
      rw [cs_getD_iterSucc k r (by omega)]; dsimp only
      have hih1 := ih (by omega) f c a x hu_f (by omega) hxy hc hnd hunseen_r
      have hsp1 := evalGate_spec (cascadingSplitDAG_wf k) C0 f c (iterGate k r) x hu_lt hu_f hx_pos hc hnd
      have hpres1 := evalGate_preserves_gt (cascadingSplitDAG_wf k) C0 f c (iterGate k r) (iterGate k (r + 1)) x
        hu_lt hu_f hu_lt_v
      generalize hr1eq : evalGate (cascadingSplitDAG k) C0 f c (iterGate k r) x = r1 at hih1 hsp1 hpres1 ⊢
      have hr1_eqv : Dyad.Eqv r1.out (yPt (a + 2 ^ r)) := by
        have h1 := hsp1.2.2.1
        have h2 := (evalDAG (cascadingSplitDAG k) (iterGate k r)).congr hxy
        have h3 := evalDAG_cs_iter k r (by omega) (yPt a)
        have h4 := stepK_iter_yPt k (2 ^ r) a (by omega)
        exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 h4))
      have hr1_pos : Dyad.Lt Dyad.zero r1.out :=
        (Dyad.lt_congr (Dyad.eqv_refl Dyad.zero) (Dyad.eqv_symm hr1_eqv)).mp (yPt_pos (a + 2 ^ r))
      have hih2 := ih (by omega) f r1.cache (a + 2 ^ r) r1.out hu_f (by omega) hr1_eqv
        hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1 hih1.2.2
      have hsp2 := evalGate_spec (cascadingSplitDAG_wf k) C0 f r1.cache (iterGate k r) r1.out
        hu_lt hu_f hr1_pos hsp1.2.2.2.1 hsp1.2.2.2.2.2.2.1
      have hpres2 := evalGate_preserves_gt (cascadingSplitDAG_wf k) C0 f r1.cache (iterGate k r) (iterGate k (r + 1)) r1.out
        hu_lt hu_f hu_lt_v
      generalize hr2eq : evalGate (cascadingSplitDAG k) C0 f r1.cache (iterGate k r) r1.out = r2 at hih2 hsp2 hpres2 ⊢
      let pcTop := MergedBitPiece.comp r1.piece r2.piece
      have htop_sound : pcTop.Sound (evalDAG (cascadingSplitDAG k) (iterGate k (r + 1))) := by
        rw [evalDAG_cat (cascadingSplitDAG_wf k) hv_lt (cs_getD_iterSucc k r (by omega))]
        exact MergedBitPiece.comp_sound hsp1.1 hsp2.1
      have htop_dom_x : pcTop.InDom x := by
        have ho1 : Dyad.Eqv r1.out (r1.piece.apply x) := Dyad.eqv_trans hsp1.2.2.1 (hsp1.1 x hsp1.2.1)
        exact (MergedBitPiece.comp_inDom_iff r1.piece r2.piece x).mpr ⟨hsp1.2.1, (r2.piece.inDom_congr ho1).mp hsp2.2.1⟩
      have htop_dom_a : pcTop.InDom (yPt a) := (pcTop.inDom_congr hxy).mp htop_dom_x
      refine ⟨fun m h1 h2 => ?_, fun j0 hj0 t ht => ?_, fun j' hj' pc hpcm b hb1 hb2 hdomb => ?_⟩
      · by_cases hmlt : m < a + 2 ^ r
        · rcases hih1.1 m h1 hmlt with ⟨pc, hm, hd⟩
          exact ⟨pc, cacheSub_insertAt r2.cache (iterGate k (r + 1)) pcTop (combGate k k) pc
            (hsp2.2.2.2.2.2.1 (combGate k k) pc hm), hd⟩
        · rcases hih2.1 m (by omega) (by omega) with ⟨pc, hm, hd⟩
          exact ⟨pc, cacheSub_insertAt r2.cache (iterGate k (r + 1)) pcTop (combGate k k) pc hm, hd⟩
      · by_cases hj0top : j0 = r + 1
        · subst hj0top
          have ht0 : t = 0 := by
            cases t with
            | zero => rfl
            | succ t' =>
              have hge : 1 * 2 ^ (r + 1) ≤ (t' + 1) * 2 ^ (r + 1) := Nat.mul_le_mul_right _ (by omega)
              simp only [Nat.one_mul] at hge; omega
          subst ht0; simp only [Nat.zero_mul, Nat.add_zero]
          exact ⟨pcTop, by unfold insertAt; simp [pcTop], htop_dom_a⟩
        · have hj0_le : j0 ≤ r := by omega
          by_cases hlt_mid : t * 2 ^ j0 < 2 ^ r
          · rcases hih1.2.1 j0 hj0_le t hlt_mid with ⟨pc, hm, hd⟩
            exact ⟨pc, cacheSub_insertAt r2.cache (iterGate k (r + 1)) pcTop (iterGate k j0) pc
              (hsp2.2.2.2.2.2.1 (iterGate k j0) pc hm), hd⟩
          · have hpow_div : 2 ^ r = 2 ^ (r - j0) * 2 ^ j0 := by
              rw [← Nat.pow_add]; congr 1; omega
            have ht_ge : 2 ^ (r - j0) ≤ t := by
              by_cases hlt : t < 2 ^ (r - j0)
              · have hmul : t * 2 ^ j0 < 2 ^ (r - j0) * 2 ^ j0 :=
                  Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos j0)
                rw [← hpow_div] at hmul; omega
              · omega
            let t' := t - 2 ^ (r - j0)
            have ht'_eq : t * 2 ^ j0 = 2 ^ r + t' * 2 ^ j0 := by
              have hsp : t = 2 ^ (r - j0) + t' := by omega
              rw [hsp, Nat.add_mul, ← hpow_div]
            have ht'_lt : t' * 2 ^ j0 < 2 ^ r := by omega
            rcases hih2.2.1 j0 hj0_le t' ht'_lt with ⟨pc, hm, hd⟩
            have hidx : a + t * 2 ^ j0 = a + 2 ^ r + t' * 2 ^ j0 := by omega
            rw [hidx]
            exact ⟨pc, cacheSub_insertAt r2.cache (iterGate k (r + 1)) pcTop (iterGate k j0) pc hm, hd⟩
      · by_cases hj'top : j' = r + 1
        · subst hj'top
          unfold insertAt at hpcm; simp only [ite_true] at hpcm
          cases hpcm with
          | head => exact iterJ_piece_unique_yPt hj htop_sound (by omega) hb2 htop_dom_a hdomb
          | tail _ hold =>
            rw [hpres2, hpres1] at hold
            exact hunseen (r + 1) (Nat.le_refl (r + 1)) pc hold b (by omega) hb2 hdomb
        · have hne : iterGate k j' ≠ iterGate k (r + 1) := by
            rw [iterGate_eq, iterGate_eq]; omega
          unfold insertAt at hpcm; simp only [hne, ite_false] at hpcm
          have hadd : a + 2 ^ r + 2 ^ r = a + 2 ^ (r + 1) := by omega
          exact hih2.2.2 j' (by omega) pc hpcm b (by omega) hb2 hdomb

/-- Constructive Pigeonhole Principle (ZERO non-constructive choice!):
    if each `m < n` has a witness `pc ∈ l` with `P pc m`, and no `pc` satisfies `P pc a ∧ P pc b`
    for `a ≠ b`, then `n ≤ l.length`! -/
theorem list_length_ge_of_distinct_covered {α : Type} [DecidableEq α]
    (P : α → Nat → Prop)
    (huniq : ∀ pc a b, P pc a → P pc b → a = b) :
    ∀ (n : Nat) (l : List α), (∀ m, m < n → ∃ pc ∈ l, P pc m) → n ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | n + 1, l, hcov => by
    rcases hcov n (Nat.lt_succ_self n) with ⟨pc0, hmem0, hp0⟩
    have hcov_er : ∀ m, m < n → ∃ pc ∈ eraseFirst pc0 l, P pc m := fun m hm => by
      rcases hcov m (Nat.lt_trans hm (Nat.lt_succ_self n)) with ⟨pc, hmem, hp⟩
      have hne : pc ≠ pc0 := fun heq => by subst heq; have := huniq pc m n hp hp0; omega
      exact ⟨pc, mem_eraseFirst_of_ne hne l hmem, hp⟩
    have hih := list_length_ge_of_distinct_covered P huniq n (eraseFirst pc0 l) hcov_er
    have hlen_er := length_eraseFirst_of_mem l hmem0
    omega

/-- Active-edge tracking on `CascadingSplitDAG k`: the single query `(iterGate k k, yPt 0)`
    activates EVERY `iterGate k (j+1) → iterGate k j` edge AND `stepGate k → combGate k k`,
    yielding EXACT `pathsTo = 2^k` and `splitDepth = k`! -/
theorem evalGateLog_cascadingSplit_edges (k C0 : Nat) :
    ∀ (j : Nat), j ≤ k →
      ∀ (fuel : Nat) (st : QueryState) (a : Nat) (x : Dyad),
        iterGate k j < fuel →
        a + 2 ^ j ≤ 2 ^ k →
        Dyad.Eqv x (yPt a) →
        CacheSound (cascadingSplitDAG k) st.cache →
        CacheNoDup st.cache →
        UnseenAbove k st.cache j a →
        let r := evalGateLog (cascadingSplitDAG k) C0 fuel st (iterGate k j) x
        r.state.actEdge (stepGate k) (combGate k k) = true ∧
        (∀ r' : Nat, r' < j → r.state.actEdge (iterGate k (r' + 1)) (iterGate k r') = true) := by
  intro j
  induction j with
  | zero =>
    intro hj fuel st a x hf ha hxy hc hnd hunseen
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f =>
      have hfind_none : findCoveringPiece (st.cache (stepGate k)) x = none := by
        apply findCoveringPiece_none_iff.mpr
        intro pc hpcm hpcd
        exact hunseen 0 (Nat.le_refl 0) pc hpcm a (Nat.le_refl a) ha ((pc.inDom_congr hxy).mp hpcd)
      dsimp only [iterGate]
      unfold evalGateLog; rw [hfind_none]; dsimp only
      rw [cs_getD_step k]; dsimp only
      have hm1 := evalGateLog_edgeMono (cascadingSplitDAG k) C0 f (recordEdge st (stepGate k) (combGate k k)) (combGate k k) x
      have hm2 := evalGateLog_edgeMono (cascadingSplitDAG k) C0 f
        (recordEdge (evalGateLog (cascadingSplitDAG k) C0 f (recordEdge st (stepGate k) (combGate k k)) (combGate k k) x).state (stepGate k) 5)
        5 (evalGateLog (cascadingSplitDAG k) C0 f (recordEdge st (stepGate k) (combGate k k)) (combGate k k) x).out
      have hact1 := hm1 (stepGate k) (combGate k k) (recordEdge_self st (stepGate k) (combGate k k))
      have hact2 := hm2 (stepGate k) (combGate k k) (edgeMono_recordEdge _ (stepGate k) 5 (stepGate k) (combGate k k) hact1)
      exact ⟨hact2, fun _ hr => by omega⟩
  | succ r ih =>
    intro hj fuel st a x hf ha hxy hc hnd hunseen
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f =>
      have hu_f : iterGate k r < f := by rw [iterGate_eq] at hf ⊢; omega
      have hfind_none : findCoveringPiece (st.cache (iterGate k (r + 1))) x = none := by
        apply findCoveringPiece_none_iff.mpr
        intro pc hpcm hpcd
        exact hunseen (r + 1) (Nat.le_refl (r + 1)) pc hpcm a (Nat.le_refl a) ha ((pc.inDom_congr hxy).mp hpcd)
      have hpow_sp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      have hpow_pos : 0 < 2 ^ r := Nat.two_pow_pos r
      have hunseen_r : UnseenAbove k st.cache r a := fun j' hj' => hunseen j' (Nat.le_trans hj' (Nat.le_succ r))
      unfold evalGateLog; rw [hfind_none]; dsimp only
      rw [cs_getD_iterSucc k r (by omega)]; dsimp only
      have hih1 := ih (by omega) f (recordEdge st (iterGate k (r + 1)) (iterGate k r)) a x hu_f (by omega) hxy hc hnd hunseen_r
      have hm1 := evalGateLog_edgeMono (cascadingSplitDAG k) C0 f (recordEdge st (iterGate k (r + 1)) (iterGate k r)) (iterGate k r) x
      have hself := hm1 (iterGate k (r + 1)) (iterGate k r) (recordEdge_self st (iterGate k (r + 1)) (iterGate k r))
      generalize hr1eq : evalGateLog (cascadingSplitDAG k) C0 f (recordEdge st (iterGate k (r + 1)) (iterGate k r)) (iterGate k r) x = r1 at hih1 hself ⊢
      have hm2 := edgeMono_trans (edgeMono_recordEdge r1.state (iterGate k (r + 1)) (iterGate k r))
        (evalGateLog_edgeMono (cascadingSplitDAG k) C0 f (recordEdge r1.state (iterGate k (r + 1)) (iterGate k r)) (iterGate k r) r1.out)
      refine ⟨hm2 (stepGate k) (combGate k k) hih1.1, fun r' hr' => ?_⟩
      by_cases heq : r' = r
      · subst heq; exact hm2 _ _ hself
      · exact hm2 _ _ (hih1.2 r' (by omega))

theorem cs_pathsTo_and_splitDepth_step (k : Nat) (e : Nat → Nat → Bool)
    (he_step : e (stepGate k) (combGate k k) = true) :
    pathsTo (cascadingSplitDAG k) e (combGate k k) (stepGate k) = 1 ∧
    splitDepth (cascadingSplitDAG k) e (combGate k k) (stepGate k) = 0 := by
  have hlt_c : combGate k k < stepGate k := combGate_le_stepGate k k (Nat.le_refl k)
  have h5_ne : 5 ≠ combGate k k := by cases k <;> simp [combGate] <;> omega
  have h5_paths : pathsTo (cascadingSplitDAG k) e (combGate k k) 5 = 0 := by
    cases k with
    | zero =>
      unfold pathsTo pathsToAux; simp only [combGate]
      rw [cs_getD_5 0]
      have h0 : pathsToAux (cascadingSplitDAG 0) e 4 5 0 = 0 := by unfold pathsToAux; simp
      cases e 5 0 <;> simp [h0]
    | succ m =>
      unfold pathsTo pathsToAux; simp only [combGate]
      have h5lt : 5 < 6 + 2 * (m + 1) + 3 * m + 2 := by omega
      have h5ne : 5 ≠ 6 + 2 * (m + 1) + 3 * m + 2 := by omega
      simp [h5ne, h5lt]
  have hne : stepGate k ≠ combGate k k := by omega
  have hnlt : ¬ (stepGate k < combGate k k) := by omega
  have hwf := cascadingSplitDAG_wf k
  have hc_lt : combGate k k < (cascadingSplitDAG k).length := by
    rw [cascadingSplitDAG_length]; exact Nat.lt_trans hlt_c (iterGate_lt_len k 0 (Nat.zero_le k))
  have h5_lt : 5 < (cascadingSplitDAG k).length := by rw [cascadingSplitDAG_length]; omega
  have h5_f : 5 < stepGate k := by simp [stepGate]; omega
  have hp_c : pathsToAux (cascadingSplitDAG k) e (combGate k k) (stepGate k) (combGate k k) = 1 := by
    rw [pathsTo_eq_of_lt_fuel hwf e hc_lt hlt_c]; unfold pathsTo pathsToAux; simp
  have hd_c : splitDepthAux (cascadingSplitDAG k) e (combGate k k) (stepGate k) (combGate k k) = 0 := by
    rw [splitDepth_eq_of_lt_fuel hwf e hc_lt hlt_c]; unfold splitDepth splitDepthAux; simp
  have hp_5 : pathsToAux (cascadingSplitDAG k) e (combGate k k) (stepGate k) 5 = 0 := by
    rw [pathsTo_eq_of_lt_fuel hwf e h5_lt h5_f]; exact h5_paths
  constructor
  · unfold pathsTo pathsToAux; simp only [hne, hnlt, ite_false]
    rw [cs_getD_step k]; dsimp only
    rw [he_step, hp_c, hp_5]; cases e (stepGate k) 5 <;> simp
  · unfold splitDepth splitDepthAux; simp only [hne, hnlt, ite_false]
    rw [cs_getD_step k]; dsimp only
    rw [he_step, hp_c, hp_5, hd_c]; cases e (stepGate k) 5 <;> simp

theorem cs_pathsTo_and_splitDepth_iter (k : Nat) (e : Nat → Nat → Bool)
    (he_step : e (stepGate k) (combGate k k) = true)
    (he_iter : ∀ r, r < k → e (iterGate k (r + 1)) (iterGate k r) = true) :
    ∀ j : Nat, j ≤ k →
      pathsTo (cascadingSplitDAG k) e (combGate k k) (iterGate k j) = 2 ^ j ∧
      splitDepth (cascadingSplitDAG k) e (combGate k k) (iterGate k j) = j := by
  intro j
  induction j with
  | zero => intro _; exact cs_pathsTo_and_splitDepth_step k e he_step
  | succ r ih =>
    intro hj
    rcases ih (by omega) with ⟨ihp, ihd⟩
    have hwf := cascadingSplitDAG_wf k
    have hr_lt : iterGate k r < (cascadingSplitDAG k).length := by
      rw [cascadingSplitDAG_length]; exact iterGate_lt_len k r (by omega)
    have hr_lt_s : iterGate k r < iterGate k (r + 1) := by rw [iterGate_eq, iterGate_eq]; omega
    have hne : iterGate k (r + 1) ≠ combGate k k := by
      have := combGate_le_stepGate k k (Nat.le_refl k); rw [iterGate_eq]; omega
    have hnlt : ¬ (iterGate k (r + 1) < combGate k k) := by
      have := combGate_le_stepGate k k (Nat.le_refl k); rw [iterGate_eq]; omega
    have he_r := he_iter r (by omega)
    have hpf : pathsToAux (cascadingSplitDAG k) e (combGate k k) (iterGate k (r + 1)) (iterGate k r) = 2 ^ r := by
      rw [pathsTo_eq_of_lt_fuel hwf e hr_lt hr_lt_s]; exact ihp
    have hdf : splitDepthAux (cascadingSplitDAG k) e (combGate k k) (iterGate k (r + 1)) (iterGate k r) = r := by
      rw [splitDepth_eq_of_lt_fuel hwf e hr_lt hr_lt_s]; exact ihd
    constructor
    · unfold pathsTo pathsToAux; simp only [hne, hnlt, ite_false]
      rw [cs_getD_iterSucc k r (by omega)]; dsimp only
      rw [he_r, hpf]; simp only [ite_true]; rw [Nat.pow_succ]; omega
    · unfold splitDepth splitDepthAux; simp only [hne, hnlt, ite_false]
      rw [cs_getD_iterSucc k r (by omega)]; dsimp only
      rw [he_r, hpf, hdf]; simp only [ite_true]
      have hpos : 2 ^ r > 0 := Nat.two_pow_pos r
      simp [hpos]; omega

theorem cs_pathsTo_step_iter (k : Nat) (e : Nat → Nat → Bool)
    (he_iter : ∀ r, r < k → e (iterGate k (r + 1)) (iterGate k r) = true) :
    ∀ j : Nat, j ≤ k →
      pathsTo (cascadingSplitDAG k) e (stepGate k) (iterGate k j) = 2 ^ j := by
  intro j
  induction j with
  | zero => intro _; unfold pathsTo pathsToAux; simp [iterGate]
  | succ r ih =>
    intro hj
    have hwf := cascadingSplitDAG_wf k
    have hr_lt : iterGate k r < (cascadingSplitDAG k).length := by
      rw [cascadingSplitDAG_length]; exact iterGate_lt_len k r (by omega)
    have hr_lt_s : iterGate k r < iterGate k (r + 1) := by rw [iterGate_eq, iterGate_eq]; omega
    have hne : iterGate k (r + 1) ≠ stepGate k := by rw [iterGate_eq]; omega
    have hnlt : ¬ (iterGate k (r + 1) < stepGate k) := by rw [iterGate_eq]; omega
    unfold pathsTo pathsToAux; simp only [hne, hnlt, ite_false]
    rw [cs_getD_iterSucc k r (by omega)]; dsimp only
    rw [he_iter r (by omega), pathsTo_eq_of_lt_fuel hwf e hr_lt hr_lt_s, ih (by omega)]
    simp only [ite_true]; rw [Nat.pow_succ]; omega

/-- **HEADLINE THEOREM 2 (`theorem_cascadingSplitDAG_exponential_width` — 100% Choice-Free)**:
    For EVERY `k : Nat` and `C0 : Nat`, the `6 * k + 7`-gate pure Thompson-`F` DAG
    `dag := cascadingSplitDAG k` evaluated on a **SINGLE** root query `[(iterGate k k, yPt 0)]`
    (`Q = 1`, input `yPt 0 = 5/2`) satisfies:
    1. `DAGWF dag ∧ dag.length = 6 * k + 7` (pure `{genx, genX, lift, cat}` DAG);
    2. Exact soundness `OutputsSound dag [(iterGate k k, yPt 0)] res.outputs`;
    3. **EXACT Exponential Width `W_online(Comb_k) = 2^k` and `W_online(Step_k) = 2^k`**
       (proving BOTH lower bound `≥ 2^k` via 3-point secant contradiction + pigeonhole
        AND matching upper bound `≤ 2^k` via Theorem 1's active-path conservation!);
    4. **EXACT Doubling Ladder across ALL `k + 1` levels**:
       `∀ j ≤ k, 2 ^ (k - j) ≤ (res.state.cache (iterGate k j)).length` (`[1, 2, 4, ..., 2^k]`);
    5. **`2 ^ k ≤ maxWidth res.state.cache dag.length`** and **`2 ^ k ≤ res.totalMisses`**;
    6. **EXACT Active Cascading Split Depth**:
       `splitDepth dag res.state.actEdge (combGate k k) (iterGate k k) = k` AND
       `pathsTo dag res.state.actEdge (combGate k k) (iterGate k k) = 2 ^ k`! -/
theorem theorem_cascadingSplitDAG_exponential_width (k C0 : Nat) :
    let dag := cascadingSplitDAG k
    let qs : List (Nat × Dyad) := [(iterGate k k, yPt 0)]
    let res := runDAGQueriesLog dag C0 emptyQueryState qs
    DAGWF dag ∧
    dag.length = 6 * k + 7 ∧
    OutputsSound dag qs res.outputs ∧
    (res.state.cache (combGate k k)).length = 2 ^ k ∧
    (res.state.cache (stepGate k)).length = 2 ^ k ∧
    (∀ j, j ≤ k → 2 ^ (k - j) ≤ (res.state.cache (iterGate k j)).length) ∧
    2 ^ k ≤ maxWidth res.state.cache dag.length ∧
    2 ^ k ≤ res.totalMisses ∧
    splitDepth dag res.state.actEdge (combGate k k) (iterGate k k) = k ∧
    pathsTo dag res.state.actEdge (combGate k k) (iterGate k k) = 2 ^ k := by
  dsimp only
  let dag := cascadingSplitDAG k
  let qs : List (Nat × Dyad) := [(iterGate k k, yPt 0)]
  have hwf := cascadingSplitDAG_wf k
  have hlen := cascadingSplitDAG_length k
  have hroot_lt : iterGate k k < dag.length := by rw [hlen]; exact iterGate_lt_len k k (Nat.le_refl k)
  have hq : QueriesValid dag.length qs := ⟨hroot_lt, yPt_pos 0, trivial⟩
  have heq := runDAGQueriesLog_eq_runDAGQueries dag C0 qs emptyQueryState
  have hsp := runDAGQueries_spec hwf C0 qs emptyCache hq (cacheSound_empty dag) cacheNoDup_empty
  have hcov := evalGate_cascadingSplit_covers k C0 k (Nat.le_refl k) (iterGate k k + 1) emptyCache 0 (yPt 0)
    (Nat.lt_succ_self _) (by simp) (Dyad.eqv_refl _) (cacheSound_empty dag) cacheNoDup_empty (unseenAbove_empty k k 0)
  have hedges := evalGateLog_cascadingSplit_edges k C0 k (Nat.le_refl k) (iterGate k k + 1) emptyQueryState 0 (yPt 0)
    (Nat.lt_succ_self _) (by simp) (Dyad.eqv_refl _) (cacheSound_empty dag) cacheNoDup_empty (unseenAbove_empty k k 0)
  have hcache_eq : (runDAGQueriesLog dag C0 emptyQueryState qs).state.cache =
      (evalGate dag C0 (iterGate k k + 1) emptyCache (iterGate k k) (yPt 0)).cache := by
    rw [heq.2.1]; rfl
  have hact_eq : (runDAGQueriesLog dag C0 emptyQueryState qs).state.actEdge =
      (evalGateLog dag C0 (iterGate k k + 1) emptyQueryState (iterGate k k) (yPt 0)).state.actEdge := rfl
  have hcsound : CacheSound dag (evalGate dag C0 (iterGate k k + 1) emptyCache (iterGate k k) (yPt 0)).cache := by
    have := hsp.2.1; exact this
  have hcomb_lt : combGate k k < dag.length := by
    rw [hlen]; exact Nat.lt_trans (combGate_le_stepGate k k (Nat.le_refl k)) (iterGate_lt_len k 0 (Nat.zero_le k))
  have hstep_lt : stepGate k < dag.length := by
    rw [hlen]; exact iterGate_lt_len k 0 (Nat.zero_le k)
  -- Lower bound on `Comb_k`
  have hcomb_ge : 2 ^ k ≤ ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache (combGate k k)).length := by
    rw [hcache_eq]
    apply list_length_ge_of_distinct_covered
      (fun pc m => pc.Sound (evalDAG dag (combGate k k)) ∧ pc.InDom (yPt m) ∧ m < 2 ^ k)
      (fun pc a b ⟨hsa, hda, ha_lt⟩ ⟨_, hdb, hb_lt⟩ => by
        by_cases he : a = b
        · exact he
        · by_cases hlt : a < b
          · exact False.elim (combK_piece_unique_yPt hsa hlt hb_lt hda hdb)
          · exact False.elim (combK_piece_unique_yPt hsa (by omega) ha_lt hdb hda))
    intro m hm
    rcases hcov.1 m (Nat.zero_le m) (by omega) with ⟨pc, hpm, hpd⟩
    exact ⟨pc, hpm, hcsound (combGate k k) hcomb_lt pc hpm, hpd, hm⟩
  -- Lower bound on ALL `Iter_j` (`0 ≤ j ≤ k`), including `Step_k = Iter_0`
  have hiter_ge : ∀ j, j ≤ k → 2 ^ (k - j) ≤ ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache (iterGate k j)).length := by
    intro j hj
    rw [hcache_eq]
    have hj_lt : iterGate k j < dag.length := by rw [hlen]; exact iterGate_lt_len k j hj
    apply list_length_ge_of_distinct_covered
      (fun pc t => pc.Sound (evalDAG dag (iterGate k j)) ∧ pc.InDom (yPt (t * 2 ^ j)) ∧ t < 2 ^ (k - j))
      (fun pc t1 t2 ⟨hs1, hd1, ht1⟩ ⟨_, hd2, ht2⟩ => by
        have hmul_le : ∀ t, t < 2 ^ (k - j) → t * 2 ^ j + 2 ^ j ≤ 2 ^ k := fun t ht => by
          have h1 : (t + 1) * 2 ^ j ≤ 2 ^ (k - j) * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
          have h2 : 2 ^ (k - j) * 2 ^ j = 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
          rw [Nat.succ_mul] at h1; omega
        by_cases he : t1 = t2
        · exact he
        · by_cases hlt : t1 < t2
          · have hltm : t1 * 2 ^ j < t2 * 2 ^ j := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos j)
            exact False.elim (iterJ_piece_unique_yPt hj hs1 hltm (hmul_le t2 ht2) hd1 hd2)
          · have hltm : t2 * 2 ^ j < t1 * 2 ^ j := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos j)
            exact False.elim (iterJ_piece_unique_yPt hj hs1 hltm (hmul_le t1 ht1) hd2 hd1))
    intro t ht
    have hmul_lt : t * 2 ^ j < 2 ^ k := by
      have h1 : t * 2 ^ j < 2 ^ (k - j) * 2 ^ j := Nat.mul_lt_mul_of_pos_right ht (Nat.two_pow_pos j)
      have h2 : 2 ^ (k - j) * 2 ^ j = 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
      omega
    rcases hcov.2.1 j hj t hmul_lt with ⟨pc, hpm, hpd⟩
    simp only [Nat.zero_add] at hpd
    exact ⟨pc, hpm, hcsound (iterGate k j) hj_lt pc hpm, hpd, ht⟩
  have hstep_ge : 2 ^ k ≤ ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache (stepGate k)).length := by
    have h := hiter_ge 0 (Nat.zero_le k); simp only [Nat.sub_zero, iterGate] at h; exact h
  -- Exact `pathsTo` & `splitDepth`, plus matching Theorem 1 upper bounds → EXACT EQUALITY `= 2 ^ k`!
  have hps_comb := cs_pathsTo_and_splitDepth_iter k (runDAGQueriesLog dag C0 emptyQueryState qs).state.actEdge
    (by rw [hact_eq]; exact hedges.1) (fun r hr => by rw [hact_eq]; exact hedges.2 r hr) k (Nat.le_refl k)
  have hp_step := cs_pathsTo_step_iter k (runDAGQueriesLog dag C0 emptyQueryState qs).state.actEdge
    (fun r hr => by rw [hact_eq]; exact hedges.2 r hr) k (Nat.le_refl k)
  have hthm1_comb := (theorem_exact_gate_width_conservation_and_necessary_condition dag hwf C0 qs hq (combGate k k) hcomb_lt).2.2.2.1
  have hthm1_step := (theorem_exact_gate_width_conservation_and_necessary_condition dag hwf C0 qs hq (stepGate k) hstep_lt).2.2.2.1
  have hcomb_le : ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache (combGate k k)).length ≤ 2 ^ k := by
    dsimp only [qs, sumRootPaths] at hthm1_comb; rw [hps_comb.1, Nat.add_zero] at hthm1_comb; exact hthm1_comb
  have hstep_le : ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache (stepGate k)).length ≤ 2 ^ k := by
    dsimp only [qs, sumRootPaths] at hthm1_step; rw [hp_step, Nat.add_zero] at hthm1_step; exact hthm1_step
  have hcomb_eq : ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache (combGate k k)).length = 2 ^ k :=
    Nat.le_antisymm hcomb_le hcomb_ge
  have hstep_eq : ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache (stepGate k)).length = 2 ^ k :=
    Nat.le_antisymm hstep_le hstep_ge
  have hmax_ge : 2 ^ k ≤ maxWidth (runDAGQueriesLog dag C0 emptyQueryState qs).state.cache dag.length :=
    Nat.le_trans hcomb_ge (width_le_maxWidth _ dag.length (combGate k k) hcomb_lt)
  have hmiss_ge : 2 ^ k ≤ (runDAGQueriesLog dag C0 emptyQueryState qs).totalMisses := by
    have hm := hsp.2.2.2.2.1
    dsimp only [emptyQueryState] at heq ⊢
    rw [← heq.2.2.1, ← heq.2.1, sumWidths_empty, Nat.add_zero] at hm
    have hle_sum : ∀ (c : DAGCache) (S v : Nat), v < S → (c v).length ≤ sumWidths c S := fun c => by
      intro S
      induction S with
      | zero => intro _ hv; omega
      | succ n ih =>
        intro v hv; unfold sumWidths
        by_cases hvn : v = n
        · subst hvn; omega
        · have := ih v (by omega); omega
    rw [hm]; exact Nat.le_trans hcomb_ge (hle_sum _ dag.length (combGate k k) hcomb_lt)
  refine ⟨hwf, hlen, ?_, hcomb_eq, hstep_eq, hiter_ge, hmax_ge, hmiss_ge, hps_comb.2, hps_comb.1⟩
  rw [heq.1]; exact hsp.1

-- =============================================================================
-- SECTION 3: THEOREM 3 — Unconditional Polynomial `W_online` & `DetPolyRAM`
--            Plug-In Under Bounded Split-Cascade Depth + `BF`-Firewall Collapse
-- =============================================================================

theorem sumRootPaths_le_of_splitDepth_le {dag : List DAGGate} (hwf : DAGWF dag)
    (actEdge : Nat → Nat → Bool) (v B d : Nat) (hB : d = 0 ∨ 2 ≤ B) :
    ∀ qs : List (Nat × Dyad), QueriesValid dag.length qs →
      (∀ q ∈ qs, splitDepth dag actEdge v q.1 ≤ d) →
      sumRootPaths dag actEdge v qs ≤ qs.length * B ^ d
  | [], _, _ => Nat.zero_le _
  | (r, x) :: rest, ⟨hr, _, hrest⟩, hsd => by
    unfold sumRootPaths; simp only [List.length_cons, Nat.succ_mul]
    have h1 : pathsTo dag actEdge v r ≤ B ^ d :=
      pathsTo_le_pow_splitDepth hwf actEdge hr hB (hsd (r, x) (List.Mem.head _))
    have h2 : sumRootPaths dag actEdge v rest ≤ rest.length * B ^ d :=
      sumRootPaths_le_of_splitDepth_le hwf actEdge v B d hB rest hrest
        (fun q hq => hsd q (List.Mem.tail _ hq))
    omega

theorem sumWidths_le_S_mul_maxWidth (c : DAGCache) :
    ∀ S : Nat, sumWidths c S ≤ S * maxWidth c S
  | 0 => Nat.le_refl 0
  | n + 1 => by
    unfold sumWidths maxWidth
    have h1 := sumWidths_le_S_mul_maxWidth c n
    have h2 : n * maxWidth c n ≤ n * Nat.max (maxWidth c n) (c n).length :=
      Nat.mul_le_mul_left n (Nat.le_max_left _ _)
    have h3 : (c n).length ≤ Nat.max (maxWidth c n) (c n).length := Nat.le_max_right _ _
    rw [Nat.succ_mul]; omega

/-- **HEADLINE THEOREM 3A (`theorem_bounded_split_cascade_width_bound` — 100% Choice-Free)**:
    For ANY well-formed `S`-gate `CompDAG`, ANY `Q` valid queries `qs` starting from `emptyQueryState`,
    and ANY `(B, d)` with `(d = 0 ∨ 2 ≤ B)` such that the active split-cascade depth satisfies
    `∀ v < S, ∀ q ∈ qs, splitDepth dag res.state.actEdge v q.1 ≤ d`:
    1. **Exact Soundness**: `OutputsSound dag qs res.outputs`;
    2. **Per-Gate & Global Width Bound**: `∀ v < S, W_online(v) ≤ Q * B ^ d` and `maxWidth ≤ Q * B ^ d`
       (in particular, `d = 0` gives `W_online ≤ Q` even for `B = 1`!);
    3. **Direct `63B` Miss / Call / RAM Plug-In**:
       - `res.totalMisses ≤ S * (Q * B ^ d)`,
       - `res.totalCalls ≤ Q + 2 * (S * (Q * B ^ d))`,
       - `res.totalRamOps ≤ (Q + 2 * (S * (Q * B ^ d))) * (Q * B ^ d + C0)`! -/
theorem theorem_bounded_split_cascade_width_bound
    (dag : List DAGGate) (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs)
    (B d : Nat) (hB : d = 0 ∨ 2 ≤ B)
    (hdepth : ∀ v : Nat, v < dag.length → ∀ q ∈ qs,
      splitDepth dag (runDAGQueriesLog dag C0 emptyQueryState qs).state.actEdge v q.1 ≤ d) :
    let res := runDAGQueriesLog dag C0 emptyQueryState qs
    let W := qs.length * B ^ d
    OutputsSound dag qs res.outputs ∧
    (∀ v : Nat, v < dag.length → (res.state.cache v).length ≤ W) ∧
    maxWidth res.state.cache dag.length ≤ W ∧
    res.totalMisses ≤ dag.length * W ∧
    res.totalCalls ≤ qs.length + 2 * (dag.length * W) ∧
    res.totalRamOps ≤ (qs.length + 2 * (dag.length * W)) * (W + C0) := by
  dsimp only
  have heq := runDAGQueriesLog_eq_runDAGQueries dag C0 qs emptyQueryState
  have hsp := runDAGQueries_spec hwf C0 qs emptyCache hq (cacheSound_empty dag) cacheNoDup_empty
  have hper : ∀ v : Nat, v < dag.length →
      ((runDAGQueriesLog dag C0 emptyQueryState qs).state.cache v).length ≤ qs.length * B ^ d := by
    intro v hv
    have h1 := (theorem_exact_gate_width_conservation_and_necessary_condition dag hwf C0 qs hq v hv).2.2.2.1
    have h2 := sumRootPaths_le_of_splitDepth_le hwf
      (runDAGQueriesLog dag C0 emptyQueryState qs).state.actEdge v B d hB qs hq (hdepth v hv)
    exact Nat.le_trans h1 h2
  have hW : maxWidth (runDAGQueriesLog dag C0 emptyQueryState qs).state.cache dag.length ≤ qs.length * B ^ d :=
    maxWidth_le_of_all_le _ _ dag.length hper
  have hmiss : (runDAGQueriesLog dag C0 emptyQueryState qs).totalMisses ≤ dag.length * (qs.length * B ^ d) := by
    have hm := hsp.2.2.2.2.1
    dsimp only [emptyQueryState] at heq ⊢
    rw [← heq.2.2.1, ← heq.2.1, sumWidths_empty, Nat.add_zero] at hm
    rw [hm]
    exact Nat.le_trans (sumWidths_le_S_mul_maxWidth _ dag.length) (Nat.mul_le_mul_left dag.length hW)
  have hcalls : (runDAGQueriesLog dag C0 emptyQueryState qs).totalCalls ≤
      qs.length + 2 * (dag.length * (qs.length * B ^ d)) := by
    have hc := hsp.2.2.2.2.2.1
    dsimp only [emptyQueryState] at heq ⊢
    rw [← heq.2.2.2.1, ← heq.2.2.1] at hc
    dsimp only [emptyQueryState] at hmiss
    omega
  have hram : (runDAGQueriesLog dag C0 emptyQueryState qs).totalRamOps ≤
      (qs.length + 2 * (dag.length * (qs.length * B ^ d))) * (qs.length * B ^ d + C0) := by
    have hr := hsp.2.2.2.2.2.2
    dsimp only [emptyQueryState] at heq hcalls hW ⊢
    rw [← heq.2.2.2.2, ← heq.2.2.2.1, ← heq.2.1] at hr
    exact Nat.le_trans hr (Nat.mul_le_mul hcalls (by omega))
  refine ⟨?_, hper, hW, hmiss, hcalls, hram⟩
  rw [heq.1]; exact hsp.1

/-- Explicit `63C` uniform `DetPolyRAM` polynomial degree (`D = 75`) and parametric bound function. -/
def onlineGrandDeg63C : Nat := 75
def onlineGrandBound63C (C_grand n u W : Nat) : Nat :=
  C_grand * (n + u + W + 1) ^ onlineGrandDeg63C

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

/-- **HEADLINE THEOREM 3B (`theorem_bounded_split_depth_detPolyRAM_plugin` — 100% Choice-Free)**:
    Explicit plug-in of `Theorem 3A` into BOTH standalone `CompDAG` RAM complexity AND Sprint `63C`'s
    zero-oracle `DetPolyRAM` bound `onlineGrandBound63C C_grand n u W = C_grand * (n + u + W + 1) ^ 75`:
    1. **Constant Split-Cascade Depth (`d = O(1)`, including `d = 0` / `BF`-contracting `B = 1`)**:
       - `W_online ≤ Q * B ^ d` (`= O(n + u)`),
       - Standalone `CompDAG` RAM ops `≤ (B0 + 2 * B0^2 * B^d) * (B0 * B^d + B0) * (n + u + 1)^3`,
       - `63C` `DetPolyRAM` plug-in:
         `onlineGrandBound63C C_grand n u W_online ≤ C_grand * (B0 * B ^ d + 1) ^ 75 * (n + u + 1) ^ 75`!
    2. **Logarithmic Split-Cascade Depth (`d ≤ c * L` with `B ^ L ≤ n + u + 1`, `B ≥ 1`)**:
       - `W_online ≤ B0 * (n + u + 1) ^ (c + 1)` (`= poly(n + u)`!),
       - Standalone `CompDAG` RAM ops `≤ (B0 + 2 * B0^2) * (B0 + B0) * (n + u + 1) ^ (2 * c + 3)`,
       - `63C` `DetPolyRAM` plug-in:
         `onlineGrandBound63C C_grand n u W_online ≤ C_grand * (B0 + 1) ^ 75 * (n + u + 1) ^ (75 * (c + 1))`! -/
theorem theorem_bounded_split_depth_detPolyRAM_plugin
    (dag : List DAGGate) (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs)
    (n u B0 C_grand B d : Nat)
    (hS : dag.length ≤ B0 * (n + u + 1))
    (hQ : qs.length ≤ B0 * (n + u + 1))
    (hC0 : C0 ≤ B0 * (n + u + 1))
    (hB : d = 0 ∨ 2 ≤ B)
    (hdepth : ∀ v : Nat, v < dag.length → ∀ q ∈ qs,
      splitDepth dag (runDAGQueriesLog dag C0 emptyQueryState qs).state.actEdge v q.1 ≤ d) :
    let res := runDAGQueriesLog dag C0 emptyQueryState qs
    let W_online := maxWidth res.state.cache dag.length
    let N := n + u + 1
    -- (1) Constant-depth (`d = O(1)`) unconditional `DetPolyRAM` bound (degree 75 in `n + u + 1`)!
    (W_online ≤ B0 * B ^ d * N ∧
     res.totalMisses ≤ B0 * B0 * B ^ d * N ^ 2 ∧
     res.totalRamOps ≤ (B0 + 2 * B0 * B0 * B ^ d) * (B0 * B ^ d + B0) * N ^ 3 ∧
     onlineGrandBound63C C_grand n u W_online ≤ C_grand * (B0 * B ^ d + 1) ^ 75 * N ^ 75) ∧
    -- (2) Logarithmic-depth (`d ≤ c * L`, `B ^ L ≤ n + u + 1`) unconditional `DetPolyRAM` bound!
    (∀ c L : Nat, 1 ≤ B → d ≤ c * L → B ^ L ≤ N →
      W_online ≤ B0 * N ^ (c + 1) ∧
      res.totalMisses ≤ B0 * B0 * N ^ (c + 2) ∧
      res.totalRamOps ≤ (B0 + 2 * B0 * B0) * (B0 + B0) * N ^ (2 * c + 3) ∧
      onlineGrandBound63C C_grand n u W_online ≤ C_grand * (B0 + 1) ^ 75 * N ^ (75 * (c + 1))) := by
  dsimp only
  let res := runDAGQueriesLog dag C0 emptyQueryState qs
  let W_online := maxWidth res.state.cache dag.length
  let N := n + u + 1
  have hN_pos : 1 ≤ N := by dsimp only [N]; omega
  have h3a := theorem_bounded_split_cascade_width_bound dag hwf C0 qs hq B d hB hdepth
  have hW_q : W_online ≤ qs.length * B ^ d := h3a.2.2.1
  have hW_const : W_online ≤ B0 * B ^ d * N := by
    have h1 := Nat.le_trans hW_q (Nat.mul_le_mul_right (B ^ d) hQ)
    have h2 : B0 * N * B ^ d = B0 * B ^ d * N := by
      rw [Nat.mul_assoc, Nat.mul_comm N (B ^ d), ← Nat.mul_assoc]
    rw [h2] at h1; exact h1
  have hmiss_const : res.totalMisses ≤ B0 * B0 * B ^ d * N ^ 2 := by
    have h1 : res.totalMisses ≤ dag.length * (B0 * B ^ d * N) :=
      Nat.le_trans h3a.2.2.2.1 (Nat.mul_le_mul_left _ (by
        have := Nat.mul_le_mul_right (B ^ d) hQ
        have h2 : B0 * N * B ^ d = B0 * B ^ d * N := by rw [Nat.mul_assoc, Nat.mul_comm N (B ^ d), ← Nat.mul_assoc]
        rw [h2] at this; exact this))
    have h2 : dag.length * (B0 * B ^ d * N) ≤ (B0 * N) * (B0 * B ^ d * N) :=
      Nat.mul_le_mul_right _ hS
    have h3 : (B0 * N) * (B0 * B ^ d * N) = B0 * B0 * B ^ d * N ^ 2 := by
      have hN2 : N ^ 2 = N * N := by rw [Nat.pow_succ, Nat.pow_one]
      rw [hN2]
      calc
        (B0 * N) * (B0 * B ^ d * N)
            = B0 * (N * (B0 * B ^ d)) * N := by simp only [Nat.mul_assoc]
        _ = B0 * ((B0 * B ^ d) * N) * N := by rw [Nat.mul_comm N (B0 * B ^ d)]
        _ = B0 * B0 * B ^ d * (N * N) := by simp only [Nat.mul_assoc]
    rw [h3] at h2; exact Nat.le_trans h1 h2
  have hram_const : res.totalRamOps ≤ (B0 + 2 * B0 * B0 * B ^ d) * (B0 * B ^ d + B0) * N ^ 3 := by
    have hQ_le_N2 : qs.length ≤ B0 * N ^ 2 := by
      have hN_le : N ≤ N ^ 2 := by
        have hN2 : N ^ 2 = N * N := by rw [Nat.pow_succ, Nat.pow_one]
        rw [hN2]; simpa [Nat.mul_one] using Nat.mul_le_mul_left N hN_pos
      exact Nat.le_trans hQ (Nat.mul_le_mul_left B0 hN_le)
    have hSW_le : dag.length * (qs.length * B ^ d) ≤ B0 * B0 * B ^ d * N ^ 2 := by
      have h1 : qs.length * B ^ d ≤ B0 * B ^ d * N := by
        have := Nat.mul_le_mul_right (B ^ d) hQ
        have h2 : B0 * N * B ^ d = B0 * B ^ d * N := by rw [Nat.mul_assoc, Nat.mul_comm N (B ^ d), ← Nat.mul_assoc]
        rw [h2] at this; exact this
      have h2 := Nat.mul_le_mul hS h1
      have h3 : (B0 * N) * (B0 * B ^ d * N) = B0 * B0 * B ^ d * N ^ 2 := by
        have hN2 : N ^ 2 = N * N := by rw [Nat.pow_succ, Nat.pow_one]
        rw [hN2]
        calc
          (B0 * N) * (B0 * B ^ d * N)
              = B0 * (N * (B0 * B ^ d)) * N := by simp only [Nat.mul_assoc]
          _ = B0 * ((B0 * B ^ d) * N) * N := by rw [Nat.mul_comm N (B0 * B ^ d)]
          _ = B0 * B0 * B ^ d * (N * N) := by simp only [Nat.mul_assoc]
      rw [h3] at h2; exact h2
    have hcalls_le : qs.length + 2 * (dag.length * (qs.length * B ^ d)) ≤
        (B0 + 2 * B0 * B0 * B ^ d) * N ^ 2 := by
      rw [Nat.add_mul]
      have h2 : 2 * (dag.length * (qs.length * B ^ d)) ≤ 2 * (B0 * B0 * B ^ d * N ^ 2) :=
        Nat.mul_le_mul_left 2 hSW_le
      have heq2 : 2 * (B0 * B0 * B ^ d * N ^ 2) = 2 * B0 * B0 * B ^ d * N ^ 2 := by simp only [Nat.mul_assoc]
      rw [heq2] at h2; omega
    have hfact2 : qs.length * B ^ d + C0 ≤ (B0 * B ^ d + B0) * N := by
      have h1 : qs.length * B ^ d ≤ B0 * B ^ d * N := by
        have := Nat.mul_le_mul_right (B ^ d) hQ
        have h2 : B0 * N * B ^ d = B0 * B ^ d * N := by rw [Nat.mul_assoc, Nat.mul_comm N (B ^ d), ← Nat.mul_assoc]
        rw [h2] at this; exact this
      rw [Nat.add_mul]; dsimp only [N] at h1 ⊢; omega
    have hmul := Nat.le_trans h3a.2.2.2.2.2 (Nat.mul_le_mul hcalls_le hfact2)
    have hN3 : (B0 + 2 * B0 * B0 * B ^ d) * N ^ 2 * ((B0 * B ^ d + B0) * N) =
               (B0 + 2 * B0 * B0 * B ^ d) * (B0 * B ^ d + B0) * N ^ 3 := by
      have hN3e : N ^ 3 = N ^ 2 * N := by rw [Nat.pow_succ]
      rw [hN3e]
      calc
        (B0 + 2 * B0 * B0 * B ^ d) * N ^ 2 * ((B0 * B ^ d + B0) * N)
            = (B0 + 2 * B0 * B0 * B ^ d) * (N ^ 2 * (B0 * B ^ d + B0)) * N := by simp only [Nat.mul_assoc]
        _ = (B0 + 2 * B0 * B0 * B ^ d) * ((B0 * B ^ d + B0) * N ^ 2) * N := by rw [Nat.mul_comm (N ^ 2)]
        _ = (B0 + 2 * B0 * B0 * B ^ d) * (B0 * B ^ d + B0) * (N ^ 2 * N) := by simp only [Nat.mul_assoc]
    rw [hN3] at hmul; exact hmul
  have h63c_const : onlineGrandBound63C C_grand n u W_online ≤ C_grand * (B0 * B ^ d + 1) ^ 75 * N ^ 75 := by
    unfold onlineGrandBound63C onlineGrandDeg63C
    have hbase : n + u + W_online + 1 ≤ (B0 * B ^ d + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hW_const ⊢; omega
    have hpow := Nat.mul_le_mul_left C_grand (nat_pow_mono_base (k := 75) hbase)
    rw [nat_mul_pow_eq, ← Nat.mul_assoc] at hpow; exact hpow
  refine ⟨⟨hW_const, hmiss_const, hram_const, h63c_const⟩, fun c L hB1 hd_le hBL => ?_⟩
  -- Logarithmic depth `d ≤ c * L`, `B ^ L ≤ N` → `B ^ d ≤ N ^ c`!
  have hBd_le : B ^ d ≤ N ^ c := by
    have h1 : B ^ d ≤ B ^ (c * L) := nat_pow_mono_exp hB1 hd_le
    have h2 : B ^ (c * L) = (B ^ L) ^ c := by rw [Nat.mul_comm c L, nat_pow_mul_eq]
    rw [h2] at h1
    exact Nat.le_trans h1 (nat_pow_mono_base hBL)
  have hNc_pos : 1 ≤ N ^ c := Nat.one_le_pow c N (by omega)
  have hW_log : W_online ≤ B0 * N ^ (c + 1) := by
    have h1 := Nat.le_trans hW_const (Nat.mul_le_mul_right N (Nat.mul_le_mul_left B0 hBd_le))
    have h2 : B0 * N ^ c * N = B0 * N ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h2] at h1; exact h1
  have hmiss_log : res.totalMisses ≤ B0 * B0 * N ^ (c + 2) := by
    have h1 := Nat.le_trans hmiss_const (Nat.mul_le_mul_right (N ^ 2) (Nat.mul_le_mul_left (B0 * B0) hBd_le))
    have h2 : B0 * B0 * N ^ c * N ^ 2 = B0 * B0 * N ^ (c + 2) := by rw [Nat.pow_add, Nat.mul_assoc]
    rw [h2] at h1; exact h1
  have hram_log : res.totalRamOps ≤ (B0 + 2 * B0 * B0) * (B0 + B0) * N ^ (2 * c + 3) := by
    have h1 : B0 + 2 * B0 * B0 * B ^ d ≤ (B0 + 2 * B0 * B0) * N ^ c := by
      rw [Nat.add_mul]
      have ha : B0 ≤ B0 * N ^ c := by simpa [Nat.mul_one] using Nat.mul_le_mul_left B0 hNc_pos
      have hb : 2 * B0 * B0 * B ^ d ≤ 2 * B0 * B0 * N ^ c := Nat.mul_le_mul_left (2 * B0 * B0) hBd_le
      omega
    have h2 : B0 * B ^ d + B0 ≤ (B0 + B0) * N ^ c := by
      rw [Nat.add_mul]
      have ha : B0 * B ^ d ≤ B0 * N ^ c := Nat.mul_le_mul_left B0 hBd_le
      have hb : B0 ≤ B0 * N ^ c := by simpa [Nat.mul_one] using Nat.mul_le_mul_left B0 hNc_pos
      omega
    have h3 := Nat.le_trans hram_const (Nat.mul_le_mul_right (N ^ 3) (Nat.mul_le_mul h1 h2))
    have hpow : (B0 + 2 * B0 * B0) * N ^ c * ((B0 + B0) * N ^ c) * N ^ 3 =
                (B0 + 2 * B0 * B0) * (B0 + B0) * N ^ (2 * c + 3) := by
      have h2c : N ^ (2 * c + 3) = N ^ c * N ^ c * N ^ 3 := by
        have heq : 2 * c = c + c := by omega
        rw [Nat.pow_add, heq, Nat.pow_add]
      rw [h2c]
      calc
        (B0 + 2 * B0 * B0) * N ^ c * ((B0 + B0) * N ^ c) * N ^ 3
            = (B0 + 2 * B0 * B0) * (N ^ c * (B0 + B0)) * N ^ c * N ^ 3 := by simp only [Nat.mul_assoc]
        _ = (B0 + 2 * B0 * B0) * ((B0 + B0) * N ^ c) * N ^ c * N ^ 3 := by rw [Nat.mul_comm (N ^ c)]
        _ = (B0 + 2 * B0 * B0) * (B0 + B0) * (N ^ c * N ^ c * N ^ 3) := by simp only [Nat.mul_assoc]
    rw [hpow] at h3; exact h3
  have h63c_log : onlineGrandBound63C C_grand n u W_online ≤ C_grand * (B0 + 1) ^ 75 * N ^ (75 * (c + 1)) := by
    unfold onlineGrandBound63C onlineGrandDeg63C
    have hN_le : N ≤ N ^ (c + 1) := by
      rw [Nat.pow_succ]; simpa [Nat.one_mul] using Nat.mul_le_mul_right N hNc_pos
    have hbase : n + u + W_online + 1 ≤ (B0 + 1) * N ^ (c + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hN_le hW_log ⊢; omega
    have hpow := Nat.mul_le_mul_left C_grand (nat_pow_mono_base (k := 75) hbase)
    rw [nat_mul_pow_eq, ← nat_pow_mul_eq, Nat.mul_comm (c + 1) 75, ← Nat.mul_assoc] at hpow
    exact hpow
  exact ⟨hW_log, hmiss_log, hram_log, h63c_log⟩

-- =============================================================================
-- `BF`-Firewall Shell Collapse (`Theorem 3C`): Wrapping ANY Arbitrary Sub-DAG
-- (Including `CascadingSplitDAG k`!) in `.bfBridge root` Collapses ALL Queries
-- in `(0, 1]` to `W_max ≤ 1`, `W(sub-DAG) = 0`, `splitDepth = 0`, `totalMisses ≤ 1`!
-- =============================================================================

def wrapBFFirewall (dag : List DAGGate) (root : Nat) : List DAGGate :=
  dag ++ [.bfBridge root]

theorem wrapBFFirewall_length (dag : List DAGGate) (root : Nat) :
    (wrapBFFirewall dag root).length = dag.length + 1 := by
  unfold wrapBFFirewall; simp

theorem wrapBFFirewall_wf {dag : List DAGGate} (hwf : DAGWF dag) {root : Nat} (hroot : root < dag.length) :
    DAGWF (wrapBFFirewall dag root) := by
  intro i hi
  rw [wrapBFFirewall_length] at hi
  unfold wrapBFFirewall
  by_cases hlt : i < dag.length
  · rw [list_getD_append_left dag [.bfBridge root] i .id hlt]
    exact hwf i hlt
  · have heq : i = dag.length := by omega
    subst heq
    rw [list_getD_append_right dag [.bfBridge root] dag.length .id (Nat.le_refl _), Nat.sub_self]
    exact hroot

def QueriesInUnitCell (bfGate : Nat) : List (Nat × Dyad) → Prop
  | [] => True
  | (v, x) :: rest => v = bfGate ∧ Dyad.Lt Dyad.zero x ∧ Dyad.Le x Dyad.one ∧ QueriesInUnitCell bfGate rest

theorem queriesInUnitCell_valid {bfGate : Nat} :
    ∀ qs : List (Nat × Dyad), QueriesInUnitCell bfGate qs → QueriesValid (bfGate + 1) qs
  | [], _ => trivial
  | (_, _) :: rest, ⟨hv, hx0, _, hrest⟩ => ⟨by omega, hx0, queriesInUnitCell_valid rest hrest⟩

private theorem bfFirewall_run_inv (dag : List DAGGate) (root C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : QueryState),
      QueriesInUnitCell dag.length qs →
      (st.cache dag.length = [] ∨ st.cache dag.length = [MergedBitPiece.pieceBFFirewall]) →
      (∀ v, v < dag.length → st.cache v = []) →
      (∀ p c, st.actEdge p c = false) →
      let bfDag := wrapBFFirewall dag root
      let res := runDAGQueriesLog bfDag C0 st qs
      (res.state.cache dag.length = [] ∨ res.state.cache dag.length = [MergedBitPiece.pieceBFFirewall]) ∧
      (∀ v, v < dag.length → res.state.cache v = []) ∧
      (∀ p c, res.state.actEdge p c = false) ∧
      res.totalMisses ≤ (if st.cache dag.length = [] then 1 else 0) ∧
      res.totalCalls = qs.length ∧
      res.totalRamOps ≤ qs.length * (1 + C0) := by
  intro qs
  induction qs with
  | nil =>
    intro st _ hbf hsub hedge
    dsimp only [runDAGQueriesLog, List.length_nil]
    exact ⟨hbf, hsub, hedge, Nat.zero_le _, rfl, Nat.zero_le _⟩
  | cons q rest ih =>
    rcases q with ⟨v, x⟩
    intro st ⟨hv, hx0, hx1, hrest⟩ hbf hsub hedge
    subst hv
    have hget : (wrapBFFirewall dag root).getD dag.length .id = .bfBridge root := by
      unfold wrapBFFirewall
      rw [list_getD_append_right dag [.bfBridge root] dag.length .id (Nat.le_refl _), Nat.sub_self]; rfl
    have hleb : Dyad.leb x Dyad.one = true := Dyad.leb_true_iff.mpr hx1
    have hindom : MergedBitPiece.pieceBFFirewall.inDomBool x = true :=
      (MergedBitPiece.pieceBFFirewall.inDomBool_true_iff x).mpr ⟨hx0, hx1⟩
    unfold runDAGQueriesLog; dsimp only
    cases hbf with
    | inl hempty =>
      have hstep : evalGateLog (wrapBFFirewall dag root) C0 (dag.length + 1) st dag.length x =
          ⟨MergedBitPiece.pieceBFFirewall, MergedBitPiece.pieceBFFirewall.apply x,
           insertCacheSt (recordPt st dag.length x) dag.length MergedBitPiece.pieceBFFirewall,
           1, 1, C0⟩ := by
        unfold evalGateLog; rw [hempty]; dsimp only [findCoveringPiece]
        rw [hget, hleb]; simp only [ite_true, List.length_nil, Nat.zero_add]
      rw [hstep]; dsimp only
      have hbf1 : (insertCacheSt (recordPt st dag.length x) dag.length MergedBitPiece.pieceBFFirewall).cache dag.length =
          [MergedBitPiece.pieceBFFirewall] := by
        unfold insertCacheSt recordPt insertAt; dsimp only; simp only [ite_true, hempty]
      have hsub1 : ∀ w, w < dag.length →
          (insertCacheSt (recordPt st dag.length x) dag.length MergedBitPiece.pieceBFFirewall).cache w = [] := by
        intro w hw; unfold insertCacheSt recordPt insertAt; dsimp only
        have hne : w ≠ dag.length := by omega
        simp only [hne, ite_false]; exact hsub w hw
      have hih := ih _ hrest (Or.inr hbf1) hsub1 hedge
      rw [hbf1] at hih
      have hne_nil : ([MergedBitPiece.pieceBFFirewall] : List MergedBitPiece) ≠ [] := by decide
      simp only [hne_nil, ite_false] at hih
      rcases hih with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
      · simp only [hempty, ite_true]; omega
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons, Nat.succ_mul]; omega
    | inr hfull =>
      have hstep : evalGateLog (wrapBFFirewall dag root) C0 (dag.length + 1) st dag.length x =
          ⟨MergedBitPiece.pieceBFFirewall, MergedBitPiece.pieceBFFirewall.apply x,
           recordPt st dag.length x, 0, 1, 1 + C0⟩ := by
        unfold evalGateLog; rw [hfull]; dsimp only [findCoveringPiece]
        rw [hindom]; simp only [ite_true, List.length_cons, List.length_nil, Nat.zero_add]
      rw [hstep]; dsimp only
      have hih := ih (recordPt st dag.length x) hrest (Or.inr hfull) hsub hedge
      rcases hih with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
      · simp only [recordPt, hfull] at h4 ⊢; omega
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons, Nat.succ_mul]; omega

/-- **HEADLINE THEOREM 3C (`theorem_bfFirewall_collapses_arbitrary_subdag` — 100% Choice-Free)**:
    Wrapping ANY well-formed `CompDAG` `dag` (even one with exponential `2^k` internal splitting!)
    in a single `BF`-firewall bridge gate `.bfBridge root` (`bfGate := dag.length`) collapses EVERY
    batch of `Q` queries in `(0, 1]` to:
    1. `DAGWF (wrapBFFirewall dag root)` & exact `OutputsSound`;
    2. `∀ p c, res.state.actEdge p c = false` (ZERO internal edges ever activated — firewall stays sealed!);
    3. `∀ v < dag.length, (res.state.cache v).length = 0` (`W_online = 0` on EVERY internal gate!);
    4. `(res.state.cache dag.length).length ≤ 1` and `maxWidth ≤ 1 ≤ 2`;
    5. `∀ v < dag.length + 1, ∀ q ∈ qs, splitDepth (wrapBFFirewall dag root) res.state.actEdge v q.1 = 0`;
    6. `res.totalMisses ≤ 1`, `res.totalCalls = qs.length`, and `res.totalRamOps ≤ qs.length * (1 + C0)`! -/
theorem theorem_bfFirewall_collapses_arbitrary_subdag
    (dag : List DAGGate) (hwf : DAGWF dag) (root : Nat) (hroot : root < dag.length) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hunit : QueriesInUnitCell dag.length qs) :
    let bfDag := wrapBFFirewall dag root
    let res := runDAGQueriesLog bfDag C0 emptyQueryState qs
    DAGWF bfDag ∧
    OutputsSound bfDag qs res.outputs ∧
    (∀ p c, res.state.actEdge p c = false) ∧
    (∀ v, v < dag.length → (res.state.cache v).length = 0) ∧
    (res.state.cache dag.length).length ≤ 1 ∧
    maxWidth res.state.cache bfDag.length ≤ 1 ∧
    (∀ v, v < bfDag.length → ∀ q ∈ qs, splitDepth bfDag res.state.actEdge v q.1 = 0) ∧
    res.totalMisses ≤ 1 ∧
    res.totalCalls = qs.length ∧
    res.totalRamOps ≤ qs.length * (1 + C0) := by
  dsimp only
  let bfDag := wrapBFFirewall dag root
  have hwf_bf : DAGWF bfDag := wrapBFFirewall_wf hwf hroot
  have hlen_bf : bfDag.length = dag.length + 1 := wrapBFFirewall_length dag root
  have hq : QueriesValid bfDag.length qs := by rw [hlen_bf]; exact queriesInUnitCell_valid qs hunit
  have heq := runDAGQueriesLog_eq_runDAGQueries bfDag C0 qs emptyQueryState
  have hsp := runDAGQueries_spec hwf_bf C0 qs emptyCache hq (cacheSound_empty bfDag) cacheNoDup_empty
  have hinv := bfFirewall_run_inv dag root C0 qs emptyQueryState hunit
    (Or.inl rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  rcases hinv with ⟨hbf_c, hsub_c, hedge, hmiss, hcalls, hram⟩
  have hbf_len : ((runDAGQueriesLog bfDag C0 emptyQueryState qs).state.cache dag.length).length ≤ 1 := by
    cases hbf_c with
    | inl h0 => rw [h0]; exact Nat.zero_le 1
    | inr h1 => rw [h1]; exact Nat.le_refl 1
  have hsub_len : ∀ v, v < dag.length → ((runDAGQueriesLog bfDag C0 emptyQueryState qs).state.cache v).length = 0 := by
    intro v hv; rw [hsub_c v hv]; rfl
  have hmax : maxWidth (runDAGQueriesLog bfDag C0 emptyQueryState qs).state.cache bfDag.length ≤ 1 := by
    apply maxWidth_le_of_all_le
    intro v hv; rw [hlen_bf] at hv
    by_cases hlt : v < dag.length
    · rw [hsub_len v hlt]; exact Nat.zero_le 1
    · have he : v = dag.length := by omega
      subst he; exact hbf_len
  have hsd0 : ∀ v, v < bfDag.length → ∀ q ∈ qs,
      splitDepth bfDag (runDAGQueriesLog bfDag C0 emptyQueryState qs).state.actEdge v q.1 = 0 := by
    intro v _ q _
    dsimp only [bfDag]
    unfold splitDepth splitDepthAux
    by_cases he : q.1 = v
    · simp [he]
    · by_cases hlt : q.1 < v
      · simp [he, hlt]
      · simp only [he, hlt, ite_false]
        cases (wrapBFFirewall dag root).getD q.1 .id with
        | id | genx | genX => rfl
        | lift u | bfBridge u | nbBridge u => dsimp only; rw [hedge]; simp
        | cat u w => dsimp only; rw [hedge, hedge]; simp
  refine ⟨hwf_bf, ?_, hedge, hsub_len, hbf_len, hmax, hsd0, ?_, hcalls, hram⟩
  · rw [heq.1]; exact hsp.1
  · dsimp only [emptyQueryState, emptyCache] at hmiss; simp only [ite_true] at hmiss; exact hmiss

/-- Direct Corollary: `BF`-firewall collapses our exponential `CascadingSplitDAG k` (`W = 2^k`)
    to `W_max ≤ 1` (`W(Comb_k) = 0`) across ANY number `Q` of queries in `(0, 1]`! -/
theorem theorem_bfFirewall_collapses_cascadingSplitDAG (k C0 : Nat)
    (qs : List (Nat × Dyad)) (hunit : QueriesInUnitCell (6 * k + 7) qs) :
    let bfDag := wrapBFFirewall (cascadingSplitDAG k) (iterGate k k)
    let res := runDAGQueriesLog bfDag C0 emptyQueryState qs
    DAGWF bfDag ∧
    OutputsSound bfDag qs res.outputs ∧
    (res.state.cache (combGate k k)).length = 0 ∧
    (res.state.cache (stepGate k)).length = 0 ∧
    maxWidth res.state.cache bfDag.length ≤ 1 ∧
    res.totalMisses ≤ 1 ∧
    res.totalCalls = qs.length := by
  have hlen := cascadingSplitDAG_length k
  have hunit' : QueriesInUnitCell (cascadingSplitDAG k).length qs := by rw [hlen]; exact hunit
  have hroot : iterGate k k < (cascadingSplitDAG k).length := by
    rw [hlen]; exact iterGate_lt_len k k (Nat.le_refl k)
  have h := theorem_bfFirewall_collapses_arbitrary_subdag (cascadingSplitDAG k) (cascadingSplitDAG_wf k)
    (iterGate k k) hroot C0 qs hunit'
  have hcomb_lt : combGate k k < (cascadingSplitDAG k).length := by
    rw [hlen]; exact Nat.lt_trans (combGate_le_stepGate k k (Nat.le_refl k)) (iterGate_lt_len k 0 (Nat.zero_le k))
  have hstep_lt : stepGate k < (cascadingSplitDAG k).length := by
    rw [hlen]; exact iterGate_lt_len k 0 (Nat.zero_le k)
  exact ⟨h.1, h.2.1, h.2.2.2.1 (combGate k k) hcomb_lt, h.2.2.2.1 (stepGate k) hstep_lt,
         h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

-- =============================================================================
-- SECTION 4: THEOREM 4 — Pure-Kernel Zero-Postulate (`∅`) `by decide` Witnesses
--            & Track 64B Grand Master Capstone
-- =============================================================================

/-- Pure-kernel executable witness checker for `CascadingSplitDAG k`:
    verifies `dag.length = 6k+7`, `W(Comb_k) = 2^k`, `W(Step_k) = 2^k`,
    exact `[1, 2, ..., 2^k]` `Iter` doubling ladder, `splitDepth = k`, and `pathsTo = 2^k`! -/
def checkCascadingSplitWitness (k : Nat) : Bool :=
  let dag := cascadingSplitDAG k
  let qs : List (Nat × Dyad) := [(iterGate k k, yPt 0)]
  let res := runDAGQueriesLog dag 4 emptyQueryState qs
  let combW := (res.state.cache (combGate k k)).length
  let stepW := (res.state.cache (stepGate k)).length
  let ladderOk := (List.range (k + 1)).all (fun j =>
    (res.state.cache (iterGate k j)).length == 2 ^ (k - j))
  let sd := splitDepth dag res.state.actEdge (combGate k k) (iterGate k k)
  let pt := pathsTo dag res.state.actEdge (combGate k k) (iterGate k k)
  (dag.length == 6 * k + 7) && (combW == 2 ^ k) && (stepW == 2 ^ k) &&
  ladderOk && (sd == k) && (pt == 2 ^ k)

/-- Pure-kernel executable witness checker for `BF`-firewall collapse on `CascadingSplitDAG k`
    with `8` distinct dyadic queries `1/8, 2/8, ..., 8/8` in `(0, 1]`. -/
def checkBFFirewallCollapseWitness (k : Nat) : Bool :=
  let dag := cascadingSplitDAG k
  let bfDag := wrapBFFirewall dag (iterGate k k)
  let g := dag.length
  let qs : List (Nat × Dyad) :=
    [(g, ⟨1, 3⟩), (g, ⟨2, 3⟩), (g, ⟨3, 3⟩), (g, ⟨4, 3⟩),
     (g, ⟨5, 3⟩), (g, ⟨6, 3⟩), (g, ⟨7, 3⟩), (g, ⟨8, 3⟩)]
  let res := runDAGQueriesLog bfDag 4 emptyQueryState qs
  (bfDag.length == 6 * k + 8) &&
  (maxWidth res.state.cache bfDag.length == 1) &&
  ((res.state.cache (combGate k k)).length == 0) &&
  ((res.state.cache (stepGate k)).length == 0) &&
  (res.state.actEdge g (iterGate k k) == false) &&
  (splitDepth bfDag res.state.actEdge (combGate k k) g == 0) &&
  (res.totalMisses == 1) && (res.totalCalls == 8)

/-- Pure-kernel executable witness checker for Theorem 1's logged conservation
    across ALL `6 * k + 7` gates of `CascadingSplitDAG k`. -/
def checkGateConservationWitness (k : Nat) : Bool :=
  let dag := cascadingSplitDAG k
  let qs : List (Nat × Dyad) := [(iterGate k k, yPt 0)]
  let res := runDAGQueriesLog dag 4 emptyQueryState qs
  (List.range dag.length).all (fun v =>
    let w := (res.state.cache v).length
    let inc := (res.state.incPts v).length
    let bound := rootCount qs v + sumParentWeightedWidths dag res.state.cache v dag.length
    let paths := sumRootPaths dag res.state.actEdge v qs
    (w ≤ inc) && (inc ≤ bound) && (w ≤ paths))

/-- Pure-kernel (`∅` postulates) witness: `CascadingSplitDAG 3` (`25` gates, `Q = 1`) achieves
    exact `W(Comb_3) = W(Step_3) = 8`, `Iter` ladder `[1, 2, 4, 8]`, `splitDepth = 3`, `pathsTo = 8`. -/
theorem witness_cascadingSplitDAG_k3_W8 : checkCascadingSplitWitness 3 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: `CascadingSplitDAG 4` (`31` gates, `Q = 1`) achieves
    exact `W(Comb_4) = W(Step_4) = 16`, `Iter` ladder `[1, 2, 4, 8, 16]`, `splitDepth = 4`, `pathsTo = 16`. -/
theorem witness_cascadingSplitDAG_k4_W16 : checkCascadingSplitWitness 4 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: `BF`-firewall collapses `CascadingSplitDAG 4` across `8`
    queries in `(0, 1]` to `W_max = 1 ≤ 2`, `W(Comb_4) = 0`, `splitDepth = 0`, `totalMisses = 1`. -/
theorem witness_bfFirewall_collapses_cascadingSplitDAG_k4 : checkBFFirewallCollapseWitness 4 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: Theorem 1 gate-by-gate conservation & path bound holds
    across ALL `25` gates of `CascadingSplitDAG 3`. -/
theorem witness_conservation_and_split_dichotomy_k3 : checkGateConservationWitness 3 = true := by decide +kernel

/-- **TRACK 64B GRAND MASTER CAPSTONE (`track64b_boss1_wonline_bf_cascading_siege_master` — 100% Choice-Free)**:
    Unifies the complete machine-verified Boss-1 `W_online(BF)` Query-Splitting Dichotomy:
    1. **Theorem 1 (Exact Gate Width Conservation & Necessary Condition)**:
       For ANY `DAGWF` `CompDAG`, ANY valid query batch `qs`, and ANY gate `v < S`:
       `W_online(v) ≤ (incPts v).length ≤ rootCount qs v + sumParentWeightedWidths`,
       canonical-piece bound `≤ min(..., F_v.length)`, active-path bound `≤ sumRootPaths`,
       and exact necessary condition `W_online(v) > Q * 2^d → ∃ q ∈ qs, splitDepth > d`;
    2. **Theorem 2 (Sharp Abstract Exponential Splitting Lower Bound)**:
       For EVERY `k : Nat`, pure Thompson-`F` `CascadingSplitDAG k` (`6k + 7` gates, `Q = 1`)
       realizes EXACT `W_online(Comb_k) = W_online(Step_k) = 2^k`, full `[1, 2, ..., 2^k]` ladder,
       and EXACT `splitDepth = k` & `pathsTo = 2^k`;
    3. **Theorem 3A + 3B (Bounded Split-Cascade Depth ⇒ Unconditional Polynomial `W_online` & `DetPolyRAM`)**:
       Both `d = O(1)` (including `d = 0` / `B = 1`) AND `d = O(log(n + u))` yield explicit polynomial
       bounds on `W_online`, `totalMisses`, `totalRamOps`, and `63C`'s `DetPolyRAM` `onlineGrandBound63C`;
    4. **Theorem 3C (`BF`-Firewall Shell Collapse)**:
       Wrapping ANY `CompDAG` (including `CascadingSplitDAG k`) in `.bfBridge root` collapses ALL
       queries in `(0, 1]` to `W_max ≤ 1`, `W(sub-DAG) = 0`, `splitDepth = 0`, `totalMisses ≤ 1`;
    5. **Theorem 4 (Pure-Kernel `∅` Witnesses)**:
       Executable `by decide +kernel` witnesses for `k = 3 → W = 8`, `k = 4 → W = 16`, `BF`-firewall collapse
       on `k = 4 → W_max = 1`, and full `25`-gate conservation check! -/
theorem track64b_boss1_wonline_bf_cascading_siege_master :
    -- (1) Theorem 1: Exact Gate Width Conservation & Necessary Condition
    (∀ (dag : List DAGGate), DAGWF dag → ∀ (C0 : Nat) (qs : List (Nat × Dyad)), QueriesValid dag.length qs →
      ∀ (v : Nat), v < dag.length →
        let res := runDAGQueriesLog dag C0 emptyQueryState qs
        (res.state.cache v).length ≤ (res.state.incPts v).length ∧
        (res.state.incPts v).length ≤ rootCount qs v + sumParentWeightedWidths dag res.state.cache v dag.length ∧
        (res.state.cache v).length ≤ sumRootPaths dag res.state.actEdge v qs ∧
        (∀ d : Nat, qs.length * 2 ^ d < (res.state.cache v).length →
          ∃ q ∈ qs, d < splitDepth dag res.state.actEdge v q.1)) ∧
    -- (2) Theorem 2: Sharp Abstract `CascadingSplitDAG k` → EXACT `W_online = 2^k` from `Q = 1`
    (∀ k C0 : Nat,
      let dag := cascadingSplitDAG k
      let qs : List (Nat × Dyad) := [(iterGate k k, yPt 0)]
      let res := runDAGQueriesLog dag C0 emptyQueryState qs
      DAGWF dag ∧ dag.length = 6 * k + 7 ∧ OutputsSound dag qs res.outputs ∧
      (res.state.cache (combGate k k)).length = 2 ^ k ∧
      (res.state.cache (stepGate k)).length = 2 ^ k ∧
      splitDepth dag res.state.actEdge (combGate k k) (iterGate k k) = k) ∧
    -- (3) Theorem 3A + 3B: Bounded Split-Cascade Depth ⇒ `W_online ≤ Q * B^d` & `DetPolyRAM` Plug-In
    (∀ (dag : List DAGGate), DAGWF dag → ∀ (C0 : Nat) (qs : List (Nat × Dyad)), QueriesValid dag.length qs →
      ∀ (n u B0 C_grand B d : Nat),
        dag.length ≤ B0 * (n + u + 1) → qs.length ≤ B0 * (n + u + 1) → C0 ≤ B0 * (n + u + 1) →
        (d = 0 ∨ 2 ≤ B) →
        (∀ v < dag.length, ∀ q ∈ qs, splitDepth dag (runDAGQueriesLog dag C0 emptyQueryState qs).state.actEdge v q.1 ≤ d) →
        let res := runDAGQueriesLog dag C0 emptyQueryState qs
        let W := maxWidth res.state.cache dag.length
        W ≤ qs.length * B ^ d ∧
        res.totalMisses ≤ dag.length * (qs.length * B ^ d) ∧
        onlineGrandBound63C C_grand n u W ≤ C_grand * (B0 * B ^ d + 1) ^ 75 * (n + u + 1) ^ 75 ∧
        (∀ c L : Nat, 1 ≤ B → d ≤ c * L → B ^ L ≤ n + u + 1 →
          onlineGrandBound63C C_grand n u W ≤ C_grand * (B0 + 1) ^ 75 * (n + u + 1) ^ (75 * (c + 1)))) ∧
    -- (4) Theorem 3C: `BF`-Firewall Shell Collapse on ANY Sub-DAG (Including `CascadingSplitDAG k`)
    (∀ (k C0 : Nat) (qs : List (Nat × Dyad)), QueriesInUnitCell (6 * k + 7) qs →
      let bfDag := wrapBFFirewall (cascadingSplitDAG k) (iterGate k k)
      let res := runDAGQueriesLog bfDag C0 emptyQueryState qs
      DAGWF bfDag ∧ OutputsSound bfDag qs res.outputs ∧
      (res.state.cache (combGate k k)).length = 0 ∧
      maxWidth res.state.cache bfDag.length ≤ 1 ∧
      res.totalMisses ≤ 1) ∧
    -- (5) Theorem 4: Pure-Kernel Zero-Postulate (`∅`) `by decide +kernel` Witnesses
    (checkCascadingSplitWitness 3 = true ∧
     checkCascadingSplitWitness 4 = true ∧
     checkBFFirewallCollapseWitness 4 = true ∧
     checkGateConservationWitness 3 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro dag hwf C0 qs hq v hv
    have h := theorem_exact_gate_width_conservation_and_necessary_condition dag hwf C0 qs hq v hv
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro k C0
    have h := theorem_cascadingSplitDAG_exponential_width k C0
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  · intro dag hwf C0 qs hq n u B0 C_grand B d hS hQ hC0 hB hdepth
    have h3a := theorem_bounded_split_cascade_width_bound dag hwf C0 qs hq B d hB hdepth
    have h3b := theorem_bounded_split_depth_detPolyRAM_plugin dag hwf C0 qs hq n u B0 C_grand B d hS hQ hC0 hB hdepth
    exact ⟨h3a.2.2.1, h3a.2.2.2.1, h3b.1.2.2.2, fun c L hB1 hd hBL => (h3b.2 c L hB1 hd hBL).2.2.2⟩
  · intro k C0 qs hunit
    have h := theorem_bfFirewall_collapses_cascadingSplitDAG k C0 qs hunit
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · exact ⟨witness_cascadingSplitDAG_k3_W8, witness_cascadingSplitDAG_k4_W16,
           witness_bfFirewall_collapses_cascadingSplitDAG_k4, witness_conservation_and_split_dichotomy_k3⟩

end S8S10.Boss1WOnlineBFCascadingSiege


