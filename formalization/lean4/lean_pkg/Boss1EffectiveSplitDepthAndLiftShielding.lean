/-!
# Sprint 65 — Track 65B (`s8s10-cdd101`):
# Boss-1 Effective Split Depth (`activeCrossDepth`), Lift-Shielded & BF-Contracted
# Diamond Collapse (`2^k` Static Paths vs `W_online ≤ 2`), & Direct `64C` Degree-7
# + Conjecture A Near-Linear Bridge

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens across code and comments
- 100% constructive and choice-free across every declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all pure-kernel `by decide +kernel` witnesses depend on zero foundational postulates).
-/

namespace S8S10.Boss1EffectiveSplitDepthAndLiftShielding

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
    rw [hc1] at h2
    rcases h2 with ⟨ho2, hc2, hm2, hcl2, hr2⟩
    rw [ho1, ho2, hc2, hm1, hm2, hcl1, hcl2, hr1, hr2]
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
-- SECTION 2: THEOREM 1 — `LiftShieldedDiamondDAG k` & `BFContractedDiamondDAG k`
--            Exponential Separation (`2^k` Static Paths vs `W_online ≤ 2`,
--            `activeCrossDepth = 0`, `totalMisses ≤ 2k + 3`)
-- =============================================================================

/-- `k`-stage Lift-Shielded Diamond `CompDAG` (`2 * k + 1` gates):
    - Gate `0`: `.genx` (non-linear Thompson-`F` leaf);
    - Stage `j` (`0 ≤ j < k`):
        gate `2 * j + 1`: `.lift (2 * j)` (monotone lift shift shielding `(0, 1]`)
        gate `2 * j + 2`: `.cat (2 * j + 1) (2 * j + 1)` (squaring diamond doubling static paths!).
    Root = `2 * k`, Leaf = `0`, exact static paths = `2 ^ k`, `staticDiamondDepth = k`. -/
def liftShieldedDiamondGate (i : Nat) : DAGGate :=
  if i = 0 then .genx
  else if i % 2 = 1 then .lift (i - 1)
  else .cat (i - 1) (i - 1)

def liftShieldedDiamondDAG (k : Nat) : List DAGGate :=
  buildList liftShieldedDiamondGate (2 * k + 1)

/-- `k`-stage `BF`-Contracted Diamond `CompDAG` (`2 * k + 1` gates):
    - Gate `0`: `.genX`;
    - Stage `j` (`0 ≤ j < k`):
        gate `2 * j + 1`: `.bfBridge (2 * j)` (`BF` contraction `x ↦ x/2` on `(0, 1]`)
        gate `2 * j + 2`: `.cat (2 * j + 1) (2 * j + 1)` (squaring diamond doubling static paths!).
    Root = `2 * k`, Leaf = `0`, exact static paths = `2 ^ k`, `staticDiamondDepth = k`. -/
def bfContractedDiamondGate (i : Nat) : DAGGate :=
  if i = 0 then .genX
  else if i % 2 = 1 then .bfBridge (i - 1)
  else .cat (i - 1) (i - 1)

def bfContractedDiamondDAG (k : Nat) : List DAGGate :=
  buildList bfContractedDiamondGate (2 * k + 1)

theorem liftShieldedDiamondDAG_length (k : Nat) : (liftShieldedDiamondDAG k).length = 2 * k + 1 :=
  buildList_length liftShieldedDiamondGate (2 * k + 1)

theorem bfContractedDiamondDAG_length (k : Nat) : (bfContractedDiamondDAG k).length = 2 * k + 1 :=
  buildList_length bfContractedDiamondGate (2 * k + 1)

theorem liftShieldedDiamondDAG_getD (k i : Nat) (hi : i < 2 * k + 1) :
    (liftShieldedDiamondDAG k).getD i .id = liftShieldedDiamondGate i :=
  buildList_getD liftShieldedDiamondGate .id (2 * k + 1) i hi

theorem bfContractedDiamondDAG_getD (k i : Nat) (hi : i < 2 * k + 1) :
    (bfContractedDiamondDAG k).getD i .id = bfContractedDiamondGate i :=
  buildList_getD bfContractedDiamondGate .id (2 * k + 1) i hi

theorem liftShieldedDiamondDAG_wf (k : Nat) : DAGWF (liftShieldedDiamondDAG k) := by
  intro i hi
  rw [liftShieldedDiamondDAG_length] at hi
  rw [liftShieldedDiamondDAG_getD k i hi]
  unfold liftShieldedDiamondGate
  by_cases h0 : i = 0
  · simp [h0]
  · simp only [h0, ite_false]
    by_cases h1 : i % 2 = 1
    · simp only [h1, ite_true]; omega
    · simp only [h1, ite_false]; exact ⟨by omega, by omega⟩

theorem bfContractedDiamondDAG_wf (k : Nat) : DAGWF (bfContractedDiamondDAG k) := by
  intro i hi
  rw [bfContractedDiamondDAG_length] at hi
  rw [bfContractedDiamondDAG_getD k i hi]
  unfold bfContractedDiamondGate
  by_cases h0 : i = 0
  · simp [h0]
  · simp only [h0, ite_false]
    by_cases h1 : i % 2 = 1
    · simp only [h1, ite_true]; omega
    · simp only [h1, ite_false]; exact ⟨by omega, by omega⟩

theorem liftShieldedDiamondDAG_gate_zero (k : Nat) :
    (liftShieldedDiamondDAG k).getD 0 .id = .genx := by
  rw [liftShieldedDiamondDAG_getD k 0 (by omega)]; rfl

theorem liftShieldedDiamondDAG_gate_odd (k j : Nat) (hj : j < k) :
    (liftShieldedDiamondDAG k).getD (2 * j + 1) .id = .lift (2 * j) := by
  rw [liftShieldedDiamondDAG_getD k (2 * j + 1) (by omega)]
  unfold liftShieldedDiamondGate
  rw [if_neg (by omega), if_pos (by omega)]; congr 1

theorem liftShieldedDiamondDAG_gate_even (k j : Nat) (hj : j < k) :
    (liftShieldedDiamondDAG k).getD (2 * j + 2) .id = .cat (2 * j + 1) (2 * j + 1) := by
  rw [liftShieldedDiamondDAG_getD k (2 * j + 2) (by omega)]
  unfold liftShieldedDiamondGate
  rw [if_neg (by omega), if_neg (by omega)]; congr 1

theorem bfContractedDiamondDAG_gate_zero (k : Nat) :
    (bfContractedDiamondDAG k).getD 0 .id = .genX := by
  rw [bfContractedDiamondDAG_getD k 0 (by omega)]; rfl

theorem bfContractedDiamondDAG_gate_odd (k j : Nat) (hj : j < k) :
    (bfContractedDiamondDAG k).getD (2 * j + 1) .id = .bfBridge (2 * j) := by
  rw [bfContractedDiamondDAG_getD k (2 * j + 1) (by omega)]
  unfold bfContractedDiamondGate
  rw [if_neg (by omega), if_pos (by omega)]; congr 1

theorem bfContractedDiamondDAG_gate_even (k j : Nat) (hj : j < k) :
    (bfContractedDiamondDAG k).getD (2 * j + 2) .id = .cat (2 * j + 1) (2 * j + 1) := by
  rw [bfContractedDiamondDAG_getD k (2 * j + 2) (by omega)]
  unfold bfContractedDiamondGate
  rw [if_neg (by omega), if_neg (by omega)]; congr 1

/-- Exact static path count `2 ^ k` & `staticDiamondDepth = k` for `liftShieldedDiamondDAG k`! -/
theorem liftShieldedDiamondDAG_staticPaths_and_depth (k : Nat) :
    ∀ j : Nat, j ≤ k →
      staticPathsTo (liftShieldedDiamondDAG k) 0 (2 * j) = 2 ^ j ∧
      staticDiamondDepth (liftShieldedDiamondDAG k) 0 (2 * j) = j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro hmk
    have hwf := liftShieldedDiamondDAG_wf k
    have hlen := liftShieldedDiamondDAG_length k
    rcases ih (by omega) with ⟨ihp, ihd⟩
    have hg_odd := liftShieldedDiamondDAG_gate_odd k m (by omega)
    have hg_ev := liftShieldedDiamondDAG_gate_even k m (by omega)
    have hst_odd : staticEdge (liftShieldedDiamondDAG k) (2 * m + 1) false (2 * m) = true := by
      unfold staticEdge; rw [hg_odd]; exact nat_beq_self (2 * m)
    have hst_evL : staticEdge (liftShieldedDiamondDAG k) (2 * m + 2) false (2 * m + 1) = true := by
      unfold staticEdge; rw [hg_ev]; simp only [Bool.false_eq_true, ite_false]; exact nat_beq_self (2 * m + 1)
    have hst_evR : staticEdge (liftShieldedDiamondDAG k) (2 * m + 2) true (2 * m + 1) = true := by
      unfold staticEdge; rw [hg_ev]; simp only [ite_true]; exact nat_beq_self (2 * m + 1)
    have hp_odd : staticPathsTo (liftShieldedDiamondDAG k) 0 (2 * m + 1) = 2 ^ m := by
      unfold staticPathsTo branchPathsTo branchPathsToAux
      simp only [show 2 * m + 1 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_odd, hst_odd, ite_true]
      rw [branchPathsTo_eq_of_lt_fuel hwf _ (by rw [hlen]; omega) (by omega)]
      exact ihp
    have hd_odd : staticDiamondDepth (liftShieldedDiamondDAG k) 0 (2 * m + 1) = m := by
      unfold staticDiamondDepth branchSplitDepth branchSplitDepthAux
      simp only [show 2 * m + 1 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_odd, hst_odd, ite_true]
      rw [branchSplitDepth_eq_of_lt_fuel hwf _ (by rw [hlen]; omega) (by omega)]
      exact ihd
    have h2pos : 0 < 2 ^ m := Nat.one_le_pow m 2 (by decide)
    constructor
    · unfold staticPathsTo branchPathsTo branchPathsToAux
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2m2]
      simp only [show 2 * m + 2 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_ev, hst_evL, hst_evR, ite_true]
      rw [branchPathsTo_eq_of_lt_fuel hwf _ (by rw [hlen]; omega) (by omega)]
      change staticPathsTo (liftShieldedDiamondDAG k) 0 (2 * m + 1) +
             staticPathsTo (liftShieldedDiamondDAG k) 0 (2 * m + 1) = 2 ^ (m + 1)
      rw [hp_odd, Nat.pow_succ]; omega
    · unfold staticDiamondDepth branchSplitDepth branchSplitDepthAux
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2m2]
      simp only [show 2 * m + 2 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_ev, hst_evL, hst_evR, ite_true]
      rw [branchPathsTo_eq_of_lt_fuel hwf _ (by rw [hlen]; omega) (by omega)]
      rw [branchSplitDepth_eq_of_lt_fuel hwf _ (by rw [hlen]; omega) (by omega)]
      change (if staticPathsTo (liftShieldedDiamondDAG k) 0 (2 * m + 1) > 0 &&
                 staticPathsTo (liftShieldedDiamondDAG k) 0 (2 * m + 1) > 0
              then 1 + Nat.max (staticDiamondDepth (liftShieldedDiamondDAG k) 0 (2 * m + 1))
                               (staticDiamondDepth (liftShieldedDiamondDAG k) 0 (2 * m + 1))
              else _) = m + 1
      rw [hp_odd, hd_odd]
      simp only [h2pos, decide_true, Bool.and_self, ite_true, Nat.max_self]; omega

/-- Exact static path count `2 ^ k` & `staticDiamondDepth = k` for `bfContractedDiamondDAG k`! -/
theorem bfContractedDiamondDAG_staticPaths_and_depth (k : Nat) :
    ∀ j : Nat, j ≤ k →
      staticPathsTo (bfContractedDiamondDAG k) 0 (2 * j) = 2 ^ j ∧
      staticDiamondDepth (bfContractedDiamondDAG k) 0 (2 * j) = j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro hmk
    have hwf := bfContractedDiamondDAG_wf k
    have hlen := bfContractedDiamondDAG_length k
    rcases ih (by omega) with ⟨ihp, ihd⟩
    have hg_odd := bfContractedDiamondDAG_gate_odd k m (by omega)
    have hg_ev := bfContractedDiamondDAG_gate_even k m (by omega)
    have hst_odd : staticEdge (bfContractedDiamondDAG k) (2 * m + 1) false (2 * m) = true := by
      unfold staticEdge; rw [hg_odd]; exact nat_beq_self (2 * m)
    have hst_evL : staticEdge (bfContractedDiamondDAG k) (2 * m + 2) false (2 * m + 1) = true := by
      unfold staticEdge; rw [hg_ev]; simp only [Bool.false_eq_true, ite_false]; exact nat_beq_self (2 * m + 1)
    have hst_evR : staticEdge (bfContractedDiamondDAG k) (2 * m + 2) true (2 * m + 1) = true := by
      unfold staticEdge; rw [hg_ev]; simp only [ite_true]; exact nat_beq_self (2 * m + 1)
    have hp_odd : staticPathsTo (bfContractedDiamondDAG k) 0 (2 * m + 1) = 2 ^ m := by
      unfold staticPathsTo branchPathsTo branchPathsToAux
      simp only [show 2 * m + 1 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_odd, hst_odd, ite_true]
      rw [branchPathsTo_eq_of_lt_fuel hwf _ (by rw [hlen]; omega) (by omega)]
      exact ihp
    have hd_odd : staticDiamondDepth (bfContractedDiamondDAG k) 0 (2 * m + 1) = m := by
      unfold staticDiamondDepth branchSplitDepth branchSplitDepthAux
      simp only [show 2 * m + 1 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_odd, hst_odd, ite_true]
      rw [branchSplitDepth_eq_of_lt_fuel hwf _ (by rw [hlen]; omega) (by omega)]
      exact ihd
    have h2pos : 0 < 2 ^ m := Nat.one_le_pow m 2 (by decide)
    constructor
    · unfold staticPathsTo branchPathsTo branchPathsToAux
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2m2]
      simp only [show 2 * m + 2 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_ev, hst_evL, hst_evR, ite_true]
      rw [branchPathsTo_eq_of_lt_fuel hwf _ (by rw [hlen]; omega) (by omega)]
      change staticPathsTo (bfContractedDiamondDAG k) 0 (2 * m + 1) +
             staticPathsTo (bfContractedDiamondDAG k) 0 (2 * m + 1) = 2 ^ (m + 1)
      rw [hp_odd, Nat.pow_succ]; omega
    · unfold staticDiamondDepth branchSplitDepth branchSplitDepthAux
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2m2]
      simp only [show 2 * m + 2 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_ev, hst_evL, hst_evR, ite_true]
      rw [branchPathsTo_eq_of_lt_fuel hwf _ (by rw [hlen]; omega) (by omega)]
      rw [branchSplitDepth_eq_of_lt_fuel hwf _ (by rw [hlen]; omega) (by omega)]
      change (if staticPathsTo (bfContractedDiamondDAG k) 0 (2 * m + 1) > 0 &&
                 staticPathsTo (bfContractedDiamondDAG k) 0 (2 * m + 1) > 0
              then 1 + Nat.max (staticDiamondDepth (bfContractedDiamondDAG k) 0 (2 * m + 1))
                               (staticDiamondDepth (bfContractedDiamondDAG k) 0 (2 * m + 1))
              else _) = m + 1
      rw [hp_odd, hd_odd]
      simp only [h2pos, decide_true, Bool.and_self, ite_true, Nat.max_self]; omega

-- Canonical piece algebra for `LiftShieldedDiamondDAG k` & `BFContractedDiamondDAG k`!
private theorem liftPiece_apply_eqv (pu : MergedBitPiece) {x : Dyad}
    (hx1 : Dyad.Lt Dyad.one x) (hdom : pu.InDom (Dyad.subOne x)) :
    Dyad.Eqv ((MergedBitPiece.liftPiece pu).apply x) (Dyad.addOne (pu.apply (Dyad.subOne x))) := by
  let h : DyadHomeo := ⟨pu.apply, fun heq => pu.apply_congr heq⟩
  have hs : pu.Sound h := fun _ _ => Dyad.eqv_refl _
  have h1 := MergedBitPiece.liftPiece_sound hs x ((MergedBitPiece.liftPiece_inDom_iff pu x).mpr ⟨hx1, hdom⟩)
  have h2 := DyadHomeo.lift_of_gt_one h hx1
  exact Dyad.eqv_trans (Dyad.eqv_symm h1) h2

private theorem dyad_ofNat_lt_subOne_iff (n : Nat) (x : Dyad) :
    Dyad.Lt (Dyad.ofNat n) (Dyad.subOne x) ↔ Dyad.Lt (Dyad.ofNat (n + 1)) x := by
  unfold Dyad.Lt Dyad.ofNat Dyad.subOne; dsimp only
  simp only [Int.pow_zero, Int.mul_one]
  have hadd : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [hadd, Int.add_mul, Int.one_mul]
  exact ⟨fun h => by omega, fun h => by omega⟩

private theorem dyad_ofNat_lt_addOne {n : Nat} {y : Dyad} (h : Dyad.Lt (Dyad.ofNat n) y) :
    Dyad.Lt (Dyad.ofNat (n + 1)) (Dyad.addOne y) := by
  unfold Dyad.Lt Dyad.ofNat at h; unfold Dyad.Lt Dyad.ofNat Dyad.addOne; dsimp only at h ⊢
  simp only [Int.pow_zero, Int.mul_one] at h ⊢
  have hadd : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [hadd, Int.add_mul, Int.one_mul]; omega

private theorem dyad_one_lt_of_ofNat_succ_lt {n : Nat} {x : Dyad} (h : Dyad.Lt (Dyad.ofNat (n + 1)) x) :
    Dyad.Lt Dyad.one x := by
  unfold Dyad.Lt Dyad.ofNat at h; unfold Dyad.Lt Dyad.one; dsimp only at h ⊢
  simp only [Int.pow_zero, Int.mul_one, Int.one_mul] at h ⊢
  have hge : (1 : Int) ≤ ((n + 1 : Nat) : Int) := by omega
  have hpos := Dyad.pow2_pos_int x.exp
  have hm := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hpos)
  rw [Int.one_mul] at hm; omega

private theorem dyad_zero_lt_of_one_lt {x : Dyad} (h : Dyad.Lt Dyad.one x) : Dyad.Lt Dyad.zero x :=
  Dyad.lt_trans (by unfold Dyad.Lt Dyad.zero Dyad.one; decide) h

def lowRootPiece : MergedBitPiece :=
  MergedBitPiece.comp MergedBitPiece.pieceLiftLow MergedBitPiece.pieceLiftLow

def bfLowRootPiece : MergedBitPiece :=
  MergedBitPiece.comp MergedBitPiece.pieceBFFirewall MergedBitPiece.pieceBFFirewall

def hiStagePiece : Nat → MergedBitPiece
  | 0 => MergedBitPiece.pieceGenxHigh
  | j + 1 =>
    let lp := MergedBitPiece.liftPiece (hiStagePiece j)
    MergedBitPiece.comp lp lp

def hiLiftPiece (j : Nat) : MergedBitPiece :=
  MergedBitPiece.liftPiece (hiStagePiece j)

theorem lowRootPiece_inDom_iff (x : Dyad) :
    lowRootPiece.InDom x ↔ Dyad.Lt Dyad.zero x ∧ Dyad.Le x Dyad.one := by
  unfold lowRootPiece
  rw [MergedBitPiece.comp_inDom_iff]
  have hid : Dyad.Eqv (MergedBitPiece.pieceLiftLow.apply x) x := by
    have h1 := MergedBitPiece.pieceLiftLow.apply_eqv_std x
    dsimp only [MergedBitPiece.pieceLiftLow] at h1
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x))
  rw [MergedBitPiece.inDom_congr MergedBitPiece.pieceLiftLow hid]
  unfold MergedBitPiece.InDom MergedBitPiece.pieceLiftLow; dsimp only
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h⟩⟩

theorem bfLowRootPiece_inDom_iff (x : Dyad) :
    bfLowRootPiece.InDom x ↔ Dyad.Lt Dyad.zero x ∧ Dyad.Le x Dyad.one := by
  unfold bfLowRootPiece
  rw [MergedBitPiece.comp_inDom_iff]
  have hhalf : Dyad.Eqv (MergedBitPiece.pieceBFFirewall.apply x) (Dyad.half x) := by
    have h1 := MergedBitPiece.pieceBFFirewall.apply_eqv_std x
    dsimp only [MergedBitPiece.pieceBFFirewall] at h1
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))
  rw [MergedBitPiece.inDom_congr MergedBitPiece.pieceBFFirewall hhalf]
  unfold MergedBitPiece.InDom MergedBitPiece.pieceBFFirewall; dsimp only
  refine ⟨fun ⟨h, _⟩ => h, fun ⟨hx0, hx1⟩ => ⟨⟨hx0, hx1⟩, ?_, ?_⟩⟩
  · unfold Dyad.Lt Dyad.zero at hx0; unfold Dyad.Lt Dyad.zero Dyad.half; dsimp only at hx0 ⊢; omega
  · unfold Dyad.Le Dyad.one at hx1; unfold Dyad.Le Dyad.one Dyad.half; dsimp only at hx1 ⊢
    rw [Int.pow_succ]; have := Dyad.pow2_pos_int x.exp; omega

theorem hiStagePiece_spec : ∀ (j : Nat),
    (∀ x, (hiStagePiece j).InDom x ↔ Dyad.Lt (Dyad.ofNat (j + 1)) x) ∧
    (∀ x, Dyad.Lt (Dyad.ofNat (j + 1)) x → Dyad.Lt (Dyad.ofNat (j + 1)) ((hiStagePiece j).apply x)) := by
  intro j
  induction j with
  | zero =>
    constructor
    · intro x; unfold hiStagePiece MergedBitPiece.InDom MergedBitPiece.pieceGenxHigh
      dsimp only [Dyad.ofNat, Dyad.one]; simp
    · intro x hx
      have h1 := MergedBitPiece.pieceGenxHigh_sound x ⟨hx, trivial⟩
      have h2 := DyadHomeo.genx_of_gt_one hx
      have heq := Dyad.eqv_trans (Dyad.eqv_symm h1) h2
      have hgt : Dyad.Lt Dyad.one (Dyad.addOne x) :=
        Dyad.lt_trans hx (by
          unfold Dyad.Lt Dyad.addOne; dsimp only
          have := Dyad.pow2_pos_int x.exp
          rw [Int.add_mul]; have hsq := Int.mul_pos this this; omega)
      exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hgt
  | succ m ih =>
    rcases ih with ⟨ihDom, ihGt⟩
    have hL_dom : ∀ x, (hiLiftPiece m).InDom x ↔ Dyad.Lt (Dyad.ofNat (m + 2)) x := by
      intro x; unfold hiLiftPiece
      rw [MergedBitPiece.liftPiece_inDom_iff, ihDom, dyad_ofNat_lt_subOne_iff]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨dyad_one_lt_of_ofNat_succ_lt h, h⟩⟩
    have hL_gt : ∀ x, Dyad.Lt (Dyad.ofNat (m + 2)) x → Dyad.Lt (Dyad.ofNat (m + 2)) ((hiLiftPiece m).apply x) := by
      intro x hx
      have hx1 := dyad_one_lt_of_ofNat_succ_lt hx
      have hsub : Dyad.Lt (Dyad.ofNat (m + 1)) (Dyad.subOne x) := (dyad_ofNat_lt_subOne_iff (m + 1) x).mpr hx
      have heqv := liftPiece_apply_eqv (hiStagePiece m) hx1 ((ihDom _).mpr hsub)
      have hgt := dyad_ofNat_lt_addOne (ihGt (Dyad.subOne x) hsub)
      exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heqv)).mp hgt
    constructor
    · intro x
      unfold hiStagePiece; dsimp only
      rw [MergedBitPiece.comp_inDom_iff]
      change (hiLiftPiece m).InDom x ∧ (hiLiftPiece m).InDom ((hiLiftPiece m).apply x) ↔ _
      rw [hL_dom, hL_dom]
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, hL_gt x h⟩⟩
    · intro x hx
      unfold hiStagePiece; dsimp only
      have heqv := MergedBitPiece.comp_apply_eqv (hiLiftPiece m) (hiLiftPiece m) x
      have hgt := hL_gt _ (hL_gt x hx)
      exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heqv)).mp hgt

theorem hiLiftPiece_spec (j : Nat) :
    (∀ x, (hiLiftPiece j).InDom x ↔ Dyad.Lt (Dyad.ofNat (j + 2)) x) ∧
    (∀ x, Dyad.Lt (Dyad.ofNat (j + 2)) x → Dyad.Lt (Dyad.ofNat (j + 2)) ((hiLiftPiece j).apply x)) := by
  rcases hiStagePiece_spec j with ⟨hDom, hGt⟩
  constructor
  · intro x; unfold hiLiftPiece
    rw [MergedBitPiece.liftPiece_inDom_iff, hDom, dyad_ofNat_lt_subOne_iff]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨dyad_one_lt_of_ofNat_succ_lt h, h⟩⟩
  · intro x hx
    have hx1 := dyad_one_lt_of_ofNat_succ_lt hx
    have hsub : Dyad.Lt (Dyad.ofNat (j + 1)) (Dyad.subOne x) := (dyad_ofNat_lt_subOne_iff (j + 1) x).mpr hx
    have heqv := liftPiece_apply_eqv (hiStagePiece j) hx1 ((hDom _).mpr hsub)
    have hgt := dyad_ofNat_lt_addOne (hGt (Dyad.subOne x) hsub)
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heqv)).mp hgt

/-- Query predicates for `LiftShieldedDiamondDAG k` and `BFContractedDiamondDAG k`. -/
def QueriesLowAt (root : Nat) : List (Nat × Dyad) → Prop
  | [] => True
  | (v, x) :: rest => v = root ∧ Dyad.Lt Dyad.zero x ∧ Dyad.Le x Dyad.one ∧ QueriesLowAt root rest

def QueriesHighAt (k : Nat) : List (Nat × Dyad) → Prop
  | [] => True
  | (v, x) :: rest => v = 2 * k ∧ Dyad.Lt (Dyad.ofNat (k + 1)) x ∧ QueriesHighAt k rest

def QueriesMixedAt (k : Nat) : List (Nat × Dyad) → Prop
  | [] => True
  | (v, x) :: rest =>
    v = 2 * k ∧
    ((Dyad.Lt Dyad.zero x ∧ Dyad.Le x Dyad.one) ∨ Dyad.Lt (Dyad.ofNat (k + 1)) x) ∧
    QueriesMixedAt k rest

theorem queriesLowAt_valid {root S : Nat} (hr : root < S) :
    ∀ qs, QueriesLowAt root qs → QueriesValid S qs
  | [], _ => trivial
  | (_, _) :: rest, ⟨hv, hx0, _, hrest⟩ => ⟨hv ▸ hr, hx0, queriesLowAt_valid hr rest hrest⟩

theorem queriesHighAt_valid (k : Nat) :
    ∀ qs, QueriesHighAt k qs → QueriesValid (2 * k + 1) qs
  | [], _ => trivial
  | (_, _) :: rest, ⟨hv, hxk, hrest⟩ =>
    ⟨hv ▸ (by omega), dyad_zero_lt_of_one_lt (dyad_one_lt_of_ofNat_succ_lt hxk), queriesHighAt_valid k rest hrest⟩

theorem queriesMixedAt_valid (k : Nat) :
    ∀ qs, QueriesMixedAt k qs → QueriesValid (2 * k + 1) qs
  | [], _ => trivial
  | (_, _) :: rest, ⟨hv, hor, hrest⟩ => by
    refine ⟨hv ▸ (by omega), ?_, queriesMixedAt_valid k rest hrest⟩
    cases hor with
    | inl h => exact h.1
    | inr h => exact dyad_zero_lt_of_one_lt (dyad_one_lt_of_ofNat_succ_lt h)

private theorem queriesLowAt_to_mixed (k : Nat) :
    ∀ qs, QueriesLowAt (2 * k) qs → QueriesMixedAt k qs
  | [], _ => trivial
  | (_, _) :: rest, ⟨hv, hx0, hx1, hrest⟩ => ⟨hv, Or.inl ⟨hx0, hx1⟩, queriesLowAt_to_mixed k rest hrest⟩

/-- Canonical allowed piece list at gate `g` of `liftShieldedDiamondDAG k` under mixed `(0, 1] ∪ (k + 1, ∞)` queries. -/
def liftDiamondAllowed (k g : Nat) : List MergedBitPiece :=
  if k = 0 then
    if g = 0 then [MergedBitPiece.pieceGenxLow, MergedBitPiece.pieceGenxHigh] else []
  else if g = 2 * k then
    [lowRootPiece, hiStagePiece k]
  else if g = 2 * k - 1 then
    [MergedBitPiece.pieceLiftLow, hiLiftPiece (k - 1)]
  else if g < 2 * k - 1 then
    if g % 2 = 0 then [hiStagePiece (g / 2)] else [hiLiftPiece (g / 2)]
  else []

def LiftDiamondMixInv (k : Nat) (st : CrossQueryState) : Prop :=
  CacheNoDup st.cache ∧
  (∀ g, g < 2 * k + 1 → ∀ pc ∈ st.cache g, pc ∈ liftDiamondAllowed k g) ∧
  (∀ j, j < k → st.activeCrossEdge (2 * j + 2) true (2 * j + 1) = false)

theorem liftDiamondMixInv_empty (k : Nat) : LiftDiamondMixInv k emptyCrossState :=
  ⟨cacheNoDup_empty, (fun _ _ _ hm => by cases hm), (fun _ _ => rfl)⟩

/-- Any edge table where every diamond gate `2 * j + 2` has right-branch `false` has
    `branchSplitDepth = 0` and `branchPathsTo ≤ 1` for EVERY gate `2 * m` (`m ≤ k`)! -/
theorem liftShielded_noRightBranch_depth_zero (k : Nat) {e : BranchEdge}
    (hnoR : ∀ j, j < k → e (2 * j + 2) true (2 * j + 1) = false) :
    ∀ (v : Nat) (j : Nat), j ≤ k →
      branchSplitDepth (liftShieldedDiamondDAG k) e v (2 * j) = 0 ∧
      branchPathsTo (liftShieldedDiamondDAG k) e v (2 * j) ≤ 1 := by
  intro v j
  induction j with
  | zero =>
    intro _
    constructor
    · simp only [Nat.mul_zero]; unfold branchSplitDepth branchSplitDepthAux
      by_cases h1 : 0 = v
      · simp [h1]
      · have h2 : 0 < v := by omega
        simp [h1, h2]
    · simp only [Nat.mul_zero]; unfold branchPathsTo branchPathsToAux
      by_cases h1 : 0 = v
      · simp [h1]
      · have h2 : 0 < v := by omega
        simp [h1, h2]
  | succ m ih =>
    intro hmk
    have hwf := liftShieldedDiamondDAG_wf k
    have hlen := liftShieldedDiamondDAG_length k
    rcases ih (by omega) with ⟨ihd, ihp⟩
    have hg_odd := liftShieldedDiamondDAG_gate_odd k m (by omega)
    have hg_ev := liftShieldedDiamondDAG_gate_even k m (by omega)
    have hR := hnoR m (by omega)
    have hodd_d : branchSplitDepth (liftShieldedDiamondDAG k) e v (2 * m + 1) = 0 := by
      unfold branchSplitDepth branchSplitDepthAux
      by_cases h1 : 2 * m + 1 = v
      · simp [h1]
      · by_cases h2 : 2 * m + 1 < v
        · simp [h1, h2]
        · simp only [h1, h2, ite_false, hg_odd]
          cases e (2 * m + 1) false (2 * m) with
          | false => rfl
          | true =>
            simp only [ite_true]
            rw [branchSplitDepth_eq_of_lt_fuel hwf e (by rw [hlen]; omega) (by omega)]
            exact ihd
    have hodd_p : branchPathsTo (liftShieldedDiamondDAG k) e v (2 * m + 1) ≤ 1 := by
      unfold branchPathsTo branchPathsToAux
      by_cases h1 : 2 * m + 1 = v
      · simp [h1]
      · by_cases h2 : 2 * m + 1 < v
        · simp [h1, h2]
        · simp only [h1, h2, ite_false, hg_odd]
          cases e (2 * m + 1) false (2 * m) with
          | false => exact Nat.zero_le 1
          | true =>
            simp only [ite_true]
            rw [branchPathsTo_eq_of_lt_fuel hwf e (by rw [hlen]; omega) (by omega)]
            exact ihp
    have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m2]
    constructor
    · unfold branchSplitDepth branchSplitDepthAux
      by_cases h1 : 2 * m + 2 = v
      · simp [h1]
      · by_cases h2 : 2 * m + 2 < v
        · simp [h1, h2]
        · simp only [h1, h2, ite_false, hg_ev, hR, Bool.false_eq_true, ite_false]
          cases e (2 * m + 2) false (2 * m + 1) with
          | false => simp
          | true =>
            simp only [ite_true, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
            rw [branchSplitDepth_eq_of_lt_fuel hwf e (by rw [hlen]; omega) (by omega), hodd_d]
            split <;> rfl
    · unfold branchPathsTo branchPathsToAux
      by_cases h1 : 2 * m + 2 = v
      · simp [h1]
      · by_cases h2 : 2 * m + 2 < v
        · simp [h1, h2]
        · simp only [h1, h2, ite_false, hg_ev, hR, Bool.false_eq_true, ite_false, Nat.add_zero]
          cases e (2 * m + 2) false (2 * m + 1) with
          | false => exact Nat.zero_le 1
          | true =>
            simp only [ite_true]
            rw [branchPathsTo_eq_of_lt_fuel hwf e (by rw [hlen]; omega) (by omega)]
            exact hodd_p

/-- Helper: under `LiftDiamondMixInv k st`, evaluating ANY stage `2 * j` (`j ≤ k`) at `x > j + 1`
    produces `hiStagePiece j`, preserves `LiftDiamondMixInv k`, and NEVER sets any right-branch
    `activeCrossEdge` because Call 2 ALWAYS hits `hiLiftPiece` (`SamePieceMerged`)! -/
private theorem liftDiamond_evalHigh_stage (k C0 : Nat) :
    ∀ (j : Nat), j ≤ k → ∀ (fuel : Nat), 2 * j < fuel → ∀ (st : CrossQueryState) (x : Dyad),
      Dyad.Lt (Dyad.ofNat (j + 1)) x →
      LiftDiamondMixInv k st →
      let r := evalGateCrossLog (liftShieldedDiamondDAG k) C0 fuel st (2 * j) x
      r.piece = hiStagePiece j ∧
      Dyad.Lt (Dyad.ofNat (j + 1)) r.out ∧
      LiftDiamondMixInv k r.state := by
  intro j
  induction j with
  | zero =>
    intro _ fuel hf st x hx ⟨hnd, hall, hnoR⟩
    have hf_pos : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    rcases hf_pos with ⟨f', hf'⟩; subst hf'
    have hx1 : Dyad.Lt Dyad.one x := hx
    have hgt_leb : Dyad.leb x Dyad.one = false := Dyad.leb_false_iff.mpr hx1
    unfold evalGateCrossLog; dsimp only
    cases hfind : findCoveringPiece (st.cache 0) x with
    | some pc =>
      rcases findCoveringPiece_spec hfind with ⟨hmem, hdom⟩
      have hallow := hall 0 (by omega) pc hmem
      have hpc_eq : pc = hiStagePiece 0 := by
        unfold liftDiamondAllowed at hallow
        by_cases hk0 : k = 0
        · simp only [hk0, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hallow
          cases hallow with
          | inl hlow =>
            subst hlow
            exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hx1 hdom.2))
          | inr hhi => exact hhi
        · have hne1 : (0 : Nat) ≠ 2 * k := by omega
          have hne2 : (0 : Nat) ≠ 2 * k - 1 := by omega
          have hlt2 : (0 : Nat) < 2 * k - 1 := by omega
          simp only [hk0, hne1, hne2, hlt2, ite_false, ite_true, Nat.zero_mod, Nat.zero_div,
            List.mem_cons, List.not_mem_nil, or_false] at hallow
          exact hallow
      rw [hpc_eq]
      exact ⟨rfl, (hiStagePiece_spec 0).2 x hx, ⟨hnd, hall, hnoR⟩⟩
    | none =>
      rw [liftShieldedDiamondDAG_gate_zero k]; dsimp only
      have hpg : MergedBitPiece.pieceGenx x = hiStagePiece 0 := by
        unfold MergedBitPiece.pieceGenx hiStagePiece; rw [hgt_leb]; rfl
      rw [hpg]
      have hnot : hiStagePiece 0 ∉ st.cache 0 := fun hm =>
        findCoveringPiece_none_iff.mp hfind (hiStagePiece 0) hm ((hiStagePiece_spec 0).1 x |>.mpr hx)
      refine ⟨rfl, (hiStagePiece_spec 0).2 x hx,
        cacheNoDup_insertAt hnd hnot, ?_, hnoR⟩
      intro g hg pc hmem
      unfold insertCacheCross insertAt at hmem; dsimp only at hmem
      by_cases hg0 : g = 0
      · subst hg0; simp only [ite_true, List.mem_cons] at hmem
        cases hmem with
        | inr htail => exact hall 0 hg pc htail
        | inl heq =>
          subst heq; unfold liftDiamondAllowed hiStagePiece
          by_cases hk0 : k = 0
          · simp [hk0]
          · have hne1 : (0 : Nat) ≠ 2 * k := by omega
            have hne2 : (0 : Nat) ≠ 2 * k - 1 := by omega
            have hlt2 : (0 : Nat) < 2 * k - 1 := by omega
            simp [hk0, hne1, hne2, hlt2]
      · simp only [hg0, ite_false] at hmem; exact hall g hg pc hmem
  | succ m ih =>
    intro hmk fuel hf st x hx ⟨hnd, hall, hnoR⟩
    have hf_pos : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    rcases hf_pos with ⟨f', hf'⟩; subst hf'
    have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have hallow_odd : hiLiftPiece m ∈ liftDiamondAllowed k (2 * m + 1) := by
      unfold liftDiamondAllowed
      have hk0 : k ≠ 0 := by omega
      have hne_top : 2 * m + 1 ≠ 2 * k := by omega
      simp only [hk0, hne_top, ite_false]
      by_cases heq : 2 * m + 1 = 2 * k - 1
      · simp only [heq, ite_true, List.mem_cons, List.not_mem_nil, or_false]
        have hmk1 : k - 1 = m := by omega
        rw [hmk1]; exact Or.inr rfl
      · have hlt : 2 * m + 1 < 2 * k - 1 := by omega
        have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simp only [heq, hlt, hmod, hdiv, ite_false, ite_true]; exact List.Mem.head _
    have hallow_ev : hiStagePiece (m + 1) ∈ liftDiamondAllowed k (2 * m + 2) := by
      unfold liftDiamondAllowed
      have hk0 : k ≠ 0 := by omega
      simp only [hk0, ite_false]
      by_cases heq : 2 * m + 2 = 2 * k
      · simp only [heq, ite_true, List.mem_cons, List.not_mem_nil, or_false]
        have hmk1 : k = m + 1 := by omega
        rw [hmk1]; exact Or.inr rfl
      · have hne2 : 2 * m + 2 ≠ 2 * k - 1 := by omega
        have hlt : 2 * m + 2 < 2 * k - 1 := by omega
        have hmod : (2 * m + 2) % 2 = 0 := by omega
        have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
        simp only [heq, hne2, hlt, hmod, hdiv, ite_false, ite_true]; exact List.Mem.head _
    -- First prove what happens on the odd lift gate `2 * m + 1` at any `z > m + 2`!
    have stepOdd : ∀ (st0 : CrossQueryState) (z : Dyad),
        Dyad.Lt (Dyad.ofNat (m + 2)) z → LiftDiamondMixInv k st0 →
        let rL := evalGateCrossLog (liftShieldedDiamondDAG k) C0 f' st0 (2 * m + 1) z
        rL.piece = hiLiftPiece m ∧
        hiLiftPiece m ∈ rL.state.cache (2 * m + 1) ∧
        Dyad.Lt (Dyad.ofNat (m + 2)) rL.out ∧
        LiftDiamondMixInv k rL.state := by
      intro st0 z hz ⟨hnd0, hall0, hnoR0⟩
      have hf'_pos : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      rcases hf'_pos with ⟨f'', hf''⟩; subst hf''
      have hz1 : Dyad.Lt Dyad.one z := dyad_one_lt_of_ofNat_succ_lt hz
      have hleb : Dyad.leb z Dyad.one = false := Dyad.leb_false_iff.mpr hz1
      unfold evalGateCrossLog; dsimp only
      cases hf_odd : findCoveringPiece (st0.cache (2 * m + 1)) z with
      | some pc =>
        rcases findCoveringPiece_spec hf_odd with ⟨hmem, hdom⟩
        have hpc_eq : pc = hiLiftPiece m := by
          have ha := hall0 (2 * m + 1) (by omega) pc hmem
          unfold liftDiamondAllowed at ha
          have hk0 : k ≠ 0 := by omega
          have hne_top : 2 * m + 1 ≠ 2 * k := by omega
          simp only [hk0, hne_top, ite_false] at ha
          by_cases heq : 2 * m + 1 = 2 * k - 1
          · simp only [heq, ite_true, List.mem_cons, List.not_mem_nil, or_false] at ha
            cases ha with
            | inl hlow =>
              subst hlow; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hz1 hdom.2))
            | inr hhi =>
              have hmk1 : k - 1 = m := by omega
              rw [hmk1] at hhi; exact hhi
          · have hlt : 2 * m + 1 < 2 * k - 1 := by omega
            have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
            have hdiv : (2 * m + 1) / 2 = m := by omega
            simp only [heq, hlt, hmod, hdiv, ite_false, ite_true, List.mem_cons, List.not_mem_nil, or_false] at ha
            exact ha
        subst hpc_eq
        exact ⟨rfl, hmem, (hiLiftPiece_spec m).2 z hz, ⟨hnd0, hall0, hnoR0⟩⟩
      | none =>
        rw [liftShieldedDiamondDAG_gate_odd k m (by omega), hleb]; simp only [Bool.false_eq_true, ite_false]
        have hsub : Dyad.Lt (Dyad.ofNat (m + 1)) (Dyad.subOne z) := (dyad_ofNat_lt_subOne_iff (m + 1) z).mpr hz
        have hrec_inv : LiftDiamondMixInv k (recordCallEdges (liftShieldedDiamondDAG k) st0 (2 * m + 1) false (2 * m) (Dyad.subOne z)) := by
          refine ⟨hnd0, hall0, fun j hj => ?_⟩
          unfold recordCallEdges; dsimp only
          have hne : ¬ (2 * j + 2 = 2 * m + 1 ∧ true = false ∧ 2 * j + 1 = 2 * m) := fun h => by omega
          cases (findCoveringPiece (st0.cache (2 * m)) (Dyad.subOne z)).isNone with
          | false => exact hnoR0 j hj
          | true => simp only [ite_true]; rw [setBranchEdge_ne hne]; exact hnoR0 j hj
        have hih := ih (by omega) f'' (by omega) _ (Dyad.subOne z) hsub hrec_inv
        generalize hr1eq : evalGateCrossLog (liftShieldedDiamondDAG k) C0 f''
          (recordCallEdges (liftShieldedDiamondDAG k) st0 (2 * m + 1) false (2 * m) (Dyad.subOne z))
          (2 * m) (Dyad.subOne z) = r1 at hih ⊢
        rcases hih with ⟨hp1, _, hnd1, hall1, hnoR1⟩
        have hlp_eq : MergedBitPiece.liftPiece r1.piece = hiLiftPiece m := by rw [hp1]; rfl
        rw [hlp_eq]
        have hpr := evalGateCrossLog_preserves_gt (liftShieldedDiamondDAG_wf k) C0 f''
          (recordCallEdges (liftShieldedDiamondDAG k) st0 (2 * m + 1) false (2 * m) (Dyad.subOne z))
          (2 * m) (2 * m + 1) (Dyad.subOne z) (by rw [liftShieldedDiamondDAG_length]; omega) (by omega) (by omega)
        rw [hr1eq] at hpr; dsimp only [recordCallEdges] at hpr
        have hnot : hiLiftPiece m ∉ r1.state.cache (2 * m + 1) := by
          rw [hpr]
          exact fun hm => findCoveringPiece_none_iff.mp hf_odd (hiLiftPiece m) hm ((hiLiftPiece_spec m).1 z |>.mpr hz)
        refine ⟨rfl, by unfold insertCacheCross insertAt; simp, (hiLiftPiece_spec m).2 z hz,
          cacheNoDup_insertAt hnd1 hnot, ?_, hnoR1⟩
        intro g hg pc hmem
        unfold insertCacheCross insertAt at hmem
        by_cases hgm : g = 2 * m + 1
        · subst hgm; simp only [ite_true, List.mem_cons] at hmem
          cases hmem with | inl heq => subst heq; exact hallow_odd | inr ht => exact hall1 _ hg pc ht
        · simp only [hgm, ite_false] at hmem; exact hall1 g hg pc hmem
    -- Now evaluate the diamond gate `2 * (m + 1) = 2 * m + 2 = cat (2 * m + 1) (2 * m + 1)`!
    unfold evalGateCrossLog; rw [h2m2]; dsimp only
    cases hf_ev : findCoveringPiece (st.cache (2 * m + 2)) x with
    | some pc =>
      rcases findCoveringPiece_spec hf_ev with ⟨hmem, hdom⟩
      have hx1 : Dyad.Lt Dyad.one x := dyad_one_lt_of_ofNat_succ_lt hx
      have hpc_eq : pc = hiStagePiece (m + 1) := by
        have ha := hall (2 * m + 2) (by omega) pc hmem
        unfold liftDiamondAllowed at ha
        have hk0 : k ≠ 0 := by omega
        simp only [hk0, ite_false] at ha
        by_cases heq : 2 * m + 2 = 2 * k
        · simp only [heq, ite_true, List.mem_cons, List.not_mem_nil, or_false] at ha
          cases ha with
          | inl hlow =>
            subst hlow
            exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hx1 ((lowRootPiece_inDom_iff x).mp hdom).2))
          | inr hhi =>
            have hmk1 : k = m + 1 := by omega
            rw [hmk1] at hhi; exact hhi
        · have hne2 : 2 * m + 2 ≠ 2 * k - 1 := by omega
          have hlt : 2 * m + 2 < 2 * k - 1 := by omega
          have hmod : (2 * m + 2) % 2 = 0 := by omega
          have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
          simp only [heq, hne2, hlt, hmod, hdiv, ite_false, ite_true, List.mem_cons, List.not_mem_nil, or_false] at ha
          exact ha
      subst hpc_eq
      exact ⟨rfl, (hiStagePiece_spec (m + 1)).2 x hx, ⟨hnd, hall, hnoR⟩⟩
    | none =>
      rw [liftShieldedDiamondDAG_gate_even k m (by omega)]; dsimp only
      -- Left call to `2 * m + 1` at `x`: `recordCallEdges` only touches `br = false`!
      have hst1_inv : LiftDiamondMixInv k (recordCallEdges (liftShieldedDiamondDAG k) st (2 * m + 2) false (2 * m + 1) x) := by
        refine ⟨hnd, hall, fun j hj => ?_⟩
        unfold recordCallEdges; dsimp only
        have hne : ¬ (2 * j + 2 = 2 * m + 2 ∧ true = false ∧ 2 * j + 1 = 2 * m + 1) := fun h => by cases h.2.1
        cases (findCoveringPiece (st.cache (2 * m + 1)) x).isNone with
        | false => exact hnoR j hj
        | true => simp only [ite_true]; rw [setBranchEdge_ne hne]; exact hnoR j hj
      have h1 := stepOdd _ x hx hst1_inv
      generalize hr1eq : evalGateCrossLog (liftShieldedDiamondDAG k) C0 f'
        (recordCallEdges (liftShieldedDiamondDAG k) st (2 * m + 2) false (2 * m + 1) x) (2 * m + 1) x = r1 at h1 ⊢
      rcases h1 with ⟨hp1, hmem1, hout1, hnd1, hall1, hnoR1⟩
      -- KEY SAME-PIECE-MERGED STEP: Right call to `2 * m + 1` at `r1.out` IMMEDIATELY HITS `hiLiftPiece m`!
      have hcov_hit : findCoveringPiece (r1.state.cache (2 * m + 1)) r1.out ≠ none :=
        findCoveringPiece_some_of_mem hmem1 ((hiLiftPiece_spec m).1 r1.out |>.mpr hout1)
      have hisNone_false : (findCoveringPiece (r1.state.cache (2 * m + 1)) r1.out).isNone = false := by
        cases hfc : findCoveringPiece (r1.state.cache (2 * m + 1)) r1.out with
        | none => exact False.elim (hcov_hit hfc)
        | some _ => rfl
      have hst2_inv : LiftDiamondMixInv k (recordCallEdges (liftShieldedDiamondDAG k) r1.state (2 * m + 2) true (2 * m + 1) r1.out) := by
        refine ⟨hnd1, hall1, fun j hj => ?_⟩
        unfold recordCallEdges; dsimp only; rw [hisNone_false]; exact hnoR1 j hj
      have h2 := stepOdd _ r1.out hout1 hst2_inv
      generalize hr2eq : evalGateCrossLog (liftShieldedDiamondDAG k) C0 f'
        (recordCallEdges (liftShieldedDiamondDAG k) r1.state (2 * m + 2) true (2 * m + 1) r1.out) (2 * m + 1) r1.out = r2 at h2 ⊢
      rcases h2 with ⟨hp2, _, _, hnd2, hall2, hnoR2⟩
      have hpc_eq : MergedBitPiece.comp r1.piece r2.piece = hiStagePiece (m + 1) := by
        rw [hp1, hp2]; rfl
      rw [hpc_eq]
      have hpr1 := evalGateCrossLog_preserves_gt (liftShieldedDiamondDAG_wf k) C0 f'
        (recordCallEdges (liftShieldedDiamondDAG k) st (2 * m + 2) false (2 * m + 1) x)
        (2 * m + 1) (2 * m + 2) x (by rw [liftShieldedDiamondDAG_length]; omega) (by omega) (by omega)
      have hpr2 := evalGateCrossLog_preserves_gt (liftShieldedDiamondDAG_wf k) C0 f'
        (recordCallEdges (liftShieldedDiamondDAG k) r1.state (2 * m + 2) true (2 * m + 1) r1.out)
        (2 * m + 1) (2 * m + 2) r1.out (by rw [liftShieldedDiamondDAG_length]; omega) (by omega) (by omega)
      rw [hr1eq] at hpr1; rw [hr2eq] at hpr2; dsimp only [recordCallEdges] at hpr1 hpr2
      have hnot : hiStagePiece (m + 1) ∉ r2.state.cache (2 * m + 2) := by
        rw [hpr2, hpr1]
        exact fun hm => findCoveringPiece_none_iff.mp hf_ev (hiStagePiece (m + 1)) hm ((hiStagePiece_spec (m + 1)).1 x |>.mpr hx)
      refine ⟨rfl, (hiStagePiece_spec (m + 1)).2 x hx,
        cacheNoDup_insertAt hnd2 hnot, ?_, hnoR2⟩
      intro g hg pc hmem
      unfold insertCacheCross insertAt at hmem
      by_cases hgm : g = 2 * m + 2
      · subst hgm; simp only [ite_true, List.mem_cons] at hmem
        cases hmem with | inl heq => subst heq; exact hallow_ev | inr ht => exact hall2 _ hg pc ht
      · simp only [hgm, ite_false] at hmem; exact hall2 g hg pc hmem

/-- Helper: under `LiftDiamondMixInv k st`, evaluating root `2 * k` at `x ∈ (0, 1]`
    triggers `LiftShielded` on `2 * k - 1`, hits `SamePieceMerged` on Call 2, and preserves `LiftDiamondMixInv k`! -/
private theorem liftDiamond_evalLow_root (k C0 : Nat) (st : CrossQueryState) (x : Dyad)
    (hx0 : Dyad.Lt Dyad.zero x) (hx1 : Dyad.Le x Dyad.one) (hinv : LiftDiamondMixInv k st) :
    LiftDiamondMixInv k (evalGateCrossLog (liftShieldedDiamondDAG k) C0 (2 * k + 1) st (2 * k) x).state := by
  rcases hinv with ⟨hnd, hall, hnoR⟩
  have hleb : Dyad.leb x Dyad.one = true := Dyad.leb_true_iff.mpr hx1
  cases k with
  | zero =>
    unfold evalGateCrossLog; dsimp only
    cases hfind : findCoveringPiece (st.cache 0) x with
    | some _ => exact ⟨hnd, hall, hnoR⟩
    | none =>
      rw [liftShieldedDiamondDAG_gate_zero 0]; dsimp only
      have hpg : MergedBitPiece.pieceGenx x = MergedBitPiece.pieceGenxLow := by
        unfold MergedBitPiece.pieceGenx; rw [hleb]; rfl
      rw [hpg]
      have hnot : MergedBitPiece.pieceGenxLow ∉ st.cache 0 := fun hm =>
        findCoveringPiece_none_iff.mp hfind _ hm ⟨hx0, hx1⟩
      refine ⟨cacheNoDup_insertAt hnd hnot, ?_, hnoR⟩
      intro g hg pc hmem
      unfold insertCacheCross insertAt at hmem
      have hg0 : g = 0 := by omega
      subst hg0; simp only [ite_true, List.mem_cons] at hmem
      cases hmem with | inl heq => subst heq; simp [liftDiamondAllowed] | inr ht => exact hall 0 hg pc ht
  | succ m =>
    have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    unfold evalGateCrossLog; rw [h2m2]; dsimp only
    cases hf_ev : findCoveringPiece (st.cache (2 * m + 2)) x with
    | some _ => exact ⟨hnd, hall, hnoR⟩
    | none =>
      rw [liftShieldedDiamondDAG_gate_even (m + 1) m (by omega)]; dsimp only
      -- Left call to `2 * m + 1` at `x ∈ (0, 1]`: either hits `pieceLiftLow` or inserts `pieceLiftLow`!
      have hodd_step : ∀ (st0 : CrossQueryState) (z : Dyad),
          Dyad.Lt Dyad.zero z → Dyad.Le z Dyad.one → LiftDiamondMixInv (m + 1) st0 →
          let rL := evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 2) st0 (2 * m + 1) z
          rL.piece = MergedBitPiece.pieceLiftLow ∧
          MergedBitPiece.pieceLiftLow ∈ rL.state.cache (2 * m + 1) ∧
          Dyad.Lt Dyad.zero rL.out ∧ Dyad.Le rL.out Dyad.one ∧
          LiftDiamondMixInv (m + 1) rL.state := by
        intro st0 z hz0 hz1 ⟨hnd0, hall0, hnoR0⟩
        have hlebz : Dyad.leb z Dyad.one = true := Dyad.leb_true_iff.mpr hz1
        have hidz : Dyad.Eqv (MergedBitPiece.pieceLiftLow.apply z) z := by
          have h1 := MergedBitPiece.pieceLiftLow.apply_eqv_std z
          dsimp only [MergedBitPiece.pieceLiftLow] at h1
          exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero z))
        have hout0 : Dyad.Lt Dyad.zero (MergedBitPiece.pieceLiftLow.apply z) :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hidz)).mp hz0
        have hout1 : Dyad.Le (MergedBitPiece.pieceLiftLow.apply z) Dyad.one :=
          (Dyad.le_congr (Dyad.eqv_symm hidz) (Dyad.eqv_refl _)).mp hz1
        unfold evalGateCrossLog; dsimp only
        cases hfo : findCoveringPiece (st0.cache (2 * m + 1)) z with
        | some pc =>
          rcases findCoveringPiece_spec hfo with ⟨hmem, hdom⟩
          have hpc_eq : pc = MergedBitPiece.pieceLiftLow := by
            have ha := hall0 (2 * m + 1) (by omega) pc hmem
            unfold liftDiamondAllowed at ha
            simp only [show m + 1 ≠ 0 by omega, show 2 * m + 1 ≠ 2 * (m + 1) by omega, h2m1,
              ite_false, ite_true, List.mem_cons, List.not_mem_nil, or_false] at ha
            cases ha with
            | inl hlow => exact hlow
            | inr hhi =>
              subst hhi
              have hgt := (hiLiftPiece_spec (m + 1 - 1)).1 z |>.mp hdom
              exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le (dyad_one_lt_of_ofNat_succ_lt hgt) hz1))
          subst hpc_eq
          exact ⟨rfl, hmem, hout0, hout1, ⟨hnd0, hall0, hnoR0⟩⟩
        | none =>
          rw [liftShieldedDiamondDAG_gate_odd (m + 1) m (by omega), hlebz]; simp only [ite_true]
          have hnot : MergedBitPiece.pieceLiftLow ∉ st0.cache (2 * m + 1) := fun hm =>
            findCoveringPiece_none_iff.mp hfo _ hm ⟨hz0, hz1⟩
          refine ⟨trivial, by unfold insertCacheCross insertAt; simp, hout0, hout1,
            cacheNoDup_insertAt hnd0 hnot, ?_, hnoR0⟩
          intro g hg pc hmem
          unfold insertCacheCross insertAt at hmem
          by_cases hgm : g = 2 * m + 1
          · subst hgm; simp only [ite_true, List.mem_cons] at hmem
            cases hmem with
            | inr ht => exact hall0 _ hg pc ht
            | inl heq =>
              subst heq; unfold liftDiamondAllowed
              simp only [show m + 1 ≠ 0 by omega, show 2 * m + 1 ≠ 2 * (m + 1) by omega, h2m1, ite_false, ite_true]
              exact List.Mem.head _
          · simp only [hgm, ite_false] at hmem; exact hall0 g hg pc hmem
      have hst1_inv : LiftDiamondMixInv (m + 1)
          (recordCallEdges (liftShieldedDiamondDAG (m + 1)) st (2 * m + 2) false (2 * m + 1) x) := by
        refine ⟨hnd, hall, fun j hj => ?_⟩
        unfold recordCallEdges; dsimp only
        have hne : ¬ (2 * j + 2 = 2 * m + 2 ∧ true = false ∧ 2 * j + 1 = 2 * m + 1) := fun h => by cases h.2.1
        cases (findCoveringPiece (st.cache (2 * m + 1)) x).isNone with
        | false => exact hnoR j hj
        | true => simp only [ite_true]; rw [setBranchEdge_ne hne]; exact hnoR j hj
      have h1 := hodd_step _ x hx0 hx1 hst1_inv
      generalize hr1eq : evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 2)
        (recordCallEdges (liftShieldedDiamondDAG (m + 1)) st (2 * m + 2) false (2 * m + 1) x) (2 * m + 1) x = r1 at h1 ⊢
      rcases h1 with ⟨hp1, hmem1, hout0, hout1, hnd1, hall1, hnoR1⟩
      -- Right call hits `pieceLiftLow` (`SamePieceMerged`)!
      have hcov_hit : findCoveringPiece (r1.state.cache (2 * m + 1)) r1.out ≠ none :=
        findCoveringPiece_some_of_mem hmem1 ⟨hout0, hout1⟩
      have hisNone_false : (findCoveringPiece (r1.state.cache (2 * m + 1)) r1.out).isNone = false := by
        cases hfc : findCoveringPiece (r1.state.cache (2 * m + 1)) r1.out with
        | none => exact False.elim (hcov_hit hfc)
        | some _ => rfl
      have hst2_inv : LiftDiamondMixInv (m + 1)
          (recordCallEdges (liftShieldedDiamondDAG (m + 1)) r1.state (2 * m + 2) true (2 * m + 1) r1.out) := by
        refine ⟨hnd1, hall1, fun j hj => ?_⟩
        unfold recordCallEdges; dsimp only; rw [hisNone_false]; exact hnoR1 j hj
      have h2 := hodd_step _ r1.out hout0 hout1 hst2_inv
      generalize hr2eq : evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 2)
        (recordCallEdges (liftShieldedDiamondDAG (m + 1)) r1.state (2 * m + 2) true (2 * m + 1) r1.out) (2 * m + 1) r1.out = r2 at h2 ⊢
      rcases h2 with ⟨hp2, _, _, _, hnd2, hall2, hnoR2⟩
      have hpc_eq : MergedBitPiece.comp r1.piece r2.piece = lowRootPiece := by rw [hp1, hp2]; rfl
      rw [hpc_eq]
      have hpr1 := evalGateCrossLog_preserves_gt (liftShieldedDiamondDAG_wf (m + 1)) C0 (2 * m + 2)
        (recordCallEdges (liftShieldedDiamondDAG (m + 1)) st (2 * m + 2) false (2 * m + 1) x)
        (2 * m + 1) (2 * m + 2) x (by rw [liftShieldedDiamondDAG_length]; omega) (by omega) (by omega)
      have hpr2 := evalGateCrossLog_preserves_gt (liftShieldedDiamondDAG_wf (m + 1)) C0 (2 * m + 2)
        (recordCallEdges (liftShieldedDiamondDAG (m + 1)) r1.state (2 * m + 2) true (2 * m + 1) r1.out)
        (2 * m + 1) (2 * m + 2) r1.out (by rw [liftShieldedDiamondDAG_length]; omega) (by omega) (by omega)
      rw [hr1eq] at hpr1; rw [hr2eq] at hpr2; dsimp only [recordCallEdges] at hpr1 hpr2
      have hnot : lowRootPiece ∉ r2.state.cache (2 * m + 2) := by
        rw [hpr2, hpr1]
        exact fun hm => findCoveringPiece_none_iff.mp hf_ev lowRootPiece hm ((lowRootPiece_inDom_iff x).mpr ⟨hx0, hx1⟩)
      refine ⟨cacheNoDup_insertAt hnd2 hnot, ?_, hnoR2⟩
      intro g hg pc hmem
      unfold insertCacheCross insertAt at hmem
      by_cases hgm : g = 2 * m + 2
      · subst hgm; simp only [ite_true, List.mem_cons] at hmem
        cases hmem with
        | inr ht => exact hall2 _ hg pc ht
        | inl heq =>
          subst heq; unfold liftDiamondAllowed
          simp only [show m + 1 ≠ 0 by omega, h2m2, ite_false, ite_true]
          exact List.Mem.head _
      · simp only [hgm, ite_false] at hmem; exact hall2 g hg pc hmem

private theorem liftDiamond_runMixed_inv (k C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      QueriesMixedAt k qs → LiftDiamondMixInv k st →
      LiftDiamondMixInv k (runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 st qs).state
  | [], st, _, hinv => hinv
  | (v, x) :: rest, st, ⟨hv, hor, hrest⟩, hinv => by
    subst hv
    unfold runDAGQueriesCrossLog; dsimp only
    apply liftDiamond_runMixed_inv k C0 rest _ hrest
    cases hor with
    | inl hlow => exact liftDiamond_evalLow_root k C0 st x hlow.1 hlow.2 hinv
    | inr hhi => exact (liftDiamond_evalHigh_stage k C0 k (Nat.le_refl k) (2 * k + 1) (Nat.lt_succ_self _) st x hhi hinv).2.2

/-- Pure `LiftShielded` (low-only `(0, 1]`) invariant for `liftShieldedDiamondDAG k` (`k ≥ 1`):
    NEVER even calls below `2 * k - 1`, so `splitDepth(actEdge) = 0`, `maxWidth ≤ 1`, `totalMisses ≤ 2`! -/
private theorem liftDiamond_lowOnly_run_inv (k C0 : Nat) (hk : 1 ≤ k) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      QueriesLowAt (2 * k) qs →
      (st.cache (2 * k) = [] ∨ st.cache (2 * k) = [lowRootPiece]) →
      (st.cache (2 * k - 1) = [] ∨ st.cache (2 * k - 1) = [MergedBitPiece.pieceLiftLow]) →
      (∀ g, g < 2 * k - 1 → st.cache g = []) →
      (∀ br c, st.actEdge (2 * k - 1) br c = false) →
      (∀ g, g < 2 * k - 1 → ∀ br c, st.actEdge g br c = false) →
      let res := runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 st qs
      (res.state.cache (2 * k) = [] ∨ res.state.cache (2 * k) = [lowRootPiece]) ∧
      (res.state.cache (2 * k - 1) = [] ∨ res.state.cache (2 * k - 1) = [MergedBitPiece.pieceLiftLow]) ∧
      (∀ g, g < 2 * k - 1 → res.state.cache g = []) ∧
      (∀ br c, res.state.actEdge (2 * k - 1) br c = false) ∧
      (∀ g, g < 2 * k - 1 → ∀ br c, res.state.actEdge g br c = false) := by
  intro qs
  induction qs with
  | nil => intro st _ htop hodd hsub ha1 ha2; exact ⟨htop, hodd, hsub, ha1, ha2⟩
  | cons q rest ih =>
    rcases q with ⟨v, x⟩
    intro st ⟨hv, hx0, hx1, hrest⟩ htop hodd hsub ha1 ha2
    subst hv
    have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rcases hm with ⟨m, hm⟩; subst hm
    have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h2m1] at hodd hsub ha1 ha2 ⊢
    rw [h2m2] at htop ⊢
    have hleb : Dyad.leb x Dyad.one = true := Dyad.leb_true_iff.mpr hx1
    have hdom_root : lowRootPiece.inDomBool x = true := (lowRootPiece.inDomBool_true_iff x).mpr ((lowRootPiece_inDom_iff x).mpr ⟨hx0, hx1⟩)
    have hdom_lift : MergedBitPiece.pieceLiftLow.inDomBool x = true :=
      (MergedBitPiece.pieceLiftLow.inDomBool_true_iff x).mpr ⟨hx0, hx1⟩
    have hid : Dyad.Eqv (MergedBitPiece.pieceLiftLow.apply x) x := by
      have h1 := MergedBitPiece.pieceLiftLow.apply_eqv_std x
      dsimp only [MergedBitPiece.pieceLiftLow] at h1
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x))
    have hdom_lift2 : MergedBitPiece.pieceLiftLow.inDomBool (MergedBitPiece.pieceLiftLow.apply x) = true :=
      (MergedBitPiece.pieceLiftLow.inDomBool_true_iff _).mpr ((MergedBitPiece.inDom_congr _ (Dyad.eqv_symm hid)).mp ⟨hx0, hx1⟩)
    unfold runDAGQueriesCrossLog; dsimp only
    cases htop with
    | inr htop1 =>
      have hhit : evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 3) st (2 * m + 2) x =
          ⟨lowRootPiece, lowRootPiece.apply x, st, 0, 1, 1 + C0⟩ := by
        unfold evalGateCrossLog; rw [htop1]; dsimp only [findCoveringPiece]; rw [hdom_root]; simp
      have hres := ih st hrest (Or.inr htop1) hodd hsub ha1 ha2
      rw [h2m1, h2m2] at hres
      simpa [h2m2, hhit] using hres
    | inl htop0 =>
      have hstep_lift_hit : ∀ (st0 : CrossQueryState) (y : Dyad),
          st0.cache (2 * m + 1) = [MergedBitPiece.pieceLiftLow] →
          MergedBitPiece.pieceLiftLow.inDomBool y = true →
          evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 2) st0 (2 * m + 1) y =
            ⟨MergedBitPiece.pieceLiftLow, MergedBitPiece.pieceLiftLow.apply y, st0, 0, 1, 1 + C0⟩ := by
        intro st0 y hc0 hdy; unfold evalGateCrossLog; rw [hc0]; dsimp only [findCoveringPiece]; rw [hdy]; simp
      have hstep_lift_miss : ∀ (st0 : CrossQueryState),
          st0.cache (2 * m + 1) = [] →
          evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 2) st0 (2 * m + 1) x =
            ⟨MergedBitPiece.pieceLiftLow, MergedBitPiece.pieceLiftLow.apply x,
             insertCacheCross st0 (2 * m + 1) MergedBitPiece.pieceLiftLow, 1, 1, C0⟩ := by
        intro st0 hc0
        unfold evalGateCrossLog; rw [hc0]; dsimp only [findCoveringPiece]
        rw [liftShieldedDiamondDAG_gate_odd (m + 1) m (by omega), hleb]; simp
      cases hodd with
      | inr hodd1 =>
        let st1 := recordCallEdges (liftShieldedDiamondDAG (m + 1)) st (2 * m + 2) false (2 * m + 1) x
        let st2 := recordCallEdges (liftShieldedDiamondDAG (m + 1)) st1 (2 * m + 2) true (2 * m + 1) (MergedBitPiece.pieceLiftLow.apply x)
        let st_next := insertCacheCross st2 (2 * m + 2) lowRootPiece
        have hr1 := hstep_lift_hit st1 x hodd1 hdom_lift
        have hr2 := hstep_lift_hit st2 (MergedBitPiece.pieceLiftLow.apply x) hodd1 hdom_lift2
        have hstep : (evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 3) st (2 * m + 2) x).state = st_next := by
          unfold evalGateCrossLog; rw [htop0]; dsimp only [findCoveringPiece]
          rw [liftShieldedDiamondDAG_gate_even (m + 1) m (by omega)]; dsimp only
          change (let r1 := evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 2) st1 (2 * m + 1) x;
            let r2 := evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 2)
              (recordCallEdges (liftShieldedDiamondDAG (m + 1)) r1.state (2 * m + 2) true (2 * m + 1) r1.out) (2 * m + 1) r1.out;
            insertCacheCross r2.state (2 * m + 2) (MergedBitPiece.comp r1.piece r2.piece)) = st_next
          rw [hr1]; dsimp only; rw [hr2]; rfl
        have hres := ih st_next hrest
          (Or.inr (by rw [h2m2]; dsimp only [st_next, st2, st1]; unfold insertCacheCross insertAt recordCallEdges; simp [htop0]))
          (Or.inr (by rw [h2m1]; dsimp only [st_next, st2, st1]; unfold insertCacheCross insertAt recordCallEdges; simp [hodd1]))
          (fun g hg => by rw [h2m1] at hg; dsimp only [st_next, st2, st1]; unfold insertCacheCross insertAt recordCallEdges; simp [show g ≠ 2 * m + 2 by omega, hsub g hg])
          (fun br c => by
            rw [h2m1]; dsimp only [st_next, st2, st1]; unfold insertCacheCross recordCallEdges; dsimp only
            rw [setBranchEdge_ne (fun h => by omega), setBranchEdge_ne (fun h => by omega)]; exact ha1 br c)
          (fun g hg br c => by
            rw [h2m1] at hg; dsimp only [st_next, st2, st1]; unfold insertCacheCross recordCallEdges; dsimp only
            rw [setBranchEdge_ne (fun h => by omega), setBranchEdge_ne (fun h => by omega)]; exact ha2 g hg br c)
        rw [h2m1, h2m2] at hres; simpa [h2m2, hstep] using hres
      | inl hodd0 =>
        let st1 := recordCallEdges (liftShieldedDiamondDAG (m + 1)) st (2 * m + 2) false (2 * m + 1) x
        let st1' := insertCacheCross st1 (2 * m + 1) MergedBitPiece.pieceLiftLow
        let st2 := recordCallEdges (liftShieldedDiamondDAG (m + 1)) st1' (2 * m + 2) true (2 * m + 1) (MergedBitPiece.pieceLiftLow.apply x)
        let st_next := insertCacheCross st2 (2 * m + 2) lowRootPiece
        have hr1 := hstep_lift_miss st1 hodd0
        have hc2 : st2.cache (2 * m + 1) = [MergedBitPiece.pieceLiftLow] := by
          dsimp only [st2, st1', st1]; unfold insertCacheCross insertAt recordCallEdges; simp [hodd0]
        have hr2 := hstep_lift_hit st2 (MergedBitPiece.pieceLiftLow.apply x) hc2 hdom_lift2
        have hstep : (evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 3) st (2 * m + 2) x).state = st_next := by
          unfold evalGateCrossLog; rw [htop0]; dsimp only [findCoveringPiece]
          rw [liftShieldedDiamondDAG_gate_even (m + 1) m (by omega)]; dsimp only
          change (let r1 := evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 2) st1 (2 * m + 1) x;
            let r2 := evalGateCrossLog (liftShieldedDiamondDAG (m + 1)) C0 (2 * m + 2)
              (recordCallEdges (liftShieldedDiamondDAG (m + 1)) r1.state (2 * m + 2) true (2 * m + 1) r1.out) (2 * m + 1) r1.out;
            insertCacheCross r2.state (2 * m + 2) (MergedBitPiece.comp r1.piece r2.piece)) = st_next
          rw [hr1]; dsimp only; rw [hr2]; rfl
        have hres := ih st_next hrest
          (Or.inr (by rw [h2m2]; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross insertAt recordCallEdges; simp [htop0]))
          (Or.inr (by rw [h2m1]; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross insertAt recordCallEdges; simp [hodd0]))
          (fun g hg => by rw [h2m1] at hg; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross insertAt recordCallEdges; simp [show g ≠ 2 * m + 2 by omega, show g ≠ 2 * m + 1 by omega, hsub g hg])
          (fun br c => by
            rw [h2m1]; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross recordCallEdges; dsimp only
            rw [setBranchEdge_ne (fun h => by omega), setBranchEdge_ne (fun h => by omega)]; exact ha1 br c)
          (fun g hg br c => by
            rw [h2m1] at hg; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross recordCallEdges; dsimp only
            rw [setBranchEdge_ne (fun h => by omega), setBranchEdge_ne (fun h => by omega)]; exact ha2 g hg br c)
        rw [h2m1, h2m2] at hres; simpa [h2m2, hstep] using hres

/-- Pure `BF`-Contracted Diamond (`bfContractedDiamondDAG k`, `k ≥ 1`) low-only `(0, 1]` invariant:
    NEVER calls below `2 * k - 1`, so `splitDepth = activeCrossDepth = 0`, `maxWidth ≤ 1`, `totalMisses ≤ 2`! -/
private theorem bfDiamond_lowOnly_run_inv (k C0 : Nat) (hk : 1 ≤ k) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      QueriesLowAt (2 * k) qs →
      (st.cache (2 * k) = [] ∨ st.cache (2 * k) = [bfLowRootPiece]) →
      (st.cache (2 * k - 1) = [] ∨ st.cache (2 * k - 1) = [MergedBitPiece.pieceBFFirewall]) →
      (∀ g, g < 2 * k - 1 → st.cache g = []) →
      (∀ br c, st.actEdge (2 * k - 1) br c = false) →
      (∀ g, g < 2 * k - 1 → ∀ br c, st.actEdge g br c = false) →
      let res := runDAGQueriesCrossLog (bfContractedDiamondDAG k) C0 st qs
      (res.state.cache (2 * k) = [] ∨ res.state.cache (2 * k) = [bfLowRootPiece]) ∧
      (res.state.cache (2 * k - 1) = [] ∨ res.state.cache (2 * k - 1) = [MergedBitPiece.pieceBFFirewall]) ∧
      (∀ g, g < 2 * k - 1 → res.state.cache g = []) ∧
      (∀ br c, res.state.actEdge (2 * k - 1) br c = false) ∧
      (∀ g, g < 2 * k - 1 → ∀ br c, res.state.actEdge g br c = false) := by
  intro qs
  induction qs with
  | nil => intro st _ htop hodd hsub ha1 ha2; exact ⟨htop, hodd, hsub, ha1, ha2⟩
  | cons q rest ih =>
    rcases q with ⟨v, x⟩
    intro st ⟨hv, hx0, hx1, hrest⟩ htop hodd hsub ha1 ha2
    subst hv
    have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rcases hm with ⟨m, hm⟩; subst hm
    have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h2m1] at hodd hsub ha1 ha2 ⊢
    rw [h2m2] at htop ⊢
    have hleb : Dyad.leb x Dyad.one = true := Dyad.leb_true_iff.mpr hx1
    have hdom_root : bfLowRootPiece.inDomBool x = true := (bfLowRootPiece.inDomBool_true_iff x).mpr ((bfLowRootPiece_inDom_iff x).mpr ⟨hx0, hx1⟩)
    have hdom_bf : MergedBitPiece.pieceBFFirewall.inDomBool x = true :=
      (MergedBitPiece.pieceBFFirewall.inDomBool_true_iff x).mpr ⟨hx0, hx1⟩
    have hhalf : Dyad.Eqv (MergedBitPiece.pieceBFFirewall.apply x) (Dyad.half x) := by
      have h1 := MergedBitPiece.pieceBFFirewall.apply_eqv_std x
      dsimp only [MergedBitPiece.pieceBFFirewall] at h1
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))
    have hhalf_in : MergedBitPiece.pieceBFFirewall.InDom (MergedBitPiece.pieceBFFirewall.apply x) := by
      rw [MergedBitPiece.inDom_congr _ hhalf]
      unfold MergedBitPiece.InDom MergedBitPiece.pieceBFFirewall; dsimp only
      refine ⟨?_, ?_⟩
      · unfold Dyad.Lt Dyad.zero at hx0; unfold Dyad.Lt Dyad.zero Dyad.half; dsimp only at hx0 ⊢; omega
      · unfold Dyad.Le Dyad.one at hx1; unfold Dyad.Le Dyad.one Dyad.half; dsimp only at hx1 ⊢
        rw [Int.pow_succ]; have := Dyad.pow2_pos_int x.exp; omega
    have hdom_bf2 : MergedBitPiece.pieceBFFirewall.inDomBool (MergedBitPiece.pieceBFFirewall.apply x) = true :=
      (MergedBitPiece.pieceBFFirewall.inDomBool_true_iff _).mpr hhalf_in
    unfold runDAGQueriesCrossLog; dsimp only
    cases htop with
    | inr htop1 =>
      have hhit : evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 3) st (2 * m + 2) x =
          ⟨bfLowRootPiece, bfLowRootPiece.apply x, st, 0, 1, 1 + C0⟩ := by
        unfold evalGateCrossLog; rw [htop1]; dsimp only [findCoveringPiece]; rw [hdom_root]; simp
      have hres := ih st hrest (Or.inr htop1) hodd hsub ha1 ha2
      rw [h2m1, h2m2] at hres; simpa [h2m2, hhit] using hres
    | inl htop0 =>
      have hstep_hit : ∀ (st0 : CrossQueryState) (y : Dyad),
          st0.cache (2 * m + 1) = [MergedBitPiece.pieceBFFirewall] →
          MergedBitPiece.pieceBFFirewall.inDomBool y = true →
          evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2) st0 (2 * m + 1) y =
            ⟨MergedBitPiece.pieceBFFirewall, MergedBitPiece.pieceBFFirewall.apply y, st0, 0, 1, 1 + C0⟩ := by
        intro st0 y hc0 hdy; unfold evalGateCrossLog; rw [hc0]; dsimp only [findCoveringPiece]; rw [hdy]; simp
      have hstep_miss : ∀ (st0 : CrossQueryState),
          st0.cache (2 * m + 1) = [] →
          evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2) st0 (2 * m + 1) x =
            ⟨MergedBitPiece.pieceBFFirewall, MergedBitPiece.pieceBFFirewall.apply x,
             insertCacheCross st0 (2 * m + 1) MergedBitPiece.pieceBFFirewall, 1, 1, C0⟩ := by
        intro st0 hc0
        unfold evalGateCrossLog; rw [hc0]; dsimp only [findCoveringPiece]
        rw [bfContractedDiamondDAG_gate_odd (m + 1) m (by omega), hleb]; simp
      cases hodd with
      | inr hodd1 =>
        let st1 := recordCallEdges (bfContractedDiamondDAG (m + 1)) st (2 * m + 2) false (2 * m + 1) x
        let st2 := recordCallEdges (bfContractedDiamondDAG (m + 1)) st1 (2 * m + 2) true (2 * m + 1) (MergedBitPiece.pieceBFFirewall.apply x)
        let st_next := insertCacheCross st2 (2 * m + 2) bfLowRootPiece
        have hr1 := hstep_hit st1 x hodd1 hdom_bf
        have hr2 := hstep_hit st2 (MergedBitPiece.pieceBFFirewall.apply x) hodd1 hdom_bf2
        have hstep : (evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 3) st (2 * m + 2) x).state = st_next := by
          unfold evalGateCrossLog; rw [htop0]; dsimp only [findCoveringPiece]
          rw [bfContractedDiamondDAG_gate_even (m + 1) m (by omega)]; dsimp only
          change (let r1 := evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2) st1 (2 * m + 1) x;
            let r2 := evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2)
              (recordCallEdges (bfContractedDiamondDAG (m + 1)) r1.state (2 * m + 2) true (2 * m + 1) r1.out) (2 * m + 1) r1.out;
            insertCacheCross r2.state (2 * m + 2) (MergedBitPiece.comp r1.piece r2.piece)) = st_next
          rw [hr1]; dsimp only; rw [hr2]; rfl
        have hres := ih st_next hrest
          (Or.inr (by rw [h2m2]; dsimp only [st_next, st2, st1]; unfold insertCacheCross insertAt recordCallEdges; simp [htop0]))
          (Or.inr (by rw [h2m1]; dsimp only [st_next, st2, st1]; unfold insertCacheCross insertAt recordCallEdges; simp [hodd1]))
          (fun g hg => by rw [h2m1] at hg; dsimp only [st_next, st2, st1]; unfold insertCacheCross insertAt recordCallEdges; simp [show g ≠ 2 * m + 2 by omega, hsub g hg])
          (fun br c => by
            rw [h2m1]; dsimp only [st_next, st2, st1]; unfold insertCacheCross recordCallEdges; dsimp only
            rw [setBranchEdge_ne (fun h => by omega), setBranchEdge_ne (fun h => by omega)]; exact ha1 br c)
          (fun g hg br c => by
            rw [h2m1] at hg; dsimp only [st_next, st2, st1]; unfold insertCacheCross recordCallEdges; dsimp only
            rw [setBranchEdge_ne (fun h => by omega), setBranchEdge_ne (fun h => by omega)]; exact ha2 g hg br c)
        rw [h2m1, h2m2] at hres; simpa [h2m2, hstep] using hres
      | inl hodd0 =>
        let st1 := recordCallEdges (bfContractedDiamondDAG (m + 1)) st (2 * m + 2) false (2 * m + 1) x
        let st1' := insertCacheCross st1 (2 * m + 1) MergedBitPiece.pieceBFFirewall
        let st2 := recordCallEdges (bfContractedDiamondDAG (m + 1)) st1' (2 * m + 2) true (2 * m + 1) (MergedBitPiece.pieceBFFirewall.apply x)
        let st_next := insertCacheCross st2 (2 * m + 2) bfLowRootPiece
        have hr1 := hstep_miss st1 hodd0
        have hc2 : st2.cache (2 * m + 1) = [MergedBitPiece.pieceBFFirewall] := by
          dsimp only [st2, st1', st1]; unfold insertCacheCross insertAt recordCallEdges; simp [hodd0]
        have hr2 := hstep_hit st2 (MergedBitPiece.pieceBFFirewall.apply x) hc2 hdom_bf2
        have hstep : (evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 3) st (2 * m + 2) x).state = st_next := by
          unfold evalGateCrossLog; rw [htop0]; dsimp only [findCoveringPiece]
          rw [bfContractedDiamondDAG_gate_even (m + 1) m (by omega)]; dsimp only
          change (let r1 := evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2) st1 (2 * m + 1) x;
            let r2 := evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2)
              (recordCallEdges (bfContractedDiamondDAG (m + 1)) r1.state (2 * m + 2) true (2 * m + 1) r1.out) (2 * m + 1) r1.out;
            insertCacheCross r2.state (2 * m + 2) (MergedBitPiece.comp r1.piece r2.piece)) = st_next
          rw [hr1]; dsimp only; rw [hr2]; rfl
        have hres := ih st_next hrest
          (Or.inr (by rw [h2m2]; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross insertAt recordCallEdges; simp [htop0]))
          (Or.inr (by rw [h2m1]; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross insertAt recordCallEdges; simp [hodd0]))
          (fun g hg => by rw [h2m1] at hg; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross insertAt recordCallEdges; simp [show g ≠ 2 * m + 2 by omega, show g ≠ 2 * m + 1 by omega, hsub g hg])
          (fun br c => by
            rw [h2m1]; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross recordCallEdges; dsimp only
            rw [setBranchEdge_ne (fun h => by omega), setBranchEdge_ne (fun h => by omega)]; exact ha1 br c)
          (fun g hg br c => by
            rw [h2m1] at hg; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross recordCallEdges; dsimp only
            rw [setBranchEdge_ne (fun h => by omega), setBranchEdge_ne (fun h => by omega)]; exact ha2 g hg br c)
        rw [h2m1, h2m2] at hres; simpa [h2m2, hstep] using hres

private theorem sumWidths_le_of_all_le_two_top (c : DAGCache) (k : Nat)
    (h1 : ∀ g, g < 2 * k - 1 → (c g).length ≤ 1)
    (h2 : ∀ g, g < 2 * k + 1 → (c g).length ≤ 2) :
    sumWidths c (2 * k + 1) ≤ 2 * k + 3 := by
  have haux : ∀ n, n ≤ 2 * k - 1 → sumWidths c n ≤ n := by
    intro n
    induction n with
    | zero => intro _; exact Nat.le_refl 0
    | succ m ih =>
      intro hm; unfold sumWidths
      have := ih (by omega); have := h1 m (by omega); omega
  cases k with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, sumWidths]; have := h2 0 (by omega); omega
  | succ m =>
    have hpre := haux (2 * m + 1) (by omega)
    have htop1 := h2 (2 * m + 1) (by omega)
    have htop2 := h2 (2 * m + 2) (by omega)
    have hsw : sumWidths c (2 * (m + 1) + 1) = sumWidths c (2 * m + 1) + (c (2 * m + 1)).length + (c (2 * m + 2)).length := rfl
    rw [hsw]; omega

private theorem sumWidths_le_two_of_lowOnly (c : DAGCache) (k : Nat) (hk : 1 ≤ k)
    (htop : (c (2 * k)).length ≤ 1) (hodd : (c (2 * k - 1)).length ≤ 1)
    (hsub : ∀ g, g < 2 * k - 1 → (c g).length = 0) :
    sumWidths c (2 * k + 1) ≤ 2 := by
  have haux : ∀ n, n ≤ 2 * k - 1 → sumWidths c n = 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; unfold sumWidths; rw [ih (by omega), hsub m (by omega)]
  have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases hm with ⟨m, hm⟩; subst hm
  have hpre := haux (2 * m + 1) (by omega)
  have htop' : (c (2 * m + 2)).length ≤ 1 := by
    simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using htop
  have hodd' : (c (2 * m + 1)).length ≤ 1 := by
    simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using hodd
  have hsw : sumWidths c (2 * (m + 1) + 1) = sumWidths c (2 * m + 1) + (c (2 * m + 1)).length + (c (2 * m + 2)).length := rfl
  rw [hsw, hpre]; omega

private theorem lowOnly_splitDepth_le_one (dag : List DAGGate) (k : Nat) (hk : 1 ≤ k)
    (hg_ev : dag.getD (2 * k) .id = .cat (2 * k - 1) (2 * k - 1))
    (hg_odd : dag.getD (2 * k - 1) .id = .lift (2 * k - 2) ∨ dag.getD (2 * k - 1) .id = .bfBridge (2 * k - 2))
    {e : BranchEdge} (ha1 : ∀ br c, e (2 * k - 1) br c = false) (v : Nat) :
    branchSplitDepth dag e v (2 * k) ≤ 1 := by
  by_cases hv : v = 2 * k - 1
  · subst hv
    have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rcases hm with ⟨m, hm⟩; subst hm
    have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h2m1, h2m2] at hg_ev ⊢
    unfold branchSplitDepth branchSplitDepthAux
    simp only [show 2 * m + 2 ≠ 2 * m + 1 by omega, show ¬ (2 * m + 2 < 2 * m + 1) by omega, ite_false, hg_ev]
    unfold branchSplitDepthAux branchPathsToAux; simp only [ite_true]
    cases e (2 * m + 2) false (2 * m + 1) <;> cases e (2 * m + 2) true (2 * m + 1) <;> decide
  · have h0 : branchSplitDepth dag e v (2 * k) = 0 := by
      have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rcases hm with ⟨m, hm⟩; subst hm
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2m0 : 2 * (m + 1) - 2 = 2 * m := by omega
      rw [h2m1] at hg_ev hv
      rw [h2m2] at hg_ev ⊢
      rw [h2m1, h2m0] at hg_odd
      rw [h2m1] at ha1
      unfold branchSplitDepth branchSplitDepthAux
      by_cases h1 : 2 * m + 2 = v
      · simp [h1]
      · by_cases h2 : 2 * m + 2 < v
        · simp [h1, h2]
        · simp only [h1, h2, ite_false, hg_ev]
          have hodd_d : branchSplitDepthAux dag e v (2 * m + 2) (2 * m + 1) = 0 := by
            unfold branchSplitDepthAux
            have h3 : 2 * m + 1 ≠ v := fun h => hv h.symm
            by_cases h4 : 2 * m + 1 < v
            · simp [h3, h4]
            · simp only [h3, h4, ite_false]
              cases hg_odd with | inl hl => rw [hl]; dsimp only; rw [ha1]; rfl | inr hb => rw [hb]; dsimp only; rw [ha1]; rfl
          have hodd_p : branchPathsToAux dag e v (2 * m + 2) (2 * m + 1) = 0 := by
            unfold branchPathsToAux
            have h3 : 2 * m + 1 ≠ v := fun h => hv h.symm
            by_cases h4 : 2 * m + 1 < v
            · simp [h3, h4]
            · simp only [h3, h4, ite_false]
              cases hg_odd with | inl hl => rw [hl]; dsimp only; rw [ha1]; rfl | inr hb => rw [hb]; dsimp only; rw [ha1]; rfl
          rw [hodd_p, hodd_d]
          cases e (2 * m + 2) false (2 * m + 1) <;> cases e (2 * m + 2) true (2 * m + 1) <;> simp
    omega

/-- **HEADLINE THEOREM 1 (`theorem_lift_shielded_diamond_collapse` — 100% Choice-Free)**:
    Proves an **EXPONENTIAL separation** between static diamond path count (`2 ^ k`,
    `staticDiamondDepth = k`) and true online width (`W_online ≤ 2`, `activeCrossDepth = 0`,
    `totalMisses ≤ O(k)`) for ALL `k : Nat`, covering BOTH `LiftShieldedDiamondDAG k` AND
    `BFContractedDiamondDAG k`:
    1. **Exact Static Exponential Paths**: For EVERY `k : Nat`, `liftShieldedDiamondDAG k`
       (`2 * k + 1` gates, `DAGWF`) has **EXACTLY `2 ^ k` static DAG paths** from root `2 * k`
       to non-linear leaf `0` (`staticDiamondDepth = k`).
    2. **Mixed `(0, 1] ∪ (k + 1, ∞)` Collapse (Simultaneous `LiftShielded` + Deep-Traversal
       `SamePieceMerged` Collapse)**: For ANY `k : Nat` and ANY batch `qs` of `Q` queries at
       root `2 * k` mixing `(0, 1]` and `(k + 1, ∞)`:
       - Exact `OutputsSound`;
       - `∀ v < 2 * k + 1, activeCrossDepth = 0 ≤ 1` AND `strictActiveCrossDepth = 0`;
       - `maxWidth ≤ 2` (`O(1)` vs `2 ^ k` static paths!);
       - `totalMisses ≤ 2 * k + 3` (`O(k)` vs `2 ^ k`!) and `totalCalls ≤ Q + 2 * (2 * k + 3)`!
    3. **Pure `LiftShielded` `(0, 1]` Collapse (`k ≥ 1`)**: For ANY `Q` queries in `(0, 1]`:
       - `splitDepth(actEdge) = 0` to leaf `0` (and `≤ 1` to EVERY gate `v < 2 * k + 1`!),
       - `activeCrossDepth = 0`, `maxWidth ≤ 1 ≤ 2`, `totalMisses ≤ 2`!
    4. **`BFContractedDiamondDAG k` Collapse (`k ≥ 1`)**: `2 ^ k` static paths & `staticDiamondDepth = k`,
       YET for ANY `Q` queries in `(0, 1]`:
       - `splitDepth(actEdge) = 0` to leaf `0` (and `≤ 1` to EVERY gate `v < 2 * k + 1`!),
       - `activeCrossDepth = 0`, `maxWidth ≤ 1 ≤ 2`, `totalMisses ≤ 2`! -/
theorem theorem_lift_shielded_diamond_collapse (k C0 : Nat) :
    -- (1) Structural `2 ^ k` static paths & `staticDiamondDepth = k` on `liftShieldedDiamondDAG k`
    (DAGWF (liftShieldedDiamondDAG k) ∧
     (liftShieldedDiamondDAG k).length = 2 * k + 1 ∧
     staticPathsTo (liftShieldedDiamondDAG k) 0 (2 * k) = 2 ^ k ∧
     staticDiamondDepth (liftShieldedDiamondDAG k) 0 (2 * k) = k) ∧
    -- (2) Mixed `(0, 1] ∪ (k + 1, ∞)` collapse: `activeCrossDepth = 0`, `W_online ≤ 2`, `totalMisses ≤ 2k + 3`!
    (∀ qs : List (Nat × Dyad), QueriesMixedAt k qs →
      let dag := liftShieldedDiamondDAG k
      let res := runDAGQueriesCrossLog dag C0 emptyCrossState qs
      OutputsSound dag qs res.outputs ∧
      (∀ v, v < dag.length → activeCrossDepth dag res.state.activeCrossEdge v (2 * k) = 0) ∧
      (∀ v, v < dag.length → strictActiveCrossDepth dag res.state.strictCrossEdge v (2 * k) = 0) ∧
      maxWidth res.state.cache dag.length ≤ 2 ∧
      res.totalMisses ≤ 2 * k + 3 ∧
      res.totalCalls ≤ qs.length + 2 * (2 * k + 3)) ∧
    -- (3) Pure `LiftShielded` `(0, 1]` collapse (`k ≥ 1`): `splitDepth(0) = 0`, `splitDepth(v) ≤ 1`, `W ≤ 1`, `misses ≤ 2`!
    (1 ≤ k → ∀ qs : List (Nat × Dyad), QueriesLowAt (2 * k) qs →
      let dag := liftShieldedDiamondDAG k
      let res := runDAGQueriesCrossLog dag C0 emptyCrossState qs
      OutputsSound dag qs res.outputs ∧
      splitDepth dag res.state.actEdge 0 (2 * k) = 0 ∧
      (∀ v, v < dag.length → splitDepth dag res.state.actEdge v (2 * k) ≤ 1) ∧
      (∀ v, v < dag.length → activeCrossDepth dag res.state.activeCrossEdge v (2 * k) = 0) ∧
      maxWidth res.state.cache dag.length ≤ 1 ∧
      res.totalMisses ≤ 2) ∧
    -- (4) `BFContractedDiamondDAG k` collapse (`k ≥ 1`): `2 ^ k` static paths → `splitDepth(0) = 0`, `W ≤ 1`, `misses ≤ 2`!
    (DAGWF (bfContractedDiamondDAG k) ∧
     staticPathsTo (bfContractedDiamondDAG k) 0 (2 * k) = 2 ^ k ∧
     staticDiamondDepth (bfContractedDiamondDAG k) 0 (2 * k) = k ∧
     (1 ≤ k → ∀ qs : List (Nat × Dyad), QueriesLowAt (2 * k) qs →
       let dag := bfContractedDiamondDAG k
       let res := runDAGQueriesCrossLog dag C0 emptyCrossState qs
       OutputsSound dag qs res.outputs ∧
       splitDepth dag res.state.actEdge 0 (2 * k) = 0 ∧
       (∀ v, v < dag.length → splitDepth dag res.state.actEdge v (2 * k) ≤ 1) ∧
       (∀ v, v < dag.length → activeCrossDepth dag res.state.activeCrossEdge v (2 * k) = 0) ∧
       maxWidth res.state.cache dag.length ≤ 1 ∧
       res.totalMisses ≤ 2)) := by
  have hwfL := liftShieldedDiamondDAG_wf k
  have hlenL := liftShieldedDiamondDAG_length k
  have hstL := liftShieldedDiamondDAG_staticPaths_and_depth k k (Nat.le_refl k)
  have hwfB := bfContractedDiamondDAG_wf k
  have hlenB := bfContractedDiamondDAG_length k
  have hstB := bfContractedDiamondDAG_staticPaths_and_depth k k (Nat.le_refl k)
  refine ⟨⟨hwfL, hlenL, hstL.1, hstL.2⟩, ?_, ?_, ⟨hwfB, hstB.1, hstB.2, ?_⟩⟩
  · -- (2) Mixed `(0, 1] ∪ (k + 1, ∞)` collapse
    intro qs hmix
    dsimp only
    have hval : QueriesValid (liftShieldedDiamondDAG k).length qs := by
      rw [hlenL]; exact queriesMixedAt_valid k qs hmix
    have heq := runDAGQueriesCrossLog_eq_runDAGQueries (liftShieldedDiamondDAG k) C0 qs emptyCrossState
    have hsp := runDAGQueries_spec hwfL C0 qs emptyCache hval (cacheSound_empty _) cacheNoDup_empty
    have hinv := liftDiamond_runMixed_inv k C0 qs emptyCrossState hmix (liftDiamondMixInv_empty k)
    rcases hinv with ⟨hnd, hall, hnoR⟩
    have hh := runDAGQueriesCrossLog_hierarchy (liftShieldedDiamondDAG k) C0 qs emptyCrossState (crossEdgeHierarchy_empty _)
    have hcr0 : ∀ v, v < (liftShieldedDiamondDAG k).length →
        activeCrossDepth (liftShieldedDiamondDAG k) (runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.activeCrossEdge v (2 * k) = 0 :=
      fun v _ => (liftShielded_noRightBranch_depth_zero k hnoR v k (Nat.le_refl k)).1
    have hsc0 : ∀ v, v < (liftShieldedDiamondDAG k).length →
        strictActiveCrossDepth (liftShieldedDiamondDAG k) (runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.strictCrossEdge v (2 * k) = 0 := by
      intro v hv
      have hle := (theorem_four_tier_depth_hierarchy hwfL hh (v := v) (p := 2 * k) (by rw [hlenL]; omega)).1
      have h0 := hcr0 v hv; omega
    have hlen_le1 : ∀ g, g < 2 * k - 1 → ((runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.cache g).length ≤ 1 := by
      intro g hg
      have hsub := hall g (by omega)
      have hbound := nodup_length_le_of_subset _ _ (hnd g) hsub
      unfold liftDiamondAllowed at hbound
      have hk0 : k ≠ 0 := by omega
      have hne1 : g ≠ 2 * k := by omega
      have hne2 : g ≠ 2 * k - 1 := by omega
      simp only [hk0, hne1, hne2, hg, ite_false, ite_true] at hbound
      by_cases hm : g % 2 = 0 <;> simp [hm] at hbound <;> omega
    have hlen_le2 : ∀ g, g < 2 * k + 1 → ((runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.cache g).length ≤ 2 := by
      intro g hg
      have hbound := nodup_length_le_of_subset _ _ (hnd g) (hall g hg)
      have hall_len : (liftDiamondAllowed k g).length ≤ 2 := by
        unfold liftDiamondAllowed
        by_cases hk0 : k = 0
        · simp only [hk0, ite_true]; by_cases hg0 : g = 0 <;> simp [hg0]
        · simp only [hk0, ite_false]
          by_cases h1 : g = 2 * k
          · simp [h1]
          · simp only [h1, ite_false]
            by_cases h2 : g = 2 * k - 1
            · simp [h2]
            · simp only [h2, ite_false]
              by_cases h3 : g < 2 * k - 1
              · simp only [h3, ite_true]; by_cases hm : g % 2 = 0 <;> simp [hm]
              · simp [h3]
      exact Nat.le_trans hbound hall_len
    have hW2 : maxWidth (runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.cache
        (liftShieldedDiamondDAG k).length ≤ 2 := by
      rw [hlenL]; exact maxWidth_le_of_all_le _ 2 (2 * k + 1) hlen_le2
    have hmiss : (runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).totalMisses ≤ 2 * k + 3 := by
      have hm := hsp.2.2.2.2.1
      dsimp only [emptyCrossState] at heq ⊢
      rw [← heq.2.2.1, ← heq.2.1, hlenL, sumWidths_empty, Nat.add_zero] at hm
      rw [hm]; exact sumWidths_le_of_all_le_two_top _ k hlen_le1 hlen_le2
    have hcalls : (runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).totalCalls ≤ qs.length + 2 * (2 * k + 3) := by
      have hc := hsp.2.2.2.2.2.1
      dsimp only [emptyCrossState] at heq ⊢
      rw [← heq.2.2.2.1, ← heq.2.2.1] at hc
      dsimp only [emptyCrossState] at hmiss; omega
    exact ⟨by rw [heq.1]; exact hsp.1, hcr0, hsc0, hW2, hmiss, hcalls⟩
  · -- (3) Pure `LiftShielded` `(0, 1]` collapse (`k ≥ 1`)
    intro hk qs hlow
    dsimp only
    have hval : QueriesValid (liftShieldedDiamondDAG k).length qs := by
      rw [hlenL]; exact queriesLowAt_valid (by omega) qs hlow
    have heq := runDAGQueriesCrossLog_eq_runDAGQueries (liftShieldedDiamondDAG k) C0 qs emptyCrossState
    have hsp := runDAGQueries_spec hwfL C0 qs emptyCache hval (cacheSound_empty _) cacheNoDup_empty
    have hinv := liftDiamond_lowOnly_run_inv k C0 hk qs emptyCrossState hlow
      (Or.inl rfl) (Or.inl rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    rcases hinv with ⟨htop, hodd, hsub, ha1, _⟩
    have hh := runDAGQueriesCrossLog_hierarchy (liftShieldedDiamondDAG k) C0 qs emptyCrossState (crossEdgeHierarchy_empty _)
    have hmix : QueriesMixedAt k qs := queriesLowAt_to_mixed k qs hlow
    have hmix_inv := liftDiamond_runMixed_inv k C0 qs emptyCrossState hmix (liftDiamondMixInv_empty k)
    have hcr0 : ∀ v, v < (liftShieldedDiamondDAG k).length →
        activeCrossDepth (liftShieldedDiamondDAG k) (runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.activeCrossEdge v (2 * k) = 0 :=
      fun v _ => (liftShielded_noRightBranch_depth_zero k hmix_inv.2.2 v k (Nat.le_refl k)).1
    have hg_ev : (liftShieldedDiamondDAG k).getD (2 * k) .id = .cat (2 * k - 1) (2 * k - 1) := by
      have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rcases hm with ⟨m, hm⟩; subst hm; exact liftShieldedDiamondDAG_gate_even (m + 1) m (by omega)
    have hg_odd : (liftShieldedDiamondDAG k).getD (2 * k - 1) .id = .lift (2 * k - 2) := by
      have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rcases hm with ⟨m, hm⟩; subst hm; exact liftShieldedDiamondDAG_gate_odd (m + 1) m (by omega)
    have hsd0 : splitDepth (liftShieldedDiamondDAG k) (runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.actEdge 0 (2 * k) = 0 := by
      have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rcases hm with ⟨m, hm⟩; subst hm
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2m0 : 2 * (m + 1) - 2 = 2 * m := by omega
      rw [h2m1] at hg_ev ha1; rw [h2m2] at hg_ev ⊢; rw [h2m1, h2m0] at hg_odd
      let e := (runDAGQueriesCrossLog (liftShieldedDiamondDAG (m + 1)) C0 emptyCrossState qs).state.actEdge
      unfold splitDepth branchSplitDepth branchSplitDepthAux
      simp only [show 2 * m + 2 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_ev]
      have hdp : branchPathsToAux (liftShieldedDiamondDAG (m + 1)) e 0 (2 * m + 2) (2 * m + 1) = 0 := by
        unfold branchPathsToAux; simp only [show 2 * m + 1 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_odd]; dsimp only [e]; rw [ha1]; rfl
      have hdd : branchSplitDepthAux (liftShieldedDiamondDAG (m + 1)) e 0 (2 * m + 2) (2 * m + 1) = 0 := by
        unfold branchSplitDepthAux; simp only [show 2 * m + 1 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_odd]; dsimp only [e]; rw [ha1]; rfl
      rw [hdp, hdd]
      cases e (2 * m + 2) false (2 * m + 1) <;> cases e (2 * m + 2) true (2 * m + 1) <;> simp
    have hsd1 : ∀ v, v < (liftShieldedDiamondDAG k).length →
        splitDepth (liftShieldedDiamondDAG k) (runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.actEdge v (2 * k) ≤ 1 :=
      fun v _ => lowOnly_splitDepth_le_one (liftShieldedDiamondDAG k) k hk hg_ev (Or.inl hg_odd) ha1 v
    have htop_len : ((runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.cache (2 * k)).length ≤ 1 := by
      cases htop with | inl h => rw [h]; exact Nat.zero_le 1 | inr h => rw [h]; exact Nat.le_refl 1
    have hodd_len : ((runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.cache (2 * k - 1)).length ≤ 1 := by
      cases hodd with | inl h => rw [h]; exact Nat.zero_le 1 | inr h => rw [h]; exact Nat.le_refl 1
    have hsub_len : ∀ g, g < 2 * k - 1 → ((runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.cache g).length = 0 := by
      intro g hg; rw [hsub g hg]; rfl
    have hW1 : maxWidth (runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).state.cache
        (liftShieldedDiamondDAG k).length ≤ 1 := by
      rw [hlenL]; apply maxWidth_le_of_all_le
      intro g hg
      by_cases h1 : g = 2 * k
      · subst h1; exact htop_len
      · by_cases h2 : g = 2 * k - 1
        · subst h2; exact hodd_len
        · rw [hsub_len g (by omega)]; exact Nat.zero_le 1
    have hmiss : (runDAGQueriesCrossLog (liftShieldedDiamondDAG k) C0 emptyCrossState qs).totalMisses ≤ 2 := by
      have hm := hsp.2.2.2.2.1
      dsimp only [emptyCrossState] at heq ⊢
      rw [← heq.2.2.1, ← heq.2.1, hlenL, sumWidths_empty, Nat.add_zero] at hm
      rw [hm]; exact sumWidths_le_two_of_lowOnly _ k hk htop_len hodd_len hsub_len
    exact ⟨by rw [heq.1]; exact hsp.1, hsd0, hsd1, hcr0, hW1, hmiss⟩
  · -- (4) `BFContractedDiamondDAG k` collapse (`k ≥ 1`)
    intro hk qs hlow
    dsimp only
    have hval : QueriesValid (bfContractedDiamondDAG k).length qs := by
      rw [hlenB]; exact queriesLowAt_valid (by omega) qs hlow
    have heq := runDAGQueriesCrossLog_eq_runDAGQueries (bfContractedDiamondDAG k) C0 qs emptyCrossState
    have hsp := runDAGQueries_spec hwfB C0 qs emptyCache hval (cacheSound_empty _) cacheNoDup_empty
    have hinv := bfDiamond_lowOnly_run_inv k C0 hk qs emptyCrossState hlow
      (Or.inl rfl) (Or.inl rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    rcases hinv with ⟨htop, hodd, hsub, ha1, _⟩
    have hh := runDAGQueriesCrossLog_hierarchy (bfContractedDiamondDAG k) C0 qs emptyCrossState (crossEdgeHierarchy_empty _)
    have hg_ev : (bfContractedDiamondDAG k).getD (2 * k) .id = .cat (2 * k - 1) (2 * k - 1) := by
      have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rcases hm with ⟨m, hm⟩; subst hm; exact bfContractedDiamondDAG_gate_even (m + 1) m (by omega)
    have hg_odd : (bfContractedDiamondDAG k).getD (2 * k - 1) .id = .bfBridge (2 * k - 2) := by
      have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rcases hm with ⟨m, hm⟩; subst hm; exact bfContractedDiamondDAG_gate_odd (m + 1) m (by omega)
    have hsd0 : splitDepth (bfContractedDiamondDAG k) (runDAGQueriesCrossLog (bfContractedDiamondDAG k) C0 emptyCrossState qs).state.actEdge 0 (2 * k) = 0 := by
      have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rcases hm with ⟨m, hm⟩; subst hm
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2m0 : 2 * (m + 1) - 2 = 2 * m := by omega
      rw [h2m1] at hg_ev ha1; rw [h2m2] at hg_ev ⊢; rw [h2m1, h2m0] at hg_odd
      let e := (runDAGQueriesCrossLog (bfContractedDiamondDAG (m + 1)) C0 emptyCrossState qs).state.actEdge
      unfold splitDepth branchSplitDepth branchSplitDepthAux
      simp only [show 2 * m + 2 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_ev]
      have hdp : branchPathsToAux (bfContractedDiamondDAG (m + 1)) e 0 (2 * m + 2) (2 * m + 1) = 0 := by
        unfold branchPathsToAux; simp only [show 2 * m + 1 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_odd]; dsimp only [e]; rw [ha1]; rfl
      have hdd : branchSplitDepthAux (bfContractedDiamondDAG (m + 1)) e 0 (2 * m + 2) (2 * m + 1) = 0 := by
        unfold branchSplitDepthAux; simp only [show 2 * m + 1 ≠ 0 by omega, Nat.not_lt_zero, ite_false, hg_odd]; dsimp only [e]; rw [ha1]; rfl
      rw [hdp, hdd]
      cases e (2 * m + 2) false (2 * m + 1) <;> cases e (2 * m + 2) true (2 * m + 1) <;> simp
    have hsd1 : ∀ v, v < (bfContractedDiamondDAG k).length →
        splitDepth (bfContractedDiamondDAG k) (runDAGQueriesCrossLog (bfContractedDiamondDAG k) C0 emptyCrossState qs).state.actEdge v (2 * k) ≤ 1 :=
      fun v _ => lowOnly_splitDepth_le_one (bfContractedDiamondDAG k) k hk hg_ev (Or.inr hg_odd) ha1 v
    -- Prove right-branch `activeCrossEdge (2 * k) true (2 * k - 1) = false` on `bfContractedDiamondDAG k`!
    have hbf_noR : (runDAGQueriesCrossLog (bfContractedDiamondDAG k) C0 emptyCrossState qs).state.activeCrossEdge (2 * k) true (2 * k - 1) = false := by
      have aux : ∀ (qs' : List (Nat × Dyad)) (st' : CrossQueryState),
          QueriesLowAt (2 * k) qs' →
          (st'.cache (2 * k) = [] ∨ st'.cache (2 * k) = [bfLowRootPiece]) →
          (st'.cache (2 * k - 1) = [] ∨ st'.cache (2 * k - 1) = [MergedBitPiece.pieceBFFirewall]) →
          st'.activeCrossEdge (2 * k) true (2 * k - 1) = false →
          (runDAGQueriesCrossLog (bfContractedDiamondDAG k) C0 st' qs').state.activeCrossEdge (2 * k) true (2 * k - 1) = false := by
        intro qs'
        induction qs' with
        | nil => intro st' _ _ _ hnr; exact hnr
        | cons q' rest' ihr =>
          rcases q' with ⟨v', x'⟩
          intro st' ⟨hv', hx0', hx1', hrest'⟩ htp' hod' hnr'
          subst hv'
          have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          rcases hm with ⟨m, hm⟩; subst hm
          have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
          have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [h2m1] at hod' hnr' ⊢; rw [h2m2] at htp' hnr' ⊢
          have hleb' : Dyad.leb x' Dyad.one = true := Dyad.leb_true_iff.mpr hx1'
          have hdom_r' : bfLowRootPiece.inDomBool x' = true :=
            (bfLowRootPiece.inDomBool_true_iff x').mpr ((bfLowRootPiece_inDom_iff x').mpr ⟨hx0', hx1'⟩)
          have hdom_b' : MergedBitPiece.pieceBFFirewall.inDomBool x' = true :=
            (MergedBitPiece.pieceBFFirewall.inDomBool_true_iff x').mpr ⟨hx0', hx1'⟩
          have hhalf' : Dyad.Eqv (MergedBitPiece.pieceBFFirewall.apply x') (Dyad.half x') := by
            have h1 := MergedBitPiece.pieceBFFirewall.apply_eqv_std x'
            dsimp only [MergedBitPiece.pieceBFFirewall] at h1
            exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x'))
          have hdom_b2' : MergedBitPiece.pieceBFFirewall.inDomBool (MergedBitPiece.pieceBFFirewall.apply x') = true := by
            refine (MergedBitPiece.pieceBFFirewall.inDomBool_true_iff _).mpr ((MergedBitPiece.inDom_congr _ hhalf').mpr ?_)
            unfold MergedBitPiece.InDom MergedBitPiece.pieceBFFirewall; dsimp only
            refine ⟨?_, ?_⟩
            · unfold Dyad.Lt Dyad.zero at hx0'; unfold Dyad.Lt Dyad.zero Dyad.half; dsimp only at hx0' ⊢; omega
            · unfold Dyad.Le Dyad.one at hx1'; unfold Dyad.Le Dyad.one Dyad.half; dsimp only at hx1' ⊢
              rw [Int.pow_succ]; have := Dyad.pow2_pos_int x'.exp; omega
          unfold runDAGQueriesCrossLog; dsimp only
          cases htp' with
          | inr htp1 =>
            have hhit : evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 3) st' (2 * m + 2) x' =
                ⟨bfLowRootPiece, bfLowRootPiece.apply x', st', 0, 1, 1 + C0⟩ := by
              unfold evalGateCrossLog; rw [htp1]; dsimp only [findCoveringPiece]; rw [hdom_r']; simp
            have hres := ihr st' hrest' (Or.inr htp1) hod' hnr'
            rw [h2m1, h2m2] at hres; simpa [h2m2, hhit] using hres
          | inl htp0 =>
            have hhit_odd : ∀ (st0 : CrossQueryState) (y : Dyad),
                st0.cache (2 * m + 1) = [MergedBitPiece.pieceBFFirewall] →
                MergedBitPiece.pieceBFFirewall.inDomBool y = true →
                evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2) st0 (2 * m + 1) y =
                  ⟨MergedBitPiece.pieceBFFirewall, MergedBitPiece.pieceBFFirewall.apply y, st0, 0, 1, 1 + C0⟩ := by
              intro st0 y hc0 hdy; unfold evalGateCrossLog; rw [hc0]; dsimp only [findCoveringPiece]; rw [hdy]; simp
            have hmiss_odd : ∀ (st0 : CrossQueryState),
                st0.cache (2 * m + 1) = [] →
                evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2) st0 (2 * m + 1) x' =
                  ⟨MergedBitPiece.pieceBFFirewall, MergedBitPiece.pieceBFFirewall.apply x',
                   insertCacheCross st0 (2 * m + 1) MergedBitPiece.pieceBFFirewall, 1, 1, C0⟩ := by
              intro st0 hc0; unfold evalGateCrossLog; rw [hc0]; dsimp only [findCoveringPiece]
              rw [bfContractedDiamondDAG_gate_odd (m + 1) m (by omega), hleb']; simp
            cases hod' with
            | inr hod1 =>
              let st1 := recordCallEdges (bfContractedDiamondDAG (m + 1)) st' (2 * m + 2) false (2 * m + 1) x'
              let st2 := recordCallEdges (bfContractedDiamondDAG (m + 1)) st1 (2 * m + 2) true (2 * m + 1) (MergedBitPiece.pieceBFFirewall.apply x')
              let st_next := insertCacheCross st2 (2 * m + 2) bfLowRootPiece
              have hr1 := hhit_odd st1 x' hod1 hdom_b'
              have hr2 := hhit_odd st2 (MergedBitPiece.pieceBFFirewall.apply x') hod1 hdom_b2'
              have hstep : (evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 3) st' (2 * m + 2) x').state = st_next := by
                unfold evalGateCrossLog; rw [htp0]; dsimp only [findCoveringPiece]
                rw [bfContractedDiamondDAG_gate_even (m + 1) m (by omega)]; dsimp only
                change (let r1 := evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2) st1 (2 * m + 1) x';
                  let r2 := evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2)
                    (recordCallEdges (bfContractedDiamondDAG (m + 1)) r1.state (2 * m + 2) true (2 * m + 1) r1.out) (2 * m + 1) r1.out;
                  insertCacheCross r2.state (2 * m + 2) (MergedBitPiece.comp r1.piece r2.piece)) = st_next
                rw [hr1]; dsimp only; rw [hr2]; rfl
              have hnr1 : st_next.activeCrossEdge (2 * (m + 1)) true (2 * (m + 1) - 1) = false := by
                rw [h2m1, h2m2]; dsimp only [st_next, st2, st1]; unfold insertCacheCross recordCallEdges; dsimp only
                rw [hod1]; dsimp only [findCoveringPiece]; rw [hdom_b2', hdom_b']; simp [hnr']
              have hres := ihr st_next hrest'
                (Or.inr (by rw [h2m2]; dsimp only [st_next, st2, st1]; unfold insertCacheCross insertAt recordCallEdges; simp [htp0]))
                (Or.inr (by rw [h2m1]; dsimp only [st_next, st2, st1]; unfold insertCacheCross insertAt recordCallEdges; simp [hod1]))
                hnr1
              rw [h2m1, h2m2] at hres; simpa [h2m2, hstep] using hres
            | inl hod0 =>
              let st1 := recordCallEdges (bfContractedDiamondDAG (m + 1)) st' (2 * m + 2) false (2 * m + 1) x'
              let st1' := insertCacheCross st1 (2 * m + 1) MergedBitPiece.pieceBFFirewall
              let st2 := recordCallEdges (bfContractedDiamondDAG (m + 1)) st1' (2 * m + 2) true (2 * m + 1) (MergedBitPiece.pieceBFFirewall.apply x')
              let st_next := insertCacheCross st2 (2 * m + 2) bfLowRootPiece
              have hr1 := hmiss_odd st1 hod0
              have hc2 : st2.cache (2 * m + 1) = [MergedBitPiece.pieceBFFirewall] := by
                dsimp only [st2, st1', st1]; unfold insertCacheCross insertAt recordCallEdges; simp [hod0]
              have hr2 := hhit_odd st2 (MergedBitPiece.pieceBFFirewall.apply x') hc2 hdom_b2'
              have hstep : (evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 3) st' (2 * m + 2) x').state = st_next := by
                unfold evalGateCrossLog; rw [htp0]; dsimp only [findCoveringPiece]
                rw [bfContractedDiamondDAG_gate_even (m + 1) m (by omega)]; dsimp only
                change (let r1 := evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2) st1 (2 * m + 1) x';
                  let r2 := evalGateCrossLog (bfContractedDiamondDAG (m + 1)) C0 (2 * m + 2)
                    (recordCallEdges (bfContractedDiamondDAG (m + 1)) r1.state (2 * m + 2) true (2 * m + 1) r1.out) (2 * m + 1) r1.out;
                  insertCacheCross r2.state (2 * m + 2) (MergedBitPiece.comp r1.piece r2.piece)) = st_next
                rw [hr1]; dsimp only; rw [hr2]; rfl
              have hnr1 : st_next.activeCrossEdge (2 * (m + 1)) true (2 * (m + 1) - 1) = false := by
                rw [h2m1, h2m2]; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross recordCallEdges insertAt
                simp only [ite_true, hod0]; dsimp only [findCoveringPiece]
                rw [hdom_b2']; dsimp only [Option.isNone]; simp only [Bool.false_eq_true, ite_false, ite_true]
                rw [setBranchEdge_ne (fun h => by cases h.2.1)]; exact hnr'
              have hres := ihr st_next hrest'
                (Or.inr (by rw [h2m2]; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross insertAt recordCallEdges; simp [htp0]))
                (Or.inr (by rw [h2m1]; dsimp only [st_next, st2, st1', st1]; unfold insertCacheCross insertAt recordCallEdges; simp [hod0]))
                hnr1
              rw [h2m1, h2m2] at hres; simpa [h2m2, hstep] using hres
      exact aux qs emptyCrossState hlow (Or.inl rfl) (Or.inl rfl) rfl
    have hcr0 : ∀ v, v < (bfContractedDiamondDAG k).length →
        activeCrossDepth (bfContractedDiamondDAG k) (runDAGQueriesCrossLog (bfContractedDiamondDAG k) C0 emptyCrossState qs).state.activeCrossEdge v (2 * k) = 0 := by
      intro v _
      have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rcases hm with ⟨m, hm⟩; subst hm
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2m0 : 2 * (m + 1) - 2 = 2 * m := by omega
      rw [h2m1] at hg_ev hbf_noR ha1; rw [h2m2] at hg_ev hbf_noR ⊢; rw [h2m1, h2m0] at hg_odd
      have ha1_cr : ∀ br c, (runDAGQueriesCrossLog (bfContractedDiamondDAG (m + 1)) C0 emptyCrossState qs).state.activeCrossEdge (2 * m + 1) br c = false := by
        intro br c
        cases hc : (runDAGQueriesCrossLog (bfContractedDiamondDAG (m + 1)) C0 emptyCrossState qs).state.activeCrossEdge (2 * m + 1) br c with
        | false => rfl
        | true => have := hh.2.1 (2 * m + 1) br c hc; rw [ha1] at this; cases this
      let ec := (runDAGQueriesCrossLog (bfContractedDiamondDAG (m + 1)) C0 emptyCrossState qs).state.activeCrossEdge
      unfold activeCrossDepth branchSplitDepth branchSplitDepthAux
      by_cases h1 : 2 * m + 2 = v
      · simp [h1]
      · by_cases h2 : 2 * m + 2 < v
        · simp [h1, h2]
        · simp only [h1, h2, ite_false, hg_ev, hbf_noR, Bool.false_eq_true, ite_false]
          have hodd_d : branchSplitDepthAux (bfContractedDiamondDAG (m + 1)) ec v (2 * m + 2) (2 * m + 1) = 0 := by
            unfold branchSplitDepthAux
            by_cases h3 : 2 * m + 1 = v
            · simp [h3]
            · by_cases h4 : 2 * m + 1 < v
              · simp [h3, h4]
              · simp only [h3, h4, ite_false, hg_odd]; dsimp only [ec]; rw [ha1_cr]; rfl
          rw [hodd_d]
          cases ec (2 * m + 2) false (2 * m + 1) with
          | false => simp
          | true =>
            simp only [Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_self]
    have htop_len : ((runDAGQueriesCrossLog (bfContractedDiamondDAG k) C0 emptyCrossState qs).state.cache (2 * k)).length ≤ 1 := by
      cases htop with | inl h => rw [h]; exact Nat.zero_le 1 | inr h => rw [h]; exact Nat.le_refl 1
    have hodd_len : ((runDAGQueriesCrossLog (bfContractedDiamondDAG k) C0 emptyCrossState qs).state.cache (2 * k - 1)).length ≤ 1 := by
      cases hodd with | inl h => rw [h]; exact Nat.zero_le 1 | inr h => rw [h]; exact Nat.le_refl 1
    have hsub_len : ∀ g, g < 2 * k - 1 → ((runDAGQueriesCrossLog (bfContractedDiamondDAG k) C0 emptyCrossState qs).state.cache g).length = 0 := by
      intro g hg; rw [hsub g hg]; rfl
    have hW1 : maxWidth (runDAGQueriesCrossLog (bfContractedDiamondDAG k) C0 emptyCrossState qs).state.cache
        (bfContractedDiamondDAG k).length ≤ 1 := by
      rw [hlenB]; apply maxWidth_le_of_all_le
      intro g hg
      by_cases h1 : g = 2 * k
      · subst h1; exact htop_len
      · by_cases h2 : g = 2 * k - 1
        · subst h2; exact hodd_len
        · rw [hsub_len g (by omega)]; exact Nat.zero_le 1
    have hmiss : (runDAGQueriesCrossLog (bfContractedDiamondDAG k) C0 emptyCrossState qs).totalMisses ≤ 2 := by
      have hm := hsp.2.2.2.2.1
      dsimp only [emptyCrossState] at heq ⊢
      rw [← heq.2.2.1, ← heq.2.1, hlenB, sumWidths_empty, Nat.add_zero] at hm
      rw [hm]; exact sumWidths_le_two_of_lowOnly _ k hk htop_len hodd_len hsub_len
    exact ⟨by rw [heq.1]; exact hsp.1, hsd0, hsd1, hcr0, hW1, hmiss⟩

-- =============================================================================
-- SECTION 3: THEOREM 2 — `theorem_active_crossing_depth_bound_and_deg7_plugin`
--            (`W_online ≤ Q · 2^{activeCrossDepth}`, 4-Tier Hierarchy,
--             `64C` Degree-`7(c+1)` `DetPolyRAM` Plug-In, & Conjecture A Bridge)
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

/-- Sprint `64C` (`LowDegreeNearLinearOnlineOpNet.lean`) exact uniform polynomial bounds:
    - Degree-`7` unconditional `DetPolyRAM`: `C_grand * (n + u + W + 1) ^ 7`
    - Unconditional `O(N^6 · log N)`: `C_log * (n + u + W + 1) ^ 6 * (natLog2 (n + u + W + 1) + 1)`
    - Conjecture A Height-Parameterized Bridge:
      `C_conjA * (n + u + 1) * (W + 1) ^ 2 * (H + 1) ^ 3 * (natLog2 (n + u + W + H + 1) + 1) ^ 2` -/
def lowDegGrandDeg64C : Nat := 7

def onlineGrandBound64C (C_grand n u W : Nat) : Nat :=
  C_grand * (n + u + W + 1) ^ lowDegGrandDeg64C

def onlineLogBound64C (C_log n u W : Nat) : Nat :=
  C_log * (n + u + W + 1) ^ 6 * (natLog2 (n + u + W + 1) + 1)

def onlineConjABound64C (C_conjA n u W H : Nat) : Nat :=
  C_conjA * (n + u + 1) * (W + 1) ^ 2 * (H + 1) ^ 3 *
    (natLog2 (n + u + W + H + 1) + 1) ^ 2

/-- Explicit Conjecture A near-linear coefficient (depends ONLY on `(C_conjA, C_q, C_H, d, a)` —
    100% independent of `n` and `u`!). -/
def conjANearLinCoeff (C_conjA C_q C_H d a : Nat) : Nat :=
  C_conjA * (C_q * 2 ^ d + 1) ^ 2 * (C_H + 1) ^ 3 *
    (natLog2 (1 + C_q * 2 ^ (d + a) + 2 * C_H) + a + 3) ^ 2

/-- Explicit cubic-near-linear coefficient for arbitrary `Q ≤ B0 * (n + u + 1)`, `d = O(1)`, `H = O(log(n+u))`. -/
def conjACubicCoeff (C_conjA B0 C_H d : Nat) : Nat :=
  C_conjA * (B0 * 2 ^ d + 1) ^ 2 * (C_H + 1) ^ 3 *
    (natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 3) ^ 2

/-- **HEADLINE THEOREM 2 (`theorem_active_crossing_depth_bound_and_deg7_plugin` — 100% Choice-Free)**:
    For ANY well-formed `S`-gate `CompDAG`, ANY `Q` valid queries `qs`, and ANY `d : Nat` bounding
    the Active Non-Linear Crossing Depth `∀ v < S, ∀ q ∈ qs, activeCrossDepth dag res.state.activeCrossEdge v q.1 ≤ d`:
    1. **Exact Strict 4-Tier Monotone Hierarchy**:
       `strictActiveCrossDepth ≤ activeCrossDepth ≤ splitDepth ≤ staticDiamondDepth` (everywhere!);
    2. **Exact Active-Crossing Width, Miss, & RAM Bounds**:
       - `∀ v < S, W_online(v) ≤ activeRootCount dag activeCrossEdge v qs * 2 ^ d ≤ Q * 2 ^ d`,
       - `∀ v < S, nonShieldedWidth(v) ≤ Q * 2 ^ d_strict` and `W_online(v) ≤ 1 + Q * 2 ^ d_strict`,
       - `maxWidth ≤ Q * 2 ^ d`, `totalMisses ≤ S * (Q * 2 ^ d)`,
       - `totalCalls ≤ Q + 2 * (S * (Q * 2 ^ d))`, `totalRamOps ≤ totalCalls * (Q * 2 ^ d + C0)`;
    3. **Direct Plug-In into `64C`'s Degree-`7` & `O(N^6 · log N)` `DetPolyRAM` (`> 10×` tighter than `64B`'s `75(c+1)`!)**:
       - Constant `activeCrossDepth = d`: `onlineGrandBound64C ≤ C_grand * (B0 * 2^d + 1)^7 * N^7`;
       - Logarithmic `activeCrossDepth ≤ c * L` (`2 ^ L ≤ N := n + u + 1`):
         `W_online ≤ B0 * N ^ (c + 1)`,
         **`onlineGrandBound64C ≤ C_grand * (B0 + 1) ^ 7 * N ^ (7 * (c + 1))`** (explicit degree **`7(c + 1)`**!),
         **`onlineLogBound64C ≤ C_log * (B0 + 1) ^ 6 * (natLog2 (B0 + 1) + c + 2) * N ^ (6 * (c + 1)) * (natLog2 N + 1)`**;
    4. **Direct Plug-In into `64C`'s Conjecture A Near-Linear Bridge (`activeCrossDepth = O(1) ∧ H_max = O(log N)`)**:
       - Arbitrary `Q ≤ B0 * N`: **`O(N ^ 3 · log^5 N)`** (`conjACubicCoeff * N^3 * (natLog2 N + 1)^5`);
       - Polylog active root multiplicity (`∀ v < S, activeRootCount v qs ≤ C_q * (natLog2 N + 1) ^ a`):
         **`W_online ≤ C_q * 2 ^ d * (natLog2 N + 1) ^ a`** AND
         **`onlineConjABound64C C_conjA n u W_online H_max ≤ conjANearLinCoeff C_conjA C_q C_H d a * N * (natLog2 N + 1) ^ (2 * a + 5)`**
         (`O((n + u) · polylog(n + u))` — specifically `O(N · log^5 N)` for `a = 0`, `O(N · log^7 N)` for `a = 1`!)! -/
theorem theorem_active_crossing_depth_bound_and_deg7_plugin
    (dag : List DAGGate) (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs)
    (n u B0 C_grand C_log C_conjA d : Nat)
    (hS : dag.length ≤ B0 * (n + u + 1))
    (hQ : qs.length ≤ B0 * (n + u + 1))
    (hdepth : ∀ v : Nat, v < dag.length → ∀ q ∈ qs,
      activeCrossDepth dag (runDAGQueriesCrossLog dag C0 emptyCrossState qs).state.activeCrossEdge v q.1 ≤ d) :
    let res := runDAGQueriesCrossLog dag C0 emptyCrossState qs
    let W_online := maxWidth res.state.cache dag.length
    let N := n + u + 1
    let L_N := natLog2 N + 1
    -- (1) Exact 4-tier hierarchy + Soundness + Per-gate Active-Crossing Width Bounds
    OutputsSound dag qs res.outputs ∧
    (∀ v p, p < dag.length →
      strictActiveCrossDepth dag res.state.strictCrossEdge v p ≤ activeCrossDepth dag res.state.activeCrossEdge v p ∧
      activeCrossDepth dag res.state.activeCrossEdge v p ≤ splitDepth dag res.state.actEdge v p ∧
      splitDepth dag res.state.actEdge v p ≤ staticDiamondDepth dag v p) ∧
    (∀ v, v < dag.length →
      (res.state.cache v).length ≤ activeRootCount dag res.state.activeCrossEdge v qs * 2 ^ d ∧
      (res.state.cache v).length ≤ qs.length * 2 ^ d) ∧
    (∀ d_s : Nat, (∀ v, v < dag.length → ∀ q ∈ qs,
        strictActiveCrossDepth dag res.state.strictCrossEdge v q.1 ≤ d_s) →
      ∀ v, v < dag.length →
        nonShieldedWidth dag res.state.cache v ≤ qs.length * 2 ^ d_s ∧
        (res.state.cache v).length ≤ 1 + qs.length * 2 ^ d_s) ∧
    -- (2) Global `W_online`, Misses, & `64C` Degree-7 Plug-In (Constant & Logarithmic `activeCrossDepth`)
    W_online ≤ qs.length * 2 ^ d ∧
    res.totalMisses ≤ dag.length * (qs.length * 2 ^ d) ∧
    onlineGrandBound64C C_grand n u W_online ≤ C_grand * (B0 * 2 ^ d + 1) ^ 7 * N ^ 7 ∧
    (∀ c L : Nat, d ≤ c * L → 2 ^ L ≤ N →
      W_online ≤ B0 * N ^ (c + 1) ∧
      res.totalMisses ≤ B0 * B0 * N ^ (c + 2) ∧
      onlineGrandBound64C C_grand n u W_online ≤ C_grand * (B0 + 1) ^ 7 * N ^ (7 * (c + 1)) ∧
      onlineLogBound64C C_log n u W_online ≤
        C_log * (B0 + 1) ^ 6 * (natLog2 (B0 + 1) + c + 3) * N ^ (6 * (c + 1)) * L_N) ∧
    -- (3) Direct `64C` Conjecture A Near-Linear Bridge (`activeCrossDepth = O(1) ∧ H_max = O(log N)`)
    (∀ H_max C_H : Nat, H_max ≤ C_H * L_N →
      onlineConjABound64C C_conjA n u W_online H_max ≤ conjACubicCoeff C_conjA B0 C_H d * N ^ 3 * L_N ^ 5) ∧
    (∀ H_max C_H C_q a : Nat,
      H_max ≤ C_H * L_N →
      (∀ v, v < dag.length → activeRootCount dag res.state.activeCrossEdge v qs ≤ C_q * L_N ^ a) →
      W_online ≤ C_q * 2 ^ d * L_N ^ a ∧
      onlineConjABound64C C_conjA n u W_online H_max ≤
        conjANearLinCoeff C_conjA C_q C_H d a * N * L_N ^ (2 * a + 5)) := by
  dsimp only
  let res := runDAGQueriesCrossLog dag C0 emptyCrossState qs
  let W_online := maxWidth res.state.cache dag.length
  let N := n + u + 1
  let L_N := natLog2 N + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hLN1 : 1 ≤ L_N := by dsimp only [L_N]; omega
  have hLN_le_2N : L_N ≤ 2 * N := by have := natLog2_le_self N; dsimp only [L_N]; omega
  have heq := runDAGQueriesCrossLog_eq_runDAGQueries dag C0 qs emptyCrossState
  have hsp := runDAGQueries_spec hwf C0 qs emptyCache hq (cacheSound_empty dag) cacheNoDup_empty
  have hh := runDAGQueriesCrossLog_hierarchy dag C0 qs emptyCrossState (crossEdgeHierarchy_empty dag)
  have hnd : CacheNoDup res.state.cache := by dsimp only [res]; rw [heq.2.1]; exact hsp.2.2.2.1
  have hhier : ∀ v p, p < dag.length →
      strictActiveCrossDepth dag res.state.strictCrossEdge v p ≤ activeCrossDepth dag res.state.activeCrossEdge v p ∧
      activeCrossDepth dag res.state.activeCrossEdge v p ≤ splitDepth dag res.state.actEdge v p ∧
      splitDepth dag res.state.actEdge v p ≤ staticDiamondDepth dag v p :=
    fun v p hp => theorem_four_tier_depth_hierarchy hwf hh hp
  have hper : ∀ v, v < dag.length →
      (res.state.cache v).length ≤ activeRootCount dag res.state.activeCrossEdge v qs * 2 ^ d ∧
      (res.state.cache v).length ≤ qs.length * 2 ^ d := by
    intro v hv
    have hw := runDAGQueriesCrossLog_width_le_sumActiveCrossPaths hwf C0 qs emptyCrossState v hv hq
      (cacheSound_empty dag) cacheNoDup_empty
    dsimp only [emptyCrossState, emptyCache] at hw; rw [List.length_nil, Nat.sub_zero] at hw
    have hs := sumBranchRootPaths_le_activeRootCount_mul_two_pow hwf res.state.activeCrossEdge v d qs hq (hdepth v hv)
    have ha := Nat.le_trans hw hs
    exact ⟨ha, Nat.le_trans ha (Nat.mul_le_mul_right (2 ^ d) (activeRootCount_le_length _ _ v qs))⟩
  have hstrict : ∀ d_s : Nat, (∀ v, v < dag.length → ∀ q ∈ qs,
      strictActiveCrossDepth dag res.state.strictCrossEdge v q.1 ≤ d_s) →
      ∀ v, v < dag.length →
        nonShieldedWidth dag res.state.cache v ≤ qs.length * 2 ^ d_s ∧
        (res.state.cache v).length ≤ 1 + qs.length * 2 ^ d_s := by
    intro d_s hds v hv
    have hw := runDAGQueriesCrossLog_nonShielded_le_sumStrictCrossPaths hwf C0 qs emptyCrossState v hv hq
      (cacheSound_empty dag) cacheNoDup_empty
    dsimp only [emptyCrossState] at hw; rw [nonShieldedWidth_empty, Nat.sub_zero] at hw
    have hs := sumBranchRootPaths_le_activeRootCount_mul_two_pow hwf res.state.strictCrossEdge v d_s qs hq (hds v hv)
    have hns : nonShieldedWidth dag res.state.cache v ≤ qs.length * 2 ^ d_s :=
      Nat.le_trans hw (Nat.le_trans hs (Nat.mul_le_mul_right _ (activeRootCount_le_length _ _ v qs)))
    have htot := width_le_one_add_nonShieldedWidth dag hnd v
    exact ⟨hns, by omega⟩
  have hW_q : W_online ≤ qs.length * 2 ^ d :=
    maxWidth_le_of_all_le _ _ dag.length (fun v hv => (hper v hv).2)
  have hW_const : W_online ≤ B0 * 2 ^ d * N := by
    have h1 := Nat.le_trans hW_q (Nat.mul_le_mul_right (2 ^ d) hQ)
    have h2 : B0 * N * 2 ^ d = B0 * 2 ^ d * N := by
      rw [Nat.mul_assoc, Nat.mul_comm N (2 ^ d), ← Nat.mul_assoc]
    rwa [h2] at h1
  have hmiss : res.totalMisses ≤ dag.length * (qs.length * 2 ^ d) := by
    have hm := hsp.2.2.2.2.1
    dsimp only [res, emptyCrossState] at heq ⊢
    rw [← heq.2.2.1, ← heq.2.1, sumWidths_empty, Nat.add_zero] at hm
    rw [hm]
    exact Nat.le_trans (sumWidths_le_mul_maxWidth _ dag.length) (Nat.mul_le_mul_left dag.length hW_q)
  have hdeg7_const : onlineGrandBound64C C_grand n u W_online ≤ C_grand * (B0 * 2 ^ d + 1) ^ 7 * N ^ 7 := by
    unfold onlineGrandBound64C lowDegGrandDeg64C
    have hbase : n + u + W_online + 1 ≤ (B0 * 2 ^ d + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hW_const ⊢; omega
    have hpow := Nat.mul_le_mul_left C_grand (nat_pow_mono_base (k := 7) hbase)
    rw [nat_mul_pow_eq, ← Nat.mul_assoc] at hpow; exact hpow
  -- Logarithmic depth plug-in (`d ≤ c * L`, `2^L ≤ N`)
  have hlog_plugin : ∀ c L : Nat, d ≤ c * L → 2 ^ L ≤ N →
      W_online ≤ B0 * N ^ (c + 1) ∧
      res.totalMisses ≤ B0 * B0 * N ^ (c + 2) ∧
      onlineGrandBound64C C_grand n u W_online ≤ C_grand * (B0 + 1) ^ 7 * N ^ (7 * (c + 1)) ∧
      onlineLogBound64C C_log n u W_online ≤
        C_log * (B0 + 1) ^ 6 * (natLog2 (B0 + 1) + c + 3) * N ^ (6 * (c + 1)) * L_N := by
    intro c L hd_le h2L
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
      have hSW : dag.length * (qs.length * 2 ^ d) ≤ (B0 * N) * (B0 * N ^ (c + 1)) := by
        have h1 : qs.length * 2 ^ d ≤ B0 * N ^ (c + 1) := by
          have ha := Nat.mul_le_mul_right (2 ^ d) hQ
          have hb : B0 * N * 2 ^ d = B0 * 2 ^ d * N := by rw [Nat.mul_assoc, Nat.mul_comm N (2 ^ d), ← Nat.mul_assoc]
          rw [hb] at ha
          have hc := Nat.le_trans ha (Nat.mul_le_mul_right N (Nat.mul_le_mul_left B0 h2d_le))
          have hd : B0 * N ^ c * N = B0 * N ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
          rwa [hd] at hc
        exact Nat.mul_le_mul hS h1
      have heqM : (B0 * N) * (B0 * N ^ (c + 1)) = B0 * B0 * N ^ (c + 2) := by
        have hNp : N * N ^ (c + 1) = N ^ (c + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        calc
          (B0 * N) * (B0 * N ^ (c + 1))
              = B0 * (N * B0) * N ^ (c + 1) := by simp only [Nat.mul_assoc]
          _ = B0 * (B0 * N) * N ^ (c + 1) := by rw [Nat.mul_comm N B0]
          _ = B0 * B0 * (N * N ^ (c + 1)) := by simp only [Nat.mul_assoc]
          _ = B0 * B0 * N ^ (c + 2) := by rw [hNp]
      rw [heqM] at hSW; exact Nat.le_trans hmiss hSW
    have hN_le : N ≤ N ^ (c + 1) := by
      rw [Nat.pow_succ]; simpa [Nat.one_mul] using Nat.mul_le_mul_right N hNc_pos
    have hbase : n + u + W_online + 1 ≤ (B0 + 1) * N ^ (c + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hN_le hW_log ⊢; omega
    have hdeg7_log : onlineGrandBound64C C_grand n u W_online ≤ C_grand * (B0 + 1) ^ 7 * N ^ (7 * (c + 1)) := by
      unfold onlineGrandBound64C lowDegGrandDeg64C
      have hpow := Nat.mul_le_mul_left C_grand (nat_pow_mono_base (k := 7) hbase)
      rw [nat_mul_pow_eq, ← nat_pow_mul_eq, Nat.mul_comm (c + 1) 7, ← Nat.mul_assoc] at hpow
      exact hpow
    have hlog6_log : onlineLogBound64C C_log n u W_online ≤
        C_log * (B0 + 1) ^ 6 * (natLog2 (B0 + 1) + c + 3) * N ^ (6 * (c + 1)) * L_N := by
      unfold onlineLogBound64C
      have hpow6 : (n + u + W_online + 1) ^ 6 ≤ (B0 + 1) ^ 6 * N ^ (6 * (c + 1)) := by
        have h1 := nat_pow_mono_base (k := 6) hbase
        rw [nat_mul_pow_eq, ← nat_pow_mul_eq, Nat.mul_comm (c + 1) 6] at h1; exact h1
      have hlog_bd : natLog2 (n + u + W_online + 1) + 1 ≤ (natLog2 (B0 + 1) + c + 3) * L_N := by
        have h1 := Nat.le_trans (natLog2_mono hbase) (natLog2_mul_le (B0 + 1) (N ^ (c + 1)))
        have h2 := natLog2_pow_le N (c + 1)
        have h3 : natLog2 (B0 + 1) + 2 ≤ (natLog2 (B0 + 1) + 2) * L_N := by
          simpa [Nat.mul_one] using Nat.mul_le_mul_left (natLog2 (B0 + 1) + 2) hLN1
        have hsp : (natLog2 (B0 + 1) + c + 3) * L_N = (natLog2 (B0 + 1) + 2) * L_N + (c + 1) * L_N := by
          have : natLog2 (B0 + 1) + c + 3 = (natLog2 (B0 + 1) + 2) + (c + 1) := by omega
          rw [this, Nat.add_mul]
        dsimp only [L_N] at h2 h3 hsp ⊢; omega
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left C_log hpow6) hlog_bd
      have heqR : C_log * ((B0 + 1) ^ 6 * N ^ (6 * (c + 1))) * ((natLog2 (B0 + 1) + c + 3) * L_N) =
                  C_log * (B0 + 1) ^ 6 * (natLog2 (B0 + 1) + c + 3) * N ^ (6 * (c + 1)) * L_N := by
        rw [← Nat.mul_assoc C_log ((B0 + 1) ^ 6), Nat.mul_assoc (C_log * (B0 + 1) ^ 6) (N ^ (6 * (c + 1))),
            Nat.mul_left_comm (N ^ (6 * (c + 1))) (natLog2 (B0 + 1) + c + 3) L_N,
            ← Nat.mul_assoc, ← Nat.mul_assoc]
      rwa [heqR] at hm
    exact ⟨hW_log, hmiss_log, hdeg7_log, hlog6_log⟩
  -- Cubic-near-linear Conjecture A plug-in (`Q ≤ B0 * N`, `d = O(1)`, `H_max ≤ C_H * L_N`)
  have hcubic : ∀ H_max C_H : Nat, H_max ≤ C_H * L_N →
      onlineConjABound64C C_conjA n u W_online H_max ≤ conjACubicCoeff C_conjA B0 C_H d * N ^ 3 * L_N ^ 5 := by
    intro H_max C_H hH
    unfold onlineConjABound64C conjACubicCoeff
    have hW1 : W_online + 1 ≤ (B0 * 2 ^ d + 1) * N := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hW_const ⊢; omega
    have hH1 : H_max + 1 ≤ (C_H + 1) * L_N := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hH_2N : H_max ≤ 2 * C_H * N := by
      have hm := Nat.mul_le_mul_left C_H hLN_le_2N
      rw [← Nat.mul_assoc, Nat.mul_comm C_H 2] at hm; exact Nat.le_trans hH hm
    have hArg : n + u + W_online + H_max + 1 ≤ (1 + B0 * 2 ^ d + 2 * C_H) * N := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; dsimp only [N] at hW_const hH_2N ⊢; omega
    have hLog : natLog2 (n + u + W_online + H_max + 1) + 1 ≤ (natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 3) * L_N := by
      have h1 := Nat.le_trans (natLog2_mono hArg) (natLog2_mul_le (1 + B0 * 2 ^ d + 2 * C_H) N)
      have h2 : natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 2 ≤ (natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 2) * L_N := by
        simpa [Nat.mul_one] using Nat.mul_le_mul_left (natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 2) hLN1
      have hsp : (natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 3) * L_N =
                 (natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 2) * L_N + L_N := by
        rw [show natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 3 = (natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 2) + 1 by omega,
            Nat.add_mul, Nat.one_mul]
      dsimp only [L_N] at h2 hsp ⊢; omega
    have hW2 : (W_online + 1) ^ 2 ≤ (B0 * 2 ^ d + 1) ^ 2 * N ^ 2 := by
      have := nat_pow_mono_base (k := 2) hW1; rwa [nat_mul_pow_eq] at this
    have hH3 : (H_max + 1) ^ 3 ≤ (C_H + 1) ^ 3 * L_N ^ 3 := by
      have := nat_pow_mono_base (k := 3) hH1; rwa [nat_mul_pow_eq] at this
    have hL2 : (natLog2 (n + u + W_online + H_max + 1) + 1) ^ 2 ≤
        (natLog2 (1 + B0 * 2 ^ d + 2 * C_H) + 3) ^ 2 * L_N ^ 2 := by
      have := nat_pow_mono_base (k := 2) hLog; rwa [nat_mul_pow_eq] at this
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (C_conjA * N) hW2) hH3) hL2
    have hreassoc : ∀ (cA cW cH cL x y : Nat),
        cA * x * (cW * x ^ 2) * (cH * y ^ 3) * (cL * y ^ 2) =
        cA * cW * cH * cL * x ^ 3 * y ^ 5 := by
      intro cA cW cH cL x y
      have hx : x * x ^ 2 = x ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
      have hy : y ^ 3 * y ^ 2 = y ^ 5 := by rw [← Nat.pow_add]
      calc
        cA * x * (cW * x ^ 2) * (cH * y ^ 3) * (cL * y ^ 2)
            = (cA * cW * (x * x ^ 2)) * (cH * y ^ 3) * (cL * y ^ 2) := by
              congr 2; rw [Nat.mul_assoc cA x (cW * x ^ 2), Nat.mul_left_comm x cW (x ^ 2), ← Nat.mul_assoc]
        _ = (cA * cW * x ^ 3) * (cH * y ^ 3) * (cL * y ^ 2) := by rw [hx]
        _ = (cA * cW * cH * x ^ 3) * y ^ 3 * (cL * y ^ 2) := by
              congr 1; rw [Nat.mul_assoc (cA * cW) (x ^ 3), Nat.mul_left_comm (x ^ 3) cH (y ^ 3),
                ← Nat.mul_assoc (cA * cW) cH, ← Nat.mul_assoc]
        _ = (cA * cW * cH * x ^ 3) * (cL * (y ^ 3 * y ^ 2)) := by
              rw [Nat.mul_assoc _ (y ^ 3) (cL * y ^ 2), Nat.mul_left_comm (y ^ 3) cL (y ^ 2)]
        _ = (cA * cW * cH * x ^ 3) * (cL * y ^ 5) := by rw [hy]
        _ = cA * cW * cH * cL * x ^ 3 * y ^ 5 := by
              rw [Nat.mul_assoc (cA * cW * cH) (x ^ 3) (cL * y ^ 5), Nat.mul_left_comm (x ^ 3) cL (y ^ 5),
                  ← Nat.mul_assoc (cA * cW * cH) cL, ← Nat.mul_assoc]
    rw [hreassoc] at hcomb; exact hcomb
  -- Conjecture A Near-Linear Bridge (`activeRootCount ≤ C_q * L_N ^ a`, `d = O(1)`, `H_max ≤ C_H * L_N`)
  have hconjA : ∀ H_max C_H C_q a : Nat,
      H_max ≤ C_H * L_N →
      (∀ v, v < dag.length → activeRootCount dag res.state.activeCrossEdge v qs ≤ C_q * L_N ^ a) →
      W_online ≤ C_q * 2 ^ d * L_N ^ a ∧
      onlineConjABound64C C_conjA n u W_online H_max ≤
        conjANearLinCoeff C_conjA C_q C_H d a * N * L_N ^ (2 * a + 5) := by
    intro H_max C_H C_q a hH hQeff
    have hW_polylog : W_online ≤ C_q * 2 ^ d * L_N ^ a := by
      apply maxWidth_le_of_all_le
      intro v hv
      have h1 := Nat.le_trans (hper v hv).1 (Nat.mul_le_mul_right (2 ^ d) (hQeff v hv))
      have h2 : C_q * L_N ^ a * 2 ^ d = C_q * 2 ^ d * L_N ^ a := by
        rw [Nat.mul_assoc, Nat.mul_comm (L_N ^ a) (2 ^ d), ← Nat.mul_assoc]
      rwa [h2] at h1
    refine ⟨hW_polylog, ?_⟩
    unfold onlineConjABound64C conjANearLinCoeff
    have hLa1 : 1 ≤ L_N ^ a := Nat.one_le_pow a L_N hLN1
    have hW1 : W_online + 1 ≤ (C_q * 2 ^ d + 1) * L_N ^ a := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hH1 : H_max + 1 ≤ (C_H + 1) * L_N := by
      rw [Nat.add_mul, Nat.one_mul]; omega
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
      have hNa1 : 1 ≤ N ^ a := Nat.one_le_pow a N hN1
      rw [Nat.pow_succ]; simpa [Nat.one_mul] using Nat.mul_le_mul_right N hNa1
    have hH_N : H_max ≤ 2 * C_H * N ^ (a + 1) := by
      have hm := Nat.mul_le_mul_left C_H hLN_le_2N
      rw [← Nat.mul_assoc, Nat.mul_comm C_H 2] at hm
      exact Nat.le_trans hH (Nat.le_trans hm (Nat.mul_le_mul_left (2 * C_H) hN_pow))
    have hArg : n + u + W_online + H_max + 1 ≤ (1 + C_q * 2 ^ (d + a) + 2 * C_H) * N ^ (a + 1) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; dsimp only [N] at hN_pow hW_N hH_N ⊢; omega
    have hLog : natLog2 (n + u + W_online + H_max + 1) + 1 ≤
        (natLog2 (1 + C_q * 2 ^ (d + a) + 2 * C_H) + a + 3) * L_N := by
      have h1 := Nat.le_trans (natLog2_mono hArg)
        (natLog2_mul_le (1 + C_q * 2 ^ (d + a) + 2 * C_H) (N ^ (a + 1)))
      have h2 := natLog2_pow_le N (a + 1)
      let K := natLog2 (1 + C_q * 2 ^ (d + a) + 2 * C_H)
      have hK : K + 2 ≤ (K + 2) * L_N := by simpa [Nat.mul_one] using Nat.mul_le_mul_left (K + 2) hLN1
      have hsp : (K + a + 3) * L_N = (K + 2) * L_N + (a + 1) * L_N := by
        have : K + a + 3 = (K + 2) + (a + 1) := by omega
        rw [this, Nat.add_mul]
      dsimp only [K, L_N] at hK hsp h2 ⊢; omega
    have hW2 : (W_online + 1) ^ 2 ≤ (C_q * 2 ^ d + 1) ^ 2 * L_N ^ (2 * a) := by
      have h1 := nat_pow_mono_base (k := 2) hW1
      rw [nat_mul_pow_eq, ← nat_pow_mul_eq, Nat.mul_comm a 2] at h1; exact h1
    have hH3 : (H_max + 1) ^ 3 ≤ (C_H + 1) ^ 3 * L_N ^ 3 := by
      have h1 := nat_pow_mono_base (k := 3) hH1; rwa [nat_mul_pow_eq] at h1
    have hL2 : (natLog2 (n + u + W_online + H_max + 1) + 1) ^ 2 ≤
        (natLog2 (1 + C_q * 2 ^ (d + a) + 2 * C_H) + a + 3) ^ 2 * L_N ^ 2 := by
      have h1 := nat_pow_mono_base (k := 2) hLog; rwa [nat_mul_pow_eq] at h1
    have hcomb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (C_conjA * N) hW2) hH3) hL2
    have hreassoc : ∀ (cA cW cH cL x y p : Nat),
        cA * x * (cW * y ^ p) * (cH * y ^ 3) * (cL * y ^ 2) =
        cA * cW * cH * cL * x * y ^ (p + 5) := by
      intro cA cW cH cL x y p
      have hy : y ^ p * (y ^ 3 * y ^ 2) = y ^ (p + 5) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
      calc
        cA * x * (cW * y ^ p) * (cH * y ^ 3) * (cL * y ^ 2)
            = cA * (x * (cW * (y ^ p * (cH * (y ^ 3 * (cL * y ^ 2)))))) := by simp only [Nat.mul_assoc]
        _ = cA * (cW * (x * (cH * (y ^ p * (cL * (y ^ 3 * y ^ 2)))))) := by
              rw [Nat.mul_left_comm (y ^ 3) cL (y ^ 2),
                  Nat.mul_left_comm (y ^ p) cH (cL * (y ^ 3 * y ^ 2)),
                  Nat.mul_left_comm x cW (cH * (y ^ p * (cL * (y ^ 3 * y ^ 2))))]
        _ = cA * (cW * (cH * (cL * (x * (y ^ p * (y ^ 3 * y ^ 2)))))) := by
              rw [Nat.mul_left_comm (y ^ p) cL (y ^ 3 * y ^ 2),
                  Nat.mul_left_comm x cH (cL * (y ^ p * (y ^ 3 * y ^ 2))),
                  Nat.mul_left_comm x cL (y ^ p * (y ^ 3 * y ^ 2))]
        _ = cA * cW * cH * cL * x * y ^ (p + 5) := by
              rw [hy]; simp only [Nat.mul_assoc]
    rw [hreassoc] at hcomb; exact hcomb
  exact ⟨by rw [heq.1]; exact hsp.1,
         hhier, hper, hstrict, hW_q, hmiss, hdeg7_const, hlog_plugin, hcubic, hconjA⟩

-- =============================================================================
-- SECTION 4: THEOREM 3 — Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses
--            (`LiftShieldedDiamondDAG 10` vs `CascadingSplitDAG 4`)
--            & Track 65B Grand Master Capstone
-- =============================================================================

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

/-- Pure-kernel witness checker for `LiftShieldedDiamondDAG 10`:
    - `21` gates, **EXACT `2^{10} = 1,024` static DAG paths** (`staticDiamondDepth = 10`)!
    - Low `(0, 1]` batch (`4` queries): `W_max = 1`, `splitDepth = 0`, `activeCrossDepth = 0`, `totalMisses = 2`!
    - Mixed `(0, 1] ∪ (11, ∞)` batch (`4` queries traversing ALL `10` diamond levels down to leaf `0`!):
      `splitDepth(actEdge) = 10` (`1,024` traversed paths!), YET **`activeCrossDepth = 0`**,
      **`strictActiveCrossDepth = 0`**, **`W_max = 2`**, **`totalMisses = 23 = 2 * 10 + 3`**! -/
def checkLiftShieldedDiamondK10 : Bool :=
  let dag := liftShieldedDiamondDAG 10
  let root := 20
  let qsLow : List (Nat × Dyad) := [(root, ⟨1, 3⟩), (root, ⟨3, 3⟩), (root, ⟨5, 3⟩), (root, ⟨7, 3⟩)]
  let qsMix : List (Nat × Dyad) := [(root, ⟨1, 1⟩), (root, ⟨3, 2⟩), (root, ⟨12, 0⟩), (root, ⟨13, 0⟩)]
  let resLow := runDAGQueriesCrossLog dag 4 emptyCrossState qsLow
  let resMix := runDAGQueriesCrossLog dag 4 emptyCrossState qsMix
  (dag.length == 21) &&
  (staticPathsTo dag 0 root == 1024) &&
  (staticDiamondDepth dag 0 root == 10) &&
  (maxWidth resLow.state.cache dag.length == 1) &&
  (splitDepth dag resLow.state.actEdge 0 root == 0) &&
  (activeCrossDepth dag resLow.state.activeCrossEdge 0 root == 0) &&
  (resLow.totalMisses == 2) &&
  (splitDepth dag resMix.state.actEdge 0 root == 10) &&
  (activeCrossDepth dag resMix.state.activeCrossEdge 0 root == 0) &&
  (strictActiveCrossDepth dag resMix.state.strictCrossEdge 0 root == 0) &&
  (maxWidth resMix.state.cache dag.length == 2) &&
  (resMix.totalMisses == 23)

/-- Pure-kernel witness checker for `BFContractedDiamondDAG 10`:
    `21` gates, **EXACT `2^{10} = 1,024` static DAG paths** (`staticDiamondDepth = 10`),
    collapsed by `8` unit-interval queries to `W_max = 1`, `splitDepth = 0`, `activeCrossDepth = 0`, `misses = 2`! -/
def checkBFContractedDiamondK10 : Bool :=
  let dag := bfContractedDiamondDAG 10
  let root := 20
  let qs : List (Nat × Dyad) :=
    [(root, ⟨1, 3⟩), (root, ⟨2, 3⟩), (root, ⟨3, 3⟩), (root, ⟨4, 3⟩),
     (root, ⟨5, 3⟩), (root, ⟨6, 3⟩), (root, ⟨7, 3⟩), (root, ⟨8, 3⟩)]
  let res := runDAGQueriesCrossLog dag 4 emptyCrossState qs
  (dag.length == 21) &&
  (staticPathsTo dag 0 root == 1024) &&
  (staticDiamondDepth dag 0 root == 10) &&
  (maxWidth res.state.cache dag.length == 1) &&
  (splitDepth dag res.state.actEdge 0 root == 0) &&
  (activeCrossDepth dag res.state.activeCrossEdge 0 root == 0) &&
  (strictActiveCrossDepth dag res.state.strictCrossEdge 0 root == 0) &&
  (res.totalMisses == 2)

/-- Pure-kernel contrast witness for unshielded `CascadingSplitDAG 4` (`Q = 1` at `5 / 2`):
    EXACT `W_online(Comb_4) = W_online(Step_4) = 16 = 2 ^ 4`,
    `staticDiamondDepth = splitDepth = activeCrossDepth = strictActiveCrossDepth = 4`,
    `activeCrossPathsTo = 16`! -/
def checkCascadingSplitK4Contrast : Bool :=
  let dag := cascadingSplitDAG 4
  let root := iterGate 4 4
  let comb := combGate 4 4
  let step := stepGate 4
  let qs : List (Nat × Dyad) := [(root, ⟨5, 1⟩)]
  let res := runDAGQueriesCrossLog dag 4 emptyCrossState qs
  (dag.length == 31) &&
  ((res.state.cache comb).length == 16) &&
  ((res.state.cache step).length == 16) &&
  (staticDiamondDepth dag comb root == 4) &&
  (splitDepth dag res.state.actEdge comb root == 4) &&
  (activeCrossDepth dag res.state.activeCrossEdge comb root == 4) &&
  (strictActiveCrossDepth dag res.state.strictCrossEdge comb root == 4) &&
  (activeCrossPathsTo dag res.state.activeCrossEdge comb root == 16)

/-- Pure-kernel checker verifying Theorem 2's 4-tier hierarchy AND exact active-crossing path bound
    across EVERY gate of BOTH `LiftShieldedDiamondDAG 10` (mixed) AND `CascadingSplitDAG 3`! -/
def checkFourTierHierarchyAndBoundWitness : Bool :=
  let dagL := liftShieldedDiamondDAG 10
  let qsL : List (Nat × Dyad) := [(20, ⟨1, 1⟩), (20, ⟨12, 0⟩)]
  let resL := runDAGQueriesCrossLog dagL 4 emptyCrossState qsL
  let okL := (List.range dagL.length).all (fun v =>
    let ds := strictActiveCrossDepth dagL resL.state.strictCrossEdge v 20
    let dc := activeCrossDepth dagL resL.state.activeCrossEdge v 20
    let da := splitDepth dagL resL.state.actEdge v 20
    let dt := staticDiamondDepth dagL v 20
    let w := (resL.state.cache v).length
    let p := sumBranchRootPaths dagL resL.state.activeCrossEdge v qsL
    (ds ≤ dc) && (dc ≤ da) && (da ≤ dt) && (w ≤ p))
  let dagC := cascadingSplitDAG 3
  let rC := iterGate 3 3
  let qsC : List (Nat × Dyad) := [(rC, ⟨5, 1⟩)]
  let resC := runDAGQueriesCrossLog dagC 4 emptyCrossState qsC
  let okC := (List.range dagC.length).all (fun v =>
    let ds := strictActiveCrossDepth dagC resC.state.strictCrossEdge v rC
    let dc := activeCrossDepth dagC resC.state.activeCrossEdge v rC
    let da := splitDepth dagC resC.state.actEdge v rC
    let dt := staticDiamondDepth dagC v rC
    let w := (resC.state.cache v).length
    let p := sumBranchRootPaths dagC resC.state.activeCrossEdge v qsC
    (ds ≤ dc) && (dc ≤ da) && (da ≤ dt) && (w ≤ p))
  okL && okC

/-- Pure-kernel (`∅` postulates) witness: `LiftShieldedDiamondDAG 10` (`2^{10} = 1,024` static DAG paths
    → `W_online ≤ 2`, `activeCrossDepth = 0`, `strictActiveCrossDepth = 0`, `misses = 2` low / `23` mixed)! -/
theorem witness_liftShieldedDiamondDAG_k10_collapse : checkLiftShieldedDiamondK10 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: `BFContractedDiamondDAG 10` (`2^{10} = 1,024` static DAG paths
    → `W_online = 1`, `splitDepth = activeCrossDepth = 0`, `totalMisses = 2`)! -/
theorem witness_bfContractedDiamondDAG_k10_collapse : checkBFContractedDiamondK10 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: Unshielded `CascadingSplitDAG 4` (`Q = 1` at `5 / 2`) achieves
    exact `W_online = 16 = 2 ^ 4`, `activeCrossDepth = strictActiveCrossDepth = 4`, `activeCrossPathsTo = 16`! -/
theorem witness_cascadingSplitDAG_k4_activeCross_contrast : checkCascadingSplitK4Contrast = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: 4-tier hierarchy and active-crossing width bound across
    ALL `21` gates of `LiftShieldedDiamondDAG 10` AND ALL `25` gates of `CascadingSplitDAG 3`! -/
theorem witness_fourTier_hierarchy_and_cross_bound : checkFourTierHierarchyAndBoundWitness = true := by decide +kernel

/-- **TRACK 65B GRAND MASTER CAPSTONE (`track65b_boss1_effective_split_depth_master` — 100% Choice-Free)**:
    Unifies ALL THREE machine-verified breakthroughs separating closed-UTLC diamond collapse
    (`HO_CantSq`: `229 → 0`) from abstract unshielded cascades (`CascadingSplitDAG k`: `W = 2^k`):
    1. **Theorem 1 (`theorem_lift_shielded_diamond_collapse`)**:
       EXPONENTIAL separation between static diamond paths (`2^k`, `staticDiamondDepth = k`) and
       true online width (`W_online ≤ 2`, `activeCrossDepth = 0`, `totalMisses ≤ 2k + 3`) across
       BOTH `LiftShieldedDiamondDAG k` (low `LiftShielded`, deep-traversal `SamePieceMerged`, & mixed)
       AND `BFContractedDiamondDAG k` (`W_online ≤ 1`, `splitDepth = 0`, `misses ≤ 2`);
    2. **Theorem 2 (`theorem_active_crossing_depth_bound_and_deg7_plugin`)**:
       Exact 4-tier hierarchy `strictActiveCrossDepth ≤ activeCrossDepth ≤ splitDepth ≤ staticDiamondDepth`,
       exact `W_online(v) ≤ activeRootCount · 2^{activeCrossDepth} ≤ Q · 2^{activeCrossDepth}`,
       direct `64C` Degree-`7(c+1)` (`>10×` tighter than `64B`'s `75(c+1)`!) & `O(N^{6(c+1)} · log N)` plug-in,
       AND exact Conjecture A near-linear bridge `O((n + u) · log^{2a+5}(n + u))` when
       `activeCrossDepth = O(1)` and `H_max = O(log(n + u))`;
    3. **Theorem 3 (Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses)**:
       `LiftShieldedDiamondDAG 10` (`1,024` static paths → `W ≤ 2`, `activeCrossDepth = 0`),
       `BFContractedDiamondDAG 10` (`1,024` static paths → `W = 1`, `activeCrossDepth = 0`),
       vs `CascadingSplitDAG 4` (`W = 16`, `activeCrossDepth = 4`), plus all-gate 4-tier hierarchy verification! -/
theorem track65b_boss1_effective_split_depth_master :
    -- (1) Theorem 1: Exponential Static-Path vs Online-Width Separation (`LiftShielded` + `BFContracted`)
    (∀ k C0 : Nat,
      DAGWF (liftShieldedDiamondDAG k) ∧
      staticPathsTo (liftShieldedDiamondDAG k) 0 (2 * k) = 2 ^ k ∧
      staticDiamondDepth (liftShieldedDiamondDAG k) 0 (2 * k) = k ∧
      (∀ qs : List (Nat × Dyad), QueriesMixedAt k qs →
        let dag := liftShieldedDiamondDAG k
        let res := runDAGQueriesCrossLog dag C0 emptyCrossState qs
        OutputsSound dag qs res.outputs ∧
        (∀ v, v < dag.length → activeCrossDepth dag res.state.activeCrossEdge v (2 * k) = 0) ∧
        maxWidth res.state.cache dag.length ≤ 2 ∧
        res.totalMisses ≤ 2 * k + 3) ∧
      (1 ≤ k → ∀ qs : List (Nat × Dyad), QueriesLowAt (2 * k) qs →
        let dag := bfContractedDiamondDAG k
        let res := runDAGQueriesCrossLog dag C0 emptyCrossState qs
        staticPathsTo dag 0 (2 * k) = 2 ^ k ∧
        splitDepth dag res.state.actEdge 0 (2 * k) = 0 ∧
        maxWidth res.state.cache dag.length ≤ 1 ∧
        res.totalMisses ≤ 2)) ∧
    -- (2) Theorem 2: Active-Crossing Depth Bound + 4-Tier Hierarchy + `64C` Degree-`7(c+1)` & Conjecture A Bridge
    (∀ (dag : List DAGGate), DAGWF dag → ∀ (C0 : Nat) (qs : List (Nat × Dyad)), QueriesValid dag.length qs →
      ∀ (n u B0 C_grand C_log C_conjA d : Nat),
        dag.length ≤ B0 * (n + u + 1) → qs.length ≤ B0 * (n + u + 1) →
        (∀ v, v < dag.length → ∀ q ∈ qs,
          activeCrossDepth dag (runDAGQueriesCrossLog dag C0 emptyCrossState qs).state.activeCrossEdge v q.1 ≤ d) →
        let res := runDAGQueriesCrossLog dag C0 emptyCrossState qs
        let W := maxWidth res.state.cache dag.length
        let N := n + u + 1
        let L_N := natLog2 N + 1
        (∀ v p, p < dag.length →
          strictActiveCrossDepth dag res.state.strictCrossEdge v p ≤ activeCrossDepth dag res.state.activeCrossEdge v p ∧
          activeCrossDepth dag res.state.activeCrossEdge v p ≤ splitDepth dag res.state.actEdge v p ∧
          splitDepth dag res.state.actEdge v p ≤ staticDiamondDepth dag v p) ∧
        W ≤ qs.length * 2 ^ d ∧
        (∀ c L : Nat, d ≤ c * L → 2 ^ L ≤ N →
          W ≤ B0 * N ^ (c + 1) ∧
          onlineGrandBound64C C_grand n u W ≤ C_grand * (B0 + 1) ^ 7 * N ^ (7 * (c + 1)) ∧
          onlineLogBound64C C_log n u W ≤
            C_log * (B0 + 1) ^ 6 * (natLog2 (B0 + 1) + c + 3) * N ^ (6 * (c + 1)) * L_N) ∧
        (∀ H_max C_H C_q a : Nat,
          H_max ≤ C_H * L_N →
          (∀ v, v < dag.length → activeRootCount dag res.state.activeCrossEdge v qs ≤ C_q * L_N ^ a) →
          onlineConjABound64C C_conjA n u W H_max ≤
            conjANearLinCoeff C_conjA C_q C_H d a * N * L_N ^ (2 * a + 5))) ∧
    -- (3) Theorem 3: Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses
    (checkLiftShieldedDiamondK10 = true ∧
     checkBFContractedDiamondK10 = true ∧
     checkCascadingSplitK4Contrast = true ∧
     checkFourTierHierarchyAndBoundWitness = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k C0
    have h1 := theorem_lift_shielded_diamond_collapse k C0
    refine ⟨h1.1.1, h1.1.2.2.1, h1.1.2.2.2, ?_, ?_⟩
    · intro qs hmix
      have hm := h1.2.1 qs hmix
      exact ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩
    · intro hk qs hlow
      have hb := h1.2.2.2.2.2.2 hk qs hlow
      exact ⟨h1.2.2.2.2.1, hb.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  · intro dag hwf C0 qs hq n u B0 C_grand C_log C_conjA d hS hQ hd
    have h2 := theorem_active_crossing_depth_bound_and_deg7_plugin dag hwf C0 qs hq n u B0 C_grand C_log C_conjA d hS hQ hd
    refine ⟨h2.2.1, h2.2.2.2.2.1, ?_, ?_⟩
    · intro c L hcl h2L
      have hl := h2.2.2.2.2.2.2.2.1 c L hcl h2L
      exact ⟨hl.1, hl.2.2.1, hl.2.2.2⟩
    · intro H_max C_H C_q a hH hQeff
      exact (h2.2.2.2.2.2.2.2.2.2 H_max C_H C_q a hH hQeff).2
  · exact ⟨witness_liftShieldedDiamondDAG_k10_collapse,
           witness_bfContractedDiamondDAG_k10_collapse,
           witness_cascadingSplitDAG_k4_activeCross_contrast,
           witness_fourTier_hierarchy_and_cross_bound⟩

end S8S10.Boss1EffectiveSplitDepthAndLiftShielding
