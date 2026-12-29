/-!
# Sprint 67 — Track 67B1 (`s8s10-cdd101`):
# Horton–Strahler `1Q` Call-Tree Polynomial Width Theorem & Direct `66C` Degree-`4` Boss-1 Plugin

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens across BOTH code AND comments
- 100% constructive and choice-free across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all pure-kernel `by decide +kernel` witnesses + observational parity theorems
   depend on ZERO foundational postulates (`∅`)).

### Headline Theorems Proved
1. **`theorem_strahler_tree_leaves_le_binom_sum`**:
   Exact combinatorial Horton–Strahler binary call-tree leaf bound
   `ctLeaves T ≤ binomSum (ctHeight T) (ctStrahler T) ≤ (ctHeight T + 1) ^ (ctStrahler T)`,
   sharp small-`s` closed forms (`s = 0 ⇒ ≤ 1`, `s = 1 ⇒ ≤ L + 1`,
   `s = 2 ⇒ ≤ L * (L + 1) / 2 + 1 ≤ (L + 1)^2`),
   lower-bound tightness (`s ≤ ctStrahler T ⇒ 2 ^ s ≤ ctLeaves T`),
   AND exact extremal achievability (`fullBinaryCallTree s`, `binomMaxCallTree L s`)!
2. **`theorem_strahler1Q_bound_implies_poly_width`**:
   Exact instrumented `evalGateStrahlerLog` / `runDAGQueriesStrahlerLog` on `CompDAG`
   (with `∅`-postulate bit-for-bit parity `evalGateStrahlerLog_eq_evalGate`!),
   exact per-gate miss-leaf conservation `(cache v).length = sum1QGateLeaves`,
   full 6-tier monotone hierarchy
   `strahler1Q ≤ callTreeHeight1Q ≤ activeCrossDepth1Q ≤ activeCrossDepth ≤ splitDepth ≤ staticDiamondDepth`,
   and polynomial width `W_online ≤ Q · binomSum S s ≤ Q · (S + 1)^s`
   (and for `s = 2`: `W_online ≤ Q · (S * (S + 1) / 2 + 1)`),
   `totalMisses ≤ S · Q · (S + 1)^s`!
3. **Exponential Separation (`linearCombDAG k` vs `cascadingSplitDAG k`)**:
   - `theorem_linearCombDAG_exponential_separation`: `∀ k ≥ 1`, `linearCombDAG k` (`2k + 4` gates)
     has `activeCrossDepth1Q = k` (`66B`'s `2^{D_1Q} = 2^k` — exponential!),
     YET `strahler1Q = 1`, `ctStrahler = 1`, `W_online = k + 1` (linear, zero-slack)!
   - `theorem_cascadingSplitDAG_strahler_tight`: `∀ k`, `cascadingSplitDAG k` (`6k + 7` gates)
     achieves exact `projectGateCallTree = fullBinaryCallTree k`, `strahler1Q = k`,
     `W_online(Step_k) = W_online(Comb_k) = 2^k`!
4. **`theorem_strahler1Q_const_implies_66c_detPolyRAM`**:
   Direct plug-in into Sprint `66C`'s Degree-`4` (`onlineDeg4Bound66C`), Cubic-Polylog
   (`onlineCubicLogLog66C`, `onlineCubicPolylog66C`), and Tri-Linear Conjecture A Bridge
   (`onlineTrilinearLogLog66C`, `onlineTrilinearPolylog66C`):
   - `max_q strahler1Q ≤ s` ⇒ UNCONDITIONAL `DetPolyRAM(n + u)` of explicit degree **`4 * (s + 1)`**
     (for `s = 2`: **`O((n + u)^{12})`**) AND **`O((n + u)^{3(s+1)} · log^3(n+u) · log log(n+u))`**!
   - `max_q strahler1Q ≤ 2 ∧ H_max = O(log(n + u))` ⇒ **`O((n + u)^4 · log^4(n+u) · log log(n+u))`**
     & **`O((n + u)^4 · log^5(n+u))`** via `66C`'s tri-linear bridge!
5. **`∅`-Postulate `by decide +kernel` Witnesses + Grand Capstone (`track67b1_strahler_1q_calltree_poly_width_master`)**.
-/

namespace S8S10.Strahler1QCallTreePolyWidth

-- =============================================================================
-- SECTION 0: Constructive Signed Dyadic Rationals `Dyad`, `DyadHomeo`,
--            `MergedBitPiece`, Executable `CompDAG` Engine, & `natLog2` Utilities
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

def Eqv (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)

def Le (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)

def Lt (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)

def leb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int))

def ltb (a b : Dyad) : Bool :=
  decide (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int))

theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by
  unfold leb Le; exact decide_eq_true_iff

theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by
  unfold ltb Lt; exact decide_eq_true_iff

theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by
  unfold leb Lt; rw [decide_eq_false_iff_not, Int.not_le]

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
  · simp only [h, ite_true]; rw [Int.pow_add, Int.add_mul, Int.add_mul]
    have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by
      rw [← Int.pow_add, show (b.exp - a.exp) + a.exp = b.exp by omega]
    rw [Int.mul_assoc, ← Int.mul_assoc (2 ^ (b.exp - a.exp) : Int), hpow, ← Int.mul_assoc, Int.mul_assoc b.num]
  · simp only [h, ite_false]; rw [Int.pow_add, Int.add_mul, Int.add_mul]
    have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by
      rw [← Int.pow_add, show (a.exp - b.exp) + b.exp = a.exp by omega]
    rw [int_mul_swap a.num, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int),
        ← Int.mul_assoc (2 ^ (a.exp - b.exp) : Int), hpow, ← Int.mul_assoc, int_mul_swap a.num, Int.mul_assoc b.num]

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
        ← Int.mul_assoc (2 ^ (a.exp - b.exp) : Int), hpow, ← Int.mul_assoc, int_mul_swap a.num, Int.mul_assoc b.num]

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

private theorem add_sub_congr_terms {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
      a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) ∧
    b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
      b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
  simp only [Eqv] at ha hb
  constructor
  · rw [← Int.mul_assoc, int_mul_swap a1.num, ha, int_mul_swap (a2.num * (2 ^ a1.exp : Int)),
        int_mul_swap a2.num, Int.mul_assoc (a2.num * (2 ^ b2.exp : Int))]
  · rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), ← Int.mul_assoc, int_mul_swap b1.num, hb,
        int_mul_swap (b2.num * (2 ^ b1.exp : Int)), int_mul_swap b2.num,
        Int.mul_assoc (b2.num * (2 ^ a2.exp : Int)), Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]

theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  have ⟨t1, t2⟩ := add_sub_congr_terms ha hb
  unfold Eqv add; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul, t1, t2]

theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (sub a1 b1) (sub a2 b2) := by
  have ⟨t1, t2⟩ := add_sub_congr_terms ha hb
  unfold Eqv sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul, t1, t2]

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
    have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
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
    have h1 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    have h2 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    rw [h1, h2, ← Int.mul_assoc, ← Int.mul_assoc]
    exact ⟨int_mul_le_cancel_right_pos hp, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩

theorem scale2_add_dyad (a b : Dyad) (s : Int) :
    Eqv (scale2 (add a b) s) (add (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold scale2 add Eqv; dsimp only; rw [Int.add_mul, int_mul_swap a.num, int_mul_swap b.num]
  | negSucc k =>
    unfold scale2 add Eqv; dsimp only
    have h1 : (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) = (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; congr 1; omega
    have h2 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    have h3 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    rw [h1, h2, h3, Int.add_mul, Int.add_mul]; simp only [Int.mul_assoc]
    rw [Int.mul_comm (2 ^ (a.exp + b.exp + k + 1) : Int) (2 ^ (k + 1) : Int)]

theorem scale2_sub_dyad (a b : Dyad) (s : Int) :
    Eqv (scale2 (sub a b) s) (sub (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k =>
    unfold scale2 sub Eqv; dsimp only; rw [Int.sub_mul, int_mul_swap a.num, int_mul_swap b.num]
  | negSucc k =>
    unfold scale2 sub Eqv; dsimp only
    have h1 : (2 ^ (a.exp + k + 1 + (b.exp + k + 1)) : Int) = (2 ^ (a.exp + b.exp + k + 1) : Int) * (2 ^ (k + 1) : Int) := by
      rw [← Int.pow_add]; congr 1; omega
    have h2 : (2 ^ (b.exp + k + 1) : Int) = (2 ^ b.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    have h3 : (2 ^ (a.exp + k + 1) : Int) = (2 ^ a.exp : Int) * (2 ^ (k + 1) : Int) := by rw [← Int.pow_add]; rfl
    rw [h1, h2, h3, Int.sub_mul, Int.sub_mul]; simp only [Int.mul_assoc]
    rw [Int.mul_comm (2 ^ (a.exp + b.exp + k + 1) : Int) (2 ^ (k + 1) : Int)]

theorem scale2_scale2_nat_neg (a : Dyad) (j r : Nat) :
    Eqv (scale2 (scale2 a (j : Int)) (-(r : Int))) (scale2 a ((j : Int) - (r : Int))) := by
  by_cases h : r ≤ j
  · have hdiff : (j : Int) - (r : Int) = ((j - r : Nat) : Int) := by omega
    rw [hdiff]
    cases r with
    | zero => simp only [Nat.sub_zero, Int.natCast_zero, Int.neg_zero]; exact scale2_zero _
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
  rw [hz] at h; exact eqv_trans h (scale2_zero a)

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
  unfold betaFreeBridge comp; dsimp only
  have h1 := lift_of_le_one w hx
  have hx2 : Dyad.Le x Dyad.two := Dyad.le_trans hx (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  exact Dyad.eqv_trans (genX.congr h1) (genX_of_le_two hx2)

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

def apply (pc : MergedBitPiece) (x : Dyad) : Dyad :=
  Dyad.addAlign (Dyad.scale2Align x pc.slope) pc.offset

theorem apply_eqv_std (pc : MergedBitPiece) (x : Dyad) :
    Dyad.Eqv (pc.apply x) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) :=
  Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 x pc.slope) (Dyad.eqv_refl _))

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
      | id | genx | genX => rfl
      | lift u | bfBridge u | nbBridge u =>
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
      | id | genx | genX => simp [insertAt, hne]
      | lift u | bfBridge u =>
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

-- General list, power, and `natLog2` constructive utilities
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

def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + natLog2Aux fuel (n / 2)

def natLog2 (n : Nat) : Nat := natLog2Aux n n

theorem natLog2Aux_fuel_irrel : ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → natLog2Aux f1 n = natLog2Aux f2 n
  | 0, f2, n, h1, _ => by
    have h0 : n = 0 := by omega
    subst h0; cases f2 <;> rfl
  | f1 + 1, 0, n, _, h2 => by
    have h0 : n = 0 := by omega
    subst h0; rfl
  | f1 + 1, f2 + 1, n, h1, h2 => by
    unfold natLog2Aux
    by_cases hle : n ≤ 1
    · simp [hle]
    · simp only [hle, ite_false]
      rw [natLog2Aux_fuel_irrel f1 f2 (n / 2) (by omega) (by omega)]

theorem natLog2_eq_of_le_fuel {n fuel : Nat} (h : n ≤ fuel) : natLog2Aux fuel n = natLog2 n :=
  natLog2Aux_fuel_irrel fuel n n h (Nat.le_refl n)

theorem natLog2_mono {a b : Nat} (h : a ≤ b) : natLog2 a ≤ natLog2 b := by
  have aux : ∀ fuel a b, a ≤ b → b ≤ fuel → natLog2Aux fuel a ≤ natLog2Aux fuel b := by
    intro fuel
    induction fuel with
    | zero => intro a b _ _; exact Nat.le_refl 0
    | succ f ih =>
      intro a b hab hbf
      unfold natLog2Aux
      by_cases ha : a ≤ 1
      · simp [ha]
      · have hb : ¬ (b ≤ 1) := by omega
        simp only [ha, hb, ite_false]
        have := ih (a / 2) (b / 2) (Nat.div_le_div_right hab) (by omega)
        omega
  rw [← natLog2_eq_of_le_fuel (Nat.le_trans h (Nat.le_refl b)), ← natLog2_eq_of_le_fuel (Nat.le_refl b)]
  exact aux b a b h (Nat.le_refl b)

theorem natLog2_pow_bound (n : Nat) : n < 2 ^ (natLog2 n + 1) := by
  have aux : ∀ fuel n, n ≤ fuel → n < 2 ^ (natLog2Aux fuel n + 1) := by
    intro fuel
    induction fuel with
    | zero =>
      intro n hn
      have h0 : n = 0 := by omega
      subst h0; decide
    | succ f ih =>
      intro n hn
      unfold natLog2Aux
      by_cases h1 : n ≤ 1
      · simp only [h1, ite_true]; omega
      · simp only [h1, ite_false]
        have hih := ih (n / 2) (by omega)
        have hpow : 2 ^ (1 + natLog2Aux f (n / 2) + 1) = 2 * 2 ^ (natLog2Aux f (n / 2) + 1) := by
          rw [show 1 + natLog2Aux f (n / 2) + 1 = (natLog2Aux f (n / 2) + 1) + 1 by omega, Nat.pow_succ]; omega
        omega
  exact aux n n (Nat.le_refl n)

theorem natLog2_pow_lower {n : Nat} (hn : 1 ≤ n) : 2 ^ natLog2 n ≤ n := by
  have aux : ∀ fuel n, 1 ≤ n → n ≤ fuel → 2 ^ natLog2Aux fuel n ≤ n := by
    intro fuel
    induction fuel with
    | zero => intro n h1 h2; omega
    | succ f ih =>
      intro n h1 h2
      unfold natLog2Aux
      by_cases hle : n ≤ 1
      · simp only [hle, ite_true]; omega
      · simp only [hle, ite_false]
        have hih := ih (n / 2) (by omega) (by omega)
        have hpow : 2 ^ (1 + natLog2Aux f (n / 2)) = 2 * 2 ^ natLog2Aux f (n / 2) := by
          rw [Nat.add_comm, Nat.pow_succ]; omega
        omega
  exact aux n n hn (Nat.le_refl n)

theorem natLog2_le_self (n : Nat) : natLog2 n ≤ n := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ m =>
    have hlo := natLog2_pow_lower (n := m + 1) (by omega)
    have hlin : ∀ k, k ≤ 2 ^ k := by
      intro k; induction k with
      | zero => decide
      | succ r ihr => rw [Nat.pow_succ]; have := Nat.two_pow_pos r; omega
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

theorem natLog2_succ_mul_bound {K L : Nat} (hL : 1 ≤ L) :
    natLog2 (K * L) + 1 ≤ (natLog2 K + 2) * (natLog2 L + 1) := by
  have h1 := natLog2_mul_le K L
  have hsp : (natLog2 K + 2) * (natLog2 L + 1) = natLog2 K * (natLog2 L + 1) + 2 * (natLog2 L + 1) := Nat.add_mul _ _ _
  have h4 : natLog2 K ≤ natLog2 K * (natLog2 L + 1) := by
    simpa [Nat.mul_one] using Nat.mul_le_mul_left (natLog2 K) (by omega : 1 ≤ natLog2 L + 1)
  have _ := hL
  omega

-- =============================================================================
-- SECTION 1: EXACT COMBINATORIAL HORTON–STRAHLER CALL-TREE LEAF BOUND
--            (`CallTree`, `ctHeight`, `ctStrahler`, `ctLeaves`, `natChoose`,
--             `binomSum`, `theorem_strahler_tree_leaves_le_binom_sum`,
--             closed forms `s = 0, 1, 2`, lower bound `2^s`, & extremal trees)
-- =============================================================================

/-- Binary recursion call tree representing active-crossing splits during a single query. -/
inductive CallTree where
  | leaf : CallTree
  | node (l r : CallTree) : CallTree
  deriving DecidableEq, Repr

/-- Height (maximum binary split depth along any root-to-leaf path) of a `CallTree`. -/
def ctHeight : CallTree → Nat
  | .leaf => 0
  | .node l r => 1 + Nat.max (ctHeight l) (ctHeight r)

/-- Horton–Strahler combination operator: increments by `+1` ONLY on equal child orders! -/
def strahlerCombine (sl sr : Nat) : Nat :=
  if sl == sr then sl + 1 else Nat.max sl sr

/-- Horton–Strahler balanced-doubling order of a binary `CallTree`. -/
def ctStrahler : CallTree → Nat
  | .leaf => 0
  | .node l r => strahlerCombine (ctStrahler l) (ctStrahler r)

/-- Active-crossing leaf count of a binary `CallTree`. -/
def ctLeaves : CallTree → Nat
  | .leaf => 1
  | .node l r => ctLeaves l + ctLeaves r

theorem ctLeaves_pos : ∀ T : CallTree, 1 ≤ ctLeaves T
  | .leaf => Nat.le_refl 1
  | .node l r => by
    unfold ctLeaves
    have hl := ctLeaves_pos l
    have hr := ctLeaves_pos r
    omega

theorem strahlerCombine_ge_left (a b : Nat) : a ≤ strahlerCombine a b := by
  unfold strahlerCombine
  cases h : (a == b) with
  | true => simp only [ite_true]; omega
  | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.le_max_left a b

theorem strahlerCombine_ge_right (a b : Nat) : b ≤ strahlerCombine a b := by
  unfold strahlerCombine
  cases h : (a == b) with
  | true =>
    have hab : a = b := beq_iff_eq.mp h
    simp only [ite_true]; omega
  | false => simp only [Bool.false_eq_true, ite_false]; exact Nat.le_max_right a b

private theorem nat_beq_self (n : Nat) : (n == n) = true := decide_eq_true rfl

private theorem nat_beq_succ_self (s : Nat) : ((s + 1) == s) = false := by
  cases h : ((s + 1) == s) with
  | false => rfl
  | true => have := beq_iff_eq.mp h; omega

theorem strahlerCombine_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    strahlerCombine a1 b1 ≤ strahlerCombine a2 b2 := by
  unfold strahlerCombine
  cases h1 : (a1 == b1) with
  | true =>
    have heq1 : a1 = b1 := beq_iff_eq.mp h1
    simp only [ite_true]
    cases h2 : (a2 == b2) with
    | true => simp only [ite_true]; omega
    | false =>
      have hne2 : a2 ≠ b2 := fun heq => by rw [heq, nat_beq_self] at h2; cases h2
      simp only [Bool.false_eq_true, ite_false]
      have : a1 + 1 ≤ Nat.max a2 b2 := by
        by_cases hlt : a1 < a2
        · exact Nat.le_trans (by omega : a1 + 1 ≤ a2) (Nat.le_max_left a2 b2)
        · exact Nat.le_trans (by omega : a1 + 1 ≤ b2) (Nat.le_max_right a2 b2)
      exact this
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hmax : Nat.max a1 b1 ≤ Nat.max a2 b2 :=
      Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left _ _), Nat.le_trans hb (Nat.le_max_right _ _)⟩
    cases h2 : (a2 == b2) with
    | true =>
      have heq2 : a2 = b2 := beq_iff_eq.mp h2
      simp only [ite_true]
      have : Nat.max a2 b2 = a2 := by subst heq2; exact Nat.max_eq_left (Nat.le_refl a2)
      omega
    | false => simp only [Bool.false_eq_true, ite_false]; exact hmax

theorem ctStrahler_le_ctHeight : ∀ T : CallTree, ctStrahler T ≤ ctHeight T
  | .leaf => Nat.le_refl 0
  | .node l r => by
    have hl := ctStrahler_le_ctHeight l
    have hr := ctStrahler_le_ctHeight r
    unfold ctStrahler ctHeight strahlerCombine
    cases h : (ctStrahler l == ctStrahler r) with
    | true =>
      simp only [ite_true]
      have : ctHeight l ≤ Nat.max (ctHeight l) (ctHeight r) := Nat.le_max_left _ _
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have : Nat.max (ctStrahler l) (ctStrahler r) ≤ Nat.max (ctHeight l) (ctHeight r) :=
        Nat.max_le.mpr ⟨Nat.le_trans hl (Nat.le_max_left _ _), Nat.le_trans hr (Nat.le_max_right _ _)⟩
      omega

/-- Exact lower-bound tightness for Horton–Strahler order: `2 ^ ctStrahler T ≤ ctLeaves T`! -/
theorem two_pow_ctStrahler_le_ctLeaves : ∀ T : CallTree, 2 ^ ctStrahler T ≤ ctLeaves T
  | .leaf => Nat.le_refl 1
  | .node l r => by
    have ihl := two_pow_ctStrahler_le_ctLeaves l
    have ihr := two_pow_ctStrahler_le_ctLeaves r
    unfold ctStrahler ctLeaves strahlerCombine
    cases h : (ctStrahler l == ctStrahler r) with
    | true =>
      have heq : ctStrahler l = ctStrahler r := beq_iff_eq.mp h
      simp only [ite_true]
      rw [heq] at ihl
      rw [heq, Nat.pow_succ]; omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases hge : ctStrahler l ≥ ctStrahler r
      · have hmax : Nat.max (ctStrahler l) (ctStrahler r) = ctStrahler l := Nat.max_eq_left hge
        rw [hmax]; omega
      · have hmax : Nat.max (ctStrahler l) (ctStrahler r) = ctStrahler r := Nat.max_eq_right (by omega)
        rw [hmax]; omega

/-- Constructive Pascal's triangle binomial coefficient `natChoose n k = C(n, k)` (`Init`-only). -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_zero_right (n : Nat) : natChoose n 0 = 1 := by cases n <;> rfl
theorem natChoose_one_right : ∀ n : Nat, natChoose n 1 = n
  | 0 => rfl
  | n + 1 => by unfold natChoose; rw [natChoose_zero_right, natChoose_one_right n]; omega

theorem natChoose_two_right : ∀ n : Nat, natChoose n 2 = n * (n - 1) / 2
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold natChoose
    rw [natChoose_one_right (n + 1), natChoose_two_right (n + 1)]
    have hev : (n + 1) * n % 2 = 0 := by
      cases h : n % 2 with
      | zero =>
        have hdiv : n = 2 * (n / 2) := by omega
        rw [hdiv, show (2 * (n / 2) + 1) * (2 * (n / 2)) = 2 * ((2 * (n / 2) + 1) * (n / 2)) by ac_rfl]
        exact Nat.mul_mod_right 2 _
      | succ r =>
        have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd, Nat.mul_assoc]
        exact Nat.mul_mod_right 2 _
    have hmul : (n + 2) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have hsub : n + 2 - 1 = n + 1 := by omega
    have hsub1 : n + 1 - 1 = n := by omega
    rw [hsub, hsub1, hmul]
    have hdiv_add : ((n + 1) * n + 2 * (n + 1)) / 2 = (n + 1) * n / 2 + (n + 1) := by
      have hk : (n + 1) * n = 2 * ((n + 1) * n / 2) := by omega
      calc ((n + 1) * n + 2 * (n + 1)) / 2
          = (2 * ((n + 1) * n / 2) + 2 * (n + 1)) / 2 := by rw [← hk]
        _ = (2 * ((n + 1) * n / 2 + (n + 1))) / 2 := by rw [← Nat.mul_add]
        _ = (n + 1) * n / 2 + (n + 1) := Nat.mul_div_cancel_left _ (by decide)
    rw [hdiv_add]; omega

theorem natChoose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → natChoose n k = 0
  | 0, 0, h => False.elim (by omega)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => False.elim (by omega)
  | n + 1, k + 1, h => by
    unfold natChoose
    rw [natChoose_eq_zero_of_lt (by omega : n < k), natChoose_eq_zero_of_lt (by omega : n < k + 1)]

/-- Prefix binomial sum `binomSum L s = ∑_{i = 0}^{s} C(L, i)`. -/
def binomSum (L : Nat) : Nat → Nat
  | 0 => natChoose L 0
  | s + 1 => binomSum L s + natChoose L (s + 1)

theorem binomSum_zero_right (L : Nat) : binomSum L 0 = 1 := natChoose_zero_right L

theorem binomSum_zero_left : ∀ s : Nat, binomSum 0 s = 1
  | 0 => rfl
  | s + 1 => by unfold binomSum; rw [binomSum_zero_left s]; rfl

theorem binomSum_one_right (L : Nat) : binomSum L 1 = L + 1 := by
  unfold binomSum; rw [binomSum_zero_right, natChoose_one_right]; omega

theorem binomSum_two_right (L : Nat) : binomSum L 2 = L * (L + 1) / 2 + 1 := by
  unfold binomSum; rw [binomSum_one_right, natChoose_two_right]
  cases L with
  | zero => rfl
  | succ m =>
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hmul : (m + 1) * (m + 2) = (m + 1) * m + 2 * (m + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have hev : (m + 1) * m % 2 = 0 := by
      cases h : m % 2 with
      | zero =>
        have hdiv : m = 2 * (m / 2) := by omega
        rw [hdiv, show (2 * (m / 2) + 1) * (2 * (m / 2)) = 2 * ((2 * (m / 2) + 1) * (m / 2)) by ac_rfl]
        exact Nat.mul_mod_right 2 _
      | succ _ =>
        have hodd : m + 1 = 2 * (m / 2 + 1) := by omega
        rw [hodd, Nat.mul_assoc]
        exact Nat.mul_mod_right 2 _
    have hk : (m + 1) * m = 2 * ((m + 1) * m / 2) := by omega
    rw [hmul, hk, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide)]; omega

theorem binomSum_two_le_sq (L : Nat) : L * (L + 1) / 2 + 1 ≤ (L + 1) ^ 2 := by
  have hsq : (L + 1) ^ 2 = L * (L + 1) + (L + 1) := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm L (L + 1)]
  have hhalf : L * (L + 1) / 2 ≤ L * (L + 1) := Nat.div_le_self _ 2
  omega

/-- Fundamental Pascal recurrence for prefix binomial sums:
    `binomSum (L + 1) (s + 1) = binomSum L (s + 1) + binomSum L s`! -/
theorem binomSum_succ_succ (L : Nat) :
    ∀ s : Nat, binomSum (L + 1) (s + 1) = binomSum L (s + 1) + binomSum L s
  | 0 => by
    rw [binomSum_one_right, binomSum_one_right, binomSum_zero_right]
  | s + 1 => by
    have ih := binomSum_succ_succ L s
    change binomSum (L + 1) (s + 1) + natChoose (L + 1) (s + 2) =
           (binomSum L (s + 1) + natChoose L (s + 2)) + (binomSum L s + natChoose L (s + 1))
    have hpas : natChoose (L + 1) (s + 2) = natChoose L (s + 1) + natChoose L (s + 2) := rfl
    omega

theorem binomSum_mono_s (L : Nat) {s1 s2 : Nat} (h : s1 ≤ s2) :
    binomSum L s1 ≤ binomSum L s2 := by
  have hsp : s2 = s1 + (s2 - s1) := by omega
  rw [hsp]
  generalize hd : s2 - s1 = d
  clear hd hsp h s2
  induction d with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [← Nat.add_assoc]
    change binomSum L s1 ≤ binomSum L (s1 + r) + natChoose L (s1 + r + 1)
    omega

theorem binomSum_mono_L {L1 L2 : Nat} (h : L1 ≤ L2) (s : Nat) :
    binomSum L1 s ≤ binomSum L2 s := by
  have hstep : ∀ L s, binomSum L s ≤ binomSum (L + 1) s := fun L s => by
    cases s with
    | zero => rw [binomSum_zero_right, binomSum_zero_right]; exact Nat.le_refl 1
    | succ k => rw [binomSum_succ_succ]; omega
  have hsp : L2 = L1 + (L2 - L1) := by omega
  rw [hsp]
  generalize hd : L2 - L1 = d
  clear hd hsp h L2
  induction d with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [← Nat.add_assoc]
    exact Nat.le_trans ih (hstep (L1 + r) s)

theorem binomSum_eq_two_pow_of_le {L s : Nat} (h : L ≤ s) : binomSum L s = 2 ^ L := by
  induction L generalizing s with
  | zero => exact binomSum_zero_left s
  | succ m ih =>
    cases s with
    | zero => exact False.elim (by omega)
    | succ k =>
      rw [binomSum_succ_succ, ih (by omega : m ≤ k + 1), ih (by omega : m ≤ k), Nat.pow_succ]; omega

theorem pow_add_pow_le_succ_pow (a : Nat) : ∀ k : Nat, a ^ (k + 1) + a ^ k ≤ (a + 1) ^ (k + 1)
  | 0 => by rw [Nat.pow_one, Nat.pow_zero, Nat.pow_one]; exact Nat.le_refl (a + 1)
  | k + 1 => by
    have ih := pow_add_pow_le_succ_pow a k
    have hmul := Nat.mul_le_mul_right (a + 1) ih
    have hp1 : (a + 1) ^ (k + 2) = (a + 1) ^ (k + 1) * (a + 1) := Nat.pow_succ (a + 1) (k + 1)
    have hp2 : a ^ (k + 2) = a ^ (k + 1) * a := Nat.pow_succ a (k + 1)
    have hp3 : a ^ (k + 1) = a ^ k * a := Nat.pow_succ a k
    have hexp : (a ^ (k + 1) + a ^ k) * (a + 1) = a ^ (k + 2) + a ^ (k + 1) + a ^ (k + 1) + a ^ k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, ← hp2, ← hp3]; omega
    change a ^ (k + 2) + a ^ (k + 1) ≤ (a + 1) ^ (k + 2)
    omega

/-- Exact polynomial domination of prefix binomial sums: `binomSum L s ≤ (L + 1) ^ s`! -/
theorem binomSum_le_pow (L : Nat) : ∀ s : Nat, binomSum L s ≤ (L + 1) ^ s := by
  induction L with
  | zero => intro s; rw [binomSum_zero_left, Nat.zero_add, Nat.one_pow]; exact Nat.le_refl 1
  | succ m ih =>
    intro s
    cases s with
    | zero => rw [binomSum_zero_right, Nat.pow_zero]; exact Nat.le_refl 1
    | succ k =>
      rw [binomSum_succ_succ]
      have h1 := ih (k + 1)
      have h2 := ih k
      have h3 := pow_add_pow_le_succ_pow (m + 1) k
      omega

/-- Exact Horton–Strahler binary call-tree leaf bound by prefix binomial sums:
    `ctLeaves T ≤ binomSum (ctHeight T) (ctStrahler T)`! -/
theorem ctLeaves_le_binomSum : ∀ T : CallTree, ctLeaves T ≤ binomSum (ctHeight T) (ctStrahler T)
  | .leaf => Nat.le_refl 1
  | .node l r => by
    have ihl := ctLeaves_le_binomSum l
    have ihr := ctLeaves_le_binomSum r
    let L' := Nat.max (ctHeight l) (ctHeight r)
    have hL : ctHeight (.node l r) = L' + 1 := by unfold ctHeight; dsimp only [L']; omega
    have hll : binomSum (ctHeight l) (ctStrahler l) ≤ binomSum L' (ctStrahler l) :=
      binomSum_mono_L (Nat.le_max_left _ _) _
    have hrr : binomSum (ctHeight r) (ctStrahler r) ≤ binomSum L' (ctStrahler r) :=
      binomSum_mono_L (Nat.le_max_right _ _) _
    rw [hL]; unfold ctLeaves ctStrahler strahlerCombine
    cases h : (ctStrahler l == ctStrahler r) with
    | true =>
      have heq : ctStrahler l = ctStrahler r := beq_iff_eq.mp h
      simp only [ite_true]
      rw [binomSum_succ_succ]
      have hmono : binomSum L' (ctStrahler l) ≤ binomSum L' (ctStrahler l + 1) :=
        binomSum_mono_s L' (Nat.le_succ _)
      rw [heq] at ihl hll hmono ⊢
      omega
    | false =>
      have hne : ctStrahler l ≠ ctStrahler r := fun heq => by rw [heq, nat_beq_self] at h; cases h
      simp only [Bool.false_eq_true, ite_false]
      by_cases hgt : ctStrahler r < ctStrahler l
      · have hmax : Nat.max (ctStrahler l) (ctStrahler r) = ctStrahler l := Nat.max_eq_left (by omega)
        rw [hmax]
        have hsp : ∃ k, ctStrahler l = k + 1 := ⟨ctStrahler l - 1, by omega⟩
        rcases hsp with ⟨k, hk⟩
        rw [hk, binomSum_succ_succ]
        have hr_le : binomSum L' (ctStrahler r) ≤ binomSum L' k := binomSum_mono_s L' (by omega)
        rw [hk] at ihl hll
        omega
      · have hlt : ctStrahler l < ctStrahler r := by omega
        have hmax : Nat.max (ctStrahler l) (ctStrahler r) = ctStrahler r := Nat.max_eq_right (by omega)
        rw [hmax]
        have hsp : ∃ k, ctStrahler r = k + 1 := ⟨ctStrahler r - 1, by omega⟩
        rcases hsp with ⟨k, hk⟩
        rw [hk, binomSum_succ_succ]
        have hl_le : binomSum L' (ctStrahler l) ≤ binomSum L' k := binomSum_mono_s L' (by omega)
        rw [hk] at ihr hrr
        omega

/-- Extremal complete binary tree of height `s` (achieving `ctStrahler = s`, `ctLeaves = 2^s`). -/
def fullBinaryCallTree : Nat → CallTree
  | 0 => .leaf
  | s + 1 => .node (fullBinaryCallTree s) (fullBinaryCallTree s)

theorem fullBinaryCallTree_spec : ∀ s : Nat,
    ctHeight (fullBinaryCallTree s) = s ∧
    ctStrahler (fullBinaryCallTree s) = s ∧
    ctLeaves (fullBinaryCallTree s) = 2 ^ s
  | 0 => ⟨rfl, rfl, rfl⟩
  | s + 1 => by
    rcases fullBinaryCallTree_spec s with ⟨hh, hs, hl⟩
    dsimp only [fullBinaryCallTree, ctHeight, ctStrahler, ctLeaves, strahlerCombine]
    rw [hh, hs, hl, nat_beq_self]
    have hmax : Nat.max s s = s := Nat.max_eq_left (Nat.le_refl s)
    exact ⟨by rw [hmax]; omega, rfl, by rw [Nat.pow_succ]; omega⟩

/-- Linear comb binary tree of height `L` (`ctStrahler = 1` for `L ≥ 1`, `ctLeaves = L + 1`). -/
def combCallTree : Nat → CallTree
  | 0 => .leaf
  | L + 1 => .node (combCallTree L) .leaf

theorem combCallTree_spec : ∀ L : Nat,
    ctHeight (combCallTree L) = L ∧
    ctStrahler (combCallTree L) = (if L = 0 then 0 else 1) ∧
    ctLeaves (combCallTree L) = L + 1
  | 0 => ⟨rfl, rfl, rfl⟩
  | 1 => ⟨rfl, rfl, rfl⟩
  | m + 2 => by
    rcases combCallTree_spec (m + 1) with ⟨hh, hs, hl⟩
    have h1 : ctHeight (combCallTree (m + 2)) = 1 + Nat.max (ctHeight (combCallTree (m + 1))) 0 := rfl
    have h2 : ctStrahler (combCallTree (m + 2)) = strahlerCombine (ctStrahler (combCallTree (m + 1))) 0 := rfl
    have h3 : ctLeaves (combCallTree (m + 2)) = ctLeaves (combCallTree (m + 1)) + 1 := rfl
    rw [h1, h2, h3, hh, hs, hl, if_neg (Nat.succ_ne_zero m), if_neg (Nat.succ_ne_zero (m + 1))]
    have hmax : Nat.max (m + 1) 0 = m + 1 := Nat.max_eq_left (Nat.zero_le _)
    exact ⟨by rw [hmax]; omega, rfl, by omega⟩

/-- Extremal Horton–Strahler binary tree `binomMaxCallTree L s` achieving **EXACT EQUALITY**
    `ctLeaves = binomSum L s` for EVERY `(L, s)`! -/
def binomMaxCallTree : Nat → Nat → CallTree
  | 0, _ => .leaf
  | _ + 1, 0 => .leaf
  | L + 1, s + 1 => .node (binomMaxCallTree L (s + 1)) (binomMaxCallTree L s)

theorem binomMaxCallTree_spec : ∀ (L s : Nat),
    ctHeight (binomMaxCallTree L s) ≤ L ∧
    ctStrahler (binomMaxCallTree L s) = Nat.min L s ∧
    ctLeaves (binomMaxCallTree L s) = binomSum L s
  | 0, s => by
    change 0 ≤ 0 ∧ 0 = Nat.min 0 s ∧ 1 = binomSum 0 s
    rw [binomSum_zero_left]
    have hm : Nat.min 0 s = 0 := Nat.min_eq_left (Nat.zero_le s)
    exact ⟨Nat.le_refl 0, hm.symm, rfl⟩
  | L + 1, 0 => by
    change 0 ≤ L + 1 ∧ 0 = Nat.min (L + 1) 0 ∧ 1 = binomSum (L + 1) 0
    rw [binomSum_zero_right]
    have hm : Nat.min (L + 1) 0 = 0 := Nat.min_eq_right (Nat.zero_le (L + 1))
    exact ⟨Nat.zero_le _, hm.symm, rfl⟩
  | L + 1, s + 1 => by
    rcases binomMaxCallTree_spec L (s + 1) with ⟨hh1, hs1, hl1⟩
    rcases binomMaxCallTree_spec L s with ⟨hh2, hs2, hl2⟩
    dsimp only [binomMaxCallTree, ctHeight, ctStrahler, ctLeaves, strahlerCombine]
    rw [hs1, hs2, hl1, hl2, binomSum_succ_succ]
    refine ⟨?_, ?_, rfl⟩
    · have hmax : Nat.max (ctHeight (binomMaxCallTree L (s + 1))) (ctHeight (binomMaxCallTree L s)) ≤ L :=
        Nat.max_le.mpr ⟨hh1, hh2⟩
      omega
    · by_cases hLs : L ≤ s
      · have hm1 : Nat.min L (s + 1) = L := Nat.min_eq_left (by omega)
        have hm2 : Nat.min L s = L := Nat.min_eq_left hLs
        have hm3 : Nat.min (L + 1) (s + 1) = L + 1 := Nat.min_eq_left (by omega)
        rw [hm1, hm2, hm3, nat_beq_self]; rfl
      · have hm1 : Nat.min L (s + 1) = s + 1 := Nat.min_eq_right (by omega)
        have hm2 : Nat.min L s = s := Nat.min_eq_right (by omega)
        have hm3 : Nat.min (L + 1) (s + 1) = s + 1 := Nat.min_eq_right (by omega)
        rw [hm1, hm2, hm3, nat_beq_succ_self s]; simp only [Bool.false_eq_true, ite_false]
        exact Nat.max_eq_left (by omega)

/-- **HEADLINE THEOREM 1 (`theorem_strahler_tree_leaves_le_binom_sum` — 100% Choice-Free)**:
    For ANY binary recursion call tree `T : CallTree` with `L := ctHeight T` and `s := ctStrahler T`:
    1. **Exact Binomial Leaf Bound & Polynomial Envelope**:
       `ctLeaves T ≤ binomSum L s ∧ binomSum L s ≤ (L + 1) ^ s ∧ ctLeaves T ≤ (L + 1) ^ s`
       (and monotonically for ANY bounds `L ≤ H`, `s ≤ S_ord`: `ctLeaves T ≤ binomSum H S_ord ≤ (H + 1) ^ S_ord`!);
    2. **Explicit Sharp Small-`s` Closed Forms**:
       - `s = 0 → ctLeaves T = 1`
       - `s ≤ 1 → ctLeaves T ≤ L + 1`
       - **`s ≤ 2 → ctLeaves T ≤ L * (L + 1) / 2 + 1 ∧ L * (L + 1) / 2 + 1 ≤ (L + 1) ^ 2`**;
    3. **Lower-Bound Tightness**:
       `∀ k, k ≤ ctStrahler T → 2 ^ k ≤ ctLeaves T` (attained by `fullBinaryCallTree k`!);
    4. **Upper-Bound Tightness**:
       `∀ H S_ord, ctHeight (binomMaxCallTree H S_ord) ≤ H ∧ ctStrahler (binomMaxCallTree H S_ord) = Nat.min H S_ord ∧ ctLeaves (binomMaxCallTree H S_ord) = binomSum H S_ord`! -/
theorem theorem_strahler_tree_leaves_le_binom_sum (T : CallTree) :
    let L := ctHeight T
    let s := ctStrahler T
    ctLeaves T ≤ binomSum L s ∧
    binomSum L s ≤ (L + 1) ^ s ∧
    ctLeaves T ≤ (L + 1) ^ s ∧
    (∀ H S_ord : Nat, L ≤ H → s ≤ S_ord →
      ctLeaves T ≤ binomSum H S_ord ∧ binomSum H S_ord ≤ (H + 1) ^ S_ord) ∧
    (s = 0 → ctLeaves T = 1) ∧
    (s ≤ 1 → ctLeaves T ≤ L + 1) ∧
    (s ≤ 2 → ctLeaves T ≤ L * (L + 1) / 2 + 1 ∧ L * (L + 1) / 2 + 1 ≤ (L + 1) ^ 2) ∧
    (∀ k : Nat, k ≤ s → 2 ^ k ≤ ctLeaves T) ∧
    (∀ H S_ord : Nat,
      ctHeight (binomMaxCallTree H S_ord) ≤ H ∧
      ctStrahler (binomMaxCallTree H S_ord) = Nat.min H S_ord ∧
      ctLeaves (binomMaxCallTree H S_ord) = binomSum H S_ord) := by
  dsimp only
  have hb := ctLeaves_le_binomSum T
  have hp := binomSum_le_pow (ctHeight T) (ctStrahler T)
  have hpos := ctLeaves_pos T
  refine ⟨hb, hp, Nat.le_trans hb hp, ?_, ?_, ?_, ?_, ?_, binomMaxCallTree_spec⟩
  · intro H S_ord hH hS
    have hm1 := binomSum_mono_L hH (ctStrahler T)
    have hm2 := binomSum_mono_s H hS
    exact ⟨Nat.le_trans hb (Nat.le_trans hm1 hm2), binomSum_le_pow H S_ord⟩
  · intro hs0
    rw [hs0, binomSum_zero_right] at hb
    omega
  · intro hs1
    have hm := binomSum_mono_s (ctHeight T) hs1
    rw [binomSum_one_right] at hm
    exact Nat.le_trans hb hm
  · intro hs2
    have hm := binomSum_mono_s (ctHeight T) hs2
    rw [binomSum_two_right] at hm
    exact ⟨Nat.le_trans hb hm, binomSum_two_le_sq (ctHeight T)⟩
  · intro k hk
    exact Nat.le_trans (nat_pow_mono_exp (by decide) hk) (two_pow_ctStrahler_le_ctLeaves T)

-- =============================================================================
-- SECTION 2: INSTRUMENTED `evalGateStrahlerLog` / `runDAGQueriesStrahlerLog`,
--            `∅`-POSTULATE PARITY, 6-TIER MONOTONE HIERARCHY,
--            & HEADLINE THEOREM 2 (`theorem_strahler1Q_bound_implies_poly_width`)
-- =============================================================================

/-- Branch-indexed directed edge table `(parent, isRightBranch, child) → Bool`. -/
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
  | false => rw [h1c, Bool.false_or] at h; exact h2 p br c h

def staticEdge (dag : List DAGGate) (p : Nat) (br : Bool) (c : Nat) : Bool :=
  match dag.getD p .id with
  | .id | .genx | .genX => false
  | .lift u | .bfBridge u | .nbBridge u => (!br) && (c == u)
  | .cat u w => if br then c == w else c == u

structure CrossQueryState where
  cache           : DAGCache
  actEdge         : BranchEdge
  activeCrossEdge : BranchEdge

def emptyCrossState : CrossQueryState :=
  ⟨emptyCache, emptyBranchEdge, emptyBranchEdge⟩

def insertCacheCross (st : CrossQueryState) (v : Nat) (pc : MergedBitPiece) : CrossQueryState :=
  ⟨insertAt st.cache v pc, st.actEdge, st.activeCrossEdge⟩

def recordCallEdges (_dag : List DAGGate) (st : CrossQueryState) (p : Nat) (br : Bool) (c : Nat)
    (y : Dyad) : CrossQueryState :=
  let isMiss := (findCoveringPiece (st.cache c) y).isNone
  ⟨st.cache,
   setBranchEdge st.actEdge p br c,
   if isMiss then setBranchEdge st.activeCrossEdge p br c else st.activeCrossEdge⟩

def unionCrossState (st qState : CrossQueryState) : CrossQueryState :=
  ⟨qState.cache,
   unionBranchEdge st.actEdge qState.actEdge,
   unionBranchEdge st.activeCrossEdge qState.activeCrossEdge⟩

def CrossEdgesMono (s1 s2 : CrossQueryState) : Prop :=
  BranchEdgeMono s1.actEdge s2.actEdge ∧
  BranchEdgeMono s1.activeCrossEdge s2.activeCrossEdge

theorem crossEdgesMono_refl (s : CrossQueryState) : CrossEdgesMono s s :=
  ⟨branchEdgeMono_refl _, branchEdgeMono_refl _⟩

theorem crossEdgesMono_trans {s1 s2 s3 : CrossQueryState}
    (h1 : CrossEdgesMono s1 s2) (h2 : CrossEdgesMono s2 s3) : CrossEdgesMono s1 s3 :=
  ⟨branchEdgeMono_trans h1.1 h2.1, branchEdgeMono_trans h1.2 h2.2⟩

theorem crossEdgesMono_recordCallEdges (dag : List DAGGate) (st : CrossQueryState)
    (p : Nat) (br : Bool) (c : Nat) (y : Dyad) :
    CrossEdgesMono st (recordCallEdges dag st p br c y) := by
  unfold recordCallEdges; dsimp only
  refine ⟨branchEdgeMono_setBranchEdge _ _ _ _, ?_⟩
  cases (findCoveringPiece (st.cache c) y).isNone with
  | true => exact branchEdgeMono_setBranchEdge _ _ _ _
  | false => exact branchEdgeMono_refl _

theorem crossEdgesMono_unionCrossState_left (st qState : CrossQueryState) :
    CrossEdgesMono st (unionCrossState st qState) :=
  ⟨branchEdgeMono_union_left _ _, branchEdgeMono_union_left _ _⟩

theorem crossEdgesMono_unionCrossState_right (st qState : CrossQueryState) :
    CrossEdgesMono qState (unionCrossState st qState) :=
  ⟨branchEdgeMono_union_right _ _, branchEdgeMono_union_right _ _⟩

def CrossEdgeHierarchy (dag : List DAGGate) (st : CrossQueryState) : Prop :=
  BranchEdgeMono st.activeCrossEdge st.actEdge ∧
  BranchEdgeMono st.actEdge (staticEdge dag)

theorem crossEdgeHierarchy_empty (dag : List DAGGate) : CrossEdgeHierarchy dag emptyCrossState :=
  ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

theorem crossEdgeHierarchy_recordCallEdges {dag : List DAGGate} {st : CrossQueryState}
    (hh : CrossEdgeHierarchy dag st) {p : Nat} {br : Bool} {c : Nat} (y : Dyad)
    (hstat : staticEdge dag p br c = true) :
    CrossEdgeHierarchy dag (recordCallEdges dag st p br c y) := by
  unfold recordCallEdges; dsimp only
  rcases hh with ⟨haa, has⟩
  refine ⟨?_, ?_⟩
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

theorem crossEdgeHierarchy_union {dag : List DAGGate} {s1 s2 : CrossQueryState}
    (h1 : CrossEdgeHierarchy dag s1) (h2 : CrossEdgeHierarchy dag s2) :
    CrossEdgeHierarchy dag (unionCrossState s1 s2) := by
  unfold unionCrossState CrossEdgeHierarchy; dsimp only
  exact ⟨branchEdgeMono_union_lub
    (branchEdgeMono_trans h1.1 (branchEdgeMono_union_left _ _))
    (branchEdgeMono_trans h2.1 (branchEdgeMono_union_right _ _)),
    branchEdgeMono_union_lub h1.2 h2.2⟩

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

def staticDiamondDepth (dag : List DAGGate) (v p : Nat) : Nat :=
  branchSplitDepth dag (staticEdge dag) v p

def splitDepth (dag : List DAGGate) (actEdge : BranchEdge) (v p : Nat) : Nat :=
  branchSplitDepth dag actEdge v p

def activeCrossPathsTo (dag : List DAGGate) (crossEdge : BranchEdge) (v p : Nat) : Nat :=
  branchPathsTo dag crossEdge v p

def activeCrossDepth (dag : List DAGGate) (crossEdge : BranchEdge) (v p : Nat) : Nat :=
  branchSplitDepth dag crossEdge v p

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

/-- Gate-labeled active-crossing recursion tree built directly by `evalGateStrahlerLog`. -/
inductive LabeledCallTree where
  | leaf (g : Nat) : LabeledCallTree
  | unary (g : Nat) (child : LabeledCallTree) : LabeledCallTree
  | binary (g : Nat) (l r : LabeledCallTree) : LabeledCallTree
  deriving DecidableEq, Repr

def lctRoot : LabeledCallTree → Nat
  | .leaf g => g
  | .unary g _ => g
  | .binary g _ _ => g

/-- Forgets gate labels and compresses unary chains to obtain the pure binary `CallTree`. -/
def toActiveCallTree : LabeledCallTree → CallTree
  | .leaf _ => .leaf
  | .unary _ c => toActiveCallTree c
  | .binary _ l r => .node (toActiveCallTree l) (toActiveCallTree r)

/-- Exact per-gate target projection onto misses of gate `v`, returning the pure binary `CallTree`
    whose leaves are in 1-to-1 correspondence with the misses of gate `v` during this single query! -/
def projectGateCallTree (v : Nat) : LabeledCallTree → Option CallTree
  | .leaf g => if g = v then some .leaf else none
  | .unary g c => if g = v then some .leaf else projectGateCallTree v c
  | .binary g l r =>
    if g = v then some .leaf
    else
      match projectGateCallTree v l, projectGateCallTree v r with
      | none, none => none
      | some tl, none => some tl
      | none, some tr => some tr
      | some tl, some tr => some (.node tl tr)

/-- Topological index bound on all nodes of a `LabeledCallTree` produced by a `DAGWF` `CompDAG`. -/
def lctBound : LabeledCallTree → Nat → Prop
  | .leaf g, b => g ≤ b
  | .unary g c, b => g ≤ b ∧ 0 < g ∧ lctBound c (g - 1)
  | .binary g l r, b => g ≤ b ∧ 0 < g ∧ lctBound l (g - 1) ∧ lctBound r (g - 1)

theorem lctBound_mono {lt : LabeledCallTree} {b1 b2 : Nat} (h : b1 ≤ b2) :
    lctBound lt b1 → lctBound lt b2 := by
  cases lt with
  | leaf g => intro hb; unfold lctBound at hb ⊢; omega
  | unary g c => intro ⟨hb, hpos, hc⟩; exact ⟨by omega, hpos, hc⟩
  | binary g l r => intro ⟨hb, hpos, hl, hr⟩; exact ⟨by omega, hpos, hl, hr⟩

theorem projectGateCallTree_eq_some_leaf_of_root {lt : LabeledCallTree} {v : Nat}
    (h : lctRoot lt = v) : projectGateCallTree v lt = some .leaf := by
  cases lt <;> (dsimp only [lctRoot] at h; subst h; simp [projectGateCallTree])

theorem projectGateCallTree_none_of_lt {v : Nat} :
    ∀ {lt : LabeledCallTree} {b : Nat}, lctBound lt b → b < v → projectGateCallTree v lt = none
  | .leaf g, b, hb, hlt => by
    unfold lctBound at hb; unfold projectGateCallTree
    have hne : g ≠ v := by omega
    simp [hne]
  | .unary g c, b, ⟨hb, hpos, hc⟩, hlt => by
    unfold projectGateCallTree
    have hne : g ≠ v := by omega
    simp only [hne, ite_false]
    exact projectGateCallTree_none_of_lt hc (by omega)
  | .binary g l r, b, ⟨hb, hpos, hl, hr⟩, hlt => by
    unfold projectGateCallTree
    have hne : g ≠ v := by omega
    simp only [hne, ite_false]
    rw [projectGateCallTree_none_of_lt hl (by omega), projectGateCallTree_none_of_lt hr (by omega)]

theorem ctHeight_toActiveCallTree_le :
    ∀ {lt : LabeledCallTree} {b : Nat}, lctBound lt b → ctHeight (toActiveCallTree lt) ≤ b
  | .leaf g, b, _ => Nat.zero_le b
  | .unary g c, b, ⟨hb, _, hc⟩ => by
    dsimp only [toActiveCallTree]
    exact Nat.le_trans (ctHeight_toActiveCallTree_le hc) (by omega)
  | .binary g l r, b, ⟨hb, hpos, hl, hr⟩ => by
    dsimp only [toActiveCallTree, ctHeight]
    have ihl := ctHeight_toActiveCallTree_le hl
    have ihr := ctHeight_toActiveCallTree_le hr
    have hmax : Nat.max (ctHeight (toActiveCallTree l)) (ctHeight (toActiveCallTree r)) ≤ g - 1 :=
      Nat.max_le.mpr ⟨ihl, ihr⟩
    omega

theorem ctHeight_projectGateCallTree_le {v : Nat} :
    ∀ {lt : LabeledCallTree} {b : Nat} {T : CallTree},
      lctBound lt b → projectGateCallTree v lt = some T → ctHeight T ≤ b - v
  | .leaf g, b, T, hb, hproj => by
    unfold projectGateCallTree at hproj
    by_cases hgv : g = v
    · simp only [hgv, ite_true, Option.some.injEq] at hproj; subst hproj; exact Nat.zero_le _
    · simp only [hgv, ite_false] at hproj; cases hproj
  | .unary g c, b, T, ⟨hb, hpos, hc⟩, hproj => by
    unfold projectGateCallTree at hproj
    by_cases hgv : g = v
    · simp only [hgv, ite_true, Option.some.injEq] at hproj; subst hproj; exact Nat.zero_le _
    · simp only [hgv, ite_false] at hproj
      exact Nat.le_trans (ctHeight_projectGateCallTree_le hc hproj) (by omega)
  | .binary g l r, b, T, ⟨hb, hpos, hl, hr⟩, hproj => by
    unfold projectGateCallTree at hproj
    by_cases hgv : g = v
    · simp only [hgv, ite_true, Option.some.injEq] at hproj; subst hproj; exact Nat.zero_le _
    · simp only [hgv, ite_false] at hproj
      cases hpl : projectGateCallTree v l with
      | none =>
        rw [hpl] at hproj
        cases hpr : projectGateCallTree v r with
        | none => rw [hpr] at hproj; cases hproj
        | some tr =>
          rw [hpr] at hproj; simp only [Option.some.injEq] at hproj; subst hproj
          exact Nat.le_trans (ctHeight_projectGateCallTree_le hr hpr) (by omega)
      | some tl =>
        rw [hpl] at hproj
        cases hpr : projectGateCallTree v r with
        | none =>
          rw [hpr] at hproj; simp only [Option.some.injEq] at hproj; subst hproj
          exact Nat.le_trans (ctHeight_projectGateCallTree_le hl hpl) (by omega)
        | some tr =>
          rw [hpr] at hproj; simp only [Option.some.injEq] at hproj; subst hproj
          have hvg : v ≤ g - 1 := by
            by_cases h : v ≤ g - 1
            · exact h
            · have hnone := projectGateCallTree_none_of_lt hl (by omega : g - 1 < v)
              rw [hpl] at hnone; cases hnone
          have ihl := ctHeight_projectGateCallTree_le hl hpl
          have ihr := ctHeight_projectGateCallTree_le hr hpr
          dsimp only [ctHeight]
          have hmax : Nat.max (ctHeight tl) (ctHeight tr) ≤ g - 1 - v := Nat.max_le.mpr ⟨ihl, ihr⟩
          omega

/-- Monotonicity of per-gate projection relative to the whole-query `CallTree`! -/
theorem projectGateCallTree_le_toActiveCallTree {v : Nat} :
    ∀ {lt : LabeledCallTree} {T : CallTree},
      projectGateCallTree v lt = some T →
      ctHeight T ≤ ctHeight (toActiveCallTree lt) ∧
      ctStrahler T ≤ ctStrahler (toActiveCallTree lt) ∧
      ctLeaves T ≤ ctLeaves (toActiveCallTree lt)
  | .leaf g, T, hproj => by
    unfold projectGateCallTree at hproj
    by_cases hgv : g = v
    · simp only [hgv, ite_true, Option.some.injEq] at hproj; subst hproj
      exact ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 1⟩
    · simp only [hgv, ite_false] at hproj; cases hproj
  | .unary g c, T, hproj => by
    unfold projectGateCallTree at hproj
    by_cases hgv : g = v
    · simp only [hgv, ite_true, Option.some.injEq] at hproj; subst hproj
      exact ⟨Nat.zero_le _, Nat.zero_le _, ctLeaves_pos (toActiveCallTree c)⟩
    · simp only [hgv, ite_false] at hproj
      dsimp only [toActiveCallTree]
      exact projectGateCallTree_le_toActiveCallTree hproj
  | .binary g l r, T, hproj => by
    unfold projectGateCallTree at hproj
    by_cases hgv : g = v
    · simp only [hgv, ite_true, Option.some.injEq] at hproj; subst hproj
      exact ⟨Nat.zero_le _, Nat.zero_le _, ctLeaves_pos (toActiveCallTree (.binary g l r))⟩
    · simp only [hgv, ite_false] at hproj
      cases hpl : projectGateCallTree v l with
      | none =>
        rw [hpl] at hproj
        cases hpr : projectGateCallTree v r with
        | none => rw [hpr] at hproj; cases hproj
        | some tr =>
          rw [hpr] at hproj; simp only [Option.some.injEq] at hproj; subst hproj
          rcases projectGateCallTree_le_toActiveCallTree hpr with ⟨hh, hs, hl⟩
          dsimp only [toActiveCallTree, ctHeight, ctStrahler, ctLeaves]
          refine ⟨?_, Nat.le_trans hs (strahlerCombine_ge_right _ _), by omega⟩
          have : ctHeight (toActiveCallTree r) ≤ Nat.max (ctHeight (toActiveCallTree l)) (ctHeight (toActiveCallTree r)) :=
            Nat.le_max_right _ _
          omega
      | some tl =>
        rw [hpl] at hproj
        cases hpr : projectGateCallTree v r with
        | none =>
          rw [hpr] at hproj; simp only [Option.some.injEq] at hproj; subst hproj
          rcases projectGateCallTree_le_toActiveCallTree hpl with ⟨hh, hs, hl⟩
          dsimp only [toActiveCallTree, ctHeight, ctStrahler, ctLeaves]
          refine ⟨?_, Nat.le_trans hs (strahlerCombine_ge_left _ _), by omega⟩
          have : ctHeight (toActiveCallTree l) ≤ Nat.max (ctHeight (toActiveCallTree l)) (ctHeight (toActiveCallTree r)) :=
            Nat.le_max_left _ _
          omega
        | some tr =>
          rw [hpr] at hproj; simp only [Option.some.injEq] at hproj; subst hproj
          rcases projectGateCallTree_le_toActiveCallTree hpl with ⟨hhl, hsl, hll⟩
          rcases projectGateCallTree_le_toActiveCallTree hpr with ⟨hhr, hsr, hlr⟩
          dsimp only [toActiveCallTree, ctHeight, ctStrahler, ctLeaves]
          refine ⟨?_, strahlerCombine_mono hsl hsr, by omega⟩
          have hmax : Nat.max (ctHeight tl) (ctHeight tr) ≤
              Nat.max (ctHeight (toActiveCallTree l)) (ctHeight (toActiveCallTree r)) :=
            Nat.max_le.mpr ⟨Nat.le_trans hhl (Nat.le_max_left _ _), Nat.le_trans hhr (Nat.le_max_right _ _)⟩
          omega

def gateLeafCountOpt (v : Nat) : Option LabeledCallTree → Nat
  | none => 0
  | some lt => match projectGateCallTree v lt with | none => 0 | some T => ctLeaves T

structure StrahlerEvalRes where
  piece  : MergedBitPiece
  out    : Dyad
  state  : CrossQueryState
  tree   : Option LabeledCallTree
  misses : Nat
  calls  : Nat
  ramOps : Nat

/-- Instrumented `CompDAG` evaluator building the exact active-crossing `LabeledCallTree`
    alongside branch-indexed `CrossQueryState`, with ZERO behavioral overhead vs `evalGate`! -/
def evalGateStrahlerLog (dag : List DAGGate) (C0 : Nat) :
    Nat → CrossQueryState → Nat → Dyad → StrahlerEvalRes
  | 0, st, _, x => ⟨MergedBitPiece.pieceId, x, st, none, 0, 1, C0⟩
  | fuel + 1, st, v, x =>
    let scanCost := (st.cache v).length + C0
    match findCoveringPiece (st.cache v) x with
    | some pc => ⟨pc, pc.apply x, st, none, 0, 1, scanCost⟩
    | none =>
      match dag.getD v .id with
      | .id =>
        let pc := MergedBitPiece.pieceId
        ⟨pc, pc.apply x, insertCacheCross st v pc, some (.leaf v), 1, 1, scanCost⟩
      | .genx =>
        let pc := MergedBitPiece.pieceGenx x
        ⟨pc, pc.apply x, insertCacheCross st v pc, some (.leaf v), 1, 1, scanCost⟩
      | .genX =>
        let pc := MergedBitPiece.pieceGenX x
        ⟨pc, pc.apply x, insertCacheCross st v pc, some (.leaf v), 1, 1, scanCost⟩
      | .lift u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceLiftLow
          ⟨pc, pc.apply x, insertCacheCross st v pc, some (.leaf v), 1, 1, scanCost⟩
        else
          let y1 := Dyad.subOne x
          let st1 := recordCallEdges dag st v false u y1
          let r1 := evalGateStrahlerLog dag C0 fuel st1 u y1
          let pc := MergedBitPiece.liftPiece r1.piece
          let t := match r1.tree with | none => LabeledCallTree.leaf v | some t1 => LabeledCallTree.unary v t1
          ⟨pc, pc.apply x, insertCacheCross r1.state v pc, some t, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .bfBridge u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.pieceBFFirewall
          ⟨pc, pc.apply x, insertCacheCross st v pc, some (.leaf v), 1, 1, scanCost⟩
        else
          let y1 := Dyad.subOne x
          let st1 := recordCallEdges dag st v false u y1
          let r1 := evalGateStrahlerLog dag C0 fuel st1 u y1
          let pLift := MergedBitPiece.liftPiece r1.piece
          let z1 := pLift.apply x
          let pX := MergedBitPiece.pieceGenX z1
          let pc := MergedBitPiece.comp pLift pX
          let t := match r1.tree with | none => LabeledCallTree.leaf v | some t1 => LabeledCallTree.unary v t1
          ⟨pc, pc.apply x, insertCacheCross r1.state v pc, some t, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .nbBridge u =>
        let pX := MergedBitPiece.pieceGenX x
        let y1 := pX.apply x
        let st1 := recordCallEdges dag st v false u y1
        let r1 := evalGateStrahlerLog dag C0 fuel st1 u y1
        let pc := MergedBitPiece.comp pX r1.piece
        let t := match r1.tree with | none => LabeledCallTree.leaf v | some t1 => LabeledCallTree.unary v t1
        ⟨pc, pc.apply x, insertCacheCross r1.state v pc, some t, r1.misses + 1, r1.calls + 1, scanCost + r1.ramOps⟩
      | .cat u w =>
        let st1 := recordCallEdges dag st v false u x
        let r1 := evalGateStrahlerLog dag C0 fuel st1 u x
        let st2 := recordCallEdges dag r1.state v true w r1.out
        let r2 := evalGateStrahlerLog dag C0 fuel st2 w r1.out
        let pc := MergedBitPiece.comp r1.piece r2.piece
        let t := match r1.tree, r2.tree with
          | none, none => LabeledCallTree.leaf v
          | some t1, none => LabeledCallTree.unary v t1
          | none, some t2 => LabeledCallTree.unary v t2
          | some t1, some t2 => LabeledCallTree.binary v t1 t2
        ⟨pc, pc.apply x, insertCacheCross r2.state v pc, some t, r1.misses + r2.misses + 1, r1.calls + r2.calls + 1,
          scanCost + r1.ramOps + r2.ramOps⟩

/-- Exact bit-for-bit parity between `evalGateStrahlerLog` and `evalGate` (`∅` postulates!). -/
theorem evalGateStrahlerLog_eq_evalGate (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (v : Nat) (x : Dyad),
      let rL := evalGateStrahlerLog dag C0 fuel st v x
      let rE := evalGate dag C0 fuel st.cache v x
      rL.piece = rE.piece ∧ rL.out = rE.out ∧ rL.state.cache = rE.cache ∧
      rL.misses = rE.misses ∧ rL.calls = rE.calls ∧ rL.ramOps = rE.ramOps := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ f ih =>
    intro st v x
    unfold evalGateStrahlerLog evalGate; dsimp only [insertCacheCross, recordCallEdges]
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
        have h2 := ih (recordCallEdges dag (evalGateStrahlerLog dag C0 f (recordCallEdges dag st v false u x) u x).state
          v true w (evalGateStrahlerLog dag C0 f (recordCallEdges dag st v false u x) u x).out) w
          (evalGateStrahlerLog dag C0 f (recordCallEdges dag st v false u x) u x).out
        dsimp only [recordCallEdges] at h2
        rcases h2 with ⟨hp2, ho2, hc2, hm2, hcl2, hr2⟩
        rw [hp1, hp2, hc2, hm1, hm2, hcl1, hcl2, hr1, hr2, hc1, ho1]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem evalGateStrahlerLog_edgesMono (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (v : Nat) (x : Dyad),
      CrossEdgesMono st (evalGateStrahlerLog dag C0 fuel st v x).state := by
  intro fuel
  induction fuel with
  | zero => intro st _ _; exact crossEdgesMono_refl st
  | succ f ih =>
    intro st v x
    unfold evalGateStrahlerLog; dsimp only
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
        let r1 := evalGateStrahlerLog dag C0 f (recordCallEdges dag st v false u x) u x
        have h1 := crossEdgesMono_trans (crossEdgesMono_recordCallEdges dag st v false u x)
          (ih (recordCallEdges dag st v false u x) u x)
        have h2 := crossEdgesMono_trans (crossEdgesMono_recordCallEdges dag r1.state v true w r1.out)
          (ih (recordCallEdges dag r1.state v true w r1.out) w r1.out)
        exact crossEdgesMono_trans h1 h2

theorem evalGateStrahlerLog_hierarchy (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (v : Nat) (x : Dyad),
      CrossEdgeHierarchy dag st →
      CrossEdgeHierarchy dag (evalGateStrahlerLog dag C0 fuel st v x).state := by
  intro fuel
  induction fuel with
  | zero => intro st _ _ hh; exact hh
  | succ f ih =>
    intro st v x hh
    unfold evalGateStrahlerLog; dsimp only
    cases findCoveringPiece (st.cache v) x with
    | some _ => exact hh
    | none =>
      dsimp only
      cases hg : dag.getD v .id with
      | id | genx | genX => exact hh
      | lift u | bfBridge u =>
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

theorem evalGateStrahlerLog_preserves_gt {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (p w : Nat) (x : Dyad),
      p < dag.length → p < fuel → p < w →
      (evalGateStrahlerLog dag C0 fuel st p x).state.cache w = st.cache w := by
  intro fuel st p w x hp hf hpw
  have heq := evalGateStrahlerLog_eq_evalGate dag C0 fuel st p x
  rw [heq.2.2.1]; exact evalGate_preserves_gt hwf C0 fuel st.cache p w x hp hf hpw

theorem evalGateStrahlerLog_tree_isSome_iff_miss (dag : List DAGGate) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (p : Nat) (x : Dyad),
      0 < fuel →
      ((evalGateStrahlerLog dag C0 fuel st p x).tree = none ↔ findCoveringPiece (st.cache p) x ≠ none) := by
  intro fuel st p x hf
  cases fuel with
  | zero => exact False.elim (by omega)
  | succ f =>
    unfold evalGateStrahlerLog; dsimp only
    cases hfind : findCoveringPiece (st.cache p) x with
    | some pc => exact ⟨(fun _ h => by cases h), fun _ => rfl⟩
    | none =>
      dsimp only
      cases dag.getD p .id with
      | id | genx | genX | nbBridge _ | cat _ _ =>
        exact ⟨(fun h => by cases h), fun h => False.elim (h rfl)⟩
      | lift _ | bfBridge _ =>
        cases Dyad.leb x Dyad.one <;> exact ⟨(fun h => by cases h), fun h => False.elim (h rfl)⟩

/-- Every `LabeledCallTree` built by `evalGateStrahlerLog` at gate `p` is rooted at `p`
    and satisfies `lctBound lt p` (hence `ctHeight ≤ p < dag.length` unconditionally!). -/
theorem evalGateStrahlerLog_tree_spec {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (p : Nat) (x : Dyad) (lt : LabeledCallTree),
      p < dag.length → p < fuel →
      (evalGateStrahlerLog dag C0 fuel st p x).tree = some lt →
      lctRoot lt = p ∧ lctBound lt p := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hf _; exact False.elim (by omega)
  | succ f ih =>
    intro st p x lt hp hf htree
    have hgate := hwf p hp
    unfold evalGateStrahlerLog at htree; dsimp only at htree
    cases hfind : findCoveringPiece (st.cache p) x with
    | some _ => rw [hfind] at htree; cases htree
    | none =>
      rw [hfind] at htree; dsimp only at htree
      cases hg : dag.getD p .id with
      | id | genx | genX =>
        rw [hg] at htree; simp only [Option.some.injEq] at htree; subst htree
        exact ⟨rfl, Nat.le_refl p⟩
      | lift u | bfBridge u =>
        rw [hg] at hgate htree; dsimp only at hgate htree
        cases hleb : Dyad.leb x Dyad.one with
        | true =>
          rw [hleb] at htree; simp only [ite_true, Option.some.injEq] at htree; subst htree
          exact ⟨rfl, Nat.le_refl p⟩
        | false =>
          rw [hleb] at htree; simp only [Bool.false_eq_true, ite_false] at htree
          cases ht1 : (evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u (Dyad.subOne x)) u (Dyad.subOne x)).tree with
          | none =>
            rw [ht1] at htree; simp only [Option.some.injEq] at htree; subst htree
            exact ⟨rfl, Nat.le_refl p⟩
          | some t1 =>
            rw [ht1] at htree; simp only [Option.some.injEq] at htree; subst htree
            have h1 := ih _ u _ t1 (Nat.lt_trans hgate hp) (by omega) ht1
            exact ⟨rfl, Nat.le_refl p, by omega, lctBound_mono (by omega) h1.2⟩
      | nbBridge u =>
        rw [hg] at hgate htree; dsimp only at hgate htree
        cases ht1 : (evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u ((MergedBitPiece.pieceGenX x).apply x)) u ((MergedBitPiece.pieceGenX x).apply x)).tree with
        | none =>
          rw [ht1] at htree; simp only [Option.some.injEq] at htree; subst htree
          exact ⟨rfl, Nat.le_refl p⟩
        | some t1 =>
          rw [ht1] at htree; simp only [Option.some.injEq] at htree; subst htree
          have h1 := ih _ u _ t1 (Nat.lt_trans hgate hp) (by omega) ht1
          exact ⟨rfl, Nat.le_refl p, by omega, lctBound_mono (by omega) h1.2⟩
      | cat u w =>
        rw [hg] at hgate htree; dsimp only at hgate htree
        generalize hr1eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u x) u x = r1 at htree
        generalize hr2eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag r1.state p true w r1.out) w r1.out = r2 at htree
        cases ht1 : r1.tree <;> cases ht2 : r2.tree
        · rw [ht1, ht2] at htree; simp only [Option.some.injEq] at htree; subst htree
          exact ⟨rfl, Nat.le_refl p⟩
        · rw [ht1, ht2] at htree; simp only [Option.some.injEq] at htree; subst htree
          have h2 := ih _ w _ _ (Nat.lt_trans hgate.2 hp) (by omega) (hr2eq ▸ ht2)
          exact ⟨rfl, Nat.le_refl p, by omega, lctBound_mono (by omega) h2.2⟩
        · rw [ht1, ht2] at htree; simp only [Option.some.injEq] at htree; subst htree
          have h1 := ih _ u _ _ (Nat.lt_trans hgate.1 hp) (by omega) (hr1eq ▸ ht1)
          exact ⟨rfl, Nat.le_refl p, by omega, lctBound_mono (by omega) h1.2⟩
        · rw [ht1, ht2] at htree; simp only [Option.some.injEq] at htree; subst htree
          have h1 := ih _ u _ _ (Nat.lt_trans hgate.1 hp) (by omega) (hr1eq ▸ ht1)
          have h2 := ih _ w _ _ (Nat.lt_trans hgate.2 hp) (by omega) (hr2eq ▸ ht2)
          exact ⟨rfl, Nat.le_refl p, by omega, lctBound_mono (by omega) h1.2, lctBound_mono (by omega) h2.2⟩

/-- **EXACT SINGLE-QUERY PER-GATE MISS CONSERVATION EQUALITY**:
    For ANY `DAGWF` `CompDAG`, ANY query `(p, x)`, and ANY gate `v < S`:
    `(r.state.cache v).length - (st.cache v).length = gateLeafCountOpt v r.tree` (ZERO slack!). -/
theorem evalGateStrahlerLog_width_delta_eq_gateLeaves {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (p v : Nat) (x : Dyad),
      p < dag.length → p < fuel → v < dag.length → Dyad.Lt Dyad.zero x →
      CacheSound dag st.cache → CacheNoDup st.cache →
      let r := evalGateStrahlerLog dag C0 fuel st p x
      (r.state.cache v).length - (st.cache v).length = gateLeafCountOpt v r.tree := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro st p v x hp hf hv hx hc hnd
    have hgate := hwf p hp
    unfold evalGateStrahlerLog; dsimp only
    cases hfind : findCoveringPiece (st.cache p) x with
    | some _ => dsimp only [gateLeafCountOpt]; exact Nat.sub_self _
    | none =>
      dsimp only
      by_cases hpv : p = v
      · subst hpv
        cases hg : dag.getD p .id with
        | id | genx | genX =>
          dsimp only [insertCacheCross, gateLeafCountOpt, projectGateCallTree]
          simp [insertAt, ctLeaves]
        | lift u | bfBridge u =>
          rw [hg] at hgate
          cases Dyad.leb x Dyad.one with
          | true =>
            simp only [ite_true, insertCacheCross, gateLeafCountOpt, projectGateCallTree]
            simp [insertAt, ctLeaves]
          | false =>
            simp only [Bool.false_eq_true, ite_false, insertCacheCross, gateLeafCountOpt]
            have hpr := evalGateStrahlerLog_preserves_gt hwf C0 f
              (recordCallEdges dag st p false u (Dyad.subOne x)) u p (Dyad.subOne x)
              (Nat.lt_trans hgate hp) (by omega) hgate
            have hroot : projectGateCallTree p
                (match (evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u (Dyad.subOne x)) u (Dyad.subOne x)).tree with
                 | none => LabeledCallTree.leaf p
                 | some t1 => LabeledCallTree.unary p t1) = some .leaf := by
              cases (evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u (Dyad.subOne x)) u (Dyad.subOne x)).tree <;>
                simp [projectGateCallTree]
            rw [hroot]; dsimp only [ctLeaves, insertAt]; rw [if_pos rfl, List.length_cons, hpr]
            dsimp only [recordCallEdges]; omega
        | nbBridge u =>
          rw [hg] at hgate
          dsimp only [insertCacheCross, gateLeafCountOpt]
          have hpr := evalGateStrahlerLog_preserves_gt hwf C0 f
            (recordCallEdges dag st p false u ((MergedBitPiece.pieceGenX x).apply x)) u p
            ((MergedBitPiece.pieceGenX x).apply x) (Nat.lt_trans hgate hp) (by omega) hgate
          have hroot : projectGateCallTree p
              (match (evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u ((MergedBitPiece.pieceGenX x).apply x)) u ((MergedBitPiece.pieceGenX x).apply x)).tree with
               | none => LabeledCallTree.leaf p
               | some t1 => LabeledCallTree.unary p t1) = some .leaf := by
            cases (evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u ((MergedBitPiece.pieceGenX x).apply x)) u ((MergedBitPiece.pieceGenX x).apply x)).tree <;>
              simp [projectGateCallTree]
          rw [hroot]; dsimp only [ctLeaves, insertAt]; rw [if_pos rfl, List.length_cons, hpr]
          dsimp only [recordCallEdges]; omega
        | cat u w =>
          rw [hg] at hgate
          dsimp only [insertCacheCross, gateLeafCountOpt]
          generalize hr1eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u x) u x = r1
          generalize hr2eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag r1.state p true w r1.out) w r1.out = r2
          have hpr1 : r1.state.cache p = st.cache p := by
            rw [← hr1eq]
            exact evalGateStrahlerLog_preserves_gt hwf C0 f _ u p x (Nat.lt_trans hgate.1 hp) (by omega) hgate.1
          have hpr2 : r2.state.cache p = r1.state.cache p := by
            rw [← hr2eq]
            exact evalGateStrahlerLog_preserves_gt hwf C0 f _ w p r1.out (Nat.lt_trans hgate.2 hp) (by omega) hgate.2
          have hroot : projectGateCallTree p
              (match r1.tree, r2.tree with
               | none, none => LabeledCallTree.leaf p
               | some t1, none => LabeledCallTree.unary p t1
               | none, some t2 => LabeledCallTree.unary p t2
               | some t1, some t2 => LabeledCallTree.binary p t1 t2) = some .leaf := by
            cases r1.tree <;> cases r2.tree <;> simp [projectGateCallTree]
          rw [hroot]; dsimp only [ctLeaves, insertAt]; rw [if_pos rfl, List.length_cons, hpr2, hpr1]; omega
      · have hne : v ≠ p := fun h => hpv h.symm
        cases hg : dag.getD p .id with
        | id | genx | genX =>
          dsimp only [insertCacheCross, gateLeafCountOpt, projectGateCallTree]
          simp [insertAt, hne, hpv]
        | lift u | bfBridge u =>
          rw [hg] at hgate
          cases hleb : Dyad.leb x Dyad.one with
          | true =>
            simp only [ite_true, insertCacheCross, gateLeafCountOpt, projectGateCallTree, hpv, ite_false]
            simp [insertAt, hne]
          | false =>
            simp only [Bool.false_eq_true, ite_false, insertCacheCross, gateLeafCountOpt]
            have hx1 := Dyad.leb_false_iff.mp hleb
            have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
              simp only [Dyad.Lt, Dyad.zero, Dyad.one, Dyad.subOne] at hx1 ⊢; omega
            have hih := ih (recordCallEdges dag st p false u (Dyad.subOne x)) u v (Dyad.subOne x)
              (Nat.lt_trans hgate hp) (by omega) hv hsub_pos hc hnd
            generalize hr1eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u (Dyad.subOne x)) u (Dyad.subOne x) = r1 at hih ⊢
            dsimp only [recordCallEdges] at hih
            have hins : ∀ pc, insertAt r1.state.cache p pc v = r1.state.cache v := fun pc => by unfold insertAt; simp [hne]
            rw [hins, hih]; unfold gateLeafCountOpt
            cases r1.tree with
            | none => simp [projectGateCallTree, hpv]
            | some t1 => simp [projectGateCallTree, hpv]
        | nbBridge u =>
          rw [hg] at hgate
          dsimp only [insertCacheCross, gateLeafCountOpt]
          have hy1_pos : Dyad.Lt Dyad.zero ((MergedBitPiece.pieceGenX x).apply x) :=
            (Dyad.lt_congr (Dyad.eqv_refl _) (MergedBitPiece.pieceGenX_sound x x (MergedBitPiece.pieceGenX_inDom hx))).mp (genX_pos hx)
          have hih := ih (recordCallEdges dag st p false u ((MergedBitPiece.pieceGenX x).apply x)) u v
            ((MergedBitPiece.pieceGenX x).apply x) (Nat.lt_trans hgate hp) (by omega) hv hy1_pos hc hnd
          generalize hr1eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u ((MergedBitPiece.pieceGenX x).apply x)) u ((MergedBitPiece.pieceGenX x).apply x) = r1 at hih ⊢
          dsimp only [recordCallEdges] at hih
          have hins : ∀ pc, insertAt r1.state.cache p pc v = r1.state.cache v := fun pc => by unfold insertAt; simp [hne]
          rw [hins, hih]; unfold gateLeafCountOpt
          cases r1.tree with
          | none => simp [projectGateCallTree, hpv]
          | some t1 => simp [projectGateCallTree, hpv]
        | cat u w =>
          rw [hg] at hgate
          dsimp only [insertCacheCross, gateLeafCountOpt]
          have hu_lt : u < dag.length := Nat.lt_trans hgate.1 hp
          have hw_lt : w < dag.length := Nat.lt_trans hgate.2 hp
          have hu_f : u < f := by omega
          have hw_f : w < f := by omega
          have hih1 := ih (recordCallEdges dag st p false u x) u v x hu_lt hu_f hv hx hc hnd
          have heq1 := evalGateStrahlerLog_eq_evalGate dag C0 f (recordCallEdges dag st p false u x) u x
          have hsp1 := evalGate_spec hwf C0 f st.cache u x hu_lt hu_f hx hc hnd
          generalize hr1eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u x) u x = r1 at hih1 heq1 ⊢
          dsimp only [recordCallEdges] at hih1 heq1
          have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
          have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
          have hmono1 : (st.cache v).length ≤ (r1.state.cache v).length := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.1 v
          have hy1_pos : Dyad.Lt Dyad.zero r1.out := by
            rw [heq1.2.1]
            have hupos : Dyad.Lt Dyad.zero ((evalDAG dag u).fwd x) := by
              rw [← evalDAG_eq_of_lt_fuel hwf hu_lt hu_f]; exact evalDAG_pos hwf f u hu_lt hu_f x hx
            exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsp1.2.2.1)).mp hupos
          have hih2 := ih (recordCallEdges dag r1.state p true w r1.out) w v r1.out hw_lt hw_f hv hy1_pos hc1 hnd1
          have heq2 := evalGateStrahlerLog_eq_evalGate dag C0 f (recordCallEdges dag r1.state p true w r1.out) w r1.out
          have hsp2 := evalGate_spec hwf C0 f r1.state.cache w r1.out hw_lt hw_f hy1_pos hc1 hnd1
          generalize hr2eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag r1.state p true w r1.out) w r1.out = r2 at hih2 heq2 ⊢
          dsimp only [recordCallEdges] at hih2 heq2
          have hmono2 : (r1.state.cache v).length ≤ (r2.state.cache v).length := by rw [heq2.2.2.1]; exact hsp2.2.2.2.2.1 v
          have hins : insertAt r2.state.cache p (MergedBitPiece.comp r1.piece r2.piece) v = r2.state.cache v := by
            unfold insertAt; simp [hne]
          rw [hins]
          have hsplit : (r2.state.cache v).length - (st.cache v).length =
              gateLeafCountOpt v r1.tree + gateLeafCountOpt v r2.tree := by omega
          rw [hsplit]; unfold gateLeafCountOpt
          cases ht1 : r1.tree <;> cases ht2 : r2.tree
          · simp [projectGateCallTree, hpv]
          · simp [projectGateCallTree, hpv]
          · simp [projectGateCallTree, hpv]
          · simp only [projectGateCallTree, hpv, ite_false]
            cases projectGateCallTree v _ <;> cases projectGateCallTree v _ <;> simp [ctLeaves]

/-- **EXACT CALL-TREE HEIGHT ≤ PER-QUERY ACTIVE-CROSSING DEPTH**:
    Whenever `projectGateCallTree v lt = some T` inside `evalGateStrahlerLog` at `(p, x)`,
    `0 < activeCrossPathsTo dag r.state.activeCrossEdge v p` AND
    `ctHeight T ≤ activeCrossDepth dag r.state.activeCrossEdge v p`! -/
theorem evalGateStrahlerLog_callTreeHeight_le_activeCrossDepth {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (fuel : Nat) (st : CrossQueryState) (p v : Nat) (x : Dyad) (lt : LabeledCallTree) (T : CallTree),
      p < dag.length → p < fuel → v < dag.length →
      (evalGateStrahlerLog dag C0 fuel st p x).tree = some lt →
      projectGateCallTree v lt = some T →
      0 < activeCrossPathsTo dag (evalGateStrahlerLog dag C0 fuel st p x).state.activeCrossEdge v p ∧
      ctHeight T ≤ activeCrossDepth dag (evalGateStrahlerLog dag C0 fuel st p x).state.activeCrossEdge v p := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hf; exact False.elim (by omega)
  | succ f ih =>
    intro st p v x lt T hp hf hv htree hproj
    have hgate := hwf p hp
    have hspec := evalGateStrahlerLog_tree_spec hwf C0 (f + 1) st p x lt hp hf htree
    have hnotlt : ¬ (p < v) := fun hlt => by
      have hnone := projectGateCallTree_none_of_lt hspec.2 hlt
      rw [hproj] at hnone; cases hnone
    have heq_p : ∀ e, activeCrossPathsTo dag e v p = branchPathsToAux dag e v (f + 1) p := fun e =>
      (branchPathsTo_eq_of_lt_fuel hwf e hp hf).symm
    have heq_d : ∀ e, activeCrossDepth dag e v p = branchSplitDepthAux dag e v (f + 1) p := fun e =>
      (branchSplitDepth_eq_of_lt_fuel hwf e hp hf).symm
    by_cases hpv : p = v
    · subst hpv
      rw [projectGateCallTree_eq_some_leaf_of_root hspec.1] at hproj
      simp only [Option.some.injEq] at hproj; subst hproj
      rw [heq_p, heq_d]; unfold branchPathsToAux branchSplitDepthAux
      simp only [ite_true]; exact ⟨by decide, Nat.le_refl 0⟩
    · unfold evalGateStrahlerLog at htree ⊢; dsimp only at htree ⊢
      cases hfind : findCoveringPiece (st.cache p) x with
      | some _ => rw [hfind] at htree; cases htree
      | none =>
        rw [hfind] at htree; dsimp only at htree ⊢
        -- Helper for a single child call that returned `some tc`
        have childMissEdge : ∀ (st0 : CrossQueryState) (br : Bool) (c : Nat) (y : Dyad) (tc : LabeledCallTree),
            c < f →
            (evalGateStrahlerLog dag C0 f (recordCallEdges dag st0 p br c y) c y).tree = some tc →
            (evalGateStrahlerLog dag C0 f (recordCallEdges dag st0 p br c y) c y).state.activeCrossEdge p br c = true := by
          intro st0 br c y tc hc_f htc
          have hmiss : findCoveringPiece (st0.cache c) y = none := by
            cases hfc : findCoveringPiece (st0.cache c) y with
            | none => rfl
            | some pc =>
              have hnone := (evalGateStrahlerLog_tree_isSome_iff_miss dag C0 f (recordCallEdges dag st0 p br c y) c y (by omega)).mpr
                (by dsimp only [recordCallEdges]; rw [hfc]; intro h; cases h)
              rw [htc] at hnone; cases hnone
          have hset : (recordCallEdges dag st0 p br c y).activeCrossEdge p br c = true := by
            unfold recordCallEdges; dsimp only; rw [hmiss]; dsimp only [Option.isNone]; exact setBranchEdge_self _ _ _ _
          exact (evalGateStrahlerLog_edgesMono dag C0 f _ c y).2 p br c hset
        cases hg : dag.getD p .id with
        | id | genx | genX =>
          rw [hg] at htree; simp only [Option.some.injEq] at htree; subst htree
          unfold projectGateCallTree at hproj; simp only [hpv, ite_false] at hproj; cases hproj
        | lift u | bfBridge u =>
          rw [hg] at hgate htree; dsimp only at hgate htree ⊢
          cases hleb : Dyad.leb x Dyad.one with
          | true =>
            rw [hleb] at htree; simp only [ite_true, Option.some.injEq] at htree; subst htree
            unfold projectGateCallTree at hproj; simp only [hpv, ite_false] at hproj; cases hproj
          | false =>
            rw [hleb] at htree; simp only [Bool.false_eq_true, ite_false] at htree ⊢
            have hu_lt : u < dag.length := Nat.lt_trans hgate hp
            have hu_f : u < f := by omega
            generalize hr1eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u (Dyad.subOne x)) u (Dyad.subOne x) = r1 at htree ⊢
            cases ht1 : r1.tree with
            | none =>
              rw [ht1] at htree; simp only [Option.some.injEq] at htree; subst htree
              unfold projectGateCallTree at hproj; simp only [hpv, ite_false] at hproj; cases hproj
            | some t1 =>
              rw [ht1] at htree; simp only [Option.some.injEq] at htree; subst htree
              unfold projectGateCallTree at hproj; simp only [hpv, ite_false] at hproj
              have hih := ih _ u v _ t1 T hu_lt hu_f hv (hr1eq ▸ ht1) hproj
              rw [hr1eq] at hih
              have hedge := childMissEdge st false u (Dyad.subOne x) t1 hu_f (hr1eq ▸ ht1)
              rw [hr1eq] at hedge
              rw [heq_p, heq_d]; unfold branchPathsToAux branchSplitDepthAux
              simp only [hpv, hnotlt, ite_false, hg, insertCacheCross, hedge, ite_true]
              rw [branchPathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f, branchSplitDepth_eq_of_lt_fuel hwf _ hu_lt hu_f]
              exact hih
        | nbBridge u =>
          rw [hg] at hgate htree; dsimp only at hgate htree ⊢
          have hu_lt : u < dag.length := Nat.lt_trans hgate hp
          have hu_f : u < f := by omega
          generalize hr1eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u ((MergedBitPiece.pieceGenX x).apply x)) u ((MergedBitPiece.pieceGenX x).apply x) = r1 at htree ⊢
          cases ht1 : r1.tree with
          | none =>
            rw [ht1] at htree; simp only [Option.some.injEq] at htree; subst htree
            unfold projectGateCallTree at hproj; simp only [hpv, ite_false] at hproj; cases hproj
          | some t1 =>
            rw [ht1] at htree; simp only [Option.some.injEq] at htree; subst htree
            unfold projectGateCallTree at hproj; simp only [hpv, ite_false] at hproj
            have hih := ih _ u v _ t1 T hu_lt hu_f hv (hr1eq ▸ ht1) hproj
            rw [hr1eq] at hih
            have hedge := childMissEdge st false u ((MergedBitPiece.pieceGenX x).apply x) t1 hu_f (hr1eq ▸ ht1)
            rw [hr1eq] at hedge
            rw [heq_p, heq_d]; unfold branchPathsToAux branchSplitDepthAux
            simp only [hpv, hnotlt, ite_false, hg, insertCacheCross, hedge, ite_true]
            rw [branchPathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f, branchSplitDepth_eq_of_lt_fuel hwf _ hu_lt hu_f]
            exact hih
        | cat u w =>
          rw [hg] at hgate htree; dsimp only at hgate htree ⊢
          have hu_lt : u < dag.length := Nat.lt_trans hgate.1 hp
          have hw_lt : w < dag.length := Nat.lt_trans hgate.2 hp
          have hu_f : u < f := by omega
          have hw_f : w < f := by omega
          generalize hr1eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag st p false u x) u x = r1 at htree ⊢
          generalize hr2eq : evalGateStrahlerLog dag C0 f (recordCallEdges dag r1.state p true w r1.out) w r1.out = r2 at htree ⊢
          have hm12 : BranchEdgeMono r1.state.activeCrossEdge r2.state.activeCrossEdge := by
            rw [← hr2eq]
            exact branchEdgeMono_trans (crossEdgesMono_recordCallEdges dag r1.state p true w r1.out).2
              (evalGateStrahlerLog_edgesMono dag C0 f _ w r1.out).2
          rw [heq_p, heq_d]; unfold branchPathsToAux branchSplitDepthAux
          simp only [hpv, hnotlt, ite_false, hg, insertCacheCross]
          rw [branchPathsTo_eq_of_lt_fuel hwf _ hu_lt hu_f, branchPathsTo_eq_of_lt_fuel hwf _ hw_lt hw_f,
              branchSplitDepth_eq_of_lt_fuel hwf _ hu_lt hu_f, branchSplitDepth_eq_of_lt_fuel hwf _ hw_lt hw_f]
          cases ht1 : r1.tree <;> cases ht2 : r2.tree
          · rw [ht1, ht2] at htree; simp only [Option.some.injEq] at htree; subst htree
            unfold projectGateCallTree at hproj; simp only [hpv, ite_false] at hproj; cases hproj
          · rw [ht1, ht2] at htree; simp only [Option.some.injEq] at htree; subst htree
            unfold projectGateCallTree at hproj; simp only [hpv, ite_false] at hproj
            have hih2 := ih _ w v _ _ T hw_lt hw_f hv (hr2eq ▸ ht2) hproj; rw [hr2eq] at hih2
            have he2 := childMissEdge r1.state true w r1.out _ hw_f (hr2eq ▸ ht2); rw [hr2eq] at he2
            simp only [he2, ite_true]
            change 0 < (if r2.state.activeCrossEdge p false u then activeCrossPathsTo dag r2.state.activeCrossEdge v u else 0) +
                activeCrossPathsTo dag r2.state.activeCrossEdge v w ∧ _
            refine ⟨by omega, ?_⟩
            by_cases hpu : (if r2.state.activeCrossEdge p false u then branchPathsTo dag r2.state.activeCrossEdge v u else 0) > 0
            · have hpw : branchPathsTo dag r2.state.activeCrossEdge v w > 0 := hih2.1
              simp only [hpu, hpw, decide_true, Bool.and_self, ite_true]
              exact Nat.le_trans (Nat.le_trans hih2.2 (Nat.le_max_right _ _)) (Nat.le_add_left _ 1)
            · have hpw : branchPathsTo dag r2.state.activeCrossEdge v w > 0 := hih2.1
              simp only [hpu, hpw, decide_false, decide_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
              exact hih2.2
          · rw [ht1, ht2] at htree; simp only [Option.some.injEq] at htree; subst htree
            unfold projectGateCallTree at hproj; simp only [hpv, ite_false] at hproj
            have hih1 := ih _ u v _ _ T hu_lt hu_f hv (hr1eq ▸ ht1) hproj; rw [hr1eq] at hih1
            have he1 := hm12 p false u (hr1eq ▸ childMissEdge st false u x _ hu_f (hr1eq ▸ ht1))
            have hp1_m : branchPathsTo dag r1.state.activeCrossEdge v u ≤ branchPathsTo dag r2.state.activeCrossEdge v u :=
              branchPathsTo_mono_edge hwf hm12 v (u + 1) u hu_lt (Nat.lt_succ_self u)
            have hd1_m : branchSplitDepth dag r1.state.activeCrossEdge v u ≤ branchSplitDepth dag r2.state.activeCrossEdge v u :=
              branchSplitDepth_mono_edge hwf hm12 v (u + 1) u hu_lt (Nat.lt_succ_self u)
            simp only [he1, ite_true]
            have hpu : branchPathsTo dag r2.state.activeCrossEdge v u > 0 := by unfold activeCrossPathsTo at hih1; omega
            have hdu : ctHeight T ≤ branchSplitDepth dag r2.state.activeCrossEdge v u := by unfold activeCrossDepth at hih1; omega
            refine ⟨by omega, ?_⟩
            by_cases hpw : (if r2.state.activeCrossEdge p true w then branchPathsTo dag r2.state.activeCrossEdge v w else 0) > 0
            · simp only [hpu, hpw, decide_true, Bool.and_self, ite_true]
              exact Nat.le_trans (Nat.le_trans hdu (Nat.le_max_left _ _)) (Nat.le_add_left _ 1)
            · simp only [hpu, hpw, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
              exact hdu
          · rw [ht1, ht2] at htree; simp only [Option.some.injEq] at htree; subst htree
            unfold projectGateCallTree at hproj; simp only [hpv, ite_false] at hproj
            cases hpl : projectGateCallTree v _ with
            | none =>
              rw [hpl] at hproj
              cases hpr : projectGateCallTree v _ with
              | none => rw [hpr] at hproj; cases hproj
              | some tr =>
                rw [hpr] at hproj; simp only [Option.some.injEq] at hproj; subst hproj
                have hih2 := ih _ w v _ _ tr hw_lt hw_f hv (hr2eq ▸ ht2) hpr; rw [hr2eq] at hih2
                have he2 := childMissEdge r1.state true w r1.out _ hw_f (hr2eq ▸ ht2); rw [hr2eq] at he2
                simp only [he2, ite_true]
                have hpw : branchPathsTo dag r2.state.activeCrossEdge v w > 0 := hih2.1
                refine ⟨by omega, ?_⟩
                by_cases hpu : (if r2.state.activeCrossEdge p false u then branchPathsTo dag r2.state.activeCrossEdge v u else 0) > 0
                · simp only [hpu, hpw, decide_true, Bool.and_self, ite_true]
                  exact Nat.le_trans (Nat.le_trans hih2.2 (Nat.le_max_right _ _)) (Nat.le_add_left _ 1)
                · simp only [hpu, hpw, decide_false, decide_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
                  exact hih2.2
            | some tl =>
              rw [hpl] at hproj
              have hih1 := ih _ u v _ _ tl hu_lt hu_f hv (hr1eq ▸ ht1) hpl; rw [hr1eq] at hih1
              have he1 := hm12 p false u (hr1eq ▸ childMissEdge st false u x _ hu_f (hr1eq ▸ ht1))
              have hp1_m : branchPathsTo dag r1.state.activeCrossEdge v u ≤ branchPathsTo dag r2.state.activeCrossEdge v u :=
                branchPathsTo_mono_edge hwf hm12 v (u + 1) u hu_lt (Nat.lt_succ_self u)
              have hd1_m : branchSplitDepth dag r1.state.activeCrossEdge v u ≤ branchSplitDepth dag r2.state.activeCrossEdge v u :=
                branchSplitDepth_mono_edge hwf hm12 v (u + 1) u hu_lt (Nat.lt_succ_self u)
              have hpu : branchPathsTo dag r2.state.activeCrossEdge v u > 0 := by unfold activeCrossPathsTo at hih1; omega
              have hdu : ctHeight tl ≤ branchSplitDepth dag r2.state.activeCrossEdge v u := by unfold activeCrossDepth at hih1; omega
              cases hpr : projectGateCallTree v _ with
              | none =>
                rw [hpr] at hproj; simp only [Option.some.injEq] at hproj; subst hproj
                simp only [he1, ite_true]
                refine ⟨by omega, ?_⟩
                by_cases hpw : (if r2.state.activeCrossEdge p true w then branchPathsTo dag r2.state.activeCrossEdge v w else 0) > 0
                · simp only [hpu, hpw, decide_true, Bool.and_self, ite_true]
                  exact Nat.le_trans (Nat.le_trans hdu (Nat.le_max_left _ _)) (Nat.le_add_left _ 1)
                · simp only [hpu, hpw, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
                  exact hdu
              | some tr =>
                rw [hpr] at hproj; simp only [Option.some.injEq] at hproj; subst hproj
                have hih2 := ih _ w v _ _ tr hw_lt hw_f hv (hr2eq ▸ ht2) hpr; rw [hr2eq] at hih2
                have he2 := childMissEdge r1.state true w r1.out _ hw_f (hr2eq ▸ ht2); rw [hr2eq] at he2
                have hpw : branchPathsTo dag r2.state.activeCrossEdge v w > 0 := hih2.1
                simp only [he1, he2, ite_true, hpu, hpw, decide_true, Bool.and_self]
                dsimp only [ctHeight]
                have hmax : Nat.max (ctHeight tl) (ctHeight tr) ≤
                    Nat.max (branchSplitDepth dag r2.state.activeCrossEdge v u)
                            (branchSplitDepth dag r2.state.activeCrossEdge v w) :=
                  Nat.max_le.mpr ⟨Nat.le_trans hdu (Nat.le_max_left _ _), Nat.le_trans hih2.2 (Nat.le_max_right _ _)⟩
                exact ⟨by omega, by omega⟩

-- =============================================================================
-- Per-Query `StrahlerQueryTrace` & `runDAGQueriesStrahlerLog`
-- =============================================================================

structure StrahlerQueryTrace where
  root          : Nat
  probe         : Dyad
  tree          : Option LabeledCallTree
  actEdge1Q     : BranchEdge
  activeCross1Q : BranchEdge

structure StrahlerBatchRes where
  outputs      : List Dyad
  state        : CrossQueryState
  perQueryLogs : List StrahlerQueryTrace
  totalMisses  : Nat
  totalCalls   : Nat
  totalRamOps  : Nat

def runDAGQueriesStrahlerLog (dag : List DAGGate) (C0 : Nat) :
    CrossQueryState → List (Nat × Dyad) → StrahlerBatchRes
  | st, [] => ⟨[], st, [], 0, 0, 0⟩
  | st, (r, x) :: rest =>
    let stFresh : CrossQueryState := ⟨st.cache, emptyBranchEdge, emptyBranchEdge⟩
    let r1 := evalGateStrahlerLog dag C0 (r + 1) stFresh r x
    let qLog : StrahlerQueryTrace := ⟨r, x, r1.tree, r1.state.actEdge, r1.state.activeCrossEdge⟩
    let stNext := unionCrossState st r1.state
    let r2 := runDAGQueriesStrahlerLog dag C0 stNext rest
    ⟨r1.out :: r2.outputs, r2.state, qLog :: r2.perQueryLogs,
     r1.misses + r2.totalMisses, r1.calls + r2.totalCalls, r1.ramOps + r2.totalRamOps⟩

/-- Exact zero-overhead observational parity between `runDAGQueriesStrahlerLog` and `runDAGQueries` (`∅` postulates!). -/
theorem runDAGQueriesStrahlerLog_eq_runDAGQueries (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      let rS := runDAGQueriesStrahlerLog dag C0 st qs
      let rE := runDAGQueries dag C0 st.cache qs
      rS.outputs = rE.outputs ∧ rS.state.cache = rE.cache ∧
      rS.totalMisses = rE.totalMisses ∧ rS.totalCalls = rE.totalCalls ∧ rS.totalRamOps = rE.totalRamOps := by
  intro qs
  induction qs with
  | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons q rest ih =>
    rcases q with ⟨r, x⟩
    intro st
    unfold runDAGQueriesStrahlerLog runDAGQueries; dsimp only [unionCrossState]
    let stFresh : CrossQueryState := ⟨st.cache, emptyBranchEdge, emptyBranchEdge⟩
    have h1 := evalGateStrahlerLog_eq_evalGate dag C0 (r + 1) stFresh r x
    dsimp only [stFresh] at h1
    rcases h1 with ⟨_, ho1, hc1, hm1, hcl1, hr1⟩
    have h2 := ih (unionCrossState st (evalGateStrahlerLog dag C0 (r + 1) stFresh r x).state)
    dsimp only [unionCrossState, stFresh] at h2
    rcases h2 with ⟨ho2, hc2, hm2, hcl2, hr2⟩
    rw [ho2, hc2, hm2, hcl2, hr2, ho1, hc1, hm1, hcl1, hr1]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem runDAGQueriesStrahlerLog_perQueryLogs_length (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      (runDAGQueriesStrahlerLog dag C0 st qs).perQueryLogs.length = qs.length
  | [], _ => rfl
  | (_, _) :: rest, st => by
    unfold runDAGQueriesStrahlerLog; dsimp only [List.length_cons]
    rw [runDAGQueriesStrahlerLog_perQueryLogs_length dag C0 rest _]

theorem runDAGQueriesStrahlerLog_edgesMono (dag : List DAGGate) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      CrossEdgesMono st (runDAGQueriesStrahlerLog dag C0 st qs).state
  | [], st => crossEdgesMono_refl st
  | (_, _) :: rest, st => by
    unfold runDAGQueriesStrahlerLog; dsimp only
    exact crossEdgesMono_trans (crossEdgesMono_unionCrossState_left st _)
      (runDAGQueriesStrahlerLog_edgesMono dag C0 rest _)

-- Per-query call-tree & Horton–Strahler metrics
def activeCallTree1Q (qLog : StrahlerQueryTrace) : CallTree :=
  match qLog.tree with
  | none => .leaf
  | some lt => toActiveCallTree lt

def gateCallTree1Q (v : Nat) (qLog : StrahlerQueryTrace) : Option CallTree :=
  match qLog.tree with
  | none => none
  | some lt => projectGateCallTree v lt

def queryHeight1Q (qLog : StrahlerQueryTrace) : Nat := ctHeight (activeCallTree1Q qLog)
def queryStrahler1Q (qLog : StrahlerQueryTrace) : Nat := ctStrahler (activeCallTree1Q qLog)

def callTreeHeight1Q (v : Nat) (qLog : StrahlerQueryTrace) : Nat :=
  match gateCallTree1Q v qLog with
  | none => 0
  | some T => ctHeight T

def strahler1Q (v : Nat) (qLog : StrahlerQueryTrace) : Nat :=
  match gateCallTree1Q v qLog with
  | none => 0
  | some T => ctStrahler T

def gateLeafCount1Q (v : Nat) (qLog : StrahlerQueryTrace) : Nat :=
  match gateCallTree1Q v qLog with
  | none => 0
  | some T => ctLeaves T

def activeCrossDepth1Q (dag : List DAGGate) (qLog : StrahlerQueryTrace) (v : Nat) : Nat :=
  activeCrossDepth dag qLog.activeCross1Q v qLog.root

def sum1QGateLeaves (v : Nat) : List StrahlerQueryTrace → Nat
  | [] => 0
  | qLog :: rest => gateLeafCount1Q v qLog + sum1QGateLeaves v rest

def activeRootCountStrahler1Q (v : Nat) : List StrahlerQueryTrace → Nat
  | [] => 0
  | qLog :: rest =>
    (if (gateCallTree1Q v qLog).isSome then 1 else 0) + activeRootCountStrahler1Q v rest

def sum1QBinomBound (v : Nat) : List StrahlerQueryTrace → Nat
  | [] => 0
  | qLog :: rest =>
    (match gateCallTree1Q v qLog with | none => 0 | some T => binomSum (ctHeight T) (ctStrahler T)) +
    sum1QBinomBound v rest

theorem activeRootCountStrahler1Q_le_length (v : Nat) :
    ∀ qLogs : List StrahlerQueryTrace, activeRootCountStrahler1Q v qLogs ≤ qLogs.length
  | [] => Nat.le_refl 0
  | qLog :: rest => by
    unfold activeRootCountStrahler1Q; simp only [List.length_cons]
    have ih := activeRootCountStrahler1Q_le_length v rest
    cases (gateCallTree1Q v qLog).isSome <;> simp <;> omega

theorem strahler1Q_le_queryStrahler1Q (v : Nat) (qLog : StrahlerQueryTrace) :
    strahler1Q v qLog ≤ queryStrahler1Q qLog := by
  unfold strahler1Q queryStrahler1Q gateCallTree1Q activeCallTree1Q
  cases qLog.tree with
  | none => exact Nat.zero_le _
  | some lt =>
    dsimp only
    cases hproj : projectGateCallTree v lt with
    | none => exact Nat.zero_le _
    | some T => exact (projectGateCallTree_le_toActiveCallTree hproj).2.1

theorem callTreeHeight1Q_le_queryHeight1Q (v : Nat) (qLog : StrahlerQueryTrace) :
    callTreeHeight1Q v qLog ≤ queryHeight1Q qLog := by
  unfold callTreeHeight1Q queryHeight1Q gateCallTree1Q activeCallTree1Q
  cases qLog.tree with
  | none => exact Nat.zero_le _
  | some lt =>
    dsimp only
    cases hproj : projectGateCallTree v lt with
    | none => exact Nat.zero_le _
    | some T => exact (projectGateCallTree_le_toActiveCallTree hproj).1

theorem gateLeafCount1Q_le_activeCallTree_leaves (v : Nat) (qLog : StrahlerQueryTrace) :
    gateLeafCount1Q v qLog ≤ ctLeaves (activeCallTree1Q qLog) := by
  unfold gateLeafCount1Q gateCallTree1Q activeCallTree1Q
  cases qLog.tree with
  | none => exact Nat.zero_le _
  | some lt =>
    dsimp only
    cases hproj : projectGateCallTree v lt with
    | none => exact Nat.zero_le _
    | some T => exact (projectGateCallTree_le_toActiveCallTree hproj).2.2

theorem runDAGQueriesStrahlerLog_width_delta_eq_sum1QGateLeaves {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState) (v : Nat),
      v < dag.length → QueriesValid dag.length qs → CacheSound dag st.cache → CacheNoDup st.cache →
      let res := runDAGQueriesStrahlerLog dag C0 st qs
      (res.state.cache v).length - (st.cache v).length = sum1QGateLeaves v res.perQueryLogs := by
  intro qs
  induction qs with
  | nil => intro _ _ _ _ _ _; dsimp only [runDAGQueriesStrahlerLog, sum1QGateLeaves]; exact Nat.sub_self _
  | cons q rest ih =>
    rcases q with ⟨r, x⟩
    intro st v hv ⟨hr, hx, hrest⟩ hc hnd
    unfold runDAGQueriesStrahlerLog; dsimp only [sum1QGateLeaves]
    let stFresh : CrossQueryState := ⟨st.cache, emptyBranchEdge, emptyBranchEdge⟩
    have h1 := evalGateStrahlerLog_width_delta_eq_gateLeaves hwf C0 (r + 1) stFresh r v x
      hr (Nat.lt_succ_self r) hv hx hc hnd
    have heq1 := evalGateStrahlerLog_eq_evalGate dag C0 (r + 1) stFresh r x
    have hsp1 := evalGate_spec hwf C0 (r + 1) st.cache r x hr (Nat.lt_succ_self r) hx hc hnd
    generalize hr1eq : evalGateStrahlerLog dag C0 (r + 1) stFresh r x = r1 at h1 heq1 ⊢
    dsimp only [stFresh] at h1 heq1
    have hc1 : CacheSound dag r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.1
    have hnd1 : CacheNoDup r1.state.cache := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.2.2.1
    have hmono1 : (st.cache v).length ≤ (r1.state.cache v).length := by rw [heq1.2.2.1]; exact hsp1.2.2.2.2.1 v
    have h2 := ih (unionCrossState st r1.state) v hv hrest hc1 hnd1
    have heq2 := runDAGQueriesStrahlerLog_eq_runDAGQueries dag C0 rest (unionCrossState st r1.state)
    have hsp2 := runDAGQueries_spec hwf C0 rest r1.state.cache hrest hc1 hnd1
    have hmono2 : (r1.state.cache v).length ≤ ((runDAGQueriesStrahlerLog dag C0 (unionCrossState st r1.state) rest).state.cache v).length := by
      rw [heq2.2.1]; exact hsp2.2.2.1 v
    dsimp only [unionCrossState] at h2 hmono2 ⊢
    have hleafEq : gateLeafCount1Q v ⟨r, x, r1.tree, r1.state.actEdge, r1.state.activeCrossEdge⟩ =
        gateLeafCountOpt v r1.tree := by
      unfold gateLeafCount1Q gateCallTree1Q gateLeafCountOpt; cases r1.tree <;> rfl
    rw [hleafEq]; omega

/-- Full per-query structural & 6-tier hierarchy invariant for `runDAGQueriesStrahlerLog`. -/
theorem runDAGQueriesStrahlerLog_query_invariants {dag : List DAGGate} (hwf : DAGWF dag) (C0 : Nat) :
    ∀ (qs : List (Nat × Dyad)) (st : CrossQueryState),
      QueriesValid dag.length qs → CrossEdgeHierarchy dag st →
      let res := runDAGQueriesStrahlerLog dag C0 st qs
      CrossEdgeHierarchy dag res.state ∧
      (∀ qLog ∈ res.perQueryLogs,
        qLog.root < dag.length ∧
        queryHeight1Q qLog ≤ qLog.root ∧
        (∀ v, v < dag.length →
          strahler1Q v qLog ≤ callTreeHeight1Q v qLog ∧
          callTreeHeight1Q v qLog ≤ activeCrossDepth1Q dag qLog v ∧
          activeCrossDepth1Q dag qLog v ≤ activeCrossDepth dag res.state.activeCrossEdge v qLog.root ∧
          activeCrossDepth dag res.state.activeCrossEdge v qLog.root ≤ splitDepth dag res.state.actEdge v qLog.root ∧
          splitDepth dag res.state.actEdge v qLog.root ≤ staticDiamondDepth dag v qLog.root)) := by
  intro qs
  induction qs with
  | nil => intro st _ hh; exact ⟨hh, fun _ h => by cases h⟩
  | cons q rest ih =>
    rcases q with ⟨r, x⟩
    intro st ⟨hr, hx, hrest⟩ hh
    unfold runDAGQueriesStrahlerLog; dsimp only
    let stFresh : CrossQueryState := ⟨st.cache, emptyBranchEdge, emptyBranchEdge⟩
    have hhFresh : CrossEdgeHierarchy dag stFresh :=
      ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    have hh1 := evalGateStrahlerLog_hierarchy dag C0 (r + 1) stFresh r x hhFresh
    have hhNext := crossEdgeHierarchy_union hh hh1
    have hih := ih (unionCrossState st (evalGateStrahlerLog dag C0 (r + 1) stFresh r x).state) hrest hhNext
    refine ⟨hih.1, ?_⟩
    intro qLog hmem
    cases hmem with
    | head =>
      let r1 := evalGateStrahlerLog dag C0 (r + 1) stFresh r x
      let qLog0 : StrahlerQueryTrace := ⟨r, x, r1.tree, r1.state.actEdge, r1.state.activeCrossEdge⟩
      have hmono := crossEdgesMono_trans (crossEdgesMono_unionCrossState_right st r1.state)
        (runDAGQueriesStrahlerLog_edgesMono dag C0 rest (unionCrossState st r1.state))
      have hqh : queryHeight1Q qLog0 ≤ r := by
        unfold queryHeight1Q activeCallTree1Q; dsimp only [qLog0]
        cases ht : r1.tree with
        | none => exact Nat.zero_le r
        | some lt =>
          exact ctHeight_toActiveCallTree_le (evalGateStrahlerLog_tree_spec hwf C0 (r + 1) stFresh r x lt hr (Nat.lt_succ_self r) ht).2
      refine ⟨hr, hqh, ?_⟩
      intro v hv
      have h12 : strahler1Q v qLog0 ≤ callTreeHeight1Q v qLog0 := by
        unfold strahler1Q callTreeHeight1Q gateCallTree1Q; dsimp only [qLog0]
        cases r1.tree with
        | none => exact Nat.le_refl 0
        | some lt =>
          dsimp only
          cases projectGateCallTree v lt with
          | none => exact Nat.le_refl 0
          | some T => exact ctStrahler_le_ctHeight T
      have h23 : callTreeHeight1Q v qLog0 ≤ activeCrossDepth1Q dag qLog0 v := by
        unfold callTreeHeight1Q activeCrossDepth1Q gateCallTree1Q; dsimp only [qLog0]
        cases ht : r1.tree with
        | none => exact Nat.zero_le _
        | some lt =>
          dsimp only
          cases hp : projectGateCallTree v lt with
          | none => exact Nat.zero_le _
          | some T =>
            exact (evalGateStrahlerLog_callTreeHeight_le_activeCrossDepth hwf C0 (r + 1) stFresh r v x lt T hr (Nat.lt_succ_self r) hv ht hp).2
      have h34 : activeCrossDepth1Q dag qLog0 v ≤
          activeCrossDepth dag (runDAGQueriesStrahlerLog dag C0 (unionCrossState st r1.state) rest).state.activeCrossEdge v r :=
        branchSplitDepth_mono_edge hwf hmono.2 v (r + 1) r hr (Nat.lt_succ_self r)
      have h45 : activeCrossDepth dag (runDAGQueriesStrahlerLog dag C0 (unionCrossState st r1.state) rest).state.activeCrossEdge v r ≤
          splitDepth dag (runDAGQueriesStrahlerLog dag C0 (unionCrossState st r1.state) rest).state.actEdge v r :=
        branchSplitDepth_mono_edge hwf hih.1.1 v (r + 1) r hr (Nat.lt_succ_self r)
      have h56 : splitDepth dag (runDAGQueriesStrahlerLog dag C0 (unionCrossState st r1.state) rest).state.actEdge v r ≤
          staticDiamondDepth dag v r :=
        branchSplitDepth_mono_edge hwf hih.1.2 v (r + 1) r hr (Nat.lt_succ_self r)
      exact ⟨h12, h23, h34, h45, h56⟩
    | tail _ ht => exact hih.2 qLog ht

theorem sum1QGateLeaves_le_binom_bounds (v L s : Nat) :
    ∀ qLogs : List StrahlerQueryTrace,
      (∀ qLog ∈ qLogs, callTreeHeight1Q v qLog ≤ L ∧ strahler1Q v qLog ≤ s) →
      sum1QGateLeaves v qLogs ≤ sum1QBinomBound v qLogs ∧
      sum1QBinomBound v qLogs ≤ activeRootCountStrahler1Q v qLogs * binomSum L s ∧
      activeRootCountStrahler1Q v qLogs * binomSum L s ≤ qLogs.length * binomSum L s ∧
      qLogs.length * binomSum L s ≤ qLogs.length * (L + 1) ^ s
  | [], _ => by simp [sum1QGateLeaves, sum1QBinomBound, activeRootCountStrahler1Q]
  | qLog :: rest, hb => by
    have ih := sum1QGateLeaves_le_binom_bounds v L s rest (fun q hq => hb q (List.Mem.tail _ hq))
    have hq := hb qLog (List.Mem.head _)
    unfold sum1QGateLeaves sum1QBinomBound activeRootCountStrahler1Q gateLeafCount1Q
    simp only [List.length_cons]
    cases hg : gateCallTree1Q v qLog with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.zero_add]
      have hstep : rest.length * binomSum L s ≤ (rest.length + 1) * binomSum L s :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hpow : (rest.length + 1) * binomSum L s ≤ (rest.length + 1) * (L + 1) ^ s :=
        Nat.mul_le_mul_left _ (binomSum_le_pow L s)
      exact ⟨ih.1, ih.2.1, Nat.le_trans ih.2.2.1 hstep, hpow⟩
    | some T =>
      simp only [Option.isSome_some, ite_true]
      have hH : ctHeight T ≤ L := by have := hq.1; unfold callTreeHeight1Q at this; rw [hg] at this; exact this
      have hS : ctStrahler T ≤ s := by have := hq.2; unfold strahler1Q at this; rw [hg] at this; exact this
      have h1 := ctLeaves_le_binomSum T
      have h2 : binomSum (ctHeight T) (ctStrahler T) ≤ binomSum L s :=
        Nat.le_trans (binomSum_mono_L hH (ctStrahler T)) (binomSum_mono_s L hS)
      have h3 : (1 + activeRootCountStrahler1Q v rest) * binomSum L s =
                binomSum L s + activeRootCountStrahler1Q v rest * binomSum L s := by
        rw [Nat.add_mul, Nat.one_mul]
      have h4 : (rest.length + 1) * binomSum L s = rest.length * binomSum L s + binomSum L s :=
        Nat.succ_mul _ _
      have h5 : (rest.length + 1) * binomSum L s ≤ (rest.length + 1) * (L + 1) ^ s :=
        Nat.mul_le_mul_left _ (binomSum_le_pow L s)
      exact ⟨by omega, by omega, by omega, h5⟩

/-- **HEADLINE THEOREM 2 (`theorem_strahler1Q_bound_implies_poly_width` — 100% Choice-Free)**:
    For ANY well-formed `S`-gate `CompDAG` (`S = dag.length`), ANY `Q` valid queries `qs`
    (`Q = qs.length`), and ANY Horton–Strahler order ceiling `s : Nat`:
    If every root query `qLog ∈ res.perQueryLogs` has per-gate Strahler order `strahler1Q v qLog ≤ s`
    (which holds automatically whenever the whole-query call tree has `ctStrahler ≤ s`!), THEN:
    1. Exact soundness `OutputsSound dag qs res.outputs` & unconditional height bound `≤ S`;
    2. Full 6-tier monotone depth hierarchy:
       `strahler1Q ≤ callTreeHeight1Q ≤ activeCrossDepth1Q ≤ activeCrossDepth ≤ splitDepth ≤ staticDiamondDepth`;
    3. Exact per-gate miss-leaf conservation & polynomial width bounds (`∀ v < S`):
       `(cache v).length = sum1QGateLeaves ≤ activeRootCountStrahler1Q · binomSum S s ≤ Q · binomSum S s ≤ Q · (S + 1) ^ s`;
    4. Global width & total misses:
       **`W_online ≤ Q · binomSum S s ≤ Q · (S + 1) ^ s`**,
       **`totalMisses ≤ S · Q · binomSum S s ≤ S · Q · (S + 1) ^ s`**;
    5. Explicit sharp `s = 0, 1, 2` closed forms:
       - `s = 0 → W_online ≤ Q`
       - `s ≤ 1 → W_online ≤ Q * (S + 1)`
       - **`s ≤ 2 → W_online ≤ Q * (S * (S + 1) / 2 + 1) ∧ Q * (S * (S + 1) / 2 + 1) ≤ Q * (S + 1) ^ 2`**! -/
theorem theorem_strahler1Q_bound_implies_poly_width
    (dag : List DAGGate) (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs) (s : Nat)
    (hStrahler : ∀ v : Nat, v < dag.length →
      ∀ qLog ∈ (runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).perQueryLogs,
        strahler1Q v qLog ≤ s) :
    let res := runDAGQueriesStrahlerLog dag C0 emptyCrossState qs
    let S := dag.length
    let Q := qs.length
    let W_online := maxWidth res.state.cache S
    OutputsSound dag qs res.outputs ∧
    (∀ qLog ∈ res.perQueryLogs,
      qLog.root < S ∧ queryHeight1Q qLog ≤ S ∧
      ∀ v, v < S →
        strahler1Q v qLog ≤ callTreeHeight1Q v qLog ∧
        callTreeHeight1Q v qLog ≤ activeCrossDepth1Q dag qLog v ∧
        activeCrossDepth1Q dag qLog v ≤ activeCrossDepth dag res.state.activeCrossEdge v qLog.root ∧
        activeCrossDepth dag res.state.activeCrossEdge v qLog.root ≤ splitDepth dag res.state.actEdge v qLog.root ∧
        splitDepth dag res.state.actEdge v qLog.root ≤ staticDiamondDepth dag v qLog.root) ∧
    (∀ v, v < S →
      (res.state.cache v).length = sum1QGateLeaves v res.perQueryLogs ∧
      (res.state.cache v).length ≤ activeRootCountStrahler1Q v res.perQueryLogs * binomSum S s ∧
      (res.state.cache v).length ≤ Q * binomSum S s ∧
      (res.state.cache v).length ≤ Q * (S + 1) ^ s) ∧
    W_online ≤ Q * binomSum S s ∧
    W_online ≤ Q * (S + 1) ^ s ∧
    res.totalMisses ≤ S * (Q * binomSum S s) ∧
    res.totalMisses ≤ S * (Q * (S + 1) ^ s) ∧
    (s = 0 → W_online ≤ Q) ∧
    (s ≤ 1 → W_online ≤ Q * (S + 1)) ∧
    (s ≤ 2 → W_online ≤ Q * (S * (S + 1) / 2 + 1) ∧ Q * (S * (S + 1) / 2 + 1) ≤ Q * (S + 1) ^ 2) := by
  dsimp only
  let res := runDAGQueriesStrahlerLog dag C0 emptyCrossState qs
  let S := dag.length
  let Q := qs.length
  let W_online := maxWidth res.state.cache S
  have heq := runDAGQueriesStrahlerLog_eq_runDAGQueries dag C0 qs emptyCrossState
  have hsp := runDAGQueries_spec hwf C0 qs emptyCache hq (cacheSound_empty dag) cacheNoDup_empty
  have hlenQ : res.perQueryLogs.length = Q := runDAGQueriesStrahlerLog_perQueryLogs_length dag C0 qs emptyCrossState
  have hinv := runDAGQueriesStrahlerLog_query_invariants hwf C0 qs emptyCrossState hq (crossEdgeHierarchy_empty dag)
  have hper : ∀ v, v < S →
      (res.state.cache v).length = sum1QGateLeaves v res.perQueryLogs ∧
      (res.state.cache v).length ≤ activeRootCountStrahler1Q v res.perQueryLogs * binomSum S s ∧
      (res.state.cache v).length ≤ Q * binomSum S s ∧
      (res.state.cache v).length ≤ Q * (S + 1) ^ s := by
    intro v hv
    have hcons := runDAGQueriesStrahlerLog_width_delta_eq_sum1QGateLeaves hwf C0 qs emptyCrossState v hv hq
      (cacheSound_empty dag) cacheNoDup_empty
    dsimp only [emptyCrossState, emptyCache] at hcons; rw [List.length_nil, Nat.sub_zero] at hcons
    have hbd := sum1QGateLeaves_le_binom_bounds v S s res.perQueryLogs (fun qLog hmem => by
      have hi := hinv.2 qLog hmem
      have hh : callTreeHeight1Q v qLog ≤ S :=
        Nat.le_trans (callTreeHeight1Q_le_queryHeight1Q v qLog) (Nat.le_trans hi.2.1 (Nat.le_of_lt hi.1))
      exact ⟨hh, hStrahler v hv qLog hmem⟩)
    rw [hlenQ] at hbd
    exact ⟨hcons,
      hcons ▸ Nat.le_trans hbd.1 hbd.2.1,
      hcons ▸ Nat.le_trans hbd.1 (Nat.le_trans hbd.2.1 hbd.2.2.1),
      hcons ▸ Nat.le_trans hbd.1 (Nat.le_trans hbd.2.1 (Nat.le_trans hbd.2.2.1 hbd.2.2.2))⟩
  have hW_bin : W_online ≤ Q * binomSum S s :=
    maxWidth_le_of_all_le _ _ S (fun v hv => (hper v hv).2.2.1)
  have hW_pow : W_online ≤ Q * (S + 1) ^ s :=
    Nat.le_trans hW_bin (Nat.mul_le_mul_left Q (binomSum_le_pow S s))
  have hmiss_eq : res.totalMisses = sumWidths res.state.cache S := by
    have hm := hsp.2.2.2.2.1
    dsimp only [res, emptyCrossState] at heq ⊢
    rw [← heq.2.2.1, ← heq.2.1, sumWidths_empty, Nat.add_zero] at hm
    exact hm
  have hmiss_bin : res.totalMisses ≤ S * (Q * binomSum S s) := by
    rw [hmiss_eq]
    exact Nat.le_trans (sumWidths_le_mul_maxWidth _ S) (Nat.mul_le_mul_left S hW_bin)
  have hmiss_pow : res.totalMisses ≤ S * (Q * (S + 1) ^ s) :=
    Nat.le_trans hmiss_bin (Nat.mul_le_mul_left S (Nat.mul_le_mul_left Q (binomSum_le_pow S s)))
  refine ⟨by rw [heq.1]; exact hsp.1, ?_, hper, hW_bin, hW_pow, hmiss_bin, hmiss_pow, ?_, ?_, ?_⟩
  · intro qLog hmem
    have hi := hinv.2 qLog hmem
    exact ⟨hi.1, Nat.le_trans hi.2.1 (Nat.le_of_lt hi.1), hi.2.2⟩
  · intro hs0
    rw [hs0, binomSum_zero_right, Nat.mul_one] at hW_bin; exact hW_bin
  · intro hs1
    have hm := Nat.mul_le_mul_left Q (binomSum_mono_s S hs1)
    rw [binomSum_one_right] at hm; exact Nat.le_trans hW_bin hm
  · intro hs2
    have hm := Nat.mul_le_mul_left Q (binomSum_mono_s S hs2)
    rw [binomSum_two_right] at hm
    exact ⟨Nat.le_trans hW_bin hm, Nat.mul_le_mul_left Q (binomSum_two_le_sq S)⟩

/-- Direct whole-query call-tree corollary: if EVERY root query produces a binary `CallTree`
    of height `≤ L` and Horton–Strahler order `≤ s`, then `W_online ≤ Q · binomSum L s ≤ Q · (L + 1)^s`
    and `totalMisses ≤ S · Q · (L + 1)^s`! -/
theorem theorem_wholeQuery_strahler_bound_implies_poly_width
    (dag : List DAGGate) (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs) (L s : Nat)
    (hQTree : ∀ qLog ∈ (runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).perQueryLogs,
      queryHeight1Q qLog ≤ L ∧ queryStrahler1Q qLog ≤ s) :
    let res := runDAGQueriesStrahlerLog dag C0 emptyCrossState qs
    let W_online := maxWidth res.state.cache dag.length
    W_online ≤ qs.length * binomSum L s ∧
    W_online ≤ qs.length * (L + 1) ^ s ∧
    res.totalMisses ≤ dag.length * (qs.length * (L + 1) ^ s) := by
  dsimp only
  let res := runDAGQueriesStrahlerLog dag C0 emptyCrossState qs
  have heq := runDAGQueriesStrahlerLog_eq_runDAGQueries dag C0 qs emptyCrossState
  have hsp := runDAGQueries_spec hwf C0 qs emptyCache hq (cacheSound_empty dag) cacheNoDup_empty
  have hlenQ : res.perQueryLogs.length = qs.length := runDAGQueriesStrahlerLog_perQueryLogs_length dag C0 qs emptyCrossState
  have hW_bin : maxWidth res.state.cache dag.length ≤ qs.length * binomSum L s := by
    apply maxWidth_le_of_all_le; intro v hv
    have hcons := runDAGQueriesStrahlerLog_width_delta_eq_sum1QGateLeaves hwf C0 qs emptyCrossState v hv hq
      (cacheSound_empty dag) cacheNoDup_empty
    dsimp only [emptyCrossState, emptyCache] at hcons; rw [List.length_nil, Nat.sub_zero] at hcons
    have hbd := sum1QGateLeaves_le_binom_bounds v L s res.perQueryLogs (fun qLog hmem =>
      ⟨Nat.le_trans (callTreeHeight1Q_le_queryHeight1Q v qLog) (hQTree qLog hmem).1,
       Nat.le_trans (strahler1Q_le_queryStrahler1Q v qLog) (hQTree qLog hmem).2⟩)
    rw [hlenQ] at hbd
    exact hcons ▸ Nat.le_trans hbd.1 (Nat.le_trans hbd.2.1 hbd.2.2.1)
  have hW_pow : maxWidth res.state.cache dag.length ≤ qs.length * (L + 1) ^ s :=
    Nat.le_trans hW_bin (Nat.mul_le_mul_left _ (binomSum_le_pow L s))
  have hmiss_eq : res.totalMisses = sumWidths res.state.cache dag.length := by
    have hm := hsp.2.2.2.2.1
    dsimp only [res, emptyCrossState] at heq ⊢
    rw [← heq.2.2.1, ← heq.2.1, sumWidths_empty, Nat.add_zero] at hm; exact hm
  exact ⟨hW_bin, hW_pow, by
    rw [hmiss_eq]
    exact Nat.le_trans (sumWidths_le_mul_maxWidth _ dag.length) (Nat.mul_le_mul_left _ hW_pow)⟩

-- =============================================================================
-- SECTION 3: EXPONENTIAL SEPARATION VS `66B`'s `2^{D_1Q}` (`linearCombDAG k`)
--            & TIGHT EXPONENTIAL CONTRAST (`cascadingSplitDAG k`)
-- =============================================================================

/-- `O(k)`-gate linear-comb `CompDAG` (`2 * k + 4` gates):
    - `0`: `.id`; `1 .. k + 2`: `.lift (i - 1)` (`stair` of `k + 2` disjoint unit intervals);
    - `k + 3`: `step = .nbBridge (k + 2)` (unary step subtracting `1` on `(r+1, r+2]`);
    - `k + 3 + j` (`1 ≤ j ≤ k`): `comb_j = .cat (comb_{j-1}) step` (linear comb spine!).
    On single query `(2 * k + 3, k + 5/2)`, `D_1Q = k` (`66B`'s `2^{D_1Q} = 2^k` — exponential!),
    YET `ctStrahler = 1`, `strahler1Q = 1`, `W_online = k + 1` (linear, zero-slack!). -/
def linearCombStep (k : Nat) : Nat := k + 3
def linearCombNode (k j : Nat) : Nat := k + 3 + j
def linearCombRoot (k : Nat) : Nat := 2 * k + 3

def linearCombGate (k i : Nat) : DAGGate :=
  if i = 0 then .id
  else if i ≤ k + 2 then .lift (i - 1)
  else if i = k + 3 then .nbBridge (k + 2)
  else .cat (i - 1) (k + 3)

def linearCombDAG (k : Nat) : List DAGGate :=
  buildList (linearCombGate k) (2 * k + 4)

theorem linearCombDAG_length (k : Nat) : (linearCombDAG k).length = 2 * k + 4 :=
  buildList_length (linearCombGate k) (2 * k + 4)

theorem linearCombDAG_getD (k i : Nat) (hi : i < 2 * k + 4) :
    (linearCombDAG k).getD i .id = linearCombGate k i :=
  buildList_getD (linearCombGate k) .id (2 * k + 4) i hi

theorem linearCombDAG_wf (k : Nat) : DAGWF (linearCombDAG k) := by
  intro i hi
  rw [linearCombDAG_length] at hi
  rw [linearCombDAG_getD k i hi]
  unfold linearCombGate
  by_cases h0 : i = 0
  · simp [h0]
  · simp only [h0, ite_false]
    by_cases h1 : i ≤ k + 2
    · simp only [h1, ite_true]; omega
    · simp only [h1, ite_false]
      by_cases h2 : i = k + 3
      · simp only [h2, ite_true]; omega
      · simp only [h2, ite_false]; exact ⟨by omega, by omega⟩

/-- Half-integer probe point `lcPt r = r + 1/2`. -/
def lcPt (r : Nat) : Dyad := ⟨2 * (r : Int) + 1, 1⟩

theorem lcPt_pos (r : Nat) : Dyad.Lt Dyad.zero (lcPt r) := by
  unfold Dyad.Lt Dyad.zero lcPt; dsimp only; omega

theorem lcPt_zero_leb_one : Dyad.leb (lcPt 0) Dyad.one = true := by decide

theorem lcPt_succ_leb_one (r : Nat) : Dyad.leb (lcPt (r + 1)) Dyad.one = false :=
  Dyad.leb_false_iff.mpr (by unfold Dyad.Lt Dyad.one lcPt; dsimp only; omega)

theorem subOne_lcPt_succ (r : Nat) : Dyad.subOne (lcPt (r + 1)) = lcPt r := by
  unfold Dyad.subOne lcPt; dsimp only; congr 1; omega

theorem pieceGenX_lcPt_ge2 {r : Nat} (hr : 1 ≤ r) :
    MergedBitPiece.pieceGenX (lcPt (r + 1)) = MergedBitPiece.pieceGenXHigh := by
  unfold MergedBitPiece.pieceGenX
  have hgt : Dyad.leb (lcPt (r + 1)) Dyad.two = false :=
    Dyad.leb_false_iff.mpr (by unfold Dyad.Lt Dyad.two lcPt; dsimp only; omega)
  rw [hgt]; rfl

theorem pieceGenXHigh_apply_lcPt (r : Nat) :
    MergedBitPiece.pieceGenXHigh.apply (lcPt (r + 1)) = lcPt r := by
  change Dyad.mk ((2 * ((r + 1 : Nat) : Int) + 1) + -1 * (2 ^ 1 : Int)) 1 = ⟨2 * (r : Int) + 1, 1⟩
  congr 1; omega

/-- Unit-interval identity piece `(r, r + 1]` synthesized at depth `r` of the lift staircase. -/
def unitIdPiece (r : Nat) : MergedBitPiece :=
  ⟨Dyad.ofNat r, some (Dyad.ofNat (r + 1)), 0, Dyad.zero⟩

theorem unitIdPiece_zero : unitIdPiece 0 = MergedBitPiece.pieceLiftLow := rfl

theorem liftPiece_unitIdPiece (r : Nat) :
    MergedBitPiece.liftPiece (unitIdPiece r) = unitIdPiece (r + 1) := by
  unfold MergedBitPiece.liftPiece unitIdPiece Dyad.maxD Dyad.addOne Dyad.ofNat Dyad.one Dyad.zero
    Dyad.addAlign Dyad.subAlign Dyad.scale2Align
  dsimp only
  have hle : Dyad.leb ⟨1, 0⟩ ⟨(r : Int) + (2 ^ 0 : Int), 0⟩ = true :=
    Dyad.leb_true_iff.mpr (by unfold Dyad.Le; dsimp only; omega)
  rw [hle]; simp only [ite_true]; rfl

theorem unitIdPiece_apply_lcPt (r : Nat) : (unitIdPiece r).apply (lcPt r) = lcPt r := rfl

theorem unitIdPiece_not_inDom_of_lt {r m : Nat} (h : m < r) : ¬ (unitIdPiece r).InDom (lcPt m) := by
  intro ⟨hlo, _⟩; unfold Dyad.Lt unitIdPiece Dyad.ofNat lcPt at hlo; dsimp only at hlo; omega

def stepPiece (r : Nat) : MergedBitPiece :=
  MergedBitPiece.comp MergedBitPiece.pieceGenXHigh (unitIdPiece r)

theorem stepPiece_apply_lcPt (r : Nat) : (stepPiece r).apply (lcPt (r + 1)) = lcPt r := by
  change Dyad.mk ((2 * ((r + 1 : Nat) : Int) + 1) + -1 * (2 ^ 1 : Int)) 1 = ⟨2 * (r : Int) + 1, 1⟩
  congr 1; omega

theorem stepPiece_not_inDom_of_lt {r m : Nat} (h : m < r) : ¬ (stepPiece r).InDom (lcPt (m + 1)) := by
  intro hd
  have h2 := ((MergedBitPiece.comp_inDom_iff _ _ _).mp hd).2
  rw [pieceGenXHigh_apply_lcPt] at h2
  exact unitIdPiece_not_inDom_of_lt h h2

/-- Cache isolation invariant on `linearCombDAG k`: all cached pieces at `step` and `stair i`
    cover strictly higher intervals than threshold `r`, guaranteeing every comb step misses! -/
def LinearCombUnseen (k : Nat) (c : DAGCache) (r : Nat) : Prop :=
  (∀ pc ∈ c (linearCombStep k), ∀ m, 1 ≤ m → m ≤ r → ¬ pc.InDom (lcPt (m + 1))) ∧
  (∀ i, 1 ≤ i → i ≤ k + 2 → ∀ pc ∈ c i, ∀ m, m + (k + 2 - i) ≤ r → ¬ pc.InDom (lcPt m))

theorem linearCombUnseen_empty (k r : Nat) : LinearCombUnseen k emptyCache r :=
  ⟨(fun _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩

theorem evalGateStrahlerLog_lcStair (k C0 : Nat) :
    ∀ (m i fuel r : Nat) (st : CrossQueryState),
      1 ≤ i → i ≤ k + 2 → m < i → 1 ≤ r → m + (k + 2 - i) = r → i < fuel →
      LinearCombUnseen k st.cache r →
      let res := evalGateStrahlerLog (linearCombDAG k) C0 fuel st i (lcPt m)
      res.piece = unitIdPiece m ∧
      res.out = lcPt m ∧
      (∃ lt, res.tree = some lt ∧ toActiveCallTree lt = .leaf ∧
             projectGateCallTree (linearCombStep k) lt = none) ∧
      LinearCombUnseen k res.state.cache (r - 1) := by
  intro m
  induction m with
  | zero =>
    intro i fuel r st hi1 hi2 _ hr1 hmeq hf hun
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f =>
      have hfind : findCoveringPiece (st.cache i) (lcPt 0) = none :=
        findCoveringPiece_none_iff.mpr (fun pc hmem => hun.2 i hi1 hi2 pc hmem 0 (by omega))
      have hgate : (linearCombDAG k).getD i .id = .lift (i - 1) := by
        rw [linearCombDAG_getD k i (by omega)]; unfold linearCombGate
        have h0 : i ≠ 0 := by omega
        simp only [h0, hi2, ite_false, ite_true]
      unfold evalGateStrahlerLog; rw [hfind]; dsimp only
      rw [hgate, lcPt_zero_leb_one]; simp only [ite_true]
      refine ⟨unitIdPiece_zero.symm, unitIdPiece_apply_lcPt 0, ⟨.leaf i, rfl, rfl, ?_⟩, ?_, ?_⟩
      · unfold projectGateCallTree linearCombStep
        have hne : i ≠ k + 3 := by omega
        simp [hne]
      · intro pc hmem m' hm1 hm2
        dsimp only [insertCacheCross] at hmem; unfold insertAt at hmem
        have hne : linearCombStep k ≠ i := by unfold linearCombStep; omega
        simp only [hne, ite_false] at hmem
        exact hun.1 pc hmem m' hm1 (by omega)
      · intro j hj1 hj2 pc hmem m' hle
        dsimp only [insertCacheCross] at hmem; unfold insertAt at hmem
        by_cases hji : j = i
        · subst hji; simp only [ite_true, List.mem_cons] at hmem
          cases hmem with
          | inl heq => subst heq; exact False.elim (by omega)
          | inr htail => exact hun.2 j hj1 hj2 pc htail m' (by omega)
        · simp only [hji, ite_false] at hmem
          exact hun.2 j hj1 hj2 pc hmem m' (by omega)
  | succ m0 ih =>
    intro i fuel r st hi1 hi2 hmi hr1 hmeq hf hun
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f =>
      have hfind : findCoveringPiece (st.cache i) (lcPt (m0 + 1)) = none :=
        findCoveringPiece_none_iff.mpr (fun pc hmem => hun.2 i hi1 hi2 pc hmem (m0 + 1) (by omega))
      have hgate : (linearCombDAG k).getD i .id = .lift (i - 1) := by
        rw [linearCombDAG_getD k i (by omega)]; unfold linearCombGate
        have h0 : i ≠ 0 := by omega
        simp only [h0, hi2, ite_false, ite_true]
      unfold evalGateStrahlerLog; rw [hfind]; dsimp only
      rw [hgate, lcPt_succ_leb_one m0]; simp only [Bool.false_eq_true, ite_false]
      rw [subOne_lcPt_succ m0]
      have hih := ih (i - 1) f r (recordCallEdges (linearCombDAG k) st i false (i - 1) (lcPt m0))
        (by omega) (by omega) (by omega) hr1 (by omega) (by omega) hun
      generalize hr1eq : evalGateStrahlerLog (linearCombDAG k) C0 f
        (recordCallEdges (linearCombDAG k) st i false (i - 1) (lcPt m0)) (i - 1) (lcPt m0) = r1 at hih ⊢
      rcases hih with ⟨hp1, _, ⟨lt1, htr1, hact1, hproj1⟩, hun1⟩
      rw [hp1, liftPiece_unitIdPiece m0, htr1]
      refine ⟨rfl, unitIdPiece_apply_lcPt (m0 + 1), ⟨.unary i lt1, rfl, hact1, ?_⟩, ?_, ?_⟩
      · unfold projectGateCallTree linearCombStep
        have hne : i ≠ k + 3 := by omega
        simp [hne]; exact hproj1
      · intro pc hmem m' hm1 hm2
        dsimp only [insertCacheCross] at hmem; unfold insertAt at hmem
        have hne : linearCombStep k ≠ i := by unfold linearCombStep; omega
        simp only [hne, ite_false] at hmem
        exact hun1.1 pc hmem m' hm1 hm2
      · intro j hj1 hj2 pc hmem m' hle
        dsimp only [insertCacheCross] at hmem; unfold insertAt at hmem
        by_cases hji : j = i
        · subst hji; simp only [ite_true, List.mem_cons] at hmem
          cases hmem with
          | inl heq => subst heq; exact unitIdPiece_not_inDom_of_lt (by omega)
          | inr htail => exact hun1.2 j hj1 hj2 pc htail m' hle
        · simp only [hji, ite_false] at hmem
          exact hun1.2 j hj1 hj2 pc hmem m' hle

theorem evalGateStrahlerLog_lcStep (k C0 fuel r : Nat) (st : CrossQueryState)
    (hr1 : 1 ≤ r) (hr2 : r ≤ k + 1) (hf : linearCombStep k < fuel)
    (hun : LinearCombUnseen k st.cache r) :
    let res := evalGateStrahlerLog (linearCombDAG k) C0 fuel st (linearCombStep k) (lcPt (r + 1))
    res.piece = stepPiece r ∧
    res.out = lcPt r ∧
    (∃ lt, res.tree = some lt ∧ toActiveCallTree lt = .leaf ∧
           projectGateCallTree (linearCombStep k) lt = some .leaf) ∧
    LinearCombUnseen k res.state.cache (r - 1) := by
  cases fuel with
  | zero => exact False.elim (by omega)
  | succ f =>
    have hfind : findCoveringPiece (st.cache (linearCombStep k)) (lcPt (r + 1)) = none :=
      findCoveringPiece_none_iff.mpr (fun pc hmem => hun.1 pc hmem r hr1 (Nat.le_refl r))
    have hgate : (linearCombDAG k).getD (linearCombStep k) .id = .nbBridge (k + 2) := by
      rw [linearCombDAG_getD k (linearCombStep k) (by unfold linearCombStep; omega)]
      unfold linearCombGate linearCombStep
      have h0 : k + 3 ≠ 0 := by omega
      have h1 : ¬ (k + 3 ≤ k + 2) := by omega
      simp only [h0, h1, ite_false, ite_true]
    unfold evalGateStrahlerLog; rw [hfind]; dsimp only
    rw [hgate, pieceGenX_lcPt_ge2 hr1, pieceGenXHigh_apply_lcPt r]; dsimp only
    have hst := evalGateStrahlerLog_lcStair k C0 r (k + 2) f r
      (recordCallEdges (linearCombDAG k) st (linearCombStep k) false (k + 2) (lcPt r))
      (by omega) (Nat.le_refl _) (by omega) hr1 (by omega) (by unfold linearCombStep at hf; omega) hun
    generalize hr1eq : evalGateStrahlerLog (linearCombDAG k) C0 f
      (recordCallEdges (linearCombDAG k) st (linearCombStep k) false (k + 2) (lcPt r)) (k + 2) (lcPt r) = r1 at hst ⊢
    rcases hst with ⟨hp1, _, ⟨lt1, htr1, hact1, _⟩, hun1⟩
    rw [hp1, htr1]
    refine ⟨rfl, stepPiece_apply_lcPt r, ⟨.unary (linearCombStep k) lt1, rfl, hact1, by simp [projectGateCallTree]⟩, ?_, ?_⟩
    · intro pc hmem m' hm1 hm2
      dsimp only [insertCacheCross] at hmem; unfold insertAt at hmem
      simp only [ite_true, List.mem_cons] at hmem
      cases hmem with
      | inl heq => subst heq; exact stepPiece_not_inDom_of_lt (by omega)
      | inr htail => exact hun1.1 pc htail m' hm1 hm2
    · intro j hj1 hj2 pc hmem m' hle
      dsimp only [insertCacheCross] at hmem; unfold insertAt at hmem
      have hne : j ≠ linearCombStep k := by unfold linearCombStep; omega
      simp only [hne, ite_false] at hmem
      exact hun1.2 j hj1 hj2 pc hmem m' hle

theorem evalGateStrahlerLog_lcComb (k C0 : Nat) :
    ∀ (j fuel : Nat) (st : CrossQueryState),
      j ≤ k → linearCombNode k j < fuel →
      LinearCombUnseen k st.cache (k + 1) →
      (∀ m, 1 ≤ m → m ≤ k → st.cache (linearCombNode k m) = []) →
      let res := evalGateStrahlerLog (linearCombDAG k) C0 fuel st (linearCombNode k j) (lcPt (k + 2))
      res.piece.slope = 0 ∧
      res.piece.offset = ⟨-((j + 1 : Nat) : Int), 0⟩ ∧
      res.out = lcPt (k + 1 - j) ∧
      (∃ lt, res.tree = some lt ∧ toActiveCallTree lt = combCallTree j ∧
             projectGateCallTree (linearCombStep k) lt = some (combCallTree j)) ∧
      LinearCombUnseen k res.state.cache (k - j) ∧
      (∀ j', 1 ≤ j' → j' ≤ j →
        res.state.activeCrossEdge (linearCombNode k j') false (linearCombNode k (j' - 1)) = true ∧
        res.state.activeCrossEdge (linearCombNode k j') true (linearCombStep k) = true) := by
  intro j
  induction j with
  | zero =>
    intro fuel st _ hf hun _
    have hstep := evalGateStrahlerLog_lcStep k C0 fuel (k + 1) st (by omega) (Nat.le_refl _)
      (by unfold linearCombNode at hf; unfold linearCombStep; omega) hun
    rcases hstep with ⟨hp, ho, ⟨lt, htr, hact, hproj⟩, hun1⟩
    have hn0 : linearCombNode k 0 = linearCombStep k := by unfold linearCombNode linearCombStep; omega
    dsimp only; rw [hn0]
    refine ⟨by rw [hp]; rfl, by rw [hp]; rfl, by rw [ho]; rfl, ⟨lt, htr, hact, hproj⟩, ?_, fun _ h1 h2 => False.elim (by omega)⟩
    have hsub : k + 1 - 1 = k - 0 := by omega
    rw [← hsub]; exact hun1
  | succ j' ih =>
    intro fuel st hjk hf hun hcombEmpty
    cases fuel with
    | zero => exact False.elim (by omega)
    | succ f =>
      have hfind : findCoveringPiece (st.cache (linearCombNode k (j' + 1))) (lcPt (k + 2)) = none := by
        rw [hcombEmpty (j' + 1) (by omega) hjk]; rfl
      have hgate : (linearCombDAG k).getD (linearCombNode k (j' + 1)) .id =
          .cat (linearCombNode k j') (linearCombStep k) := by
        rw [linearCombDAG_getD k (linearCombNode k (j' + 1)) (by unfold linearCombNode; omega)]
        unfold linearCombGate linearCombNode linearCombStep
        have h0 : k + 3 + (j' + 1) ≠ 0 := by omega
        have h1 : ¬ (k + 3 + (j' + 1) ≤ k + 2) := by omega
        have h2 : k + 3 + (j' + 1) ≠ k + 3 := by omega
        simp only [h0, h1, h2, ite_false]
        rw [show k + 3 + (j' + 1) - 1 = k + 3 + j' by omega]
      have hmiss_l : findCoveringPiece (st.cache (linearCombNode k j')) (lcPt (k + 2)) = none := by
        cases j' with
        | zero => exact findCoveringPiece_none_iff.mpr (fun pc hmem => hun.1 pc hmem (k + 1) (by omega) (Nat.le_refl _))
        | succ m => rw [hcombEmpty (m + 1) (by omega) (by omega)]; rfl
      unfold evalGateStrahlerLog; rw [hfind]; dsimp only
      rw [hgate]; dsimp only
      let st1 := recordCallEdges (linearCombDAG k) st (linearCombNode k (j' + 1)) false (linearCombNode k j') (lcPt (k + 2))
      have he1_set : st1.activeCrossEdge (linearCombNode k (j' + 1)) false (linearCombNode k j') = true := by
        unfold st1 recordCallEdges; dsimp only; rw [hmiss_l]; dsimp only [Option.isNone]; exact setBranchEdge_self _ _ _ _
      have hih := ih f st1 (by omega) (by unfold linearCombNode at hf ⊢; omega) hun hcombEmpty
      generalize hr1eq : evalGateStrahlerLog (linearCombDAG k) C0 f st1 (linearCombNode k j') (lcPt (k + 2)) = r1 at hih ⊢
      rcases hih with ⟨hsl1, hoff1, ho1, ⟨lt1, htr1, hact1, hproj1⟩, hun1, hedges1⟩
      have he1_r1 : r1.state.activeCrossEdge (linearCombNode k (j' + 1)) false (linearCombNode k j') = true := by
        rw [← hr1eq]; exact (evalGateStrahlerLog_edgesMono (linearCombDAG k) C0 f st1 _ _).2 _ _ _ he1_set
      have hkj : k + 1 - j' = (k - j') + 1 := by omega
      have hmiss_r : findCoveringPiece (r1.state.cache (linearCombStep k)) r1.out = none := by
        rw [ho1, hkj]
        exact findCoveringPiece_none_iff.mpr (fun pc hmem => hun1.1 pc hmem (k - j') (by omega) (Nat.le_refl _))
      let st2 := recordCallEdges (linearCombDAG k) r1.state (linearCombNode k (j' + 1)) true (linearCombStep k) r1.out
      have he2_set : st2.activeCrossEdge (linearCombNode k (j' + 1)) true (linearCombStep k) = true := by
        unfold st2 recordCallEdges; dsimp only; rw [hmiss_r]; dsimp only [Option.isNone]; exact setBranchEdge_self _ _ _ _
      have hst2 := evalGateStrahlerLog_lcStep k C0 f (k - j') st2 (by omega) (by omega)
        (by unfold linearCombNode at hf; unfold linearCombStep; omega) hun1
      rw [← hkj, ← ho1] at hst2
      generalize hr2eq : evalGateStrahlerLog (linearCombDAG k) C0 f st2 (linearCombStep k) r1.out = r2 at hst2 ⊢
      rcases hst2 with ⟨hp2, _, ⟨lt2, htr2, hact2, hproj2⟩, hun2⟩
      have hm12 : BranchEdgeMono r1.state.activeCrossEdge r2.state.activeCrossEdge := by
        rw [← hr2eq]
        exact branchEdgeMono_trans (crossEdgesMono_recordCallEdges (linearCombDAG k) r1.state _ _ _ _).2
          (evalGateStrahlerLog_edgesMono (linearCombDAG k) C0 f st2 _ _).2
      have hcomp_sl : (MergedBitPiece.comp r1.piece r2.piece).slope = 0 := by
        unfold MergedBitPiece.comp; dsimp only; rw [hsl1, hp2]; rfl
      have hcomp_off : (MergedBitPiece.comp r1.piece r2.piece).offset = ⟨-((j' + 2 : Nat) : Int), 0⟩ := by
        unfold MergedBitPiece.comp; dsimp only; rw [hoff1, hp2]
        change Dyad.mk (-((j' + 1 : Nat) : Int) * (2 ^ 0 : Int) + -1) 0 = ⟨-((j' + 2 : Nat) : Int), 0⟩
        congr 1; omega
      have hcomp_out : (MergedBitPiece.comp r1.piece r2.piece).apply (lcPt (k + 2)) = lcPt (k + 1 - (j' + 1)) := by
        unfold MergedBitPiece.apply; rw [hcomp_sl, hcomp_off]
        change Dyad.mk ((2 * ((k + 2 : Nat) : Int) + 1) + (-((j' + 2 : Nat) : Int)) * (2 ^ 1 : Int)) 1 =
          ⟨2 * ((k + 1 - (j' + 1) : Nat) : Int) + 1, 1⟩
        congr 1; omega
      rw [htr1, htr2]
      refine ⟨hcomp_sl, hcomp_off, hcomp_out,
        ⟨.binary (linearCombNode k (j' + 1)) lt1 lt2, rfl, ?_, ?_⟩, ?_, ?_⟩
      · dsimp only [toActiveCallTree, combCallTree]; rw [hact1, hact2]
      · dsimp only [projectGateCallTree]
        have hne : linearCombNode k (j' + 1) ≠ linearCombStep k := by unfold linearCombNode linearCombStep; omega
        simp only [hne, ite_false]; rw [hproj1, hproj2]; rfl
      · have hsub : k - j' - 1 = k - (j' + 1) := by omega
        rw [← hsub]
        refine ⟨?_, ?_⟩
        · intro pc hmem m' hm1 hm2
          dsimp only [insertCacheCross] at hmem; unfold insertAt at hmem
          have hne : linearCombStep k ≠ linearCombNode k (j' + 1) := by unfold linearCombStep linearCombNode; omega
          simp only [hne, ite_false] at hmem
          exact hun2.1 pc hmem m' hm1 hm2
        · intro i hi1 hi2 pc hmem m' hle
          dsimp only [insertCacheCross] at hmem; unfold insertAt at hmem
          have hne : i ≠ linearCombNode k (j' + 1) := by unfold linearCombNode; omega
          simp only [hne, ite_false] at hmem
          exact hun2.2 i hi1 hi2 pc hmem m' hle
      · intro m hm1 hm2
        dsimp only [insertCacheCross]
        by_cases htop : m = j' + 1
        · subst htop
          have hpred : j' + 1 - 1 = j' := by omega
          rw [hpred]
          exact ⟨hm12 _ _ _ he1_r1, hr2eq ▸ (evalGateStrahlerLog_edgesMono (linearCombDAG k) C0 f st2 _ _).2 _ _ _ he2_set⟩
        · have hm_lt := hedges1 m hm1 (by omega)
          exact ⟨hm12 _ _ _ hm_lt.1, hm12 _ _ _ hm_lt.2⟩

theorem linearComb_activeCrossDepth_eq (k : Nat) (edge : BranchEdge)
    (he : ∀ j', 1 ≤ j' → j' ≤ k →
      edge (linearCombNode k j') false (linearCombNode k (j' - 1)) = true ∧
      edge (linearCombNode k j') true (linearCombStep k) = true) :
    ∀ j : Nat, j ≤ k →
      activeCrossPathsTo (linearCombDAG k) edge (linearCombStep k) (linearCombNode k j) = j + 1 ∧
      activeCrossDepth (linearCombDAG k) edge (linearCombStep k) (linearCombNode k j) = j := by
  intro j
  induction j with
  | zero =>
    intro _
    unfold activeCrossPathsTo activeCrossDepth branchPathsTo branchSplitDepth branchPathsToAux branchSplitDepthAux
    unfold linearCombNode linearCombStep; simp
  | succ j' ih =>
    intro hjk
    rcases ih (by omega) with ⟨ihp, ihd⟩
    have hwf := linearCombDAG_wf k
    have hlen := linearCombDAG_length k
    have hne : linearCombNode k (j' + 1) ≠ linearCombStep k := by unfold linearCombNode linearCombStep; omega
    have hnlt : ¬ (linearCombNode k (j' + 1) < linearCombStep k) := by unfold linearCombNode linearCombStep; omega
    have hgate : (linearCombDAG k).getD (linearCombNode k (j' + 1)) .id =
        .cat (linearCombNode k j') (linearCombStep k) := by
      rw [linearCombDAG_getD k (linearCombNode k (j' + 1)) (by unfold linearCombNode; omega)]
      unfold linearCombGate linearCombNode linearCombStep
      have h0 : k + 3 + (j' + 1) ≠ 0 := by omega
      have h1 : ¬ (k + 3 + (j' + 1) ≤ k + 2) := by omega
      have h2 : k + 3 + (j' + 1) ≠ k + 3 := by omega
      simp only [h0, h1, h2, ite_false]
      have hsub : k + 3 + (j' + 1) - 1 = k + 3 + j' := by omega
      rw [hsub]
    have hej := he (j' + 1) (by omega) hjk
    have hpred : j' + 1 - 1 = j' := by omega
    rw [hpred] at hej
    have hpu : branchPathsToAux (linearCombDAG k) edge (linearCombStep k) (linearCombNode k (j' + 1)) (linearCombNode k j') = j' + 1 := by
      rw [branchPathsTo_eq_of_lt_fuel hwf edge (by rw [hlen]; unfold linearCombNode; omega) (by unfold linearCombNode; omega)]
      exact ihp
    have hdu : branchSplitDepthAux (linearCombDAG k) edge (linearCombStep k) (linearCombNode k (j' + 1)) (linearCombNode k j') = j' := by
      rw [branchSplitDepth_eq_of_lt_fuel hwf edge (by rw [hlen]; unfold linearCombNode; omega) (by unfold linearCombNode; omega)]
      exact ihd
    have hpw : branchPathsToAux (linearCombDAG k) edge (linearCombStep k) (linearCombNode k (j' + 1)) (linearCombStep k) = 1 := by
      rw [branchPathsTo_eq_of_lt_fuel hwf edge (by rw [hlen]; unfold linearCombStep; omega) (by unfold linearCombNode linearCombStep; omega)]
      unfold branchPathsTo branchPathsToAux; simp
    have hdw : branchSplitDepthAux (linearCombDAG k) edge (linearCombStep k) (linearCombNode k (j' + 1)) (linearCombStep k) = 0 := by
      rw [branchSplitDepth_eq_of_lt_fuel hwf edge (by rw [hlen]; unfold linearCombStep; omega) (by unfold linearCombNode linearCombStep; omega)]
      unfold branchSplitDepth branchSplitDepthAux; simp
    constructor
    · unfold activeCrossPathsTo branchPathsTo branchPathsToAux
      simp only [hne, hnlt, ite_false, hgate, hej.1, hej.2, ite_true, hpu, hpw]
    · unfold activeCrossDepth branchSplitDepth branchSplitDepthAux
      simp only [hne, hnlt, ite_false, hgate, hej.1, hej.2, ite_true, hpu, hpw, hdu, hdw]
      have hp1 : j' + 1 > 0 := by omega
      have hp2 : (1 : Nat) > 0 := by decide
      have hmax : Nat.max j' 0 = j' := Nat.max_eq_left (Nat.zero_le j')
      simp only [hp1, hp2, decide_true, Bool.and_self, ite_true]
      rw [hmax]; omega

/-- **EXPONENTIAL SEPARATION THEOREM (`theorem_linearCombDAG_exponential_separation` — `∀ k ≥ 1`)**:
    On `linearCombDAG k` (`2 * k + 4` gates, single query `(2*k + 3, k + 5/2)`):
    - `66B`'s per-query active-crossing depth is **`D_1Q = activeCrossDepth1Q = k`** (ceiling **`2 ^ k`** — exponential!);
    - Call-tree height is **`callTreeHeight1Q = k`**;
    - YET Horton–Strahler order is **`strahler1Q = 1`** (and whole-query **`queryStrahler1Q = 1`**!),
    - Exact width is **`W_online = k + 1`** (`(cache (linearCombStep k)).length = k + 1` — ZERO-SLACK LINEAR vs `2^k`!!). -/
theorem theorem_linearCombDAG_exponential_separation (k C0 : Nat) (hk : 1 ≤ k) :
    let dag := linearCombDAG k
    let qs : List (Nat × Dyad) := [(linearCombRoot k, lcPt (k + 2))]
    let res := runDAGQueriesStrahlerLog dag C0 emptyCrossState qs
    DAGWF dag ∧
    dag.length = 2 * k + 4 ∧
    OutputsSound dag qs res.outputs ∧
    (∃ qLog ∈ res.perQueryLogs,
      activeCrossDepth1Q dag qLog (linearCombStep k) = k ∧
      callTreeHeight1Q (linearCombStep k) qLog = k ∧
      strahler1Q (linearCombStep k) qLog = 1 ∧
      queryStrahler1Q qLog = 1 ∧
      gateLeafCount1Q (linearCombStep k) qLog = k + 1) ∧
    (res.state.cache (linearCombStep k)).length = k + 1 ∧
    maxWidth res.state.cache dag.length = k + 1 := by
  dsimp only
  let dag := linearCombDAG k
  let qs : List (Nat × Dyad) := [(linearCombRoot k, lcPt (k + 2))]
  have hwf := linearCombDAG_wf k
  have hlen := linearCombDAG_length k
  have hroot : linearCombRoot k = linearCombNode k k := by unfold linearCombRoot linearCombNode; omega
  have hq : QueriesValid dag.length qs := ⟨by rw [hlen]; unfold linearCombRoot; omega, lcPt_pos (k + 2), trivial⟩
  have heq := runDAGQueriesStrahlerLog_eq_runDAGQueries dag C0 qs emptyCrossState
  have hsp := runDAGQueries_spec hwf C0 qs emptyCache hq (cacheSound_empty dag) cacheNoDup_empty
  have hcomb := evalGateStrahlerLog_lcComb k C0 k (linearCombRoot k + 1) emptyCrossState (Nat.le_refl k)
    (by rw [← hroot]; exact Nat.lt_succ_self _) (linearCombUnseen_empty k (k + 1)) (fun _ _ _ => rfl)
  rw [← hroot] at hcomb
  rcases hcomb with ⟨_, _, _, ⟨lt, htr, hact, hproj⟩, _, hedges⟩
  have hspec := combCallTree_spec k
  have hk0 : k ≠ 0 := by omega
  have hst1 : ctStrahler (combCallTree k) = 1 := by rw [hspec.2.1]; simp [hk0]
  have hd1q := (linearComb_activeCrossDepth_eq k
    (evalGateStrahlerLog dag C0 (linearCombRoot k + 1) emptyCrossState (linearCombRoot k) (lcPt (k + 2))).state.activeCrossEdge
    hedges k (Nat.le_refl k)).2
  rw [← hroot] at hd1q
  let r1 := evalGateStrahlerLog dag C0 (linearCombRoot k + 1) emptyCrossState (linearCombRoot k) (lcPt (k + 2))
  let qLog0 : StrahlerQueryTrace := ⟨linearCombRoot k, lcPt (k + 2), r1.tree, r1.state.actEdge, r1.state.activeCrossEdge⟩
  have hstep_w : ((runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).state.cache (linearCombStep k)).length = k + 1 := by
    have hcons := runDAGQueriesStrahlerLog_width_delta_eq_sum1QGateLeaves hwf C0 qs emptyCrossState (linearCombStep k)
      (by rw [hlen]; unfold linearCombStep; omega) hq (cacheSound_empty dag) cacheNoDup_empty
    dsimp only at hcons
    have hlen0 : (emptyCrossState.cache (linearCombStep k)).length = 0 := rfl
    rw [hlen0, Nat.sub_zero] at hcons
    change ((runDAGQueriesStrahlerLog (linearCombDAG k) C0 emptyCrossState qs).state.cache (linearCombStep k)).length = k + 1
    rw [hcons]; unfold runDAGQueriesStrahlerLog sum1QGateLeaves gateLeafCount1Q gateCallTree1Q; dsimp only [emptyCrossState]
    change (match match r1.tree with | none => none | some lt => projectGateCallTree (linearCombStep k) lt with
            | none => 0 | some T => ctLeaves T) + 0 = k + 1
    rw [htr]; dsimp only; rw [hproj]; dsimp only; rw [hspec.2.2]
  have hall_le : maxWidth (runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).state.cache dag.length ≤ k + 1 := by
    apply maxWidth_le_of_all_le; intro v hv
    have hcons := runDAGQueriesStrahlerLog_width_delta_eq_sum1QGateLeaves hwf C0 qs emptyCrossState v hv hq
      (cacheSound_empty dag) cacheNoDup_empty
    dsimp only at hcons
    have hlen0 : (emptyCrossState.cache v).length = 0 := rfl
    rw [hlen0, Nat.sub_zero] at hcons
    change ((runDAGQueriesStrahlerLog (linearCombDAG k) C0 emptyCrossState qs).state.cache v).length ≤ k + 1
    rw [hcons]; unfold runDAGQueriesStrahlerLog sum1QGateLeaves; dsimp only [emptyCrossState]
    have hle := gateLeafCount1Q_le_activeCallTree_leaves v qLog0
    have hact_q : ctLeaves (activeCallTree1Q qLog0) = k + 1 := by
      unfold activeCallTree1Q; dsimp only [qLog0]; rw [htr]; dsimp only; rw [hact, hspec.2.2]
    change gateLeafCount1Q v qLog0 + 0 ≤ k + 1; omega
  have hstep_le_max : ((runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).state.cache (linearCombStep k)).length ≤
      maxWidth (runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).state.cache dag.length :=
    width_le_maxWidth _ dag.length (linearCombStep k) (by rw [hlen]; unfold linearCombStep; omega)
  refine ⟨hwf, hlen, by rw [heq.1]; exact hsp.1, ⟨qLog0, List.Mem.head _, ?_, ?_, ?_, ?_, ?_⟩, hstep_w,
    Nat.le_antisymm hall_le (hstep_w ▸ hstep_le_max)⟩
  · exact hd1q
  · unfold callTreeHeight1Q gateCallTree1Q; dsimp only [qLog0]; rw [htr]; dsimp only; rw [hproj]; exact hspec.1
  · unfold strahler1Q gateCallTree1Q; dsimp only [qLog0]; rw [htr]; dsimp only; rw [hproj]; exact hst1
  · unfold queryStrahler1Q activeCallTree1Q; dsimp only [qLog0]; rw [htr]; dsimp only; rw [hact]; exact hst1
  · unfold gateLeafCount1Q gateCallTree1Q; dsimp only [qLog0]; rw [htr]; dsimp only; rw [hproj]; exact hspec.2.2

/-- **UNIVERSAL HIGH-STRAHLER LOWER-BOUND CONTRAST**:
    For ANY `DAGWF` `CompDAG`, ANY valid query batch `qs`, and ANY gate `v < S`:
    if ANY single query achieves `strahler1Q v qLog ≥ k` (`1 ≤ k`, or any active miss tree
    with `ctStrahler ≥ k`), then `(cache v).length ≥ 2 ^ k` and `W_online ≥ 2 ^ k`!
    (Matches `cascadingSplitDAG k`, where `strahler1Q = k`, `W = 2^k`!) -/
theorem theorem_strahler_high_order_implies_exp_width
    (dag : List DAGGate) (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs)
    (v k : Nat) (hv : v < dag.length) (hk1 : 1 ≤ k)
    (hHit : ∃ qLog ∈ (runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).perQueryLogs,
      k ≤ strahler1Q v qLog) :
    let res := runDAGQueriesStrahlerLog dag C0 emptyCrossState qs
    2 ^ k ≤ (res.state.cache v).length ∧ 2 ^ k ≤ maxWidth res.state.cache dag.length := by
  dsimp only
  have hcons := runDAGQueriesStrahlerLog_width_delta_eq_sum1QGateLeaves hwf C0 qs emptyCrossState v hv hq
    (cacheSound_empty dag) cacheNoDup_empty
  dsimp only at hcons
  have hlen0 : (emptyCrossState.cache v).length = 0 := rfl
  rw [hlen0, Nat.sub_zero] at hcons
  rcases hHit with ⟨qLog, hmem, hk⟩
  have hmem_le : ∀ qLogs : List StrahlerQueryTrace, qLog ∈ qLogs → gateLeafCount1Q v qLog ≤ sum1QGateLeaves v qLogs := by
    intro qLogs; induction qLogs with
    | nil => intro h; cases h
    | cons a rest ih =>
      intro h; unfold sum1QGateLeaves
      cases h with
      | head => exact Nat.le_add_right _ _
      | tail _ ht => exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)
  have hleaf_ge : 2 ^ k ≤ gateLeafCount1Q v qLog := by
    unfold strahler1Q at hk
    unfold gateLeafCount1Q
    cases hg : gateCallTree1Q v qLog with
    | none => rw [hg] at hk; dsimp only at hk; exact False.elim (by omega)
    | some T =>
      rw [hg] at hk; dsimp only at hk
      exact Nat.le_trans (nat_pow_mono_exp (by decide) hk) (two_pow_ctStrahler_le_ctLeaves T)
  have hgv : 2 ^ k ≤ ((runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).state.cache v).length := by
    rw [hcons]; exact Nat.le_trans hleaf_ge (hmem_le _ hmem)
  exact ⟨hgv, Nat.le_trans hgv (width_le_maxWidth _ dag.length v hv)⟩

/-- Sprint `64B`/`66B` `CascadingSplitDAG k` (`6 * k + 7` gates, `Q = 1` at `5/2` →
    `strahler1Q = k`, `W(Comb_k) = W(Step_k) = 2^k`) included for direct contrast! -/
def xPowGate : Nat → Nat | 0 => 0 | j + 1 => 6 + 2 * j
def XPowGate : Nat → Nat | 0 => 1 | j + 1 => 7 + 2 * j
def combGate (k : Nat) : Nat → Nat | 0 => 4 | j + 1 => 6 + 2 * k + 3 * j + 2
def stepGate (k : Nat) : Nat := 6 + 5 * k
def iterGate (k : Nat) : Nat → Nat | 0 => stepGate k | j + 1 => stepGate k + j + 1

def cascadingSplitGate (k i : Nat) : DAGGate :=
  if i = 0 then .genx
  else if i = 1 then .genX
  else if i = 2 then .lift 1
  else if i = 3 then .cat 0 2
  else if i = 4 then .lift 3
  else if i = 5 then .cat 0 0
  else if i < 6 + 2 * k then
    let d := i - 6; let j := d / 2
    if d % 2 = 0 then .cat (xPowGate j) (xPowGate j) else .cat (XPowGate j) (XPowGate j)
  else if i < 6 + 5 * k then
    let d := i - (6 + 2 * k); let j := d / 3; let r := d % 3
    if r = 0 then .cat (XPowGate (j + 1)) (combGate k j)
    else if r = 1 then .cat (6 + 2 * k + 3 * j) (xPowGate (j + 1))
    else .cat (combGate k j) (6 + 2 * k + 3 * j + 1)
  else if i = 6 + 5 * k then .cat (combGate k k) 5
  else let j := i - (6 + 5 * k + 1); .cat (iterGate k j) (iterGate k j)

def cascadingSplitDAG (k : Nat) : List DAGGate :=
  buildList (cascadingSplitGate k) (6 * k + 7)

def samePieceMergedDiamondDAG (k : Nat) : List DAGGate :=
  buildList (fun i => if i = 0 then .genX else .cat (i - 1) (i - 1)) (k + 1)

-- =============================================================================
-- SECTION 4: DIRECT PLUG-IN INTO `66C`'s DEGREE-`4`, CUBIC-POLYLOG, &
--            TRI-LINEAR CONJECTURE A MACHINE (`theorem_strahler1Q_const_implies_66c_detPolyRAM`)
-- =============================================================================

/-- Exact Sprint `66C` (`CubicAndTopDownLCPOnlineOpNet.lean`) uniform RAM cost envelopes:
    - Pure Degree `D = 4`: `onlineDeg4Bound66C C N = C · N^4` (`N = n + u + W + 1`)
    - Cubic Iterated-Log: `onlineCubicLogLog66C C_ll n u W = C_ll · M^3 · log^3 M · log log M`
    - Cubic Polylog: `onlineCubicPolylog66C C_pl n u W = C_pl · M^3 · log^4 M`
    - Tri-Linear Conjecture A Bridge (Iterated-Log & Polylog):
      `C_tri · (n + u + 1) · (W + 1) · log(W + 2) · (H + 1) · log^2 NA · log log NA` & `· log^3 NA`! -/
def deg4Exp66C : Nat := 4

def onlineDeg4Bound66C (C_grand n u W : Nat) : Nat :=
  C_grand * (n + u + W + 1) ^ deg4Exp66C

def onlineCubicLogLog66C (C_ll n u W : Nat) : Nat :=
  let M := n + u + W + 1
  let LM := natLog2 M + 1
  C_ll * M ^ 3 * LM ^ 3 * (natLog2 LM + 1)

def onlineCubicPolylog66C (C_pl n u W : Nat) : Nat :=
  let M := n + u + W + 1
  C_pl * M ^ 3 * (natLog2 M + 1) ^ 4

def onlineTrilinearLogLog66C (C_tri n u W H : Nat) : Nat :=
  let NA := n + u + W + H + 1
  let LA := natLog2 NA + 1
  C_tri * (n + u + 1) * (W + 1) * natLog2 (W + 2) * (H + 1) * LA ^ 2 * (natLog2 LA + 1)

def onlineTrilinearPolylog66C (C_triP n u W H : Nat) : Nat :=
  let NA := n + u + W + H + 1
  let LA := natLog2 NA + 1
  C_triP * (n + u + 1) * (W + 1) * natLog2 (W + 2) * (H + 1) * LA ^ 3

/-- Explicit uniform `66C` polynomial-width coefficients (100% independent of `n` and `u`!). -/
def strahler66CDeg4Coeff (C_grand C_W : Nat) : Nat :=
  C_grand * (C_W + 1) ^ 4

def strahler66CCubicLogLogCoeff (C_ll C_W s : Nat) : Nat :=
  let KM := natLog2 (C_W + 1) + s + 3
  C_ll * (C_W + 1) ^ 3 * KM ^ 3 * (natLog2 KM + 2)

def strahler66CCubicPolylogCoeff (C_pl C_W s : Nat) : Nat :=
  let KM := natLog2 (C_W + 1) + s + 3
  C_pl * (C_W + 1) ^ 3 * KM ^ 4

def strahler66CTrilinearLogLogCoeff (C_tri C_W C_H s : Nat) : Nat :=
  let KW := natLog2 (C_W + 2) + s + 2
  let KA := natLog2 (1 + C_W + 2 * C_H) + s + 3
  C_tri * (C_W + 1) * KW * (C_H + 1) * KA ^ 2 * (natLog2 KA + 2)

def strahler66CTrilinearPolylogCoeff (C_triP C_W C_H s : Nat) : Nat :=
  let KW := natLog2 (C_W + 2) + s + 2
  let KA := natLog2 (1 + C_W + 2 * C_H) + s + 3
  C_triP * (C_W + 1) * KW * (C_H + 1) * KA ^ 3

/-- **DIRECT ALGEBRAIC `66C` PLUG-IN LEMMA (`theorem_polyWidth_implies_66c_detPolyRAM`)**:
    Plugs ANY polynomial width bound `W_online ≤ C_W · (n + u + 1)^(s + 1)` directly into ALL FIVE
    Sprint `66C` envelopes (`onlineDeg4Bound66C`, `onlineCubicLogLog66C`, `onlineCubicPolylog66C`,
    `onlineTrilinearLogLog66C`, `onlineTrilinearPolylog66C`)! -/
theorem theorem_polyWidth_implies_66c_detPolyRAM
    (n u W_online C_W s C_grand C_ll C_pl C_tri C_triP : Nat)
    (hW : W_online ≤ C_W * (n + u + 1) ^ (s + 1)) :
    let N := n + u + 1
    let L_N := natLog2 N + 1
    let LL_N := natLog2 L_N + 1
    onlineDeg4Bound66C C_grand n u W_online ≤
      strahler66CDeg4Coeff C_grand C_W * N ^ (4 * (s + 1)) ∧
    onlineCubicLogLog66C C_ll n u W_online ≤
      strahler66CCubicLogLogCoeff C_ll C_W s * N ^ (3 * (s + 1)) * L_N ^ 3 * LL_N ∧
    onlineCubicPolylog66C C_pl n u W_online ≤
      strahler66CCubicPolylogCoeff C_pl C_W s * N ^ (3 * (s + 1)) * L_N ^ 4 ∧
    (∀ H_max C_H : Nat, H_max ≤ C_H * L_N →
      onlineTrilinearLogLog66C C_tri n u W_online H_max ≤
        strahler66CTrilinearLogLogCoeff C_tri C_W C_H s * N ^ (s + 2) * L_N ^ 4 * LL_N ∧
      onlineTrilinearPolylog66C C_triP n u W_online H_max ≤
        strahler66CTrilinearPolylogCoeff C_triP C_W C_H s * N ^ (s + 2) * L_N ^ 5) := by
  dsimp only
  let N := n + u + 1
  let L_N := natLog2 N + 1
  let LL_N := natLog2 L_N + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hLN1 : 1 ≤ L_N := by dsimp only [L_N]; omega
  have hLN_2N : L_N ≤ 2 * N := by have := natLog2_le_self N; dsimp only [L_N]; omega
  have hN_pow : N ≤ N ^ (s + 1) := by
    rw [Nat.pow_succ]; simpa [Nat.one_mul] using Nat.mul_le_mul_right N (Nat.one_le_pow s N hN1)
  have hM_le : n + u + W_online + 1 ≤ (C_W + 1) * N ^ (s + 1) := by
    rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hN_pow hW ⊢; omega
  have hDeg4 : onlineDeg4Bound66C C_grand n u W_online ≤
      strahler66CDeg4Coeff C_grand C_W * N ^ (4 * (s + 1)) := by
    unfold onlineDeg4Bound66C deg4Exp66C strahler66CDeg4Coeff
    have hp := Nat.mul_le_mul_left C_grand (nat_pow_mono_base (k := 4) hM_le)
    rw [nat_mul_pow_eq, ← nat_pow_mul_eq, Nat.mul_comm (s + 1) 4, ← Nat.mul_assoc] at hp; exact hp
  have hM3 : (n + u + W_online + 1) ^ 3 ≤ (C_W + 1) ^ 3 * N ^ (3 * (s + 1)) := by
    have hp := nat_pow_mono_base (k := 3) hM_le
    rw [nat_mul_pow_eq, ← nat_pow_mul_eq, Nat.mul_comm (s + 1) 3] at hp; exact hp
  let KM := natLog2 (C_W + 1) + s + 3
  have hLM_le : natLog2 (n + u + W_online + 1) + 1 ≤ KM * L_N := by
    have h1 := Nat.le_trans (natLog2_mono hM_le) (natLog2_mul_le (C_W + 1) (N ^ (s + 1)))
    have h2 := natLog2_pow_le N (s + 1)
    have h3 : natLog2 (C_W + 1) + 2 ≤ (natLog2 (C_W + 1) + 2) * L_N := by
      simpa [Nat.mul_one] using Nat.mul_le_mul_left _ hLN1
    have hsp : KM * L_N = (natLog2 (C_W + 1) + 2) * L_N + (s + 1) * L_N := by
      dsimp only [KM]; rw [show natLog2 (C_W + 1) + s + 3 = (natLog2 (C_W + 1) + 2) + (s + 1) by omega, Nat.add_mul]
    dsimp only [L_N] at h2 h3 hsp ⊢; omega
  have hCubLL : onlineCubicLogLog66C C_ll n u W_online ≤
      strahler66CCubicLogLogCoeff C_ll C_W s * N ^ (3 * (s + 1)) * L_N ^ 3 * LL_N := by
    unfold onlineCubicLogLog66C strahler66CCubicLogLogCoeff; dsimp only
    have hLM3 : (natLog2 (n + u + W_online + 1) + 1) ^ 3 ≤ KM ^ 3 * L_N ^ 3 := by
      have := nat_pow_mono_base (k := 3) hLM_le; rwa [nat_mul_pow_eq] at this
    have hLLM : natLog2 (natLog2 (n + u + W_online + 1) + 1) + 1 ≤ (natLog2 KM + 2) * LL_N :=
      Nat.le_trans (Nat.add_le_add_right (natLog2_mono hLM_le) 1) (natLog2_succ_mul_bound hLN1)
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C_ll hM3) hLM3) hLLM
    have heqR : C_ll * ((C_W + 1) ^ 3 * N ^ (3 * (s + 1))) * (KM ^ 3 * L_N ^ 3) * ((natLog2 KM + 2) * LL_N) =
                C_ll * (C_W + 1) ^ 3 * KM ^ 3 * (natLog2 KM + 2) * N ^ (3 * (s + 1)) * L_N ^ 3 * LL_N := by ac_rfl
    rwa [heqR] at hm
  have hCubPL : onlineCubicPolylog66C C_pl n u W_online ≤
      strahler66CCubicPolylogCoeff C_pl C_W s * N ^ (3 * (s + 1)) * L_N ^ 4 := by
    unfold onlineCubicPolylog66C strahler66CCubicPolylogCoeff; dsimp only
    have hLM4 : (natLog2 (n + u + W_online + 1) + 1) ^ 4 ≤ KM ^ 4 * L_N ^ 4 := by
      have := nat_pow_mono_base (k := 4) hLM_le; rwa [nat_mul_pow_eq] at this
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left C_pl hM3) hLM4
    have heqR : C_pl * ((C_W + 1) ^ 3 * N ^ (3 * (s + 1))) * (KM ^ 4 * L_N ^ 4) =
                C_pl * (C_W + 1) ^ 3 * KM ^ 4 * N ^ (3 * (s + 1)) * L_N ^ 4 := by ac_rfl
    rwa [heqR] at hm
  refine ⟨hDeg4, hCubLL, hCubPL, ?_⟩
  intro H_max C_H hH
  let KW := natLog2 (C_W + 2) + s + 2
  let KA := natLog2 (1 + C_W + 2 * C_H) + s + 3
  have hNs1 : 1 ≤ N ^ (s + 1) := Nat.one_le_pow (s + 1) N hN1
  have hW_N : W_online ≤ C_W * N ^ (s + 1) := hW
  have hW1 : W_online + 1 ≤ (C_W + 1) * N ^ (s + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hW2 : W_online + 2 ≤ (C_W + 2) * N ^ (s + 1) := by rw [Nat.add_mul]; omega
  have hlogW : natLog2 (W_online + 2) ≤ KW * L_N := by
    have h1 := Nat.le_trans (natLog2_mono hW2) (natLog2_mul_le (C_W + 2) (N ^ (s + 1)))
    have h2 := natLog2_pow_le N (s + 1)
    have h3 : natLog2 (C_W + 2) + 1 ≤ (natLog2 (C_W + 2) + 1) * L_N := by
      simpa [Nat.mul_one] using Nat.mul_le_mul_left _ hLN1
    have hsp : KW * L_N = (natLog2 (C_W + 2) + 1) * L_N + (s + 1) * L_N := by
      dsimp only [KW]; rw [show natLog2 (C_W + 2) + s + 2 = (natLog2 (C_W + 2) + 1) + (s + 1) by omega, Nat.add_mul]
    dsimp only [L_N] at h2 h3 hsp ⊢; omega
  have hH_L : H_max ≤ C_H * L_N := hH
  have hH1 : H_max + 1 ≤ (C_H + 1) * L_N := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hH_N : H_max ≤ 2 * C_H * N ^ (s + 1) := by
    have hm := Nat.mul_le_mul_left C_H hLN_2N
    rw [← Nat.mul_assoc, Nat.mul_comm C_H 2] at hm
    exact Nat.le_trans hH (Nat.le_trans hm (Nat.mul_le_mul_left (2 * C_H) hN_pow))
  have hNA_le : n + u + W_online + H_max + 1 ≤ (1 + C_W + 2 * C_H) * N ^ (s + 1) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; dsimp only [N] at hN_pow hW hH_N ⊢; omega
  have hLA_le : natLog2 (n + u + W_online + H_max + 1) + 1 ≤ KA * L_N := by
    have h1 := Nat.le_trans (natLog2_mono hNA_le) (natLog2_mul_le (1 + C_W + 2 * C_H) (N ^ (s + 1)))
    have h2 := natLog2_pow_le N (s + 1)
    have h3 : natLog2 (1 + C_W + 2 * C_H) + 2 ≤ (natLog2 (1 + C_W + 2 * C_H) + 2) * L_N := by
      simpa [Nat.mul_one] using Nat.mul_le_mul_left _ hLN1
    have hsp : KA * L_N = (natLog2 (1 + C_W + 2 * C_H) + 2) * L_N + (s + 1) * L_N := by
      dsimp only [KA]; rw [show natLog2 (1 + C_W + 2 * C_H) + s + 3 = (natLog2 (1 + C_W + 2 * C_H) + 2) + (s + 1) by omega, Nat.add_mul]
    dsimp only [L_N] at h2 h3 hsp ⊢; omega
  have hLLA_le : natLog2 (natLog2 (n + u + W_online + H_max + 1) + 1) + 1 ≤ (natLog2 KA + 2) * LL_N :=
    Nat.le_trans (Nat.add_le_add_right (natLog2_mono hLA_le) 1) (natLog2_succ_mul_bound hLN1)
  have hNs2 : N * N ^ (s + 1) = N ^ (s + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
  constructor
  · unfold onlineTrilinearLogLog66C strahler66CTrilinearLogLogCoeff; dsimp only
    have hLA2 : (natLog2 (n + u + W_online + H_max + 1) + 1) ^ 2 ≤ KA ^ 2 * L_N ^ 2 := by
      have := nat_pow_mono_base (k := 2) hLA_le; rwa [nat_mul_pow_eq] at this
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (C_tri * N) hW1) hlogW) hH1) hLA2) hLLA_le
    have hL4 : L_N * L_N * L_N ^ 2 = L_N ^ 4 := by
      rw [show L_N ^ 2 = L_N * L_N by rw [Nat.pow_succ, Nat.pow_one],
          show L_N ^ 4 = L_N * L_N * L_N * L_N by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]]
      ac_rfl
    have heqR : C_tri * N * ((C_W + 1) * N ^ (s + 1)) * (KW * L_N) * ((C_H + 1) * L_N) * (KA ^ 2 * L_N ^ 2) * ((natLog2 KA + 2) * LL_N) =
                C_tri * (C_W + 1) * KW * (C_H + 1) * KA ^ 2 * (natLog2 KA + 2) * N ^ (s + 2) * L_N ^ 4 * LL_N := by
      rw [← hNs2, ← hL4]; ac_rfl
    rwa [heqR] at hm
  · unfold onlineTrilinearPolylog66C strahler66CTrilinearPolylogCoeff; dsimp only
    have hLA3 : (natLog2 (n + u + W_online + H_max + 1) + 1) ^ 3 ≤ KA ^ 3 * L_N ^ 3 := by
      have := nat_pow_mono_base (k := 3) hLA_le; rwa [nat_mul_pow_eq] at this
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (C_triP * N) hW1) hlogW) hH1) hLA3
    have hL5 : L_N * L_N * L_N ^ 3 = L_N ^ 5 := by
      rw [show L_N ^ 3 = L_N * L_N * L_N by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one],
          show L_N ^ 5 = L_N * L_N * L_N * L_N * L_N by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]]
      ac_rfl
    have heqR : C_triP * N * ((C_W + 1) * N ^ (s + 1)) * (KW * L_N) * ((C_H + 1) * L_N) * (KA ^ 3 * L_N ^ 3) =
                C_triP * (C_W + 1) * KW * (C_H + 1) * KA ^ 3 * N ^ (s + 2) * L_N ^ 5 := by
      rw [← hNs2, ← hL5]; ac_rfl
    rwa [heqR] at hm

/-- **HEADLINE THEOREM 3 (`theorem_strahler1Q_const_implies_66c_detPolyRAM` — 100% Choice-Free)**:
    If EVERY root query on an `S`-gate `CompDAG` (`S, Q ≤ B0 · N`, `N = n + u + 1`) satisfies
    Horton–Strahler balanced-doubling order `strahler1Q ≤ s` (`O(1)`):
    1. **Polynomial Width & Misses**:
       `W_online ≤ C_W · N ^ (s + 1)` and `totalMisses ≤ B0 · C_W · N ^ (s + 2)` (`C_W := B0 · (B0 + 1) ^ s`);
    2. **UNCONDITIONAL `DetPolyRAM(n + u)` via `66C` Degree-`4` Machine (Explicit Degree `4(s + 1)`)**:
       - `onlineDeg4Bound66C ≤ strahler66CDeg4Coeff C_grand C_W · N ^ (4 * (s + 1))`
       - `onlineCubicLogLog66C ≤ strahler66CCubicLogLogCoeff C_ll C_W s · N ^ (3 * (s + 1)) · L_N ^ 3 · LL_N`
       - `onlineCubicPolylog66C ≤ strahler66CCubicPolylogCoeff C_pl C_W s · N ^ (3 * (s + 1)) · L_N ^ 4`;
    3. **Tri-Linear `66C` Bridge (`H_max = O(log N)`)**:
       - `onlineTrilinearLogLog66C ≤ strahler66CTrilinearLogLogCoeff C_tri C_W C_H s · N ^ (s + 2) · L_N ^ 4 · LL_N`
       - `onlineTrilinearPolylog66C ≤ strahler66CTrilinearPolylogCoeff C_triP C_W C_H s · N ^ (s + 2) · L_N ^ 5`;
    4. **Explicit `s = 2` Universal Closed-UTLC Regime (`66B`'s `516/516` Empirical Ceiling!)**:
       - **`onlineDeg4Bound66C = O((n + u)^{12})`** (explicit degree `12`!)
       - **`onlineCubicLogLog66C = O((n + u)^9 · log^3(n + u) · log log(n + u))`**
       - **`H_max = O(log(n + u)) ⇒ O((n + u)^4 · log^4(n + u) · log log(n + u))` & `O((n + u)^4 · log^5(n + u))`**! -/
theorem theorem_strahler1Q_const_implies_66c_detPolyRAM
    (dag : List DAGGate) (hwf : DAGWF dag) (C0 : Nat)
    (qs : List (Nat × Dyad)) (hq : QueriesValid dag.length qs)
    (n u B0 s C_grand C_ll C_pl C_tri C_triP : Nat)
    (hS : dag.length ≤ B0 * (n + u + 1))
    (hQ : qs.length ≤ B0 * (n + u + 1))
    (hStrahler : ∀ v : Nat, v < dag.length →
      ∀ qLog ∈ (runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).perQueryLogs,
        strahler1Q v qLog ≤ s) :
    let res := runDAGQueriesStrahlerLog dag C0 emptyCrossState qs
    let W_online := maxWidth res.state.cache dag.length
    let N := n + u + 1
    let L_N := natLog2 N + 1
    let LL_N := natLog2 L_N + 1
    let C_W := B0 * (B0 + 1) ^ s
    W_online ≤ C_W * N ^ (s + 1) ∧
    res.totalMisses ≤ B0 * C_W * N ^ (s + 2) ∧
    onlineDeg4Bound66C C_grand n u W_online ≤
      strahler66CDeg4Coeff C_grand C_W * N ^ (4 * (s + 1)) ∧
    onlineCubicLogLog66C C_ll n u W_online ≤
      strahler66CCubicLogLogCoeff C_ll C_W s * N ^ (3 * (s + 1)) * L_N ^ 3 * LL_N ∧
    onlineCubicPolylog66C C_pl n u W_online ≤
      strahler66CCubicPolylogCoeff C_pl C_W s * N ^ (3 * (s + 1)) * L_N ^ 4 ∧
    (∀ H_max C_H : Nat, H_max ≤ C_H * L_N →
      onlineTrilinearLogLog66C C_tri n u W_online H_max ≤
        strahler66CTrilinearLogLogCoeff C_tri C_W C_H s * N ^ (s + 2) * L_N ^ 4 * LL_N ∧
      onlineTrilinearPolylog66C C_triP n u W_online H_max ≤
        strahler66CTrilinearPolylogCoeff C_triP C_W C_H s * N ^ (s + 2) * L_N ^ 5) ∧
    (s ≤ 2 →
      let C_W2 := B0 * (B0 + 1) ^ 2
      W_online ≤ C_W2 * N ^ 3 ∧
      onlineDeg4Bound66C C_grand n u W_online ≤
        strahler66CDeg4Coeff C_grand C_W2 * N ^ 12 ∧
      onlineCubicLogLog66C C_ll n u W_online ≤
        strahler66CCubicLogLogCoeff C_ll C_W2 2 * N ^ 9 * L_N ^ 3 * LL_N ∧
      (∀ H_max C_H : Nat, H_max ≤ C_H * L_N →
        onlineTrilinearLogLog66C C_tri n u W_online H_max ≤
          strahler66CTrilinearLogLogCoeff C_tri C_W2 C_H 2 * N ^ 4 * L_N ^ 4 * LL_N ∧
        onlineTrilinearPolylog66C C_triP n u W_online H_max ≤
          strahler66CTrilinearPolylogCoeff C_triP C_W2 C_H 2 * N ^ 4 * L_N ^ 5)) := by
  dsimp only
  let N := n + u + 1
  let C_W := B0 * (B0 + 1) ^ s
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have h2 := theorem_strahler1Q_bound_implies_poly_width dag hwf C0 qs hq s hStrahler
  have hS1 : dag.length + 1 ≤ (B0 + 1) * N := by rw [Nat.add_mul, Nat.one_mul]; dsimp only [N] at hS ⊢; omega
  have hSpow : (dag.length + 1) ^ s ≤ (B0 + 1) ^ s * N ^ s := by
    have := nat_pow_mono_base (k := s) hS1; rwa [nat_mul_pow_eq] at this
  have hW : maxWidth (runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).state.cache dag.length ≤ C_W * N ^ (s + 1) := by
    have hmul := Nat.mul_le_mul hQ hSpow
    have heq : B0 * N * ((B0 + 1) ^ s * N ^ s) = C_W * N ^ (s + 1) := by
      dsimp only [C_W]; rw [Nat.pow_succ]; ac_rfl
    rw [heq] at hmul; exact Nat.le_trans h2.2.2.2.2.1 hmul
  have hMiss : (runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).totalMisses ≤ B0 * C_W * N ^ (s + 2) := by
    have h1 : qs.length * (dag.length + 1) ^ s ≤ C_W * N ^ (s + 1) := by
      have hmul := Nat.mul_le_mul hQ hSpow
      have heq : B0 * N * ((B0 + 1) ^ s * N ^ s) = C_W * N ^ (s + 1) := by
        dsimp only [C_W]; rw [Nat.pow_succ]; ac_rfl
      rwa [heq] at hmul
    have hmul := Nat.mul_le_mul hS h1
    have heq : B0 * N * (C_W * N ^ (s + 1)) = B0 * C_W * N ^ (s + 2) := by
      rw [Nat.pow_succ N (s + 1)]; ac_rfl
    rw [heq] at hmul; exact Nat.le_trans h2.2.2.2.2.2.2.1 hmul
  have hPlug := theorem_polyWidth_implies_66c_detPolyRAM n u _ C_W s C_grand C_ll C_pl C_tri C_triP hW
  refine ⟨hW, hMiss, hPlug.1, hPlug.2.1, hPlug.2.2.1, hPlug.2.2.2, ?_⟩
  intro hs2
  let C_W2 := B0 * (B0 + 1) ^ 2
  have hW2 : maxWidth (runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).state.cache dag.length ≤ C_W2 * N ^ 3 := by
    have hB1 : 1 ≤ B0 + 1 := by omega
    have h1 := nat_pow_mono_exp hB1 hs2
    have h2' := nat_pow_mono_exp hN1 (by omega : s + 1 ≤ 3)
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left B0 h1) h2'
    exact Nat.le_trans hW hm
  have hPlug2 := theorem_polyWidth_implies_66c_detPolyRAM n u _ C_W2 2 C_grand C_ll C_pl C_tri C_triP hW2
  exact ⟨hW2, hPlug2.1, hPlug2.2.1, hPlug2.2.2.2⟩

-- =============================================================================
-- SECTION 5: `∅`-POSTULATE PURE-KERNEL `by decide +kernel` WITNESSES
--            & TRACK 67B1 GRAND MASTER CAPSTONE
-- =============================================================================

/-- Pure-kernel (`∅` postulates) checker 1: `linearCombDAG 8` (`20` gates, single query `(19, 21/2)`):
    `D_1Q = 8` (`2^8 = 256`!) vs `strahler1Q = 1`, `queryStrahler1Q = 1`, `W = 9 ≤ 9`,
    `binomSum 8 1 = 9`, plus all-gate 6-tier hierarchy & exact leaf conservation! -/
def checkLinearCombK8Witness : Bool :=
  let dag := linearCombDAG 8
  let res := runDAGQueriesStrahlerLog dag 4 emptyCrossState [(linearCombRoot 8, lcPt 10)]
  match res.perQueryLogs with
  | [qLog] =>
    (dag.length == 20) &&
    (activeCrossDepth1Q dag qLog (linearCombStep 8) == 8) &&
    (callTreeHeight1Q (linearCombStep 8) qLog == 8) &&
    (strahler1Q (linearCombStep 8) qLog == 1) &&
    (queryStrahler1Q qLog == 1) &&
    (ctLeaves (activeCallTree1Q qLog) == 9) &&
    (gateLeafCount1Q (linearCombStep 8) qLog == 9) &&
    ((res.state.cache (linearCombStep 8)).length == 9) &&
    (maxWidth res.state.cache dag.length == 9) &&
    (binomSum 8 1 == 9) &&
    (List.range dag.length).all (fun v =>
      (strahler1Q v qLog ≤ callTreeHeight1Q v qLog) &&
      (callTreeHeight1Q v qLog ≤ activeCrossDepth1Q dag qLog v) &&
      ((res.state.cache v).length == gateLeafCount1Q v qLog))
  | _ => false

/-- Pure-kernel (`∅` postulates) checker 2: `cascadingSplitDAG 4` (`31` gates, single query at `5/2`)
    hits exact `strahler1Q = 4`, `callTreeHeight1Q = 4`, `W(Comb_4) = W(Step_4) = 16 = 2^4`
    (plus exact `k = 1, 2, 3` ladder `strahler1Q = 1, 2, 3` & `W = 2, 4, 8`)! -/
def checkCascadingSplitK4StrahlerWitness : Bool :=
  let chk (k : Nat) : Bool :=
    let dag := cascadingSplitDAG k
    let root := iterGate k k
    let comb := combGate k k
    let step := stepGate k
    let res := runDAGQueriesStrahlerLog dag 4 emptyCrossState [(root, ⟨5, 1⟩)]
    match res.perQueryLogs with
    | [qLog] =>
      (dag.length == 6 * k + 7) &&
      ((res.state.cache comb).length == 2 ^ k) &&
      ((res.state.cache step).length == 2 ^ k) &&
      (strahler1Q comb qLog == k) &&
      (strahler1Q step qLog == k) &&
      (callTreeHeight1Q comb qLog == k) &&
      (callTreeHeight1Q step qLog == k) &&
      (activeCrossDepth1Q dag qLog comb == k) &&
      (gateLeafCount1Q comb qLog == 2 ^ k) &&
      (gateLeafCount1Q step qLog == 2 ^ k)
    | _ => false
  chk 1 && chk 2 && chk 3 && chk 4

/-- Pure-kernel (`∅` postulates) checker 3: Exact binomial leaf table for `s = 0, 1, 2, 3, 4`
    and `L = 0..8`, verifying closed forms, `binomSum L s ≤ (L + 1)^s`, extremal `binomMaxCallTree L s`,
    and `fullBinaryCallTree s` (`2^s`)! -/
def checkBinomLeafTableS0ToS4 : Bool :=
  let expectedS4 : List Nat := [1, 2, 4, 8, 16, 31, 57, 99, 163]
  let tblOK := (List.range 9).all (fun L =>
    (binomSum L 0 == 1) &&
    (binomSum L 1 == L + 1) &&
    (binomSum L 2 == L * (L + 1) / 2 + 1) &&
    (binomSum L 3 == 1 + L + L * (L - 1) / 2 + L * (L - 1) * (L - 2) / 6) &&
    (binomSum L 4 == expectedS4.getD L 0) &&
    (List.range 5).all (fun s =>
      let T := binomMaxCallTree L s
      (binomSum L s ≤ (L + 1) ^ s) &&
      (ctHeight T ≤ L) &&
      (ctStrahler T == Nat.min L s) &&
      (ctLeaves T == binomSum L s)))
  let fullOK := (List.range 5).all (fun s =>
    let F := fullBinaryCallTree s
    (ctHeight F == s) && (ctStrahler F == s) && (ctLeaves F == 2 ^ s))
  tblOK && fullOK

/-- Pure-kernel (`∅` postulates) checker 4: All-gate 6-tier monotone hierarchy & strict separations
    across `linearCombDAG 8` (`strahler = 1 < 8 = D_1Q`), `samePieceMergedDiamondDAG 6`
    (`D_1Q = 0 < 6 = splitDepth`), and `cascadingSplitDAG 3` (`strahler = 3, W = 8`)! -/
def checkSixTierHierarchyAndSeparations : Bool :=
  let checkAll (dag : List DAGGate) (res : StrahlerBatchRes) : Bool :=
    res.perQueryLogs.all (fun qLog =>
      (List.range dag.length).all (fun v =>
        let s1 := strahler1Q v qLog
        let c1 := callTreeHeight1Q v qLog
        let d1 := activeCrossDepth1Q dag qLog v
        let dc := activeCrossDepth dag res.state.activeCrossEdge v qLog.root
        let da := splitDepth dag res.state.actEdge v qLog.root
        let dt := staticDiamondDepth dag v qLog.root
        (s1 ≤ c1) && (c1 ≤ d1) && (d1 ≤ dc) && (dc ≤ da) && (da ≤ dt))) &&
    (List.range dag.length).all (fun v =>
      (res.state.cache v).length == sum1QGateLeaves v res.perQueryLogs)
  let dagL := linearCombDAG 8
  let resL := runDAGQueriesStrahlerLog dagL 4 emptyCrossState [(linearCombRoot 8, lcPt 10)]
  let dagS := samePieceMergedDiamondDAG 6
  let resS := runDAGQueriesStrahlerLog dagS 4 emptyCrossState [(6, ⟨3, 1⟩), (6, ⟨66, 0⟩)]
  let dagC := cascadingSplitDAG 3
  let resC := runDAGQueriesStrahlerLog dagC 4 emptyCrossState [(iterGate 3 3, ⟨5, 1⟩)]
  let sepS := match resS.perQueryLogs with
    | q1 :: _ => (strahler1Q 0 q1 == 0) && (activeCrossDepth1Q dagS q1 0 == 0) &&
                 (splitDepth dagS resS.state.actEdge 0 6 == 6) && (maxWidth resS.state.cache 7 == 2)
    | _ => false
  checkAll dagL resL && checkAll dagS resS && checkAll dagC resC && sepS

/-- Pure-kernel (`∅` postulates) witness: `linearCombDAG 8` (`D_1Q = 8` vs `strahler = 1, W = 9 ≤ 9`)! -/
theorem witness_linearCombDAG_k8_exponential_separation : checkLinearCombK8Witness = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: `cascadingSplitDAG 4` (`strahler = 4, W = 16`, plus `k = 1..3`)! -/
theorem witness_cascadingSplitDAG_k4_strahler_tight : checkCascadingSplitK4StrahlerWitness = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: Exact binomial leaf table `s = 0..4, L = 0..8` & extremal trees! -/
theorem witness_binom_leaf_table_s0_to_s4 : checkBinomLeafTableS0ToS4 = true := by decide +kernel

/-- Pure-kernel (`∅` postulates) witness: All-gate 6-tier hierarchy & strict separations! -/
theorem witness_strahler_6tier_hierarchy_and_separations : checkSixTierHierarchyAndSeparations = true := by decide +kernel

/-- **TRACK 67B1 GRAND MASTER CAPSTONE (`track67b1_strahler_1q_calltree_poly_width_master` — 100% Choice-Free)**:
    Unifies ALL FOUR machine-verified Track 67B1 breakthroughs in one constructive theorem:
    1. **Theorem 1 (`theorem_strahler_tree_leaves_le_binom_sum`)**:
       Exact combinatorial Horton–Strahler leaf bound `ctLeaves T ≤ binomSum L s ≤ (L + 1)^s`,
       sharp `s = 0, 1, 2` closed forms (`s = 2 ⇒ L*(L+1)/2 + 1 ≤ (L+1)^2`),
       and lower-bound tightness `2^s ≤ ctLeaves T`;
    2. **Theorem 2 (`theorem_strahler1Q_bound_implies_poly_width` + Exponential Separation)**:
       `W_online ≤ Q · binomSum S s ≤ Q · (S + 1)^s`, `totalMisses ≤ S · Q · (S + 1)^s`,
       `linearCombDAG k` (`∀ k ≥ 1`: `D_1Q = k`, `strahler = 1`, `W = k + 1`),
       and universal lower bound `strahler1Q ≥ k ⇒ W ≥ 2^k`;
    3. **Theorem 3 (`theorem_strahler1Q_const_implies_66c_detPolyRAM`)**:
       Direct `66C` Degree-`4` & Tri-Linear Bridge plug-in:
       `strahler1Q ≤ s ⇒ DetPolyRAM` of degree `4(s + 1)` (`s = 2 ⇒ O((n + u)^{12})`)
       & `O((n + u)^{3(s+1)} · log^3 N · log log N)`,
       and `strahler1Q ≤ 2 ∧ H_max = O(log N) ⇒ O((n + u)^4 · log^4 N · log log N)` & `O((n + u)^4 · log^5 N)`!;
    4. **Theorem 4 (`∅`-Postulate `by decide +kernel` Witnesses)**:
       `linearCombDAG 8` (`D_1Q = 8` vs `strahler = 1, W = 9`),
       `cascadingSplitDAG 4` (`strahler = 4, W = 16`),
       binomial leaf table `s = 0..4`, and 6-tier hierarchy! -/
theorem track67b1_strahler_1q_calltree_poly_width_master :
    -- (1) Exact Combinatorial Horton–Strahler Call-Tree Leaf Bound & Tightness
    (∀ T : CallTree,
      let L := ctHeight T; let s := ctStrahler T
      ctLeaves T ≤ binomSum L s ∧ binomSum L s ≤ (L + 1) ^ s ∧
      (s ≤ 2 → ctLeaves T ≤ L * (L + 1) / 2 + 1) ∧
      (∀ k, k ≤ s → 2 ^ k ≤ ctLeaves T)) ∧
    -- (2) Exponential Separation `linearCombDAG k` (`∀ k ≥ 1`) & High-Strahler Lower Bound
    (∀ k C0 : Nat, 1 ≤ k →
      let dag := linearCombDAG k
      let res := runDAGQueriesStrahlerLog dag C0 emptyCrossState [(linearCombRoot k, lcPt (k + 2))]
      DAGWF dag ∧ dag.length = 2 * k + 4 ∧
      (∃ qLog ∈ res.perQueryLogs,
        activeCrossDepth1Q dag qLog (linearCombStep k) = k ∧
        strahler1Q (linearCombStep k) qLog = 1 ∧ queryStrahler1Q qLog = 1) ∧
      maxWidth res.state.cache dag.length = k + 1) ∧
    -- (3) Per-Gate Polynomial Width & Direct `66C` Degree-`4` / Cubic-Polylog / Tri-Linear Plugin
    (∀ (dag : List DAGGate), DAGWF dag → ∀ (C0 : Nat) (qs : List (Nat × Dyad)), QueriesValid dag.length qs →
      ∀ (n u B0 s C_grand C_ll C_pl C_tri C_triP : Nat),
        dag.length ≤ B0 * (n + u + 1) → qs.length ≤ B0 * (n + u + 1) →
        (∀ v, v < dag.length → ∀ qLog ∈ (runDAGQueriesStrahlerLog dag C0 emptyCrossState qs).perQueryLogs,
          strahler1Q v qLog ≤ s) →
        let res := runDAGQueriesStrahlerLog dag C0 emptyCrossState qs
        let W := maxWidth res.state.cache dag.length
        let N := n + u + 1; let L_N := natLog2 N + 1; let LL_N := natLog2 L_N + 1
        let C_W := B0 * (B0 + 1) ^ s
        W ≤ qs.length * (dag.length + 1) ^ s ∧
        res.totalMisses ≤ dag.length * (qs.length * (dag.length + 1) ^ s) ∧
        onlineDeg4Bound66C C_grand n u W ≤ strahler66CDeg4Coeff C_grand C_W * N ^ (4 * (s + 1)) ∧
        onlineCubicLogLog66C C_ll n u W ≤ strahler66CCubicLogLogCoeff C_ll C_W s * N ^ (3 * (s + 1)) * L_N ^ 3 * LL_N ∧
        onlineCubicPolylog66C C_pl n u W ≤ strahler66CCubicPolylogCoeff C_pl C_W s * N ^ (3 * (s + 1)) * L_N ^ 4 ∧
        (s ≤ 2 →
          let C_W2 := B0 * (B0 + 1) ^ 2
          onlineDeg4Bound66C C_grand n u W ≤ strahler66CDeg4Coeff C_grand C_W2 * N ^ 12 ∧
          ∀ H_max C_H, H_max ≤ C_H * L_N →
            onlineTrilinearLogLog66C C_tri n u W H_max ≤
              strahler66CTrilinearLogLogCoeff C_tri C_W2 C_H 2 * N ^ 4 * L_N ^ 4 * LL_N ∧
            onlineTrilinearPolylog66C C_triP n u W H_max ≤
              strahler66CTrilinearPolylogCoeff C_triP C_W2 C_H 2 * N ^ 4 * L_N ^ 5)) ∧
    -- (4) Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses
    (checkLinearCombK8Witness = true ∧
     checkCascadingSplitK4StrahlerWitness = true ∧
     checkBinomLeafTableS0ToS4 = true ∧
     checkSixTierHierarchyAndSeparations = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    have h1 := theorem_strahler_tree_leaves_le_binom_sum T
    exact ⟨h1.1, h1.2.1, fun hs2 => (h1.2.2.2.2.2.2.1 hs2).1, h1.2.2.2.2.2.2.2.1⟩
  · intro k C0 hk
    have hlin := theorem_linearCombDAG_exponential_separation k C0 hk
    rcases hlin.2.2.2.1 with ⟨qLog, hm, hd1, _, hs1, hqs1, _⟩
    exact ⟨hlin.1, hlin.2.1, ⟨qLog, hm, hd1, hs1, hqs1⟩, hlin.2.2.2.2.2⟩
  · intro dag hwf C0 qs hq n u B0 s C_grand C_ll C_pl C_tri C_triP hS hQ hSt
    have h2 := theorem_strahler1Q_bound_implies_poly_width dag hwf C0 qs hq s hSt
    have h3 := theorem_strahler1Q_const_implies_66c_detPolyRAM dag hwf C0 qs hq n u B0 s C_grand C_ll C_pl C_tri C_triP hS hQ hSt
    refine ⟨h2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, ?_⟩
    intro hs2
    have h3s2 := h3.2.2.2.2.2.2 hs2
    exact ⟨h3s2.2.1, h3s2.2.2.2⟩
  · exact ⟨witness_linearCombDAG_k8_exponential_separation,
           witness_cascadingSplitDAG_k4_strahler_tight,
           witness_binom_leaf_table_s0_to_s4,
           witness_strahler_6tier_hierarchy_and_separations⟩

end S8S10.Strahler1QCallTreePolyWidth
