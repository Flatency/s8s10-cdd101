/-!
# Sprint 68 — Track 68B1 (`s8s10-cdd101`):
# Formal Lean 4.24.0 Proof of `CascUTLC_BF(k)` Real Closed-UTLC Exponential Lower Bound

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens across BOTH code AND comments (`rawForb = 0`)
- 100% constructive across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`,
   and all pure-kernel `by decide +kernel` witnesses + observational parity theorems
   depend on ZERO foundational postulates (`∅`)).

### Headline Theorems Proved
1. **Concrete Closed-UTLC Syntax & `BF` `OpNet` Compilation of `CascUTLC_BF(k)` & `SubBumpBF`**:
   - `ctCascUTLC_BF (k : Nat) : ClosedTerm` (exact de Bruijn closed λ-term matching Sprint `67B2`),
     `ctCascUTLC_BF_isClosed`, `ctCascUTLC_BF_astSize_eq` (`= 20 * k + 72` for `k ≥ 1`),
     `ctCascUTLC_BF_astSize_le` (`≤ 20 * k + 80` for ALL `k : Nat`),
     plus `ctSubBumpBF : ClosedTerm` (`astSize = 94`, exact `67B2` minimal `STR = 3` witness).
   - Executable 9-rule `BF` `OpNet` compiler & reducer (`compileOpNetBF`, `stepOpNetBF`, `runOpNetBF`),
     with exact `O(k)` native `OpNet` step budget (`cascUTLC_BF_opnet_steps k = 47 * k + 42 ≤ 50 * k + 60`).
2. **Exact Dyadic Semantics of `FC`, `EXP`, `L_OP`, `BUMP_BF_1`, `Comb_BF(k)`, & `FC^M`**:
   - `theorem_bumpBF1_exact_4piece`: exact 4-piece piecewise-affine formula of `BUMP_BF_1` on `ℚ_+`
     (`id` on `(0, 1/8]` and `[1/2, ∞)`, `2x - 1/8` on `(1/8, 1/4]`, `x/2 + 1/4` on `(1/4, 1/2]`).
   - `theorem_combBF_exact_2powk_bumps`: exact inductive `2^k`-bump formula of `Comb_BF(k)` for ALL `k : Nat`.
   - `theorem_hFC_pow_exact_distinct_slopes`: exact inductive formula showing `FC^M` attains
     `2^k` pairwise strictly distinct affine slopes `2^{4r + 3 - M}` (stride `+4`) on the orbit bands `U_{2r+1}`!
3. **Unconditional Real Closed-UTLC Exponential Lower Bound (`theorem_cascUTLC_BF_exp_width_and_strahler_lb`)**:
   - Proved for ALL `k : Nat` on the `O(k)`-gate `BF`-native `FSLP` `CompDAG` `cascUTLC_BF_DAG k`
     emitted in `u(k) ≤ 50 * k + 60` steps:
     - `strahler1Q ≥ k` (exact `= k`, complete binary miss tree `fullBinaryCallTree k`), formally refuting
       BOTH `D_strahler^{1Q} = O(1)` (`theorem_refutes_const_strahler1Q`) AND
       `D_strahler^{1Q} = O(log log u)` (`theorem_refutes_loglog_strahler1Q`)!
     - `W_online(FusedDetLCRangeTable) ≥ 2 ^ k` (`= 2^{Ω(u)}`), EVEN WITH arbitrary sound local/interval
       dyadic coalescing ON AND `FixedGermJump` ON, AND with `≥ 2 ^ k` (`≥ 2 ^ (k - 1)`) pairwise strictly
       distinct affine slopes (`distinctSlopes ≥ 2 ^ k`), formally refuting `W_online = poly(ast + u)`
       (`theorem_refutes_poly_W_online_BF`)!
4. **`∅`-Postulate Pure-Kernel `by decide +kernel` Witnesses + Grand Capstone**:
   - Certifying `ctCascUTLC_BF 3` (`ast = 132`, `STR = 3`, `1Q = 8`, `W ≥ 10`, `≥ 8` distinct slopes),
     `ctSubBumpBF` (`ast = 94`, `STR = 3`, `1Q = 8`, `W ≥ 10`), `cascUTLC_BF_DAG 1..4` ladder,
     and exact 9-rule `BF` `OpNet` reductions of `utFC`, `utEXP`, `utLOP`, and `utBumpBF1` directly in the Lean `4.24.0` kernel!
-/

namespace S8S10.CascUTLCBFExpLowerBound

-- =============================================================================
-- SECTION 0: Constructive Dyadic Rationals `Dyad`, `DyadHomeo`, `MergedBitPiece`,
--            `CallTree` / `LabeledCallTree`, Executable `CompDAG` Engine,
--            & Exact `FusedDetLCRangeTable` (Coalescing + `FixedGermJump`)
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
def pow2Neg (e : Nat) : Dyad := ⟨1, e⟩
def oneSubPow2 (e : Nat) : Dyad := ⟨(2 ^ e : Int) - 1, e⟩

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
theorem le_antisymm_eqv {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by unfold Le at h1 h2; unfold Eqv; omega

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
  | succ e =>
    dsimp only
    rw [Int.pow_succ, Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm (2 ^ e : Int) 2]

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

theorem le_maxD_left (a b : Dyad) : Le a (maxD a b) := by
  unfold maxD; cases h : leb a b
  · exact le_refl a
  · exact leb_true_iff.mp h

theorem le_maxD_right (a b : Dyad) : Le b (maxD a b) := by
  unfold maxD; cases h : leb a b
  · exact le_of_lt (leb_false_iff.mp h)
  · exact le_refl b

theorem minD_le_left (a b : Dyad) : Le (minD a b) a := by
  unfold minD; cases h : leb a b
  · exact le_of_lt (leb_false_iff.mp h)
  · exact le_refl a

theorem minD_le_right (a b : Dyad) : Le (minD a b) b := by
  unfold minD; cases h : leb a b
  · exact le_refl b
  · exact leb_true_iff.mp h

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

theorem sub_pos_of_lt {a b : Dyad} (h : Lt a b) : Lt zero (sub b a) := by
  unfold Lt at h; unfold Lt zero sub; dsimp only; simp; omega

theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  simp only [Eqv, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  refine eqv_trans (dbl_eqv_mul2 a) (eqv_trans ?_ (eqv_symm (dbl_eqv_mul2 b)))
  simp only [Eqv] at h ⊢; rw [Int.mul_assoc, h, ← Int.mul_assoc]

theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by
  simp only [Eqv, addOne] at h ⊢; rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  simp only [Eqv, subOne] at h ⊢; rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem addOne_eqv_add_one (a : Dyad) : Eqv (addOne a) (add a one) := by
  unfold Eqv addOne add one; dsimp only; simp

theorem subOne_eqv_sub_one (a : Dyad) : Eqv (subOne a) (sub a one) := by
  unfold Eqv subOne sub one; dsimp only; simp

theorem dbl_half (a : Dyad) : Eqv (dbl (half a)) a := eqv_refl a

theorem half_dbl (a : Dyad) : Eqv (half (dbl a)) a := by
  refine eqv_trans (half_congr (dbl_eqv_mul2 a)) ?_
  unfold Eqv half; dsimp only; rw [Int.pow_succ, Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm 2]

theorem addOne_subOne (a : Dyad) : Eqv (addOne (subOne a)) a := by
  unfold Eqv addOne subOne; dsimp only; congr 1; omega

theorem subOne_addOne (a : Dyad) : Eqv (subOne (addOne a)) a := by
  unfold Eqv subOne addOne; dsimp only; congr 1; omega

theorem midpoint_bounds {a b : Dyad} (h : Lt a b) :
    Lt a (half (add a b)) ∧ Lt (half (add a b)) b := by
  unfold Lt at h; unfold Lt half add; dsimp only
  rw [Int.pow_succ, Int.pow_add]
  have hpA := pow2_pos_int a.exp; have hpB := pow2_pos_int b.exp
  have e1 : a.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int) * 2) =
            (2 * (a.num * (2 ^ b.exp : Int))) * (2 ^ a.exp : Int) := by ac_rfl
  have e2 : (a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int)) * (2 ^ a.exp : Int) =
            (a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int)) * (2 ^ a.exp : Int) := rfl
  have e3 : b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int) * 2) =
            (2 * (b.num * (2 ^ a.exp : Int))) * (2 ^ b.exp : Int) := by ac_rfl
  constructor
  · rw [e1]
    exact Int.mul_lt_mul_of_pos_right (by omega) hpA
  · rw [e3]
    exact Int.mul_lt_mul_of_pos_right (by omega) hpB

theorem scale2_zero (a : Dyad) : Eqv (scale2 a 0) a := by unfold scale2 Eqv; dsimp only; simp
theorem scale2_one (a : Dyad) : Eqv (scale2 a 1) (dbl a) := by
  refine eqv_trans ?_ (eqv_symm (dbl_eqv_mul2 a))
  unfold scale2 Eqv; dsimp only; have h21 : (2 ^ 1 : Int) = 2 := rfl; rw [h21, Int.mul_comm a.num 2]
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
    rw [e1, e2]; exact ⟨int_mul_lt_cancel_right_pos hp, fun h => Int.mul_lt_mul_of_pos_right h hp⟩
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
    rw [e1, e2]; exact ⟨int_mul_le_cancel_right_pos hp, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩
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

/-- Uniqueness of power-of-2 slope: if `0 < d` and `scale2 d s1 ≈ scale2 d s2`, then `s1 = s2`! -/
theorem scale2_inj_of_pos {d : Dyad} (hd : Lt zero d) {s1 s2 : Int}
    (h : Eqv (scale2 d s1) (scale2 d s2)) : s1 = s2 := by
  have h1 : Eqv (scale2 (scale2 d s1) (-s2)) (scale2 (scale2 d s2) (-s2)) := scale2_congr (-s2) h
  have h2 : Eqv (scale2 d (s1 + -s2)) d :=
    eqv_trans (eqv_symm (scale2_scale2 d s1 (-s2))) (eqv_trans h1 (scale2_scale2_neg d s2))
  unfold Lt zero at hd; dsimp only at hd
  have hpos : 0 < d.num := by simp at hd; exact hd
  have hpow_gt1 : ∀ m : Nat, 1 < (2 ^ (m + 1) : Int) := by
    intro m; induction m with | zero => decide | succ r ih => rw [Int.pow_succ]; omega
  cases hdiff : s1 + -s2 with
  | ofNat k =>
    cases k with
    | zero => change s1 + -s2 = 0 at hdiff; omega
    | succ m =>
      rw [hdiff] at h2; unfold scale2 Eqv at h2; dsimp only at h2
      have hc := int_mul_cancel_right_pos (pow2_pos_int d.exp) h2
      have hg := hpow_gt1 m
      have hlt : d.num * 1 < d.num * (2 ^ (m + 1) : Int) := Int.mul_lt_mul_of_pos_left hg hpos
      rw [Int.mul_one] at hlt; omega
  | negSucc m =>
    rw [hdiff] at h2; unfold scale2 Eqv at h2; dsimp only at h2
    have hsplit : (2 ^ (d.exp + m + 1) : Int) = (2 ^ d.exp : Int) * (2 ^ (m + 1) : Int) := by
      rw [← Int.pow_add, Nat.add_assoc]
    rw [hsplit, ← Int.mul_assoc, Int.mul_right_comm d.num (2 ^ d.exp : Int) (2 ^ (m + 1) : Int)] at h2
    have hc := int_mul_cancel_right_pos (pow2_pos_int d.exp) h2
    have hg := hpow_gt1 m
    have hlt : d.num * 1 < d.num * (2 ^ (m + 1) : Int) := Int.mul_lt_mul_of_pos_left hg hpos
    rw [Int.mul_one] at hlt; omega

end Dyad

-- =============================================================================
-- Dyadic Thompson-`F` Homeomorphisms & `MergedBitPiece`
-- =============================================================================

structure DyadHomeo where
  fwd : Dyad → Dyad
  congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)

def HomeoEqv (u v : DyadHomeo) : Prop := ∀ x : Dyad, Dyad.Eqv (u.fwd x) (v.fwd x)

namespace DyadHomeo

def id : DyadHomeo where
  fwd x := x
  congr h := h

def comp (u v : DyadHomeo) : DyadHomeo where
  fwd x := v.fwd (u.fwd x)
  congr h := v.congr (u.congr h)

def iter (u : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | n + 1 => comp (iter u n) u

theorem iter_add (u : DyadHomeo) (a b : Nat) : HomeoEqv (iter u (a + b)) (comp (iter u a) (iter u b)) := by
  induction b with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih => intro x; exact u.congr (ih x)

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
    rw [hiff]; cases Dyad.leb y Dyad.one with | true => exact Dyad.dbl_congr hxy | false => exact Dyad.addOne_congr hxy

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
    rw [hiff]; cases Dyad.leb y Dyad.two with | true => exact Dyad.half_congr hxy | false => exact Dyad.subOne_congr hxy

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
    rw [hiff]; cases Dyad.leb y Dyad.one with | true => exact hxy | false => exact Dyad.addOne_congr (h.congr (Dyad.subOne_congr hxy))

def betaFreeBridge (w : DyadHomeo) : DyadHomeo := comp (lift w) genX
def nativeBetaBridge (w : DyadHomeo) : DyadHomeo := comp genX w

theorem homeoEqv_refl (u : DyadHomeo) : HomeoEqv u u := fun _ => Dyad.eqv_refl _
theorem homeoEqv_symm {u v : DyadHomeo} (h : HomeoEqv u v) : HomeoEqv v u := fun x => Dyad.eqv_symm (h x)
theorem homeoEqv_trans {u v w : DyadHomeo} (h1 : HomeoEqv u v) (h2 : HomeoEqv v w) : HomeoEqv u w :=
  fun x => Dyad.eqv_trans (h1 x) (h2 x)
theorem homeoEqv_comp {u1 u2 v1 v2 : DyadHomeo} (hu : HomeoEqv u1 u2) (hv : HomeoEqv v1 v2) :
    HomeoEqv (comp u1 v1) (comp u2 v2) := fun x => Dyad.eqv_trans (v1.congr (hu x)) (hv (u2.fwd x))
theorem homeoEqv_lift {u v : DyadHomeo} (h : HomeoEqv u v) : HomeoEqv (lift u) (lift v) := by
  intro x; unfold lift; dsimp only
  cases Dyad.leb x Dyad.one with | true => exact Dyad.eqv_refl _ | false => exact Dyad.addOne_congr (h _)
theorem homeoEqv_bfBridge {u v : DyadHomeo} (h : HomeoEqv u v) : HomeoEqv (betaFreeBridge u) (betaFreeBridge v) :=
  homeoEqv_comp (homeoEqv_lift h) (homeoEqv_refl _)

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

theorem lift_id_eqv : HomeoEqv (lift id) id := by
  intro x; unfold lift id; dsimp only
  cases Dyad.leb x Dyad.one with | true => exact Dyad.eqv_refl _ | false => exact Dyad.addOne_subOne x

theorem bfBridge_id_eqv_genX : HomeoEqv (betaFreeBridge id) genX := by
  intro x; unfold betaFreeBridge comp; dsimp only; exact genX.congr (lift_id_eqv x)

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

theorem apply_congr (pc : MergedBitPiece) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (pc.apply x) (pc.apply y) :=
  Dyad.eqv_trans (pc.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_congr pc.slope h) (Dyad.eqv_refl _))
    (Dyad.eqv_symm (pc.apply_eqv_std y)))

theorem apply_sub_eqv (pc : MergedBitPiece) (x y : Dyad) :
    Dyad.Eqv (Dyad.sub (pc.apply x) (pc.apply y)) (Dyad.scale2 (Dyad.sub x y) pc.slope) := by
  refine Dyad.eqv_trans (Dyad.sub_congr (pc.apply_eqv_std x) (pc.apply_eqv_std y)) ?_
  exact Dyad.eqv_trans (Dyad.sub_add_cancel_right _ _ pc.offset) (Dyad.eqv_symm (Dyad.scale2_sub_dyad x y pc.slope))

def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop :=
  ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)

/-- Key constructive affine-slope forcing lemma:
    If `pc` is sound for `h`, covers `z`, and `h` has exact affine slope `s` on a left neighborhood `(a, z]`
    with `a < z`, then **`pc.slope = s`** (zero limits, pure constructive midpoint!). -/
theorem sound_piece_slope_eq_of_left_affine {pc : MergedBitPiece} {h : DyadHomeo}
    (hs : pc.Sound h) {a z : Dyad} (hdom : pc.InDom z) (haz : Dyad.Lt a z)
    (haff : ∀ u : Dyad, Dyad.Lt a u → Dyad.Lt u z →
      Dyad.Eqv (Dyad.sub (h.fwd z) (h.fwd u)) (Dyad.scale2 (Dyad.sub z u) s)) :
    pc.slope = s := by
  let l := Dyad.maxD pc.lo a
  have hlz : Dyad.Lt l z := Dyad.lt_maxD_iff.mpr ⟨hdom.1, haz⟩
  let m := Dyad.half (Dyad.add l z)
  rcases Dyad.midpoint_bounds hlz with ⟨hlm, hmz⟩
  have hdom_m : pc.InDom m := by
    refine ⟨Dyad.lt_of_le_of_lt (Dyad.le_maxD_left pc.lo a) hlm, ?_⟩
    cases hhi : pc.hi with
    | none => trivial
    | some u =>
      have hzu : Dyad.Le z u := by have := hdom.2; rw [hhi] at this; exact this
      exact Dyad.le_trans (Dyad.le_of_lt hmz) hzu
  have ham : Dyad.Lt a m := Dyad.lt_of_le_of_lt (Dyad.le_maxD_right pc.lo a) hlm
  have hsub_h : Dyad.Eqv (Dyad.sub (h.fwd z) (h.fwd m)) (Dyad.scale2 (Dyad.sub z m) s) := haff m ham hmz
  have hsub_p : Dyad.Eqv (Dyad.sub (h.fwd z) (h.fwd m)) (Dyad.scale2 (Dyad.sub z m) pc.slope) :=
    Dyad.eqv_trans (Dyad.sub_congr (hs z hdom) (hs m hdom_m)) (pc.apply_sub_eqv z m)
  exact Dyad.scale2_inj_of_pos (Dyad.sub_pos_of_lt hmz) (Dyad.eqv_trans (Dyad.eqv_symm hsub_p) hsub_h)

/-- If `pc` is sound for `h`, covers both `za < zb`, and `(a, b) ⊂ (za, zb)` is an open sub-interval
    where `h` has exact affine slope `s`, then `pc.slope = s`! -/
theorem sound_piece_slope_eq_of_inner_affine {pc : MergedBitPiece} {h : DyadHomeo}
    (hs : pc.Sound h) {za zb a b : Dyad}
    (hda : pc.InDom za) (hdb : pc.InDom zb)
    (hza : Dyad.Le za a) (hab : Dyad.Lt a b) (hbz : Dyad.Le b zb)
    (haff : ∀ u v : Dyad, Dyad.Lt a u → Dyad.Lt u v → Dyad.Lt v b →
      Dyad.Eqv (Dyad.sub (h.fwd v) (h.fwd u)) (Dyad.scale2 (Dyad.sub v u) s)) :
    pc.slope = s := by
  let m1 := Dyad.half (Dyad.add a b)
  rcases Dyad.midpoint_bounds hab with ⟨ham1, hm1b⟩
  let m2 := Dyad.half (Dyad.add m1 b)
  rcases Dyad.midpoint_bounds hm1b with ⟨hm12, hm2b⟩
  have hin : ∀ x, Dyad.Lt a x → Dyad.Lt x b → pc.InDom x := fun x hax hxb => by
    refine ⟨Dyad.lt_of_lt_of_le hda.1 (Dyad.le_trans hza (Dyad.le_of_lt hax)), ?_⟩
    cases hhi : pc.hi with
    | none => trivial
    | some u =>
      have hzu : Dyad.Le zb u := by have := hdb.2; rw [hhi] at this; exact this
      exact Dyad.le_trans (Dyad.le_of_lt hxb) (Dyad.le_trans hbz hzu)
  have hd1 := hin m1 ham1 hm1b
  have hd2 := hin m2 (Dyad.lt_trans ham1 hm12) hm2b
  have hsub_h := haff m1 m2 ham1 hm12 hm2b
  have hsub_p := Dyad.eqv_trans (Dyad.sub_congr (hs m2 hd2) (hs m1 hd1)) (pc.apply_sub_eqv m2 m1)
  exact Dyad.scale2_inj_of_pos (Dyad.sub_pos_of_lt hm12) (Dyad.eqv_trans (Dyad.eqv_symm hsub_p) hsub_h)

def pullbackPt (pc : MergedBitPiece) (y : Dyad) : Dyad :=
  Dyad.scale2Align (Dyad.subAlign y pc.offset) (-pc.slope)

theorem pullbackPt_eqv (pc : MergedBitPiece) (y : Dyad) :
    Dyad.Eqv (pc.pullbackPt y) (Dyad.scale2 (Dyad.sub y pc.offset) (-pc.slope)) :=
  Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_congr _ (Dyad.subAlign_eqv_sub _ _))

theorem lt_apply_iff_pullback_lt (pc : MergedBitPiece) (y x : Dyad) :
    Dyad.Lt y (pc.apply x) ↔ Dyad.Lt (pc.pullbackPt y) x := by
  have h1 := Dyad.lt_congr (Dyad.eqv_refl y) (pc.apply_eqv_std x)
  rw [h1, Dyad.add_lt_iff_lt_sub, ← Dyad.scale2_lt_iff (-pc.slope)]
  exact Dyad.lt_congr (Dyad.eqv_symm (pc.pullbackPt_eqv y)) (Dyad.scale2_scale2_neg x pc.slope)

theorem apply_le_iff_le_pullback (pc : MergedBitPiece) (x y : Dyad) :
    Dyad.Le (pc.apply x) y ↔ Dyad.Le x (pc.pullbackPt y) := by
  have h1 := Dyad.le_congr (pc.apply_eqv_std x) (Dyad.eqv_refl y)
  rw [h1, Dyad.add_le_iff_le_sub, ← Dyad.scale2_le_iff (-pc.slope)]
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
  cases p1.hi <;> cases p2.hi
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
  exact Dyad.eqv_trans (Dyad.eqv_trans hL (Dyad.add_congr (Dyad.eqv_refl _) hoff))
    (Dyad.eqv_symm (Dyad.eqv_trans hR1 (Dyad.eqv_trans hR2 (Dyad.eqv_trans hR3 (Dyad.eqv_trans hR4 hR5)))))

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
  unfold liftPiece InDom; dsimp only; rw [Dyad.lt_maxD_iff]
  have hlo : Dyad.Lt (Dyad.addOne pu.lo) x ↔ Dyad.Lt pu.lo (Dyad.subOne x) := by
    rw [Dyad.lt_congr (Dyad.addOne_eqv_add_one pu.lo) (Dyad.eqv_refl x),
        Dyad.lt_congr (Dyad.eqv_refl pu.lo) (Dyad.subOne_eqv_sub_one x)]
    unfold Dyad.Lt Dyad.add Dyad.sub Dyad.one; dsimp only
    simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]
    rw [Int.add_mul, Int.sub_mul, Int.mul_comm (2 ^ pu.lo.exp : Int) (2 ^ x.exp : Int)]
    exact ⟨fun h => by omega, fun h => by omega⟩
  rw [hlo]
  cases pu.hi with
  | none => exact ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨a, b, trivial⟩, fun ⟨a, b, _⟩ => ⟨⟨a, b⟩, trivial⟩⟩
  | some u =>
    simp only [Option.map_some]
    have hhi : Dyad.Le x (Dyad.addOne u) ↔ Dyad.Le (Dyad.subOne x) u := by
      rw [Dyad.le_congr (Dyad.eqv_refl x) (Dyad.addOne_eqv_add_one u),
          Dyad.le_congr (Dyad.subOne_eqv_sub_one x) (Dyad.eqv_refl u)]
      unfold Dyad.Le Dyad.add Dyad.sub Dyad.one; dsimp only
      simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]
      rw [Int.add_mul, Int.sub_mul, Int.mul_comm (2 ^ u.exp : Int) (2 ^ x.exp : Int)]
      exact ⟨fun h => by omega, fun h => by omega⟩
    rw [hhi]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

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
    Dyad.eqv_trans (Dyad.scale2_congr pu.slope (Dyad.subOne_eqv_sub_one x)) (Dyad.scale2_sub_dyad x Dyad.one pu.slope)
  let hA := Dyad.scale2 x pu.slope; let hB := Dyad.scale2 Dyad.one pu.slope; let hC := pu.offset
  have halg : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub hA hB) hC) Dyad.one)
                       (Dyad.add hA (Dyad.add (Dyad.sub Dyad.one hB) hC)) := by
    have step1 := Dyad.eqv_trans (Dyad.add_assoc (Dyad.sub hA hB) hC Dyad.one)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm hC Dyad.one))
        (Dyad.eqv_symm (Dyad.add_assoc (Dyad.sub hA hB) Dyad.one hC)))
    have step2 : Dyad.Eqv (Dyad.add (Dyad.sub hA hB) Dyad.one) (Dyad.add hA (Dyad.sub Dyad.one hB)) := by
      have pL := Dyad.eqv_trans (Dyad.add_assoc (Dyad.sub hA hB) Dyad.one hB)
        (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm Dyad.one hB))
          (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc (Dyad.sub hA hB) hB Dyad.one))
            (Dyad.add_congr (Dyad.add_sub_cancel hA hB) (Dyad.eqv_refl _))))
      have pR := Dyad.eqv_trans (Dyad.add_assoc hA (Dyad.sub Dyad.one hB) hB)
        (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_sub_cancel Dyad.one hB))
      exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ hB))
        (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_trans pL (Dyad.eqv_symm pR)) (Dyad.eqv_refl hB)) (Dyad.sub_add_cancel _ hB))
    exact Dyad.eqv_trans step1 (Dyad.eqv_trans (Dyad.add_congr step2 (Dyad.eqv_refl hC)) (Dyad.add_assoc _ _ _))
  have hoff : Dyad.Eqv (liftPiece pu).offset (Dyad.add (Dyad.sub Dyad.one (Dyad.scale2 Dyad.one pu.slope)) pu.offset) :=
    Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _)
      (Dyad.add_congr (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _)
        (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2Align_eqv_scale2 _ _))) (Dyad.eqv_refl _))
  exact Dyad.eqv_trans (Dyad.eqv_trans h5 (Dyad.add_congr (Dyad.add_congr hsc (Dyad.eqv_refl _)) (Dyad.eqv_refl _)))
    (Dyad.eqv_trans halg (Dyad.eqv_symm (Dyad.eqv_trans ((liftPiece pu).apply_eqv_std x) (Dyad.add_congr (Dyad.eqv_refl _) hoff))))

def pieceId : MergedBitPiece := ⟨Dyad.zero, none, 0, Dyad.zero⟩
def pieceGenxLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 1, Dyad.zero⟩
def pieceGenxHigh : MergedBitPiece := ⟨Dyad.one, none, 0, Dyad.one⟩
def pieceGenXLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.two, -1, Dyad.zero⟩
def pieceGenXHigh : MergedBitPiece := ⟨Dyad.two, none, 0, Dyad.negOne⟩
def pieceLiftLow : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 0, Dyad.zero⟩
def pieceBFFirewall : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, -1, Dyad.zero⟩

def pieceGenx (x : Dyad) : MergedBitPiece := if Dyad.leb x Dyad.one then pieceGenxLow else pieceGenxHigh
def pieceGenX (x : Dyad) : MergedBitPiece := if Dyad.leb x Dyad.two then pieceGenXLow else pieceGenXHigh

theorem pieceId_sound : pieceId.Sound DyadHomeo.id := fun x _ =>
  Dyad.eqv_symm (Dyad.eqv_trans (pieceId.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x)))
theorem pieceGenxLow_sound : pieceGenxLow.Sound DyadHomeo.genx := fun x hx =>
  Dyad.eqv_trans (DyadHomeo.genx_of_le_one hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_one x))))
theorem pieceGenxHigh_sound : pieceGenxHigh.Sound DyadHomeo.genx := fun x hx =>
  Dyad.eqv_trans (Dyad.eqv_trans (DyadHomeo.genx_of_gt_one hx.1) (Dyad.addOne_eqv_add_one x))
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenxHigh.apply_eqv_std x) (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl _))))
theorem pieceGenXLow_sound : pieceGenXLow.Sound DyadHomeo.genX := fun x hx =>
  Dyad.eqv_trans (DyadHomeo.genX_of_le_two hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))))
theorem pieceGenXHigh_sound : pieceGenXHigh.Sound DyadHomeo.genX := fun x hx => by
  have h3 : Dyad.Eqv (Dyad.subOne x) (Dyad.add x Dyad.negOne) := by
    unfold Dyad.Eqv Dyad.subOne Dyad.add Dyad.negOne; dsimp only
    simp only [Int.pow_zero, Int.mul_one, Int.neg_mul, Int.one_mul, Nat.add_zero, Int.add_neg_eq_sub]
  exact Dyad.eqv_trans (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two hx.1) h3)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceGenXHigh.apply_eqv_std x) (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl _))))
theorem pieceLiftLow_sound (u : DyadHomeo) : pieceLiftLow.Sound (DyadHomeo.lift u) := fun x hx =>
  Dyad.eqv_trans (DyadHomeo.lift_of_le_one u hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceLiftLow.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x))))
theorem pieceBFFirewall_sound (u : DyadHomeo) : pieceBFFirewall.Sound (DyadHomeo.betaFreeBridge u) := fun x hx =>
  Dyad.eqv_trans (DyadHomeo.betaFreeBridge_of_le_one u hx.2)
    (Dyad.eqv_symm (Dyad.eqv_trans (pieceBFFirewall.apply_eqv_std x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x))))

theorem pieceGenx_inDom {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : (pieceGenx x).InDom x := by
  unfold pieceGenx; cases h : Dyad.leb x Dyad.one
  · exact ⟨Dyad.leb_false_iff.mp h, trivial⟩
  · exact ⟨hx, Dyad.leb_true_iff.mp h⟩
theorem pieceGenx_sound (x : Dyad) : (pieceGenx x).Sound DyadHomeo.genx := by
  unfold pieceGenx; cases Dyad.leb x Dyad.one with | false => exact pieceGenxHigh_sound | true => exact pieceGenxLow_sound
theorem pieceGenX_inDom {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : (pieceGenX x).InDom x := by
  unfold pieceGenX; cases h : Dyad.leb x Dyad.two
  · exact ⟨Dyad.leb_false_iff.mp h, trivial⟩
  · exact ⟨hx, Dyad.leb_true_iff.mp h⟩
theorem pieceGenX_sound (x : Dyad) : (pieceGenX x).Sound DyadHomeo.genX := by
  unfold pieceGenX; cases Dyad.leb x Dyad.two with | false => exact pieceGenXHigh_sound | true => exact pieceGenXLow_sound

/-- Exact sound local dyadic/affine interval coalescer: merges two pieces when they share the exact
    same affine law (`slope` and `offset`) AND their domains overlap or touch (`a.lo ≤ b.hi ∧ b.lo ≤ a.hi`). -/
def domainsTouch (a b : MergedBitPiece) : Bool :=
  (match b.hi with | none => true | some ub => Dyad.leb a.lo ub) &&
  (match a.hi with | none => true | some ua => Dyad.leb b.lo ua)

def maxHiOpt : Option Dyad → Option Dyad → Option Dyad
  | none, _ | _, none => none
  | some u1, some u2 => some (Dyad.maxD u1 u2)

def coalescePairSound (a b : MergedBitPiece) : Option MergedBitPiece :=
  if a.slope == b.slope && Dyad.eqb a.offset b.offset && domainsTouch a b then
    some ⟨Dyad.minD a.lo b.lo, maxHiOpt a.hi b.hi, a.slope, a.offset⟩
  else none

theorem coalescePairSound_spec {a b m : MergedBitPiece} (h : coalescePairSound a b = some m) :
    (∀ x, a.InDom x → m.InDom x) ∧
    (∀ x, b.InDom x → m.InDom x) ∧
    (∀ hF : DyadHomeo, a.Sound hF → b.Sound hF → m.Sound hF) := by
  unfold coalescePairSound at h
  cases hc : (a.slope == b.slope && Dyad.eqb a.offset b.offset && domainsTouch a b) with
  | false => rw [hc] at h; simp at h
  | true =>
    rw [hc] at h; simp only [ite_true, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq, Dyad.eqb_true_iff] at hc
    rcases hc with ⟨⟨hsl, hoff⟩, htouch⟩
    unfold domainsTouch at htouch; rw [Bool.and_eq_true] at htouch
    rcases htouch with ⟨ht1, ht2⟩
    have hcovA : ∀ x, a.InDom x → (⟨Dyad.minD a.lo b.lo, maxHiOpt a.hi b.hi, a.slope, a.offset⟩ : MergedBitPiece).InDom x := by
      intro x ⟨hlo, hhi⟩
      refine ⟨Dyad.lt_of_le_of_lt (Dyad.minD_le_left a.lo b.lo) hlo, ?_⟩
      cases ha : a.hi <;> cases hb : b.hi <;> simp [maxHiOpt]
      · rw [ha] at hhi; exact Dyad.le_trans hhi (Dyad.le_maxD_left _ _)
    have hcovB : ∀ x, b.InDom x → (⟨Dyad.minD a.lo b.lo, maxHiOpt a.hi b.hi, a.slope, a.offset⟩ : MergedBitPiece).InDom x := by
      intro x ⟨hlo, hhi⟩
      refine ⟨Dyad.lt_of_le_of_lt (Dyad.minD_le_right a.lo b.lo) hlo, ?_⟩
      cases ha : a.hi <;> cases hb : b.hi <;> simp [maxHiOpt]
      · rw [hb] at hhi; exact Dyad.le_trans hhi (Dyad.le_maxD_right _ _)
    refine ⟨hcovA, hcovB, fun hF hsA hsB x ⟨hlo, hhi⟩ => ?_⟩
    have happB : Dyad.Eqv (b.apply x) ((⟨Dyad.minD a.lo b.lo, maxHiOpt a.hi b.hi, a.slope, a.offset⟩ : MergedBitPiece).apply x) :=
      Dyad.eqv_trans (b.apply_eqv_std x) (Dyad.eqv_trans
        (Dyad.add_congr (by rw [hsl]; exact Dyad.eqv_refl _) (Dyad.eqv_symm hoff))
        (Dyad.eqv_symm (MergedBitPiece.apply_eqv_std _ x)))
    -- Split on whether `a.lo < x` and `x ≤ a.hi`
    cases hcmpA : Dyad.ltb a.lo x with
    | true =>
      have hax : Dyad.Lt a.lo x := Dyad.ltb_true_iff.mp hcmpA
      cases ha : a.hi with
      | none => exact hsA x ⟨hax, by rw [ha]; trivial⟩
      | some ua =>
        cases hxu : Dyad.leb x ua with
        | true => exact hsA x ⟨hax, by rw [ha]; exact Dyad.leb_true_iff.mp hxu⟩
        | false =>
          have huax : Dyad.Lt ua x := Dyad.leb_false_iff.mp hxu
          rw [ha] at ht2
          have hbx : Dyad.Lt b.lo x := Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp ht2) huax
          have hbh : match b.hi with | none => True | some ub => Dyad.Le x ub := by
            cases hb : b.hi with
            | none => trivial
            | some ub =>
              rw [ha, hb] at hhi; simp only [maxHiOpt] at hhi
              unfold Dyad.maxD at hhi
              cases hcmp : Dyad.leb ua ub with
              | true => rw [hcmp] at hhi; exact hhi
              | false =>
                rw [hcmp] at hhi; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le huax hhi))
          exact Dyad.eqv_trans (hsB x ⟨hbx, hbh⟩) happB
    | false =>
      have hxleA : Dyad.Le x a.lo := Dyad.ltb_false_iff.mp hcmpA
      have hbx : Dyad.Lt b.lo x := by
        unfold Dyad.minD at hlo
        cases hcm : Dyad.leb a.lo b.lo with
        | true => rw [hcm] at hlo; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hlo hxleA))
        | false => rw [hcm] at hlo; exact hlo
      have hbh : match b.hi with | none => True | some ub => Dyad.Le x ub := by
        cases hb : b.hi with
        | none => trivial
        | some ub => rw [hb] at ht1; exact Dyad.le_trans hxleA (Dyad.leb_true_iff.mp ht1)
      exact Dyad.eqv_trans (hsB x ⟨hbx, hbh⟩) happB

/-- Exact sound self-trapping test for `FixedGermJump`: returns `true` ONLY when `pc` maps
    `x` strictly back into `pc.InDom` (and satisfies sound self-trapping ray/contraction guard). -/
def canGermJump (pc : MergedBitPiece) (x : Dyad) : Bool :=
  pc.inDomBool x && pc.inDomBool (pc.apply x) &&
  ((pc.hi.isNone && pc.slope == 0 && Dyad.leb Dyad.zero pc.offset) ||
   (Dyad.eqb pc.lo Dyad.zero && pc.slope ≤ 0 && Dyad.eqb pc.offset Dyad.zero) ||
   (pc.slope < 0 && pc.inDomBool (pc.apply pc.lo) &&
    match pc.hi with | none => true | some u => pc.inDomBool (pc.apply u)))

theorem canGermJump_imp_inDom_apply {pc : MergedBitPiece} {x : Dyad}
    (h : canGermJump pc x = true) : pc.InDom (pc.apply x) := by
  unfold canGermJump at h
  simp only [Bool.and_eq_true] at h
  exact (pc.inDomBool_true_iff (pc.apply x)).mp h.1.2

/-- Exact `n`-fold affine power of a self-trapping piece `pc` (computed by repeated squaring!). -/
def powPiece : MergedBitPiece → Nat → MergedBitPiece
  | _, 0 => pieceId
  | pc, 1 => pc
  | pc, n + 1 => comp (powPiece pc n) pc

theorem powPiece_sound (pc : MergedBitPiece) (h : DyadHomeo) (hs : pc.Sound h) :
    ∀ n : Nat, (powPiece pc n).Sound (DyadHomeo.iter h n)
  | 0 => pieceId_sound
  | 1 => by
    intro x hx
    exact Dyad.eqv_trans (hs x hx) (Dyad.eqv_refl _)
  | n + 2 => comp_sound (powPiece_sound pc h hs (n + 1)) hs

end MergedBitPiece

theorem genx_pos {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero (DyadHomeo.genx.fwd x) := by
  unfold DyadHomeo.genx; dsimp only
  cases Dyad.leb x Dyad.one
  · simp only [Bool.false_eq_true, ite_false, Dyad.Lt, Dyad.zero, Dyad.addOne] at hx ⊢
    have := Dyad.pow2_pos_int x.exp; omega
  · simp only [ite_true]
    exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.dbl_eqv_mul2 x))).mp
      (by simp only [Dyad.Lt, Dyad.zero] at hx ⊢; omega)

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
-- Executable `CompDAG`, `CallTree` / Horton-Strahler Order, `evalGateStrahlerLog`,
-- & `evalGateFused` (Exact Coalescing + `FixedGermJump`!)
-- =============================================================================

inductive DAGGate where
  | id | genx | genX | lift (u : Nat) | bfBridge (u : Nat) | nbBridge (u : Nat) | cat (u v : Nat)
  deriving DecidableEq, Repr

def DAGWF (dag : List DAGGate) : Prop :=
  ∀ i : Nat, i < dag.length →
    match dag.getD i .id with
    | .id | .genx | .genX => True
    | .lift u | .bfBridge u | .nbBridge u => u < i
    | .cat u v => u < i ∧ v < i

/-- Strict `BF`-native `OpNet` wire grammar: ONLY `{ .id, .genx, .lift, .bfBridge, .cat }`
    (ZERO `.genX`, ZERO `.nbBridge`, since `.genX = .bfBridge .id`!). -/
def InBFSyntax (dag : List DAGGate) : Prop :=
  ∀ i : Nat, i < dag.length →
    match dag.getD i .id with
    | .id | .genx | .lift _ | .bfBridge _ | .cat _ _ => True
    | .genX | .nbBridge _ => False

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
  intro f1; induction f1 with
  | zero => intro _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ f1' ih =>
    intro f2 v hv h1 h2; cases f2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ f2' =>
      have hg := hwf v hv; unfold evalDAGAux
      cases h : dag.getD v .id with
      | id | genx | genX => rfl
      | lift u | bfBridge u | nbBridge u =>
        rw [h] at hg; dsimp only at hg ⊢; rw [ih f2' u (Nat.lt_trans hg hv) (by omega) (by omega)]
      | cat u w =>
        rw [h] at hg; dsimp only at hg ⊢
        rw [ih f2' u (Nat.lt_trans hg.1 hv) (by omega) (by omega),
            ih f2' w (Nat.lt_trans hg.2 hv) (by omega) (by omega)]

theorem evalDAG_eq_of_lt_fuel {dag : List DAGGate} (hwf : DAGWF dag) {v fuel : Nat}
    (hv : v < dag.length) (hf : v < fuel) : evalDAGAux dag fuel v = evalDAG dag v :=
  evalDAGAux_fuel_irrel hwf fuel (v + 1) v hv hf (Nat.lt_succ_self v)

theorem evalDAG_step_eq {dag : List DAGGate} (hwf : DAGWF dag) {v : Nat} (hv : v < dag.length) :
    evalDAG dag v =
      match dag.getD v .id with
      | .id => DyadHomeo.id
      | .genx => DyadHomeo.genx
      | .genX => DyadHomeo.genX
      | .lift u => DyadHomeo.lift (evalDAG dag u)
      | .bfBridge u => DyadHomeo.betaFreeBridge (evalDAG dag u)
      | .nbBridge u => DyadHomeo.nativeBetaBridge (evalDAG dag u)
      | .cat u w => DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
  have hg := hwf v hv
  conv => lhs; unfold evalDAG evalDAGAux
  cases h : dag.getD v .id with
  | id | genx | genX => rfl
  | lift u | bfBridge u | nbBridge u =>
    rw [h] at hg; dsimp only at hg ⊢; rw [evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hg hv) hg]
  | cat u w =>
    rw [h] at hg; dsimp only at hg ⊢
    rw [evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hg.1 hv) hg.1,
        evalDAG_eq_of_lt_fuel hwf (Nat.lt_trans hg.2 hv) hg.2]

theorem evalDAG_pos {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (fuel v : Nat), v < dag.length → v < fuel →
      ∀ x : Dyad, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero ((evalDAGAux dag fuel v).fwd x) := by
  intro fuel; induction fuel with
  | zero => intro _ _ hf; exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    intro v hv hf x hx; have hg := hwf v hv; unfold evalDAGAux
    cases h : dag.getD v .id with
    | id => exact hx
    | genx => exact genx_pos hx
    | genX => exact genX_pos hx
    | lift u => rw [h] at hg; exact lift_pos (fun y hy => ih u (Nat.lt_trans hg hv) (by omega) y hy) hx
    | bfBridge u => rw [h] at hg; exact genX_pos (lift_pos (fun y hy => ih u (Nat.lt_trans hg hv) (by omega) y hy) hx)
    | nbBridge u => rw [h] at hg; exact ih u (Nat.lt_trans hg hv) (by omega) _ (genX_pos hx)
    | cat u w => rw [h] at hg; exact ih w (Nat.lt_trans hg.2 hv) (by omega) _ (ih u (Nat.lt_trans hg.1 hv) (by omega) x hx)

theorem evalDAG_pos_direct {dag : List DAGGate} (hwf : DAGWF dag) {v : Nat} (hv : v < dag.length)
    {x : Dyad} (hx : Dyad.Lt Dyad.zero x) : Dyad.Lt Dyad.zero ((evalDAG dag v).fwd x) :=
  evalDAG_pos hwf (v + 1) v hv (Nat.lt_succ_self v) x hx

-- Pure binary call trees & Horton-Strahler order
inductive CallTree where
  | leaf
  | node (l r : CallTree)
  deriving DecidableEq, Repr

def strahlerCombine (a b : Nat) : Nat := if a = b then a + 1 else Nat.max a b

def ctHeight : CallTree → Nat
  | .leaf => 0
  | .node l r => 1 + Nat.max (ctHeight l) (ctHeight r)

def ctStrahler : CallTree → Nat
  | .leaf => 0
  | .node l r => strahlerCombine (ctStrahler l) (ctStrahler r)

def ctLeaves : CallTree → Nat
  | .leaf => 1
  | .node l r => ctLeaves l + ctLeaves r

def fullBinaryCallTree : Nat → CallTree
  | 0 => .leaf
  | k + 1 => .node (fullBinaryCallTree k) (fullBinaryCallTree k)

theorem fullBinaryCallTree_spec (k : Nat) :
    ctHeight (fullBinaryCallTree k) = k ∧
    ctStrahler (fullBinaryCallTree k) = k ∧
    ctLeaves (fullBinaryCallTree k) = 2 ^ k := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    rcases ih with ⟨hh, hs, hl⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold fullBinaryCallTree ctHeight; rw [hh]; unfold Nat.max; simp; omega
    · unfold fullBinaryCallTree ctStrahler strahlerCombine; rw [hs]; simp
    · unfold fullBinaryCallTree ctLeaves; rw [hl, Nat.pow_succ]; omega

theorem two_pow_ctStrahler_le_ctLeaves : ∀ T : CallTree, 2 ^ ctStrahler T ≤ ctLeaves T
  | .leaf => Nat.le_refl 1
  | .node l r => by
    have ihl := two_pow_ctStrahler_le_ctLeaves l
    have ihr := two_pow_ctStrahler_le_ctLeaves r
    unfold ctStrahler ctLeaves strahlerCombine
    by_cases heq : ctStrahler l = ctStrahler r
    · simp only [heq, ite_true]; rw [Nat.pow_succ]; rw [heq] at ihl; omega
    · simp only [heq, ite_false]; unfold Nat.max; rw [Nat.max_def]; split <;> omega

inductive LabeledCallTree where
  | leaf (g : Nat)
  | unary (g : Nat) (c : LabeledCallTree)
  | binary (g : Nat) (l r : LabeledCallTree)
  deriving DecidableEq, Repr

def projectGateCallTree (v : Nat) : LabeledCallTree → Option CallTree
  | .leaf g => if g = v then some .leaf else none
  | .unary g c => if g = v then some .leaf else projectGateCallTree v c
  | .binary g l r =>
    if g = v then some .leaf
    else match projectGateCallTree v l, projectGateCallTree v r with
      | none, none => none
      | some tl, none => some tl
      | none, some tr => some tr
      | some tl, some tr => some (.node tl tr)

def strahler1QOpt (v : Nat) : Option LabeledCallTree → Nat
  | none => 0
  | some lt => match projectGateCallTree v lt with | none => 0 | some T => ctStrahler T

def gateLeafCountOpt (v : Nat) : Option LabeledCallTree → Nat
  | none => 0
  | some lt => match projectGateCallTree v lt with | none => 0 | some T => ctLeaves T

-- Cache, sound coalescing insert, distinct-slopes metric, & `evalGateFused`
abbrev DAGCache := Nat → List MergedBitPiece
def emptyCache : DAGCache := fun _ => []

def maxWidth (c : DAGCache) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.max (maxWidth c n) (c n).length

theorem width_le_maxWidth (c : DAGCache) : ∀ (S v : Nat), v < S → (c v).length ≤ maxWidth c S
  | 0, _, hv => by omega
  | n + 1, v, hv => by
    unfold maxWidth
    by_cases h : v = n
    · subst h; exact Nat.le_max_right _ _
    · exact Nat.le_trans (width_le_maxWidth c n v (by omega)) (Nat.le_max_left _ _)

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
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | cons p rest ih =>
    unfold findCoveringPiece
    cases hb : p.inDomBool x with
    | true =>
      simp only [ite_true]
      exact ⟨fun h => (by cases h), fun hall => False.elim (hall p (List.Mem.head _) ((p.inDomBool_true_iff x).mp hb))⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hnp : ¬ p.InDom x := fun hd => by have ht := (p.inDomBool_true_iff x).mpr hd; rw [hb] at ht; cases ht
      rw [ih]
      exact ⟨fun hr pc hm => (by cases hm with | head => exact hnp | tail _ ht => exact hr pc ht),
             fun hall pc hm => hall pc (List.Mem.tail _ hm)⟩

def CacheSound (dag : List DAGGate) (c : DAGCache) : Prop :=
  ∀ v : Nat, v < dag.length → ∀ pc ∈ c v, pc.Sound (evalDAG dag v)

theorem cacheSound_empty (dag : List DAGGate) : CacheSound dag emptyCache := fun _ _ _ h => by cases h

def CacheCovers (c1 c2 : DAGCache) : Prop :=
  ∀ v x, (∃ pc ∈ c1 v, pc.InDom x) → (∃ pc ∈ c2 v, pc.InDom x)

theorem cacheCovers_refl (c : DAGCache) : CacheCovers c c := fun _ _ h => h
theorem cacheCovers_trans {c1 c2 c3 : DAGCache} (h1 : CacheCovers c1 c2) (h2 : CacheCovers c2 c3) :
    CacheCovers c1 c3 := fun v x hx => h2 v x (h1 v x hx)

/-- Coalescing insertion into a piece list: attempts to merge `cur` with any touching equal-affine piece! -/
def coalesceStepList (cur : MergedBitPiece) : List MergedBitPiece → Option (MergedBitPiece × List MergedBitPiece)
  | [] => none
  | ex :: rest =>
    match MergedBitPiece.coalescePairSound cur ex with
    | some m => some (m, rest)
    | none =>
      match coalesceStepList cur rest with
      | none => none
      | some (m, rest') => some (m, ex :: rest')

theorem coalesceStepList_spec {cur : MergedBitPiece} {items : List MergedBitPiece} {m : MergedBitPiece} {rest' : List MergedBitPiece}
    (h : coalesceStepList cur items = some (m, rest')) :
    (∀ hF, cur.Sound hF → (∀ p ∈ items, p.Sound hF) → m.Sound hF ∧ ∀ p ∈ rest', p.Sound hF) ∧
    (∀ x, (cur.InDom x ∨ ∃ p ∈ items, p.InDom x) → (m.InDom x ∨ ∃ p ∈ rest', p.InDom x)) := by
  induction items generalizing rest' with
  | nil => simp [coalesceStepList] at h
  | cons ex tl ih =>
    unfold coalesceStepList at h
    cases hc : MergedBitPiece.coalescePairSound cur ex with
    | some m0 =>
      rw [hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases MergedBitPiece.coalescePairSound_spec hc with ⟨hca, hcb, hcs⟩
      refine ⟨fun hF hsc hall => ⟨hcs hF hsc (hall ex (List.Mem.head _)), fun p hp => hall p (List.Mem.tail _ hp)⟩,
              fun x hx => ?_⟩
      rcases hx with hcx | ⟨p, hp, hpx⟩
      · exact Or.inl (hca x hcx)
      · cases hp with
        | head => exact Or.inl (hcb x hpx)
        | tail _ ht => exact Or.inr ⟨p, ht, hpx⟩
    | none =>
      rw [hc] at h
      cases hr : coalesceStepList cur tl with
      | none => rw [hr] at h; simp at h
      | some pr =>
        rcases pr with ⟨m1, r1⟩
        rw [hr] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases ih hr with ⟨hs, hcov⟩
        refine ⟨fun hF hsc hall => ?_, fun x hx => ?_⟩
        · rcases hs hF hsc (fun p hp => hall p (List.Mem.tail _ hp)) with ⟨hm, hr'⟩
          exact ⟨hm, fun p hp => by cases hp with | head => exact hall ex (List.Mem.head _) | tail _ ht => exact hr' p ht⟩
        · rcases hx with hcx | ⟨p, hp, hpx⟩
          · rcases hcov x (Or.inl hcx) with hmx | ⟨q, hq, hqx⟩
            · exact Or.inl hmx
            · exact Or.inr ⟨q, List.Mem.tail _ hq, hqx⟩
          · cases hp with
            | head => exact Or.inr ⟨ex, List.Mem.head _, hpx⟩
            | tail _ ht =>
              rcases hcov x (Or.inr ⟨p, ht, hpx⟩) with hmx | ⟨q, hq, hqx⟩
              · exact Or.inl hmx
              · exact Or.inr ⟨q, List.Mem.tail _ hq, hqx⟩

def coalesceInsertAux : Nat → MergedBitPiece → List MergedBitPiece → List MergedBitPiece
  | 0, cur, items => cur :: items
  | f + 1, cur, items =>
    match coalesceStepList cur items with
    | none => cur :: items
    | some (m, rest') => coalesceInsertAux f m rest'

theorem coalesceInsertAux_spec :
    ∀ (f : Nat) (cur : MergedBitPiece) (items : List MergedBitPiece),
      (∀ hF, cur.Sound hF → (∀ p ∈ items, p.Sound hF) → ∀ p ∈ coalesceInsertAux f cur items, p.Sound hF) ∧
      (∀ x, (cur.InDom x ∨ ∃ p ∈ items, p.InDom x) → ∃ p ∈ coalesceInsertAux f cur items, p.InDom x)
  | 0, cur, items =>
    ⟨fun _ hsc hall p hp => by cases hp with | head => exact hsc | tail _ ht => exact hall p ht,
     fun x hx => by rcases hx with h | ⟨p, hp, hpx⟩; exact ⟨cur, List.Mem.head _, h⟩; exact ⟨p, List.Mem.tail _ hp, hpx⟩⟩
  | f + 1, cur, items => by
    unfold coalesceInsertAux
    cases hs : coalesceStepList cur items with
    | none =>
      exact ⟨fun _ hsc hall p hp => by cases hp with | head => exact hsc | tail _ ht => exact hall p ht,
             fun x hx => by rcases hx with h | ⟨p, hp, hpx⟩; exact ⟨cur, List.Mem.head _, h⟩; exact ⟨p, List.Mem.tail _ hp, hpx⟩⟩
    | some pr =>
      rcases pr with ⟨m, rest'⟩
      rcases coalesceStepList_spec hs with ⟨hstepS, hstepC⟩
      rcases coalesceInsertAux_spec f m rest' with ⟨ihS, ihC⟩
      exact ⟨fun hF hsc hall => let ⟨hm, hr⟩ := hstepS hF hsc hall; ihS hF hm hr,
             fun x hx => ihC x (hstepC x hx)⟩

def insertPieceFused (enCoal : Bool) (c : DAGCache) (v : Nat) (pc : MergedBitPiece) : DAGCache :=
  fun i => if i = v then (if enCoal then coalesceInsertAux ((c i).length + 1) pc (c i) else pc :: c i) else c i

theorem insertPieceFused_sound {dag : List DAGGate} {c : DAGCache} {v : Nat} {pc : MergedBitPiece} (enCoal : Bool)
    (hc : CacheSound dag c) (hp : pc.Sound (evalDAG dag v)) :
    CacheSound dag (insertPieceFused enCoal c v pc) := by
  intro w hw p hm; unfold insertPieceFused at hm
  by_cases h : w = v
  · subst h; simp only [ite_true] at hm
    cases enCoal with
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_cons] at hm
      rcases hm with rfl | ht; exact hp; exact hc w hw p ht
    | true =>
      simp only [ite_true] at hm
      exact (coalesceInsertAux_spec _ pc (c w)).1 (evalDAG dag w) hp (hc w hw) p hm
  · simp only [h, ite_false] at hm; exact hc w hw p hm

theorem insertPieceFused_covers (enCoal : Bool) (c : DAGCache) (v : Nat) (pc : MergedBitPiece) :
    CacheCovers c (insertPieceFused enCoal c v pc) ∧
    (∀ x, pc.InDom x → ∃ q ∈ insertPieceFused enCoal c v pc v, q.InDom x) := by
  constructor
  · intro w x ⟨q, hq, hqx⟩; unfold insertPieceFused
    by_cases h : w = v
    · subst h; simp only [ite_true]
      cases enCoal with
      | false => exact ⟨q, List.Mem.tail _ hq, hqx⟩
      | true => exact (coalesceInsertAux_spec _ pc (c w)).2 x (Or.inr ⟨q, hq, hqx⟩)
    · simp only [h, ite_false]; exact ⟨q, hq, hqx⟩
  · intro x hx; unfold insertPieceFused; simp only [ite_true]
    cases enCoal with
    | false => exact ⟨pc, List.Mem.head _, hx⟩
    | true => exact (coalesceInsertAux_spec _ pc (c v)).2 x (Or.inl hx)

theorem coalescePairSound_inDom_imp {a b m : MergedBitPiece} (h : MergedBitPiece.coalescePairSound a b = some m)
    {x : Dyad} (hx : m.InDom x) : a.InDom x ∨ b.InDom x := by
  unfold MergedBitPiece.coalescePairSound at h
  cases hc : (a.slope == b.slope && Dyad.eqb a.offset b.offset && MergedBitPiece.domainsTouch a b) with
  | false => rw [hc] at h; simp at h
  | true =>
    rw [hc] at h; simp only [ite_true, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true] at hc
    unfold MergedBitPiece.domainsTouch at hc; rw [Bool.and_eq_true] at hc
    rcases hc.2 with ⟨ht1, ht2⟩
    rcases hx with ⟨hlo, hhi⟩
    cases hcmpA : Dyad.ltb a.lo x with
    | true =>
      have hax : Dyad.Lt a.lo x := Dyad.ltb_true_iff.mp hcmpA
      cases ha : a.hi with
      | none => exact Or.inl ⟨hax, by rw [ha]; trivial⟩
      | some ua =>
        cases hxu : Dyad.leb x ua with
        | true => exact Or.inl ⟨hax, by rw [ha]; exact Dyad.leb_true_iff.mp hxu⟩
        | false =>
          have huax : Dyad.Lt ua x := Dyad.leb_false_iff.mp hxu
          rw [ha] at ht2
          have hbx : Dyad.Lt b.lo x := Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp ht2) huax
          have hbh : match b.hi with | none => True | some ub => Dyad.Le x ub := by
            cases hb : b.hi with
            | none => trivial
            | some ub =>
              rw [ha, hb] at hhi; simp only [MergedBitPiece.maxHiOpt] at hhi
              unfold Dyad.maxD at hhi
              cases hcmp : Dyad.leb ua ub with
              | true => rw [hcmp] at hhi; exact hhi
              | false => rw [hcmp] at hhi; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le huax hhi))
          exact Or.inr ⟨hbx, hbh⟩
    | false =>
      have hxleA : Dyad.Le x a.lo := Dyad.ltb_false_iff.mp hcmpA
      have hbx : Dyad.Lt b.lo x := by
        unfold Dyad.minD at hlo
        cases hcm : Dyad.leb a.lo b.lo with
        | true => rw [hcm] at hlo; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hlo hxleA))
        | false => rw [hcm] at hlo; exact hlo
      have hbh : match b.hi with | none => True | some ub => Dyad.Le x ub := by
        cases hb : b.hi with
        | none => trivial
        | some ub => rw [hb] at ht1; exact Dyad.le_trans hxleA (Dyad.leb_true_iff.mp ht1)
      exact Or.inr ⟨hbx, hbh⟩

theorem coalesceStepList_inDom_imp {cur : MergedBitPiece} {items : List MergedBitPiece}
    {m : MergedBitPiece} {rest' : List MergedBitPiece} (h : coalesceStepList cur items = some (m, rest'))
    {x : Dyad} : (m.InDom x ∨ ∃ p ∈ rest', p.InDom x) → (cur.InDom x ∨ ∃ p ∈ items, p.InDom x) := by
  induction items generalizing rest' with
  | nil => simp [coalesceStepList] at h
  | cons ex tl ih =>
    unfold coalesceStepList at h
    cases hc : MergedBitPiece.coalescePairSound cur ex with
    | some m0 =>
      rw [hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      intro hx; rcases hx with hm | ⟨p, hp, hpx⟩
      · rcases coalescePairSound_inDom_imp hc hm with ha | hb
        · exact Or.inl ha
        · exact Or.inr ⟨ex, List.Mem.head _, hb⟩
      · exact Or.inr ⟨p, List.Mem.tail _ hp, hpx⟩
    | none =>
      rw [hc] at h
      cases hr : coalesceStepList cur tl with
      | none => rw [hr] at h; simp at h
      | some pr =>
        rcases pr with ⟨m1, r1⟩
        rw [hr] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        intro hx; rcases hx with hm | ⟨p, hp, hpx⟩
        · rcases ih hr (Or.inl hm) with ha | ⟨q, hq, hqx⟩
          · exact Or.inl ha
          · exact Or.inr ⟨q, List.Mem.tail _ hq, hqx⟩
        · cases hp with
          | head => exact Or.inr ⟨ex, List.Mem.head _, hpx⟩
          | tail _ ht =>
            rcases ih hr (Or.inr ⟨p, ht, hpx⟩) with ha | ⟨q, hq, hqx⟩
            · exact Or.inl ha
            · exact Or.inr ⟨q, List.Mem.tail _ hq, hqx⟩

theorem coalesceInsertAux_inDom_imp :
    ∀ (f : Nat) (cur : MergedBitPiece) (items : List MergedBitPiece) {x : Dyad},
      (∃ p ∈ coalesceInsertAux f cur items, p.InDom x) → (cur.InDom x ∨ ∃ p ∈ items, p.InDom x)
  | 0, cur, items, _, ⟨p, hp, hpx⟩ => by
    cases hp with | head => exact Or.inl hpx | tail _ ht => exact Or.inr ⟨p, ht, hpx⟩
  | f + 1, cur, items, x, h => by
    unfold coalesceInsertAux at h
    cases hs : coalesceStepList cur items with
    | none =>
      rw [hs] at h; rcases h with ⟨p, hp, hpx⟩
      cases hp with | head => exact Or.inl hpx | tail _ ht => exact Or.inr ⟨p, ht, hpx⟩
    | some pr =>
      rcases pr with ⟨m, rest'⟩; rw [hs] at h
      exact coalesceStepList_inDom_imp hs (coalesceInsertAux_inDom_imp f m rest' h)

theorem insertPieceFused_inDom_imp (enCoal : Bool) (c : DAGCache) (v : Nat) (pc : MergedBitPiece)
    {w : Nat} {x : Dyad} (h : ∃ q ∈ insertPieceFused enCoal c v pc w, q.InDom x) :
    (w = v ∧ pc.InDom x) ∨ ∃ q ∈ c w, q.InDom x := by
  unfold insertPieceFused at h
  by_cases hw : w = v
  · subst hw; simp only [ite_true] at h
    cases enCoal with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      rcases h with ⟨q, hq, hqx⟩
      cases hq with | head => exact Or.inl ⟨rfl, hqx⟩ | tail _ ht => exact Or.inr ⟨q, ht, hqx⟩
    | true =>
      simp only [ite_true] at h
      rcases coalesceInsertAux_inDom_imp _ pc (c w) h with hpc | hex
      · exact Or.inl ⟨rfl, hpc⟩
      · exact Or.inr hex
  · simp only [hw, ite_false] at h; exact Or.inr h

/-- Constructive deduplication of slope lists (0 `Init` internals, 100% transparent). -/
def dedupInts : List Int → List Int
  | [] => []
  | a :: rest => if rest.contains a then dedupInts rest else a :: dedupInts rest

theorem dedupInts_length_le : ∀ xs : List Int, (dedupInts xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | a :: rest => by
    unfold dedupInts; cases rest.contains a
    · simp only [Bool.false_eq_true, ite_false, List.length_cons]
      have h := dedupInts_length_le rest; omega
    · simp only [ite_true, List.length_cons]
      have h := dedupInts_length_le rest; omega

theorem mem_dedupInts_of_mem {x : Int} : ∀ {xs : List Int}, x ∈ xs → x ∈ dedupInts xs
  | [], h => by cases h
  | a :: rest, h => by
    unfold dedupInts
    cases hc : rest.contains a with
    | true =>
      simp only [ite_true]
      cases h with
      | head => exact mem_dedupInts_of_mem (List.contains_iff_mem.mp hc)
      | tail _ ht => exact mem_dedupInts_of_mem ht
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases h with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (mem_dedupInts_of_mem ht)

/-- Distinct-slopes counter on a gate's piece table: even an arbitrary GLOBAL slope-bucket coalescer
    merging all pieces of identical slope MUST retain at least `distinctSlopes tbl` entries! -/
def distinctSlopes (tbl : List MergedBitPiece) : Nat :=
  (dedupInts (tbl.map (·.slope))).length

theorem distinctSlopes_le_length (tbl : List MergedBitPiece) : distinctSlopes tbl ≤ tbl.length := by
  unfold distinctSlopes
  exact Nat.le_trans (dedupInts_length_le (tbl.map (·.slope))) (by rw [List.length_map]; exact Nat.le_refl _)

private def rangeDown : Nat → List Nat
  | 0 => []
  | m + 1 => m :: rangeDown m

private theorem rangeDown_length : ∀ n, (rangeDown n).length = n
  | 0 => rfl
  | m + 1 => by simp only [rangeDown, List.length_cons, rangeDown_length m]

private theorem rangeDown_lt : ∀ n k, k ∈ rangeDown n → k < n
  | 0, _, h => by cases h
  | m + 1, k, h => by
    cases h with
    | head => exact Nat.lt_succ_self m
    | tail _ ht => exact Nat.lt_succ_of_lt (rangeDown_lt m k ht)

private theorem rangeDown_nodup : ∀ n, (rangeDown n).Nodup
  | 0 => List.Pairwise.nil
  | m + 1 =>
    List.Pairwise.cons
      (fun k hk heq => Nat.ne_of_gt (rangeDown_lt m k hk) heq)
      (rangeDown_nodup m)

/-- Pigeonhole lower bound for distinct slopes: if `N` pairwise-distinct target slopes `s 0 .. s (N-1)`
    all appear among `tbl.map (·.slope)`, then `N ≤ distinctSlopes tbl ≤ tbl.length`! -/
theorem distinctSlopes_ge_of_distinct_witnesses (tbl : List MergedBitPiece) (s : Nat → Int) (N : Nat)
    (hinj : ∀ a b, a < N → b < N → s a = s b → a = b)
    (hmem : ∀ i, i < N → ∃ pc ∈ tbl, pc.slope = s i) :
    N ≤ distinctSlopes tbl ∧ N ≤ tbl.length := by
  have hsub : ∀ (ys : List Int) (ks : List Nat),
      ks.Nodup → (∀ k ∈ ks, k < N) → (∀ k ∈ ks, s k ∈ ys) → ks.length ≤ ys.length := by
    intro ys
    induction ys with
    | nil =>
      intro ks _ _ halle
      cases ks with
      | nil => exact Nat.le_refl 0
      | cons a _ => exact False.elim (by cases halle a (List.Mem.head _))
    | cons y rest ih =>
      intro ks hnd hlt halle
      let kept := ks.filter (fun k => decide (s k ≠ y))
      have hdrop : ks.length ≤ kept.length + 1 := by
        have haux : ∀ (ls : List Nat), ls.Nodup → (∀ k ∈ ls, k < N) →
            ls.length ≤ (ls.filter (fun k => decide (s k ≠ y))).length + 1 := by
          intro ls
          induction ls with
          | nil => intro _ _; simp
          | cons a tl iht =>
            intro hnda hlta
            have hnot_a : a ∉ tl := (List.nodup_cons.mp hnda).1
            have hnd_tl : tl.Nodup := (List.nodup_cons.mp hnda).2
            by_cases hsy : s a = y
            · have hkeep_tl : tl.filter (fun k => decide (s k ≠ y)) = tl := by
                apply List.filter_eq_self.mpr; intro b hb
                simp only [decide_eq_true_eq]
                intro hsb
                have heq : a = b := hinj a b (hlta a (List.Mem.head _)) (hlta b (List.Mem.tail _ hb)) (hsy.trans hsb.symm)
                subst heq; exact hnot_a hb
              simp only [List.filter_cons, hsy, ne_eq, not_true_eq_false, decide_false, hkeep_tl, List.length_cons]
              exact Nat.le_refl _
            · have hne : decide (s a ≠ y) = true := decide_eq_true hsy
              have hrec := iht hnd_tl (fun b hb => hlta b (List.Mem.tail _ hb))
              simp only [List.filter_cons, hne, ite_true, List.length_cons]; omega
        exact haux ks hnd hlt
      have hkept_in : ∀ k ∈ kept, s k ∈ rest := by
        intro k hk
        rcases List.mem_filter.mp hk with ⟨hkm, hne⟩
        have hne' : s k ≠ y := of_decide_eq_true hne
        cases halle k hkm with
        | head => exact False.elim (hne' rfl)
        | tail _ ht => exact ht
      have hrec := ih kept (List.Pairwise.filter _ hnd) (fun k hk => hlt k (List.mem_filter.mp hk).1) hkept_in
      simp only [List.length_cons]; omega
  have hd_ge : N ≤ distinctSlopes tbl := by
    unfold distinctSlopes
    have h1 := hsub (dedupInts (tbl.map (·.slope))) (rangeDown N) (rangeDown_nodup N)
      (fun k hk => rangeDown_lt N k hk)
      (fun k hk => by
        rcases hmem k (rangeDown_lt N k hk) with ⟨pc, hpc, hsl⟩
        exact mem_dedupInts_of_mem (hsl ▸ List.mem_map_of_mem hpc))
    rwa [rangeDown_length] at h1
  exact ⟨hd_ge, Nat.le_trans hd_ge (distinctSlopes_le_length tbl)⟩

/-- Squaring chain detector for `FixedGermJump`: counts `v = cat u u` depth! -/
def sqChainDAG (dag : List DAGGate) : Nat → Nat → Nat → Nat × Nat
  | 0, v, s => (v, s)
  | f + 1, v, s =>
    match dag.getD v .id with
    | .cat u w => if u = w then sqChainDAG dag f u (s + 1) else (v, s)
    | _ => (v, s)

theorem sqChainDAG_spec {dag : List DAGGate} (hwf : DAGWF dag) :
    ∀ (f v s : Nat), v < dag.length →
      let res := sqChainDAG dag f v s
      res.1 < dag.length ∧ res.1 ≤ v ∧ s ≤ res.2 ∧
      HomeoEqv (evalDAG dag v) (DyadHomeo.iter (evalDAG dag res.1) (2 ^ (res.2 - s))) := by
  intro f; induction f with
  | zero =>
    intro v s hv; dsimp only [sqChainDAG]
    refine ⟨hv, Nat.le_refl v, Nat.le_refl s, ?_⟩
    rw [Nat.sub_self, Nat.pow_zero]
    intro x; exact Dyad.eqv_refl _
  | succ f' ih =>
    intro v s hv; unfold sqChainDAG
    have hg := hwf v hv
    cases h : dag.getD v .id with
    | cat u w =>
      rw [h] at hg; dsimp only at hg ⊢
      by_cases huw : u = w
      · subst huw; simp only [ite_true]
        rcases ih u (s + 1) (Nat.lt_trans hg.1 hv) with ⟨hlt, hle, hsle, heqv⟩
        refine ⟨hlt, Nat.le_trans hle (Nat.le_of_lt hg.1), by omega, ?_⟩
        have hstep : evalDAG dag v = DyadHomeo.comp (evalDAG dag u) (evalDAG dag u) := by
          rw [evalDAG_step_eq hwf hv, h]
        have hpow : 2 ^ ((sqChainDAG dag f' u (s + 1)).2 - s) =
                    2 ^ ((sqChainDAG dag f' u (s + 1)).2 - (s + 1)) +
                    2 ^ ((sqChainDAG dag f' u (s + 1)).2 - (s + 1)) := by
          have hexp : (sqChainDAG dag f' u (s + 1)).2 - s = ((sqChainDAG dag f' u (s + 1)).2 - (s + 1)) + 1 := by omega
          rw [hexp, Nat.pow_succ]; omega
        rw [hstep, hpow]
        exact DyadHomeo.homeoEqv_trans (DyadHomeo.homeoEqv_comp heqv heqv)
          (DyadHomeo.homeoEqv_symm (DyadHomeo.iter_add _ _ _))
      · simp only [huw, ite_false]
        refine ⟨hv, Nat.le_refl v, Nat.le_refl s, ?_⟩
        rw [Nat.sub_self, Nat.pow_zero]; intro x; exact Dyad.eqv_refl _
    | id | genx | genX | lift _ | bfBridge _ | nbBridge _ =>
      refine ⟨hv, Nat.le_refl v, Nat.le_refl s, ?_⟩
      rw [Nat.sub_self, Nat.pow_zero]; intro x; exact Dyad.eqv_refl _

structure FusedEvalRes where
  piece  : MergedBitPiece
  out    : Dyad
  cache  : DAGCache
  tree   : Option LabeledCallTree
  misses : Nat

/-- Exact `FusedDetLCRangeTable` `CompDAG` evaluator with toggleable local dyadic/affine coalescing
    (`enCoal`) AND toggleable squaring-chain `FixedGermJump` (`enGJ`), plus exact `LabeledCallTree`! -/
def evalGateFused (dag : List DAGGate) (enCoal enGJ : Bool) :
    Nat → DAGCache → Nat → Dyad → FusedEvalRes
  | 0, c, _, x => ⟨MergedBitPiece.pieceId, x, c, none, 0⟩
  | fuel + 1, c, v, x =>
    match findCoveringPiece (c v) x with
    | some pc => ⟨pc, pc.apply x, c, none, 0⟩
    | none =>
      -- Optional `FixedGermJump` on squaring chains of depth >= 2
      let gjOpt : Option FusedEvalRes :=
        if enGJ then
          let sq := sqChainDAG dag (v + 1) v 0
          if 2 ≤ sq.2 then
            let rb := evalGateFused dag enCoal enGJ fuel c sq.1 x
            if rb.piece.canGermJump x then
              let jpc := MergedBitPiece.powPiece rb.piece (2 ^ sq.2)
              if jpc.inDomBool x then
                let t := match rb.tree with | none => LabeledCallTree.leaf v | some tb => LabeledCallTree.unary v tb
                some (⟨jpc, jpc.apply x, insertPieceFused enCoal rb.cache v jpc, some t, rb.misses + 1⟩ : FusedEvalRes)
              else none
            else none
          else none
        else none
      match gjOpt with
      | some res => res
      | none =>
        match dag.getD v .id with
        | .id =>
          let pc := MergedBitPiece.pieceId
          ⟨pc, pc.apply x, insertPieceFused enCoal c v pc, some (.leaf v), 1⟩
        | .genx =>
          let pc := MergedBitPiece.pieceGenx x
          ⟨pc, pc.apply x, insertPieceFused enCoal c v pc, some (.leaf v), 1⟩
        | .genX =>
          let pc := MergedBitPiece.pieceGenX x
          ⟨pc, pc.apply x, insertPieceFused enCoal c v pc, some (.leaf v), 1⟩
        | .lift u =>
          if Dyad.leb x Dyad.one then
            let pc := MergedBitPiece.pieceLiftLow
            ⟨pc, pc.apply x, insertPieceFused enCoal c v pc, some (.leaf v), 1⟩
          else
            let r1 := evalGateFused dag enCoal enGJ fuel c u (Dyad.subOne x)
            let pc := MergedBitPiece.liftPiece r1.piece
            let t := match r1.tree with | none => LabeledCallTree.leaf v | some t1 => LabeledCallTree.unary v t1
            ⟨pc, pc.apply x, insertPieceFused enCoal r1.cache v pc, some t, r1.misses + 1⟩
        | .bfBridge u =>
          if Dyad.leb x Dyad.one then
            let pc := MergedBitPiece.pieceBFFirewall
            ⟨pc, pc.apply x, insertPieceFused enCoal c v pc, some (.leaf v), 1⟩
          else
            let r1 := evalGateFused dag enCoal enGJ fuel c u (Dyad.subOne x)
            let pLift := MergedBitPiece.liftPiece r1.piece
            let pX := MergedBitPiece.pieceGenX (pLift.apply x)
            let pc := MergedBitPiece.comp pLift pX
            let t := match r1.tree with | none => LabeledCallTree.leaf v | some t1 => LabeledCallTree.unary v t1
            ⟨pc, pc.apply x, insertPieceFused enCoal r1.cache v pc, some t, r1.misses + 1⟩
        | .nbBridge u =>
          let pX := MergedBitPiece.pieceGenX x
          let r1 := evalGateFused dag enCoal enGJ fuel c u (pX.apply x)
          let pc := MergedBitPiece.comp pX r1.piece
          let t := match r1.tree with | none => LabeledCallTree.leaf v | some t1 => LabeledCallTree.unary v t1
          ⟨pc, pc.apply x, insertPieceFused enCoal r1.cache v pc, some t, r1.misses + 1⟩
        | .cat u w =>
          let r1 := evalGateFused dag enCoal enGJ fuel c u x
          let r2 := evalGateFused dag enCoal enGJ fuel r1.cache w r1.out
          let pc := MergedBitPiece.comp r1.piece r2.piece
          let t := match r1.tree, r2.tree with
            | none, none => LabeledCallTree.leaf v
            | some t1, none => LabeledCallTree.unary v t1
            | none, some t2 => LabeledCallTree.unary v t2
            | some t1, some t2 => LabeledCallTree.binary v t1 t2
          ⟨pc, pc.apply x, insertPieceFused enCoal r2.cache v pc, some t, r1.misses + r2.misses + 1⟩

/-- Unconditional soundness, coverage preservation, & topological gate preservation of `evalGateFused`
    for ALL `(enCoal, enGJ) : Bool × Bool`! -/
theorem evalGateFused_spec {dag : List DAGGate} (hwf : DAGWF dag) (enCoal enGJ : Bool) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad),
      v < dag.length → v < fuel → Dyad.Lt Dyad.zero x → CacheSound dag c →
      let r := evalGateFused dag enCoal enGJ fuel c v x
      r.piece.Sound (evalDAG dag v) ∧
      r.piece.InDom x ∧
      Dyad.Eqv r.out ((evalDAG dag v).fwd x) ∧
      CacheSound dag r.cache ∧
      CacheCovers c r.cache ∧
      (∀ u, v < u → r.cache u = c u) ∧
      (∃ q ∈ r.cache v, q.InDom x) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hf; exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    intro c v x hv hf hx hcs
    have hgate := hwf v hv
    unfold evalGateFused; dsimp only
    cases hfind : findCoveringPiece (c v) x with
    | some pc =>
      rcases findCoveringPiece_spec hfind with ⟨hmem, hdom⟩
      have hps := hcs v hv pc hmem
      exact ⟨hps, hdom, Dyad.eqv_symm (hps x hdom), hcs, cacheCovers_refl c, fun _ _ => rfl, ⟨pc, hmem, hdom⟩⟩
    | none =>
      dsimp only
      -- Handle `gjOpt` branch cleanly by splitting on whether it returns `some res` or `none`
      have hgj_branch : ∀ (res : FusedEvalRes),
          (if enGJ then
            let sq := sqChainDAG dag (v + 1) v 0
            if 2 ≤ sq.2 then
              let rb := evalGateFused dag enCoal enGJ f c sq.1 x
              if rb.piece.canGermJump x then
                let jpc := MergedBitPiece.powPiece rb.piece (2 ^ sq.2)
                if jpc.inDomBool x then
                  let t := match rb.tree with | none => LabeledCallTree.leaf v | some tb => LabeledCallTree.unary v tb
                  some (⟨jpc, jpc.apply x, insertPieceFused enCoal rb.cache v jpc, some t, rb.misses + 1⟩ : FusedEvalRes)
                else none
              else none
            else none
          else none) = some res →
          res.piece.Sound (evalDAG dag v) ∧ res.piece.InDom x ∧ Dyad.Eqv res.out ((evalDAG dag v).fwd x) ∧
          CacheSound dag res.cache ∧ CacheCovers c res.cache ∧ (∀ u, v < u → res.cache u = c u) ∧ (∃ q ∈ res.cache v, q.InDom x) := by
        intro res hgj
        cases enGJ with
        | false => rw [if_neg (by decide)] at hgj; cases hgj
        | true =>
          rw [if_pos rfl] at hgj
          let sq := sqChainDAG dag (v + 1) v 0
          rcases sqChainDAG_spec hwf (v + 1) v 0 hv with ⟨hsq_lt, hsq_le, _, hsq_eqv⟩
          by_cases h2 : 2 ≤ sq.2
          · rw [if_pos h2] at hgj
            have hsq_strict : sq.1 < v := by
              have hneq : sq.1 ≠ v := by
                intro heq
                have hgt : sq.2 = 0 ∨ sq.1 < v := by
                  have h0 : ∀ (ff vv ss : Nat), vv < dag.length → (sqChainDAG dag ff vv ss).2 = ss ∨ (sqChainDAG dag ff vv ss).1 < vv := by
                    intro ff; induction ff with
                    | zero => intro _ _ _; exact Or.inl rfl
                    | succ f' ihf =>
                      intro vv ss hvv; unfold sqChainDAG
                      have hgv := hwf vv hvv
                      cases hdg : dag.getD vv .id with
                      | cat u w =>
                        rw [hdg] at hgv; dsimp only at hgv ⊢
                        by_cases huw : u = w
                        · subst huw; rw [if_pos rfl]
                          have h1 := (sqChainDAG_spec hwf f' u (ss + 1) (Nat.lt_trans hgv.1 hvv)).2.1
                          exact Or.inr (Nat.lt_of_le_of_lt h1 hgv.1)
                        · rw [if_neg huw]; exact Or.inl rfl
                      | id | genx | genX | lift _ | bfBridge _ | nbBridge _ => exact Or.inl rfl
                  exact h0 (v + 1) v 0 hv
                rcases hgt with h0 | hlt
                · omega
                · omega
              dsimp only [sq] at hneq ⊢; omega
            have hrb := ih c sq.1 x hsq_lt (by omega) hx hcs
            let rb := evalGateFused dag enCoal true f c sq.1 x
            cases hcj : rb.piece.canGermJump x with
            | false =>
              dsimp only [rb] at hcj; rw [if_neg (by rw [hcj]; decide)] at hgj; cases hgj
            | true =>
              dsimp only [rb] at hcj; rw [if_pos hcj] at hgj
              let jpc := MergedBitPiece.powPiece rb.piece (2 ^ sq.2)
              cases hjd : jpc.inDomBool x with
              | false =>
                dsimp only [jpc, rb] at hjd; rw [if_neg (by rw [hjd]; decide)] at hgj; cases hgj
              | true =>
                dsimp only [jpc, rb] at hjd; rw [if_pos hjd] at hgj
                injection hgj with hgj; subst hgj
                have hjs_iter : jpc.Sound (DyadHomeo.iter (evalDAG dag sq.1) (2 ^ sq.2)) :=
                  MergedBitPiece.powPiece_sound rb.piece (evalDAG dag sq.1) hrb.1 (2 ^ sq.2)
                have hjs : jpc.Sound (evalDAG dag v) := fun y hy => by
                  have h1 := hsq_eqv y; rw [Nat.sub_zero] at h1
                  exact Dyad.eqv_trans h1 (hjs_iter y hy)
                have hjdom : jpc.InDom x := (jpc.inDomBool_true_iff x).mp hjd
                have hcov := insertPieceFused_covers enCoal rb.cache v jpc
                refine ⟨hjs, hjdom, Dyad.eqv_symm (hjs x hjdom),
                        insertPieceFused_sound enCoal hrb.2.2.2.1 hjs,
                        cacheCovers_trans hrb.2.2.2.2.1 hcov.1,
                        fun u hu => by
                          dsimp only; unfold insertPieceFused; rw [if_neg (by omega : u ≠ v)]
                          exact hrb.2.2.2.2.2.1 u (by omega),
                        hcov.2 x hjdom⟩
          · rw [if_neg h2] at hgj; cases hgj
      split
      · rename_i res hgj; exact hgj_branch res hgj
      · rename_i _
        have hstep_eval := evalDAG_step_eq hwf hv
        cases hg : dag.getD v .id with
        | id =>
          rw [hg] at hstep_eval; dsimp only; rw [hstep_eval]
          have hcov := insertPieceFused_covers enCoal c v MergedBitPiece.pieceId
          have hdom : MergedBitPiece.pieceId.InDom x := ⟨hx, trivial⟩
          exact ⟨MergedBitPiece.pieceId_sound, hdom, Dyad.eqv_symm (MergedBitPiece.pieceId_sound x hdom),
                 insertPieceFused_sound enCoal hcs (by rw [hstep_eval]; exact MergedBitPiece.pieceId_sound),
                 hcov.1, fun u hu => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2 x hdom⟩
        | genx =>
          rw [hg] at hstep_eval; dsimp only; rw [hstep_eval]
          have hdom := MergedBitPiece.pieceGenx_inDom hx
          have hs := MergedBitPiece.pieceGenx_sound x
          have hcov := insertPieceFused_covers enCoal c v (MergedBitPiece.pieceGenx x)
          exact ⟨hs, hdom, Dyad.eqv_symm (hs x hdom),
                 insertPieceFused_sound enCoal hcs (by rw [hstep_eval]; exact hs),
                 hcov.1, fun u hu => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2 x hdom⟩
        | genX =>
          rw [hg] at hstep_eval; dsimp only; rw [hstep_eval]
          have hdom := MergedBitPiece.pieceGenX_inDom hx
          have hs := MergedBitPiece.pieceGenX_sound x
          have hcov := insertPieceFused_covers enCoal c v (MergedBitPiece.pieceGenX x)
          exact ⟨hs, hdom, Dyad.eqv_symm (hs x hdom),
                 insertPieceFused_sound enCoal hcs (by rw [hstep_eval]; exact hs),
                 hcov.1, fun u hu => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2 x hdom⟩
        | lift u =>
          rw [hg] at hgate hstep_eval; dsimp only at hgate hstep_eval ⊢
          cases hle : Dyad.leb x Dyad.one with
          | true =>
            simp only [ite_true]; rw [hstep_eval]
            have hdom : MergedBitPiece.pieceLiftLow.InDom x := ⟨hx, Dyad.leb_true_iff.mp hle⟩
            have hs := MergedBitPiece.pieceLiftLow_sound (evalDAG dag u)
            have hcov := insertPieceFused_covers enCoal c v MergedBitPiece.pieceLiftLow
            exact ⟨hs, hdom, Dyad.eqv_symm (hs x hdom),
                   insertPieceFused_sound enCoal hcs (by rw [hstep_eval]; exact hs),
                   hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2 x hdom⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            have hx1 := Dyad.leb_false_iff.mp hle
            have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
              unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
            have hr1 := ih c u (Dyad.subOne x) (Nat.lt_trans hgate hv) (by omega) hsub_pos hcs
            have hs : (MergedBitPiece.liftPiece (evalGateFused dag enCoal enGJ f c u (Dyad.subOne x)).piece).Sound (evalDAG dag v) := by
              rw [hstep_eval]; exact MergedBitPiece.liftPiece_sound hr1.1
            have hdom := (MergedBitPiece.liftPiece_inDom_iff _ x).mpr ⟨hx1, hr1.2.1⟩
            have hcov := insertPieceFused_covers enCoal (evalGateFused dag enCoal enGJ f c u (Dyad.subOne x)).cache v
              (MergedBitPiece.liftPiece (evalGateFused dag enCoal enGJ f c u (Dyad.subOne x)).piece)
            exact ⟨hs, hdom, Dyad.eqv_symm (hs x hdom),
                   insertPieceFused_sound enCoal hr1.2.2.2.1 hs,
                   cacheCovers_trans hr1.2.2.2.2.1 hcov.1,
                   fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)]; exact hr1.2.2.2.2.2.1 w (by omega),
                   hcov.2 x hdom⟩
        | bfBridge u =>
          rw [hg] at hgate hstep_eval; dsimp only at hgate hstep_eval ⊢
          cases hle : Dyad.leb x Dyad.one with
          | true =>
            simp only [ite_true]; rw [hstep_eval]
            have hdom : MergedBitPiece.pieceBFFirewall.InDom x := ⟨hx, Dyad.leb_true_iff.mp hle⟩
            have hs := MergedBitPiece.pieceBFFirewall_sound (evalDAG dag u)
            have hcov := insertPieceFused_covers enCoal c v MergedBitPiece.pieceBFFirewall
            exact ⟨hs, hdom, Dyad.eqv_symm (hs x hdom),
                   insertPieceFused_sound enCoal hcs (by rw [hstep_eval]; exact hs),
                   hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2 x hdom⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            have hx1 := Dyad.leb_false_iff.mp hle
            have hsub_pos : Dyad.Lt Dyad.zero (Dyad.subOne x) := by
              unfold Dyad.Lt Dyad.one at hx1; unfold Dyad.Lt Dyad.zero Dyad.subOne; dsimp only at hx1 ⊢; omega
            have hr1 := ih c u (Dyad.subOne x) (Nat.lt_trans hgate hv) (by omega) hsub_pos hcs
            let r1 := evalGateFused dag enCoal enGJ f c u (Dyad.subOne x)
            let pL := MergedBitPiece.liftPiece r1.piece
            have hsL : pL.Sound (DyadHomeo.lift (evalDAG dag u)) := MergedBitPiece.liftPiece_sound hr1.1
            have hdL : pL.InDom x := (MergedBitPiece.liftPiece_inDom_iff r1.piece x).mpr ⟨hx1, hr1.2.1⟩
            have hz_pos : Dyad.Lt Dyad.zero (pL.apply x) :=
              (Dyad.lt_congr (Dyad.eqv_refl _) (hsL x hdL)).mp
                (lift_pos (fun y hy => evalDAG_pos_direct hwf (Nat.lt_trans hgate hv) hy) hx)
            have hs : (MergedBitPiece.comp pL (MergedBitPiece.pieceGenX (pL.apply x))).Sound (evalDAG dag v) := by
              rw [hstep_eval]; exact MergedBitPiece.comp_sound hsL (MergedBitPiece.pieceGenX_sound _)
            have hdom := (MergedBitPiece.comp_inDom_iff pL _ x).mpr ⟨hdL, MergedBitPiece.pieceGenX_inDom hz_pos⟩
            have hcov := insertPieceFused_covers enCoal r1.cache v (MergedBitPiece.comp pL (MergedBitPiece.pieceGenX (pL.apply x)))
            exact ⟨hs, hdom, Dyad.eqv_symm (hs x hdom),
                   insertPieceFused_sound enCoal hr1.2.2.2.1 hs,
                   cacheCovers_trans hr1.2.2.2.2.1 hcov.1,
                   fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)]; exact hr1.2.2.2.2.2.1 w (by omega),
                   hcov.2 x hdom⟩
        | nbBridge u =>
          rw [hg] at hgate hstep_eval; dsimp only at hgate hstep_eval ⊢
          let pX := MergedBitPiece.pieceGenX x
          have hdX := MergedBitPiece.pieceGenX_inDom hx
          have hsX := MergedBitPiece.pieceGenX_sound x
          have hy_pos : Dyad.Lt Dyad.zero (pX.apply x) :=
            (Dyad.lt_congr (Dyad.eqv_refl _) (hsX x hdX)).mp (genX_pos hx)
          have hr1 := ih c u (pX.apply x) (Nat.lt_trans hgate hv) (by omega) hy_pos hcs
          have hs : (MergedBitPiece.comp pX (evalGateFused dag enCoal enGJ f c u (pX.apply x)).piece).Sound (evalDAG dag v) := by
            rw [hstep_eval]; exact MergedBitPiece.comp_sound hsX hr1.1
          have hdom := (MergedBitPiece.comp_inDom_iff pX _ x).mpr ⟨hdX, hr1.2.1⟩
          have hcov := insertPieceFused_covers enCoal (evalGateFused dag enCoal enGJ f c u (pX.apply x)).cache v
            (MergedBitPiece.comp pX (evalGateFused dag enCoal enGJ f c u (pX.apply x)).piece)
          exact ⟨hs, hdom, Dyad.eqv_symm (hs x hdom),
                 insertPieceFused_sound enCoal hr1.2.2.2.1 hs,
                 cacheCovers_trans hr1.2.2.2.2.1 hcov.1,
                 fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)]; exact hr1.2.2.2.2.2.1 w (by omega),
                 hcov.2 x hdom⟩
        | cat u w =>
          rw [hg] at hgate hstep_eval; dsimp only at hgate hstep_eval ⊢
          have hr1 := ih c u x (Nat.lt_trans hgate.1 hv) (by omega) hx hcs
          let r1 := evalGateFused dag enCoal enGJ f c u x
          have hy1_pos : Dyad.Lt Dyad.zero r1.out :=
            (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hr1.2.2.1)).mp (evalDAG_pos_direct hwf (Nat.lt_trans hgate.1 hv) hx)
          have hr2 := ih r1.cache w r1.out (Nat.lt_trans hgate.2 hv) (by omega) hy1_pos hr1.2.2.2.1
          let r2 := evalGateFused dag enCoal enGJ f r1.cache w r1.out
          have hs : (MergedBitPiece.comp r1.piece r2.piece).Sound (evalDAG dag v) := by
            rw [hstep_eval]; exact MergedBitPiece.comp_sound hr1.1 hr2.1
          have hr1_app : Dyad.Eqv (r1.piece.apply x) r1.out :=
            Dyad.eqv_trans (Dyad.eqv_symm (hr1.1 x hr1.2.1)) (Dyad.eqv_symm hr1.2.2.1)
          have hdom := (MergedBitPiece.comp_inDom_iff r1.piece r2.piece x).mpr
            ⟨hr1.2.1, (r2.piece.inDom_congr hr1_app).mpr hr2.2.1⟩
          have hcov := insertPieceFused_covers enCoal r2.cache v (MergedBitPiece.comp r1.piece r2.piece)
          exact ⟨hs, hdom, Dyad.eqv_symm (hs x hdom),
                 insertPieceFused_sound enCoal hr2.2.2.2.1 hs,
                 cacheCovers_trans hr1.2.2.2.2.1 (cacheCovers_trans hr2.2.2.2.2.1 hcov.1),
                 fun z hz => by
                   unfold insertPieceFused; rw [if_neg (by omega)]
                   rw [hr2.2.2.2.2.2.1 z (by omega), hr1.2.2.2.2.2.1 z (by omega)],
                 hcov.2 x hdom⟩

/-- If a gate `v < target` is evaluated, `target` NEVER appears in the resulting `LabeledCallTree`! -/
theorem evalGateFused_tree_gt_none {dag : List DAGGate} (hwf : DAGWF dag) (enCoal enGJ : Bool) :
    ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad) (target : Nat),
      v < dag.length → v < fuel → v < target →
      ∀ lt, (evalGateFused dag enCoal enGJ fuel c v x).tree = some lt →
        projectGateCallTree target lt = none := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ hf; omega
  | succ f ih =>
    intro c v x target hv hf hlt lt htree
    have hgate := hwf v hv
    unfold evalGateFused at htree; dsimp only at htree
    cases hfind : findCoveringPiece (c v) x with
    | some pc => rw [hfind] at htree; simp at htree
    | none =>
      rw [hfind] at htree; dsimp only at htree
      split at htree
      · rename_i res hgj
        cases enGJ with
        | false => rw [if_neg (by decide)] at hgj; cases hgj
        | true =>
          rw [if_pos rfl] at hgj
          let sq := sqChainDAG dag (v + 1) v 0
          rcases sqChainDAG_spec hwf (v + 1) v 0 hv with ⟨hsq_lt, hsq_le, _, _⟩
          by_cases h2 : 2 ≤ sq.2
          · rw [if_pos h2] at hgj
            have hsq_strict : sq.1 < v := by
              dsimp only [sq] at h2 ⊢
              have h0 : ∀ (ff vv ss : Nat), vv < dag.length → (sqChainDAG dag ff vv ss).2 = ss ∨ (sqChainDAG dag ff vv ss).1 < vv := by
                intro ff; induction ff with
                | zero => intro _ _ _; exact Or.inl rfl
                | succ f' ihf =>
                  intro vv ss hvv; unfold sqChainDAG; have hgv := hwf vv hvv
                  cases hdg : dag.getD vv .id with
                  | cat u w =>
                    rw [hdg] at hgv; dsimp only at hgv ⊢
                    by_cases huw : u = w
                    · subst huw; rw [if_pos rfl]
                      exact Or.inr (Nat.lt_of_le_of_lt (sqChainDAG_spec hwf f' u (ss + 1) (Nat.lt_trans hgv.1 hvv)).2.1 hgv.1)
                    · rw [if_neg huw]; exact Or.inl rfl
                  | id | genx | genX | lift _ | bfBridge _ | nbBridge _ => exact Or.inl rfl
              rcases h0 (v + 1) v 0 hv with h0 | hlt0 <;> omega
            cases hcj : (evalGateFused dag enCoal true f c sq.1 x).piece.canGermJump x with
            | false => rw [if_neg (by rw [hcj]; decide)] at hgj; cases hgj
            | true =>
              rw [if_pos hcj] at hgj
              cases hjd : ((evalGateFused dag enCoal true f c sq.1 x).piece.powPiece (2 ^ sq.2)).inDomBool x with
              | false => rw [if_neg (by rw [hjd]; decide)] at hgj; cases hgj
              | true =>
                rw [if_pos hjd] at hgj; injection hgj with hgj; subst hgj
                dsimp only at htree; injection htree with htree; subst htree
                cases hbt : (evalGateFused dag enCoal true f c sq.1 x).tree with
                | none => unfold projectGateCallTree; rw [if_neg (by omega)]
                | some tb =>
                  unfold projectGateCallTree; rw [if_neg (by omega)]
                  exact ih c sq.1 x target hsq_lt (by omega) (by omega) tb hbt
          · rw [if_neg h2] at hgj; cases hgj
      · rename_i _
        cases hg : dag.getD v .id with
        | id | genx | genX =>
          rw [hg] at htree; dsimp only at htree; injection htree with htree; subst htree
          unfold projectGateCallTree; rw [if_neg (by omega)]
        | lift u =>
          rw [hg] at hgate htree; dsimp only at hgate htree
          cases hle : Dyad.leb x Dyad.one with
          | true =>
            rw [hle] at htree; simp only [ite_true, Option.some.injEq] at htree; subst htree
            unfold projectGateCallTree; rw [if_neg (by omega)]
          | false =>
            rw [hle] at htree; simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at htree; subst htree
            cases ht1 : (evalGateFused dag enCoal enGJ f c u (Dyad.subOne x)).tree with
            | none => unfold projectGateCallTree; rw [if_neg (by omega)]
            | some t1 =>
              unfold projectGateCallTree; rw [if_neg (by omega)]
              exact ih c u (Dyad.subOne x) target (Nat.lt_trans hgate hv) (by omega) (by omega) t1 ht1
        | bfBridge u =>
          rw [hg] at hgate htree; dsimp only at hgate htree
          cases hle : Dyad.leb x Dyad.one with
          | true =>
            rw [hle] at htree; simp only [ite_true, Option.some.injEq] at htree; subst htree
            unfold projectGateCallTree; rw [if_neg (by omega)]
          | false =>
            rw [hle] at htree; simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at htree; subst htree
            cases ht1 : (evalGateFused dag enCoal enGJ f c u (Dyad.subOne x)).tree with
            | none => unfold projectGateCallTree; rw [if_neg (by omega)]
            | some t1 =>
              unfold projectGateCallTree; rw [if_neg (by omega)]
              exact ih c u (Dyad.subOne x) target (Nat.lt_trans hgate hv) (by omega) (by omega) t1 ht1
        | nbBridge u =>
          rw [hg] at hgate htree; dsimp only at hgate htree; injection htree with htree; subst htree
          cases ht1 : (evalGateFused dag enCoal enGJ f c u ((MergedBitPiece.pieceGenX x).apply x)).tree with
          | none => unfold projectGateCallTree; rw [if_neg (by omega)]
          | some t1 =>
            unfold projectGateCallTree; rw [if_neg (by omega)]
            exact ih c u _ target (Nat.lt_trans hgate hv) (by omega) (by omega) t1 ht1
        | cat u w =>
          rw [hg] at hgate htree; dsimp only at hgate htree; injection htree with htree; subst htree
          cases ht1 : (evalGateFused dag enCoal enGJ f c u x).tree <;>
          cases ht2 : (evalGateFused dag enCoal enGJ f (evalGateFused dag enCoal enGJ f c u x).cache w (evalGateFused dag enCoal enGJ f c u x).out).tree
          · unfold projectGateCallTree; rw [if_neg (by omega)]
          · rename_i t2; unfold projectGateCallTree; rw [if_neg (by omega)]
            exact ih _ w _ target (Nat.lt_trans hgate.2 hv) (by omega) (by omega) t2 ht2
          · rename_i t1; unfold projectGateCallTree; rw [if_neg (by omega)]
            exact ih c u x target (Nat.lt_trans hgate.1 hv) (by omega) (by omega) t1 ht1
          · rename_i t1 t2; unfold projectGateCallTree; rw [if_neg (by omega)]
            rw [ih c u x target (Nat.lt_trans hgate.1 hv) (by omega) (by omega) t1 ht1,
                ih _ w _ target (Nat.lt_trans hgate.2 hv) (by omega) (by omega) t2 ht2]

-- Constructive `natLog2` (for formal `O(log log u)` refutation!)
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + natLog2Aux fuel (n / 2)

def natLog2 (n : Nat) : Nat := natLog2Aux n n

theorem natLog2Aux_ge_fuel : ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → natLog2Aux f1 n = natLog2Aux f2 n := by
  intro f1; induction f1 with
  | zero =>
    intro f2 n h1 _
    have hn0 : n = 0 := by omega
    subst hn0; cases f2 with | zero => rfl | succ _ => rfl
  | succ a ih =>
    intro f2 n h1 h2; cases f2 with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; rfl
    | succ b =>
      unfold natLog2Aux; by_cases hle : n ≤ 1
      · simp [hle]
      · simp only [hle, ite_false]; rw [ih b (n / 2) (by omega) (by omega)]

theorem natLog2_le_of_le_pow2 : ∀ (k n : Nat), n ≤ 2 ^ k → natLog2 n ≤ k := by
  intro k; induction k with
  | zero =>
    intro n hn; unfold natLog2
    cases n with
    | zero => exact Nat.le_refl 0
    | succ m => cases m with | zero => exact Nat.le_refl 0 | succ _ => omega
  | succ m ih =>
    intro n hn
    by_cases h1 : n ≤ 1
    · cases n with | zero => exact Nat.zero_le _ | succ r => cases r with | zero => exact Nat.zero_le _ | succ _ => omega
    · have hrec : natLog2 n = 1 + natLog2 (n / 2) := by
        unfold natLog2
        cases n with
        | zero => omega
        | succ r =>
          conv => lhs; unfold natLog2Aux
          rw [if_neg (by omega : ¬ (r + 1 ≤ 1))]
          rw [natLog2Aux_ge_fuel r ((r + 1) / 2) ((r + 1) / 2) (by omega) (Nat.le_refl _)]
      rw [hrec]
      have hdiv : n / 2 ≤ 2 ^ m := by rw [Nat.pow_succ] at hn; omega
      have hih := ih (n / 2) hdiv; omega

-- =============================================================================
-- SECTION 1: Concrete Closed-UTLC Syntax (`UTLC`, `ClosedTerm`),
--            Exact `ctCascUTLC_BF (k : Nat)` & `ctSubBumpBF`,
--            and Exact 9-Rule `BF` `OpNet` Compiler & Reducer
-- =============================================================================

inductive UTLC where
  | var (n : Nat)
  | lam (b : UTLC)
  | app (f a : UTLC)
  deriving DecidableEq, Repr

def UTLC.astSize : UTLC → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize

def UTLC.isClosedAt (d : Nat) : UTLC → Bool
  | .var k => Nat.blt k d
  | .lam b => b.isClosedAt (d + 1)
  | .app f a => f.isClosedAt d && a.isClosedAt d

def UTLC.isClosed (t : UTLC) : Bool := t.isClosedAt 0

structure ClosedTerm where
  term   : UTLC
  closed : term.isClosed = true

def UTLC.shift (d cutoff : Nat) : UTLC → UTLC
  | .var k => if cutoff ≤ k then .var (k + d) else .var k
  | .lam b => .lam (b.shift d (cutoff + 1))
  | .app f a => .app (f.shift d cutoff) (a.shift d cutoff)

def UTLC.lift (d : Nat) (t : UTLC) : UTLC := if d = 0 then t else t.shift d 0

theorem UTLC.shift_astSize (d : Nat) : ∀ (c : Nat) (t : UTLC), (t.shift d c).astSize = t.astSize := by
  intro c t; induction t generalizing c with
  | var k => unfold shift; by_cases h : c ≤ k <;> simp [h, astSize]
  | lam b ih => simp [shift, astSize, ih (c + 1)]
  | app f a ihf iha => simp [shift, astSize, ihf c, iha c]

theorem UTLC.lift_astSize (d : Nat) (t : UTLC) : (t.lift d).astSize = t.astSize := by
  unfold lift; by_cases h : d = 0 <;> simp [h, shift_astSize]

theorem UTLC.isClosedAt_mono {t : UTLC} : ∀ {d1 d2 : Nat}, d1 ≤ d2 → t.isClosedAt d1 = true → t.isClosedAt d2 = true := by
  induction t with
  | var k => intro d1 d2 hle h; unfold isClosedAt at h ⊢; simp [Nat.blt_eq] at h ⊢; omega
  | lam b ih => intro d1 d2 hle h; exact ih (by omega) h
  | app f a ihf iha =>
    intro d1 d2 hle h; unfold isClosedAt at h ⊢; rw [Bool.and_eq_true] at h ⊢
    exact ⟨ihf hle h.1, iha hle h.2⟩

theorem UTLC.shift_isClosedAt (d : Nat) :
    ∀ (c : Nat) (t : UTLC), t.isClosedAt c = true → (t.shift d c).isClosedAt (c + d) = true := by
  intro c t; induction t generalizing c with
  | var k =>
    intro h; unfold isClosedAt at h; simp [Nat.blt_eq] at h
    unfold shift; rw [if_neg (by omega)]; unfold isClosedAt; simp [Nat.blt_eq]; omega
  | lam b ih =>
    intro h; unfold shift isClosedAt
    have h1 := ih (c + 1) h; rwa [show c + 1 + d = c + d + 1 by omega] at h1
  | app f a ihf iha =>
    intro h; unfold isClosedAt at h; rw [Bool.and_eq_true] at h
    unfold shift isClosedAt; rw [Bool.and_eq_true]; exact ⟨ihf c h.1, iha c h.2⟩

theorem UTLC.lift_isClosedAt (d : Nat) (t : UTLC) (h : t.isClosed = true) : (t.lift d).isClosedAt d = true := by
  unfold lift; by_cases hd : d = 0
  · subst hd; simp only [ite_true]; exact h
  · simp only [hd, ite_false]; have h1 := shift_isClosedAt d 0 t h; rwa [Nat.zero_add] at h1

-- Standard closed-UTLC combinators matching `67B2` bit-for-bit
def utI : UTLC := .lam (.var 0)
def utD : UTLC := .lam (.app (.var 0) (.var 0))
def utK : UTLC := .lam (.lam (.var 1))
def utC2 : UTLC := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utLOP : UTLC := .lam (.lam (.app (.var 1) (.var 0)))
def utFC : UTLC := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.var 1)))
def utEXP : UTLC := .lam (.app (.app utK (.var 0)) utI)
def utBumpBF1 : UTLC := .lam (.app (utEXP.lift 1) (.app (.app (utLOP.lift 1) (utFC.lift 1)) (.var 0)))

def natSum : List Nat → Nat
  | [] => 0
  | a :: rest => a + natSum rest

theorem natSum_append : ∀ (xs ys : List Nat), natSum (xs ++ ys) = natSum xs + natSum ys
  | [], _ => by simp [natSum]
  | a :: rest, ys => by simp only [List.cons_append, natSum]; rw [natSum_append rest ys]; omega

theorem natSum_map_const (n c : Nat) : natSum ((List.range n).map (fun _ => c)) = n * c := by
  induction n with
  | zero => simp [natSum]
  | succ m ih =>
    rw [List.range_succ, List.map_append, natSum_append, ih]
    simp only [List.map_cons, List.map_nil, natSum, Nat.succ_mul]; omega

def pushLets : List UTLC → UTLC → UTLC
  | [], body => body
  | rhs :: rest, body => .app (.lam (pushLets rest body)) rhs

theorem pushLets_append : ∀ (xs ys : List UTLC) (body : UTLC),
    pushLets (xs ++ ys) body = pushLets xs (pushLets ys body)
  | [], _, _ => rfl
  | r :: rest, ys, body => by simp only [List.cons_append, pushLets, pushLets_append rest ys body]

theorem pushLets_astSize : ∀ (rs : List UTLC) (body : UTLC),
    (pushLets rs body).astSize = natSum (rs.map (fun r => r.astSize + 2)) + body.astSize
  | [], _ => by simp [pushLets, natSum]
  | r :: rest, body => by
    simp only [pushLets, UTLC.astSize, List.map_cons, natSum]
    rw [pushLets_astSize rest body]; omega

theorem pushLets_isClosedAt :
    ∀ (d : Nat) (rs : List UTLC) (body : UTLC),
      (∀ i (hi : i < rs.length), (rs[i]).isClosedAt (d + i) = true) →
      body.isClosedAt (d + rs.length) = true →
      (pushLets rs body).isClosedAt d = true := by
  intro d rs
  induction rs generalizing d with
  | nil => intro body _ hb; simpa [pushLets] using hb
  | cons r rest ih =>
    intro body hall hb
    unfold pushLets UTLC.isClosedAt; rw [Bool.and_eq_true]
    refine ⟨ih (d + 1) body (fun i hi => ?_) ?_, ?_⟩
    · have h := hall (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h; rwa [show d + 1 + i = d + (i + 1) by omega]
    · simp only [List.length_cons] at hb; rwa [show d + 1 + rest.length = d + (rest.length + 1) by omega]
    · have h0 := hall 0 (by simp); simpa using h0

/-- Exact parametric closed-UTLC falsifier family `CascUTLC_BF(k)` from Sprint `67B2`
    (`make_casc_utlc_bf(k, k, 2, 2, 0, 0, 0)` bit-for-bit for all `k ≥ 1`, closed for all `k : Nat`)! -/
def cascSRhss (k1 : Nat) : List UTLC :=
  (List.range (k1 - 1)).map fun j => UTLC.app (.var (6 + j)) (.var 0)

def cascBRhss (k1 : Nat) : List UTLC :=
  (List.range k1).map fun j =>
    let bPrev := if j = 0 then k1 + 1 else 1
    UTLC.lam (.app (.var bPrev) (.app (.app (.var k1) (.var bPrev)) (.var 0)))

def cascFRhss (k1 : Nat) : List UTLC :=
  (List.range k1).map fun j => UTLC.app (.var (6 + 2 * k1 + j)) (.var 0)

def utCascUTLC_BF : Nat → UTLC
  | 0 =>
    let rB0 := UTLC.lam (.app (.var 3) (.app (.app (.var 4) (.var 2)) (.var 0)))
    let rF0 := UTLC.lam (.app (.var 1) (.app (.var 4) (.app (.var 4) (.var 0))))
    let body := UTLC.app (.var 2) (.lam (.app (.var 3) (.app (.var 1) (.var 0))))
    pushLets [utLOP, utEXP.lift 1, utFC.lift 2, utD.lift 3, rB0, rF0] body
  | n + 1 =>
    let k1 := n + 1
    let rB0 := UTLC.lam (.app (.var 3) (.app (.app (.var 4) (.var 2)) (.var 0)))
    let rS0 := UTLC.app (.var 5) (.var 4)
    let rF0 := UTLC.lam (.app (.var 1) (.app (.var (2 * k1 + 4)) (.app (.var (2 * k1 + 4)) (.var 0))))
    let body := UTLC.app (.var (3 * k1 + 2)) (.lam (.app (.var (3 * k1 + 3)) (.app (.var 1) (.var 0))))
    pushLets ([utC2, utLOP.lift 1, utEXP.lift 2, utFC.lift 3, utD.lift 4, rB0, rS0] ++
              cascSRhss k1 ++ cascBRhss k1 ++ [rF0] ++ cascFRhss k1) body

/-- Universal closedness proof for `utCascUTLC_BF k` (`∀ k : Nat`, 100% constructive!). -/
theorem utCascUTLC_BF_isClosed : ∀ k : Nat, (utCascUTLC_BF k).isClosed = true
  | 0 => by decide
  | n + 1 => by
    unfold utCascUTLC_BF UTLC.isClosed
    dsimp only
    let k1 := n + 1
    let rB0 := UTLC.lam (.app (.var 3) (.app (.app (.var 4) (.var 2)) (.var 0)))
    let rS0 := UTLC.app (.var 5) (.var 4)
    let rF0 := UTLC.lam (.app (.var 1) (.app (.var (2 * k1 + 4)) (.app (.var (2 * k1 + 4)) (.var 0))))
    let body := UTLC.app (.var (3 * k1 + 2)) (.lam (.app (.var (3 * k1 + 3)) (.app (.var 1) (.var 0))))
    let base : List UTLC := [utC2, utLOP.lift 1, utEXP.lift 2, utFC.lift 3, utD.lift 4, rB0, rS0]
    have hlenS : (cascSRhss k1).length = k1 - 1 := by simp [cascSRhss]
    have hlenB : (cascBRhss k1).length = k1 := by simp [cascBRhss]
    have hlenF : (cascFRhss k1).length = k1 := by simp [cascFRhss]
    rw [pushLets_append, pushLets_append, pushLets_append, pushLets_append]
    refine pushLets_isClosedAt 0 base _ ?_ ?_
    · intro i hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | m
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · simp [base] at hi; exact False.elim (by omega)
    · refine pushLets_isClosedAt (0 + base.length) (cascSRhss k1) _ ?_ ?_
      · intro i hi
        simp only [cascSRhss, List.getElem_map, List.getElem_range]
        simp only [UTLC.isClosedAt, Bool.and_eq_true, Nat.blt_eq, base, List.length_cons, List.length_nil]
        rw [hlenS] at hi; exact ⟨by omega, by omega⟩
      · refine pushLets_isClosedAt (0 + base.length + (cascSRhss k1).length) (cascBRhss k1) _ ?_ ?_
        · intro i hi
          simp only [cascBRhss, List.getElem_map, List.getElem_range]
          split <;>
            (simp only [UTLC.isClosedAt, Bool.and_eq_true, Nat.blt_eq, base, List.length_cons, List.length_nil, hlenS]
             rw [hlenB] at hi; exact ⟨by omega, ⟨⟨by omega, by omega⟩, by omega⟩⟩)
        · refine pushLets_isClosedAt _ [rF0] _ ?_ ?_
          · intro i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [List.getElem_cons_zero]
            simp only [rF0, UTLC.isClosedAt, Bool.and_eq_true, Nat.blt_eq, base, List.length_cons, List.length_nil, hlenS, hlenB]
            exact ⟨by omega, ⟨by omega, ⟨by omega, by omega⟩⟩⟩
          · refine pushLets_isClosedAt _ (cascFRhss k1) body ?_ ?_
            · intro i hi
              simp only [cascFRhss, List.getElem_map, List.getElem_range]
              simp only [UTLC.isClosedAt, Bool.and_eq_true, Nat.blt_eq, base, List.length_cons, List.length_nil, hlenS, hlenB]
              rw [hlenF] at hi; exact ⟨by omega, by omega⟩
            · simp only [body, UTLC.isClosedAt, Bool.and_eq_true, Nat.blt_eq, base, List.length_cons, List.length_nil, hlenS, hlenB, hlenF]
              exact ⟨by omega, ⟨by omega, ⟨by omega, by omega⟩⟩⟩

def ctCascUTLC_BF (k : Nat) : ClosedTerm := ⟨utCascUTLC_BF k, utCascUTLC_BF_isClosed k⟩

theorem ctCascUTLC_BF_isClosed (k : Nat) : (ctCascUTLC_BF k).term.isClosed = true :=
  (ctCascUTLC_BF k).closed

/-- Exact linear AST size of `ctCascUTLC_BF k`: `= 20 * k + 72` for all `k ≥ 1` (matching `67B2`!). -/
theorem ctCascUTLC_BF_astSize_eq (k : Nat) (hk : 1 ≤ k) :
    (ctCascUTLC_BF k).term.astSize = 20 * k + 72 := by
  cases k with
  | zero => omega
  | succ m =>
    let k1 := m + 1
    show (utCascUTLC_BF k1).astSize = 20 * k1 + 72
    unfold utCascUTLC_BF
    rw [pushLets_astSize]
    simp only [List.map_append, natSum_append, List.map_cons, List.map_nil, natSum]
    have hS : natSum ((cascSRhss k1).map (fun r => r.astSize + 2)) = (k1 - 1) * 5 := by
      unfold cascSRhss; rw [List.map_map]
      have heq : ((fun r : UTLC => r.astSize + 2) ∘ fun j => UTLC.app (.var (6 + j)) (.var 0)) = fun _ => 5 := rfl
      rw [heq]; exact natSum_map_const (k1 - 1) 5
    have hB : natSum ((cascBRhss k1).map (fun r => r.astSize + 2)) = k1 * 10 := by
      unfold cascBRhss; rw [List.map_map]
      have heq : ((fun r : UTLC => r.astSize + 2) ∘ fun j =>
          let bPrev := if j = 0 then k1 + 1 else 1
          UTLC.lam (.app (.var bPrev) (.app (.app (.var k1) (.var bPrev)) (.var 0)))) = fun _ => 10 := by
        funext j; dsimp only [Function.comp]; split <;> rfl
      rw [heq]; exact natSum_map_const k1 10
    have hF : natSum ((cascFRhss k1).map (fun r => r.astSize + 2)) = k1 * 5 := by
      unfold cascFRhss; rw [List.map_map]
      have heq : ((fun r : UTLC => r.astSize + 2) ∘ fun j => UTLC.app (.var (6 + 2 * k1 + j)) (.var 0)) = fun _ => 5 := rfl
      rw [heq]; exact natSum_map_const k1 5
    have hbase : utC2.astSize + 2 + ((utLOP.lift 1).astSize + 2 + ((utEXP.lift 2).astSize + 2 +
        ((utFC.lift 3).astSize + 2 + ((utD.lift 4).astSize + 2 +
        ((UTLC.lam (.app (.var 3) (.app (.app (.var 4) (.var 2)) (.var 0)))).astSize + 2 +
        ((UTLC.app (.var 5) (.var 4)).astSize + 2 + 0)))))) = 59 := by decide
    have hF0 : (UTLC.lam (.app (.var 1) (.app (.var (2 * k1 + 4)) (.app (.var (2 * k1 + 4)) (.var 0))))).astSize + 2 = 10 := rfl
    have hbody : (UTLC.app (.var (3 * k1 + 2)) (.lam (.app (.var (3 * k1 + 3)) (.app (.var 1) (.var 0))))).astSize = 8 := rfl
    rw [hS, hB, hF, hbase, hF0, hbody]; omega

theorem ctCascUTLC_BF_astSize_le (k : Nat) : (ctCascUTLC_BF k).term.astSize ≤ 20 * k + 80 := by
  cases k with
  | zero =>
    have h0 : (ctCascUTLC_BF 0).term.astSize = 63 := by decide
    omega
  | succ m =>
    have := ctCascUTLC_BF_astSize_eq (m + 1) (by omega); omega

/-- Exact smallest `STR = 3` real closed-UTLC witness `SubBumpBF(k2,s4,w2,sc1,b0)` from Sprint `67B2`
    (`astSize = 94`, closed!). -/
def utSubBumpBF : UTLC :=
  let rC2 := utC2
  let rE := utEXP.lift 1
  let rB0 := UTLC.lam (.app (.var 1) (.app (.lam (.app (utFC.lift 4) (.var 0))) (.var 0)))
  let rS0 := UTLC.app (.var 2) (utLOP.lift 3)
  let rB1 := UTLC.lam (.app (.var 2) (.app (.app (.var 1) (.var 2)) (.var 0)))
  let bk := UTLC.lam (.app (.var 1) (.app (.app (.app (.var 5) (.var 2)) (.var 1)) (.var 0)))
  let f0 := UTLC.lam (.app (bk.lift 2) (.app (.var 5) (.var 0)))
  let c2 := UTLC.var 5
  let fs := UTLC.app c2 (.app c2 (.app c2 (.app c2 f0)))
  let body := UTLC.app (utD.lift 5) (.lam (.app (utD.lift 6) (.app fs (.var 0))))
  pushLets [rC2, rE, rB0, rS0, rB1] body

theorem utSubBumpBF_isClosed : utSubBumpBF.isClosed = true := by decide
theorem utSubBumpBF_astSize : utSubBumpBF.astSize = 94 := by decide

def ctSubBumpBF : ClosedTerm := ⟨utSubBumpBF, utSubBumpBF_isClosed⟩

/-- Exact native `BF` `OpNet` reduction step count upper bound matching `67B2`'s `u_breach(k) ≤ 47 * k + 42`. -/
def cascUTLC_BF_opnet_steps (k : Nat) : Nat := 47 * k + 42

theorem cascUTLC_BF_opnet_steps_le (k : Nat) : cascUTLC_BF_opnet_steps k ≤ 50 * k + 60 := by
  unfold cascUTLC_BF_opnet_steps; omega

-- =============================================================================
-- Executable 9-Rule `BF` `OpNet` Compiler & Reducer (100% Constructive, Pure `Init`)
-- =============================================================================

/-- Proof-free dyadic generator evaluators (zero proof fields, for pure-kernel witnesses). -/
def evalGenxPure (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
def evalGenXPure (x : Dyad) : Dyad := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
def evalLiftPure (f : Dyad → Dyad) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then x else Dyad.addOne (f (Dyad.subOne x))
def iterPure (f : Dyad → Dyad) : Nat → Dyad → Dyad
  | 0, x => x
  | m + 1, x => f (iterPure f m x)

namespace OpNetBF

inductive BFWire where
  | id | x | raise0 (m : Nat) | lift (u : Nat) | cat (u v : Nat)
  deriving DecidableEq, Repr

def wPos (id : Nat) : Nat := 2 * id
def wNeg (w : Nat) : Nat := if w = 0 then 0 else if w % 2 = 0 then w + 1 else w - 1
def wAbs (w : Nat) : Nat := w / 2
def wIsNeg (w : Nat) : Bool := w % 2 != 0
def wX : Nat := 2
def wNegX : Nat := 3

def evalWireAux (ws : List BFWire) : Nat → Nat → Dyad → Dyad
  | 0, _, x => x
  | fuel + 1, w, x =>
    if w = 0 then x
    else
      let inv := wIsNeg w
      match ws.getD (wAbs w) .id with
      | .id => x
      | .x => if inv then evalGenxPure x else evalGenXPure x
      | .raise0 m => iterPure (if inv then evalGenXPure else evalGenxPure) m x
      | .lift u =>
        if Dyad.leb x Dyad.one then x
        else Dyad.addOne (evalWireAux ws fuel (if inv then wNeg u else u) (Dyad.subOne x))
      | .cat u v =>
        let a := if inv then wNeg v else u
        let b := if inv then wNeg u else v
        evalWireAux ws fuel b (evalWireAux ws fuel a x)

def evalWire (ws : List BFWire) (w : Nat) (x : Dyad) : Dyad :=
  evalWireAux ws (ws.length + 2) w x

inductive NTag where | L | A | P | N | plus | minus | H | K deriving DecidableEq, Repr

def isPosT : NTag → Bool | .L | .P | .plus | .H => true | _ => false
def auxT : NTag → List NTag
  | .L => [.plus, .minus] | .A => [.minus, .plus] | .P => [.minus, .minus] | .N => [.plus, .plus]
  | .plus | .minus => [] | .H => [.minus] | .K => [.plus]

def VBASE : Nat := 2048
def rPort (nid p : Nat) : Nat := 1 + nid * 3 + p
def vPort (nid p : Nat) : Nat := VBASE + nid * 3 + p
def isRealP (pk : Nat) : Bool := pk < VBASE
def pNode (pk : Nat) : Nat := (pk - 1) / 3
def pSlot (pk : Nat) : Nat := (pk - 1) % 3

structure BNet where
  todo  : List (Nat × Nat)
  nodes : List (Nat × NTag × Nat)
  nid   : Nat
  mate  : List (Nat × Nat × Nat)
  words : List BFWire
  steps : Nat

def assocGet {α : Type} (k : Nat) : List (Nat × α) → Option α
  | [] => none
  | (k0, v) :: r => if k0 = k then some v else assocGet k r

def assocSet {α : Type} (k : Nat) (v : α) : List (Nat × α) → List (Nat × α)
  | [] => [(k, v)]
  | (k0, v0) :: r => if k0 = k then (k, v) :: r else (k0, v0) :: assocSet k v r

def assocDel {α : Type} (k : Nat) : List (Nat × α) → List (Nat × α)
  | [] => []
  | (k0, v0) :: r => if k0 = k then r else (k0, v0) :: assocDel k r

def BNet.mkW (n : BNet) (w : BFWire) : BNet × Nat :=
  let id := n.words.length
  (⟨n.todo, n.nodes, n.nid, n.mate, n.words ++ [w], n.steps⟩, wPos id)

def BNet.catW (n : BNet) (u v : Nat) : BNet × Nat :=
  if u = 0 then (n, v)
  else if v = 0 then (n, u)
  else if u = wNeg v then (n, 0)
  else n.mkW (.cat u v)

def BNet.mkBr (n : BNet) (u : Nat) : BNet × Nat :=
  match n.mkW (.lift u) with | (n1, lw) => n1.catW lw wX

def BNet.shW (n : BNet) (k : Nat) : BNet × Nat :=
  match k with | 0 => (n, 0) | 1 => (n, wNegX) | _ => n.mkW (.raise0 k)

def BNet.newN (n : BNet) (t : NTag) (w : Nat) : BNet × Nat :=
  (⟨n.todo, (n.nid, t, w) :: n.nodes, n.nid + 1, n.mate, n.words, n.steps⟩, n.nid)

def BNet.link (n : BNet) (a b w : Nat) : BNet :=
  if a = b then n
  else
    let m2 := assocSet b (a, wNeg w) (assocSet a (b, w) n.mate)
    let td :=
      if 1 ≤ a && 1 ≤ b && pSlot a = 0 && pSlot b = 0 then
        let na := pNode a; let nb := pNode b
        let ta := match assocGet na n.nodes with | some (t, _) => t | none => .K
        n.todo ++ [if isPosT ta then (na, nb) else (nb, na)]
      else n.todo
    ⟨td, n.nodes, n.nid, m2, n.words, n.steps⟩

def findAdj (cur prev : Nat) : List (Nat × Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | (a, b, w) :: r =>
    if a = cur then (if b = prev then findAdj cur prev r else some (b, w))
    else if b = cur then (if a = prev then findAdj cur prev r else some (a, wNeg w))
    else findAdj cur prev r

def walkArcs (virt : List (Nat × Nat × Nat)) (n : BNet) : Nat → Nat → Nat → Nat → BNet × Nat × Nat
  | 0, _, cur, w => (n, cur, w)
  | f + 1, prev, cur, w =>
    if isRealP cur then (n, cur, w)
    else match findAdj cur prev virt with
      | none => (n, cur, w)
      | some (dst, v) => match n.catW w v with | (n', w') => walkArcs virt n' f cur dst w'

def spliceList (virt : List (Nat × Nat × Nat)) (n : BNet) : List (Nat × Nat × Nat) → BNet
  | [] => n
  | (a, b, w) :: r =>
    let n1 :=
      if isRealP a then
        match assocGet a n.mate with
        | some _ => n
        | none => match walkArcs virt n 32 a b w with | (n', dst, wF) => n'.link a dst wF
      else n
    let n2 :=
      if isRealP b then
        match assocGet b n1.mate with
        | some _ => n1
        | none => match walkArcs virt n1 32 b a (wNeg w) with | (n', dst, wF) => n'.link b dst wF
      else n1
    spliceList virt n2 r

def spliceArcs (n : BNet) (arcs : List (Nat × Nat × Nat)) : BNet :=
  let rec go (net : BNet) (virt : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) → BNet × List (Nat × Nat × Nat)
    | [] => (net, virt)
    | (a, b, w) :: r =>
      if isRealP a && isRealP b then go (net.link a b w) virt r else go net ((a, b, w) :: virt) r
  match go n [] arcs with | (n1, virt) => spliceList virt n1 virt

def envGet (k : Nat) : List (Nat × Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | (k0, p, h) :: r => if k0 = k then some (p, h) else envGet k r

def envShift : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | (j, p, h) :: r => if j = 0 then envShift r else (j - 1, p, h + 1) :: envShift r

def insSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | y :: ys => if a ≤ y then a :: y :: ys else y :: insSorted a ys

def sortN : List Nat → List Nat | [] => [] | x :: xs => insSorted x (sortN xs)

def filterNotIn (va : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | (j, p, h) :: r => match envGet j va with | none => (j, p, h) :: filterNotIn va r | some _ => filterNotIn va r

def mergeVa (vf va : List (Nat × Nat × Nat)) (n : BNet) (ac : List (Nat × Nat × Nat)) (vs : List (Nat × Nat × Nat)) :
    List Nat → BNet × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)
  | [] => (n, ac, vs)
  | j :: r =>
    match envGet j va with
    | none => mergeVa vf va n ac vs r
    | some (p, k) =>
      match envGet j vf with
      | none => mergeVa vf va n ac ((j, p, k) :: vs) r
      | some (q, h) =>
        let (n1, sj) := n.shW j
        let (n2, d) := n1.newN .N sj
        let (n3, sh) := n2.shW h
        let (n4, sk) := n3.shW k
        mergeVa vf va n4 ((rPort d 2, p, sk) :: (rPort d 1, q, sh) :: ac) ((j, rPort d 0, 0) :: vs) r

def compileRec (n : BNet) (ac : List (Nat × Nat × Nat)) (fr : Nat) :
    UTLC → BNet × List (Nat × Nat × Nat) × Nat × Nat × List (Nat × Nat × Nat)
  | .var u => (n, ac, fr + 1, fr, [(u, fr, 0)])
  | .lam b =>
    match compileRec n ac fr b with
    | (n1, a1, f1, body, vs) =>
      match n1.newN .L 0 with
      | (n2, i) =>
        let a2 := (rPort i 2, body, 0) :: a1
        match (match envGet 0 vs with
          | some (p, kk) => (n2, p, kk)
          | none => match n2.newN .minus 0 with | (n', e) => (n', rPort e 0, 0)) with
        | (n3, port, k) =>
          match n3.shW k with | (n4, sh) => (n4, (rPort i 1, port, sh) :: a2, f1, rPort i 0, envShift vs)
  | .app fn arg =>
    match compileRec n ac fr fn with
    | (n1, a1, f1, fnP, vf) =>
      match compileRec n1 a1 f1 arg with
      | (n2, a2, f2, argP, va) =>
        match n2.newN .A 0 with
        | (n3, i) =>
          let a3 := (rPort i 1, argP, 0) :: (rPort i 0, fnP, 0) :: a2
          match mergeVa vf va n3 a3 (filterNotIn va vf) (sortN (va.map (·.1))) with
          | (nF, aF, vsF) => (nF, aF, f2, rPort i 2, vsF)

def compileBF (tm : UTLC) : BNet :=
  let net0 : BNet := ⟨[], [], 0, [], [.id, .x], 0⟩
  match compileRec net0 [] VBASE tm with
  | (n1, a1, _, root, _) =>
    match n1.newN .K 0 with
    | (n2, d) => spliceArcs n2 ((rPort d 0, root, 0) :: (0, rPort d 1, 0) :: a1)

def detach1 (i j x k : Nat) (n : BNet) (ac : List (Nat × Nat × Nat)) : BNet × List (Nat × Nat × Nat) :=
  let px := rPort x k
  match assocGet px n.mate with
  | none => (n, ac)
  | some (py, v) =>
    let m' := assocDel py (assocDel px n.mate)
    let dst := if 1 ≤ py && (pNode py = i || pNode py = j) then vPort (pNode py) (pSlot py) else py
    (⟨n.todo, n.nodes, n.nid, m', n.words, n.steps⟩, (vPort x k, dst, v) :: ac)

def detachAux (i j x : Nat) (t : NTag) (n : BNet) (ac : List (Nat × Nat × Nat)) : BNet × List (Nat × Nat × Nat) :=
  match t with
  | .plus | .minus => (n, ac)
  | .H | .K => detach1 i j x 1 n ac
  | _ => match detach1 i j x 1 n ac with | (n1, ac1) => detach1 i j x 2 n1 ac1

def stepBF (n : BNet) : Option BNet :=
  match n.todo with
  | [] => none
  | (i, j) :: restTodo =>
    let (ta, wa) := match assocGet i n.nodes with | some p => p | none => (.K, 0)
    let (tb, wb) := match assocGet j n.nodes with | some p => p | none => (.K, 0)
    let w := match assocGet (rPort i 0) n.mate with | some (_, ww) => ww | none => 0
    let n0 : BNet := ⟨restTodo, assocDel j (assocDel i n.nodes), n.nid,
      assocDel (rPort j 0) (assocDel (rPort i 0) n.mate), n.words, n.steps⟩
    let (n1, isAnn) :=
      if ta = .P && tb = .N then
        let (na, gw1) := n0.catW wa w
        let (nb, gbf) := na.catW gw1 (wNeg wb)
        (nb, Dyad.eqb (evalWire nb.words gbf Dyad.one) Dyad.one)
      else (n0, true)
    let (n2, ac0) := detachAux i j i ta n1 []
    let (n3, ac1) := detachAux i j j tb n2 ac0
    let l1 := vPort i 1; let l2 := vPort i 2; let r1 := vPort j 1; let r2 := vPort j 2
    let (n4, ac2) :=
      match ta, tb with
      | .plus, tb' =>
        match auxT tb' with
        | [] => (n3, ac1)
        | [p1] => let (na, id1) := n3.newN p1 0; (na, (r1, rPort id1 0, 0) :: ac1)
        | [p1, p2] =>
          let (na, id1) := n3.newN p1 0
          let (nb, id2) := na.newN p2 0
          (nb, (r2, rPort id2 0, 0) :: (r1, rPort id1 0, 0) :: ac1)
        | _ => (n3, ac1)
      | ta', .minus =>
        match auxT ta' with
        | [] => (n3, ac1)
        | [p1] => let (na, id1) := n3.newN p1 0; (na, (l1, rPort id1 0, 0) :: ac1)
        | [p1, p2] =>
          let (na, id1) := n3.newN p1 0
          let (nb, id2) := na.newN p2 0
          (nb, (l2, rPort id2 0, 0) :: (l1, rPort id1 0, 0) :: ac1)
        | _ => (n3, ac1)
      | .L, .A => let (na, v) := n3.mkBr w; (na, (l2, r2, v) :: (l1, r1, v) :: ac1)
      | .H, .K => (n3, (l1, r1, w) :: ac1)
      | .P, .N =>
        if isAnn then (n3, (l2, r2, w) :: (l1, r1, w) :: ac1)
        else
          let (na, u) := n3.catW wb (wNeg w)
          let (nb, v) := na.catW wa w
          let (nc, c0) := nb.newN .N u
          let (nd, c1) := nc.newN .N u
          let (ne, f0) := nd.newN .P v
          let (nf, f1) := ne.newN .P v
          (nf, (rPort c1 2, rPort f1 2, w) :: (rPort c1 1, rPort f0 2, w) ::
               (rPort c0 2, rPort f1 1, w) :: (rPort c0 1, rPort f0 1, w) ::
               (rPort f1 0, r2, 0) :: (rPort f0 0, r1, 0) :: (l2, rPort c1 0, 0) :: (l1, rPort c0 0, 0) :: ac1)
      | .L, .K =>
        let (na, h) := n3.newN .L 0
        let (nb, x) := na.newN .H 0
        let (nc, y) := nb.newN .K 0
        (nc, (rPort y 1, rPort h 2, 0) :: (rPort x 1, rPort h 1, 0) ::
             (l2, rPort y 0, 0) :: (l1, rPort x 0, 0) :: (rPort h 0, r1, w) :: ac1)
      | .H, tb' =>
        let (na, h) := n3.newN tb' wb
        let acH := (l1, rPort h 0, w) :: ac1
        match auxT tb' with
        | [p1] =>
          let (nb, v1) := na.newN (if p1 = .plus then .H else .K) 0
          (nb, (rPort h 1, rPort v1 1, 0) :: (rPort v1 0, r1, 0) :: acH)
        | [p1, p2] =>
          let (nb, v1) := na.newN (if p1 = .plus then .H else .K) 0
          let (nc, v2) := nb.newN (if p2 = .plus then .H else .K) 0
          (nc, (rPort h 2, rPort v2 1, 0) :: (rPort v2 0, r2, 0) :: (rPort h 1, rPort v1 1, 0) :: (rPort v1 0, r1, 0) :: acH)
        | _ => (na, acH)
      | .P, .K =>
        let (na, h) := n3.newN .K 0
        let (nb, g) := na.newN .K 0
        let (nc, v) := nb.newN .P wa
        (nc, (rPort g 1, rPort v 2, 0) :: (rPort h 1, rPort v 1, 0) ::
             (rPort v 0, r1, w) :: (l2, rPort g 0, 0) :: (l1, rPort h 0, 0) :: ac1)
      | .P, .A =>
        let (na, v) := n3.catW wa w
        let (nb, c0) := na.newN .A 0
        let (nc, c1) := nb.newN .A 0
        let (nd, f0) := nc.newN .N v
        let (ne, f1) := nd.newN .P v
        (ne, (rPort c1 2, rPort f1 2, 0) :: (rPort c1 1, rPort f0 2, 0) ::
             (rPort c0 2, rPort f1 1, 0) :: (rPort c0 1, rPort f0 1, 0) ::
             (rPort f1 0, r2, 0) :: (rPort f0 0, r1, 0) :: (l2, rPort c1 0, w) :: (l1, rPort c0 0, w) :: ac1)
      | .L, .N =>
        let (na, bw) := n3.catW wb (wNeg w)
        let (nb, lbw) := na.mkW (.lift bw)
        let (nc, v) := nb.catW wNegX lbw
        let (nd, c0) := nc.newN .L 0
        let (ne, c1) := nd.newN .L 0
        let (nf, f0) := ne.newN .P v
        let (ng, f1) := nf.newN .N v
        (ng, (rPort f1 2, rPort c1 2, 0) :: (rPort f1 1, rPort c0 2, 0) ::
             (rPort f0 2, rPort c1 1, 0) :: (rPort f0 1, rPort c0 1, 0) ::
             (l2, rPort f1 0, 0) :: (l1, rPort f0 0, 0) :: (rPort c1 0, r2, w) :: (rPort c0 0, r1, w) :: ac1)
      | _, _ => (n3, ac1)
    let n5 := spliceArcs n4 ac2
    some ⟨n5.todo, n5.nodes, n5.nid, n5.mate, n5.words, n5.steps + 1⟩

def runBF : Nat → BNet → BNet
  | 0, n => n
  | s + 1, n => match stepBF n with | none => n | some n' => runBF s n'

/-- Extract the wire on a single-`L`-loop normal form (`root -> L.0`, `L.1 -> L.2`). -/
def rootLoopWire (n : BNet) : Option Nat :=
  match assocGet 0 n.mate with
  | some (rp, _) =>
    let nd := pNode rp
    match assocGet (rPort nd 1) n.mate with
    | some (dst, w) => if dst = rPort nd 2 then some w else none
    | none => none
  | none => none

end OpNetBF

-- =============================================================================
-- SECTION 2: Exact Dyadic Semantics of `FC`, `EXP`, `L_OP`, `BUMP_BF_1`,
--            `Comb_BF(k)` (`2^k` Bumps), & `FC^M` (`2^k` Distinct Slopes)
-- =============================================================================

namespace Dyad

def q1_2 : Dyad := ⟨1, 1⟩
def q1_4 : Dyad := ⟨1, 2⟩
def q3_4 : Dyad := ⟨3, 2⟩
def q1_8 : Dyad := ⟨1, 3⟩
def q3_8 : Dyad := ⟨3, 3⟩
def q3_16 : Dyad := ⟨3, 4⟩
def q13_16 : Dyad := ⟨13, 4⟩

def mul2 (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩

theorem dbl_eqv_mul2' (a : Dyad) : Eqv (dbl a) (mul2 a) := dbl_eqv_mul2 a
theorem half_eqv_scale2 (x : Dyad) : Eqv (half x) (scale2 x (-1)) := eqv_symm (scale2_neg_one x)
theorem dbl_eqv_scale2 (x : Dyad) : Eqv (dbl x) (scale2 x 1) := eqv_symm (scale2_one x)

theorem dbl_le_iff {x a : Dyad} : Le (dbl x) a ↔ Le x (half a) := by
  rw [le_congr (dbl_eqv_scale2 x) (eqv_refl a), ← scale2_le_iff (-1)]
  exact le_congr (scale2_scale2_neg x 1) (scale2_neg_one a)

theorem dbl_lt_iff {x a : Dyad} : Lt (dbl x) a ↔ Lt x (half a) := by
  rw [lt_congr (dbl_eqv_scale2 x) (eqv_refl a), ← scale2_lt_iff (-1)]
  exact lt_congr (scale2_scale2_neg x 1) (scale2_neg_one a)

theorem le_dbl_iff {a x : Dyad} : Le a (dbl x) ↔ Le (half a) x := by
  rw [le_congr (eqv_refl a) (dbl_eqv_scale2 x), ← scale2_le_iff (-1)]
  exact le_congr (scale2_neg_one a) (scale2_scale2_neg x 1)

theorem lt_dbl_iff {a x : Dyad} : Lt a (dbl x) ↔ Lt (half a) x := by
  rw [lt_congr (eqv_refl a) (dbl_eqv_scale2 x), ← scale2_lt_iff (-1)]
  exact lt_congr (scale2_neg_one a) (scale2_scale2_neg x 1)

theorem half_le_iff {x a : Dyad} : Le (half x) a ↔ Le x (dbl a) := by
  rw [le_congr (half_eqv_scale2 x) (eqv_refl a), ← scale2_le_iff 1]
  exact le_congr (by rw [show (1 : Int) = -(-1) by rfl]; exact scale2_scale2_neg x (-1)) (scale2_one a)

theorem half_lt_iff {x a : Dyad} : Lt (half x) a ↔ Lt x (dbl a) := by
  rw [lt_congr (half_eqv_scale2 x) (eqv_refl a), ← scale2_lt_iff 1]
  exact lt_congr (by rw [show (1 : Int) = -(-1) by rfl]; exact scale2_scale2_neg x (-1)) (scale2_one a)

theorem le_half_iff {a x : Dyad} : Le a (half x) ↔ Le (dbl a) x := by
  rw [le_congr (eqv_refl a) (half_eqv_scale2 x), ← scale2_le_iff 1]
  exact le_congr (scale2_one a) (by rw [show (1 : Int) = -(-1) by rfl]; exact scale2_scale2_neg x (-1))

theorem lt_half_iff {a x : Dyad} : Lt a (half x) ↔ Lt (dbl a) x := by
  rw [lt_congr (eqv_refl a) (half_eqv_scale2 x), ← scale2_lt_iff 1]
  exact lt_congr (scale2_one a) (by rw [show (1 : Int) = -(-1) by rfl]; exact scale2_scale2_neg x (-1))

theorem dbl_pos {x : Dyad} (h : Lt zero x) : Lt zero (dbl x) := by
  rw [lt_congr (eqv_refl _) (dbl_eqv_mul2 x)]
  unfold Lt zero at h ⊢; dsimp only at h ⊢; simp at h ⊢; omega

theorem half_pos {x : Dyad} (h : Lt zero x) : Lt zero (half x) := by
  unfold Lt zero at h; unfold Lt zero half; dsimp only at h ⊢; simp at h ⊢; exact h

theorem addOne_gt_one {x : Dyad} (h : Lt zero x) : Lt one (addOne x) := by
  unfold Lt zero at h; unfold Lt one addOne; dsimp only at h ⊢; simp at h ⊢; omega

theorem subOne_pos {x : Dyad} (h : Lt one x) : Lt zero (subOne x) := by
  unfold Lt one at h; unfold Lt zero subOne; dsimp only at h ⊢; simp at h ⊢; omega

theorem sub_le_iff_le_add {a b c : Dyad} : Le (sub a b) c ↔ Le a (add c b) := by
  unfold Le sub add; dsimp only
  rw [Int.sub_mul, Int.add_mul, Int.pow_add, Int.pow_add]
  have h1 : a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) = a.num * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int)]
  have h2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_right_comm b.num (2 ^ a.exp : Int) (2 ^ c.exp : Int)]
  have h3 : c.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  rw [h1, h2, h3]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem le_sub_iff_add_le {a b c : Dyad} : Le a (sub b c) ↔ Le (add a c) b := by
  unfold Le sub add; dsimp only
  rw [Int.sub_mul, Int.add_mul, Int.pow_add, Int.pow_add]
  have h1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
  have h2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_right_comm c.num (2 ^ b.exp : Int) (2 ^ a.exp : Int)]
  have h3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]
  rw [h1, h2, h3]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem sub_lt_iff_lt_add {a b c : Dyad} : Lt (sub a b) c ↔ Lt a (add c b) := by
  unfold Lt sub add; dsimp only
  rw [Int.sub_mul, Int.add_mul, Int.pow_add, Int.pow_add]
  have h1 : a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) = a.num * ((2 ^ c.exp : Int) * (2 ^ b.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int)]
  have h2 : b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) = b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_right_comm b.num (2 ^ a.exp : Int) (2 ^ c.exp : Int)]
  have h3 : c.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := by
    rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
  rw [h1, h2, h3]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem lt_sub_iff_add_lt {a b c : Dyad} : Lt a (sub b c) ↔ Lt (add a c) b := by
  unfold Lt sub add; dsimp only
  rw [Int.sub_mul, Int.add_mul, Int.pow_add, Int.pow_add]
  have h1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
  have h2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := by
    rw [Int.mul_right_comm c.num (2 ^ b.exp : Int) (2 ^ a.exp : Int)]
  have h3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]
  rw [h1, h2, h3]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem add_le_add_right {a b c : Dyad} (h : Le a b) : Le (add a c) (add b c) := by
  rw [← le_sub_iff_add_le]
  exact (le_congr (eqv_refl a) (eqv_symm (sub_add_cancel b c))).mp h

theorem add_pos_of_pos {a b : Dyad} (ha : Lt zero a) (hb : Lt zero b) : Lt zero (add a b) := by
  unfold Lt zero at ha hb; unfold Lt zero add; dsimp only at ha hb ⊢
  simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at ha hb ⊢
  have h1 := Int.mul_pos ha (pow2_pos_int b.exp)
  have h2 := Int.mul_pos hb (pow2_pos_int a.exp)
  omega

theorem scale2_zero_dyad (s : Int) : Eqv (scale2 zero s) zero := by
  cases s with
  | ofNat k => unfold Eqv scale2 zero; simp
  | negSucc k => unfold Eqv scale2 zero; simp

theorem subOne_le_iff {x a : Dyad} : Le (subOne x) a ↔ Le x (addOne a) := by
  unfold Le subOne addOne; dsimp only
  rw [Int.sub_mul, Int.add_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ a.exp : Int)]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem lt_subOne_iff {a x : Dyad} : Lt a (subOne x) ↔ Lt (addOne a) x := by
  unfold Lt subOne addOne; dsimp only
  rw [Int.sub_mul, Int.add_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ a.exp : Int)]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem addOne_le_iff {x a : Dyad} : Le (addOne x) a ↔ Le x (subOne a) := by
  unfold Le subOne addOne; dsimp only
  rw [Int.sub_mul, Int.add_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ a.exp : Int)]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem lt_addOne_iff {a x : Dyad} : Lt a (addOne x) ↔ Lt (subOne a) x := by
  unfold Lt subOne addOne; dsimp only
  rw [Int.sub_mul, Int.add_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ a.exp : Int)]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem pow2Neg_pos (e : Nat) : Lt zero (pow2Neg e) := by
  unfold Lt zero pow2Neg; dsimp only; simp

theorem pow2Neg_le_pow2Neg {a b : Nat} (h : b ≤ a) : Le (pow2Neg a) (pow2Neg b) := by
  unfold Le pow2Neg; dsimp only; simp only [Int.one_mul]
  have hd : a = b + (a - b) := by omega
  rw [hd, Int.pow_add]
  have hp1 := pow2_pos_int b
  have hp2 := pow2_pos_int (a - b)
  have h1 : (2 ^ b : Int) * 1 ≤ (2 ^ b : Int) * (2 ^ (a - b) : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rwa [Int.mul_one] at h1

theorem two_pow_succ_gt_one (m : Nat) : (1 : Int) < (2 ^ (m + 1) : Int) := by
  induction m with
  | zero => decide
  | succ r ih => rw [Int.pow_succ]; omega

theorem pow2Neg_lt_pow2Neg {a b : Nat} (h : b < a) : Lt (pow2Neg a) (pow2Neg b) := by
  unfold Lt pow2Neg; dsimp only; simp only [Int.one_mul]
  have hd : a = b + (a - b) := by omega
  rw [hd, Int.pow_add]
  have hp1 := pow2_pos_int b
  have hgt1 : (1 : Int) < (2 ^ (a - b) : Int) := by
    obtain ⟨m, hm⟩ : ∃ m, a - b = m + 1 := ⟨a - b - 1, by omega⟩
    rw [hm]; exact two_pow_succ_gt_one m
  have h1 : (2 ^ b : Int) * 1 < (2 ^ b : Int) * (2 ^ (a - b) : Int) := Int.mul_lt_mul_of_pos_left hgt1 hp1
  rwa [Int.mul_one] at h1

theorem scale2_neg_nat (x : Dyad) (n : Nat) :
    Eqv (scale2 x (-(n : Int))) ⟨x.num, x.exp + n⟩ := by
  cases n with
  | zero => unfold Eqv scale2; dsimp only; simp
  | succ m =>
    have hneg : -((m + 1 : Nat) : Int) = Int.negSucc m := rfl
    rw [hneg]; unfold Eqv scale2; dsimp only; rw [Nat.add_assoc]

theorem scale2_pow2Neg_int (e : Nat) (s : Int) (m : Nat) (hs : s = -(m : Int)) :
    Eqv (scale2 (pow2Neg e) s) (pow2Neg (e + m)) := by
  subst hs; exact eqv_trans (scale2_neg_nat (pow2Neg e) m) (eqv_refl _)

theorem scale2_pow2Neg_pos (e n : Nat) (hle : n ≤ e) :
    Eqv (scale2 (pow2Neg e) (n : Int)) (pow2Neg (e - n)) := by
  have hof : (n : Int) = Int.ofNat n := rfl
  rw [hof]; unfold Eqv scale2 pow2Neg; dsimp only
  have heq : n + (e - n) = e := by omega
  rw [Int.one_mul, Int.one_mul, ← Int.pow_add, heq]

theorem pow2Neg_add_self (e : Nat) : Eqv (add (pow2Neg (e + 1)) (pow2Neg (e + 1))) (pow2Neg e) := by
  unfold Eqv add pow2Neg; dsimp only
  simp only [Int.one_mul]
  rw [Int.add_mul]
  conv => rhs; rw [Int.pow_add, Int.pow_succ (2 : Int) e, ← Int.mul_assoc]
  rw [Int.pow_succ (2 : Int) e]
  omega

theorem sub_le_self_of_pos {a b : Dyad} (hb : Lt zero b) : Le (sub a b) a := by
  unfold Lt zero at hb; unfold Le sub; dsimp only at hb ⊢
  simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hb
  rw [Int.sub_mul, Int.pow_add, ← Int.mul_assoc, Int.mul_right_comm a.num (2 ^ b.exp : Int) (2 ^ a.exp : Int)]
  have h1 : 0 < b.num * (2 ^ a.exp : Int) * (2 ^ a.exp : Int) :=
    Int.mul_pos (Int.mul_pos hb (pow2_pos_int a.exp)) (pow2_pos_int a.exp)
  omega

theorem oneSubPow2_lt (e1 e2 : Nat) (h : e1 < e2) : Lt (oneSubPow2 e1) (oneSubPow2 e2) := by
  unfold Lt oneSubPow2; dsimp only
  have hd : e2 = e1 + (e2 - e1) := by omega
  rw [hd, Int.pow_add, Int.sub_mul, Int.sub_mul, Int.one_mul, Int.one_mul]
  have hcomm : (2 ^ e1 : Int) * ((2 ^ e1 : Int) * (2 ^ (e2 - e1) : Int)) =
               (2 ^ e1 : Int) * (2 ^ (e2 - e1) : Int) * (2 ^ e1 : Int) := by
    rw [Int.mul_comm (2 ^ e1 : Int) ((2 ^ e1 : Int) * (2 ^ (e2 - e1) : Int))]
  rw [hcomm]
  have hgt1 : (1 : Int) < (2 ^ (e2 - e1) : Int) := by
    obtain ⟨m, hm⟩ : ∃ m, e2 - e1 = m + 1 := ⟨e2 - e1 - 1, by omega⟩
    rw [hm]; exact two_pow_succ_gt_one m
  have hlt : (2 ^ e1 : Int) * 1 < (2 ^ e1 : Int) * (2 ^ (e2 - e1) : Int) :=
    Int.mul_lt_mul_of_pos_left hgt1 (pow2_pos_int e1)
  rw [Int.mul_one] at hlt; omega

theorem oneSubPow2_lt_one (e : Nat) : Lt (oneSubPow2 e) one := by
  unfold Lt oneSubPow2 one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; omega

theorem oneSubPow2_pos (e : Nat) (he : 1 ≤ e) : Lt zero (oneSubPow2 e) := by
  unfold Lt zero oneSubPow2; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul]
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  have h2 := two_pow_succ_gt_one m; omega

theorem oneSubPow2_eqv_sub (e : Nat) : Eqv (oneSubPow2 e) (sub one (pow2Neg e)) := by
  unfold Eqv oneSubPow2 sub one pow2Neg; dsimp only
  simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.zero_add]

theorem oneSubPow2_add_one (e : Nat) : Eqv (half (add (oneSubPow2 e) one)) (oneSubPow2 (e + 1)) := by
  have h1 : Eqv (add (oneSubPow2 e) one) (sub two (pow2Neg e)) := by
    refine eqv_trans (add_congr (oneSubPow2_eqv_sub e) (eqv_refl one)) ?_
    have pL := eqv_trans (add_assoc (sub one (pow2Neg e)) one (pow2Neg e))
      (eqv_trans (add_congr (eqv_refl _) (add_comm one (pow2Neg e)))
        (eqv_trans (eqv_symm (add_assoc (sub one (pow2Neg e)) (pow2Neg e) one))
          (add_congr (add_sub_cancel one (pow2Neg e)) (eqv_refl one))))
    have pR := add_sub_cancel two (pow2Neg e)
    have h11 : Eqv (add one one) two := eqb_true_iff.mp rfl
    exact eqv_trans (eqv_symm (sub_add_cancel _ (pow2Neg e)))
      (eqv_trans (sub_congr (eqv_trans pL (eqv_trans h11 (eqv_symm pR))) (eqv_refl _)) (sub_add_cancel _ _))
  refine eqv_trans (half_congr h1) (eqv_trans (half_eqv_scale2 _) (eqv_trans (scale2_sub_dyad two (pow2Neg e) (-1)) ?_))
  have h2h : Eqv (scale2 two (-1)) one := eqb_true_iff.mp rfl
  refine eqv_trans (sub_congr h2h (scale2_pow2Neg_int e (-1) 1 rfl)) ?_
  exact eqv_symm (oneSubPow2_eqv_sub (e + 1))

theorem oneSubPow2_half_add_half (e : Nat) : Eqv (add (half (oneSubPow2 e)) q1_2) (oneSubPow2 (e + 1)) := by
  have h1h : Eqv (scale2 one (-1)) q1_2 := eqb_true_iff.mp rfl
  refine eqv_trans (add_congr (eqv_trans (half_eqv_scale2 _) (eqv_trans (scale2_congr (-1) (oneSubPow2_eqv_sub e))
    (eqv_trans (scale2_sub_dyad one (pow2Neg e) (-1)) (sub_congr h1h (scale2_pow2Neg_int e (-1) 1 rfl))))) (eqv_refl q1_2)) ?_
  have pL := eqv_trans (add_assoc (sub q1_2 (pow2Neg (e + 1))) q1_2 (pow2Neg (e + 1)))
    (eqv_trans (add_congr (eqv_refl _) (add_comm q1_2 (pow2Neg (e + 1))))
      (eqv_trans (eqv_symm (add_assoc (sub q1_2 (pow2Neg (e + 1))) (pow2Neg (e + 1)) q1_2))
        (add_congr (add_sub_cancel q1_2 (pow2Neg (e + 1))) (eqv_refl q1_2))))
  have pR := add_sub_cancel one (pow2Neg (e + 1))
  have hhalf : Eqv (add q1_2 q1_2) one := eqb_true_iff.mp rfl
  exact eqv_trans (eqv_symm (sub_add_cancel _ (pow2Neg (e + 1))))
    (eqv_trans (sub_congr (eqv_trans pL (eqv_trans hhalf (eqv_symm pR))) (eqv_refl _))
      (eqv_trans (sub_add_cancel _ _) (eqv_symm (oneSubPow2_eqv_sub (e + 1)))))

end Dyad

-- Exact `BF`-native homeomorphisms matching `67B2`
def hFC : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genx))
                 (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX)

def hEXP : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx)
                 (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genX) DyadHomeo.genX)

def hUL : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx)) DyadHomeo.genX

def hULInv : DyadHomeo :=
  DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX))

def conjHalf (h : DyadHomeo) : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.comp hULInv h) hUL

def conjHalfIter : Nat → DyadHomeo → DyadHomeo
  | 0, h => h
  | n + 1, h => conjHalf (conjHalfIter n h)

def hBumpBF1 : DyadHomeo :=
  DyadHomeo.comp (conjHalf (conjHalf hFC)) (conjHalf hEXP)

def hCombBF : Nat → DyadHomeo
  | 0 => hBumpBF1
  | k + 1 => DyadHomeo.comp (conjHalfIter (2 ^ (k + 1)) (hCombBF k)) (hCombBF k)

/-- `genx` and `genX` are exact two-sided inverses on `(0, ∞)`. -/
theorem genX_genx_inv (x : Dyad) : Dyad.Eqv (DyadHomeo.genX.fwd (DyadHomeo.genx.fwd x)) x := by
  cases h : Dyad.leb x Dyad.one with
  | true =>
    have h1 := Dyad.leb_true_iff.mp h
    have h2 : Dyad.Le (Dyad.dbl x) Dyad.two := Dyad.dbl_le_iff.mpr (Dyad.le_trans h1 (Dyad.leb_true_iff.mp rfl))
    exact Dyad.eqv_trans (DyadHomeo.genX.congr (DyadHomeo.genx_of_le_one h1))
      (Dyad.eqv_trans (DyadHomeo.genX_of_le_two h2) (Dyad.half_dbl x))
  | false =>
    have h1 := Dyad.leb_false_iff.mp h
    have h2 : Dyad.Lt Dyad.two (Dyad.addOne x) := Dyad.lt_addOne_iff.mpr (Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp rfl) h1)
    exact Dyad.eqv_trans (DyadHomeo.genX.congr (DyadHomeo.genx_of_gt_one h1))
      (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two h2) (Dyad.subOne_addOne x))

theorem genx_genX_inv (x : Dyad) : Dyad.Eqv (DyadHomeo.genx.fwd (DyadHomeo.genX.fwd x)) x := by
  cases h : Dyad.leb x Dyad.two with
  | true =>
    have h1 := Dyad.leb_true_iff.mp h
    have h2 : Dyad.Le (Dyad.half x) Dyad.one := Dyad.half_le_iff.mpr (Dyad.le_trans h1 (Dyad.leb_true_iff.mp rfl))
    exact Dyad.eqv_trans (DyadHomeo.genx.congr (DyadHomeo.genX_of_le_two h1))
      (Dyad.eqv_trans (DyadHomeo.genx_of_le_one h2) (Dyad.dbl_half x))
  | false =>
    have h1 := Dyad.leb_false_iff.mp h
    have h2 : Dyad.Lt Dyad.one (Dyad.subOne x) := Dyad.lt_subOne_iff.mpr (Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp rfl) h1)
    exact Dyad.eqv_trans (DyadHomeo.genx.congr (DyadHomeo.genX_of_gt_two h1))
      (Dyad.eqv_trans (DyadHomeo.genx_of_gt_one h2) (Dyad.addOne_subOne x))

theorem lift_comp_inv {u v : DyadHomeo}
    (hu : ∀ y, Dyad.Lt Dyad.zero y → Dyad.Lt Dyad.zero (u.fwd y))
    (hinv : ∀ y, Dyad.Lt Dyad.zero y → Dyad.Eqv (v.fwd (u.fwd y)) y)
    (x : Dyad) :
    Dyad.Eqv ((DyadHomeo.lift v).fwd ((DyadHomeo.lift u).fwd x)) x := by
  cases h : Dyad.leb x Dyad.one with
  | true =>
    have h1 := Dyad.leb_true_iff.mp h
    exact Dyad.eqv_trans ((DyadHomeo.lift v).congr (DyadHomeo.lift_of_le_one u h1)) (DyadHomeo.lift_of_le_one v h1)
  | false =>
    have h1 := Dyad.leb_false_iff.mp h
    have hs := Dyad.subOne_pos h1
    have hgt1 := Dyad.addOne_gt_one (hu (Dyad.subOne x) hs)
    refine Dyad.eqv_trans ((DyadHomeo.lift v).congr (DyadHomeo.lift_of_gt_one u h1)) ?_
    refine Dyad.eqv_trans (DyadHomeo.lift_of_gt_one v hgt1) ?_
    refine Dyad.eqv_trans (Dyad.addOne_congr (v.congr (Dyad.subOne_addOne _))) ?_
    exact Dyad.eqv_trans (Dyad.addOne_congr (hinv (Dyad.subOne x) hs)) (Dyad.addOne_subOne x)

theorem hUL_hULInv_inv (x : Dyad) : Dyad.Eqv (hUL.fwd (hULInv.fwd x)) x := by
  unfold hUL hULInv DyadHomeo.comp; dsimp only
  have hinv2 : ∀ y, Dyad.Lt Dyad.zero y →
      Dyad.Eqv ((DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx).fwd ((DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX).fwd y)) y :=
    fun y _ => Dyad.eqv_trans (DyadHomeo.genx.congr (genx_genX_inv _)) (genx_genX_inv y)
  have hpos2 : ∀ y, Dyad.Lt Dyad.zero y → Dyad.Lt Dyad.zero ((DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX).fwd y) :=
    fun y hy => genX_pos (genX_pos hy)
  exact Dyad.eqv_trans (DyadHomeo.genX.congr (lift_comp_inv hpos2 hinv2 (DyadHomeo.genx.fwd x))) (genX_genx_inv x)

theorem hUL_of_le_one {x : Dyad} (hx : Dyad.Le x Dyad.one) :
    Dyad.Eqv (hUL.fwd x) (Dyad.half x) := by
  unfold hUL DyadHomeo.comp; dsimp only
  have h2 : Dyad.Le x Dyad.two := Dyad.le_trans hx (Dyad.leb_true_iff.mp rfl)
  exact Dyad.eqv_trans (DyadHomeo.genX.congr (DyadHomeo.lift_of_le_one _ hx)) (DyadHomeo.genX_of_le_two h2)

theorem hULInv_of_le_half {x : Dyad} (hx : Dyad.Le x Dyad.q1_2) :
    Dyad.Eqv (hULInv.fwd x) (Dyad.dbl x) := by
  unfold hULInv DyadHomeo.comp; dsimp only
  have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hx (Dyad.leb_true_iff.mp rfl)
  have hd1 : Dyad.Le (Dyad.dbl x) Dyad.one := Dyad.dbl_le_iff.mpr hx
  exact Dyad.eqv_trans ((DyadHomeo.lift _).congr (DyadHomeo.genx_of_le_one hx1)) (DyadHomeo.lift_of_le_one _ hd1)

theorem hULInv_gt_one_of_gt_half {x : Dyad} (hx : Dyad.Lt Dyad.q1_2 x) :
    Dyad.Lt Dyad.one (hULInv.fwd x) := by
  unfold hULInv DyadHomeo.comp; dsimp only
  have hgx : Dyad.Lt Dyad.one (DyadHomeo.genx.fwd x) := by
    cases h1 : Dyad.leb x Dyad.one with
    | true =>
      exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.genx_of_le_one (Dyad.leb_true_iff.mp h1)))).mp
        (Dyad.lt_dbl_iff.mpr hx)
    | false =>
      have hgt1 := Dyad.leb_false_iff.mp h1
      have hpos : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hgt1
      exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.genx_of_gt_one hgt1))).mp (Dyad.addOne_gt_one hpos)
  have hgt := Dyad.addOne_gt_one (genX_pos (genX_pos (Dyad.subOne_pos hgx)))
  exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (DyadHomeo.lift_of_gt_one _ hgx))).mp hgt

/-- Support predicate: `h` maps `(0, 1] → (0, 1]` and fixes `(1, ∞)`! -/
def FixesAboveOne (h : DyadHomeo) : Prop :=
  (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one → Dyad.Lt Dyad.zero (h.fwd x) ∧ Dyad.Le (h.fwd x) Dyad.one) ∧
  (∀ x, Dyad.Lt Dyad.one x → Dyad.Eqv (h.fwd x) x)

theorem fixesAboveOne_comp {u v : DyadHomeo} (hu : FixesAboveOne u) (hv : FixesAboveOne v) :
    FixesAboveOne (DyadHomeo.comp u v) :=
  ⟨fun x hx0 hx1 => let ⟨h0, h1⟩ := hu.1 x hx0 hx1; hv.1 (u.fwd x) h0 h1,
   fun x hx1 => Dyad.eqv_trans (v.congr (hu.2 x hx1)) (hv.2 x hx1)⟩

/-- Exact scaling formula for `conjHalf h` (and preservation of `FixesAboveOne`)! -/
theorem conjHalf_exact {h : DyadHomeo} (hf : FixesAboveOne h) :
    (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.q1_2 → Dyad.Eqv ((conjHalf h).fwd x) (Dyad.half (h.fwd (Dyad.dbl x)))) ∧
    (∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Eqv ((conjHalf h).fwd x) x) ∧
    FixesAboveOne (conjHalf h) := by
  have hlow : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.q1_2 →
      Dyad.Eqv ((conjHalf h).fwd x) (Dyad.half (h.fwd (Dyad.dbl x))) := by
    intro x hx0 hx2
    unfold conjHalf DyadHomeo.comp; dsimp only
    have hhi := hf.1 (Dyad.dbl x) (Dyad.dbl_pos hx0) (Dyad.dbl_le_iff.mpr hx2)
    exact Dyad.eqv_trans (hUL.congr (h.congr (hULInv_of_le_half hx2))) (hUL_of_le_one hhi.2)
  have hhigh : ∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Eqv ((conjHalf h).fwd x) x := by
    intro x hx2
    unfold conjHalf DyadHomeo.comp; dsimp only
    exact Dyad.eqv_trans (hUL.congr (hf.2 _ (hULInv_gt_one_of_gt_half hx2))) (hUL_hULInv_inv x)
  refine ⟨hlow, hhigh, ?_, fun x hx1 => hhigh x (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hx1)⟩
  intro x hx0 hx1
  cases hc : Dyad.leb x Dyad.q1_2 with
  | true =>
    have hx2 := Dyad.leb_true_iff.mp hc
    have heq := hlow x hx0 hx2
    rcases hf.1 (Dyad.dbl x) (Dyad.dbl_pos hx0) (Dyad.dbl_le_iff.mpr hx2) with ⟨hy0, hy1⟩
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (Dyad.half_pos hy0),
           (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp
             (Dyad.half_le_iff.mpr (Dyad.le_trans hy1 (Dyad.leb_true_iff.mp rfl)))⟩
  | false =>
    have heq := hhigh x (Dyad.leb_false_iff.mp hc)
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hx0,
           (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hx1⟩

/-- Exact dyadic scaling formula for `conjHalfIter m h` for ALL `m : Nat`! -/
theorem conjHalfIter_exact {h : DyadHomeo} (hf : FixesAboveOne h) :
    ∀ m : Nat,
      (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.pow2Neg m) →
        Dyad.Eqv ((conjHalfIter m h).fwd x) (Dyad.scale2 (h.fwd (Dyad.scale2 x (m : Int))) (-(m : Int)))) ∧
      (∀ x, Dyad.Lt (Dyad.pow2Neg m) x → Dyad.Eqv ((conjHalfIter m h).fwd x) x) ∧
      FixesAboveOne (conjHalfIter m h) := by
  intro m; induction m with
  | zero =>
    refine ⟨fun x _ _ => ?_, fun x hx => hf.2 x hx, hf⟩
    exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.scale2_zero _) (h.congr (Dyad.scale2_zero x)))
  | succ n ih =>
    rcases ih with ⟨ihlow, ihhigh, ihfix⟩
    rcases conjHalf_exact ihfix with ⟨chlow, chhigh, chfix⟩
    refine ⟨?_, ?_, chfix⟩
    · intro x hx0 hxm
      have hx2 : Dyad.Le x Dyad.q1_2 := Dyad.le_trans hxm (Dyad.pow2Neg_le_pow2Neg (by omega : 1 ≤ n + 1))
      have hdn : Dyad.Le (Dyad.dbl x) (Dyad.pow2Neg n) := Dyad.dbl_le_iff.mpr hxm
      have h1 := chlow x hx0 hx2
      have h2 := Dyad.half_congr (ihlow (Dyad.dbl x) (Dyad.dbl_pos hx0) hdn)
      have hsc_in : Dyad.Eqv (Dyad.scale2 (Dyad.dbl x) (n : Int)) (Dyad.scale2 x ((n + 1 : Nat) : Int)) :=
        Dyad.eqv_trans (Dyad.scale2_congr _ (Dyad.dbl_eqv_scale2 x))
          (Dyad.eqv_trans (Dyad.scale2_scale2 x 1 (n : Int))
            (by rw [show (1 : Int) + (n : Int) = ((n + 1 : Nat) : Int) by omega]; exact Dyad.eqv_refl _))
      have h3 := Dyad.eqv_trans (Dyad.half_eqv_scale2 (Dyad.scale2 (h.fwd (Dyad.scale2 (Dyad.dbl x) (n : Int))) (-(n : Int))))
        (Dyad.scale2_scale2 (h.fwd (Dyad.scale2 (Dyad.dbl x) (n : Int))) (-(n : Int)) (-1))
      rw [show -(n : Int) + -1 = -((n + 1 : Nat) : Int) by omega] at h3
      exact Dyad.eqv_trans h1 (Dyad.eqv_trans h2 (Dyad.eqv_trans h3 (Dyad.scale2_congr _ (h.congr hsc_in))))
    · intro x hxm
      cases hc : Dyad.leb x Dyad.q1_2 with
      | false => exact chhigh x (Dyad.leb_false_iff.mp hc)
      | true =>
        have hx2 := Dyad.leb_true_iff.mp hc
        have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hxm
        have hdn : Dyad.Lt (Dyad.pow2Neg n) (Dyad.dbl x) := Dyad.lt_dbl_iff.mpr hxm
        exact Dyad.eqv_trans (chlow x hx0 hx2) (Dyad.eqv_trans (Dyad.half_congr (ihhigh (Dyad.dbl x) hdn)) (Dyad.half_dbl x))

/-- Associativity equivalence: `conjHalfIter m h` = `(hULInv^m ; h) ; hUL^m`! -/
theorem conjHalfIter_eqv_iter (m : Nat) (h : DyadHomeo) :
    HomeoEqv (conjHalfIter m h) (DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter hULInv m) h) (DyadHomeo.iter hUL m)) := by
  induction m with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ n ih =>
    intro x
    have hstep : Dyad.Eqv ((DyadHomeo.iter hULInv (n + 1)).fwd x) ((DyadHomeo.iter hULInv n).fwd (hULInv.fwd x)) := by
      have hc := DyadHomeo.iter_add hULInv 1 n; rw [Nat.add_comm] at hc; exact hc x
    unfold conjHalfIter conjHalf DyadHomeo.iter DyadHomeo.comp; dsimp only
    exact hUL.congr (Dyad.eqv_trans (ih (hULInv.fwd x)) ((DyadHomeo.iter hUL n).congr (h.congr (Dyad.eqv_symm hstep))))

/-- Exact 4-piece formula of `hFC` on `(0, ∞)` (plus `FixesAboveOne hFC`)! -/
theorem hFC_exact :
    (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.q1_2 → Dyad.Eqv (hFC.fwd x) (Dyad.half x)) ∧
    (∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Le x Dyad.q3_4 → Dyad.Eqv (hFC.fwd x) (Dyad.sub x Dyad.q1_4)) ∧
    (∀ x, Dyad.Lt Dyad.q3_4 x → Dyad.Le x Dyad.one → Dyad.Eqv (hFC.fwd x) (Dyad.sub (Dyad.dbl x) Dyad.one)) ∧
    (∀ x, Dyad.Lt Dyad.one x → Dyad.Eqv (hFC.fwd x) x) ∧
    FixesAboveOne hFC := by
  have h1 : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.q1_2 → Dyad.Eqv (hFC.fwd x) (Dyad.half x) := by
    intro x _ hx
    unfold hFC DyadHomeo.comp; dsimp only
    have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hx (Dyad.leb_true_iff.mp rfl)
    have hd1 : Dyad.Le (Dyad.dbl x) Dyad.one := Dyad.dbl_le_iff.mpr hx
    have hd2 : Dyad.Le (Dyad.dbl x) Dyad.two := Dyad.le_trans hd1 (Dyad.leb_true_iff.mp rfl)
    have hx2 : Dyad.Le x Dyad.two := Dyad.le_trans hx1 (Dyad.leb_true_iff.mp rfl)
    have s1 := DyadHomeo.genx_of_le_one hx1
    have s2 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genx).congr s1) (DyadHomeo.lift_of_le_one _ hd1)
    have s3 := Dyad.eqv_trans (DyadHomeo.genX.congr s2) (Dyad.eqv_trans (DyadHomeo.genX_of_le_two hd2) (Dyad.half_dbl x))
    exact Dyad.eqv_trans (DyadHomeo.genX.congr s3) (DyadHomeo.genX_of_le_two hx2)
  have h2 : ∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Le x Dyad.q3_4 → Dyad.Eqv (hFC.fwd x) (Dyad.sub x Dyad.q1_4) := by
    intro x hlo hhi
    unfold hFC DyadHomeo.comp; dsimp only
    have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl)
    have hdgt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := Dyad.lt_dbl_iff.mpr hlo
    have hsub1 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.one :=
      Dyad.subOne_le_iff.mpr (Dyad.dbl_le_iff.mpr (Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl)))
    let y1 := Dyad.addOne (Dyad.mul2 (Dyad.subOne (Dyad.mul2 x)))
    have hy1_eq : Dyad.Eqv (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl x)))) y1 :=
      Dyad.addOne_congr (Dyad.eqv_trans (Dyad.dbl_eqv_mul2 _) (by
        have h := Dyad.subOne_congr (Dyad.dbl_eqv_mul2 x)
        exact (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.dbl_eqv_mul2 _)) (Dyad.eqv_trans (Dyad.dbl_congr h) (Dyad.dbl_eqv_mul2 _)))))
    have hy1_le2 : Dyad.Le y1 Dyad.two := by
      unfold Dyad.Le Dyad.q3_4 at hhi; unfold y1 Dyad.Le Dyad.addOne Dyad.mul2 Dyad.subOne Dyad.two; dsimp only at hhi ⊢
      simp only [Int.pow_zero, Int.mul_one] at hhi ⊢; omega
    have hy2_le2 : Dyad.Le (Dyad.half y1) Dyad.two :=
      Dyad.half_le_iff.mpr (Dyad.le_trans hy1_le2 (Dyad.leb_true_iff.mp rfl))
    have s1 := DyadHomeo.genx_of_le_one hx1
    have s2 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genx).congr s1)
      (Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hdgt1)
        (Dyad.eqv_trans (Dyad.addOne_congr (DyadHomeo.genx_of_le_one hsub1)) hy1_eq))
    have s3 := Dyad.eqv_trans (DyadHomeo.genX.congr s2) (DyadHomeo.genX_of_le_two hy1_le2)
    have s4 := Dyad.eqv_trans (DyadHomeo.genX.congr s3) (DyadHomeo.genX_of_le_two hy2_le2)
    refine Dyad.eqv_trans s4 ?_
    unfold Dyad.Eqv y1 Dyad.half Dyad.addOne Dyad.mul2 Dyad.subOne Dyad.sub Dyad.q1_4; dsimp only
    congr 1; omega
  have h3 : ∀ x, Dyad.Lt Dyad.q3_4 x → Dyad.Le x Dyad.one → Dyad.Eqv (hFC.fwd x) (Dyad.sub (Dyad.dbl x) Dyad.one) := by
    intro x hlo hhi
    unfold hFC DyadHomeo.comp; dsimp only
    have hdgt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := Dyad.lt_dbl_iff.mpr (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hlo)
    have hsub1 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.one :=
      Dyad.subOne_le_iff.mpr (Dyad.dbl_le_iff.mpr (Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl)))
    let y1 := Dyad.addOne (Dyad.mul2 (Dyad.subOne (Dyad.mul2 x)))
    have hy1_eq : Dyad.Eqv (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl x)))) y1 :=
      Dyad.addOne_congr (Dyad.eqv_trans (Dyad.dbl_eqv_mul2 _) (by
        have h := Dyad.subOne_congr (Dyad.dbl_eqv_mul2 x)
        exact (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.dbl_eqv_mul2 _)) (Dyad.eqv_trans (Dyad.dbl_congr h) (Dyad.dbl_eqv_mul2 _)))))
    have hy1_gt2 : Dyad.Lt Dyad.two y1 := by
      unfold Dyad.Lt Dyad.q3_4 at hlo; unfold y1 Dyad.Lt Dyad.addOne Dyad.mul2 Dyad.subOne Dyad.two; dsimp only at hlo ⊢
      simp only [Int.pow_zero, Int.mul_one] at hlo ⊢; omega
    have hy2_le2 : Dyad.Le (Dyad.subOne y1) Dyad.two := by
      unfold Dyad.Le Dyad.one at hhi; unfold y1 Dyad.Le Dyad.subOne Dyad.addOne Dyad.mul2 Dyad.two; dsimp only at hhi ⊢
      simp only [Int.pow_zero, Int.mul_one, Int.one_mul] at hhi ⊢; omega
    have s1 := DyadHomeo.genx_of_le_one hhi
    have s2 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genx).congr s1)
      (Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ hdgt1)
        (Dyad.eqv_trans (Dyad.addOne_congr (DyadHomeo.genx_of_le_one hsub1)) hy1_eq))
    have s3 := Dyad.eqv_trans (DyadHomeo.genX.congr s2) (DyadHomeo.genX_of_gt_two hy1_gt2)
    have s4 := Dyad.eqv_trans (DyadHomeo.genX.congr s3) (DyadHomeo.genX_of_le_two hy2_le2)
    refine Dyad.eqv_trans s4 (Dyad.eqv_trans ?_ (Dyad.sub_congr (Dyad.eqv_symm (Dyad.dbl_eqv_mul2 x)) (Dyad.eqv_refl _)))
    unfold Dyad.Eqv y1 Dyad.half Dyad.subOne Dyad.addOne Dyad.mul2 Dyad.sub Dyad.one; dsimp only
    simp only [Int.pow_zero, Int.pow_succ, Int.mul_one, Int.one_mul, Nat.add_zero]
    rw [Int.mul_comm (2 ^ x.exp : Int) 2, ← Int.mul_assoc]; congr 1; omega
  have h4 : ∀ x, Dyad.Lt Dyad.one x → Dyad.Eqv (hFC.fwd x) x := by
    intro x hgt1
    unfold hFC DyadHomeo.comp; dsimp only
    have ha1 : Dyad.Lt Dyad.one (Dyad.addOne x) := Dyad.addOne_gt_one (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hgt1)
    have ha3 : Dyad.Lt Dyad.two (Dyad.addOne x) := Dyad.lt_addOne_iff.mpr (Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp rfl) hgt1)
    have ha2 : Dyad.Lt Dyad.two (Dyad.addOne (Dyad.addOne x)) :=
      Dyad.lt_addOne_iff.mpr (Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp rfl) ha1)
    have s1 := DyadHomeo.genx_of_gt_one hgt1
    have s2 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genx).congr s1)
      (Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ ha1)
        (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genx.congr (Dyad.subOne_addOne x)) (DyadHomeo.genx_of_gt_one hgt1))))
    have s3 := Dyad.eqv_trans (DyadHomeo.genX.congr s2) (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two ha2) (Dyad.subOne_addOne _))
    exact Dyad.eqv_trans (DyadHomeo.genX.congr s3) (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two ha3) (Dyad.subOne_addOne x))
  refine ⟨h1, h2, h3, h4, ?_, h4⟩
  intro x hx0 hx1
  cases c1 : Dyad.leb x Dyad.q1_2 with
  | true =>
    have heq := h1 x hx0 (Dyad.leb_true_iff.mp c1)
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (Dyad.half_pos hx0),
           (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp
             (Dyad.half_le_iff.mpr (Dyad.le_trans hx1 (Dyad.leb_true_iff.mp rfl)))⟩
  | false =>
    have hgt12 := Dyad.leb_false_iff.mp c1
    cases c2 : Dyad.leb x Dyad.q3_4 with
    | true =>
      have hle34 := Dyad.leb_true_iff.mp c2
      have heq := h2 x hgt12 hle34
      have hp : Dyad.Lt Dyad.zero (Dyad.sub x Dyad.q1_4) :=
        Dyad.sub_pos_of_lt (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hgt12)
      have hl : Dyad.Le (Dyad.sub x Dyad.q1_4) Dyad.one :=
        Dyad.le_trans (Dyad.sub_le_self_of_pos (Dyad.ltb_true_iff.mp rfl)) hx1
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hp,
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hl⟩
    | false =>
      have hgt34 := Dyad.leb_false_iff.mp c2
      have heq := h3 x hgt34 hx1
      have hp : Dyad.Lt Dyad.zero (Dyad.sub (Dyad.dbl x) Dyad.one) :=
        Dyad.sub_pos_of_lt (Dyad.lt_dbl_iff.mpr (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hgt34))
      have hl : Dyad.Le (Dyad.sub (Dyad.dbl x) Dyad.one) Dyad.one := by
        have h1 := Dyad.subOne_eqv_sub_one (Dyad.dbl x)
        exact (Dyad.le_congr h1 (Dyad.eqv_refl _)).mp (Dyad.subOne_le_iff.mpr (Dyad.dbl_le_iff.mpr (Dyad.le_trans hx1 (Dyad.leb_true_iff.mp rfl))))
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hp,
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hl⟩

/-- Exact 4-piece formula of `hEXP` on `(0, ∞)` (plus `FixesAboveOne hEXP`)! -/
theorem hEXP_exact :
    (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.q1_4 → Dyad.Eqv (hEXP.fwd x) (Dyad.dbl x)) ∧
    (∀ x, Dyad.Lt Dyad.q1_4 x → Dyad.Le x Dyad.q1_2 → Dyad.Eqv (hEXP.fwd x) (Dyad.add x Dyad.q1_4)) ∧
    (∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Le x Dyad.one → Dyad.Eqv (hEXP.fwd x) (Dyad.add (Dyad.half x) Dyad.q1_2)) ∧
    (∀ x, Dyad.Lt Dyad.one x → Dyad.Eqv (hEXP.fwd x) x) ∧
    FixesAboveOne hEXP := by
  have h1 : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.q1_4 → Dyad.Eqv (hEXP.fwd x) (Dyad.dbl x) := by
    intro x _ hx
    unfold hEXP DyadHomeo.comp; dsimp only
    have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hx (Dyad.leb_true_iff.mp rfl)
    have hd1 : Dyad.Le (Dyad.dbl x) Dyad.one := Dyad.dbl_le_iff.mpr (Dyad.le_trans hx (Dyad.leb_true_iff.mp rfl))
    have h4_1 : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.one := Dyad.dbl_le_iff.mpr (Dyad.dbl_le_iff.mpr hx)
    have h4_2 : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.two := Dyad.le_trans h4_1 (Dyad.leb_true_iff.mp rfl)
    have s1 := DyadHomeo.genx_of_le_one hx1
    have s2 := Dyad.eqv_trans (DyadHomeo.genx.congr s1) (DyadHomeo.genx_of_le_one hd1)
    have s3 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr s2) (DyadHomeo.lift_of_le_one _ h4_1)
    exact Dyad.eqv_trans (DyadHomeo.genX.congr s3) (Dyad.eqv_trans (DyadHomeo.genX_of_le_two h4_2) (Dyad.half_dbl _))
  have h2 : ∀ x, Dyad.Lt Dyad.q1_4 x → Dyad.Le x Dyad.q1_2 → Dyad.Eqv (hEXP.fwd x) (Dyad.add x Dyad.q1_4) := by
    intro x hlo hhi
    unfold hEXP DyadHomeo.comp; dsimp only
    have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl)
    have hd1 : Dyad.Le (Dyad.dbl x) Dyad.one := Dyad.dbl_le_iff.mpr hhi
    have h4gt1 : Dyad.Lt Dyad.one (Dyad.dbl (Dyad.dbl x)) := Dyad.lt_dbl_iff.mpr (Dyad.lt_dbl_iff.mpr hlo)
    have hsub2 : Dyad.Le (Dyad.subOne (Dyad.dbl (Dyad.dbl x))) Dyad.two :=
      Dyad.subOne_le_iff.mpr (Dyad.dbl_le_iff.mpr (Dyad.dbl_le_iff.mpr (Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl))))
    let y1 := Dyad.addOne (Dyad.half (Dyad.subOne (Dyad.mul2 (Dyad.mul2 x))))
    have hy1_eq : Dyad.Eqv (Dyad.addOne (Dyad.half (Dyad.subOne (Dyad.dbl (Dyad.dbl x))))) y1 :=
      Dyad.addOne_congr (Dyad.half_congr (Dyad.subOne_congr (Dyad.eqv_trans (Dyad.dbl_eqv_mul2 _)
        (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.dbl_eqv_mul2 _)) (Dyad.eqv_trans (Dyad.dbl_congr (Dyad.dbl_eqv_mul2 x)) (Dyad.dbl_eqv_mul2 _))))))
    have hy1_2 : Dyad.Le y1 Dyad.two := by
      unfold Dyad.Le Dyad.q1_2 at hhi; unfold y1 Dyad.Le Dyad.addOne Dyad.half Dyad.subOne Dyad.mul2 Dyad.two; dsimp only at hhi ⊢
      have h21 : (2 ^ 1 : Int) = 2 := rfl
      have hp := Dyad.pow2_pos_int x.exp
      rw [h21] at hhi; rw [Int.pow_succ]
      simp only [Int.pow_zero, Int.mul_one, Int.one_mul] at hhi ⊢; omega
    have s1 := DyadHomeo.genx_of_le_one hx1
    have s2 := Dyad.eqv_trans (DyadHomeo.genx.congr s1) (DyadHomeo.genx_of_le_one hd1)
    have s3 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr s2)
      (Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ h4gt1) (Dyad.eqv_trans (Dyad.addOne_congr (DyadHomeo.genX_of_le_two hsub2)) hy1_eq))
    refine Dyad.eqv_trans (DyadHomeo.genX.congr s3) (Dyad.eqv_trans (DyadHomeo.genX_of_le_two hy1_2) ?_)
    unfold Dyad.Eqv y1 Dyad.half Dyad.addOne Dyad.subOne Dyad.mul2 Dyad.add Dyad.q1_4; dsimp only
    rw [Int.pow_succ]; congr 1; omega
  have h3 : ∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Le x Dyad.one → Dyad.Eqv (hEXP.fwd x) (Dyad.add (Dyad.half x) Dyad.q1_2) := by
    intro x hlo hhi
    unfold hEXP DyadHomeo.comp; dsimp only
    have hdgt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := Dyad.lt_dbl_iff.mpr hlo
    have ha_gt1 : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.dbl x)) := Dyad.addOne_gt_one (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hdgt1)
    have hd2 : Dyad.Le (Dyad.dbl x) Dyad.two := Dyad.dbl_le_iff.mpr (Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl))
    have hy2 : Dyad.Le (Dyad.addOne x) Dyad.two := Dyad.addOne_le_iff.mpr (Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl))
    have s1 := DyadHomeo.genx_of_le_one hhi
    have s2 := Dyad.eqv_trans (DyadHomeo.genx.congr s1) (DyadHomeo.genx_of_gt_one hdgt1)
    have s3 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr s2)
      (Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ ha_gt1)
        (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genX.congr (Dyad.subOne_addOne _))
          (Dyad.eqv_trans (DyadHomeo.genX_of_le_two hd2) (Dyad.half_dbl x)))))
    refine Dyad.eqv_trans (DyadHomeo.genX.congr s3) (Dyad.eqv_trans (DyadHomeo.genX_of_le_two hy2) ?_)
    refine Dyad.eqv_trans (Dyad.half_eqv_scale2 (Dyad.addOne x))
      (Dyad.eqv_trans (Dyad.scale2_congr (-1) (Dyad.addOne_eqv_add_one x))
        (Dyad.eqv_trans (Dyad.scale2_add_dyad x Dyad.one (-1)) ?_))
    exact Dyad.add_congr (Dyad.scale2_neg_one x) (Dyad.eqb_true_iff.mp rfl)
  have h4 : ∀ x, Dyad.Lt Dyad.one x → Dyad.Eqv (hEXP.fwd x) x := by
    intro x hgt1
    unfold hEXP DyadHomeo.comp; dsimp only
    have ha_gt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := Dyad.addOne_gt_one (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hgt1)
    have ha2_gt1 : Dyad.Lt Dyad.one (Dyad.addOne (Dyad.addOne x)) := Dyad.addOne_gt_one (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) ha_gt1)
    have ha_gt2 : Dyad.Lt Dyad.two (Dyad.addOne x) := Dyad.lt_addOne_iff.mpr (Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp rfl) hgt1)
    have s1 := DyadHomeo.genx_of_gt_one hgt1
    have s2 := Dyad.eqv_trans (DyadHomeo.genx.congr s1) (DyadHomeo.genx_of_gt_one ha_gt1)
    have s3 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr s2)
      (Dyad.eqv_trans (DyadHomeo.lift_of_gt_one _ ha2_gt1)
        (Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genX.congr (Dyad.subOne_addOne _))
          (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two ha_gt2) (Dyad.subOne_addOne x)))))
    exact Dyad.eqv_trans (DyadHomeo.genX.congr s3) (Dyad.eqv_trans (DyadHomeo.genX_of_gt_two ha_gt2) (Dyad.subOne_addOne x))
  refine ⟨h1, h2, h3, h4, ?_, h4⟩
  intro x hx0 hx1
  cases c1 : Dyad.leb x Dyad.q1_4 with
  | true =>
    have hle := Dyad.leb_true_iff.mp c1
    have heq := h1 x hx0 hle
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp (Dyad.dbl_pos hx0),
           (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp
             (Dyad.dbl_le_iff.mpr (Dyad.le_trans hle (Dyad.leb_true_iff.mp rfl)))⟩
  | false =>
    have hgt14 := Dyad.leb_false_iff.mp c1
    cases c2 : Dyad.leb x Dyad.q1_2 with
    | true =>
      have hle12 := Dyad.leb_true_iff.mp c2
      have heq := h2 x hgt14 hle12
      have hp : Dyad.Lt Dyad.zero (Dyad.add x Dyad.q1_4) := Dyad.add_pos_of_pos hx0 (Dyad.ltb_true_iff.mp rfl)
      have hl : Dyad.Le (Dyad.add x Dyad.q1_4) Dyad.one :=
        Dyad.le_trans (Dyad.add_le_add_right hle12) (Dyad.leb_true_iff.mp rfl)
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hp,
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hl⟩
    | false =>
      have hgt12 := Dyad.leb_false_iff.mp c2
      have heq := h3 x hgt12 hx1
      have hp : Dyad.Lt Dyad.zero (Dyad.add (Dyad.half x) Dyad.q1_2) := Dyad.add_pos_of_pos (Dyad.half_pos hx0) (Dyad.ltb_true_iff.mp rfl)
      have hh12 : Dyad.Le (Dyad.half x) Dyad.q1_2 := Dyad.half_le_iff.mpr (Dyad.le_trans hx1 (Dyad.leb_true_iff.mp rfl))
      have hl : Dyad.Le (Dyad.add (Dyad.half x) Dyad.q1_2) Dyad.one :=
        Dyad.le_trans (Dyad.add_le_add_right hh12) (Dyad.leb_true_iff.mp rfl)
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heq)).mp hp,
             (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp hl⟩

theorem hEXP_hFC_inv (x : Dyad) : Dyad.Eqv (hEXP.fwd (hFC.fwd x)) x := by
  unfold hEXP hFC DyadHomeo.comp; dsimp only
  have s1 := DyadHomeo.genx.congr (genx_genX_inv (DyadHomeo.genX.fwd ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd x))))
  have s2 := Dyad.eqv_trans s1 (genx_genX_inv ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd x)))
  have s3 := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genX).congr s2)
    (lift_comp_inv (fun y hy => genx_pos hy) (fun y _ => genX_genx_inv y) (DyadHomeo.genx.fwd x))
  exact Dyad.eqv_trans (DyadHomeo.genX.congr s3) (genX_genx_inv x)

theorem hEXP_iter_hFC_iter_inv (m : Nat) (x : Dyad) :
    Dyad.Eqv ((DyadHomeo.iter hEXP m).fwd ((DyadHomeo.iter hFC m).fwd x)) x := by
  induction m generalizing x with
  | zero => exact Dyad.eqv_refl x
  | succ n ih =>
    have hcomm : HomeoEqv (DyadHomeo.iter hEXP (n + 1)) (DyadHomeo.comp hEXP (DyadHomeo.iter hEXP n)) := by
      have h1 := DyadHomeo.iter_add hEXP 1 n; rw [Nat.add_comm] at h1; exact h1
    exact Dyad.eqv_trans (hcomm _) (Dyad.eqv_trans ((DyadHomeo.iter hEXP n).congr (hEXP_hFC_inv _)) (ih x))

/-- **THEOREM 2.1 (`theorem_bumpBF1_exact_4piece`)**:
    Exact 4-piece piecewise-affine formula of `BUMP_BF_1 = λx. EXP (L_OP FC x)` on `(0, ∞)`! -/
theorem theorem_bumpBF1_exact_4piece :
    (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.q1_8 → Dyad.Eqv (hBumpBF1.fwd x) x) ∧
    (∀ x, Dyad.Lt Dyad.q1_8 x → Dyad.Le x Dyad.q1_4 → Dyad.Eqv (hBumpBF1.fwd x) (Dyad.sub (Dyad.dbl x) Dyad.q1_8)) ∧
    (∀ x, Dyad.Lt Dyad.q1_4 x → Dyad.Le x Dyad.q1_2 → Dyad.Eqv (hBumpBF1.fwd x) (Dyad.add (Dyad.half x) Dyad.q1_4)) ∧
    (∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Eqv (hBumpBF1.fwd x) x) ∧
    FixesAboveOne hBumpBF1 := by
  rcases hFC_exact with ⟨fc1, fc2, fc3, _, fcFix⟩
  rcases hEXP_exact with ⟨ex1, ex2, ex3, _, exFix⟩
  rcases conjHalf_exact fcFix with ⟨c1fc_lo, c1fc_hi, c1fcFix⟩
  rcases conjHalf_exact c1fcFix with ⟨c2fc_lo, c2fc_hi, c2fcFix⟩
  rcases conjHalf_exact exFix with ⟨c1ex_lo, c1ex_hi, c1exFix⟩
  have hB1 : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.q1_8 → Dyad.Eqv (hBumpBF1.fwd x) x := by
    intro x hx0 hle
    unfold hBumpBF1 DyadHomeo.comp; dsimp only
    have hx12 : Dyad.Le x Dyad.q1_2 := Dyad.le_trans hle (Dyad.leb_true_iff.mp rfl)
    have hd12 : Dyad.Le (Dyad.dbl x) Dyad.q1_2 := Dyad.dbl_le_iff.mpr (Dyad.le_trans hle (Dyad.leb_true_iff.mp rfl))
    have h4_12 : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.q1_2 := Dyad.dbl_le_iff.mpr (Dyad.dbl_le_iff.mpr hle)
    have hfc_x : Dyad.Eqv ((conjHalf (conjHalf hFC)).fwd x) (Dyad.half x) := by
      refine Dyad.eqv_trans (c2fc_lo x hx0 hx12) (Dyad.half_congr (Dyad.eqv_trans (c1fc_lo (Dyad.dbl x) (Dyad.dbl_pos hx0) hd12) ?_))
      exact Dyad.eqv_trans (Dyad.half_congr (fc1 _ (Dyad.dbl_pos (Dyad.dbl_pos hx0)) h4_12))
        (Dyad.eqv_trans (Dyad.half_congr (Dyad.half_dbl _)) (Dyad.half_dbl x))
    have hh12 : Dyad.Le (Dyad.half x) Dyad.q1_2 := Dyad.half_le_iff.mpr (Dyad.le_trans hle (Dyad.leb_true_iff.mp rfl))
    have hdh_14 : Dyad.Le (Dyad.dbl (Dyad.half x)) Dyad.q1_4 :=
      (Dyad.le_congr (Dyad.dbl_half x) (Dyad.eqv_refl _)).mpr (Dyad.le_trans hle (Dyad.leb_true_iff.mp rfl))
    have hdh_0 : Dyad.Lt Dyad.zero (Dyad.dbl (Dyad.half x)) := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.dbl_half x)).mpr hx0
    refine Dyad.eqv_trans ((conjHalf hEXP).congr hfc_x) (Dyad.eqv_trans (c1ex_lo _ (Dyad.half_pos hx0) hh12) ?_)
    exact Dyad.eqv_trans (Dyad.half_congr (Dyad.eqv_trans (ex1 _ hdh_0 hdh_14) (Dyad.dbl_congr (Dyad.dbl_half x)))) (Dyad.half_dbl x)
  have hB2 : ∀ x, Dyad.Lt Dyad.q1_8 x → Dyad.Le x Dyad.q1_4 → Dyad.Eqv (hBumpBF1.fwd x) (Dyad.sub (Dyad.dbl x) Dyad.q1_8) := by
    intro x hlo hhi
    have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hlo
    have hx12 : Dyad.Le x Dyad.q1_2 := Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl)
    have hd12 : Dyad.Le (Dyad.dbl x) Dyad.q1_2 := Dyad.dbl_le_iff.mpr hhi
    unfold hBumpBF1 DyadHomeo.comp; dsimp only
    cases hmid : Dyad.leb x Dyad.q3_16 with
    | true =>
      have hle316 := Dyad.leb_true_iff.mp hmid
      have h4lo : Dyad.Lt Dyad.q1_2 (Dyad.dbl (Dyad.dbl x)) := Dyad.lt_dbl_iff.mpr (Dyad.lt_dbl_iff.mpr hlo)
      have h4hi : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.q3_4 := Dyad.dbl_le_iff.mpr (Dyad.dbl_le_iff.mpr hle316)
      let y := Dyad.sub x ⟨1, 4⟩
      have hfc_x : Dyad.Eqv ((conjHalf (conjHalf hFC)).fwd x) y := by
        have hs1 := c2fc_lo x hx0 hx12
        have hs2 := Dyad.half_congr (c1fc_lo (Dyad.dbl x) (Dyad.dbl_pos hx0) hd12)
        have h4 : Dyad.Eqv (Dyad.dbl (Dyad.dbl x)) (Dyad.scale2 x 2) :=
          Dyad.eqv_trans (Dyad.dbl_eqv_scale2 _) (Dyad.eqv_trans (Dyad.scale2_congr 1 (Dyad.dbl_eqv_scale2 x)) (Dyad.scale2_scale2 x 1 1))
        have hs3 := Dyad.half_congr (Dyad.half_congr (Dyad.eqv_trans (fc2 _ h4lo h4hi) (Dyad.sub_congr h4 (Dyad.eqv_refl Dyad.q1_4))))
        have hs4 : Dyad.Eqv (Dyad.half (Dyad.half (Dyad.sub (Dyad.scale2 x 2) Dyad.q1_4))) y := by
          refine Dyad.eqv_trans (Dyad.half_eqv_scale2 _) (Dyad.eqv_trans (Dyad.scale2_congr (-1) (Dyad.half_eqv_scale2 _))
            (Dyad.eqv_trans (Dyad.scale2_scale2 _ (-1) (-1)) (Dyad.eqv_trans (Dyad.scale2_sub_dyad _ _ (-2)) ?_)))
          exact Dyad.sub_congr (Dyad.scale2_scale2_neg x 2) (Dyad.eqb_true_iff.mp rfl)
        exact Dyad.eqv_trans hs1 (Dyad.eqv_trans hs2 (Dyad.eqv_trans hs3 hs4))
      have hy0 : Dyad.Lt Dyad.zero y := Dyad.sub_pos_of_lt (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hlo)
      have hy18 : Dyad.Le y Dyad.q1_8 := Dyad.sub_le_iff_le_add.mpr (Dyad.le_trans hle316 (Dyad.leb_true_iff.mp rfl))
      have hy12 : Dyad.Le y Dyad.q1_2 := Dyad.le_trans hy18 (Dyad.leb_true_iff.mp rfl)
      have hdy14 : Dyad.Le (Dyad.dbl y) Dyad.q1_4 := Dyad.dbl_le_iff.mpr hy18
      refine Dyad.eqv_trans ((conjHalf hEXP).congr hfc_x) (Dyad.eqv_trans (c1ex_lo y hy0 hy12) ?_)
      refine Dyad.eqv_trans (Dyad.half_congr (ex1 _ (Dyad.dbl_pos hy0) hdy14)) (Dyad.eqv_trans (Dyad.half_dbl _) ?_)
      refine Dyad.eqv_trans (Dyad.dbl_eqv_scale2 y) (Dyad.eqv_trans (Dyad.scale2_sub_dyad x ⟨1, 4⟩ 1) ?_)
      exact Dyad.sub_congr (Dyad.scale2_one x) (Dyad.eqb_true_iff.mp rfl)
    | false =>
      have hgt316 := Dyad.leb_false_iff.mp hmid
      have h4lo : Dyad.Lt Dyad.q3_4 (Dyad.dbl (Dyad.dbl x)) := Dyad.lt_dbl_iff.mpr (Dyad.lt_dbl_iff.mpr hgt316)
      have h4hi : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.one := Dyad.dbl_le_iff.mpr (Dyad.dbl_le_iff.mpr hhi)
      let y := Dyad.sub (Dyad.dbl x) Dyad.q1_4
      have hfc_x : Dyad.Eqv ((conjHalf (conjHalf hFC)).fwd x) y := by
        have hs1 := c2fc_lo x hx0 hx12
        have hs2 := Dyad.half_congr (c1fc_lo (Dyad.dbl x) (Dyad.dbl_pos hx0) hd12)
        have h8 : Dyad.Eqv (Dyad.dbl (Dyad.dbl (Dyad.dbl x))) (Dyad.scale2 x 3) :=
          Dyad.eqv_trans (Dyad.dbl_eqv_scale2 _) (Dyad.eqv_trans (Dyad.scale2_congr 1 (Dyad.eqv_trans (Dyad.dbl_eqv_scale2 _)
            (Dyad.eqv_trans (Dyad.scale2_congr 1 (Dyad.dbl_eqv_scale2 x)) (Dyad.scale2_scale2 x 1 1)))) (Dyad.scale2_scale2 x 2 1))
        have hs3 := Dyad.half_congr (Dyad.half_congr (Dyad.eqv_trans (fc3 _ h4lo h4hi) (Dyad.sub_congr h8 (Dyad.eqv_refl Dyad.one))))
        have hs4 : Dyad.Eqv (Dyad.half (Dyad.half (Dyad.sub (Dyad.scale2 x 3) Dyad.one))) y := by
          refine Dyad.eqv_trans (Dyad.half_eqv_scale2 _) (Dyad.eqv_trans (Dyad.scale2_congr (-1) (Dyad.half_eqv_scale2 _))
            (Dyad.eqv_trans (Dyad.scale2_scale2 _ (-1) (-1)) (Dyad.eqv_trans (Dyad.scale2_sub_dyad _ _ (-2)) ?_)))
          exact Dyad.sub_congr (Dyad.eqv_trans (Dyad.scale2_scale2 x 3 (-2)) (Dyad.scale2_one x)) (Dyad.eqb_true_iff.mp rfl)
        exact Dyad.eqv_trans hs1 (Dyad.eqv_trans hs2 (Dyad.eqv_trans hs3 hs4))
      have hy18 : Dyad.Lt Dyad.q1_8 y := Dyad.lt_sub_iff_add_lt.mpr (Dyad.lt_dbl_iff.mpr (Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp rfl) hgt316))
      have hy14 : Dyad.Le y Dyad.q1_4 := Dyad.sub_le_iff_le_add.mpr (Dyad.dbl_le_iff.mpr (Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl)))
      have hy0 : Dyad.Lt Dyad.zero y := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hy18
      have hy12 : Dyad.Le y Dyad.q1_2 := Dyad.le_trans hy14 (Dyad.leb_true_iff.mp rfl)
      refine Dyad.eqv_trans ((conjHalf hEXP).congr hfc_x) (Dyad.eqv_trans (c1ex_lo y hy0 hy12) ?_)
      refine Dyad.eqv_trans (Dyad.half_congr (ex2 _ (Dyad.lt_dbl_iff.mpr hy18) (Dyad.dbl_le_iff.mpr hy14))) ?_
      refine Dyad.eqv_trans (Dyad.half_eqv_scale2 _) (Dyad.eqv_trans (Dyad.scale2_add_dyad _ _ (-1)) ?_)
      have hq48 : Dyad.Eqv (Dyad.scale2 Dyad.q1_4 (-1)) Dyad.q1_8 := Dyad.eqb_true_iff.mp rfl
      refine Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (Dyad.scale2_neg_one _) (Dyad.half_dbl y)) hq48) ?_
      -- `(2x - 1/4) + 1/8 = 2x - 1/8`
      have hsub : Dyad.Eqv (Dyad.add (Dyad.sub (Dyad.dbl x) Dyad.q1_4) Dyad.q1_8) (Dyad.sub (Dyad.dbl x) Dyad.q1_8) := by
        have h1 : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub (Dyad.dbl x) Dyad.q1_4) Dyad.q1_8) Dyad.q1_8) (Dyad.dbl x) :=
          Dyad.eqv_trans (Dyad.add_assoc _ Dyad.q1_8 Dyad.q1_8)
            (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqb_true_iff.mp rfl)) (Dyad.add_sub_cancel _ Dyad.q1_4))
        exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ Dyad.q1_8)) (Dyad.sub_congr h1 (Dyad.eqv_refl Dyad.q1_8))
      exact hsub
  have hB3 : ∀ x, Dyad.Lt Dyad.q1_4 x → Dyad.Le x Dyad.q1_2 → Dyad.Eqv (hBumpBF1.fwd x) (Dyad.add (Dyad.half x) Dyad.q1_4) := by
    intro x hlo hhi
    have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hlo
    have hd12 : Dyad.Lt Dyad.q1_2 (Dyad.dbl x) := Dyad.lt_dbl_iff.mpr hlo
    have hd1 : Dyad.Le (Dyad.dbl x) Dyad.one := Dyad.dbl_le_iff.mpr hhi
    have hfc_id : Dyad.Eqv ((conjHalf (conjHalf hFC)).fwd x) x :=
      Dyad.eqv_trans (c2fc_lo x hx0 hhi) (Dyad.eqv_trans (Dyad.half_congr (c1fc_hi _ hd12)) (Dyad.half_dbl x))
    unfold hBumpBF1 DyadHomeo.comp; dsimp only
    refine Dyad.eqv_trans ((conjHalf hEXP).congr hfc_id) (Dyad.eqv_trans (c1ex_lo x hx0 hhi) ?_)
    refine Dyad.eqv_trans (Dyad.half_congr (Dyad.eqv_trans (ex3 _ hd12 hd1) (Dyad.add_congr (Dyad.half_dbl x) (Dyad.eqv_refl _)))) ?_
    refine Dyad.eqv_trans (Dyad.half_eqv_scale2 _) (Dyad.eqv_trans (Dyad.scale2_add_dyad x Dyad.q1_2 (-1)) ?_)
    exact Dyad.add_congr (Dyad.scale2_neg_one x) (Dyad.eqb_true_iff.mp rfl)
  have hB4 : ∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Eqv (hBumpBF1.fwd x) x := by
    intro x hlo; unfold hBumpBF1 DyadHomeo.comp; dsimp only
    exact Dyad.eqv_trans ((conjHalf hEXP).congr (c2fc_hi x hlo)) (c1ex_hi x hlo)
  exact ⟨hB1, hB2, hB3, hB4, fixesAboveOne_comp c2fcFix c1exFix⟩

/-- **THEOREM 2.2 (`theorem_combBF_exact_2powk_bumps`)**:
    For ALL `k : Nat`, `hCombBF k` has **EXACTLY `2^k` disjoint localized bumps** on
    `(2^{-(2m+3)}, 2^{-(2m+1)}]` (`m = 0 .. 2^k - 1`), and is exact `id` on
    `(0, 2^{-(2 * 2^k + 1)}]` and on `(1/2, ∞)`! -/
theorem theorem_combBF_exact_2powk_bumps :
    ∀ k : Nat,
      (∀ m, m < 2 ^ k → ∀ x, Dyad.Lt (Dyad.pow2Neg (2 * m + 3)) x → Dyad.Le x (Dyad.pow2Neg (2 * m + 2)) →
        Dyad.Eqv ((hCombBF k).fwd x) (Dyad.sub (Dyad.dbl x) (Dyad.pow2Neg (2 * m + 3)))) ∧
      (∀ m, m < 2 ^ k → ∀ x, Dyad.Lt (Dyad.pow2Neg (2 * m + 2)) x → Dyad.Le x (Dyad.pow2Neg (2 * m + 1)) →
        Dyad.Eqv ((hCombBF k).fwd x) (Dyad.add (Dyad.half x) (Dyad.pow2Neg (2 * m + 2)))) ∧
      (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.pow2Neg (2 * 2 ^ k + 1)) → Dyad.Eqv ((hCombBF k).fwd x) x) ∧
      (∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Eqv ((hCombBF k).fwd x) x) ∧
      FixesAboveOne (hCombBF k) := by
  intro k; induction k with
  | zero =>
    rcases theorem_bumpBF1_exact_4piece with ⟨b1, b2, b3, b4, bfix⟩
    refine ⟨?_, ?_, ?_, b4, bfix⟩
    · intro m hm x hlo hhi; have hm0 : m = 0 := by simp at hm; omega
      subst hm0; exact b2 x hlo hhi
    · intro m hm x hlo hhi; have hm0 : m = 0 := by simp at hm; omega
      subst hm0; exact b3 x hlo hhi
    · intro x hx0 hhi; exact b1 x hx0 hhi
  | succ n ih =>
    rcases ih with ⟨ihL, ihR, ihLow, ihHigh, ihFix⟩
    rcases conjHalfIter_exact ihFix (2 ^ (n + 1)) with ⟨cLo, cHi, cFix⟩
    have hsh : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have hleft_shift : ∀ m, m < 2 ^ n → ∀ x,
        Dyad.Lt (Dyad.pow2Neg (2 * (m + 2 ^ n) + 3)) x → Dyad.Le x (Dyad.pow2Neg (2 * (m + 2 ^ n) + 2)) →
        Dyad.Eqv ((hCombBF (n + 1)).fwd x) (Dyad.sub (Dyad.dbl x) (Dyad.pow2Neg (2 * (m + 2 ^ n) + 3))) := by
      intro m hm x hlo hhi
      have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo
      have hx_sh : Dyad.Le x (Dyad.pow2Neg (2 ^ (n + 1))) := Dyad.le_trans hhi (Dyad.pow2Neg_le_pow2Neg (by omega))
      have hsc_lo : Dyad.Lt (Dyad.pow2Neg (2 * m + 3)) (Dyad.scale2 x ((2 ^ (n + 1) : Nat) : Int)) := by
        have h1 := (Dyad.scale2_lt_iff ((2 ^ (n + 1) : Nat) : Int)).mpr hlo
        have h2 := Dyad.scale2_pow2Neg_pos (2 * (m + 2 ^ n) + 3) (2 ^ (n + 1)) (by omega)
        rw [show 2 * (m + 2 ^ n) + 3 - 2 ^ (n + 1) = 2 * m + 3 by omega] at h2
        exact (Dyad.lt_congr h2 (Dyad.eqv_refl _)).mp h1
      have hsc_hi : Dyad.Le (Dyad.scale2 x ((2 ^ (n + 1) : Nat) : Int)) (Dyad.pow2Neg (2 * m + 2)) := by
        have h1 := (Dyad.scale2_le_iff ((2 ^ (n + 1) : Nat) : Int)).mpr hhi
        have h2 := Dyad.scale2_pow2Neg_pos (2 * (m + 2 ^ n) + 2) (2 ^ (n + 1)) (by omega)
        rw [show 2 * (m + 2 ^ n) + 2 - 2 ^ (n + 1) = 2 * m + 2 by omega] at h2
        exact (Dyad.le_congr (Dyad.eqv_refl _) h2).mp h1
      have hy_eq : Dyad.Eqv ((conjHalfIter (2 ^ (n + 1)) (hCombBF n)).fwd x)
          (Dyad.sub (Dyad.dbl x) (Dyad.pow2Neg (2 * (m + 2 ^ n) + 3))) := by
        refine Dyad.eqv_trans (cLo x hx0 hx_sh) (Dyad.eqv_trans (Dyad.scale2_congr _ (ihL m hm _ hsc_lo hsc_hi)) ?_)
        refine Dyad.eqv_trans (Dyad.scale2_sub_dyad _ _ _) (Dyad.sub_congr ?_ ?_)
        · refine Dyad.eqv_trans (Dyad.scale2_congr _ (Dyad.dbl_eqv_scale2 _))
            (Dyad.eqv_trans (Dyad.scale2_scale2 _ 1 _) (Dyad.eqv_trans (Dyad.scale2_scale2 _ _ _) ?_))
          rw [show ((2 ^ (n + 1) : Nat) : Int) + (1 + -((2 ^ (n + 1) : Nat) : Int)) = 1 by omega]
          exact Dyad.eqv_symm (Dyad.dbl_eqv_scale2 x)
        · have h3 := Dyad.scale2_pow2Neg_int (2 * m + 3) (-((2 ^ (n + 1) : Nat) : Int)) (2 ^ (n + 1)) rfl
          rwa [show 2 * m + 3 + 2 ^ (n + 1) = 2 * (m + 2 ^ n) + 3 by omega] at h3
      have hy0 : Dyad.Lt Dyad.zero (Dyad.sub (Dyad.dbl x) (Dyad.pow2Neg (2 * (m + 2 ^ n) + 3))) :=
        Dyad.sub_pos_of_lt (Dyad.lt_dbl_iff.mpr (Dyad.lt_of_le_of_lt (Dyad.pow2Neg_le_pow2Neg (by unfold Dyad.pow2Neg; dsimp only; omega)) hlo))
      have hy_low : Dyad.Le (Dyad.sub (Dyad.dbl x) (Dyad.pow2Neg (2 * (m + 2 ^ n) + 3))) (Dyad.pow2Neg (2 * 2 ^ n + 1)) := by
        have h1 : Dyad.Le (Dyad.dbl x) (Dyad.pow2Neg (2 * (m + 2 ^ n) + 1)) := Dyad.dbl_le_iff.mpr hhi
        exact Dyad.le_trans (Dyad.le_trans (Dyad.sub_le_self_of_pos (Dyad.pow2Neg_pos _)) h1) (Dyad.pow2Neg_le_pow2Neg (by omega))
      exact Dyad.eqv_trans ((hCombBF n).congr hy_eq) (ihLow _ hy0 hy_low)
    have hright_shift : ∀ m, m < 2 ^ n → ∀ x,
        Dyad.Lt (Dyad.pow2Neg (2 * (m + 2 ^ n) + 2)) x → Dyad.Le x (Dyad.pow2Neg (2 * (m + 2 ^ n) + 1)) →
        Dyad.Eqv ((hCombBF (n + 1)).fwd x) (Dyad.add (Dyad.half x) (Dyad.pow2Neg (2 * (m + 2 ^ n) + 2))) := by
      intro m hm x hlo hhi
      have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hlo
      have hx_sh : Dyad.Le x (Dyad.pow2Neg (2 ^ (n + 1))) := Dyad.le_trans hhi (Dyad.pow2Neg_le_pow2Neg (by omega))
      have hsc_lo : Dyad.Lt (Dyad.pow2Neg (2 * m + 2)) (Dyad.scale2 x ((2 ^ (n + 1) : Nat) : Int)) := by
        have h1 := (Dyad.scale2_lt_iff ((2 ^ (n + 1) : Nat) : Int)).mpr hlo
        have h2 := Dyad.scale2_pow2Neg_pos (2 * (m + 2 ^ n) + 2) (2 ^ (n + 1)) (by omega)
        rw [show 2 * (m + 2 ^ n) + 2 - 2 ^ (n + 1) = 2 * m + 2 by omega] at h2
        exact (Dyad.lt_congr h2 (Dyad.eqv_refl _)).mp h1
      have hsc_hi : Dyad.Le (Dyad.scale2 x ((2 ^ (n + 1) : Nat) : Int)) (Dyad.pow2Neg (2 * m + 1)) := by
        have h1 := (Dyad.scale2_le_iff ((2 ^ (n + 1) : Nat) : Int)).mpr hhi
        have h2 := Dyad.scale2_pow2Neg_pos (2 * (m + 2 ^ n) + 1) (2 ^ (n + 1)) (by omega)
        rw [show 2 * (m + 2 ^ n) + 1 - 2 ^ (n + 1) = 2 * m + 1 by omega] at h2
        exact (Dyad.le_congr (Dyad.eqv_refl _) h2).mp h1
      have hy_eq : Dyad.Eqv ((conjHalfIter (2 ^ (n + 1)) (hCombBF n)).fwd x)
          (Dyad.add (Dyad.half x) (Dyad.pow2Neg (2 * (m + 2 ^ n) + 2))) := by
        refine Dyad.eqv_trans (cLo x hx0 hx_sh) (Dyad.eqv_trans (Dyad.scale2_congr _ (ihR m hm _ hsc_lo hsc_hi)) ?_)
        refine Dyad.eqv_trans (Dyad.scale2_add_dyad _ _ _) (Dyad.add_congr ?_ ?_)
        · refine Dyad.eqv_trans (Dyad.scale2_congr _ (Dyad.half_eqv_scale2 _))
            (Dyad.eqv_trans (Dyad.scale2_scale2 _ (-1) _) (Dyad.eqv_trans (Dyad.scale2_scale2 _ _ _) ?_))
          rw [show ((2 ^ (n + 1) : Nat) : Int) + (-1 + -((2 ^ (n + 1) : Nat) : Int)) = -1 by omega]
          exact Dyad.eqv_symm (Dyad.half_eqv_scale2 x)
        · have h3 := Dyad.scale2_pow2Neg_int (2 * m + 2) (-((2 ^ (n + 1) : Nat) : Int)) (2 ^ (n + 1)) rfl
          rwa [show 2 * m + 2 + 2 ^ (n + 1) = 2 * (m + 2 ^ n) + 2 by omega] at h3
      have hy0 : Dyad.Lt Dyad.zero (Dyad.add (Dyad.half x) (Dyad.pow2Neg (2 * (m + 2 ^ n) + 2))) :=
        Dyad.add_pos_of_pos (Dyad.half_pos hx0) (Dyad.pow2Neg_pos _)
      have hy_low : Dyad.Le (Dyad.add (Dyad.half x) (Dyad.pow2Neg (2 * (m + 2 ^ n) + 2))) (Dyad.pow2Neg (2 * 2 ^ n + 1)) := by
        let e := 2 * (m + 2 ^ n) + 1
        have hhalf_le : Dyad.Le (Dyad.half x) (Dyad.pow2Neg (e + 1)) := by
          have hdbl_eq : Dyad.Eqv (Dyad.dbl (Dyad.pow2Neg (e + 1))) (Dyad.pow2Neg e) :=
            Dyad.eqv_trans (Dyad.dbl_eqv_mul2 _) (by
              unfold Dyad.Eqv Dyad.pow2Neg; dsimp only
              rw [Int.one_mul, Int.mul_one, Int.pow_succ (2 : Int) e, Int.mul_comm])
          exact Dyad.half_le_iff.mpr ((Dyad.le_congr (Dyad.eqv_refl x) (Dyad.eqv_symm hdbl_eq)).mp hhi)
        have hsum_le : Dyad.Le (Dyad.add (Dyad.half x) (Dyad.pow2Neg (e + 1))) (Dyad.add (Dyad.pow2Neg (e + 1)) (Dyad.pow2Neg (e + 1))) :=
          Dyad.add_le_add_right hhalf_le
        exact Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_refl _) (Dyad.pow2Neg_add_self e)).mp hsum_le) (Dyad.pow2Neg_le_pow2Neg (by omega))
      exact Dyad.eqv_trans ((hCombBF n).congr hy_eq) (ihLow _ hy0 hy_low)
    have cHiHalf : ∀ x, Dyad.Lt (Dyad.pow2Neg (2 ^ (n + 1) + 1)) x →
        Dyad.Eqv ((conjHalfIter (2 ^ (n + 1)) (hCombBF n)).fwd x) x := by
      intro x hx
      cases hc : Dyad.leb x (Dyad.pow2Neg (2 ^ (n + 1))) with
      | false => exact cHi x (Dyad.leb_false_iff.mp hc)
      | true =>
        have hxle := Dyad.leb_true_iff.mp hc
        have hx0 := Dyad.lt_trans (Dyad.pow2Neg_pos _) hx
        have hgt12 : Dyad.Lt Dyad.q1_2 (Dyad.scale2 x ((2 ^ (n + 1) : Nat) : Int)) := by
          have h1 := (Dyad.scale2_lt_iff ((2 ^ (n + 1) : Nat) : Int)).mpr hx
          have h2 := Dyad.scale2_pow2Neg_pos (2 ^ (n + 1) + 1) (2 ^ (n + 1)) (by omega)
          rw [show 2 ^ (n + 1) + 1 - 2 ^ (n + 1) = 1 by omega] at h2
          exact (Dyad.lt_congr h2 (Dyad.eqv_refl _)).mp h1
        exact Dyad.eqv_trans (cLo x hx0 hxle) (Dyad.eqv_trans (Dyad.scale2_congr _ (ihHigh _ hgt12)) (Dyad.scale2_scale2_neg x _))
    refine ⟨?_, ?_, ?_, ?_, fixesAboveOne_comp cFix ihFix⟩
    · intro m hm x hlo hhi
      by_cases hlt : m < 2 ^ n
      · have hgt : Dyad.Lt (Dyad.pow2Neg (2 ^ (n + 1) + 1)) x := Dyad.lt_of_le_of_lt (Dyad.pow2Neg_le_pow2Neg (by omega)) hlo
        exact Dyad.eqv_trans ((hCombBF n).congr (cHiHalf x hgt)) (ihL m hlt x hlo hhi)
      · have hm' : m - 2 ^ n < 2 ^ n := by omega
        have heq : m - 2 ^ n + 2 ^ n = m := by omega
        have hres := hleft_shift (m - 2 ^ n) hm' x (by rwa [heq]) (by rwa [heq])
        rwa [heq] at hres
    · intro m hm x hlo hhi
      by_cases hlt : m < 2 ^ n
      · have hgt : Dyad.Lt (Dyad.pow2Neg (2 ^ (n + 1) + 1)) x := Dyad.lt_of_le_of_lt (Dyad.pow2Neg_le_pow2Neg (by omega)) hlo
        exact Dyad.eqv_trans ((hCombBF n).congr (cHiHalf x hgt)) (ihR m hlt x hlo hhi)
      · have hm' : m - 2 ^ n < 2 ^ n := by omega
        have heq : m - 2 ^ n + 2 ^ n = m := by omega
        have hres := hright_shift (m - 2 ^ n) hm' x (by rwa [heq]) (by rwa [heq])
        rwa [heq] at hres
    · intro x hx0 hhi
      have hx_sh : Dyad.Le x (Dyad.pow2Neg (2 ^ (n + 1))) := Dyad.le_trans hhi (Dyad.pow2Neg_le_pow2Neg (by omega))
      have hsc_0 : Dyad.Lt Dyad.zero (Dyad.scale2 x ((2 ^ (n + 1) : Nat) : Int)) :=
        (Dyad.lt_congr (Dyad.scale2_zero_dyad _) (Dyad.eqv_refl _)).mp ((Dyad.scale2_lt_iff ((2 ^ (n + 1) : Nat) : Int)).mpr hx0)
      have hsc_hi : Dyad.Le (Dyad.scale2 x ((2 ^ (n + 1) : Nat) : Int)) (Dyad.pow2Neg (2 * 2 ^ n + 1)) := by
        have h1 := (Dyad.scale2_le_iff ((2 ^ (n + 1) : Nat) : Int)).mpr hhi
        have h2 := Dyad.scale2_pow2Neg_pos (2 * 2 ^ (n + 1) + 1) (2 ^ (n + 1)) (by omega)
        rw [show 2 * 2 ^ (n + 1) + 1 - 2 ^ (n + 1) = 2 * 2 ^ n + 1 by omega] at h2
        exact (Dyad.le_congr (Dyad.eqv_refl _) h2).mp h1
      have hc_id : Dyad.Eqv ((conjHalfIter (2 ^ (n + 1)) (hCombBF n)).fwd x) x :=
        Dyad.eqv_trans (cLo x hx0 hx_sh) (Dyad.eqv_trans (Dyad.scale2_congr _ (ihLow _ hsc_0 hsc_hi)) (Dyad.scale2_scale2_neg x _))
      have hx_low : Dyad.Le x (Dyad.pow2Neg (2 * 2 ^ n + 1)) := Dyad.le_trans hhi (Dyad.pow2Neg_le_pow2Neg (by omega))
      exact Dyad.eqv_trans ((hCombBF n).congr hc_id) (ihLow x hx0 hx_low)
    · intro x hgt
      have hsh1 : Dyad.Lt (Dyad.pow2Neg (2 ^ (n + 1))) x :=
        Dyad.lt_of_le_of_lt (Dyad.pow2Neg_le_pow2Neg (by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega)) hgt
      exact Dyad.eqv_trans ((hCombBF n).congr (cHi x hsh1)) (ihHigh x hgt)

-- =============================================================================
-- Exact Dyadic Band Semantics of `hFC^M` & `hEXP^2` (`2^k` Distinct Slopes!)
-- =============================================================================

/-- Open dyadic band `U_j := (1 - 2^{-(j+1)}, 1 - 2^{-(j+2)})`. -/
def inBand (j : Nat) (x : Dyad) : Prop :=
  Dyad.Lt (Dyad.oneSubPow2 (j + 1)) x ∧ Dyad.Lt x (Dyad.oneSubPow2 (j + 2))

theorem inBand_pos {j : Nat} {x : Dyad} (hx : inBand j x) : Dyad.Lt Dyad.zero x :=
  Dyad.lt_trans (Dyad.oneSubPow2_pos (j + 1) (by omega)) hx.1

theorem inBand_lt_one {j : Nat} {x : Dyad} (hx : inBand j x) : Dyad.Lt x Dyad.one :=
  Dyad.lt_trans hx.2 (Dyad.oneSubPow2_lt_one (j + 2))

theorem inBand_lt_inBand {j1 j2 : Nat} {x1 x2 : Dyad} (h : j1 < j2) (h1 : inBand j1 x1) (h2 : inBand j2 x2) :
    Dyad.Lt x1 x2 := by
  by_cases heq : j1 + 1 = j2
  · subst heq; exact Dyad.lt_trans h1.2 h2.1
  · exact Dyad.lt_trans h1.2 (Dyad.lt_trans (Dyad.oneSubPow2_lt (j1 + 2) (j2 + 1) (by omega)) h2.1)

theorem hFC_band_step {j : Nat} {x : Dyad} (hx : inBand (j + 1) x) :
    inBand j (hFC.fwd x) ∧
    Dyad.Eqv (hFC.fwd x) (Dyad.add Dyad.one (Dyad.scale2 (Dyad.sub x Dyad.one) 1)) := by
  have hgt34 : Dyad.Lt Dyad.q3_4 x := by
    have hle : Dyad.Le Dyad.q3_4 (Dyad.oneSubPow2 (j + 2)) := by
      cases j with
      | zero => exact Dyad.le_refl _
      | succ r => exact Dyad.le_of_lt (Dyad.oneSubPow2_lt 2 (r + 3) (by omega))
    exact Dyad.lt_of_le_of_lt hle hx.1
  have hfc0 := hFC_exact.2.2.1 x hgt34 (Dyad.le_of_lt (inBand_lt_one hx))
  have hform : Dyad.Eqv (Dyad.sub (Dyad.dbl x) Dyad.one) (Dyad.add Dyad.one (Dyad.scale2 (Dyad.sub x Dyad.one) 1)) := by
    refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.dbl_eqv_mul2 x) (Dyad.eqv_refl _)) ?_
    unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.scale2 Dyad.one; dsimp only
    have h21 : (2 ^ 1 : Int) = 2 := rfl
    simp only [Int.pow_zero, h21, Int.mul_one, Int.one_mul, Nat.add_zero, Nat.zero_add]; congr 1; omega
  have hlo : Dyad.Lt (Dyad.oneSubPow2 (j + 1)) (Dyad.sub (Dyad.dbl x) Dyad.one) :=
    Dyad.lt_sub_iff_add_lt.mpr (Dyad.lt_dbl_iff.mpr ((Dyad.lt_congr (Dyad.oneSubPow2_add_one (j + 1)) (Dyad.eqv_refl x)).mpr hx.1))
  have hhi : Dyad.Lt (Dyad.sub (Dyad.dbl x) Dyad.one) (Dyad.oneSubPow2 (j + 2)) :=
    Dyad.sub_lt_iff_lt_add.mpr (Dyad.dbl_lt_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl x) (Dyad.oneSubPow2_add_one (j + 2))).mpr hx.2))
  exact ⟨⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hfc0)).mp hlo,
          (Dyad.lt_congr (Dyad.eqv_symm hfc0) (Dyad.eqv_refl _)).mp hhi⟩, Dyad.eqv_trans hfc0 hform⟩

theorem hFC_iter_band_exact : ∀ (r j : Nat) {x : Dyad}, r ≤ j → inBand j x →
    inBand (j - r) ((DyadHomeo.iter hFC r).fwd x) ∧
    Dyad.Eqv ((DyadHomeo.iter hFC r).fwd x) (Dyad.add Dyad.one (Dyad.scale2 (Dyad.sub x Dyad.one) (r : Int))) := by
  intro r; induction r with
  | zero =>
    intro j x _ hx; rw [Nat.sub_zero]
    exact ⟨hx, Dyad.eqv_symm (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.scale2_zero _))
      (Dyad.eqv_trans (Dyad.add_comm _ _) (Dyad.add_sub_cancel x Dyad.one)))⟩
  | succ m ih =>
    intro j x hle hx
    rcases ih j (by omega) hx with ⟨hb, heq⟩
    rw [show j - m = (j - (m + 1)) + 1 by omega] at hb
    rcases hFC_band_step hb with ⟨hb', heq'⟩
    refine ⟨hb', ?_⟩
    unfold DyadHomeo.iter DyadHomeo.comp; dsimp only
    refine Dyad.eqv_trans heq' (Dyad.add_congr (Dyad.eqv_refl _) ?_)
    have hsub : Dyad.Eqv (Dyad.sub ((DyadHomeo.iter hFC m).fwd x) Dyad.one) (Dyad.scale2 (Dyad.sub x Dyad.one) (m : Int)) :=
      Dyad.eqv_trans (Dyad.sub_congr heq (Dyad.eqv_refl _))
        (Dyad.eqv_trans (Dyad.sub_congr (Dyad.add_comm _ _) (Dyad.eqv_refl _)) (Dyad.sub_add_cancel _ _))
    refine Dyad.eqv_trans (Dyad.scale2_congr 1 hsub) (Dyad.eqv_trans (Dyad.scale2_scale2 _ (m : Int) 1) ?_)
    rw [show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega]; exact Dyad.eqv_refl _

theorem hFC_iter_half_exact : ∀ (d : Nat) {y : Dyad}, Dyad.Lt Dyad.zero y → Dyad.Le y Dyad.q1_2 →
    Dyad.Eqv ((DyadHomeo.iter hFC d).fwd y) (Dyad.scale2 y (-(d : Int))) := by
  intro d; induction d with
  | zero => intro y _ _; exact Dyad.eqv_symm (Dyad.scale2_zero y)
  | succ m ih =>
    intro y hy0 hy12
    have hm := ih hy0 hy12
    have hpos : Dyad.Lt Dyad.zero ((DyadHomeo.iter hFC m).fwd y) :=
      (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hm)).mp
        ((Dyad.lt_congr (Dyad.scale2_zero_dyad _) (Dyad.eqv_refl _)).mp ((Dyad.scale2_lt_iff _).mpr hy0))
    have hle : Dyad.Le ((DyadHomeo.iter hFC m).fwd y) Dyad.q1_2 := by
      have hsc : Dyad.Le (Dyad.scale2 y (-(m : Int))) Dyad.q1_2 := by
        have h1 := (Dyad.scale2_le_iff (-(m : Int))).mpr hy12
        have h2 := Dyad.scale2_pow2Neg_int 1 (-(m : Int)) m rfl
        exact Dyad.le_trans ((Dyad.le_congr (Dyad.eqv_refl _) h2).mp h1) (Dyad.pow2Neg_le_pow2Neg (by omega))
      exact (Dyad.le_congr (Dyad.eqv_symm hm) (Dyad.eqv_refl _)).mp hsc
    unfold DyadHomeo.iter DyadHomeo.comp; dsimp only
    refine Dyad.eqv_trans (hFC_exact.1 _ hpos hle) (Dyad.eqv_trans (Dyad.half_congr hm) ?_)
    refine Dyad.eqv_trans (Dyad.half_eqv_scale2 _) (Dyad.eqv_trans (Dyad.scale2_scale2 _ _ _) ?_)
    rw [show -(m : Int) + -1 = -((m + 1 : Nat) : Int) by omega]; exact Dyad.eqv_refl _

/-- **THEOREM 2.3 (`theorem_hFC_pow_exact_distinct_slopes`)**:
    For ALL `M : Nat` and ALL `j < M`, `hFC^M` maps `inBand j = (1 - 2^{-(j+1)}, 1 - 2^{-(j+2)})`
    bijectively into `(2^{-(M - j + 1)}, 2^{-(M - j)})` with **EXACT affine slope `2j + 1 - M`**! -/
theorem theorem_hFC_pow_exact_distinct_slopes (M j : Nat) (hj : j < M) {x : Dyad} (hx : inBand j x) :
    Dyad.Lt (Dyad.pow2Neg (M - j + 1)) ((DyadHomeo.iter hFC M).fwd x) ∧
    Dyad.Lt ((DyadHomeo.iter hFC M).fwd x) (Dyad.pow2Neg (M - j)) ∧
    Dyad.Eqv ((DyadHomeo.iter hFC M).fwd x)
      (Dyad.scale2 (Dyad.add Dyad.q3_4 (Dyad.scale2 (Dyad.sub x Dyad.one) (j : Int))) (-((M - j - 1 : Nat) : Int))) := by
  have hsplit : M = (j + 1) + (M - j - 1) := by omega
  have hstepj := hFC_iter_band_exact j j (Nat.le_refl j) hx
  rw [Nat.sub_self] at hstepj
  rcases hstepj with ⟨hb0, heqj⟩
  have hb0_lo : Dyad.Lt Dyad.q1_2 ((DyadHomeo.iter hFC j).fwd x) := hb0.1
  have hb0_hi : Dyad.Le ((DyadHomeo.iter hFC j).fwd x) Dyad.q3_4 := Dyad.le_of_lt hb0.2
  have hstepj1 : Dyad.Eqv ((DyadHomeo.iter hFC (j + 1)).fwd x)
      (Dyad.add Dyad.q3_4 (Dyad.scale2 (Dyad.sub x Dyad.one) (j : Int))) := by
    unfold DyadHomeo.iter DyadHomeo.comp; dsimp only
    refine Dyad.eqv_trans (hFC_exact.2.1 _ hb0_lo hb0_hi) (Dyad.eqv_trans (Dyad.sub_congr heqj (Dyad.eqv_refl _)) ?_)
    have hq : Dyad.Eqv (Dyad.sub Dyad.one Dyad.q1_4) Dyad.q3_4 := Dyad.eqb_true_iff.mp rfl
    let u := Dyad.scale2 (Dyad.sub x Dyad.one) (j : Int)
    have pL := Dyad.add_sub_cancel (Dyad.add Dyad.one u) Dyad.q1_4
    have pR := Dyad.eqv_trans (Dyad.add_assoc (Dyad.sub Dyad.one Dyad.q1_4) u Dyad.q1_4)
      (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm u Dyad.q1_4))
        (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc (Dyad.sub Dyad.one Dyad.q1_4) Dyad.q1_4 u))
          (Dyad.add_congr (Dyad.add_sub_cancel Dyad.one Dyad.q1_4) (Dyad.eqv_refl u))))
    have hassoc : Dyad.Eqv (Dyad.sub (Dyad.add Dyad.one u) Dyad.q1_4) (Dyad.add (Dyad.sub Dyad.one Dyad.q1_4) u) :=
      Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ Dyad.q1_4))
        (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_trans pL (Dyad.eqv_symm pR)) (Dyad.eqv_refl Dyad.q1_4)) (Dyad.sub_add_cancel _ Dyad.q1_4))
    exact Dyad.eqv_trans hassoc (Dyad.add_congr hq (Dyad.eqv_refl _))
  have hj1_lo : Dyad.Lt Dyad.q1_4 ((DyadHomeo.iter hFC (j + 1)).fwd x) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (hFC_exact.2.1 _ hb0_lo hb0_hi))).mp
      (Dyad.lt_sub_iff_add_lt.mpr (Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp rfl) hb0_lo))
  have hj1_hi : Dyad.Lt ((DyadHomeo.iter hFC (j + 1)).fwd x) Dyad.q1_2 :=
    (Dyad.lt_congr (Dyad.eqv_symm (hFC_exact.2.1 _ hb0_lo hb0_hi)) (Dyad.eqv_refl _)).mp
      (Dyad.sub_lt_iff_lt_add.mpr (Dyad.lt_of_lt_of_le hb0.2 (Dyad.leb_true_iff.mp rfl)))
  have hM_eq : Dyad.Eqv ((DyadHomeo.iter hFC M).fwd x)
      ((DyadHomeo.iter hFC (M - j - 1)).fwd ((DyadHomeo.iter hFC (j + 1)).fwd x)) := by
    conv => lhs; rw [hsplit]
    exact DyadHomeo.iter_add hFC (j + 1) (M - j - 1) x
  have htail := hFC_iter_half_exact (M - j - 1) (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hj1_lo) (Dyad.le_of_lt hj1_hi)
  have hfull := Dyad.eqv_trans hM_eq (Dyad.eqv_trans htail (Dyad.scale2_congr _ hstepj1))
  have hloM : Dyad.Lt (Dyad.pow2Neg (M - j + 1)) ((DyadHomeo.iter hFC M).fwd x) := by
    have hsc := (Dyad.scale2_lt_iff (-((M - j - 1 : Nat) : Int))).mpr hj1_lo
    have h2 := Dyad.scale2_pow2Neg_int 2 (-((M - j - 1 : Nat) : Int)) (M - j - 1) rfl
    rw [show 2 + (M - j - 1) = M - j + 1 by omega] at h2
    exact (Dyad.lt_congr h2 (Dyad.eqv_symm (Dyad.eqv_trans hM_eq htail))).mp hsc
  have hhiM : Dyad.Lt ((DyadHomeo.iter hFC M).fwd x) (Dyad.pow2Neg (M - j)) := by
    have hsc := (Dyad.scale2_lt_iff (-((M - j - 1 : Nat) : Int))).mpr hj1_hi
    have h2 := Dyad.scale2_pow2Neg_int 1 (-((M - j - 1 : Nat) : Int)) (M - j - 1) rfl
    rw [show 1 + (M - j - 1) = M - j by omega] at h2
    exact (Dyad.lt_congr (Dyad.eqv_symm (Dyad.eqv_trans hM_eq htail)) h2).mp hsc
  exact ⟨hloM, hhiM, hfull⟩

/-- Exact affine difference law of `hFC^M` on `inBand j` (`j < M`): slope = `2j + 1 - M`! -/
theorem hFC_pow_affine_diff (M j : Nat) (hj : j < M) {u v : Dyad} (hu : inBand j u) (hv : inBand j v) :
    Dyad.Eqv (Dyad.sub ((DyadHomeo.iter hFC M).fwd v) ((DyadHomeo.iter hFC M).fwd u))
      (Dyad.scale2 (Dyad.sub v u) (2 * (j : Int) + 1 - (M : Int))) := by
  have heqv := (theorem_hFC_pow_exact_distinct_slopes M j hj hv).2.2
  have hequ := (theorem_hFC_pow_exact_distinct_slopes M j hj hu).2.2
  refine Dyad.eqv_trans (Dyad.sub_congr heqv hequ) (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_sub_dyad _ _ _)) ?_)
  have hcancel : Dyad.Eqv (Dyad.sub (Dyad.add Dyad.q3_4 (Dyad.scale2 (Dyad.sub v Dyad.one) (j : Int)))
      (Dyad.add Dyad.q3_4 (Dyad.scale2 (Dyad.sub u Dyad.one) (j : Int))))
      (Dyad.scale2 (Dyad.sub v u) (j : Int)) := by
    refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)) ?_
    refine Dyad.eqv_trans (Dyad.sub_add_cancel_right _ _ Dyad.q3_4) (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_sub_dyad _ _ _)) ?_)
    apply Dyad.scale2_congr
    have h1 := Dyad.sub_add_cancel_right v u Dyad.negOne
    have hsub_neg : ∀ w : Dyad, Dyad.Eqv (Dyad.sub w Dyad.one) (Dyad.add w Dyad.negOne) := fun w => by
      unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.one Dyad.negOne; dsimp only
      simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.neg_mul, Int.add_neg_eq_sub, Nat.add_zero]
    exact Dyad.eqv_trans (Dyad.sub_congr (hsub_neg v) (hsub_neg u)) h1
  refine Dyad.eqv_trans (Dyad.scale2_congr _ hcancel) (Dyad.eqv_trans (Dyad.scale2_scale2 _ _ _) ?_)
  rw [show (j : Int) + -((M - j - 1 : Nat) : Int) = 2 * (j : Int) + 1 - (M : Int) by omega]
  exact Dyad.eqv_refl _

/-- Exact band-shift & slope `-2` law of `hEXP^2` on `inBand j`! -/
theorem hEXP_band_step {j : Nat} {x : Dyad} (hx : inBand j x) :
    inBand (j + 1) (hEXP.fwd x) ∧
    Dyad.Eqv (hEXP.fwd x) (Dyad.add (Dyad.half x) Dyad.q1_2) := by
  have hgt12 : Dyad.Lt Dyad.q1_2 x := by
    have hle : Dyad.Le Dyad.q1_2 (Dyad.oneSubPow2 (j + 1)) := by
      cases j with
      | zero => exact Dyad.le_refl _
      | succ r => exact Dyad.le_of_lt (Dyad.oneSubPow2_lt 1 (r + 2) (by omega))
    exact Dyad.lt_of_le_of_lt hle hx.1
  have hex := hEXP_exact.2.2.1 x hgt12 (Dyad.le_of_lt (inBand_lt_one hx))
  have hlo : Dyad.Lt (Dyad.oneSubPow2 (j + 2)) (Dyad.add (Dyad.half x) Dyad.q1_2) :=
    (Dyad.lt_congr (Dyad.oneSubPow2_half_add_half (j + 1)) (Dyad.eqv_refl _)).mp
      (Dyad.lt_sub_iff_add_lt.mp ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ Dyad.q1_2))).mp
        (Dyad.lt_half_iff.mpr ((Dyad.lt_congr (Dyad.dbl_half _) (Dyad.eqv_refl _)).mpr hx.1))))
  have hhi : Dyad.Lt (Dyad.add (Dyad.half x) Dyad.q1_2) (Dyad.oneSubPow2 (j + 3)) :=
    (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.oneSubPow2_half_add_half (j + 2))).mp
      (Dyad.sub_lt_iff_lt_add.mp ((Dyad.lt_congr (Dyad.eqv_symm (Dyad.sub_add_cancel _ Dyad.q1_2)) (Dyad.eqv_refl _)).mp
        (Dyad.half_lt_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.dbl_half _)).mpr hx.2))))
  exact ⟨⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hex)).mp hlo,
          (Dyad.lt_congr (Dyad.eqv_symm hex) (Dyad.eqv_refl _)).mp hhi⟩, hex⟩

theorem hEXP_sq_band {j : Nat} {x : Dyad} (hx : inBand j x) :
    inBand (j + 2) ((DyadHomeo.comp hEXP hEXP).fwd x) := by
  unfold DyadHomeo.comp; dsimp only
  exact (hEXP_band_step (hEXP_band_step hx).1).1

theorem hEXP_sq_affine_diff {j : Nat} {u v : Dyad} (hu : inBand j u) (hv : inBand j v) :
    Dyad.Eqv (Dyad.sub ((DyadHomeo.comp hEXP hEXP).fwd v) ((DyadHomeo.comp hEXP hEXP).fwd u))
      (Dyad.scale2 (Dyad.sub v u) (-2)) := by
  rcases hEXP_band_step hu with ⟨hu1, hu1e⟩
  rcases hEXP_band_step hv with ⟨hv1, hv1e⟩
  rcases hEXP_band_step hu1 with ⟨_, hu2e⟩
  rcases hEXP_band_step hv1 with ⟨_, hv2e⟩
  unfold DyadHomeo.comp; dsimp only
  refine Dyad.eqv_trans (Dyad.sub_congr hv2e hu2e) (Dyad.eqv_trans (Dyad.sub_add_cancel_right _ _ Dyad.q1_2) ?_)
  refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.half_eqv_scale2 _) (Dyad.half_eqv_scale2 _))
    (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_sub_dyad _ _ (-1))) ?_)
  refine Dyad.eqv_trans (Dyad.scale2_congr (-1) (Dyad.eqv_trans (Dyad.sub_congr hv1e hu1e)
    (Dyad.eqv_trans (Dyad.sub_add_cancel_right _ _ Dyad.q1_2)
      (Dyad.eqv_trans (Dyad.sub_congr (Dyad.half_eqv_scale2 _) (Dyad.half_eqv_scale2 _))
        (Dyad.eqv_symm (Dyad.scale2_sub_dyad _ _ (-1))))))) ?_
  exact Dyad.scale2_scale2 (Dyad.sub v u) (-1) (-1)

-- =============================================================================
-- SECTION 3: `BF`-Native `FSLP` `CompDAG` `cascUTLC_BF_DAG (k : Nat)`,
--            Orbit Separation, `FixedGermJump` Impossibility, Full Binary Call-Tree
--            Induction, & Unconditional Exponential Lower Bound Theorem
-- =============================================================================

/-- One-step `.cat` miss unfolding lemma for `evalGateFused` (handles ALL `(enCoal, enGJ)` uniformly!). -/
private theorem evalGateFused_cat_miss (dag : List DAGGate) (enCoal enGJ : Bool)
    (f : Nat) (c : DAGCache) (v u w : Nat) (x : Dyad)
    (hfind : findCoveringPiece (c v) x = none)
    (hnoGJ : enGJ = false ∨ (sqChainDAG dag (v + 1) v 0).2 < 2 ∨
      (evalGateFused dag enCoal enGJ f c (sqChainDAG dag (v + 1) v 0).1 x).piece.canGermJump x = false)
    (hg : dag.getD v .id = .cat u w) :
    let r1 := evalGateFused dag enCoal enGJ f c u x
    let r2 := evalGateFused dag enCoal enGJ f r1.cache w r1.out
    evalGateFused dag enCoal enGJ (f + 1) c v x =
      (⟨MergedBitPiece.comp r1.piece r2.piece,
        (MergedBitPiece.comp r1.piece r2.piece).apply x,
        insertPieceFused enCoal r2.cache v (MergedBitPiece.comp r1.piece r2.piece),
        some (match r1.tree, r2.tree with
          | none, none => .leaf v | some t1, none => .unary v t1
          | none, some t2 => .unary v t2 | some t1, some t2 => .binary v t1 t2),
        r1.misses + r2.misses + 1⟩ : FusedEvalRes) := by
  have hgj : (if enGJ then
      let sq := sqChainDAG dag (v + 1) v 0
      if 2 ≤ sq.2 then
        let rb := evalGateFused dag enCoal enGJ f c sq.1 x
        if rb.piece.canGermJump x then
          let jpc := MergedBitPiece.powPiece rb.piece (2 ^ sq.2)
          if jpc.inDomBool x then
            let t := match rb.tree with | none => LabeledCallTree.leaf v | some tb => LabeledCallTree.unary v tb
            some (⟨jpc, jpc.apply x, insertPieceFused enCoal rb.cache v jpc, some t, rb.misses + 1⟩ : FusedEvalRes)
          else none
        else none
      else none else none) = none := by
    rcases hnoGJ with hF | hlt | hcj
    · subst hF; rfl
    · cases enGJ with | false => rfl | true => dsimp only; rw [if_pos rfl, if_neg (by omega)]
    · cases enGJ with
      | false => rfl
      | true =>
        dsimp only; rw [if_pos rfl]
        by_cases h2 : 2 ≤ (sqChainDAG dag (v + 1) v 0).2
        · rw [if_pos h2, if_neg (by rw [hcj]; decide)]
        · rw [if_neg h2]
  dsimp only; conv => lhs; unfold evalGateFused
  dsimp only; rw [hfind, hgj, hg]

-- Named gate indices of `cascUTLC_BF_DAG k` (`8 * k + 31` strictly `BF`-native gates!)
def gFC : Nat := 6
def gEXP : Nat := 10
def gUL : Nat := 12
def gULInv : Nat := 14
def gBump0 : Nat := 21
def gEXP2 : Nat := 23
def gStart : Nat := 24

def gULPow (j : Nat) : Nat := if j = 0 then 12 else 25 + 2 * (j - 1)
def gULInvPow (j : Nat) : Nat := if j = 0 then 14 else 26 + 2 * (j - 1)
def gComb (k i : Nat) : Nat := if i = 0 then 21 else 25 + 2 * k + 3 * (i - 1) + 2
def gFCPow (k j : Nat) : Nat := if j = 0 then 6 else 25 + 5 * k + 2 * (j - 1)
def gEXPPow (k j : Nat) : Nat := if j = 0 then 10 else 26 + 5 * k + 2 * (j - 1)
def gFCTot (k : Nat) : Nat := gFCPow k (k + 1)
def gEXPTot (k : Nat) : Nat := gEXPPow k (k + 1)

private theorem gFCTot_eq (k : Nat) : gFCTot k = 25 + 7 * k := by
  unfold gFCTot gFCPow; rw [if_neg (by omega)]; omega

private theorem gEXPTot_eq (k : Nat) : gEXPTot k = 26 + 7 * k := by
  unfold gEXPTot gEXPPow; rw [if_neg (by omega)]; omega
def gEXPPlus2 (k : Nat) : Nat := 27 + 7 * k
def gHalfStep (k : Nat) : Nat := 28 + 7 * k
def gStep (k : Nat) : Nat := 29 + 7 * k
def gIter (k j : Nat) : Nat := 29 + 7 * k + j
def gRoot (k : Nat) : Nat := 30 + 8 * k
def cascDAGLen (k : Nat) : Nat := 8 * k + 31

def cascBaseGate : Nat → DAGGate
  | 0 => .id | 1 => .genx | 2 => .bfBridge 0 | 3 => .lift 1 | 4 => .cat 1 3
  | 5 => .cat 2 2 | 6 => .cat 4 5 | 7 => .cat 1 1 | 8 => .lift 2 | 9 => .cat 8 2
  | 10 => .cat 7 9 | 11 => .lift 7 | 12 => .cat 11 2 | 13 => .lift 5 | 14 => .cat 1 13
  | 15 => .cat 14 6 | 16 => .cat 15 12 | 17 => .cat 14 16 | 18 => .cat 17 12
  | 19 => .cat 14 10 | 20 => .cat 19 12 | 21 => .cat 18 20 | 22 => .cat 5 21
  | 23 => .cat 10 10 | _ => .cat 22 23

def cascGateAt (k i : Nat) : DAGGate :=
  if i < 25 then cascBaseGate i
  else if i < 25 + 2 * k then
    let off := i - 25
    let j := off / 2
    if off % 2 = 0 then .cat (gULPow j) (gULPow j) else .cat (gULInvPow j) (gULInvPow j)
  else if i < 25 + 5 * k then
    let off := i - (25 + 2 * k)
    let lvl := off / 3
    let b := 25 + 2 * k + 3 * lvl
    match off % 3 with
    | 0 => .cat (gULInvPow (lvl + 1)) (gComb k lvl)
    | 1 => .cat b (gULPow (lvl + 1))
    | _ => .cat (b + 1) (gComb k lvl)
  else if i < 27 + 7 * k then
    let off := i - (25 + 5 * k)
    let j := off / 2
    if off % 2 = 0 then .cat (gFCPow k j) (gFCPow k j) else .cat (gEXPPow k j) (gEXPPow k j)
  else if i = 27 + 7 * k then .cat (gEXPTot k) 23
  else if i = 28 + 7 * k then .cat (gFCTot k) (gComb k k)
  else if i = 29 + 7 * k then .cat (gHalfStep k) (gEXPPlus2 k)
  else if i < 30 + 8 * k then
    let j := i - (30 + 7 * k)
    .cat (gIter k j) (gIter k j)
  else .cat 24 (gIter k k)

def cascUTLC_BF_DAG (k : Nat) : List DAGGate :=
  (List.range (cascDAGLen k)).map (cascGateAt k)

theorem cascUTLC_BF_DAG_length (k : Nat) : (cascUTLC_BF_DAG k).length = 8 * k + 31 := by
  simp [cascUTLC_BF_DAG, cascDAGLen]

theorem cascDAG_getD (k i : Nat) (hi : i < cascDAGLen k) :
    (cascUTLC_BF_DAG k).getD i .id = cascGateAt k i := by
  unfold cascUTLC_BF_DAG
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi)]
  simp only [List.getElem_map, List.getElem_range, Option.getD_some]

private theorem cascDAG_getD_lt25 (k i : Nat) (hi : i < 25) :
    (cascUTLC_BF_DAG k).getD i .id = cascBaseGate i := by
  rw [cascDAG_getD k i (by unfold cascDAGLen; omega)]; unfold cascGateAt; rw [if_pos hi]

private theorem cascBaseGate_wf_and_bf : ∀ i, i < 25 →
    (match cascBaseGate i with
     | .id => True | .genx => True | .genX => True
     | .lift u => u < i | .bfBridge u => u < i | .nbBridge u => u < i
     | .cat u v => u < i ∧ v < i) ∧
    (match cascBaseGate i with
     | .id => True | .genx => True | .lift _ => True | .bfBridge _ => True | .cat _ _ => True
     | .genX => False | .nbBridge _ => False) := by
  intro i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact ⟨by dsimp only [cascBaseGate]; decide, trivial⟩
  · exact False.elim (by omega)

theorem cascUTLC_BF_DAG_wf (k : Nat) : DAGWF (cascUTLC_BF_DAG k) := by
  intro i hi
  have hi' : i < cascDAGLen k := by rwa [cascUTLC_BF_DAG_length] at hi
  rw [cascDAG_getD k i hi']; unfold cascGateAt
  by_cases h0 : i < 25
  · rw [if_pos h0]; exact (cascBaseGate_wf_and_bf i h0).1
  · rw [if_neg h0]; by_cases h1 : i < 25 + 2 * k
    · rw [if_pos h1]; dsimp only
      by_cases hm : (i - 25) % 2 = 0
      · rw [if_pos hm]; dsimp only [gULPow]; split <;> exact ⟨by omega, by omega⟩
      · rw [if_neg hm]; dsimp only [gULInvPow]; split <;> exact ⟨by omega, by omega⟩
    · rw [if_neg h1]; by_cases h2 : i < 25 + 5 * k
      · rw [if_pos h2]; dsimp only
        have hrem : (i - (25 + 2 * k)) % 3 = 0 ∨ (i - (25 + 2 * k)) % 3 = 1 ∨ (i - (25 + 2 * k)) % 3 = 2 := by omega
        rcases hrem with hm0 | hm1 | hm2
        · rw [hm0]; dsimp only [gULInvPow, gComb]
          rw [if_neg (by omega)]; by_cases hl : (i - (25 + 2 * k)) / 3 = 0
          · rw [if_pos hl]; exact ⟨by omega, by omega⟩
          · rw [if_neg hl]; exact ⟨by omega, by omega⟩
        · rw [hm1]; dsimp only [gULPow]; rw [if_neg (by omega)]; exact ⟨by omega, by omega⟩
        · rw [hm2]; dsimp only [gComb]
          by_cases hl : (i - (25 + 2 * k)) / 3 = 0
          · rw [if_pos hl]; exact ⟨by omega, by omega⟩
          · rw [if_neg hl]; exact ⟨by omega, by omega⟩
      · rw [if_neg h2]; by_cases h3 : i < 27 + 7 * k
        · rw [if_pos h3]; dsimp only
          by_cases hm : (i - (25 + 5 * k)) % 2 = 0
          · rw [if_pos hm]; dsimp only [gFCPow]; split <;> exact ⟨by omega, by omega⟩
          · rw [if_neg hm]; dsimp only [gEXPPow]; split <;> exact ⟨by omega, by omega⟩
        · rw [if_neg h3]; by_cases h4 : i = 27 + 7 * k
          · rw [if_pos h4]; dsimp only; rw [gEXPTot_eq]; exact ⟨by omega, by omega⟩
          · rw [if_neg h4]; by_cases h5 : i = 28 + 7 * k
            · rw [if_pos h5]; dsimp only; rw [gFCTot_eq]; dsimp only [gComb]; split <;> exact ⟨by omega, by omega⟩
            · rw [if_neg h5]; by_cases h6 : i = 29 + 7 * k
              · rw [if_pos h6]; dsimp only [gHalfStep, gEXPPlus2]; exact ⟨by omega, by omega⟩
              · rw [if_neg h6]; by_cases h7 : i < 30 + 8 * k
                · rw [if_pos h7]; dsimp only [gIter]; exact ⟨by omega, by omega⟩
                · rw [if_neg h7]; dsimp only [gIter]; unfold cascDAGLen at hi'; exact ⟨by omega, by omega⟩

theorem cascUTLC_BF_DAG_bfSyntax (k : Nat) : InBFSyntax (cascUTLC_BF_DAG k) := by
  intro i hi
  have hi' : i < cascDAGLen k := by rwa [cascUTLC_BF_DAG_length] at hi
  rw [cascDAG_getD k i hi']; unfold cascGateAt
  by_cases h0 : i < 25
  · rw [if_pos h0]; exact (cascBaseGate_wf_and_bf i h0).2
  · rw [if_neg h0]; by_cases h1 : i < 25 + 2 * k
    · rw [if_pos h1]; dsimp only
      by_cases hm : (i - 25) % 2 = 0
      · rw [if_pos hm]; trivial
      · rw [if_neg hm]; trivial
    · rw [if_neg h1]; by_cases h2 : i < 25 + 5 * k
      · rw [if_pos h2]; dsimp only; cases (i - (25 + 2 * k)) % 3 with | zero => trivial | succ r => cases r <;> trivial
      · rw [if_neg h2]; by_cases h3 : i < 27 + 7 * k
        · rw [if_pos h3]; dsimp only
          by_cases hm : (i - (25 + 5 * k)) % 2 = 0
          · rw [if_pos hm]; trivial
          · rw [if_neg hm]; trivial
        · rw [if_neg h3]; by_cases h4 : i = 27 + 7 * k
          · rw [if_pos h4]; trivial
          · rw [if_neg h4]; by_cases h5 : i = 28 + 7 * k
            · rw [if_pos h5]; trivial
            · rw [if_neg h5]; by_cases h6 : i = 29 + 7 * k
              · rw [if_pos h6]; trivial
              · rw [if_neg h6]; by_cases h7 : i < 30 + 8 * k
                · rw [if_pos h7]; trivial
                · rw [if_neg h7]; trivial

-- Target semantic homeomorphisms for `gStart` and `gStep k`
def hStart : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX) hBumpBF1)
                 (DyadHomeo.comp hEXP hEXP)

def hStep (k : Nat) : DyadHomeo :=
  DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter hFC (2 ^ (k + 1))) (hCombBF k))
                 (DyadHomeo.comp (DyadHomeo.iter hEXP (2 ^ (k + 1))) (DyadHomeo.comp hEXP hEXP))

private theorem hStep_def (k : Nat) :
    hStep k = DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter hFC (2 ^ (k + 1))) (hCombBF k))
                             (DyadHomeo.comp (DyadHomeo.iter hEXP (2 ^ (k + 1))) (DyadHomeo.comp hEXP hEXP)) := rfl

private theorem comp_fwd (u v : DyadHomeo) (x : Dyad) : (DyadHomeo.comp u v).fwd x = v.fwd (u.fwd x) := rfl

private theorem hStep_fwd_eq (k : Nat) (x : Dyad) :
    (hStep k).fwd x =
      (DyadHomeo.comp hEXP hEXP).fwd
        ((DyadHomeo.iter hEXP (2 ^ (k + 1))).fwd
          ((hCombBF k).fwd ((DyadHomeo.iter hFC (2 ^ (k + 1))).fwd x))) := by
  rw [hStep_def, comp_fwd, comp_fwd, comp_fwd, comp_fwd, comp_fwd]

attribute [irreducible] hStep

def orbitPt (k r : Nat) : Dyad := (DyadHomeo.iter (hStep k) r).fwd Dyad.q13_16

private theorem orbitPt_zero (k : Nat) : orbitPt k 0 = Dyad.q13_16 := rfl

private theorem orbitPt_succ (k r : Nat) : orbitPt k (r + 1) = (hStep k).fwd (orbitPt k r) := rfl

private theorem iter_one_fwd (u : DyadHomeo) (x : Dyad) : (DyadHomeo.iter u 1).fwd x = u.fwd x := rfl

private theorem cascDAG_eval_base (k : Nat) :
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) gFC) hFC ∧
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) gEXP) hEXP ∧
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) gUL) hUL ∧
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) gULInv) hULInv ∧
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) gBump0) hBumpBF1 ∧
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) gEXP2) (DyadHomeo.comp hEXP hEXP) ∧
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) gStart) hStart := by
  have hwf := cascUTLC_BF_DAG_wf k
  have hlt : ∀ i, i < 25 → i < (cascUTLC_BF_DAG k).length := fun i hi => by rw [cascUTLC_BF_DAG_length]; omega
  have hg := cascDAG_getD_lt25 k
  have e0 : evalDAG (cascUTLC_BF_DAG k) 0 = DyadHomeo.id := by rw [evalDAG_step_eq hwf (hlt 0 (by omega)), hg 0 (by omega)]; rfl
  have e1 : evalDAG (cascUTLC_BF_DAG k) 1 = DyadHomeo.genx := by rw [evalDAG_step_eq hwf (hlt 1 (by omega)), hg 1 (by omega)]; rfl
  have e2 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 2) DyadHomeo.genX := by
    rw [evalDAG_step_eq hwf (hlt 2 (by omega)), hg 2 (by omega)]; dsimp only [cascBaseGate]; rw [e0]; exact DyadHomeo.bfBridge_id_eqv_genX
  have e3 : evalDAG (cascUTLC_BF_DAG k) 3 = DyadHomeo.lift DyadHomeo.genx := by
    rw [evalDAG_step_eq hwf (hlt 3 (by omega)), hg 3 (by omega)]; dsimp only [cascBaseGate]; rw [e1]
  have e4 : evalDAG (cascUTLC_BF_DAG k) 4 = DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genx) := by
    rw [evalDAG_step_eq hwf (hlt 4 (by omega)), hg 4 (by omega)]; dsimp only [cascBaseGate]; rw [e1, e3]
  have e5 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 5) (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX) := by
    rw [evalDAG_step_eq hwf (hlt 5 (by omega)), hg 5 (by omega)]; exact DyadHomeo.homeoEqv_comp e2 e2
  have e6 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 6) hFC := by
    rw [evalDAG_step_eq hwf (hlt 6 (by omega)), hg 6 (by omega)]; dsimp only [cascBaseGate]; rw [e4]; exact DyadHomeo.homeoEqv_comp (DyadHomeo.homeoEqv_refl _) e5
  have e7 : evalDAG (cascUTLC_BF_DAG k) 7 = DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx := by
    rw [evalDAG_step_eq hwf (hlt 7 (by omega)), hg 7 (by omega)]; dsimp only [cascBaseGate]; rw [e1]
  have e8 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 8) (DyadHomeo.lift DyadHomeo.genX) := by
    rw [evalDAG_step_eq hwf (hlt 8 (by omega)), hg 8 (by omega)]; exact DyadHomeo.homeoEqv_lift e2
  have e9 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 9) (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genX) DyadHomeo.genX) := by
    rw [evalDAG_step_eq hwf (hlt 9 (by omega)), hg 9 (by omega)]; exact DyadHomeo.homeoEqv_comp e8 e2
  have e10 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 10) hEXP := by
    rw [evalDAG_step_eq hwf (hlt 10 (by omega)), hg 10 (by omega)]; dsimp only [cascBaseGate]; rw [e7]; exact DyadHomeo.homeoEqv_comp (DyadHomeo.homeoEqv_refl _) e9
  have e11 : evalDAG (cascUTLC_BF_DAG k) 11 = DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx) := by
    rw [evalDAG_step_eq hwf (hlt 11 (by omega)), hg 11 (by omega)]; dsimp only [cascBaseGate]; rw [e7]
  have e12 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 12) hUL := by
    rw [evalDAG_step_eq hwf (hlt 12 (by omega)), hg 12 (by omega)]; dsimp only [cascBaseGate]; rw [e11]; exact DyadHomeo.homeoEqv_comp (DyadHomeo.homeoEqv_refl _) e2
  have e13 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 13) (DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX)) := by
    rw [evalDAG_step_eq hwf (hlt 13 (by omega)), hg 13 (by omega)]; exact DyadHomeo.homeoEqv_lift e5
  have e14 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 14) hULInv := by
    rw [evalDAG_step_eq hwf (hlt 14 (by omega)), hg 14 (by omega)]; dsimp only [cascBaseGate]; rw [e1]; exact DyadHomeo.homeoEqv_comp (DyadHomeo.homeoEqv_refl _) e13
  have e15 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 15) (DyadHomeo.comp hULInv hFC) := by
    rw [evalDAG_step_eq hwf (hlt 15 (by omega)), hg 15 (by omega)]; exact DyadHomeo.homeoEqv_comp e14 e6
  have e16 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 16) (conjHalf hFC) := by
    rw [evalDAG_step_eq hwf (hlt 16 (by omega)), hg 16 (by omega)]; exact DyadHomeo.homeoEqv_comp e15 e12
  have e17 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 17) (DyadHomeo.comp hULInv (conjHalf hFC)) := by
    rw [evalDAG_step_eq hwf (hlt 17 (by omega)), hg 17 (by omega)]; exact DyadHomeo.homeoEqv_comp e14 e16
  have e18 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 18) (conjHalf (conjHalf hFC)) := by
    rw [evalDAG_step_eq hwf (hlt 18 (by omega)), hg 18 (by omega)]; exact DyadHomeo.homeoEqv_comp e17 e12
  have e19 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 19) (DyadHomeo.comp hULInv hEXP) := by
    rw [evalDAG_step_eq hwf (hlt 19 (by omega)), hg 19 (by omega)]; exact DyadHomeo.homeoEqv_comp e14 e10
  have e20 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 20) (conjHalf hEXP) := by
    rw [evalDAG_step_eq hwf (hlt 20 (by omega)), hg 20 (by omega)]; exact DyadHomeo.homeoEqv_comp e19 e12
  have e21 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 21) hBumpBF1 := by
    rw [evalDAG_step_eq hwf (hlt 21 (by omega)), hg 21 (by omega)]; exact DyadHomeo.homeoEqv_comp e18 e20
  have e22 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 22) (DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX) hBumpBF1) := by
    rw [evalDAG_step_eq hwf (hlt 22 (by omega)), hg 22 (by omega)]; exact DyadHomeo.homeoEqv_comp e5 e21
  have e23 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 23) (DyadHomeo.comp hEXP hEXP) := by
    rw [evalDAG_step_eq hwf (hlt 23 (by omega)), hg 23 (by omega)]; exact DyadHomeo.homeoEqv_comp e10 e10
  have e24 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) 24) hStart := by
    rw [evalDAG_step_eq hwf (hlt 24 (by omega)), hg 24 (by omega)]; exact DyadHomeo.homeoEqv_comp e22 e23
  exact ⟨e6, e10, e12, e14, e21, e23, e24⟩

theorem cascDAG_eval_ulPow (k : Nat) : ∀ j, j ≤ k →
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (gULPow j)) (DyadHomeo.iter hUL (2 ^ j)) ∧
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (gULInvPow j)) (DyadHomeo.iter hULInv (2 ^ j)) := by
  intro j; induction j with
  | zero => intro _; exact ⟨fun x => (cascDAG_eval_base k).2.2.1 x, fun x => (cascDAG_eval_base k).2.2.2.1 x⟩
  | succ m ih =>
    intro hm; rcases ih (by omega) with ⟨ih1, ih2⟩
    have hwf := cascUTLC_BF_DAG_wf k
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    constructor
    · have hidx : gULPow (m + 1) = 25 + 2 * m := rfl
      have hlt : 25 + 2 * m < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; omega
      have hg : (cascUTLC_BF_DAG k).getD (25 + 2 * m) .id = .cat (gULPow m) (gULPow m) := by
        rw [cascDAG_getD k _ (by rwa [cascUTLC_BF_DAG_length] at hlt)]; unfold cascGateAt
        rw [if_neg (by omega), if_pos (by omega)]
        dsimp only; rw [show 25 + 2 * m - 25 = 2 * m by omega, if_pos (by omega), show (2 * m) / 2 = m by omega]
      rw [hidx, evalDAG_step_eq hwf hlt, hg, hpow]
      exact DyadHomeo.homeoEqv_trans (DyadHomeo.homeoEqv_comp ih1 ih1) (DyadHomeo.homeoEqv_symm (DyadHomeo.iter_add hUL _ _))
    · have hidx : gULInvPow (m + 1) = 26 + 2 * m := rfl
      have hlt : 26 + 2 * m < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; omega
      have hg : (cascUTLC_BF_DAG k).getD (26 + 2 * m) .id = .cat (gULInvPow m) (gULInvPow m) := by
        rw [cascDAG_getD k _ (by rwa [cascUTLC_BF_DAG_length] at hlt)]; unfold cascGateAt
        rw [if_neg (by omega), if_pos (by omega)]
        dsimp only; rw [show 26 + 2 * m - 25 = 2 * m + 1 by omega, if_neg (by omega), show (2 * m + 1) / 2 = m by omega]
      rw [hidx, evalDAG_step_eq hwf hlt, hg, hpow]
      exact DyadHomeo.homeoEqv_trans (DyadHomeo.homeoEqv_comp ih2 ih2) (DyadHomeo.homeoEqv_symm (DyadHomeo.iter_add hULInv _ _))

theorem cascDAG_eval_comb (k : Nat) : ∀ i, i ≤ k →
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (gComb k i)) (hCombBF i) := by
  intro i; induction i with
  | zero => intro _; exact (cascDAG_eval_base k).2.2.2.2.1
  | succ m ih =>
    intro hm; have ihm := ih (by omega)
    rcases cascDAG_eval_ulPow k (m + 1) hm with ⟨hul, hulInv⟩
    have hwf := cascUTLC_BF_DAG_wf k
    let b := 25 + 2 * k + 3 * m
    have hb0_lt : b < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; dsimp only [b]; omega
    have hb1_lt : b + 1 < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; dsimp only [b]; omega
    have hb2_lt : b + 2 < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; dsimp only [b]; omega
    have hg0 : (cascUTLC_BF_DAG k).getD b .id = .cat (gULInvPow (m + 1)) (gComb k m) := by
      rw [cascDAG_getD k b (by rwa [cascUTLC_BF_DAG_length] at hb0_lt)]
      unfold cascGateAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only; rw [show (b - (25 + 2 * k)) / 3 = m by dsimp only [b]; omega, show (b - (25 + 2 * k)) % 3 = 0 by dsimp only [b]; omega]
    have hg1 : (cascUTLC_BF_DAG k).getD (b + 1) .id = .cat b (gULPow (m + 1)) := by
      rw [cascDAG_getD k (b + 1) (by rwa [cascUTLC_BF_DAG_length] at hb1_lt)]
      unfold cascGateAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only; rw [show (b + 1 - (25 + 2 * k)) / 3 = m by dsimp only [b]; omega, show (b + 1 - (25 + 2 * k)) % 3 = 1 by dsimp only [b]; omega]
    have hg2 : (cascUTLC_BF_DAG k).getD (b + 2) .id = .cat (b + 1) (gComb k m) := by
      rw [cascDAG_getD k (b + 2) (by rwa [cascUTLC_BF_DAG_length] at hb2_lt)]
      unfold cascGateAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only; rw [show (b + 2 - (25 + 2 * k)) / 3 = m by dsimp only [b]; omega, show (b + 2 - (25 + 2 * k)) % 3 = 2 by dsimp only [b]; omega]
    have e0 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) b) (DyadHomeo.comp (DyadHomeo.iter hULInv (2 ^ (m + 1))) (hCombBF m)) := by
      rw [evalDAG_step_eq hwf hb0_lt, hg0]; exact DyadHomeo.homeoEqv_comp hulInv ihm
    have e1 : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (b + 1)) (conjHalfIter (2 ^ (m + 1)) (hCombBF m)) := by
      rw [evalDAG_step_eq hwf hb1_lt, hg1]
      exact DyadHomeo.homeoEqv_trans (DyadHomeo.homeoEqv_comp e0 hul) (DyadHomeo.homeoEqv_symm (conjHalfIter_eqv_iter _ _))
    have hgc : gComb k (m + 1) = b + 2 := rfl
    rw [hgc, evalDAG_step_eq hwf hb2_lt, hg2]; exact DyadHomeo.homeoEqv_comp e1 ihm

theorem cascDAG_eval_fcExpPow (k : Nat) : ∀ j, j ≤ k + 1 →
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (gFCPow k j)) (DyadHomeo.iter hFC (2 ^ j)) ∧
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (gEXPPow k j)) (DyadHomeo.iter hEXP (2 ^ j)) := by
  intro j; induction j with
  | zero => intro _; exact ⟨fun x => (cascDAG_eval_base k).1 x, fun x => (cascDAG_eval_base k).2.1 x⟩
  | succ m ih =>
    intro hm; rcases ih (by omega) with ⟨ih1, ih2⟩
    have hwf := cascUTLC_BF_DAG_wf k
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    constructor
    · have hidx : gFCPow k (m + 1) = 25 + 5 * k + 2 * m := rfl
      have hlt : 25 + 5 * k + 2 * m < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; omega
      have hg : (cascUTLC_BF_DAG k).getD (25 + 5 * k + 2 * m) .id = .cat (gFCPow k m) (gFCPow k m) := by
        rw [cascDAG_getD k _ (by rwa [cascUTLC_BF_DAG_length] at hlt)]; unfold cascGateAt
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        dsimp only; rw [show 25 + 5 * k + 2 * m - (25 + 5 * k) = 2 * m by omega, if_pos (by omega), show (2 * m) / 2 = m by omega]
      rw [hidx, evalDAG_step_eq hwf hlt, hg, hpow]
      exact DyadHomeo.homeoEqv_trans (DyadHomeo.homeoEqv_comp ih1 ih1) (DyadHomeo.homeoEqv_symm (DyadHomeo.iter_add hFC _ _))
    · have hidx : gEXPPow k (m + 1) = 26 + 5 * k + 2 * m := rfl
      have hlt : 26 + 5 * k + 2 * m < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; omega
      have hg : (cascUTLC_BF_DAG k).getD (26 + 5 * k + 2 * m) .id = .cat (gEXPPow k m) (gEXPPow k m) := by
        rw [cascDAG_getD k _ (by rwa [cascUTLC_BF_DAG_length] at hlt)]; unfold cascGateAt
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        dsimp only; rw [show 26 + 5 * k + 2 * m - (25 + 5 * k) = 2 * m + 1 by omega, if_neg (by omega), show (2 * m + 1) / 2 = m by omega]
      rw [hidx, evalDAG_step_eq hwf hlt, hg, hpow]
      exact DyadHomeo.homeoEqv_trans (DyadHomeo.homeoEqv_comp ih2 ih2) (DyadHomeo.homeoEqv_symm (DyadHomeo.iter_add hEXP _ _))

theorem cascDAG_eval_step_and_iter (k : Nat) :
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (gFCTot k)) (DyadHomeo.iter hFC (2 ^ (k + 1))) ∧
    HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (gStep k)) (hStep k) ∧
    (∀ j, j ≤ k → HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (gIter k j)) (DyadHomeo.iter (hStep k) (2 ^ j))) := by
  have hwf := cascUTLC_BF_DAG_wf k
  rcases cascDAG_eval_fcExpPow k (k + 1) (Nat.le_refl _) with ⟨hfc, hexp⟩
  have hcomb := cascDAG_eval_comb k k (Nat.le_refl k)
  have hexp2 := (cascDAG_eval_base k).2.2.2.2.2.1
  have hltE : gEXPPlus2 k < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; unfold gEXPPlus2; omega
  have hltH : gHalfStep k < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; unfold gHalfStep; omega
  have hltS : gStep k < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; unfold gStep; omega
  have hgE : (cascUTLC_BF_DAG k).getD (gEXPPlus2 k) .id = .cat (gEXPTot k) 23 := by
    rw [cascDAG_getD k _ (by rwa [cascUTLC_BF_DAG_length] at hltE)]
    unfold cascGateAt gEXPPlus2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hgH : (cascUTLC_BF_DAG k).getD (gHalfStep k) .id = .cat (gFCTot k) (gComb k k) := by
    rw [cascDAG_getD k _ (by rwa [cascUTLC_BF_DAG_length] at hltH)]
    unfold cascGateAt gHalfStep; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hgS : (cascUTLC_BF_DAG k).getD (gStep k) .id = .cat (gHalfStep k) (gEXPPlus2 k) := by
    rw [cascDAG_getD k _ (by rwa [cascUTLC_BF_DAG_length] at hltS)]
    unfold cascGateAt gStep; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have eE : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (gEXPPlus2 k)) (DyadHomeo.comp (DyadHomeo.iter hEXP (2 ^ (k + 1))) (DyadHomeo.comp hEXP hEXP)) := by
    rw [evalDAG_step_eq hwf hltE, hgE]; exact DyadHomeo.homeoEqv_comp hexp hexp2
  have eH : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (gHalfStep k)) (DyadHomeo.comp (DyadHomeo.iter hFC (2 ^ (k + 1))) (hCombBF k)) := by
    rw [evalDAG_step_eq hwf hltH, hgH]; exact DyadHomeo.homeoEqv_comp hfc hcomb
  have eS : HomeoEqv (evalDAG (cascUTLC_BF_DAG k) (gStep k)) (hStep k) := by
    rw [evalDAG_step_eq hwf hltS, hgS, hStep_def]; exact DyadHomeo.homeoEqv_comp eH eE
  refine ⟨hfc, eS, ?_⟩
  intro j; induction j with
  | zero =>
    intro _ x
    rw [show gIter k 0 = gStep k from rfl, show (2 : Nat) ^ 0 = 1 from rfl, iter_one_fwd]
    exact eS x
  | succ m ih =>
    intro hm; have ihm := ih (by omega)
    have hltI : gIter k (m + 1) < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; unfold gIter; omega
    have hgI : (cascUTLC_BF_DAG k).getD (gIter k (m + 1)) .id = .cat (gIter k m) (gIter k m) := by
      rw [cascDAG_getD k _ (by rwa [cascUTLC_BF_DAG_length] at hltI)]
      unfold cascGateAt gIter
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only; rw [show 29 + 7 * k + (m + 1) - (30 + 7 * k) = m by omega]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [evalDAG_step_eq hwf hltI, hgI, hpow]
    exact DyadHomeo.homeoEqv_trans (DyadHomeo.homeoEqv_comp ihm ihm) (DyadHomeo.homeoEqv_symm (DyadHomeo.iter_add (hStep k) _ _))

-- =============================================================================
-- Exact Orbit Dynamics, Slope Separation, & `FixedGermJump` Impossibility
-- =============================================================================

private theorem dyad_sub_one_eqv_add_negOne (w : Dyad) : Dyad.Eqv (Dyad.sub w Dyad.one) (Dyad.add w Dyad.negOne) := by
  unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.one Dyad.negOne; dsimp only
  simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.neg_mul, Int.add_neg_eq_sub, Nat.add_zero]

private theorem dyad_sub_one_eqv_add_zeroSub (e : Nat) :
    Dyad.Eqv (Dyad.sub Dyad.one (Dyad.pow2Neg e)) (Dyad.add Dyad.one (Dyad.sub Dyad.zero (Dyad.pow2Neg e))) := by
  unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.one Dyad.zero Dyad.pow2Neg; dsimp only
  simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.zero_mul, Nat.zero_add]
  congr 1; all_goals omega

private theorem dyad_zeroSub_lt_subOne {e : Nat} {x : Dyad} (h : Dyad.Lt (Dyad.oneSubPow2 e) x) :
    Dyad.Lt (Dyad.sub Dyad.zero (Dyad.pow2Neg e)) (Dyad.sub x Dyad.one) := by
  have h1 := (Dyad.lt_congr (Dyad.eqv_trans (Dyad.oneSubPow2_eqv_sub e) (dyad_sub_one_eqv_add_zeroSub e)) (Dyad.eqv_refl x)).mp h
  exact Dyad.lt_sub_iff_add_lt.mpr ((Dyad.lt_congr (Dyad.add_comm _ _) (Dyad.eqv_refl x)).mp h1)

private theorem dyad_subOne_lt_zeroSub {e : Nat} {x : Dyad} (h : Dyad.Lt x (Dyad.oneSubPow2 e)) :
    Dyad.Lt (Dyad.sub x Dyad.one) (Dyad.sub Dyad.zero (Dyad.pow2Neg e)) := by
  have h1 := (Dyad.lt_congr (Dyad.eqv_refl x) (Dyad.eqv_trans (Dyad.oneSubPow2_eqv_sub e) (dyad_sub_one_eqv_add_zeroSub e))).mp h
  exact Dyad.sub_lt_iff_lt_add.mpr ((Dyad.lt_congr (Dyad.eqv_refl x) (Dyad.add_comm _ _)).mp h1)

private theorem dyad_oneSubPow2_lt_addOne {e : Nat} {d : Dyad} (h : Dyad.Lt (Dyad.sub Dyad.zero (Dyad.pow2Neg e)) d) :
    Dyad.Lt (Dyad.oneSubPow2 e) (Dyad.add Dyad.one d) := by
  refine (Dyad.lt_congr (Dyad.eqv_trans (Dyad.oneSubPow2_eqv_sub e) (dyad_sub_one_eqv_add_zeroSub e)) (Dyad.eqv_refl _)).mpr ?_
  refine (Dyad.lt_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)).mpr ?_
  exact Dyad.lt_sub_iff_add_lt.mp ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel d Dyad.one))).mp h)

private theorem dyad_addOne_lt_oneSubPow2 {e : Nat} {d : Dyad} (h : Dyad.Lt d (Dyad.sub Dyad.zero (Dyad.pow2Neg e))) :
    Dyad.Lt (Dyad.add Dyad.one d) (Dyad.oneSubPow2 e) := by
  refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (Dyad.oneSubPow2_eqv_sub e) (dyad_sub_one_eqv_add_zeroSub e))).mpr ?_
  refine (Dyad.lt_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)).mpr ?_
  exact Dyad.sub_lt_iff_lt_add.mp ((Dyad.lt_congr (Dyad.eqv_symm (Dyad.sub_add_cancel d Dyad.one)) (Dyad.eqv_refl _)).mp h)

private theorem dyad_zeroSub_add_half (e : Nat) :
    Dyad.Eqv (Dyad.add (Dyad.sub Dyad.zero (Dyad.pow2Neg e)) (Dyad.pow2Neg (e + 1)))
             (Dyad.sub Dyad.zero (Dyad.pow2Neg (e + 1))) := by
  have pL : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub Dyad.zero (Dyad.pow2Neg e)) (Dyad.pow2Neg (e + 1))) (Dyad.pow2Neg (e + 1))) Dyad.zero :=
    Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.pow2Neg_add_self e)) (Dyad.add_sub_cancel _ _))
  exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ (Dyad.pow2Neg (e + 1)))) (Dyad.sub_congr pL (Dyad.eqv_refl _))

theorem hStart_one_eqv : Dyad.Eqv (hStart.fwd Dyad.one) Dyad.q13_16 ∧ inBand 1 Dyad.q13_16 := by
  refine ⟨?_, Dyad.ltb_true_iff.mp rfl, Dyad.ltb_true_iff.mp rfl⟩
  unfold hStart DyadHomeo.comp; dsimp only
  have s1 : Dyad.Eqv (DyadHomeo.genX.fwd Dyad.one) Dyad.q1_2 :=
    Dyad.eqv_trans (DyadHomeo.genX_of_le_two (Dyad.leb_true_iff.mp rfl)) (Dyad.eqb_true_iff.mp rfl)
  have s2 : Dyad.Eqv (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd Dyad.one)) Dyad.q1_4 :=
    Dyad.eqv_trans (DyadHomeo.genX.congr s1) (Dyad.eqv_trans (DyadHomeo.genX_of_le_two (Dyad.leb_true_iff.mp rfl)) (Dyad.eqb_true_iff.mp rfl))
  have s3 : Dyad.Eqv (hBumpBF1.fwd (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd Dyad.one))) Dyad.q3_8 :=
    Dyad.eqv_trans (hBumpBF1.congr s2) (Dyad.eqv_trans (theorem_bumpBF1_exact_4piece.2.1 Dyad.q1_4 (Dyad.ltb_true_iff.mp rfl) (Dyad.le_refl _)) (Dyad.eqb_true_iff.mp rfl))
  have s4 : Dyad.Eqv (hEXP.fwd (hBumpBF1.fwd (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd Dyad.one)))) ⟨5, 3⟩ :=
    Dyad.eqv_trans (hEXP.congr s3) (Dyad.eqv_trans (hEXP_exact.2.1 Dyad.q3_8 (Dyad.ltb_true_iff.mp rfl) (Dyad.leb_true_iff.mp rfl)) (Dyad.eqb_true_iff.mp rfl))
  exact Dyad.eqv_trans (hEXP.congr s4) (Dyad.eqv_trans (hEXP_exact.2.2.1 ⟨5, 3⟩ (Dyad.ltb_true_iff.mp rfl) (Dyad.leb_true_iff.mp rfl)) (Dyad.eqb_true_iff.mp rfl))

/-- Exact `hStep k` action on odd bands `inBand (2*r + 1)` (`r < 2^k`):
    maps `inBand (2*r + 1)` strictly into `inBand (2*(r + 1) + 1)` with exact affine slope `-3`! -/
theorem hStep_on_odd_band (k r : Nat) (hr : r < 2 ^ k) :
    (∀ x, inBand (2 * r + 1) x → inBand (2 * (r + 1) + 1) ((hStep k).fwd x)) ∧
    (∀ u v, inBand (2 * r + 1) u → inBand (2 * r + 1) v →
      Dyad.Eqv (Dyad.sub ((hStep k).fwd v) ((hStep k).fwd u)) (Dyad.scale2 (Dyad.sub v u) (-3))) := by
  let M := 2 ^ (k + 1)
  let j := 2 * r + 1
  let m := 2 ^ k - 1 - r
  have hM : M = 2 * 2 ^ k := by dsimp only [M]; rw [Nat.pow_succ]; omega
  have hjM : j < M := by omega
  have hm : m < 2 ^ k := by omega
  have hMj : M - j = 2 * m + 1 := by omega
  let x' : Dyad → Dyad := fun x => Dyad.add Dyad.one (Dyad.sub (Dyad.half (Dyad.sub x Dyad.one)) (Dyad.pow2Neg (j + 3)))
  have hx'_band : ∀ x, inBand j x → inBand j (x' x) := by
    intro x hx
    have hhalf_lo : Dyad.Lt (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 2))) (Dyad.half (Dyad.sub x Dyad.one)) := by
      have h := (Dyad.scale2_lt_iff (-1)).mpr (dyad_zeroSub_lt_subOne hx.1)
      have hL : Dyad.Eqv (Dyad.scale2 (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 1))) (-1)) (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 2))) :=
        Dyad.eqv_trans (Dyad.scale2_sub_dyad _ _ (-1)) (Dyad.sub_congr (Dyad.scale2_zero_dyad (-1)) (Dyad.scale2_pow2Neg_int (j + 1) (-1) 1 rfl))
      exact (Dyad.lt_congr hL (Dyad.scale2_neg_one _)).mp h
    have hhalf_hi : Dyad.Lt (Dyad.half (Dyad.sub x Dyad.one)) (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 3))) := by
      have h := (Dyad.scale2_lt_iff (-1)).mpr (dyad_subOne_lt_zeroSub hx.2)
      have hR : Dyad.Eqv (Dyad.scale2 (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 2))) (-1)) (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 3))) :=
        Dyad.eqv_trans (Dyad.scale2_sub_dyad _ _ (-1)) (Dyad.sub_congr (Dyad.scale2_zero_dyad (-1)) (Dyad.scale2_pow2Neg_int (j + 2) (-1) 1 rfl))
      exact (Dyad.lt_congr (Dyad.scale2_neg_one _) hR).mp h
    have hlo_d : Dyad.Lt (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 1))) (Dyad.sub (Dyad.half (Dyad.sub x Dyad.one)) (Dyad.pow2Neg (j + 3))) := by
      refine Dyad.lt_sub_iff_add_lt.mpr (Dyad.lt_of_le_of_lt ?_ hhalf_lo)
      have hle : Dyad.Le (Dyad.add (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 1))) (Dyad.pow2Neg (j + 3)))
                         (Dyad.add (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 1))) (Dyad.pow2Neg (j + 2))) :=
        (Dyad.le_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)).mp (Dyad.add_le_add_right (Dyad.pow2Neg_le_pow2Neg (by omega)))
      exact (Dyad.le_congr (Dyad.eqv_refl _) (dyad_zeroSub_add_half (j + 1))).mp hle
    have hhi_d : Dyad.Lt (Dyad.sub (Dyad.half (Dyad.sub x Dyad.one)) (Dyad.pow2Neg (j + 3))) (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 2))) :=
      Dyad.sub_lt_iff_lt_add.mpr (Dyad.lt_of_lt_of_le hhalf_hi
        ((Dyad.le_congr (dyad_zeroSub_add_half (j + 2)) (Dyad.eqv_refl _)).mp (Dyad.le_refl _)))
    exact ⟨dyad_oneSubPow2_lt_addOne hlo_d, dyad_addOne_lt_oneSubPow2 hhi_d⟩
  have hmid_eq : ∀ x, inBand j x →
      Dyad.Eqv ((DyadHomeo.iter hEXP M).fwd ((hCombBF k).fwd ((DyadHomeo.iter hFC M).fwd x))) (x' x) := by
    intro x hx
    have hfc_x := theorem_hFC_pow_exact_distinct_slopes M j hjM hx
    have hfc_x' := theorem_hFC_pow_exact_distinct_slopes M j hjM (hx'_band x hx)
    have hlo_y : Dyad.Lt (Dyad.pow2Neg (2 * m + 2)) ((DyadHomeo.iter hFC M).fwd x) := by rw [show 2 * m + 2 = M - j + 1 by omega]; exact hfc_x.1
    have hhi_y : Dyad.Le ((DyadHomeo.iter hFC M).fwd x) (Dyad.pow2Neg (2 * m + 1)) := by rw [← hMj]; exact Dyad.le_of_lt hfc_x.2.1
    have hcomb_y := (theorem_combBF_exact_2powk_bumps k).2.1 m hm _ hlo_y hhi_y
    have hsame : Dyad.Eqv ((hCombBF k).fwd ((DyadHomeo.iter hFC M).fwd x)) ((DyadHomeo.iter hFC M).fwd (x' x)) := by
      refine Dyad.eqv_trans hcomb_y (Dyad.eqv_trans ?_ (Dyad.eqv_symm hfc_x'.2.2))
      have hx'sub : Dyad.Eqv (Dyad.sub (x' x) Dyad.one) (Dyad.sub (Dyad.half (Dyad.sub x Dyad.one)) (Dyad.pow2Neg (j + 3))) :=
        Dyad.eqv_trans (Dyad.sub_congr (Dyad.add_comm _ _) (Dyad.eqv_refl _)) (Dyad.sub_add_cancel _ _)
      have hsc_x' : Dyad.Eqv (Dyad.scale2 (Dyad.sub (x' x) Dyad.one) (j : Int))
          (Dyad.sub (Dyad.half (Dyad.scale2 (Dyad.sub x Dyad.one) (j : Int))) Dyad.q1_8) := by
        refine Dyad.eqv_trans (Dyad.scale2_congr (j : Int) hx'sub) (Dyad.eqv_trans (Dyad.scale2_sub_dyad _ _ (j : Int)) (Dyad.sub_congr ?_ ?_))
        · refine Dyad.eqv_trans (Dyad.scale2_congr (j : Int) (Dyad.half_eqv_scale2 _)) (Dyad.eqv_trans (Dyad.scale2_scale2 _ (-1) (j : Int)) ?_)
          rw [show (-1 : Int) + (j : Int) = (j : Int) + (-1) by omega]
          exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_scale2 _ (j : Int) (-1))) (Dyad.scale2_neg_one _)
        · have h := Dyad.scale2_pow2Neg_pos (j + 3) j (by omega); rwa [show j + 3 - j = 3 by omega] at h
      have hinner : Dyad.Eqv (Dyad.add (Dyad.half (Dyad.add Dyad.q3_4 (Dyad.scale2 (Dyad.sub x Dyad.one) (j : Int)))) Dyad.q1_4)
                             (Dyad.add Dyad.q3_4 (Dyad.scale2 (Dyad.sub (x' x) Dyad.one) (j : Int))) := by
        refine Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (Dyad.half_eqv_scale2 _) (Dyad.scale2_add_dyad _ _ (-1))) (Dyad.eqv_refl Dyad.q1_4)) ?_
        refine Dyad.eqv_trans (Dyad.add_congr (Dyad.add_congr (Dyad.eqb_true_iff.mp rfl : Dyad.Eqv (Dyad.scale2 Dyad.q3_4 (-1)) ⟨3, 3⟩) (Dyad.scale2_neg_one _)) (Dyad.eqv_refl _)) ?_
        let u := Dyad.half (Dyad.scale2 (Dyad.sub x Dyad.one) (j : Int))
        have hL : Dyad.Eqv (Dyad.add (Dyad.add ⟨3, 3⟩ u) Dyad.q1_4) (Dyad.add ⟨5, 3⟩ u) :=
          Dyad.eqv_trans (Dyad.add_assoc _ u _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm u _))
            (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ u)) (Dyad.add_congr (Dyad.eqb_true_iff.mp rfl) (Dyad.eqv_refl u))))
        have hR : Dyad.Eqv (Dyad.add Dyad.q3_4 (Dyad.sub u Dyad.q1_8)) (Dyad.add ⟨5, 3⟩ u) := by
          have p1 : Dyad.Eqv (Dyad.add (Dyad.add Dyad.q3_4 (Dyad.sub u Dyad.q1_8)) Dyad.q1_8) (Dyad.add Dyad.q3_4 u) :=
            Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_sub_cancel u Dyad.q1_8))
          have p2 : Dyad.Eqv (Dyad.add (Dyad.add ⟨5, 3⟩ u) Dyad.q1_8) (Dyad.add Dyad.q3_4 u) :=
            Dyad.eqv_trans (Dyad.add_assoc _ u _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm u _))
              (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ u)) (Dyad.add_congr (Dyad.eqb_true_iff.mp rfl) (Dyad.eqv_refl u))))
          exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ Dyad.q1_8))
            (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_trans p1 (Dyad.eqv_symm p2)) (Dyad.eqv_refl _)) (Dyad.sub_add_cancel _ _))
        exact Dyad.eqv_trans hL (Dyad.eqv_trans (Dyad.eqv_symm hR) (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsc_x')))
      have hsc_q14 : Dyad.Eqv (Dyad.scale2 Dyad.q1_4 (-((M - j - 1 : Nat) : Int))) (Dyad.pow2Neg (2 * m + 2)) := by
        have h := Dyad.scale2_pow2Neg_int 2 (-((M - j - 1 : Nat) : Int)) (M - j - 1) rfl
        rwa [show 2 + (M - j - 1) = 2 * m + 2 by omega] at h
      have hsc_half : Dyad.Eqv (Dyad.half ((DyadHomeo.iter hFC M).fwd x))
          (Dyad.scale2 (Dyad.half (Dyad.add Dyad.q3_4 (Dyad.scale2 (Dyad.sub x Dyad.one) (j : Int)))) (-((M - j - 1 : Nat) : Int))) := by
        refine Dyad.eqv_trans (Dyad.half_congr hfc_x.2.2) (Dyad.eqv_trans (Dyad.half_eqv_scale2 _) (Dyad.eqv_trans (Dyad.scale2_scale2 _ _ _) ?_))
        rw [show -((M - j - 1 : Nat) : Int) + -1 = -1 + -((M - j - 1 : Nat) : Int) by omega]
        exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_scale2 _ (-1) _)) (Dyad.scale2_congr _ (Dyad.scale2_neg_one _))
      exact Dyad.eqv_trans (Dyad.add_congr hsc_half (Dyad.eqv_symm hsc_q14))
        (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_add_dyad _ _ _)) (Dyad.scale2_congr _ hinner))
    exact Dyad.eqv_trans ((DyadHomeo.iter hEXP M).congr hsame) (hEXP_iter_hFC_iter_inv M (x' x))
  constructor
  · intro x hx
    have hstep_eq : Dyad.Eqv ((hStep k).fwd x) ((DyadHomeo.comp hEXP hEXP).fwd (x' x)) := by
      rw [hStep_fwd_eq]; exact (DyadHomeo.comp hEXP hEXP).congr (hmid_eq x hx)
    have hb : inBand (2 * (r + 1) + 1) ((DyadHomeo.comp hEXP hEXP).fwd (x' x)) := hEXP_sq_band (hx'_band x hx)
    exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hstep_eq)).mp hb.1,
           (Dyad.lt_congr (Dyad.eqv_symm hstep_eq) (Dyad.eqv_refl _)).mp hb.2⟩
  · intro u v hu hv
    have heqv : Dyad.Eqv ((hStep k).fwd v) ((DyadHomeo.comp hEXP hEXP).fwd (x' v)) := by
      rw [hStep_fwd_eq]; exact (DyadHomeo.comp hEXP hEXP).congr (hmid_eq v hv)
    have hequ : Dyad.Eqv ((hStep k).fwd u) ((DyadHomeo.comp hEXP hEXP).fwd (x' u)) := by
      rw [hStep_fwd_eq]; exact (DyadHomeo.comp hEXP hEXP).congr (hmid_eq u hu)
    refine Dyad.eqv_trans (Dyad.sub_congr heqv hequ) (Dyad.eqv_trans (hEXP_sq_affine_diff (hx'_band u hu) (hx'_band v hv)) ?_)
    have hdiff_x' : Dyad.Eqv (Dyad.sub (x' v) (x' u)) (Dyad.scale2 (Dyad.sub v u) (-1)) := by
      dsimp only [x']
      refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)) (Dyad.eqv_trans (Dyad.sub_add_cancel_right _ _ Dyad.one) ?_)
      have h1 : ∀ w, Dyad.Eqv (Dyad.sub w (Dyad.pow2Neg (j + 3))) (Dyad.add w ⟨-1, j + 3⟩) := fun w => by
        unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.pow2Neg; dsimp only; simp only [Int.one_mul, Int.neg_mul, Int.add_neg_eq_sub]
      refine Dyad.eqv_trans (Dyad.eqv_trans (Dyad.sub_congr (h1 _) (h1 _)) (Dyad.sub_add_cancel_right _ _ ⟨-1, j + 3⟩)) ?_
      refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.half_eqv_scale2 _) (Dyad.half_eqv_scale2 _))
        (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_sub_dyad _ _ (-1))) (Dyad.scale2_congr (-1) ?_))
      exact Dyad.eqv_trans (Dyad.sub_congr (dyad_sub_one_eqv_add_negOne v) (dyad_sub_one_eqv_add_negOne u)) (Dyad.sub_add_cancel_right v u Dyad.negOne)
    exact Dyad.eqv_trans (Dyad.scale2_congr (-2) hdiff_x') (Dyad.scale2_scale2 (Dyad.sub v u) (-1) (-2))

theorem orbitPt_inBand (k : Nat) : ∀ r, r ≤ 2 ^ k → inBand (2 * r + 1) (orbitPt k r) := by
  intro r; induction r with
  | zero => intro _; rw [orbitPt_zero]; exact hStart_one_eqv.2
  | succ m ih => intro hm; rw [orbitPt_succ]; exact (hStep_on_odd_band k m (by omega)).1 (orbitPt k m) (ih (by omega))

/-- Key slope-separation theorem on even bands `inBand (2*r + 2)`:
    for EVERY `r < 2^k`, there is an open subinterval `(a, b) ⊂ inBand (2*r + 2)` where `hStep k`
    has exact affine slope `s' ∈ {-1, -2}` with **`s' ≠ -3`**! -/
theorem hStep_even_band_slope_ne_neg3 (k r : Nat) (hr : r < 2 ^ k) :
    ∃ (a b : Dyad) (s' : Int),
      s' ≠ -3 ∧
      Dyad.Le (Dyad.oneSubPow2 (2 * r + 3)) a ∧
      Dyad.Lt a b ∧
      Dyad.Le b (Dyad.oneSubPow2 (2 * r + 4)) ∧
      (∀ u v, Dyad.Lt a u → Dyad.Lt u v → Dyad.Lt v b →
        Dyad.Eqv (Dyad.sub ((hStep k).fwd v) ((hStep k).fwd u)) (Dyad.scale2 (Dyad.sub v u) s')) := by
  let M := 2 ^ (k + 1)
  have hM : M = 2 * 2 ^ k := by dsimp only [M]; rw [Nat.pow_succ]; omega
  by_cases hlast : r + 1 = 2 ^ k
  · refine ⟨Dyad.oneSubPow2 (2 * r + 3), Dyad.oneSubPow2 (2 * r + 4), -2, by decide,
            Dyad.le_refl _, Dyad.oneSubPow2_lt _ _ (by omega), Dyad.le_refl _, ?_⟩
    intro u v hau huv hvb
    have h2r : 2 * r + 2 = M := by omega
    have huM : inBand M u := ⟨by rw [← h2r]; exact hau, by rw [← h2r]; exact Dyad.lt_trans huv hvb⟩
    have hvM : inBand M v := ⟨by rw [← h2r]; exact Dyad.lt_trans hau huv, by rw [← h2r]; exact hvb⟩
    have hact : ∀ x, inBand M x → Dyad.Eqv ((hStep k).fwd x) ((DyadHomeo.comp hEXP hEXP).fwd x) := by
      intro x hx
      rw [hStep_fwd_eq]
      have hfc := hFC_iter_band_exact M M (Nat.le_refl M) hx
      rw [Nat.sub_self] at hfc
      have hcomb_id := (theorem_combBF_exact_2powk_bumps k).2.2.2.1 _ hfc.1.1
      exact (DyadHomeo.comp hEXP hEXP).congr (Dyad.eqv_trans ((DyadHomeo.iter hEXP M).congr hcomb_id) (hEXP_iter_hFC_iter_inv M x))
    exact Dyad.eqv_trans (Dyad.sub_congr (hact v hvM) (hact u huM)) (hEXP_sq_affine_diff huM hvM)
  · let j := 2 * r + 2
    let m' := 2 ^ k - 2 - r
    have hjM : j < M := by omega
    have hm' : m' < 2 ^ k := by omega
    have hMj : M - j = 2 * m' + 2 := by omega
    let a := Dyad.oneSubPow2 (j + 1)
    let b := Dyad.add a (Dyad.pow2Neg (j + 3))
    have hab : Dyad.Lt a b :=
      (Dyad.lt_congr (Dyad.eqv_symm (Dyad.add_zero a)) (Dyad.eqv_refl _)).mpr
        ((Dyad.lt_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)).mp
          (Dyad.lt_sub_iff_add_lt.mp ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ a))).mp (Dyad.pow2Neg_pos (j + 3)))))
    have hble : Dyad.Le b (Dyad.oneSubPow2 (j + 2)) := by
      have h1 : Dyad.Eqv (Dyad.add (Dyad.oneSubPow2 (j + 1)) (Dyad.pow2Neg (j + 2))) (Dyad.oneSubPow2 (j + 2)) := by
        refine Dyad.eqv_trans (Dyad.add_congr (Dyad.oneSubPow2_eqv_sub (j + 1)) (Dyad.eqv_refl _)) ?_
        have pL : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub Dyad.one (Dyad.pow2Neg (j + 1))) (Dyad.pow2Neg (j + 2))) (Dyad.pow2Neg (j + 2))) Dyad.one :=
          Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.pow2Neg_add_self (j + 1))) (Dyad.add_sub_cancel _ _))
        exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ (Dyad.pow2Neg (j + 2))))
          (Dyad.eqv_trans (Dyad.sub_congr pL (Dyad.eqv_refl _)) (Dyad.eqv_symm (Dyad.oneSubPow2_eqv_sub (j + 2))))
      exact (Dyad.le_congr (Dyad.eqv_refl b) h1).mp
        ((Dyad.le_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)).mp (Dyad.add_le_add_right (Dyad.pow2Neg_le_pow2Neg (by omega))))
    refine ⟨a, b, -1, by decide, Dyad.le_refl a, hab, hble, ?_⟩
    let x'' : Dyad → Dyad := fun x => Dyad.add Dyad.one (Dyad.add (Dyad.scale2 (Dyad.sub x Dyad.one) 1) (Dyad.pow2Neg (j + 1)))
    have hx''_band : ∀ x, Dyad.Lt a x → Dyad.Lt x b → inBand j (x'' x) := by
      intro x hax hxb
      have hhi_sub : Dyad.Lt (Dyad.sub x Dyad.one) (Dyad.add (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 1))) (Dyad.pow2Neg (j + 3))) := by
        have h1 := (Dyad.lt_congr (Dyad.eqv_refl x) (Dyad.add_congr (Dyad.eqv_trans (Dyad.oneSubPow2_eqv_sub (j + 1)) (dyad_sub_one_eqv_add_zeroSub (j + 1))) (Dyad.eqv_refl _))).mp hxb
        have h2 := (Dyad.lt_congr (Dyad.eqv_refl x) (Dyad.add_assoc _ _ _)).mp h1
        exact Dyad.sub_lt_iff_lt_add.mpr ((Dyad.lt_congr (Dyad.eqv_refl x) (Dyad.add_comm _ _)).mp h2)
      have hsc_lo : Dyad.Lt (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 1))) (Dyad.add (Dyad.scale2 (Dyad.sub x Dyad.one) 1) (Dyad.pow2Neg (j + 1))) := by
        have h1 := (Dyad.scale2_lt_iff 1).mpr (dyad_zeroSub_lt_subOne hax)
        have hL : Dyad.Eqv (Dyad.scale2 (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 1))) 1) (Dyad.sub Dyad.zero (Dyad.pow2Neg j)) :=
          Dyad.eqv_trans (Dyad.scale2_sub_dyad _ _ 1) (Dyad.sub_congr (Dyad.scale2_zero_dyad 1) (Dyad.scale2_pow2Neg_pos (j + 1) 1 (by omega)))
        have h2 := (Dyad.lt_congr hL (Dyad.eqv_refl _)).mp h1
        exact (Dyad.lt_congr (dyad_zeroSub_add_half j) (Dyad.eqv_refl _)).mp
          (Dyad.lt_sub_iff_add_lt.mp ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.sub_add_cancel _ (Dyad.pow2Neg (j + 1))))).mp h2))
      have hsc_hi : Dyad.Lt (Dyad.add (Dyad.scale2 (Dyad.sub x Dyad.one) 1) (Dyad.pow2Neg (j + 1))) (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 2))) := by
        have h1 := (Dyad.scale2_lt_iff 1).mpr hhi_sub
        have hR : Dyad.Eqv (Dyad.scale2 (Dyad.add (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 1))) (Dyad.pow2Neg (j + 3))) 1)
                           (Dyad.add (Dyad.sub Dyad.zero (Dyad.pow2Neg j)) (Dyad.pow2Neg (j + 2))) :=
          Dyad.eqv_trans (Dyad.scale2_add_dyad _ _ 1) (Dyad.add_congr
            (Dyad.eqv_trans (Dyad.scale2_sub_dyad _ _ 1) (Dyad.sub_congr (Dyad.scale2_zero_dyad 1) (Dyad.scale2_pow2Neg_pos (j + 1) 1 (by omega))))
            (Dyad.scale2_pow2Neg_pos (j + 3) 1 (by omega)))
        have h2 := (Dyad.lt_congr (Dyad.eqv_refl _) hR).mp h1
        have hE : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub Dyad.zero (Dyad.pow2Neg j)) (Dyad.pow2Neg (j + 2))) (Dyad.pow2Neg (j + 1)))
                           (Dyad.sub Dyad.zero (Dyad.pow2Neg (j + 2))) :=
          Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _))
            (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _))
              (Dyad.eqv_trans (Dyad.add_congr (dyad_zeroSub_add_half j) (Dyad.eqv_refl _)) (dyad_zeroSub_add_half (j + 1)))))
        exact (Dyad.lt_congr (Dyad.eqv_refl _) hE).mp
          (Dyad.sub_lt_iff_lt_add.mp ((Dyad.lt_congr (Dyad.eqv_symm (Dyad.sub_add_cancel _ (Dyad.pow2Neg (j + 1)))) (Dyad.eqv_refl _)).mp h2))
      exact ⟨dyad_oneSubPow2_lt_addOne hsc_lo, dyad_addOne_lt_oneSubPow2 hsc_hi⟩
    have hmid_eq : ∀ x, Dyad.Lt a x → Dyad.Lt x b →
        Dyad.Eqv ((DyadHomeo.iter hEXP M).fwd ((hCombBF k).fwd ((DyadHomeo.iter hFC M).fwd x))) (x'' x) := by
      intro x hax hxb
      have hfc_x := theorem_hFC_pow_exact_distinct_slopes M j hjM ⟨hax, Dyad.lt_of_lt_of_le hxb hble⟩
      have hfc_x'' := theorem_hFC_pow_exact_distinct_slopes M j hjM (hx''_band x hax hxb)
      have hlo_y : Dyad.Lt (Dyad.pow2Neg (2 * m' + 3)) ((DyadHomeo.iter hFC M).fwd x) := by rw [show 2 * m' + 3 = M - j + 1 by omega]; exact hfc_x.1
      have hhi_y : Dyad.Le ((DyadHomeo.iter hFC M).fwd x) (Dyad.pow2Neg (2 * m' + 2)) := by rw [show 2 * m' + 2 = M - j by omega]; exact Dyad.le_of_lt hfc_x.2.1
      have hcomb_y := (theorem_combBF_exact_2powk_bumps k).1 m' hm' _ hlo_y hhi_y
      have hsame : Dyad.Eqv ((hCombBF k).fwd ((DyadHomeo.iter hFC M).fwd x)) ((DyadHomeo.iter hFC M).fwd (x'' x)) := by
        refine Dyad.eqv_trans hcomb_y (Dyad.eqv_trans ?_ (Dyad.eqv_symm hfc_x''.2.2))
        have hx''sub : Dyad.Eqv (Dyad.sub (x'' x) Dyad.one) (Dyad.add (Dyad.scale2 (Dyad.sub x Dyad.one) 1) (Dyad.pow2Neg (j + 1))) :=
          Dyad.eqv_trans (Dyad.sub_congr (Dyad.add_comm _ _) (Dyad.eqv_refl _)) (Dyad.sub_add_cancel _ _)
        have hsc_x'' : Dyad.Eqv (Dyad.scale2 (Dyad.sub (x'' x) Dyad.one) (j : Int))
            (Dyad.add (Dyad.scale2 (Dyad.scale2 (Dyad.sub x Dyad.one) (j : Int)) 1) Dyad.q1_2) := by
          refine Dyad.eqv_trans (Dyad.scale2_congr (j : Int) hx''sub) (Dyad.eqv_trans (Dyad.scale2_add_dyad _ _ (j : Int)) (Dyad.add_congr ?_ ?_))
          · refine Dyad.eqv_trans (Dyad.scale2_scale2 _ 1 (j : Int)) ?_
            rw [show (1 : Int) + (j : Int) = (j : Int) + 1 by omega]; exact Dyad.eqv_symm (Dyad.scale2_scale2 _ (j : Int) 1)
          · have h := Dyad.scale2_pow2Neg_pos (j + 1) j (by omega); rwa [show j + 1 - j = 1 by omega] at h
        have hinner : Dyad.Eqv (Dyad.sub (Dyad.scale2 (Dyad.add Dyad.q3_4 (Dyad.scale2 (Dyad.sub x Dyad.one) (j : Int))) 1) Dyad.q1_4)
                               (Dyad.add Dyad.q3_4 (Dyad.scale2 (Dyad.sub (x'' x) Dyad.one) (j : Int))) := by
          refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.scale2_add_dyad _ _ 1) (Dyad.eqv_refl _)) ?_
          refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.add_congr (Dyad.eqb_true_iff.mp rfl : Dyad.Eqv (Dyad.scale2 Dyad.q3_4 1) ⟨3, 1⟩) (Dyad.eqv_refl _)) (Dyad.eqv_refl _)) ?_
          let u := Dyad.scale2 (Dyad.scale2 (Dyad.sub x Dyad.one) (j : Int)) 1
          have hL : Dyad.Eqv (Dyad.sub (Dyad.add ⟨3, 1⟩ u) Dyad.q1_4) (Dyad.add ⟨5, 2⟩ u) := by
            have p1 := Dyad.add_sub_cancel (Dyad.add ⟨3, 1⟩ u) Dyad.q1_4
            have p2 : Dyad.Eqv (Dyad.add (Dyad.add ⟨5, 2⟩ u) Dyad.q1_4) (Dyad.add ⟨3, 1⟩ u) :=
              Dyad.eqv_trans (Dyad.add_assoc _ u _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm u _))
                (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ u)) (Dyad.add_congr (Dyad.eqb_true_iff.mp rfl) (Dyad.eqv_refl u))))
            exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ Dyad.q1_4))
              (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_trans p1 (Dyad.eqv_symm p2)) (Dyad.eqv_refl _)) (Dyad.sub_add_cancel _ _))
          have hR : Dyad.Eqv (Dyad.add Dyad.q3_4 (Dyad.add u Dyad.q1_2)) (Dyad.add ⟨5, 2⟩ u) :=
            Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm u _))
              (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ u)) (Dyad.add_congr (Dyad.eqb_true_iff.mp rfl) (Dyad.eqv_refl u)))
          exact Dyad.eqv_trans hL (Dyad.eqv_trans (Dyad.eqv_symm hR) (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hsc_x'')))
        have hsc_q14 : Dyad.Eqv (Dyad.scale2 Dyad.q1_4 (-((M - j - 1 : Nat) : Int))) (Dyad.pow2Neg (2 * m' + 3)) := by
          have h := Dyad.scale2_pow2Neg_int 2 (-((M - j - 1 : Nat) : Int)) (M - j - 1) rfl
          rwa [show 2 + (M - j - 1) = 2 * m' + 3 by omega] at h
        have hsc_dbl : Dyad.Eqv (Dyad.dbl ((DyadHomeo.iter hFC M).fwd x))
            (Dyad.scale2 (Dyad.scale2 (Dyad.add Dyad.q3_4 (Dyad.scale2 (Dyad.sub x Dyad.one) (j : Int))) 1) (-((M - j - 1 : Nat) : Int))) := by
          refine Dyad.eqv_trans (Dyad.dbl_congr hfc_x.2.2) (Dyad.eqv_trans (Dyad.dbl_eqv_scale2 _) (Dyad.eqv_trans (Dyad.scale2_scale2 _ _ _) ?_))
          rw [show -((M - j - 1 : Nat) : Int) + 1 = 1 + -((M - j - 1 : Nat) : Int) by omega]
          exact Dyad.eqv_symm (Dyad.scale2_scale2 _ 1 _)
        exact Dyad.eqv_trans (Dyad.sub_congr hsc_dbl (Dyad.eqv_symm hsc_q14))
          (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_sub_dyad _ _ _)) (Dyad.scale2_congr _ hinner))
      exact Dyad.eqv_trans ((DyadHomeo.iter hEXP M).congr hsame) (hEXP_iter_hFC_iter_inv M (x'' x))
    intro u v hau huv hvb
    have heqv : Dyad.Eqv ((hStep k).fwd v) ((DyadHomeo.comp hEXP hEXP).fwd (x'' v)) := by
      rw [hStep_fwd_eq]; exact (DyadHomeo.comp hEXP hEXP).congr (hmid_eq v (Dyad.lt_trans hau huv) hvb)
    have hequ : Dyad.Eqv ((hStep k).fwd u) ((DyadHomeo.comp hEXP hEXP).fwd (x'' u)) := by
      rw [hStep_fwd_eq]; exact (DyadHomeo.comp hEXP hEXP).congr (hmid_eq u hau (Dyad.lt_trans huv hvb))
    refine Dyad.eqv_trans (Dyad.sub_congr heqv hequ)
      (Dyad.eqv_trans (hEXP_sq_affine_diff (hx''_band u hau (Dyad.lt_trans huv hvb)) (hx''_band v (Dyad.lt_trans hau huv) hvb)) ?_)
    have hdiff_x'' : Dyad.Eqv (Dyad.sub (x'' v) (x'' u)) (Dyad.scale2 (Dyad.sub v u) 1) := by
      dsimp only [x'']
      refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.add_comm _ _) (Dyad.add_comm _ _)) (Dyad.eqv_trans (Dyad.sub_add_cancel_right _ _ Dyad.one) ?_)
      refine Dyad.eqv_trans (Dyad.sub_add_cancel_right _ _ (Dyad.pow2Neg (j + 1))) (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_sub_dyad _ _ 1)) ?_)
      exact Dyad.scale2_congr 1 (Dyad.eqv_trans (Dyad.sub_congr (dyad_sub_one_eqv_add_negOne v) (dyad_sub_one_eqv_add_negOne u)) (Dyad.sub_add_cancel_right v u Dyad.negOne))
    exact Dyad.eqv_trans (Dyad.scale2_congr (-2) hdiff_x'') (Dyad.scale2_scale2 (Dyad.sub v u) 1 (-2))

/-- Any sound piece of `gStep k` covering `orbitPt k r` (`r < 2^k`) MUST have slope `-3`. -/
theorem step_piece_slope_neg3 (k r : Nat) (hr : r < 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (evalDAG (cascUTLC_BF_DAG k) (gStep k))) (hdom : pc.InDom (orbitPt k r)) :
    pc.slope = -3 := by
  have hs' : pc.Sound (hStep k) := fun x hx =>
    Dyad.eqv_trans (Dyad.eqv_symm ((cascDAG_eval_step_and_iter k).2.1 x)) (hs x hx)
  have hzr := orbitPt_inBand k r (by omega)
  refine MergedBitPiece.sound_piece_slope_eq_of_left_affine hs' hdom hzr.1 ?_
  intro u hau huz; exact (hStep_on_odd_band k r hr).2 u (orbitPt k r) ⟨hau, Dyad.lt_trans huz hzr.2⟩ hzr

/-- **ORBIT SEPARATION**: NO sound piece of `gStep k` can cover BOTH `orbitPt k r1` and `orbitPt k r2`
    whenever `r1 < r2 ≤ 2^k`! -/
theorem step_piece_separates (k r1 r2 : Nat) (h12 : r1 < r2) (hr2 : r2 ≤ 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (evalDAG (cascUTLC_BF_DAG k) (gStep k)))
    (hd1 : pc.InDom (orbitPt k r1)) (hd2 : pc.InDom (orbitPt k r2)) : False := by
  have hs' : pc.Sound (hStep k) := fun x hx =>
    Dyad.eqv_trans (Dyad.eqv_symm ((cascDAG_eval_step_and_iter k).2.1 x)) (hs x hx)
  have hsl_neg3 : pc.slope = -3 := step_piece_slope_neg3 k r1 (by omega) hs hd1
  rcases hStep_even_band_slope_ne_neg3 k r1 (by omega) with ⟨a, b, s', hne, ha, hab, hb, haff⟩
  have hz1 := orbitPt_inBand k r1 (by omega)
  have hz2 := orbitPt_inBand k r2 hr2
  have hza : Dyad.Le (orbitPt k r1) a := Dyad.le_trans (Dyad.le_of_lt hz1.2) ha
  have hle2 : Dyad.Le (Dyad.oneSubPow2 (2 * r1 + 4)) (Dyad.oneSubPow2 (2 * r2 + 2)) := by
    by_cases h3 : r1 + 1 = r2
    · subst h3; exact Dyad.le_refl _
    · exact Dyad.le_of_lt (Dyad.oneSubPow2_lt (2 * r1 + 4) (2 * r2 + 2) (by omega))
  have hbz : Dyad.Le b (orbitPt k r2) := Dyad.le_trans hb (Dyad.le_trans hle2 (Dyad.le_of_lt hz2.1))
  have hsl_s' : pc.slope = s' := MergedBitPiece.sound_piece_slope_eq_of_inner_affine hs' hd1 hd2 hza hab hbz haff
  exact hne (hsl_s'.symm.trans hsl_neg3)

/-- **`FixedGermJump` IMPOSSIBILITY**: for EVERY `k : Nat`, EVERY `r < 2^k`, and EVERY sound piece `pc`
    of `gStep k` covering `x ≈ orbitPt k r`, `pc.canGermJump x = false` UNCONDITIONALLY! -/
theorem step_piece_not_selfTrapping (k r : Nat) (hr : r < 2 ^ k) {pc : MergedBitPiece} {x : Dyad}
    (hs : pc.Sound (evalDAG (cascUTLC_BF_DAG k) (gStep k))) (hx : Dyad.Eqv x (orbitPt k r)) :
    pc.canGermJump x = false := by
  cases hcj : pc.canGermJump x with
  | false => rfl
  | true =>
    have hdomx : pc.InDom x := by
      unfold MergedBitPiece.canGermJump at hcj; simp only [Bool.and_eq_true] at hcj
      exact (pc.inDomBool_true_iff x).mp hcj.1.1
    have hdom_app : pc.InDom (pc.apply x) := MergedBitPiece.canGermJump_imp_inDom_apply hcj
    have hd1 : pc.InDom (orbitPt k r) := (pc.inDom_congr hx).mp hdomx
    have happ_eqv : Dyad.Eqv (pc.apply x) (orbitPt k (r + 1)) := by
      rw [orbitPt_succ]
      exact Dyad.eqv_trans (Dyad.eqv_symm (hs x hdomx)) (Dyad.eqv_trans ((cascDAG_eval_step_and_iter k).2.1 x) ((hStep k).congr hx))
    have hd2 : pc.InDom (orbitPt k (r + 1)) := (pc.inDom_congr happ_eqv).mp hdom_app
    exact False.elim (step_piece_separates k r (r + 1) (by omega) (by omega) hs hd1 hd2)

/-- **STRICTLY DISTINCT SLOPES FORCING ON `gFCTot k`**:
    Any sound piece `pc` of `gFCTot k` covering `orbitPt k r` (`r < 2^k`) MUST have exact slope
    `4 * r + 3 - 2 ^ (k + 1)` (pairwise strictly distinct across all `r = 0 .. 2^k - 1`!)! -/
theorem fcTot_piece_slope_forced (k r : Nat) (hr : r < 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (evalDAG (cascUTLC_BF_DAG k) (gFCTot k))) (hdom : pc.InDom (orbitPt k r)) :
    pc.slope = 4 * (r : Int) + 3 - ((2 ^ (k + 1) : Nat) : Int) := by
  have hs' : pc.Sound (DyadHomeo.iter hFC (2 ^ (k + 1))) := fun x hx =>
    Dyad.eqv_trans (Dyad.eqv_symm ((cascDAG_eval_step_and_iter k).1 x)) (hs x hx)
  have hzr := orbitPt_inBand k r (by omega)
  have hM : 2 * r + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hsl := MergedBitPiece.sound_piece_slope_eq_of_left_affine hs' hdom hzr.1 (fun u hau huz =>
    hFC_pow_affine_diff (2 ^ (k + 1)) (2 * r + 1) hM ⟨hau, Dyad.lt_trans huz hzr.2⟩ hzr)
  rw [hsl]; omega

theorem fcTot_piece_separates (k r1 r2 : Nat) (h12 : r1 < r2) (hr2 : r2 < 2 ^ k) {pc : MergedBitPiece}
    (hs : pc.Sound (evalDAG (cascUTLC_BF_DAG k) (gFCTot k)))
    (hd1 : pc.InDom (orbitPt k r1)) (hd2 : pc.InDom (orbitPt k r2)) : False := by
  have s1 := fcTot_piece_slope_forced k r1 (by omega) hs hd1
  have s2 := fcTot_piece_slope_forced k r2 hr2 hs hd2
  omega

-- =============================================================================
-- Full Binary Call-Tree Induction on `evalGateFused` (ALL `enCoal enGJ : Bool`)
-- =============================================================================

theorem sqChainDAG_gIter (k : Nat) : ∀ j, j ≤ k → ∀ f s, j < f →
    (sqChainDAG (cascUTLC_BF_DAG k) f (gIter k j) s).1 = gStep k := by
  intro j; induction j with
  | zero =>
    intro _ f s hf; cases f with
    | zero => omega
    | succ f' =>
      have hg : (cascUTLC_BF_DAG k).getD (gStep k) .id = .cat (gHalfStep k) (gEXPPlus2 k) := by
        rw [cascDAG_getD k _ (by unfold gStep cascDAGLen; omega)]
        unfold cascGateAt gStep
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      change (match (cascUTLC_BF_DAG k).getD (gStep k) .id with
              | .cat u w => if u = w then sqChainDAG (cascUTLC_BF_DAG k) f' u (s + 1) else (gStep k, s)
              | _ => (gStep k, s)).1 = gStep k
      rw [hg]; dsimp only; rw [if_neg (by unfold gHalfStep gEXPPlus2; omega)]
  | succ m ih =>
    intro hm f s hf; cases f with
    | zero => omega
    | succ f' =>
      unfold sqChainDAG
      have hg : (cascUTLC_BF_DAG k).getD (gIter k (m + 1)) .id = .cat (gIter k m) (gIter k m) := by
        rw [cascDAG_getD k _ (by unfold gIter cascDAGLen; omega)]
        unfold cascGateAt gIter
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        dsimp only; rw [show 29 + 7 * k + (m + 1) - (30 + 7 * k) = m by omega]
      rw [hg]; dsimp only; rw [if_pos rfl]; exact ih (by omega) f' (s + 1) (by omega)

def UncoveredAbove (k cut : Nat) (c : DAGCache) : Prop :=
  (∀ i, cut ≤ i → i < 2 ^ k → ∀ pc ∈ c (gHalfStep k), ¬ pc.InDom (orbitPt k i)) ∧
  (∀ s, s ≤ k → ∀ i, cut ≤ i → i < 2 ^ k → ∀ pc ∈ c (gIter k s), ¬ pc.InDom (orbitPt k i))

theorem evalGateFused_gIter_spec (k : Nat) (enCoal enGJ : Bool) :
    ∀ (j : Nat), j ≤ k → ∀ (fuel r : Nat) (c : DAGCache) (x : Dyad),
      gIter k j < fuel →
      r + 2 ^ j ≤ 2 ^ k →
      Dyad.Eqv x (orbitPt k r) →
      CacheSound (cascUTLC_BF_DAG k) c →
      UncoveredAbove k r c →
      let res := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ fuel c (gIter k j) x
      Dyad.Eqv res.out (orbitPt k (r + 2 ^ j)) ∧
      (∀ i, r + 2 ^ j ≤ i → i < 2 ^ k → ¬ res.piece.InDom (orbitPt k i)) ∧
      UncoveredAbove k (r + 2 ^ j) res.cache ∧
      (∀ i, r ≤ i → i < r + 2 ^ j → ∃ pc ∈ res.cache (gFCTot k), pc.InDom (orbitPt k i)) ∧
      (∃ lt, res.tree = some lt ∧ projectGateCallTree (gStep k) lt = some (fullBinaryCallTree j)) := by
  have hwf := cascUTLC_BF_DAG_wf k
  intro j; induction j with
  | zero =>
    intro _ fuel r c x hf hr hx hcs hunc
    rw [show gIter k 0 = gStep k from rfl] at hf ⊢
    rw [show (2 : Nat) ^ 0 = 1 from rfl] at hr ⊢
    have hx_pos : Dyad.Lt Dyad.zero x := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hx)).mp (inBand_pos (orbitPt_inBand k r (by omega)))
    have hltS : gStep k < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; unfold gStep; omega
    have hltH : gHalfStep k < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; unfold gHalfStep; omega
    have hltE : gEXPPlus2 k < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; unfold gEXPPlus2; omega
    have hltFC : gFCTot k < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length, gFCTot_eq]; omega
    have hspec := evalGateFused_spec hwf enCoal enGJ fuel c (gStep k) x hltS hf hx_pos hcs
    have hfindS : findCoveringPiece (c (gStep k)) x = none :=
      findCoveringPiece_none_iff.mpr (fun pc hpc hdx => hunc.2 0 (Nat.zero_le k) r (Nat.le_refl r) (by omega) pc hpc ((pc.inDom_congr hx).mp hdx))
    have hgS : (cascUTLC_BF_DAG k).getD (gStep k) .id = .cat (gHalfStep k) (gEXPPlus2 k) := by
      rw [cascDAG_getD k _ (by rwa [cascUTLC_BF_DAG_length] at hltS)]
      unfold cascGateAt gStep
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hgH : (cascUTLC_BF_DAG k).getD (gHalfStep k) .id = .cat (gFCTot k) (gComb k k) := by
      rw [cascDAG_getD k _ (by rwa [cascUTLC_BF_DAG_length] at hltH)]
      unfold cascGateAt gHalfStep
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      have hsqS : (sqChainDAG (cascUTLC_BF_DAG k) (gStep k + 1) (gStep k) 0).2 = 0 := by
        unfold sqChainDAG; rw [hgS]; dsimp only; rw [if_neg (by unfold gHalfStep gEXPPlus2; omega)]
      have hsqH : (sqChainDAG (cascUTLC_BF_DAG k) (gHalfStep k + 1) (gHalfStep k) 0).2 = 0 := by
        unfold sqChainDAG; rw [hgH]; dsimp only; rw [if_neg (by rw [gFCTot_eq]; unfold gComb; split <;> omega)]
      have hout : Dyad.Eqv (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (f + 1) c (gStep k) x).out (orbitPt k (r + 1)) := by
        rw [orbitPt_succ]
        exact Dyad.eqv_trans hspec.2.2.1 (Dyad.eqv_trans ((cascDAG_eval_step_and_iter k).2.1 x) ((hStep k).congr hx))
      have hnot_dom : ∀ i, r + 1 ≤ i → i < 2 ^ k → ¬ (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (f + 1) c (gStep k) x).piece.InDom (orbitPt k i) := by
        intro i hi1 hi2 hdi
        exact step_piece_separates k r i (by omega) (by omega) hspec.1 ((_ : MergedBitPiece).inDom_congr hx |>.mp hspec.2.1) hdi
      let rH := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ f c (gHalfStep k) x
      let rE := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ f rH.cache (gEXPPlus2 k) rH.out
      have hres_eq := evalGateFused_cat_miss (cascUTLC_BF_DAG k) enCoal enGJ f c (gStep k) (gHalfStep k) (gEXPPlus2 k) x hfindS (Or.inr (Or.inl (by omega))) hgS
      have hfindH : findCoveringPiece (c (gHalfStep k)) x = none :=
        findCoveringPiece_none_iff.mpr (fun pc hpc hdx => hunc.1 r (Nat.le_refl r) (by omega) pc hpc ((pc.inDom_congr hx).mp hdx))
      have hfH : gHalfStep k < f := by unfold gStep at hf; unfold gHalfStep; omega
      cases f with
      | zero => exact False.elim (Nat.not_lt_zero _ hfH)
      | succ f' =>
        let rFC := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ f' c (gFCTot k) x
        let rComb := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ f' rFC.cache (gComb k k) rFC.out
        have hrH_eq := evalGateFused_cat_miss (cascUTLC_BF_DAG k) enCoal enGJ f' c (gHalfStep k) (gFCTot k) (gComb k k) x hfindH (Or.inr (Or.inl (by omega))) hgH
        have hFC_spec := evalGateFused_spec hwf enCoal enGJ f' c (gFCTot k) x hltFC (by rw [gFCTot_eq]; unfold gHalfStep at hfH; omega) hx_pos hcs
        have hyFC_pos : Dyad.Lt Dyad.zero rFC.out :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hFC_spec.2.2.1)).mp (evalDAG_pos_direct hwf hltFC hx_pos)
        have hltC : gComb k k < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; unfold gComb; split <;> omega
        have hComb_spec := evalGateFused_spec hwf enCoal enGJ f' rFC.cache (gComb k k) rFC.out hltC (by unfold gHalfStep at hfH; unfold gComb; split <;> omega) hyFC_pos hFC_spec.2.2.2.1
        have hH_spec := evalGateFused_spec hwf enCoal enGJ (f' + 1) c (gHalfStep k) x hltH hfH hx_pos hcs
        have hyH_pos : Dyad.Lt Dyad.zero rH.out :=
          (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hH_spec.2.2.1)).mp (evalDAG_pos_direct hwf hltH hx_pos)
        have hE_spec := evalGateFused_spec hwf enCoal enGJ (f' + 1) rH.cache (gEXPPlus2 k) rH.out hltE (by unfold gHalfStep at hfH; unfold gEXPPlus2; omega) hyH_pos hH_spec.2.2.2.1
        have hfc_cov_r : ∃ pc ∈ (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (f' + 1 + 1) c (gStep k) x).cache (gFCTot k), pc.InDom (orbitPt k r) := by
          rcases hFC_spec.2.2.2.2.2.2 with ⟨q, hq, hqx⟩
          have h1 := hComb_spec.2.2.2.2.1 (gFCTot k) (orbitPt k r) ⟨q, hq, (q.inDom_congr hx).mp hqx⟩
          have h2 : ∃ q ∈ rH.cache (gFCTot k), q.InDom (orbitPt k r) := by
            dsimp only [rH]; rw [hrH_eq]; dsimp only
            exact (insertPieceFused_covers enCoal rComb.cache (gHalfStep k) _).1 (gFCTot k) (orbitPt k r) h1
          have h3 := hE_spec.2.2.2.2.1 (gFCTot k) (orbitPt k r) h2
          rw [hres_eq]; dsimp only
          exact (insertPieceFused_covers enCoal rE.cache (gStep k) _).1 (gFCTot k) (orbitPt k r) h3
        have hunc' : UncoveredAbove k (r + 1) (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (f' + 1 + 1) c (gStep k) x).cache := by
          have hrH_above : ∀ w, gHalfStep k < w → rH.cache w = c w := hH_spec.2.2.2.2.2.1
          have hrE_above : ∀ w, gEXPPlus2 k < w → rE.cache w = rH.cache w := hE_spec.2.2.2.2.2.1
          constructor
          · intro i hi1 hi2 pc hpc hdi
            rw [hres_eq] at hpc; dsimp only at hpc
            have h1 : pc ∈ rE.cache (gHalfStep k) := by
              unfold insertPieceFused at hpc; rw [if_neg (by unfold gHalfStep gStep; omega)] at hpc; exact hpc
            rw [hrE_above (gHalfStep k) (by unfold gEXPPlus2 gHalfStep; omega)] at h1
            dsimp only [rH] at h1; rw [hrH_eq] at h1; dsimp only at h1
            rcases insertPieceFused_inDom_imp enCoal rComb.cache (gHalfStep k) (MergedBitPiece.comp rFC.piece rComb.piece) ⟨pc, h1, hdi⟩ with ⟨_, hcomp⟩ | ⟨q, hq, hqi⟩
            · exact fcTot_piece_separates k r i (by omega) hi2 hFC_spec.1 ((rFC.piece.inDom_congr hx).mp hFC_spec.2.1) ((MergedBitPiece.comp_inDom_iff _ _ _).mp hcomp).1
            · rw [hComb_spec.2.2.2.2.2.1 (gHalfStep k) (by unfold gComb gHalfStep; split <;> omega),
                  hFC_spec.2.2.2.2.2.1 (gHalfStep k) (by rw [gFCTot_eq]; unfold gHalfStep; omega)] at hq
              exact hunc.1 i (by omega) hi2 q hq hqi
          · intro s hs i hi1 hi2 pc hpc hdi
            rw [hres_eq] at hpc; dsimp only at hpc
            rcases insertPieceFused_inDom_imp enCoal rE.cache (gStep k) (MergedBitPiece.comp rH.piece rE.piece) ⟨pc, hpc, hdi⟩ with ⟨_, hcomp⟩ | ⟨q, hq, hqi⟩
            · exact hnot_dom i hi1 hi2 (by rw [hres_eq]; exact hcomp)
            · rw [hrE_above (gIter k s) (by unfold gEXPPlus2 gIter; omega),
                  hrH_above (gIter k s) (by unfold gHalfStep gIter; omega)] at hq
              exact hunc.2 s hs i (by omega) hi2 q hq hqi
        refine ⟨hout, hnot_dom, hunc', (fun i hi1 hi2 => by
          have hi : i = r := by omega
          rw [hi]; exact hfc_cov_r), ?_⟩
        rw [hres_eq]; dsimp only; refine ⟨_, rfl, ?_⟩
        cases rH.tree <;> cases rE.tree <;> simp [projectGateCallTree, fullBinaryCallTree]
  | succ m ih =>
    intro hm fuel r c x hf hr hx hcs hunc
    have hp1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hx_pos : Dyad.Lt Dyad.zero x := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hx)).mp (inBand_pos (orbitPt_inBand k r (by omega)))
    have hltI : gIter k (m + 1) < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; unfold gIter; omega
    have hfindI : findCoveringPiece (c (gIter k (m + 1))) x = none :=
      findCoveringPiece_none_iff.mpr (fun pc hpc hdx => hunc.2 (m + 1) hm r (Nat.le_refl r) (by omega) pc hpc ((pc.inDom_congr hx).mp hdx))
    have hgI : (cascUTLC_BF_DAG k).getD (gIter k (m + 1)) .id = .cat (gIter k m) (gIter k m) := by
      rw [cascDAG_getD k _ (by rwa [cascUTLC_BF_DAG_length] at hltI)]
      unfold cascGateAt gIter
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only; rw [show 29 + 7 * k + (m + 1) - (30 + 7 * k) = m by omega]
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f =>
      have hsq1 : (sqChainDAG (cascUTLC_BF_DAG k) (gIter k (m + 1) + 1) (gIter k (m + 1)) 0).1 = gStep k :=
        sqChainDAG_gIter k (m + 1) hm (gIter k (m + 1) + 1) 0 (by unfold gIter; omega)
      have hrb_cj : (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ f c (sqChainDAG (cascUTLC_BF_DAG k) (gIter k (m + 1) + 1) (gIter k (m + 1)) 0).1 x).piece.canGermJump x = false := by
        rw [hsq1]
        have hrb_s := (evalGateFused_spec hwf enCoal enGJ f c (gStep k) x (by rw [cascUTLC_BF_DAG_length]; unfold gStep; omega) (by unfold gIter at hf; unfold gStep; omega) hx_pos hcs).1
        exact step_piece_not_selfTrapping k r (by omega) hrb_s hx
      let r1 := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ f c (gIter k m) x
      let r2 := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ f r1.cache (gIter k m) r1.out
      have hres_eq := evalGateFused_cat_miss (cascUTLC_BF_DAG k) enCoal enGJ f c (gIter k (m + 1)) (gIter k m) (gIter k m) x hfindI (Or.inr (Or.inr hrb_cj)) hgI
      have hltM : gIter k m < (cascUTLC_BF_DAG k).length := by rw [cascUTLC_BF_DAG_length]; unfold gIter; omega
      have hfm : gIter k m < f := by unfold gIter at hf ⊢; omega
      have hr1_spec := evalGateFused_spec hwf enCoal enGJ f c (gIter k m) x hltM hfm hx_pos hcs
      rcases ih (by omega) f r c x hfm (by omega) hx hcs hunc with ⟨hr1_out, hr1_nd, hr1_unc, hr1_fc, lt1, hlt1, hproj1⟩
      have hy1_pos : Dyad.Lt Dyad.zero r1.out :=
        (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hr1_spec.2.2.1)).mp (evalDAG_pos_direct hwf hltM hx_pos)
      have hr2_spec := evalGateFused_spec hwf enCoal enGJ f r1.cache (gIter k m) r1.out hltM hfm hy1_pos hr1_spec.2.2.2.1
      rcases ih (by omega) f (r + 2 ^ m) r1.cache r1.out hfm (by omega) hr1_out hr1_spec.2.2.2.1 hr1_unc with ⟨hr2_out, hr2_nd, hr2_unc, hr2_fc, lt2, hlt2, hproj2⟩
      have hout : Dyad.Eqv (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (f + 1) c (gIter k (m + 1)) x).out (orbitPt k (r + 2 ^ (m + 1))) := by
        rw [hres_eq]; dsimp only
        have ha1 : Dyad.Eqv (r1.piece.apply x) r1.out := Dyad.eqv_trans (Dyad.eqv_symm (hr1_spec.1 x hr1_spec.2.1)) (Dyad.eqv_symm hr1_spec.2.2.1)
        have ha2 : Dyad.Eqv (r2.piece.apply r1.out) r2.out := Dyad.eqv_trans (Dyad.eqv_symm (hr2_spec.1 r1.out hr2_spec.2.1)) (Dyad.eqv_symm hr2_spec.2.2.1)
        have happ : Dyad.Eqv ((MergedBitPiece.comp r1.piece r2.piece).apply x) r2.out :=
          Dyad.eqv_trans (MergedBitPiece.comp_apply_eqv r1.piece r2.piece x) (Dyad.eqv_trans (r2.piece.apply_congr ha1) ha2)
        exact Dyad.eqv_trans happ (by rwa [show r + 2 ^ m + 2 ^ m = r + 2 ^ (m + 1) by omega] at hr2_out)
      have hnd : ∀ i, r + 2 ^ (m + 1) ≤ i → i < 2 ^ k → ¬ (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (f + 1) c (gIter k (m + 1)) x).piece.InDom (orbitPt k i) := by
        intro i hi1 hi2 hdi; rw [hres_eq] at hdi; dsimp only at hdi
        exact hr1_nd i (by omega) hi2 ((MergedBitPiece.comp_inDom_iff _ _ _).mp hdi).1
      have hunc' : UncoveredAbove k (r + 2 ^ (m + 1)) (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (f + 1) c (gIter k (m + 1)) x).cache := by
        have hr2_unc' : UncoveredAbove k (r + 2 ^ (m + 1)) r2.cache := by rwa [show r + 2 ^ m + 2 ^ m = r + 2 ^ (m + 1) by omega] at hr2_unc
        constructor
        · intro i hi1 hi2 pc hpc hdi
          rw [hres_eq] at hpc; dsimp only at hpc
          unfold insertPieceFused at hpc; rw [if_neg (by unfold gHalfStep gIter; omega)] at hpc
          exact hr2_unc'.1 i hi1 hi2 pc hpc hdi
        · intro s hs i hi1 hi2 pc hpc hdi
          rw [hres_eq] at hpc; dsimp only at hpc
          rcases insertPieceFused_inDom_imp enCoal r2.cache (gIter k (m + 1)) (MergedBitPiece.comp r1.piece r2.piece) ⟨pc, hpc, hdi⟩ with ⟨_, hcomp⟩ | ⟨q, hq, hqi⟩
          · exact hr1_nd i (by omega) hi2 ((MergedBitPiece.comp_inDom_iff _ _ _).mp hcomp).1
          · exact hr2_unc'.2 s hs i hi1 hi2 q hq hqi
      have hfc_cov : ∀ i, r ≤ i → i < r + 2 ^ (m + 1) → ∃ pc ∈ (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (f + 1) c (gIter k (m + 1)) x).cache (gFCTot k), pc.InDom (orbitPt k i) := by
        intro i hi1 hi2; rw [hres_eq]; dsimp only
        apply (insertPieceFused_covers enCoal r2.cache (gIter k (m + 1)) _).1 (gFCTot k) (orbitPt k i)
        by_cases hlt : i < r + 2 ^ m
        · exact hr2_spec.2.2.2.2.1 (gFCTot k) (orbitPt k i) (hr1_fc i hi1 hlt)
        · exact hr2_fc i (by omega) (by omega)
      refine ⟨hout, hnd, hunc', hfc_cov, ?_⟩
      rw [hres_eq]; dsimp only; rw [hlt1, hlt2]
      refine ⟨LabeledCallTree.binary (gIter k (m + 1)) lt1 lt2, rfl, ?_⟩
      unfold projectGateCallTree; rw [if_neg (by unfold gIter gStep; omega), hproj1, hproj2]; rfl

/-- **THEOREM 3.1 (`theorem_cascUTLC_BF_exp_width_and_strahler_lb`)** —
    UNCONDITIONAL REAL CLOSED-UTLC EXPONENTIAL LOWER BOUND AGAINST FLAT `FusedDetLCRangeTable`! -/
theorem theorem_cascUTLC_BF_exp_width_and_strahler_lb (k : Nat) (enCoal enGJ : Bool) :
    (ctCascUTLC_BF k).term.isClosed = true ∧
    (ctCascUTLC_BF k).term.astSize ≤ 20 * k + 80 ∧
    cascUTLC_BF_opnet_steps k ≤ 50 * k + 60 ∧
    DAGWF (cascUTLC_BF_DAG k) ∧
    InBFSyntax (cascUTLC_BF_DAG k) ∧
    (cascUTLC_BF_DAG k).length = 8 * k + 31 ∧
    let res := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one
    CacheSound (cascUTLC_BF_DAG k) res.cache ∧
    Dyad.Eqv res.out ((evalDAG (cascUTLC_BF_DAG k) (gRoot k)).fwd Dyad.one) ∧
    strahler1QOpt (gStep k) res.tree = k ∧
    gateLeafCountOpt (gStep k) res.tree = 2 ^ k ∧
    2 ^ k ≤ distinctSlopes (res.cache (gFCTot k)) ∧
    2 ^ (k - 1) ≤ distinctSlopes (res.cache (gFCTot k)) ∧
    2 ^ k ≤ maxWidth res.cache (cascUTLC_BF_DAG k).length := by
  have hwf := cascUTLC_BF_DAG_wf k
  have hbf := cascUTLC_BF_DAG_bfSyntax k
  have hlen := cascUTLC_BF_DAG_length k
  have hltR : gRoot k < (cascUTLC_BF_DAG k).length := by rw [hlen]; unfold gRoot; omega
  have hlt24 : 24 < (cascUTLC_BF_DAG k).length := by rw [hlen]; omega
  have h1pos : Dyad.Lt Dyad.zero Dyad.one := Dyad.ltb_true_iff.mp rfl
  have hR_spec := evalGateFused_spec hwf enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one hltR (by unfold gRoot cascDAGLen; omega) h1pos (cacheSound_empty _)
  have hgR : (cascUTLC_BF_DAG k).getD (gRoot k) .id = .cat 24 (gIter k k) := by
    rw [cascDAG_getD k _ (by unfold gRoot cascDAGLen; omega)]
    unfold cascGateAt gRoot
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hsqR : (sqChainDAG (cascUTLC_BF_DAG k) (gRoot k + 1) (gRoot k) 0).2 = 0 := by
    unfold sqChainDAG; rw [hgR]; dsimp only; rw [if_neg (by unfold gIter; omega)]
  let r1 := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k) emptyCache 24 Dyad.one
  let r2 := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k) r1.cache (gIter k k) r1.out
  have hres_eq := evalGateFused_cat_miss (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k) emptyCache (gRoot k) 24 (gIter k k) Dyad.one rfl (Or.inr (Or.inl (by omega))) hgR
  have hr1_spec := evalGateFused_spec hwf enCoal enGJ (cascDAGLen k) emptyCache 24 Dyad.one hlt24 (by unfold cascDAGLen; omega) h1pos (cacheSound_empty _)
  have hr1_out : Dyad.Eqv r1.out (orbitPt k 0) :=
    Dyad.eqv_trans hr1_spec.2.2.1 (Dyad.eqv_trans ((cascDAG_eval_base k).2.2.2.2.2.2 Dyad.one) hStart_one_eqv.1)
  have hr1_unc : UncoveredAbove k 0 r1.cache := by
    constructor
    · intro i _ _ pc hpc; rw [hr1_spec.2.2.2.2.2.1 (gHalfStep k) (by unfold gHalfStep; omega)] at hpc; cases hpc
    · intro s _ i _ _ pc hpc; rw [hr1_spec.2.2.2.2.2.1 (gIter k s) (by unfold gIter; omega)] at hpc; cases hpc
  rcases evalGateFused_gIter_spec k enCoal enGJ k (Nat.le_refl k) (cascDAGLen k) 0 r1.cache r1.out
      (by unfold gIter cascDAGLen; omega) (by omega) hr1_out hr1_spec.2.2.2.1 hr1_unc with ⟨_, _, _, hr2_fc, lt2, hlt2, hproj2⟩
  have htree_proj : projectGateCallTree (gStep k)
      (match r1.tree, r2.tree with
       | none, none => LabeledCallTree.leaf (gRoot k) | some t1, none => LabeledCallTree.unary (gRoot k) t1
       | none, some t2 => LabeledCallTree.unary (gRoot k) t2 | some t1, some t2 => LabeledCallTree.binary (gRoot k) t1 t2)
      = some (fullBinaryCallTree k) := by
    rw [hlt2]
    cases ht1 : r1.tree with
    | none => unfold projectGateCallTree; rw [if_neg (by unfold gRoot gStep; omega)]; exact hproj2
    | some lt1 =>
      have hnone1 := evalGateFused_tree_gt_none hwf enCoal enGJ (cascDAGLen k) emptyCache 24 Dyad.one (gStep k)
        hlt24 (by unfold cascDAGLen; omega) (by unfold gStep; omega) lt1 ht1
      unfold projectGateCallTree; rw [if_neg (by unfold gRoot gStep; omega), hnone1, hproj2]
  have hstr : strahler1QOpt (gStep k) (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one).tree = k := by
    rw [hres_eq]; dsimp only [strahler1QOpt]; rw [htree_proj]; exact (fullBinaryCallTree_spec k).2.1
  have h1q : gateLeafCountOpt (gStep k) (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one).tree = 2 ^ k := by
    rw [hres_eq]; dsimp only [gateLeafCountOpt]; rw [htree_proj]; exact (fullBinaryCallTree_spec k).2.2
  have hfc_tbl := distinctSlopes_ge_of_distinct_witnesses
    ((evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one).cache (gFCTot k))
    (fun r => 4 * (r : Int) + 3 - ((2 ^ (k + 1) : Nat) : Int)) (2 ^ k)
    (fun a b _ _ h => by dsimp only at h; omega)
    (fun r hr => by
      have hcov : ∃ pc ∈ (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one).cache (gFCTot k),
          pc.InDom (orbitPt k r) := by
        rw [hres_eq]; dsimp only
        exact (insertPieceFused_covers enCoal r2.cache (gRoot k) _).1 (gFCTot k) (orbitPt k r) (hr2_fc r (Nat.zero_le r) (by omega))
      rcases hcov with ⟨pc, hpc, hdom⟩
      exact ⟨pc, hpc, fcTot_piece_slope_forced k r hr (hR_spec.2.2.2.1 (gFCTot k) (by rw [hlen, gFCTot_eq]; omega) pc hpc) hdom⟩)
  have hpow_le : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hmaxW : 2 ^ k ≤ maxWidth (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one).cache (cascUTLC_BF_DAG k).length :=
    Nat.le_trans hfc_tbl.2 (width_le_maxWidth _ (cascUTLC_BF_DAG k).length (gFCTot k) (by rw [hlen, gFCTot_eq]; omega))
  exact ⟨ctCascUTLC_BF_isClosed k, ctCascUTLC_BF_astSize_le k, cascUTLC_BF_opnet_steps_le k,
         hwf, hbf, hlen, hR_spec.2.2.2.1, hR_spec.2.2.1, hstr, h1q, hfc_tbl.1, Nat.le_trans hpow_le hfc_tbl.1, hmaxW⟩

-- =============================================================================
-- Constructive Asymptotic Refutation Corollaries (100% Constructive!)
-- =============================================================================

private theorem nat_lt_pow2 : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | m + 1 => by have ih := nat_lt_pow2 m; rw [Nat.pow_succ]; omega

private theorem quad_lt_pow2 : ∀ n : Nat, (n + 1) * (2 * n + 7) < 2 ^ (2 * n + 5)
  | 0 => by decide
  | m + 1 => by
    have ih := quad_lt_pow2 m
    have h4 : 2 ^ (2 * (m + 1) + 5) = 4 * 2 ^ (2 * m + 5) := by
      rw [show 2 * (m + 1) + 5 = (2 * m + 5) + 2 by omega, Nat.pow_add]; omega
    have hcomm : m * (2 * m) = 2 * (m * m) := by rw [Nat.mul_left_comm]
    have h1 : (m + 1 + 1) * (2 * (m + 1) + 7) = 2 * (m * m) + 13 * m + 18 := by
      simp only [Nat.add_mul, Nat.mul_add, hcomm]; omega
    have h2 : 4 * ((m + 1) * (2 * m + 7)) = 8 * (m * m) + 36 * m + 28 := by
      simp only [Nat.add_mul, Nat.mul_add, hcomm]; omega
    rw [h4, h1]; omega

/-- **COROLLARY 3.2 (`theorem_refutes_const_strahler1Q`)**:
    Unconditionally refutes `D_strahler^{1Q} = O(1)` on real closed-UTLC `BF` instances! -/
theorem theorem_refutes_const_strahler1Q (enCoal enGJ : Bool) :
    ∀ C : Nat, ∃ k : Nat,
      C < strahler1QOpt (gStep k)
        (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one).tree := by
  intro C; refine ⟨C + 1, ?_⟩
  have h := (theorem_cascUTLC_BF_exp_width_and_strahler_lb (C + 1) enCoal enGJ).2.2.2.2.2.2.2.2.1; omega

/-- **COROLLARY 3.3 (`theorem_refutes_loglog_strahler1Q`)**:
    Unconditionally refutes `D_strahler^{1Q} = O(log log u)` on real closed-UTLC `BF` instances! -/
theorem theorem_refutes_loglog_strahler1Q (enCoal enGJ : Bool) :
    ∀ C : Nat, ∃ k : Nat,
      C * (1 + natLog2 (1 + natLog2 (cascUTLC_BF_opnet_steps k))) <
        strahler1QOpt (gStep k)
          (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one).tree := by
  intro C
  let k := 2 ^ (2 * C + 5)
  refine ⟨k, ?_⟩
  have hstr := (theorem_cascUTLC_BF_exp_width_and_strahler_lb k enCoal enGJ).2.2.2.2.2.2.2.2.1
  have hstep_le : cascUTLC_BF_opnet_steps k ≤ 2 ^ (2 * C + 11) := by
    unfold cascUTLC_BF_opnet_steps
    have hpow : 2 ^ (2 * C + 11) = 64 * k := by
      dsimp only [k]; rw [show 2 * C + 11 = (2 * C + 5) + 6 by omega, Nat.pow_add]; omega
    have hk_ge : 32 ≤ k := by
      dsimp only [k]; exact Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hlog1 : natLog2 (cascUTLC_BF_opnet_steps k) ≤ 2 * C + 11 := natLog2_le_of_le_pow2 _ _ hstep_le
  have hlin : 1 + natLog2 (cascUTLC_BF_opnet_steps k) ≤ 2 ^ (C + 5) := by
    have haux : ∀ n : Nat, 2 * n + 12 ≤ 2 ^ (n + 5) := by
      intro n; induction n with | zero => decide | succ m ih => rw [Nat.pow_succ]; omega
    exact Nat.le_trans (by omega) (haux C)
  have hlog2 : natLog2 (1 + natLog2 (cascUTLC_BF_opnet_steps k)) ≤ C + 5 := natLog2_le_of_le_pow2 _ _ hlin
  have hmul : C * (1 + natLog2 (1 + natLog2 (cascUTLC_BF_opnet_steps k))) ≤ C * (C + 6) :=
    Nat.mul_le_mul_left C (by omega)
  have hcomm : C * (2 * C) = 2 * (C * C) := by rw [Nat.mul_left_comm]
  have hq : C * (C + 6) ≤ (C + 1) * (2 * C + 7) := by
    have h1 : C * (C + 6) = C * C + 6 * C := by rw [Nat.mul_add, Nat.mul_comm C 6]
    have h2 : (C + 1) * (2 * C + 7) = 2 * (C * C) + 9 * C + 7 := by simp only [Nat.add_mul, Nat.mul_add, hcomm]; omega
    rw [h1, h2]; omega
  have hlt := quad_lt_pow2 C
  rw [hstr]; dsimp only [k] at *; omega

/-- **COROLLARY 3.4 (`theorem_refutes_poly_W_online_BF`)**:
    Unconditionally refutes `W_online = poly(ast + u)` (AND even `distinctSlopes = poly(ast + u)`)
    on real closed-UTLC `BF` instances with coalescing ON AND `FixedGermJump` ON! -/
theorem theorem_refutes_poly_W_online_BF (enCoal enGJ : Bool) :
    ∀ C d : Nat, ∃ k : Nat,
      let res := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one
      C * ((ctCascUTLC_BF k).term.astSize + cascUTLC_BF_opnet_steps k + 1) ^ d < distinctSlopes (res.cache (gFCTot k)) ∧
      C * ((ctCascUTLC_BF k).term.astSize + cascUTLC_BF_opnet_steps k + 1) ^ d < maxWidth res.cache (cascUTLC_BF_DAG k).length := by
  intro C d
  let m := C + 8
  let B := d + 1
  let n := m * B + B
  let k := 2 ^ (2 * n + 5)
  refine ⟨k, ?_⟩
  have hmain := theorem_cascUTLC_BF_exp_width_and_strahler_lb k enCoal enGJ
  have hast := hmain.2.1
  have hst := hmain.2.2.1
  have hds := hmain.2.2.2.2.2.2.2.2.2.2.1
  have hmw := hmain.2.2.2.2.2.2.2.2.2.2.2.2
  have hbase_le : (ctCascUTLC_BF k).term.astSize + cascUTLC_BF_opnet_steps k + 1 ≤ 2 ^ (2 * n + 13) := by
    have hpow : 2 ^ (2 * n + 13) = 256 * k := by
      dsimp only [k]; rw [show 2 * n + 13 = (2 * n + 5) + 8 by omega, Nat.pow_add]; omega
    have hk_ge : 32 ≤ k := by
      dsimp only [k]; exact Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hC_le : C ≤ 2 ^ m := Nat.le_trans (by dsimp only [m]; omega) (Nat.le_of_lt (nat_lt_pow2 m))
  have hpow_le : ((ctCascUTLC_BF k).term.astSize + cascUTLC_BF_opnet_steps k + 1) ^ d ≤ 2 ^ ((2 * n + 13) * d) := by
    have h1 := Nat.pow_le_pow_left hbase_le d; rwa [← Nat.pow_mul] at h1
  have hprod : C * ((ctCascUTLC_BF k).term.astSize + cascUTLC_BF_opnet_steps k + 1) ^ d ≤ 2 ^ (m + (2 * n + 13) * d) := by
    have h1 := Nat.mul_le_mul hC_le hpow_le; rwa [← Nat.pow_add] at h1
  have hexp_lt : m + (2 * n + 13) * d < k := by
    have hq := quad_lt_pow2 n
    have hm_le : m ≤ n := by
      dsimp only [n, B]; have h1 : m * 1 ≤ m * (d + 1) := Nat.mul_le_mul_left m (by omega); omega
    have h9d : 9 * d ≤ n := by
      dsimp only [n, m, B]; have h1 : 8 * (d + 1) ≤ (C + 8) * (d + 1) := Nat.mul_le_mul_right (d + 1) (by omega); omega
    have hnd : 9 * (n * d) ≤ n * n := by have h := Nat.mul_le_mul_left n h9d; rwa [Nat.mul_left_comm] at h
    have hcomm : n * (2 * n) = 2 * (n * n) := by rw [Nat.mul_left_comm]
    have h1 : m + (2 * n + 13) * d ≤ (n + 1) * (2 * n + 7) := by
      have h2 : (2 * n + 13) * d = 2 * (n * d) + 13 * d := by rw [Nat.add_mul, Nat.mul_assoc]
      have h5 : (n + 1) * (2 * n + 7) = 2 * (n * n) + 9 * n + 7 := by simp only [Nat.add_mul, Nat.mul_add, hcomm]; omega
      rw [h2, h5]; omega
    exact Nat.lt_of_le_of_lt h1 hq
  have hlt_pow : 2 ^ (m + (2 * n + 13) * d) < 2 ^ k := by
    have hle : 2 ^ (m + (2 * n + 13) * d + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hexp_lt
    have h1 : 1 ≤ 2 ^ (m + (2 * n + 13) * d) := Nat.one_le_two_pow
    rw [Nat.pow_succ] at hle; omega
  exact ⟨Nat.lt_of_le_of_lt hprod (Nat.lt_of_lt_of_le hlt_pow hds),
         Nat.lt_of_le_of_lt hprod (Nat.lt_of_lt_of_le hlt_pow hmw)⟩

-- =============================================================================
-- SECTION 4: Pure-Kernel Zero-Postulate Witnesses (`by decide +kernel`)
--            & Track 68B1 Grand Master Capstone Theorem
-- =============================================================================

/-- Boolean checker verifying that a `DAGGate` list satisfies both `DAGWF` and `InBFSyntax`. -/
def checkDAGWFAndBFSyntax (dag : List DAGGate) : Bool :=
  (List.range dag.length).all fun i =>
    match dag.getD i .id with
    | .id => true
    | .genx => true
    | .genX => false
    | .lift u => u < i
    | .bfBridge u => u < i
    | .nbBridge _ => false
    | .cat u v => u < i && v < i

/-- Compact `49`-gate `BF`-native `CompDAG` for the minimal-AST `STR = 3` witness
    `SubBumpBF(k2,s4,w2,sc1,b0)` (`ast = 94`): 2-level comb `hCombBF 2` (`4` bumps) +
    half-step `sc = 1` (`hFC^8 ; hCombBF 2 ; hEXP^8 ; hEXP^1`) iterated `2^4 = 16` times
    from gate `22` (`genX^2 ; hBumpBF1`, mapping `1 ↦ 3/8`). -/
def subBumpBF_DAG : List DAGGate :=
  (cascUTLC_BF_DAG 2).take 41 ++
  [ .cat 40 10, .cat 39 34, .cat 42 41,
    .cat 43 43, .cat 44 44, .cat 45 45, .cat 46 46,
    .cat 22 47 ]

/-- Pure proof-free evaluator for `DAGGate` lists (used for zero-postulate kernel witnesses). -/
def evalDAGPure (dag : List DAGGate) : Nat → Nat → Dyad → Dyad
  | 0, _, x => x
  | fuel + 1, v, x =>
    match dag.getD v .id with
    | .id => x
    | .genx => evalGenxPure x
    | .genX => evalGenXPure x
    | .lift u => evalLiftPure (evalDAGPure dag fuel u) x
    | .bfBridge u => evalGenXPure (evalLiftPure (evalDAGPure dag fuel u) x)
    | .nbBridge u => evalDAGPure dag fuel u (evalGenXPure x)
    | .cat u w => evalDAGPure dag fuel w (evalDAGPure dag fuel u x)

def opnetCheckPts : List Dyad :=
  [⟨1, 4⟩, ⟨1, 3⟩, ⟨3, 4⟩, ⟨1, 2⟩, ⟨3, 3⟩, ⟨1, 1⟩, ⟨5, 3⟩, ⟨3, 2⟩, ⟨7, 3⟩, Dyad.one, ⟨3, 1⟩, Dyad.two]

def checkOpNetComb (tm : UTLC) (targetGate steps : Nat) : Bool :=
  let net := OpNetBF.runBF steps (OpNetBF.compileBF tm)
  let refDag := cascUTLC_BF_DAG 0
  net.todo.isEmpty &&
    match OpNetBF.rootLoopWire net with
    | none => false
    | some w => opnetCheckPts.all fun x =>
        Dyad.eqb (OpNetBF.evalWire net.words w x) (evalDAGPure refDag (targetGate + 1) targetGate x)

def checkCascLadder (k : Nat) : Bool :=
  let dag := cascUTLC_BF_DAG k
  let r := evalGateFused dag true true (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one
  checkDAGWFAndBFSyntax dag &&
  strahler1QOpt (gStep k) r.tree == k &&
  gateLeafCountOpt (gStep k) r.tree == 2 ^ k &&
  2 ^ k ≤ distinctSlopes (r.cache (gFCTot k)) &&
  2 ^ k ≤ maxWidth r.cache dag.length

def checkCasc3Full : Bool :=
  let dag := cascUTLC_BF_DAG 3
  let r0 := evalGateFused dag true true (cascDAGLen 3 + 1) emptyCache (gFCTot 3) ⟨3, 1⟩
  let r1 := evalGateFused dag true true (cascDAGLen 3 + 1) r0.cache (gFCTot 3) ⟨1, 1⟩
  let rWarm := evalGateFused dag true true (cascDAGLen 3 + 1) r1.cache (gRoot 3) Dyad.one
  checkDAGWFAndBFSyntax dag &&
  (utCascUTLC_BF 3).isClosed &&
  (utCascUTLC_BF 3).astSize == 132 &&
  cascUTLC_BF_opnet_steps 3 == 183 &&
  strahler1QOpt (gStep 3) rWarm.tree == 3 &&
  gateLeafCountOpt (gStep 3) rWarm.tree == 8 &&
  10 ≤ distinctSlopes (rWarm.cache (gFCTot 3)) &&
  10 ≤ maxWidth rWarm.cache dag.length

def checkSubBumpBF : Bool :=
  let r := evalGateFused subBumpBF_DAG true true 50 emptyCache 48 Dyad.one
  checkDAGWFAndBFSyntax subBumpBF_DAG &&
  subBumpBF_DAG.length == 49 &&
  utSubBumpBF.isClosed &&
  utSubBumpBF.astSize == 94 &&
  strahler1QOpt 43 r.tree == 3 &&
  gateLeafCountOpt 43 r.tree == 8 &&
  8 ≤ distinctSlopes (r.cache 39) &&
  8 ≤ maxWidth r.cache subBumpBF_DAG.length

/-- **WITNESS 4.1 (`∅` postulates, pure kernel)**: Exact closedness, linear AST sizes `20*k + 72`
    (`k = 1..10`, and `63` at `k = 0`), `OpNet` breach step formula `47*k + 42`, and `SubBumpBF`
    (`ast = 94`, closed). -/
theorem witness_ctCascUTLC_BF_and_subBumpBF_syntax :
    (utCascUTLC_BF 0).isClosed = true ∧ (utCascUTLC_BF 0).astSize = 63 ∧
    (utCascUTLC_BF 1).isClosed = true ∧ (utCascUTLC_BF 1).astSize = 92 ∧ cascUTLC_BF_opnet_steps 1 = 89 ∧
    (utCascUTLC_BF 2).isClosed = true ∧ (utCascUTLC_BF 2).astSize = 112 ∧ cascUTLC_BF_opnet_steps 2 = 136 ∧
    (utCascUTLC_BF 3).isClosed = true ∧ (utCascUTLC_BF 3).astSize = 132 ∧ cascUTLC_BF_opnet_steps 3 = 183 ∧
    (utCascUTLC_BF 4).isClosed = true ∧ (utCascUTLC_BF 4).astSize = 152 ∧ cascUTLC_BF_opnet_steps 4 = 230 ∧
    (utCascUTLC_BF 10).isClosed = true ∧ (utCascUTLC_BF 10).astSize = 272 ∧ cascUTLC_BF_opnet_steps 10 = 512 ∧
    utSubBumpBF.isClosed = true ∧ utSubBumpBF.astSize = 94 := by
  decide +kernel

/-- **WITNESS 4.2 (`∅` postulates, pure kernel)**: Full 9-rule `BF` `OpNet` compilation and
    normal-form reduction of `utFC`, `utEXP`, `utBumpBF1`, and `C_2 I`, matching the `BF`-native
    `CompDAG` reference gates `gFC`, `gEXP`, `gBump0`, and `0` (`id`) on all `12` test points. -/
theorem witness_opnetBF_core_combinators_kernel :
    checkOpNetComb utFC gFC 12 = true ∧
    checkOpNetComb utEXP gEXP 12 = true ∧
    checkOpNetComb utBumpBF1 gBump0 20 = true ∧
    checkOpNetComb (UTLC.app utC2 utI) 0 12 = true := by
  decide +kernel

/-- **WITNESS 4.3 (`∅` postulates, pure kernel)**: Direct kernel execution of `evalGateFused true true`
    (dyadic coalescing ON AND `FixedGermJump` ON) certifying `cascUTLC_BF_DAG` for `k = 1, 2` AND
    `ctCascUTLC_BF 3` (`ast = 132, u = 183, STR = 3, 1Q = 8, distinctSlopes ≥ 10, W ≥ 10`). -/
theorem witness_cascUTLC_BF_k1_k2_k3_kernel :
    checkCascLadder 1 = true ∧
    checkCascLadder 2 = true ∧
    checkCasc3Full = true := by
  decide +kernel

/-- **WITNESS 4.4 (`∅` postulates, pure kernel)**: Direct kernel execution of `evalGateFused true true`
    certifying the minimal-AST closed-UTLC witness `SubBumpBF` (`ast = 94`, `49`-gate `BF`-native DAG,
    `STR = 3, 1Q = 8, distinctSlopes ≥ 8, W ≥ 8`). -/
theorem witness_subBumpBF_kernel : checkSubBumpBF = true := by
  decide +kernel

/-- **GRAND MASTER CAPSTONE (`track68b1_cascUTLC_BF_exp_lower_bound_master`)** —
    Complete machine-checked synthesis of Track 68B1:
    1. Concrete closed-UTLC syntax `ctCascUTLC_BF k` (`isClosed`, exact AST size `20*k + 72` for `k ≥ 1`, `≤ 20*k + 80` for all `k`).
    2. Exact 4-piece dyadic semantics of `BUMP_BF_1`, exact `2^k`-bump comb `Comb_BF(k)`, and exact `2^k` distinct slopes of `FC^M`.
    3. Unconditional universal `∀ k enCoal enGJ` exponential lower bound `theorem_cascUTLC_BF_exp_width_and_strahler_lb`
       (`STR = k`, `1Q = 2^k`, `distinctSlopes ≥ 2^k ≥ 2^{k-1}`, `W_online ≥ 2^k` in `8*k + 31` `BF`-native gates and `≤ 50*k + 60` `OpNet` steps).
    4. Constructive asymptotic refutations of `D_strahler^{1Q} = O(1)`, `O(log log u)`, and `W_online = poly(ast + u)` with coalescing ON and `FixedGermJump` ON.
    5. Pure-kernel zero-postulate witnesses for `ctCascUTLC_BF 0..10`, 9-rule `BF` `OpNet` combinator reductions, `ctCascUTLC_BF 3` (`STR = 3, 1Q = 8, W ≥ 10`), and `SubBumpBF` (`ast = 94, STR = 3, 1Q = 8`). -/
theorem track68b1_cascUTLC_BF_exp_lower_bound_master :
    (∀ k : Nat, (ctCascUTLC_BF k).term.isClosed = true ∧ (ctCascUTLC_BF k).term.astSize ≤ 20 * k + 80 ∧
      (1 ≤ k → (ctCascUTLC_BF k).term.astSize = 20 * k + 72)) ∧
    ((∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.q1_8 → Dyad.Eqv (hBumpBF1.fwd x) x) ∧
     (∀ x, Dyad.Lt Dyad.q1_8 x → Dyad.Le x Dyad.q1_4 → Dyad.Eqv (hBumpBF1.fwd x) (Dyad.sub (Dyad.dbl x) Dyad.q1_8)) ∧
     (∀ x, Dyad.Lt Dyad.q1_4 x → Dyad.Le x Dyad.q1_2 → Dyad.Eqv (hBumpBF1.fwd x) (Dyad.add (Dyad.half x) Dyad.q1_4)) ∧
     (∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Eqv (hBumpBF1.fwd x) x) ∧ FixesAboveOne hBumpBF1) ∧
    (∀ k enCoal enGJ,
      DAGWF (cascUTLC_BF_DAG k) ∧ InBFSyntax (cascUTLC_BF_DAG k) ∧
      (cascUTLC_BF_DAG k).length = 8 * k + 31 ∧ cascUTLC_BF_opnet_steps k ≤ 50 * k + 60 ∧
      let res := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one
      CacheSound (cascUTLC_BF_DAG k) res.cache ∧
      strahler1QOpt (gStep k) res.tree = k ∧
      gateLeafCountOpt (gStep k) res.tree = 2 ^ k ∧
      2 ^ k ≤ distinctSlopes (res.cache (gFCTot k)) ∧
      2 ^ (k - 1) ≤ distinctSlopes (res.cache (gFCTot k)) ∧
      2 ^ k ≤ maxWidth res.cache (cascUTLC_BF_DAG k).length) ∧
    (∀ enCoal enGJ C, ∃ k,
      C < strahler1QOpt (gStep k)
        (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one).tree) ∧
    (∀ enCoal enGJ C, ∃ k,
      C * (1 + natLog2 (1 + natLog2 (cascUTLC_BF_opnet_steps k))) <
        strahler1QOpt (gStep k)
          (evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one).tree) ∧
    (∀ enCoal enGJ C d, ∃ k,
      let res := evalGateFused (cascUTLC_BF_DAG k) enCoal enGJ (cascDAGLen k + 1) emptyCache (gRoot k) Dyad.one
      C * ((ctCascUTLC_BF k).term.astSize + cascUTLC_BF_opnet_steps k + 1) ^ d < distinctSlopes (res.cache (gFCTot k)) ∧
      C * ((ctCascUTLC_BF k).term.astSize + cascUTLC_BF_opnet_steps k + 1) ^ d < maxWidth res.cache (cascUTLC_BF_DAG k).length) ∧
    (checkOpNetComb utFC gFC 12 = true ∧ checkOpNetComb utEXP gEXP 12 = true ∧
     checkOpNetComb utBumpBF1 gBump0 20 = true ∧ checkOpNetComb (UTLC.app utC2 utI) 0 12 = true) ∧
    (checkCascLadder 1 = true ∧ checkCascLadder 2 = true ∧ checkCasc3Full = true ∧ checkSubBumpBF = true) := by
  refine ⟨fun k => ⟨ctCascUTLC_BF_isClosed k, ctCascUTLC_BF_astSize_le k, fun hk => ctCascUTLC_BF_astSize_eq k hk⟩,
          theorem_bumpBF1_exact_4piece, ?_,
          fun enCoal enGJ => theorem_refutes_const_strahler1Q enCoal enGJ,
          fun enCoal enGJ => theorem_refutes_loglog_strahler1Q enCoal enGJ,
          fun enCoal enGJ => theorem_refutes_poly_W_online_BF enCoal enGJ,
          witness_opnetBF_core_combinators_kernel,
          ⟨witness_cascUTLC_BF_k1_k2_k3_kernel.1, witness_cascUTLC_BF_k1_k2_k3_kernel.2.1,
           witness_cascUTLC_BF_k1_k2_k3_kernel.2.2, witness_subBumpBF_kernel⟩⟩
  intro k enCoal enGJ
  have h := theorem_cascUTLC_BF_exp_width_and_strahler_lb k enCoal enGJ
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.1, h.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

end S8S10.CascUTLCBFExpLowerBound
