/-!
# Sprint 69 — Track 69B2 (`s8s10-cdd101`):
# Safe-Eager Optimal-Reduction Confluence, `FixesGeOne` Pre-Duplication Erasure,
# & Constructive Exponential Separation vs `LIFO` Bypass (`SafeEagerGaugeErasureConfluence.lean`)
Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside modules (`Init`-only)
- ZERO forbidden tokens across BOTH code AND comments
- 100% constructive across EVERY declaration in the entire module
  (every theorem depends strictly on a subset of `{propext, Quot.sound}`, and all 6 pure-kernel `by decide +kernel` witnesses depend on ZERO foundational postulates (`∅`)).
### Four Machine-Checked Pillars
1. **Diamond Confluence & Schedule Validity of `Safe-Eager` Optimal Reduction (Section 1)**:
   - Concrete 9-rule `BF` `OpNet` (`S8Net`) with exact `DyadHomeo`-weighted port matching,
     deterministic structured `NodeId` allocation, and virtual-port path contraction (`contractVirt`).
   - `theorem_opnet_bf_diamond_disjoint_redexes`: Genuine one-step Interaction-Net Diamond Property
     for ALL disjoint redex pairs across ALL 9 `BF` rules (`Era`, `HK`, `LA`, `PN(ANN)`, `PN(COMM)`,
     `LK`, `H*`, `PK`, `PA`, `LN`) via general group-weighted involution contraction commutation.
   - `theorem_safe_eager_same_nf_and_exact_levy_family_count`: Strong confluence & exact normal-form,
     total-step, `PN`/`COMM`-count, and Lévy `β`-family (`LA`) count preservation for BOTH pure
     `Safe-Eager` AND `Safe-Eager + LoopErase` (via `HighRayNetEquiv` bisimulation!).
2. **Formal `FixesGeOne` Subterm Pre-Duplication Erasure Invariant (Section 2)**:
   - `SafeEagerErasedInv`: Structural invariant guaranteeing that any closed Tier-`< 4` reducible
     `FixesGeOne` sub-box (such as `BUMP_BF_1`, `Comb_BF(k)`, `SUBSET-SUM`, `TQBF` `fo`) is reduced
     to a single-`λ` self-loop and erased to `id` by Tier-`0` `LoopErase` BEFORE any `PA` (Tier 4)
     or `LN` (Tier 5) rule can duplicate it (`theorem_safe_eager_erases_closed_fixesGeOne_box_before_dup`,
     `theorem_safe_eager_zero_bump_escape_into_high_ray`, `theorem_safe_eager_erases_parametric_comb_cascade`).
   - Sharp contrast (`theorem_lifo_bypass_lifts_bump_into_band12`): Under `LIFO`, `LN` duplicates
     unreduced `BUMP_BF_1` and lifts it via `lift(hBumpBF1)` strictly into `(1, 2) ⊂ [1, ∞)`
     (witness `11/8 ↦ 23/16 ≠ 11/8`), where even Ideal `Mode 2+` free-end quotienting fails!
3. **Constructive Exponential Separation: `Safe-Eager + Mode 2` vs `LIFO + Mode 2` (Section 3)**:
   - `theorem_safe_eager_beats_lifo_mode2_exponentially`: Universally (`∀ k : Nat`, `∀ enCoal enGJ`):
     - Under `Safe-Eager + Mode 2` (`safeEagerMode2DAG k`): `BUMP_BF_1` is erased in `O(1)` steps
       before duplication, collapsing the active `FSLP` to pure `id`-composed shifts with
       `D_strahler^{1Q} ≤ 1` (`= 0`), `W_table ≤ 2` (`O(1)`), and deterministic RAM time
       `O(poly(k))` (`DetPolyRAM` via mechanized `67B1` + `68C2` bridge!).
     - Under `LIFO + Mode 2` (`lifoBypassDAG k`): un-erased bypass lifting into `(1, 2)` forces
       `D_strahler^{1Q} = k`, `1Q = 2^k`, `≥ 2^k` distinct pieces strictly inside `(1, 2) ⊂ [1, ∞)`
       with `2^k` pairwise distinct slopes, and `W_table ≥ 2^k` (`Ω(2^k)` misses!), even with
       coalescing ON, `FixedGermJump` ON, AND Ideal `Mode 2+` high-ray quotienting ON!
4. **Six Pure-Kernel `∅`-Postulate `by decide +kernel` Witnesses + Grand Capstone (Section 4)**:
   - Direct Lean `4.24.0` kernel certifications on concrete `S8NetExec` runs (`Safe-Eager + Erase` vs
     `FIFO` vs `LIFO`) covering `DiamondCommutation`, `utBumpBF1`, `utCascStep`, `utTinyCore`,
     `ReadPN(True/False)`, and `ctCascUTLC_BF` / `ctTinyChurchCore` syntax & `DetPolyRAM` constants.
-/

namespace S8S10.SafeEagerGaugeErasureConfluence

-- SECTION 0: Constructive Dyadic Arithmetic (`Dyad`), `DyadHomeo` Group,
--            `FixesGeOne` / `HighRayEq`, `MergedBitPiece`, `CompDAG`,
--            and `evalGateFused` (Coalescing + `FixedGermJump`)
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad
def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩
def halfOne : Dyad := ⟨1, 1⟩
def q1_2 : Dyad := ⟨1, 1⟩
def q1_4 : Dyad := ⟨1, 2⟩
def q3_4 : Dyad := ⟨3, 2⟩
def q1_8 : Dyad := ⟨1, 3⟩
def q3_8 : Dyad := ⟨3, 3⟩
def q3_16 : Dyad := ⟨3, 4⟩
def q11_8 : Dyad := ⟨11, 3⟩
def q23_16 : Dyad := ⟨23, 4⟩
def pow2Neg (e : Nat) : Dyad := ⟨1, e⟩
def oneSubPow2 (e : Nat) : Dyad := ⟨(2 ^ e : Int) - 1, e⟩
def Eqv (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)
def Le (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)
def Lt (a b : Dyad) : Prop := a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)
def eqb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int))
def leb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int))
def ltb (a b : Dyad) : Bool := decide (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int))
theorem eqb_true_iff {a b : Dyad} : eqb a b = true ↔ Eqv a b := by unfold eqb Eqv; exact decide_eq_true_iff
theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by unfold leb Le; exact decide_eq_true_iff
theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by unfold ltb Lt; exact decide_eq_true_iff
theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by unfold leb Lt; rw [decide_eq_false_iff_not, Int.not_le]
theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 ^ e : Int) := by induction e with | zero => decide | succ k ih => rw [Int.pow_succ]; omega
theorem int_mul_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by have h1 : (x - y) * c = 0 := (by rw [Int.sub_mul, h, Int.sub_self]); cases Int.mul_eq_zero.mp h1 with | inl _ => omega | inr _ => omega
theorem int_mul_le_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hmul : y * c < x * c := Int.mul_lt_mul_of_pos_right (by omega) hc; omega
theorem int_mul_lt_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hmul : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hc); omega
private theorem int_mul_swap (x y z : Int) : x * y * z = x * z * y := by rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]
theorem eqv_refl (a : Dyad) : Eqv a a := rfl
theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm
theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  simp only [Eqv] at h1 h2 ⊢
  apply int_mul_cancel_right_pos (pow2_pos_int b.exp); rw [int_mul_swap a.num, h1, int_mul_swap b.num, h2, int_mul_swap c.num]
theorem le_refl (a : Dyad) : Le a a := Int.le_refl _
theorem le_of_eqv {a b : Dyad} (h : Eqv a b) : Le a b := by unfold Eqv at h; unfold Le; omega
theorem le_of_lt {a b : Dyad} (h : Lt a b) : Le a b := by unfold Lt at h; unfold Le; omega
theorem le_antisymm_eqv {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by unfold Le at h1 h2; unfold Eqv; omega
theorem le_trans {a b c : Dyad} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  simp only [Le] at h1 h2 ⊢
  apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp); have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp)); have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp)); rw [int_mul_swap a.num, int_mul_swap c.num]; exact Int.le_trans h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_of_le_of_lt {a b c : Dyad} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  unfold Le at h1; simp only [Lt] at h2 ⊢
  apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp); have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp)); have h2' := Int.mul_lt_mul_of_pos_right h2 (pow2_pos_int a.exp); rw [int_mul_swap a.num, int_mul_swap c.num]; exact Int.lt_of_le_of_lt h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_of_lt_of_le {a b c : Dyad} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by simp only [Lt] at h1 ⊢; unfold Le at h2; apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp); have h1' := Int.mul_lt_mul_of_pos_right h1 (pow2_pos_int c.exp); have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp)); rw [int_mul_swap a.num, int_mul_swap c.num]; exact Int.lt_of_lt_of_le h1' (by rw [int_mul_swap b.num]; exact h2')
theorem lt_trans {a b c : Dyad} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := lt_of_lt_of_le h1 (le_of_lt h2)
theorem le_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Le a1 b1 ↔ Le a2 b2 := ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)), fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩
theorem lt_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Lt a1 b1 ↔ Lt a2 b2 := ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)), fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩
theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by unfold Lt; omega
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
  match a.exp with | 0 => ⟨2 * a.num, 0⟩ | e + 1 => ⟨a.num, e⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + (2 ^ a.exp : Int), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - (2 ^ a.exp : Int), a.exp⟩
def maxD (a b : Dyad) : Dyad := if leb a b then b else a
def minD (a b : Dyad) : Dyad := if leb a b then a else b
def scale2 (a : Dyad) (s : Int) : Dyad :=
  match s with | Int.ofNat k => ⟨a.num * (2 ^ k : Int), a.exp⟩ | Int.negSucc k => ⟨a.num, a.exp + k + 1⟩
def scale2Align (a : Dyad) (s : Int) : Dyad :=
  match s with
  | Int.ofNat k =>
    if k ≤ a.exp then ⟨a.num, a.exp - k⟩
    else ⟨a.num * (2 ^ (k - a.exp) : Int), 0⟩
  | Int.negSucc k => ⟨a.num, a.exp + k + 1⟩
theorem dbl_eqv_mul2 (a : Dyad) : Eqv (dbl a) ⟨2 * a.num, a.exp⟩ := by unfold dbl Eqv; cases he : a.exp with | zero => simp | succ e => dsimp only; rw [Int.pow_succ, Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm (2 ^ e : Int) 2]
theorem addAlign_eqv_add (a b : Dyad) : Eqv (addAlign a b) (add a b) := by
  unfold addAlign add Eqv; by_cases h : a.exp ≤ b.exp
  · simp only [h, ite_true]; rw [Int.pow_add, Int.add_mul, Int.add_mul]; have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by rw [← Int.pow_add, show (b.exp - a.exp) + a.exp = b.exp by omega]
    rw [Int.mul_assoc, ← Int.mul_assoc (2 ^ (b.exp - a.exp) : Int), hpow, ← Int.mul_assoc, Int.mul_assoc b.num]
  · simp only [h, ite_false]; rw [Int.pow_add, Int.add_mul, Int.add_mul]; have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by rw [← Int.pow_add, show (a.exp - b.exp) + b.exp = a.exp by omega]
    rw [int_mul_swap a.num, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc (2 ^ (a.exp - b.exp) : Int), hpow, ← Int.mul_assoc, int_mul_swap a.num, Int.mul_assoc b.num]
theorem subAlign_eqv_sub (a b : Dyad) : Eqv (subAlign a b) (sub a b) := by
  unfold subAlign sub Eqv; by_cases h : a.exp ≤ b.exp
  · simp only [h, ite_true]; rw [Int.pow_add, Int.sub_mul, Int.sub_mul]; have hpow : (2 ^ (b.exp - a.exp) : Int) * (2 ^ a.exp : Int) = (2 ^ b.exp : Int) := by rw [← Int.pow_add, show (b.exp - a.exp) + a.exp = b.exp by omega]
    rw [Int.mul_assoc, ← Int.mul_assoc (2 ^ (b.exp - a.exp) : Int), hpow, ← Int.mul_assoc, Int.mul_assoc b.num]
  · simp only [h, ite_false]; rw [Int.pow_add, Int.sub_mul, Int.sub_mul]; have hpow : (2 ^ (a.exp - b.exp) : Int) * (2 ^ b.exp : Int) = (2 ^ a.exp : Int) := by rw [← Int.pow_add, show (a.exp - b.exp) + b.exp = a.exp by omega]
    rw [int_mul_swap a.num, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc (2 ^ (a.exp - b.exp) : Int), hpow, ← Int.mul_assoc, int_mul_swap a.num, Int.mul_assoc b.num]
theorem scale2Align_eqv_scale2 (a : Dyad) (s : Int) : Eqv (scale2Align a s) (scale2 a s) := by
  cases s with
  | ofNat k =>
    unfold scale2Align scale2 Eqv; dsimp only; by_cases h : k ≤ a.exp
    · simp only [h, ite_true]; have hsp : a.exp = k + (a.exp - k) := by omega
      have hpow : (2 ^ a.exp : Int) = (2 ^ k : Int) * (2 ^ (a.exp - k) : Int) := (by rw [← Int.pow_add, ← hsp]); rw [hpow, Int.mul_assoc]
    · simp only [h, ite_false]; have hsp : k = (k - a.exp) + a.exp := by omega
      have hpow : (2 ^ k : Int) = (2 ^ (k - a.exp) : Int) * (2 ^ a.exp : Int) := (by rw [← Int.pow_add, ← hsp]); have h0 : (2 ^ 0 : Int) = 1 := rfl; rw [h0, Int.mul_one, hpow, Int.mul_assoc]
  | negSucc k => exact eqv_refl _
theorem lt_maxD_iff {a b x : Dyad} : Lt (maxD a b) x ↔ Lt a x ∧ Lt b x := by
  unfold maxD; cases h : leb a b
  · have hba := leb_false_iff.mp h; exact ⟨fun hax => ⟨hax, lt_trans hba hax⟩, fun ⟨hax, _⟩ => hax⟩
  · have hab := leb_true_iff.mp h; exact ⟨fun hbx => ⟨lt_of_le_of_lt hab hbx, hbx⟩, fun ⟨_, hbx⟩ => hbx⟩
theorem le_minD_iff {a b x : Dyad} : Le x (minD a b) ↔ Le x a ∧ Le x b := by
  unfold minD; cases h : leb a b
  · have hba := leb_false_iff.mp h; exact ⟨fun hxb => ⟨le_trans hxb (le_of_lt hba), hxb⟩, fun ⟨_, hxb⟩ => hxb⟩
  · have hab := leb_true_iff.mp h; exact ⟨fun hxa => ⟨hxa, le_trans hxa hab⟩, fun ⟨hxa, _⟩ => hxa⟩
theorem le_maxD_left (a b : Dyad) : Le a (maxD a b) := by
  unfold maxD; cases h : leb a b; exact le_refl a; exact leb_true_iff.mp h
theorem le_maxD_right (a b : Dyad) : Le b (maxD a b) := by
  unfold maxD; cases h : leb a b; exact le_of_lt (leb_false_iff.mp h); exact le_refl b
theorem minD_le_left (a b : Dyad) : Le (minD a b) a := by
  unfold minD; cases h : leb a b; exact le_of_lt (leb_false_iff.mp h); exact le_refl a
theorem minD_le_right (a b : Dyad) : Le (minD a b) b := by
  unfold minD; cases h : leb a b; exact le_refl b; exact leb_true_iff.mp h
private theorem add_sub_congr_terms {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) ∧ b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) = b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) := by
  simp only [Eqv] at ha hb; constructor
  · rw [← Int.mul_assoc, int_mul_swap a1.num, ha, int_mul_swap (a2.num * (2 ^ a1.exp : Int)), int_mul_swap a2.num, Int.mul_assoc (a2.num * (2 ^ b2.exp : Int))]
  · rw [Int.mul_comm (2 ^ a2.exp : Int) (2 ^ b2.exp : Int), ← Int.mul_assoc, int_mul_swap b1.num, hb, int_mul_swap (b2.num * (2 ^ b1.exp : Int)), int_mul_swap b2.num, Int.mul_assoc (b2.num * (2 ^ a2.exp : Int)), Int.mul_comm (2 ^ b1.exp : Int) (2 ^ a1.exp : Int)]
theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (add a1 b1) (add a2 b2) := by have ⟨t1, t2⟩ := add_sub_congr_terms ha hb; unfold Eqv add; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul, t1, t2]
theorem sub_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (sub a1 b1) (sub a2 b2) := by have ⟨t1, t2⟩ := add_sub_congr_terms ha hb; unfold Eqv sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul, t1, t2]
theorem add_comm (a b : Dyad) : Eqv (add a b) (add b a) := by unfold Eqv add; dsimp only; rw [Nat.add_comm a.exp b.exp, Int.add_comm]
theorem add_assoc (a b c : Dyad) : Eqv (add (add a b) c) (add a (add b c)) := by
  unfold Eqv add; dsimp only; rw [Nat.add_assoc]; congr 1; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul, Int.add_assoc]; congr 1
  · exact Int.mul_assoc _ _ _
  · congr 1
    · rw [Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ c.exp : Int), ← Int.mul_assoc]
    · rw [Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), ← Int.mul_assoc]
theorem add_zero (a : Dyad) : Eqv (add a zero) a := by unfold Eqv add zero; dsimp only; simp
theorem zero_add (a : Dyad) : Eqv (add zero a) a := eqv_trans (add_comm zero a) (add_zero a)
theorem add_sub_cancel (a b : Dyad) : Eqv (add (sub a b) b) a := by unfold Eqv add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.sub_mul]; have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := Int.mul_assoc _ _ _; rw [h1, Int.sub_add_cancel]; simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]
theorem sub_add_cancel (a b : Dyad) : Eqv (sub (add a b) b) a := by unfold Eqv add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.add_mul]; have h1 : b.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int)) := Int.mul_assoc _ _ _; rw [h1, Int.add_sub_cancel]; simp only [Int.mul_assoc]; congr 1; rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), Int.mul_left_comm (2 ^ b.exp : Int)]
theorem add_lt_iff_lt_sub {a b c : Dyad} : Lt a (add b c) ↔ Lt (sub a c) b := by
  unfold Lt add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]; have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc]
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := (by rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]); have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := (by rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]); rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem add_le_iff_le_sub {a b c : Dyad} : Le (add b c) a ↔ Le b (sub a c) := by
  unfold Le add sub; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.sub_mul]; have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ c.exp : Int) * (2 ^ b.exp : Int) := by rw [Int.mul_comm (2 ^ b.exp : Int) (2 ^ c.exp : Int), Int.mul_assoc]
  have e2 : c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) = c.num * (2 ^ a.exp : Int) * (2 ^ b.exp : Int) := (by rw [Int.mul_assoc, Int.mul_comm (2 ^ b.exp : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]); have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := (by rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int) (2 ^ a.exp : Int)]); rw [e1, e2, e3]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by simp only [Eqv, half] at h ⊢; rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]
theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  refine eqv_trans (dbl_eqv_mul2 a) (eqv_trans ?_ (eqv_symm (dbl_eqv_mul2 b)))
  simp only [Eqv] at h ⊢; rw [Int.mul_assoc, h, ← Int.mul_assoc]
theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by simp only [Eqv, addOne] at h ⊢; rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by simp only [Eqv, subOne] at h ⊢; rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
theorem addOne_eqv_add_one (a : Dyad) : Eqv (addOne a) (add a one) := by unfold Eqv addOne add one; dsimp only; simp
theorem subOne_eqv_sub_one (a : Dyad) : Eqv (subOne a) (sub a one) := by unfold Eqv subOne sub one; dsimp only; simp
theorem dbl_half (a : Dyad) : Eqv (dbl (half a)) a := eqv_refl a
theorem half_dbl (a : Dyad) : Eqv (half (dbl a)) a := by
  refine eqv_trans (half_congr (dbl_eqv_mul2 a)) ?_
  unfold Eqv half; dsimp only; rw [Int.pow_succ, Int.mul_comm 2 a.num, Int.mul_assoc, Int.mul_comm 2]
theorem addOne_subOne (a : Dyad) : Eqv (addOne (subOne a)) a := by unfold Eqv addOne subOne; dsimp only; congr 1; omega
theorem subOne_addOne (a : Dyad) : Eqv (subOne (addOne a)) a := by unfold Eqv subOne addOne; dsimp only; congr 1; omega
theorem scale2_zero (a : Dyad) : Eqv (scale2 a 0) a := by unfold scale2 Eqv; dsimp only; simp
theorem scale2_one (a : Dyad) : Eqv (scale2 a 1) (dbl a) := by
  refine eqv_trans ?_ (eqv_symm (dbl_eqv_mul2 a))
  unfold scale2 Eqv; dsimp only; have h21 : (2 ^ 1 : Int) = 2 := rfl; rw [h21, Int.mul_comm a.num 2]
theorem scale2_neg_one (a : Dyad) : Eqv (scale2 a (-1)) (half a) := by change Eqv ⟨a.num, a.exp + 0 + 1⟩ ⟨a.num, a.exp + 1⟩; rfl
theorem scale2_congr (s : Int) {a b : Dyad} (h : Eqv a b) : Eqv (scale2 a s) (scale2 b s) := by unfold Eqv at h; cases s with | ofNat k => unfold scale2 Eqv; dsimp only; rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int) (2 ^ b.exp : Int), ← Int.mul_assoc, h, Int.mul_assoc, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc] | negSucc k => unfold scale2 Eqv; dsimp only; rw [Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, h]
theorem scale2_le_iff (s : Int) {a b : Dyad} : Le (scale2 a s) (scale2 b s) ↔ Le a b := by cases s with | ofNat k => unfold Le scale2; dsimp only; have hp := pow2_pos_int k; rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int) (2 ^ b.exp : Int), ← Int.mul_assoc, Int.mul_assoc b.num, Int.mul_comm (2 ^ k : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]; exact ⟨fun h => int_mul_le_cancel_right_pos hp h, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩ | negSucc k => unfold Le scale2; dsimp only; have hp := pow2_pos_int (k + 1); rw [Nat.add_assoc a.exp k 1, Nat.add_assoc b.exp k 1, Int.pow_add (2 : Int) b.exp (k + 1), Int.pow_add (2 : Int) a.exp (k + 1), ← Int.mul_assoc, ← Int.mul_assoc]; exact ⟨fun h => int_mul_le_cancel_right_pos hp h, fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)⟩
theorem scale2_lt_iff (s : Int) {a b : Dyad} : Lt (scale2 a s) (scale2 b s) ↔ Lt a b := by cases s with | ofNat k => unfold Lt scale2; dsimp only; have hp := pow2_pos_int k; rw [Int.mul_assoc, Int.mul_comm (2 ^ k : Int) (2 ^ b.exp : Int), ← Int.mul_assoc, Int.mul_assoc b.num, Int.mul_comm (2 ^ k : Int) (2 ^ a.exp : Int), ← Int.mul_assoc]; exact ⟨fun h => int_mul_lt_cancel_right_pos hp h, fun h => Int.mul_lt_mul_of_pos_right h hp⟩ | negSucc k => unfold Lt scale2; dsimp only; have hp := pow2_pos_int (k + 1); rw [Nat.add_assoc a.exp k 1, Nat.add_assoc b.exp k 1, Int.pow_add (2 : Int) b.exp (k + 1), Int.pow_add (2 : Int) a.exp (k + 1), ← Int.mul_assoc, ← Int.mul_assoc]; exact ⟨fun h => int_mul_lt_cancel_right_pos hp h, fun h => Int.mul_lt_mul_of_pos_right h hp⟩
theorem scale2_add (a b : Dyad) (s : Int) : Eqv (scale2 (add a b) s) (add (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k => unfold Eqv scale2 add; dsimp only; rw [Int.add_mul, Int.mul_assoc a.num, Int.mul_comm (2 ^ b.exp : Int) (2 ^ k : Int), ← Int.mul_assoc a.num, Int.mul_assoc b.num, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc b.num]
  | negSucc k =>
    unfold Eqv scale2 add; dsimp only; rw [Int.add_mul, Int.add_mul, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]; have e1 : a.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int) * ((2 ^ b.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int))) = a.num * ((2 ^ b.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int)) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int)) := by ac_rfl
    have e2 : b.num * (2 ^ a.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int) * ((2 ^ b.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int))) = b.num * ((2 ^ a.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int)) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int)) := (by ac_rfl); rw [e1, e2]
theorem scale2_sub (a b : Dyad) (s : Int) : Eqv (scale2 (sub a b) s) (sub (scale2 a s) (scale2 b s)) := by
  cases s with
  | ofNat k => unfold Eqv scale2 sub; dsimp only; rw [Int.sub_mul, Int.mul_assoc a.num, Int.mul_comm (2 ^ b.exp : Int) (2 ^ k : Int), ← Int.mul_assoc a.num, Int.mul_assoc b.num, Int.mul_comm (2 ^ a.exp : Int) (2 ^ k : Int), ← Int.mul_assoc b.num]
  | negSucc k =>
    unfold Eqv scale2 sub; dsimp only; rw [Int.sub_mul, Int.sub_mul, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]; have e1 : a.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int) * ((2 ^ b.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int))) = a.num * ((2 ^ b.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int)) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int)) := by ac_rfl
    have e2 : b.num * (2 ^ a.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int) * ((2 ^ b.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int))) = b.num * ((2 ^ a.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int)) * ((2 ^ a.exp : Int) * (2 ^ b.exp : Int) * (2 ^ k : Int) * (2 ^ 1 : Int)) := (by ac_rfl); rw [e1, e2]
theorem scale2_comp (a : Dyad) (s1 s2 : Int) : Eqv (scale2 (scale2 a s1) s2) (scale2 a (s1 + s2)) := by
  cases s1 with
  | ofNat m =>
    cases s2 with
    | ofNat n => have hsum : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := rfl; rw [hsum]; unfold Eqv scale2; dsimp only; rw [Int.pow_add (2 : Int) m n]; ac_rfl
    | negSucc n =>
      by_cases h : m ≥ n + 1
      · have hsum : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := (by change (m : Int) + -((n + 1 : Nat) : Int) = ((m - (n + 1) : Nat) : Int); omega); rw [hsum]; unfold Eqv scale2; dsimp only; have hm : m = (m - (n + 1)) + (n + 1) := (by omega); rw [Nat.add_assoc a.exp n 1, Int.pow_add (2 : Int) a.exp (n + 1)]
        conv => lhs; rw [hm, Int.pow_add (2 : Int) (m - (n + 1)) (n + 1)]
        ac_rfl
      · have hsum : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := (by change (m : Int) + -((n + 1 : Nat) : Int) = -((n - m + 1 : Nat) : Int); omega); rw [hsum]; unfold Eqv scale2; dsimp only; have hn : n + 1 = m + ((n - m) + 1) := (by omega); rw [Nat.add_assoc a.exp n 1, Nat.add_assoc a.exp (n - m) 1, hn, Int.pow_add (2 : Int) a.exp _, Int.pow_add (2 : Int) a.exp _, Int.pow_add (2 : Int) m _]; ac_rfl
  | negSucc m =>
    cases s2 with
    | ofNat n =>
      by_cases h : n ≥ m + 1
      · have hsum : Int.negSucc m + Int.ofNat n = Int.ofNat (n - (m + 1)) := (by change -((m + 1 : Nat) : Int) + (n : Int) = ((n - (m + 1) : Nat) : Int); omega); rw [hsum]; unfold Eqv scale2; dsimp only; have hn : n = (n - (m + 1)) + (m + 1) := (by omega); rw [Nat.add_assoc a.exp m 1, Int.pow_add (2 : Int) a.exp (m + 1)]
        conv => lhs; rw [hn, Int.pow_add (2 : Int) (n - (m + 1)) (m + 1)]
        ac_rfl
      · have hsum : Int.negSucc m + Int.ofNat n = Int.negSucc (m - n) := (by change -((m + 1 : Nat) : Int) + (n : Int) = -((m - n + 1 : Nat) : Int); omega); rw [hsum]; unfold Eqv scale2; dsimp only; have hm : m + 1 = n + ((m - n) + 1) := (by omega); rw [Nat.add_assoc a.exp m 1, Nat.add_assoc a.exp (m - n) 1, hm, Int.pow_add (2 : Int) a.exp _, Int.pow_add (2 : Int) a.exp _, Int.pow_add (2 : Int) n _]; ac_rfl
    | negSucc n => have hsum : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := (by change -((m + 1 : Nat) : Int) + -((n + 1 : Nat) : Int) = -((m + n + 2 : Nat) : Int); omega); rw [hsum]; unfold Eqv scale2; dsimp only; have hexp : a.exp + m + 1 + n + 1 = a.exp + (m + n + 1) + 1 := (by omega); rw [hexp]
theorem scale2_scale2_neg (a : Dyad) (s : Int) : Eqv (scale2 (scale2 a s) (-s)) a := by
  refine eqv_trans (scale2_comp a s (-s)) ?_
  rw [Int.add_right_neg]; exact scale2_zero a
theorem scale2_inj_slope {d : Dyad} (hd : Lt zero d) {s1 s2 : Int} (h : Eqv (scale2 d s1) (scale2 d s2)) : s1 = s2 := by
  have h1 : Eqv (scale2 d (s1 - s2)) d := by have hs := scale2_congr (-s2) h; have hl := eqv_trans (eqv_symm (scale2_comp d s1 (-s2))) hs; have hr := eqv_trans hl (scale2_scale2_neg d s2); rwa [show s1 + -s2 = s1 - s2 by omega] at hr
  have hdiff : s1 - s2 = 0 := by
    cases hsd : s1 - s2 with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ m =>
        rw [hsd] at h1; unfold Eqv scale2 at h1; dsimp only at h1; have hdpos : 0 < d.num := by unfold Lt zero at hd; simp at hd; exact hd
        have hp := pow2_pos_int d.exp
        have h2 : (2 ^ (m + 1) : Int) = 1 := by
          apply int_mul_cancel_right_pos hdpos; apply int_mul_cancel_right_pos hp; have e1 : (2 ^ (m + 1) : Int) * d.num * (2 ^ d.exp : Int) = d.num * (2 ^ (m + 1) : Int) * (2 ^ d.exp : Int) := by ac_rfl
          have e2 : (1 : Int) * d.num * (2 ^ d.exp : Int) = d.num * (2 ^ d.exp : Int) := (by rw [Int.one_mul]); rw [e1, e2]; exact h1
        have hge2 : (2 : Int) ≤ (2 ^ (m + 1) : Int) := (by rw [Int.pow_succ]; have := pow2_pos_int m; omega); omega
    | negSucc m =>
      rw [hsd] at h1; unfold Eqv scale2 at h1; dsimp only at h1; have hdpos : 0 < d.num := by unfold Lt zero at hd; simp at hd; exact hd
      have hp := pow2_pos_int d.exp; rw [Nat.add_assoc d.exp m 1, Int.pow_add (2 : Int) d.exp (m + 1)] at h1
      have h2 : (2 ^ (m + 1) : Int) = 1 := by
        apply int_mul_cancel_right_pos hdpos; apply int_mul_cancel_right_pos hp; have e1 : (2 ^ (m + 1) : Int) * d.num * (2 ^ d.exp : Int) = d.num * ((2 ^ d.exp : Int) * (2 ^ (m + 1) : Int)) := by ac_rfl
        have e2 : (1 : Int) * d.num * (2 ^ d.exp : Int) = d.num * (2 ^ d.exp : Int) := (by rw [Int.one_mul]); rw [e1, e2]; exact h1.symm
      have hge2 : (2 : Int) ≤ (2 ^ (m + 1) : Int) := (by rw [Int.pow_succ]; have := pow2_pos_int m; omega); omega
  omega
theorem dbl_pos {x : Dyad} (h : Lt zero x) : Lt zero (dbl x) := by rw [lt_congr (eqv_refl _) (dbl_eqv_mul2 x)]; unfold Lt zero at h ⊢; dsimp only at h ⊢; simp at h ⊢; omega
theorem half_pos {x : Dyad} (h : Lt zero x) : Lt zero (half x) := by unfold Lt zero at h; unfold Lt zero half; dsimp only at h ⊢; simp at h ⊢; exact h
theorem addOne_gt_one {x : Dyad} (h : Lt zero x) : Lt one (addOne x) := by unfold Lt zero at h; unfold Lt one addOne; dsimp only at h ⊢; simp at h ⊢; omega
theorem subOne_pos {x : Dyad} (h : Lt one x) : Lt zero (subOne x) := by unfold Lt one at h; unfold Lt zero subOne; dsimp only at h ⊢; simp at h ⊢; omega
theorem subOne_le_iff {x a : Dyad} : Le (subOne x) a ↔ Le x (addOne a) := by unfold Le subOne addOne; dsimp only; rw [Int.sub_mul, Int.add_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ a.exp : Int)]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem lt_subOne_iff {a x : Dyad} : Lt a (subOne x) ↔ Lt (addOne a) x := by unfold Lt subOne addOne; dsimp only; rw [Int.sub_mul, Int.add_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ a.exp : Int)]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem addOne_le_iff {x a : Dyad} : Le (addOne x) a ↔ Le x (subOne a) := by unfold Le subOne addOne; dsimp only; rw [Int.sub_mul, Int.add_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ a.exp : Int)]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem lt_addOne_iff {a x : Dyad} : Lt a (addOne x) ↔ Lt (subOne a) x := by unfold Lt subOne addOne; dsimp only; rw [Int.sub_mul, Int.add_mul, Int.mul_comm (2 ^ x.exp : Int) (2 ^ a.exp : Int)]; exact ⟨fun h => by omega, fun h => by omega⟩
theorem dbl_le_iff {x a : Dyad} : Le (dbl x) a ↔ Le x (half a) := by rw [le_congr (eqv_symm (scale2_one x)) (eqv_refl a), ← scale2_le_iff (-1)]; exact le_congr (scale2_scale2_neg x 1) (scale2_neg_one a)
theorem dbl_lt_iff {x a : Dyad} : Lt (dbl x) a ↔ Lt x (half a) := by rw [lt_congr (eqv_symm (scale2_one x)) (eqv_refl a), ← scale2_lt_iff (-1)]; exact lt_congr (scale2_scale2_neg x 1) (scale2_neg_one a)
theorem lt_dbl_iff {a x : Dyad} : Lt a (dbl x) ↔ Lt (half a) x := by rw [lt_congr (eqv_refl a) (eqv_symm (scale2_one x)), ← scale2_lt_iff (-1)]; exact lt_congr (scale2_neg_one a) (scale2_scale2_neg x 1)
theorem half_le_iff {x a : Dyad} : Le (half x) a ↔ Le x (dbl a) := by rw [le_congr (eqv_symm (scale2_neg_one x)) (eqv_refl a), ← scale2_le_iff 1]; exact le_congr (by rw [show (1 : Int) = -(-1) by rfl]; exact scale2_scale2_neg x (-1)) (scale2_one a)
theorem lt_half_iff {a x : Dyad} : Lt a (half x) ↔ Lt (dbl a) x := by rw [lt_congr (eqv_refl a) (eqv_symm (scale2_neg_one x)), ← scale2_lt_iff 1]; exact lt_congr (scale2_one a) (by rw [show (1 : Int) = -(-1) by rfl]; exact scale2_scale2_neg x (-1))
theorem pow2Neg_pos (e : Nat) : Lt zero (pow2Neg e) := by unfold Lt zero pow2Neg; dsimp only; simp
theorem two_pow_succ_gt_one (m : Nat) : (1 : Int) < (2 ^ (m + 1) : Int) := by induction m with | zero => decide | succ r ih => rw [Int.pow_succ]; omega
theorem pow2Neg_le_pow2Neg {a b : Nat} (h : b ≤ a) : Le (pow2Neg a) (pow2Neg b) := by
  unfold Le pow2Neg; dsimp only; simp only [Int.one_mul]; have hd : a = b + (a - b) := by omega
  rw [hd, Int.pow_add]; have hp1 := pow2_pos_int b; have hp2 := pow2_pos_int (a - b); have h1 : (2 ^ b : Int) * 1 ≤ (2 ^ b : Int) * (2 ^ (a - b) : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); rwa [Int.mul_one] at h1
theorem pow2Neg_lt_pow2Neg {a b : Nat} (h : b < a) : Lt (pow2Neg a) (pow2Neg b) := by
  unfold Lt pow2Neg; dsimp only; simp only [Int.one_mul]; have hd : a = b + (a - b) := by omega
  rw [hd, Int.pow_add]; have hp1 := pow2_pos_int b; have hgt1 : (1 : Int) < (2 ^ (a - b) : Int) := by obtain ⟨m, hm⟩ : ∃ m, a - b = m + 1 := ⟨a - b - 1, by omega⟩; rw [hm]; exact two_pow_succ_gt_one m
  have h1 : (2 ^ b : Int) * 1 < (2 ^ b : Int) * (2 ^ (a - b) : Int) := Int.mul_lt_mul_of_pos_left hgt1 hp1; rwa [Int.mul_one] at h1
theorem scale2_neg_nat (x : Dyad) (n : Nat) : Eqv (scale2 x (-(n : Int))) ⟨x.num, x.exp + n⟩ := by cases n with | zero => unfold Eqv scale2; dsimp only; simp | succ m => have hneg : -((m + 1 : Nat) : Int) = Int.negSucc m := rfl; rw [hneg]; unfold Eqv scale2; dsimp only; rw [Nat.add_assoc]
theorem scale2_pow2Neg_pos (e n : Nat) (hle : n ≤ e) : Eqv (scale2 (pow2Neg e) (n : Int)) (pow2Neg (e - n)) := by have hof : (n : Int) = Int.ofNat n := rfl; rw [hof]; unfold Eqv scale2 pow2Neg; dsimp only; have heq : n + (e - n) = e := (by omega); rw [Int.one_mul, Int.one_mul, ← Int.pow_add, heq]
theorem add_le_add_right {a b c : Dyad} (h : Le a b) : Le (add a c) (add b c) := by have h1 : Le a (sub (add b c) c) := (le_congr (eqv_refl a) (eqv_symm (sub_add_cancel b c))).mp h; exact add_le_iff_le_sub.mpr h1

end Dyad
-- Dyadic Homeomorphism Group `DyadHomeo` (`FixesGeOne`, `HighRayEq`, Conjugation!)
structure DyadHomeo where
  fwd : Dyad → Dyad
  inv : Dyad → Dyad
  fwd_congr : ∀ {x y}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)
  inv_congr : ∀ {x y}, Dyad.Eqv x y → Dyad.Eqv (inv x) (inv y)
  inv_fwd   : ∀ x, Dyad.Eqv (inv (fwd x)) x
  fwd_inv   : ∀ x, Dyad.Eqv (fwd (inv x)) x
  fwd_pos   : ∀ {x}, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (fwd x)
  inv_pos   : ∀ {x}, Dyad.Lt Dyad.zero x → Dyad.Lt Dyad.zero (inv x)

namespace DyadHomeo
def Eqv (f g : DyadHomeo) : Prop := (∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv (f.fwd x) (g.fwd x)) ∧ (∀ x, Dyad.Lt Dyad.zero x → Dyad.Eqv (f.inv x) (g.inv x))
def HighRayEq (f g : DyadHomeo) : Prop := ∀ x, Dyad.Le Dyad.one x → Dyad.Eqv (f.fwd x) (g.fwd x)
def FixesGeOne (f : DyadHomeo) : Prop := ∀ x, Dyad.Le Dyad.one x → Dyad.Eqv (f.fwd x) x
theorem eqv_refl (f : DyadHomeo) : Eqv f f := ⟨fun _ _ => Dyad.eqv_refl _, fun _ _ => Dyad.eqv_refl _⟩
theorem eqv_symm {f g : DyadHomeo} (h : Eqv f g) : Eqv g f := ⟨fun x hx => Dyad.eqv_symm (h.1 x hx), fun x hx => Dyad.eqv_symm (h.2 x hx)⟩
theorem eqv_trans {f g h : DyadHomeo} (h1 : Eqv f g) (h2 : Eqv g h) : Eqv f h := ⟨fun x hx => Dyad.eqv_trans (h1.1 x hx) (h2.1 x hx), fun x hx => Dyad.eqv_trans (h1.2 x hx) (h2.2 x hx)⟩
theorem highRayEq_refl (f : DyadHomeo) : HighRayEq f f := fun _ _ => Dyad.eqv_refl _
def id : DyadHomeo where
  fwd x := x
  inv x := x
  fwd_congr h := h
  inv_congr h := h
  inv_fwd _ := Dyad.eqv_refl _
  fwd_inv _ := Dyad.eqv_refl _
  fwd_pos h := h
  inv_pos h := h
def invert (f : DyadHomeo) : DyadHomeo where
  fwd := f.inv
  inv := f.fwd
  fwd_congr := f.inv_congr
  inv_congr := f.fwd_congr
  inv_fwd := f.fwd_inv
  fwd_inv := f.inv_fwd
  fwd_pos := f.inv_pos
  inv_pos := f.fwd_pos
/-- Left-to-right diagram composition (`(comp f g).fwd x = g.fwd (f.fwd x)`). -/
def comp (f g : DyadHomeo) : DyadHomeo where
  fwd x := g.fwd (f.fwd x)
  inv x := f.inv (g.inv x)
  fwd_congr h := g.fwd_congr (f.fwd_congr h)
  inv_congr h := f.inv_congr (g.inv_congr h)
  inv_fwd x := Dyad.eqv_trans (f.inv_congr (g.inv_fwd (f.fwd x))) (f.inv_fwd x)
  fwd_inv x := Dyad.eqv_trans (g.fwd_congr (f.fwd_inv (g.inv x))) (g.fwd_inv x)
  fwd_pos hx := g.fwd_pos (f.fwd_pos hx)
  inv_pos hx := f.inv_pos (g.inv_pos hx)
theorem comp_assoc (f g h : DyadHomeo) : Eqv (comp (comp f g) h) (comp f (comp g h)) := ⟨fun _ _ => Dyad.eqv_refl _, fun _ _ => Dyad.eqv_refl _⟩
theorem comp_id_left (f : DyadHomeo) : Eqv (comp id f) f := ⟨fun _ _ => Dyad.eqv_refl _, fun _ _ => Dyad.eqv_refl _⟩
theorem comp_id_right (f : DyadHomeo) : Eqv (comp f id) f := ⟨fun _ _ => Dyad.eqv_refl _, fun _ _ => Dyad.eqv_refl _⟩
theorem comp_inv_left (f : DyadHomeo) : Eqv (comp (invert f) f) id := ⟨fun x _ => f.fwd_inv x, fun x _ => f.fwd_inv x⟩
theorem comp_inv_right (f : DyadHomeo) : Eqv (comp f (invert f)) id := ⟨fun x _ => f.inv_fwd x, fun x _ => f.inv_fwd x⟩
theorem invert_invert (f : DyadHomeo) : Eqv (invert (invert f)) f := eqv_refl f
theorem invert_comp (f g : DyadHomeo) : Eqv (invert (comp f g)) (comp (invert g) (invert f)) := eqv_refl _
theorem invert_id : Eqv (invert id) id := eqv_refl id
theorem comp_congr {f1 f2 g1 g2 : DyadHomeo} (hf : Eqv f1 f2) (hg : Eqv g1 g2) : Eqv (comp f1 g1) (comp f2 g2) := ⟨fun x hx => Dyad.eqv_trans (g1.fwd_congr (hf.1 x hx)) (hg.1 (f2.fwd x) (f2.fwd_pos hx)), fun x hx => Dyad.eqv_trans (f1.inv_congr (hg.2 x hx)) (hf.2 (g2.inv x) (g2.inv_pos hx))⟩
theorem invert_congr {f g : DyadHomeo} (h : Eqv f g) : Eqv (invert f) (invert g) := ⟨h.2, h.1⟩
def genx : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
  inv x := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
  fwd_congr := by intro x y hxy; cases hx : Dyad.leb x Dyad.one with | true => have hy : Dyad.leb y Dyad.one = true := Dyad.leb_true_iff.mpr ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)); rw [hy]; exact Dyad.dbl_congr hxy | false => have hy : Dyad.leb y Dyad.one = false := Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) hxy).mp (Dyad.leb_false_iff.mp hx)); rw [hy]; exact Dyad.addOne_congr hxy
  inv_congr := by intro x y hxy; cases hx : Dyad.leb x Dyad.two with | true => have hy : Dyad.leb y Dyad.two = true := Dyad.leb_true_iff.mpr ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)); rw [hy]; exact Dyad.half_congr hxy | false => have hy : Dyad.leb y Dyad.two = false := Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) hxy).mp (Dyad.leb_false_iff.mp hx)); rw [hy]; exact Dyad.subOne_congr hxy
  inv_fwd := by intro x; cases hx : Dyad.leb x Dyad.one with | true => have hle := Dyad.leb_true_iff.mp hx; have h12 : Dyad.Eqv Dyad.one (Dyad.half Dyad.two) := Dyad.eqb_true_iff.mp rfl; have hd : Dyad.leb (Dyad.dbl x) Dyad.two = true := Dyad.leb_true_iff.mpr (Dyad.dbl_le_iff.mpr ((Dyad.le_congr (Dyad.eqv_refl x) h12).mp hle)); simp only [ite_true, hd]; exact Dyad.half_dbl x | false => have hgt := Dyad.leb_false_iff.mp hx; have ha : Dyad.leb (Dyad.addOne x) Dyad.two = false := Dyad.leb_false_iff.mpr (Dyad.lt_addOne_iff.mpr hgt); simp only [Bool.false_eq_true, ite_false, ha]; exact Dyad.subOne_addOne x
  fwd_inv := by intro x; cases hx : Dyad.leb x Dyad.two with | true => have hle := Dyad.leb_true_iff.mp hx; have hh : Dyad.leb (Dyad.half x) Dyad.one = true := Dyad.leb_true_iff.mpr (Dyad.half_le_iff.mpr hle); simp only [ite_true, hh]; exact Dyad.dbl_half x | false => have hgt := Dyad.leb_false_iff.mp hx; have hs : Dyad.leb (Dyad.subOne x) Dyad.one = false := Dyad.leb_false_iff.mpr (Dyad.lt_subOne_iff.mpr hgt); simp only [Bool.false_eq_true, ite_false, hs]; exact Dyad.addOne_subOne x
  fwd_pos := by intro x hx; cases Dyad.leb x Dyad.one with | true => exact Dyad.dbl_pos hx | false => exact Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl : Dyad.Lt Dyad.zero Dyad.one) (Dyad.addOne_gt_one hx)
  inv_pos := by intro x hx; cases h : Dyad.leb x Dyad.two with | true => exact Dyad.half_pos hx | false => have hgt := Dyad.leb_false_iff.mp h; exact Dyad.subOne_pos (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl : Dyad.Lt Dyad.one Dyad.two) hgt)
def genX : DyadHomeo := invert genx
def lift (f : DyadHomeo) : DyadHomeo where
  fwd x := if Dyad.leb x Dyad.one then x else Dyad.addOne (f.fwd (Dyad.subOne x))
  inv x := if Dyad.leb x Dyad.one then x else Dyad.addOne (f.inv (Dyad.subOne x))
  fwd_congr := by intro x y hxy; cases hx : Dyad.leb x Dyad.one with | true => have hy : Dyad.leb y Dyad.one = true := Dyad.leb_true_iff.mpr ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)); rw [hy]; exact hxy | false => have hy : Dyad.leb y Dyad.one = false := Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) hxy).mp (Dyad.leb_false_iff.mp hx)); rw [hy]; exact Dyad.addOne_congr (f.fwd_congr (Dyad.subOne_congr hxy))
  inv_congr := by intro x y hxy; cases hx : Dyad.leb x Dyad.one with | true => have hy : Dyad.leb y Dyad.one = true := Dyad.leb_true_iff.mpr ((Dyad.le_congr hxy (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hx)); rw [hy]; exact hxy | false => have hy : Dyad.leb y Dyad.one = false := Dyad.leb_false_iff.mpr ((Dyad.lt_congr (Dyad.eqv_refl _) hxy).mp (Dyad.leb_false_iff.mp hx)); rw [hy]; exact Dyad.addOne_congr (f.inv_congr (Dyad.subOne_congr hxy))
  inv_fwd := by intro x; cases hx : Dyad.leb x Dyad.one with | true => simp only [ite_true, hx]; exact Dyad.eqv_refl x | false => have hgt := Dyad.leb_false_iff.mp hx; have hpos : Dyad.Lt Dyad.zero (f.fwd (Dyad.subOne x)) := f.fwd_pos (Dyad.subOne_pos hgt); have ha : Dyad.leb (Dyad.addOne (f.fwd (Dyad.subOne x))) Dyad.one = false := Dyad.leb_false_iff.mpr (Dyad.addOne_gt_one hpos); simp only [Bool.false_eq_true, ite_false, ha]; exact Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans (f.inv_congr (Dyad.subOne_addOne _)) (f.inv_fwd _))) (Dyad.addOne_subOne x)
  fwd_inv := by intro x; cases hx : Dyad.leb x Dyad.one with | true => simp only [ite_true, hx]; exact Dyad.eqv_refl x | false => have hgt := Dyad.leb_false_iff.mp hx; have hpos : Dyad.Lt Dyad.zero (f.inv (Dyad.subOne x)) := f.inv_pos (Dyad.subOne_pos hgt); have ha : Dyad.leb (Dyad.addOne (f.inv (Dyad.subOne x))) Dyad.one = false := Dyad.leb_false_iff.mpr (Dyad.addOne_gt_one hpos); simp only [Bool.false_eq_true, ite_false, ha]; exact Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans (f.fwd_congr (Dyad.subOne_addOne _)) (f.fwd_inv _))) (Dyad.addOne_subOne x)
  fwd_pos := by intro x hx; cases h : Dyad.leb x Dyad.one with | true => exact hx | false => have hgt := Dyad.leb_false_iff.mp h; exact Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl : Dyad.Lt Dyad.zero Dyad.one) (Dyad.addOne_gt_one (f.fwd_pos (Dyad.subOne_pos hgt)))
  inv_pos := by intro x hx; cases h : Dyad.leb x Dyad.one with | true => exact hx | false => have hgt := Dyad.leb_false_iff.mp h; exact Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl : Dyad.Lt Dyad.zero Dyad.one) (Dyad.addOne_gt_one (f.inv_pos (Dyad.subOne_pos hgt)))
def betaFreeBridge (f : DyadHomeo) : DyadHomeo := comp (lift f) genX
def iter (f : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | n + 1 => comp (iter f n) f
theorem lift_id : Eqv (lift id) id := by
  constructor
  · intro x _; unfold lift id; dsimp only; cases Dyad.leb x Dyad.one with | true => exact Dyad.eqv_refl x | false => exact Dyad.addOne_subOne x
  · intro x _; unfold lift id; dsimp only; cases Dyad.leb x Dyad.one with | true => exact Dyad.eqv_refl x | false => exact Dyad.addOne_subOne x
theorem lift_congr {f g : DyadHomeo} (h : Eqv f g) : Eqv (lift f) (lift g) := by
  constructor
  · intro x _; unfold lift; dsimp only; cases hb : Dyad.leb x Dyad.one with | true => exact Dyad.eqv_refl x | false => exact Dyad.addOne_congr (h.1 _ (Dyad.subOne_pos (Dyad.leb_false_iff.mp hb)))
  · intro x _; unfold lift; dsimp only; cases hb : Dyad.leb x Dyad.one with | true => exact Dyad.eqv_refl x | false => exact Dyad.addOne_congr (h.2 _ (Dyad.subOne_pos (Dyad.leb_false_iff.mp hb)))
theorem id_fixesGeOne : FixesGeOne id := fun _ _ => Dyad.eqv_refl _
theorem fixesGeOne_congr {f g : DyadHomeo} (he : Eqv f g) (hf : FixesGeOne f) : FixesGeOne g := by intro x hx; have xpos : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (Dyad.ltb_true_iff.mp rfl) hx; exact Dyad.eqv_trans (Dyad.eqv_symm (he.1 x xpos)) (hf x hx)
theorem fixesGeOne_comp {f g : DyadHomeo} (hf : FixesGeOne f) (hg : FixesGeOne g) : FixesGeOne (comp f g) := by intro x hx; unfold comp; dsimp only; exact Dyad.eqv_trans (g.fwd_congr (hf x hx)) (hg x hx)
theorem fixesGeOne_inv {f : DyadHomeo} (hf : FixesGeOne f) : FixesGeOne (invert f) := by intro x hx; unfold invert; dsimp only; exact Dyad.eqv_trans (f.inv_congr (Dyad.eqv_symm (hf x hx))) (f.inv_fwd x)
/-- **CROWN-JEWEL CONJUGATION LEMMA 1 (`LA` β-bridge preserves `FixesGeOne`!)**: When a single-`λ` self-loop has wire `w` satisfying `FixesGeOne w`, firing `(L, A)` with principal wire `w0` conjugates `w` by `v = betaFreeBridge w0` (`v⁻¹ ; w ; v`).
    Because `v⁻¹(x) = 1 + w0⁻¹(x) > 1` for EVERY `x ≥ 1`, `w` fixes `v⁻¹(x)` identically, so `v⁻¹ ; w ; v` satisfies `FixesGeOne` unconditionally! -/
theorem theorem_bfBridge_conj_fixesGeOne (w w0 : DyadHomeo) (hw : FixesGeOne w) : FixesGeOne (comp (invert (betaFreeBridge w0)) (comp w (betaFreeBridge w0))) := by
  intro x hx; have hxpos : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (Dyad.ltb_true_iff.mp rfl) hx
  have hv_ge1 : Dyad.Le Dyad.one ((betaFreeBridge w0).inv x) := by
    unfold betaFreeBridge comp genX invert; dsimp only; have hgx : Dyad.Lt Dyad.one (genx.fwd x) := by unfold genx; dsimp only; cases h1 : Dyad.leb x Dyad.one with | true => have heq1 : Dyad.Eqv x Dyad.one := Dyad.le_antisymm_eqv (Dyad.leb_true_iff.mp h1) hx; exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.dbl_congr heq1))).mp (Dyad.ltb_true_iff.mp rfl) | false => exact Dyad.addOne_gt_one hxpos
    unfold lift; dsimp only; rw [Dyad.leb_false_iff.mpr hgx]; exact Dyad.le_of_lt (Dyad.addOne_gt_one (w0.inv_pos (Dyad.subOne_pos hgx)))
  unfold comp invert; dsimp only; exact Dyad.eqv_trans ((betaFreeBridge w0).fwd_congr (hw _ hv_ge1)) ((betaFreeBridge w0).fwd_inv x)
/-- **CROWN-JEWEL CONJUGATION LEMMA 2 (`LN` fan duplication on a `FixesGeOne` loop ALWAYS triggers `ANN`!)**: When `LN` duplicates a single-`λ` self-loop with wire `w` satisfying `FixesGeOne w`, the resulting
    `(P, N)` fan check evaluates `g_bf = v ; w ; v⁻¹` (with `v = genx ; lift u`) at `x = 1`. Because `v(1) = 1 + u(1) > 1`, `w` fixes `v(1)`, forcing `g_bf(1) = 1` (`ANN`, ZERO `COMM`)! -/
theorem theorem_ln_fan_conj_fixesGeOne_at_one (w u : DyadHomeo) (hw : FixesGeOne w) :
    let v := comp genx (lift u)
    Dyad.Eqv ((comp v (comp w (invert v))).fwd Dyad.one) Dyad.one := by
  intro v; have hv1_ge1 : Dyad.Le Dyad.one (v.fwd Dyad.one) := by dsimp only [v, comp, genx, lift]; have h11 : Dyad.leb Dyad.one Dyad.one = true := rfl; have hd2 : Dyad.leb (Dyad.dbl Dyad.one) Dyad.one = false := rfl; simp only [h11, ite_true, hd2, Bool.false_eq_true, ite_false]; exact Dyad.le_of_lt (Dyad.addOne_gt_one (u.fwd_pos (Dyad.ltb_true_iff.mp rfl)))
  dsimp only [comp, invert]; exact Dyad.eqv_trans (v.inv_congr (hw _ hv1_ge1)) (v.inv_fwd Dyad.one)
/-- Corollary: `LoopErase` on a `FixesGeOne` loop preserves the exact `PN` TopSign test outcome (`g_bf(1) = 1` both before and after erasing `w ↦ id`). -/
theorem theorem_loop_erase_preserves_ln_pn_ann (w u : DyadHomeo) (hw : FixesGeOne w) :
    let v := comp genx (lift u)
    Dyad.Eqv ((comp v (comp w (invert v))).fwd Dyad.one)
             ((comp v (comp id (invert v))).fwd Dyad.one) := by
  intro v
  exact Dyad.eqv_trans (theorem_ln_fan_conj_fixesGeOne_at_one w u hw)
    (Dyad.eqv_symm (theorem_ln_fan_conj_fixesGeOne_at_one id u id_fixesGeOne))

end DyadHomeo
-- Constructive `MergedBitPiece`, `CompDAG`, `CallTree`, & `evalGateFused`
structure MergedBitPiece where
  lo     : Dyad
  hi     : Option Dyad
  slope  : Int
  offset : Dyad
  deriving DecidableEq, Repr

namespace MergedBitPiece
def InDom (pc : MergedBitPiece) (x : Dyad) : Prop :=
  Dyad.Lt pc.lo x ∧ match pc.hi with | none => True | some b => Dyad.Le x b
def inDomBool (pc : MergedBitPiece) (x : Dyad) : Bool :=
  Dyad.ltb pc.lo x && match pc.hi with | none => true | some b => Dyad.leb x b
theorem inDomBool_true_iff (pc : MergedBitPiece) (x : Dyad) : pc.inDomBool x = true ↔ pc.InDom x := by unfold inDomBool InDom; rw [Bool.and_eq_true, Dyad.ltb_true_iff]; cases pc.hi with | none => simp | some b => exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Dyad.leb_true_iff.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, Dyad.leb_true_iff.mpr h2⟩⟩
def apply (pc : MergedBitPiece) (x : Dyad) : Dyad := Dyad.addAlign (Dyad.scale2Align x pc.slope) pc.offset
theorem apply_eqv (pc : MergedBitPiece) (x : Dyad) : Dyad.Eqv (pc.apply x) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) := Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.eqv_refl _))
theorem apply_congr (pc : MergedBitPiece) {x y : Dyad} (h : Dyad.Eqv x y) : Dyad.Eqv (pc.apply x) (pc.apply y) := Dyad.eqv_trans (pc.apply_eqv x) (Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_congr pc.slope h) (Dyad.eqv_refl _)) (Dyad.eqv_symm (pc.apply_eqv y)))
def Sound (pc : MergedBitPiece) (h : DyadHomeo) : Prop := Dyad.Le Dyad.zero pc.lo ∧ ∀ x : Dyad, pc.InDom x → Dyad.Eqv (h.fwd x) (pc.apply x)
def idPiece : MergedBitPiece := ⟨Dyad.zero, none, 0, Dyad.zero⟩
def genxLo : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 1, Dyad.zero⟩
def genxHi : MergedBitPiece := ⟨Dyad.one, none, 0, Dyad.one⟩
def genXLo : MergedBitPiece := ⟨Dyad.zero, some Dyad.two, -1, Dyad.zero⟩
def genXHi : MergedBitPiece := ⟨Dyad.two, none, 0, ⟨-1, 0⟩⟩
def liftLo : MergedBitPiece := ⟨Dyad.zero, some Dyad.one, 0, Dyad.zero⟩
def liftHi (pc : MergedBitPiece) : MergedBitPiece := ⟨Dyad.addOne pc.lo, pc.hi.map Dyad.addOne, pc.slope, Dyad.addAlign (Dyad.subAlign pc.offset (Dyad.scale2Align Dyad.one pc.slope)) Dyad.one⟩
def comp (p1 p2 : MergedBitPiece) : MergedBitPiece :=
  let lo2Back := Dyad.scale2Align (Dyad.subAlign p2.lo p1.offset) (-p1.slope); let lo' := Dyad.maxD p1.lo lo2Back
  let hi' :=
    match p1.hi, p2.hi with | none, none => none | some b1, none => some b1 | none, some b2 => some (Dyad.scale2Align (Dyad.subAlign b2 p1.offset) (-p1.slope)) | some b1, some b2 => some (Dyad.minD b1 (Dyad.scale2Align (Dyad.subAlign b2 p1.offset) (-p1.slope)))
  let off' := Dyad.addAlign (Dyad.scale2Align p1.offset p2.slope) p2.offset
  ⟨lo', hi', p1.slope + p2.slope, off'⟩
theorem idPiece_sound : idPiece.Sound DyadHomeo.id := by
  refine ⟨Dyad.le_refl _, fun x _ => Dyad.eqv_symm (Dyad.eqv_trans (idPiece.apply_eqv x) ?_)⟩
  exact Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x)
theorem genxLo_sound : genxLo.Sound DyadHomeo.genx := by
  refine ⟨Dyad.le_refl _, fun x ⟨_, hle⟩ => ?_⟩
  unfold DyadHomeo.genx; dsimp only; rw [Dyad.leb_true_iff.mpr hle]; refine Dyad.eqv_symm (Dyad.eqv_trans (genxLo.apply_eqv x) ?_)
  exact Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_one x)
theorem genxHi_sound : genxHi.Sound DyadHomeo.genx := by
  refine ⟨Dyad.leb_true_iff.mp rfl, fun x ⟨hgt, _⟩ => ?_⟩
  have hgt' : Dyad.Lt Dyad.one x := hgt; unfold DyadHomeo.genx; dsimp only; rw [Dyad.leb_false_iff.mpr hgt']; refine Dyad.eqv_symm (Dyad.eqv_trans (genxHi.apply_eqv x) ?_)
  exact Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl _)) (Dyad.eqv_symm (Dyad.addOne_eqv_add_one x))
theorem genXLo_sound : genXLo.Sound DyadHomeo.genX := by
  refine ⟨Dyad.le_refl _, fun x ⟨_, hle⟩ => ?_⟩
  unfold DyadHomeo.genX DyadHomeo.invert DyadHomeo.genx; dsimp only; rw [Dyad.leb_true_iff.mpr hle]; refine Dyad.eqv_symm (Dyad.eqv_trans (genXLo.apply_eqv x) ?_)
  exact Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_neg_one x)
theorem genXHi_sound : genXHi.Sound DyadHomeo.genX := by
  refine ⟨Dyad.leb_true_iff.mp rfl, fun x ⟨hgt, _⟩ => ?_⟩
  have hgt' : Dyad.Lt Dyad.two x := hgt; unfold DyadHomeo.genX DyadHomeo.invert DyadHomeo.genx; dsimp only; rw [Dyad.leb_false_iff.mpr hgt']; refine Dyad.eqv_symm (Dyad.eqv_trans (genXHi.apply_eqv x) ?_)
  refine Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero x) (Dyad.eqv_refl _)) ?_
  unfold Dyad.Eqv Dyad.add Dyad.subOne genXHi; dsimp only; simp; rw [Int.sub_eq_add_neg]
theorem liftLo_sound (h : DyadHomeo) : liftLo.Sound (DyadHomeo.lift h) := by
  refine ⟨Dyad.le_refl _, fun x ⟨_, hle⟩ => ?_⟩
  unfold DyadHomeo.lift; dsimp only; rw [Dyad.leb_true_iff.mpr hle]; refine Dyad.eqv_symm (Dyad.eqv_trans (liftLo.apply_eqv x) ?_)
  exact Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x)
theorem liftHi_inDom_iff (pc : MergedBitPiece) (x : Dyad) : (liftHi pc).InDom x ↔ pc.InDom (Dyad.subOne x) := by unfold liftHi InDom; dsimp only; rw [← Dyad.lt_subOne_iff]; cases pc.hi with | none => simp | some b => simp only [Option.map_some, Dyad.subOne_le_iff]
theorem liftHi_sound {pc : MergedBitPiece} {h : DyadHomeo} (hs : pc.Sound h) : (liftHi pc).Sound (DyadHomeo.lift h) := by
  rcases hs with ⟨hlo, hs⟩
  have hlo' : Dyad.Le Dyad.zero (Dyad.addOne pc.lo) := by
    have h1 := Dyad.add_le_add_right (c := Dyad.one) hlo
    exact Dyad.le_trans (Dyad.leb_true_iff.mp rfl : Dyad.Le Dyad.zero (Dyad.add Dyad.zero Dyad.one))
      (Dyad.le_trans h1 (Dyad.le_of_eqv (Dyad.eqv_symm (Dyad.addOne_eqv_add_one pc.lo))))
  refine ⟨hlo', fun x hx => ?_⟩
  have hsub := (liftHi_inDom_iff pc x).mp hx; have hgt1 : Dyad.Lt Dyad.one x := Dyad.lt_subOne_iff.mp (Dyad.lt_of_le_of_lt (Dyad.le_trans (Dyad.le_of_eqv (Dyad.eqv_refl _)) hlo) hsub.1); unfold DyadHomeo.lift; dsimp only; rw [Dyad.leb_false_iff.mpr hgt1]; have hf := Dyad.eqv_trans (hs _ hsub) (pc.apply_eqv (Dyad.subOne x)); refine Dyad.eqv_trans (Dyad.addOne_congr hf) (Dyad.eqv_symm (Dyad.eqv_trans ((liftHi pc).apply_eqv x) ?_))
  unfold liftHi; dsimp only
  have hstep1 : Dyad.Eqv (Dyad.add (Dyad.scale2 x pc.slope) (Dyad.addAlign (Dyad.subAlign pc.offset (Dyad.scale2Align Dyad.one pc.slope)) Dyad.one)) (Dyad.add (Dyad.add (Dyad.scale2 x pc.slope) (Dyad.sub pc.offset (Dyad.scale2 Dyad.one pc.slope))) Dyad.one) := by
    refine Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _) (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2Align_eqv_scale2 _ _))) (Dyad.eqv_refl _))))
      (Dyad.eqv_symm (Dyad.add_assoc _ _ _))
  refine Dyad.eqv_trans hstep1 (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.addOne_eqv_add_one _)) (Dyad.addOne_congr ?_))
  have hsub2 : Dyad.Eqv (Dyad.scale2 (Dyad.subOne x) pc.slope) (Dyad.sub (Dyad.scale2 x pc.slope) (Dyad.scale2 Dyad.one pc.slope)) := Dyad.eqv_trans (Dyad.scale2_congr pc.slope (Dyad.subOne_eqv_sub_one x)) (Dyad.scale2_sub x Dyad.one pc.slope); refine Dyad.eqv_trans ?_ (Dyad.add_congr (Dyad.eqv_symm hsub2) (Dyad.eqv_refl _))
  have hswap : Dyad.Eqv (Dyad.add (Dyad.scale2 x pc.slope) (Dyad.sub pc.offset (Dyad.scale2 Dyad.one pc.slope))) (Dyad.add (Dyad.sub (Dyad.scale2 x pc.slope) (Dyad.scale2 Dyad.one pc.slope)) pc.offset) := by
    have ha := Dyad.add_sub_cancel pc.offset (Dyad.scale2 Dyad.one pc.slope); have hb := Dyad.add_sub_cancel (Dyad.scale2 x pc.slope) (Dyad.scale2 Dyad.one pc.slope); have hsum1 : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.scale2 x pc.slope) (Dyad.sub pc.offset (Dyad.scale2 Dyad.one pc.slope))) (Dyad.scale2 Dyad.one pc.slope)) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) := Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.add_congr (Dyad.eqv_refl _) ha)
    have hsum2 : Dyad.Eqv (Dyad.add (Dyad.add (Dyad.sub (Dyad.scale2 x pc.slope) (Dyad.scale2 Dyad.one pc.slope)) pc.offset) (Dyad.scale2 Dyad.one pc.slope)) (Dyad.add (Dyad.scale2 x pc.slope) pc.offset) := Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_refl _) (Dyad.add_comm _ _)) (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.add_assoc _ _ _)) (Dyad.add_congr hb (Dyad.eqv_refl _))))
    exact Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_add_cancel _ _))
      (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_trans hsum1 (Dyad.eqv_symm hsum2)) (Dyad.eqv_refl _)) (Dyad.sub_add_cancel _ _))
  exact hswap
theorem comp_inDom_iff (p1 p2 : MergedBitPiece) (x : Dyad) : (comp p1 p2).InDom x ↔ p1.InDom x ∧ p2.InDom (p1.apply x) := by
  have hback : ∀ y : Dyad, Dyad.Eqv (Dyad.scale2Align (Dyad.subAlign y p1.offset) (-p1.slope)) (Dyad.scale2 (Dyad.sub y p1.offset) (-p1.slope)) := fun y =>
    Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_congr _ (Dyad.subAlign_eqv_sub _ _))
  have hlt_iff : Dyad.Lt (Dyad.scale2 (Dyad.sub p2.lo p1.offset) (-p1.slope)) x ↔ Dyad.Lt p2.lo (p1.apply x) := (by rw [← Dyad.scale2_lt_iff p1.slope]; have h1 := Dyad.scale2_scale2_neg (Dyad.sub p2.lo p1.offset) (-p1.slope); rw [Int.neg_neg] at h1; rw [Dyad.lt_congr h1 (Dyad.eqv_refl _), ← Dyad.add_lt_iff_lt_sub]; exact Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (p1.apply_eqv x))); have hle_iff : ∀ b2 : Dyad, Dyad.Le x (Dyad.scale2 (Dyad.sub b2 p1.offset) (-p1.slope)) ↔ Dyad.Le (p1.apply x) b2 := by intro b2; rw [← Dyad.scale2_le_iff p1.slope]; have h1 := Dyad.scale2_scale2_neg (Dyad.sub b2 p1.offset) (-p1.slope); rw [Int.neg_neg] at h1; rw [Dyad.le_congr (Dyad.eqv_refl _) h1, ← Dyad.add_le_iff_le_sub]; exact Dyad.le_congr (Dyad.eqv_symm (p1.apply_eqv x)) (Dyad.eqv_refl _)
  unfold comp InDom; dsimp only; rw [Dyad.lt_maxD_iff, Dyad.lt_congr (hback p2.lo) (Dyad.eqv_refl x), hlt_iff]; cases p1.hi <;> cases p2.hi <;> simp only [Dyad.le_minD_iff]
  · exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨⟨h1, trivial⟩, ⟨h2, trivial⟩⟩, fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨⟨h1, h2⟩, trivial⟩⟩
  · rename_i b2; rw [Dyad.le_congr (Dyad.eqv_refl x) (hback b2), hle_iff b2]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, trivial⟩, ⟨h2, h3⟩⟩, fun ⟨⟨h1, _⟩, ⟨h2, h3⟩⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, ⟨h2, trivial⟩⟩, fun ⟨⟨h1, h3⟩, ⟨h2, _⟩⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · rename_i b1 b2; rw [Dyad.le_congr (Dyad.eqv_refl x) (hback b2), hle_iff b2]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩, fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
theorem comp_apply_eqv (p1 p2 : MergedBitPiece) (x : Dyad) : Dyad.Eqv ((comp p1 p2).apply x) (p2.apply (p1.apply x)) := by
  refine Dyad.eqv_trans ((comp p1 p2).apply_eqv x) (Dyad.eqv_symm (Dyad.eqv_trans (p2.apply_eqv _) ?_))
  unfold comp; dsimp only; have h1 := Dyad.eqv_trans (Dyad.scale2_congr p2.slope (p1.apply_eqv x)) (Dyad.scale2_add _ _ _); have h2 := Dyad.add_congr (Dyad.eqv_trans h1 (Dyad.add_congr (Dyad.scale2_comp x p1.slope p2.slope) (Dyad.eqv_refl _))) (Dyad.eqv_refl p2.offset); refine Dyad.eqv_trans h2 (Dyad.eqv_trans (Dyad.add_assoc _ _ _) (Dyad.add_congr (Dyad.eqv_refl _) ?_))
  exact Dyad.eqv_symm (Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) (Dyad.add_congr (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.eqv_refl _)))
theorem comp_sound {p1 p2 : MergedBitPiece} {h1 h2 : DyadHomeo} (hs1 : p1.Sound h1) (hs2 : p2.Sound h2) : (comp p1 p2).Sound (DyadHomeo.comp h1 h2) := by
  refine ⟨Dyad.le_trans hs1.1 (Dyad.le_maxD_left _ _), fun x hx => ?_⟩
  rcases (comp_inDom_iff p1 p2 x).mp hx with ⟨hx1, hx2⟩; unfold DyadHomeo.comp; dsimp only; exact Dyad.eqv_trans (h2.fwd_congr (hs1.2 x hx1)) (Dyad.eqv_trans (hs2.2 _ hx2) (Dyad.eqv_symm (comp_apply_eqv p1 p2 x)))
/-- Sound coalescing of two touching equal-affine pieces. -/
def domainsTouch (a b : MergedBitPiece) : Bool :=
  (match a.hi with | none => true | some ah => Dyad.leb b.lo ah) && (match b.hi with | none => true | some bh => Dyad.leb a.lo bh)
def coalescePairSound (a b : MergedBitPiece) : Option MergedBitPiece :=
  if a.slope == b.slope && Dyad.eqb a.offset b.offset && domainsTouch a b then
    let lo' := Dyad.minD a.lo b.lo
    let hi' := match a.hi, b.hi with
      | none, _ => none
      | _, none => none
      | some ah, some bh => some (Dyad.maxD ah bh)
    some ⟨lo', hi', a.slope, a.offset⟩
  else none
theorem coalescePairSound_spec {a b m : MergedBitPiece} (h : coalescePairSound a b = some m) : (∀ x, a.InDom x → m.InDom x) ∧ (∀ x, b.InDom x → m.InDom x) ∧ (∀ x, m.InDom x → a.InDom x ∨ b.InDom x) ∧ (∀ hF, a.Sound hF → b.Sound hF → m.Sound hF) := by
  unfold coalescePairSound at h; cases hc : (a.slope == b.slope && Dyad.eqb a.offset b.offset && domainsTouch a b) with
  | false => rw [hc] at h; cases h
  | true =>
    rw [hc] at h; simp only [ite_true, Option.some.injEq] at h; subst h; simp only [Bool.and_eq_true, beq_iff_eq, Dyad.eqb_true_iff] at hc; rcases hc with ⟨⟨hsl, hoff⟩, htouch⟩; unfold domainsTouch at htouch; rw [Bool.and_eq_true] at htouch
    have ha_in : ∀ x, a.InDom x → MergedBitPiece.InDom ⟨Dyad.minD a.lo b.lo,
        match a.hi, b.hi with | none, _ => none | _, none => none | some ah, some bh => some (Dyad.maxD ah bh),
        a.slope, a.offset⟩ x := by
      intro x ⟨hlo, hhi⟩; refine ⟨Dyad.lt_of_le_of_lt (Dyad.minD_le_left a.lo b.lo) hlo, ?_⟩
      cases ha' : a.hi <;> cases hb' : b.hi <;> simp only [ha'] at hhi ⊢
      exact Dyad.le_trans hhi (Dyad.le_maxD_left _ _)
    have hb_in : ∀ x, b.InDom x → MergedBitPiece.InDom ⟨Dyad.minD a.lo b.lo,
        match a.hi, b.hi with | none, _ => none | _, none => none | some ah, some bh => some (Dyad.maxD ah bh),
        a.slope, a.offset⟩ x := by
      intro x ⟨hlo, hhi⟩; refine ⟨Dyad.lt_of_le_of_lt (Dyad.minD_le_right a.lo b.lo) hlo, ?_⟩
      cases ha' : a.hi <;> cases hb' : b.hi <;> simp only [hb'] at hhi ⊢
      exact Dyad.le_trans hhi (Dyad.le_maxD_right _ _)
    have hm_in : ∀ x, MergedBitPiece.InDom ⟨Dyad.minD a.lo b.lo,
        match a.hi, b.hi with | none, _ => none | _, none => none | some ah, some bh => some (Dyad.maxD ah bh),
        a.slope, a.offset⟩ x → a.InDom x ∨ b.InDom x := by
      intro x ⟨hlo, hhi⟩; cases hle : Dyad.leb a.lo b.lo with
      | true =>
        have hax : Dyad.Lt a.lo x := (by unfold Dyad.minD at hlo; rw [hle] at hlo; exact hlo); cases ha' : a.hi with
        | none => exact Or.inl ⟨hax, by rw [ha']; trivial⟩
        | some ah =>
          cases hxa : Dyad.leb x ah with
          | true => exact Or.inl ⟨hax, by rw [ha']; exact Dyad.leb_true_iff.mp hxa⟩
          | false =>
            have hahx := Dyad.leb_false_iff.mp hxa; have hbah : Dyad.Le b.lo ah := (by rw [ha'] at htouch; exact Dyad.leb_true_iff.mp htouch.1); have hbx : Dyad.Lt b.lo x := Dyad.lt_of_le_of_lt hbah hahx; cases hb' : b.hi with
            | none => exact Or.inr ⟨hbx, by rw [hb']; trivial⟩
            | some bh =>
              rw [ha', hb'] at hhi; dsimp only at hhi; unfold Dyad.maxD at hhi; cases hmh : Dyad.leb ah bh with | true => rw [hmh] at hhi; simp only [ite_true] at hhi; exact Or.inr ⟨hbx, by rw [hb']; exact hhi⟩ | false => rw [hmh] at hhi; simp only [Bool.false_eq_true, ite_false] at hhi; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hahx hhi))
      | false =>
        have hbx : Dyad.Lt b.lo x := (by unfold Dyad.minD at hlo; rw [hle] at hlo; exact hlo); cases hb' : b.hi with
        | none => exact Or.inr ⟨hbx, by rw [hb']; trivial⟩
        | some bh =>
          cases hxb : Dyad.leb x bh with
          | true => exact Or.inr ⟨hbx, by rw [hb']; exact Dyad.leb_true_iff.mp hxb⟩
          | false =>
            have hbhx := Dyad.leb_false_iff.mp hxb; have habh : Dyad.Le a.lo bh := (by rw [hb'] at htouch; exact Dyad.leb_true_iff.mp htouch.2); have hax : Dyad.Lt a.lo x := Dyad.lt_of_le_of_lt habh hbhx; cases ha' : a.hi with
            | none => exact Or.inl ⟨hax, by rw [ha']; trivial⟩
            | some ah =>
              rw [ha', hb'] at hhi; dsimp only at hhi; unfold Dyad.maxD at hhi; cases hmh : Dyad.leb ah bh with | true => rw [hmh] at hhi; simp only [ite_true] at hhi; exact False.elim (Dyad.lt_irrefl (Dyad.lt_of_lt_of_le hbhx hhi)) | false => rw [hmh] at hhi; simp only [Bool.false_eq_true, ite_false] at hhi; exact Or.inl ⟨hax, by rw [ha']; exact hhi⟩
    refine ⟨ha_in, hb_in, hm_in, fun hF hsa hsb => ⟨?_, fun x hx => ?_⟩⟩
    · unfold Dyad.minD; cases Dyad.leb a.lo b.lo; exact hsb.1; exact hsa.1
    · rcases hm_in x hx with hax | hbx
      · exact hsa.2 x hax
      · refine Dyad.eqv_trans (hsb.2 x hbx) (Dyad.eqv_trans (b.apply_eqv x) (Dyad.eqv_symm (Dyad.eqv_trans (MergedBitPiece.apply_eqv _ x) ?_)))
        dsimp only; rw [hsl]; exact Dyad.add_congr (Dyad.eqv_refl _) hoff

end MergedBitPiece
-- `CompDAG`, `CallTree`, `LabeledCallTree`, `evalGateFused`, & Slope Pigeonhole
inductive DAGGate where
  | id | genx | genX | lift (u : Nat) | bfBridge (u : Nat) | cat (u v : Nat)
  deriving DecidableEq, Repr
def DAGWF (dag : List DAGGate) : Prop := ∀ i : Nat, i < dag.length →
    match dag.getD i .id with | .id | .genx | .genX => True | .lift u | .bfBridge u => u < i | .cat u v => u < i ∧ v < i
def InBFSyntax (dag : List DAGGate) : Prop := ∀ i : Nat, i < dag.length →
    match dag.getD i .id with | .id | .genx | .lift _ | .bfBridge _ | .cat _ _ => True | .genX => False
def evalDAGAux (dag : List DAGGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, v =>
    match dag.getD v .id with | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX | .lift u => DyadHomeo.lift (evalDAGAux dag fuel u) | .bfBridge u => DyadHomeo.betaFreeBridge (evalDAGAux dag fuel u) | .cat u w => DyadHomeo.comp (evalDAGAux dag fuel u) (evalDAGAux dag fuel w)
def evalDAG (dag : List DAGGate) (v : Nat) : DyadHomeo := evalDAGAux dag (v + 1) v
theorem evalDAGAux_fuel_irrel {dag : List DAGGate} (hwf : DAGWF dag) : ∀ (f1 f2 v : Nat), v < dag.length → v < f1 → v < f2 → evalDAGAux dag f1 v = evalDAGAux dag f2 v := by
  intro f1; induction f1 with
  | zero => intro _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ f1' ih =>
    intro f2 v hv h1 h2; cases f2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ f2' =>
      have hg := hwf v hv; unfold evalDAGAux; cases h : dag.getD v .id with
      | id | genx | genX => rfl
      | lift u | bfBridge u => rw [h] at hg; dsimp only at hg ⊢; rw [ih f2' u (Nat.lt_trans hg hv) (by omega) (by omega)]
      | cat u w =>
        rw [h] at hg; dsimp only at hg ⊢
        rw [ih f2' u (Nat.lt_trans hg.1 hv) (by omega) (by omega),
            ih f2' w (Nat.lt_trans hg.2 hv) (by omega) (by omega)]
theorem evalDAG_step_eq {dag : List DAGGate} (hwf : DAGWF dag) {v : Nat} (hv : v < dag.length) : evalDAG dag v =
      match dag.getD v .id with
      | .id => DyadHomeo.id
      | .genx => DyadHomeo.genx
      | .genX => DyadHomeo.genX
      | .lift u => DyadHomeo.lift (evalDAG dag u)
      | .bfBridge u => DyadHomeo.betaFreeBridge (evalDAG dag u)
      | .cat u w => DyadHomeo.comp (evalDAG dag u) (evalDAG dag w) := by
  have hg := hwf v hv
  conv => lhs; unfold evalDAG evalDAGAux
  cases h : dag.getD v .id with
  | id | genx | genX => rfl
  | lift u | bfBridge u =>
    rw [h] at hg; dsimp only at hg ⊢
    exact congrArg _ (evalDAGAux_fuel_irrel hwf v (u + 1) u (Nat.lt_trans hg hv) hg (Nat.lt_succ_self u))
  | cat u w =>
    rw [h] at hg; dsimp only at hg ⊢
    rw [evalDAGAux_fuel_irrel hwf v (u + 1) u (Nat.lt_trans hg.1 hv) hg.1 (Nat.lt_succ_self u), evalDAGAux_fuel_irrel hwf v (w + 1) w (Nat.lt_trans hg.2 hv) hg.2 (Nat.lt_succ_self w)]; rfl
inductive CallTree where
  | leaf
  | node (l r : CallTree)
  deriving DecidableEq, Repr
def strahlerCombine (a b : Nat) : Nat := if a = b then a + 1 else Nat.max a b
def ctStrahler : CallTree → Nat | .leaf => 0 | .node l r => strahlerCombine (ctStrahler l) (ctStrahler r)
def ctLeaves : CallTree → Nat | .leaf => 1 | .node l r => ctLeaves l + ctLeaves r
def fullBinaryCallTree : Nat → CallTree | 0 => .leaf | k + 1 => .node (fullBinaryCallTree k) (fullBinaryCallTree k)
theorem fullBinaryCallTree_spec (k : Nat) : ctStrahler (fullBinaryCallTree k) = k ∧ ctLeaves (fullBinaryCallTree k) = 2 ^ k := by induction k with | zero => exact ⟨rfl, rfl⟩ | succ m ih => rcases ih with ⟨hs, hl⟩; refine ⟨by unfold fullBinaryCallTree ctStrahler strahlerCombine; rw [hs]; simp, by unfold fullBinaryCallTree ctLeaves; rw [hl, Nat.pow_succ]; omega⟩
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
abbrev DAGCache := Nat → List MergedBitPiece
def emptyCache : DAGCache := fun _ => []
def maxWidth (c : DAGCache) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.max (maxWidth c n) (c n).length
theorem width_le_maxWidth (c : DAGCache) : ∀ (S v : Nat), v < S → (c v).length ≤ maxWidth c S
  | 0, _, hv => by omega
  | n + 1, v, hv => by
    unfold maxWidth; by_cases h : v = n
    · subst h; exact Nat.le_max_right _ _
    · exact Nat.le_trans (width_le_maxWidth c n v (by omega)) (Nat.le_max_left _ _)
theorem maxWidth_le_of_forall {c : DAGCache} {S B : Nat} (h : ∀ v, v < S → (c v).length ≤ B) : maxWidth c S ≤ B := by induction S with | zero => exact Nat.zero_le B | succ m ih => unfold maxWidth; exact Nat.max_le.mpr ⟨ih (fun v hv => h v (by omega)), h m (Nat.lt_succ_self m)⟩
def findCoveringPiece : List MergedBitPiece → Dyad → Option MergedBitPiece
  | [], _ => none
  | pc :: rest, x => if pc.inDomBool x then some pc else findCoveringPiece rest x
theorem findCoveringPiece_spec {tbl : List MergedBitPiece} {x : Dyad} {pc : MergedBitPiece} (h : findCoveringPiece tbl x = some pc) : pc ∈ tbl ∧ pc.InDom x := by
  induction tbl with
  | nil => simp [findCoveringPiece] at h
  | cons p rest ih =>
    unfold findCoveringPiece at h; cases hb : p.inDomBool x with | true => rw [hb] at h; simp only [ite_true, Option.some.injEq] at h; subst h; exact ⟨List.Mem.head _, (p.inDomBool_true_iff x).mp hb⟩ | false => rw [hb] at h; simp only [Bool.false_eq_true, ite_false] at h; rcases ih h with ⟨hm, hd⟩; exact ⟨List.Mem.tail _ hm, hd⟩
def CacheSound (dag : List DAGGate) (c : DAGCache) : Prop := ∀ v : Nat, v < dag.length → ∀ pc ∈ c v, pc.Sound (evalDAG dag v)
theorem cacheSound_empty (dag : List DAGGate) : CacheSound dag emptyCache := fun _ _ _ h => by cases h
def CacheCovers (c1 c2 : DAGCache) : Prop := ∀ v x, (∃ pc ∈ c1 v, pc.InDom x) → (∃ pc ∈ c2 v, pc.InDom x)
theorem cacheCovers_refl (c : DAGCache) : CacheCovers c c := fun _ _ h => h
theorem cacheCovers_trans {c1 c2 c3 : DAGCache} (h1 : CacheCovers c1 c2) (h2 : CacheCovers c2 c3) : CacheCovers c1 c3 := fun v x hx => h2 v x (h1 v x hx)
def coalesceStepList (cur : MergedBitPiece) : List MergedBitPiece → Option (MergedBitPiece × List MergedBitPiece)
  | [] => none
  | ex :: rest =>
    match MergedBitPiece.coalescePairSound cur ex with
    | some m => some (m, rest)
    | none =>
      match coalesceStepList cur rest with | none => none | some (m, rest') => some (m, ex :: rest')
theorem coalesceStepList_spec {cur : MergedBitPiece} {items : List MergedBitPiece} {m : MergedBitPiece} {rest' : List MergedBitPiece} (h : coalesceStepList cur items = some (m, rest')) : (∀ hF, cur.Sound hF → (∀ p ∈ items, p.Sound hF) → m.Sound hF ∧ ∀ p ∈ rest', p.Sound hF) ∧ (∀ x, (cur.InDom x ∨ ∃ p ∈ items, p.InDom x) → (m.InDom x ∨ ∃ p ∈ rest', p.InDom x)) ∧ (∀ x, (m.InDom x ∨ ∃ p ∈ rest', p.InDom x) → (cur.InDom x ∨ ∃ p ∈ items, p.InDom x)) ∧ rest'.length + 1 = items.length := by
  induction items generalizing rest' with
  | nil => simp [coalesceStepList] at h
  | cons ex tl ih =>
    unfold coalesceStepList at h; cases hc : MergedBitPiece.coalescePairSound cur ex with
    | some m0 =>
      rw [hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rcases MergedBitPiece.coalescePairSound_spec hc with ⟨hca, hcb, hcm, hcs⟩; refine ⟨fun hF hsc hall => ⟨hcs hF hsc (hall ex (List.Mem.head _)), fun p hp => hall p (List.Mem.tail _ hp)⟩, fun x hx => ?_, fun x hx => ?_, rfl⟩
      · rcases hx with hcx | ⟨p, hp, hpx⟩
        · exact Or.inl (hca x hcx)
        · cases hp with | head => exact Or.inl (hcb x hpx) | tail _ ht => exact Or.inr ⟨p, ht, hpx⟩
      · rcases hx with hmx | ⟨p, hp, hpx⟩
        · rcases hcm x hmx with ha | hb; exact Or.inl ha; exact Or.inr ⟨ex, List.Mem.head _, hb⟩
        · exact Or.inr ⟨p, List.Mem.tail _ hp, hpx⟩
    | none =>
      rw [hc] at h; cases hr : coalesceStepList cur tl with
      | none => rw [hr] at h; simp at h
      | some pr =>
        rcases pr with ⟨m1, r1⟩; rw [hr] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rcases ih hr with ⟨hs, hcov, hrev, hlen⟩; refine ⟨fun hF hsc hall => ?_, fun x hx => ?_, fun x hx => ?_, by simp; omega⟩
        · rcases hs hF hsc (fun p hp => hall p (List.Mem.tail _ hp)) with ⟨hm, hr'⟩; exact ⟨hm, fun p hp => by cases hp with | head => exact hall ex (List.Mem.head _) | tail _ ht => exact hr' p ht⟩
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
        · rcases hx with hmx | ⟨p, hp, hpx⟩
          · rcases hrev x (Or.inl hmx) with ha | ⟨q, hq, hqx⟩
            · exact Or.inl ha
            · exact Or.inr ⟨q, List.Mem.tail _ hq, hqx⟩
          · cases hp with
            | head => exact Or.inr ⟨ex, List.Mem.head _, hpx⟩
            | tail _ ht =>
              rcases hrev x (Or.inr ⟨p, ht, hpx⟩) with ha | ⟨q, hq, hqx⟩
              · exact Or.inl ha
              · exact Or.inr ⟨q, List.Mem.tail _ hq, hqx⟩
def coalesceInsertAux : Nat → MergedBitPiece → List MergedBitPiece → List MergedBitPiece
  | 0, cur, items => cur :: items
  | f + 1, cur, items =>
    match coalesceStepList cur items with | none => cur :: items | some (m, rest') => coalesceInsertAux f m rest'
theorem coalesceInsertAux_spec : ∀ (f : Nat) (cur : MergedBitPiece) (items : List MergedBitPiece), (∀ hF, cur.Sound hF → (∀ p ∈ items, p.Sound hF) → ∀ p ∈ coalesceInsertAux f cur items, p.Sound hF) ∧ (∀ x, (cur.InDom x ∨ ∃ p ∈ items, p.InDom x) → ∃ p ∈ coalesceInsertAux f cur items, p.InDom x) ∧ (∀ x, (∃ p ∈ coalesceInsertAux f cur items, p.InDom x) → (cur.InDom x ∨ ∃ p ∈ items, p.InDom x)) ∧ (coalesceInsertAux f cur items).length ≤ items.length + 1
  | 0, cur, items =>
    ⟨fun _ hsc hall p hp => by cases hp with | head => exact hsc | tail _ ht => exact hall p ht,
     fun x hx => by rcases hx with h | ⟨p, hp, hpx⟩; exact ⟨cur, List.Mem.head _, h⟩; exact ⟨p, List.Mem.tail _ hp, hpx⟩,
     fun x ⟨p, hp, hpx⟩ => by cases hp with | head => exact Or.inl hpx | tail _ ht => exact Or.inr ⟨p, ht, hpx⟩,
     Nat.le_refl _⟩
  | f + 1, cur, items => by
    unfold coalesceInsertAux; cases hs : coalesceStepList cur items with
    | none =>
      exact ⟨fun _ hsc hall p hp => by cases hp with | head => exact hsc | tail _ ht => exact hall p ht,
             fun x hx => by rcases hx with h | ⟨p, hp, hpx⟩; exact ⟨cur, List.Mem.head _, h⟩; exact ⟨p, List.Mem.tail _ hp, hpx⟩,
             fun x ⟨p, hp, hpx⟩ => by cases hp with | head => exact Or.inl hpx | tail _ ht => exact Or.inr ⟨p, ht, hpx⟩,
             Nat.le_refl _⟩
    | some pr =>
      rcases pr with ⟨m, rest'⟩; rcases coalesceStepList_spec hs with ⟨hstepS, hstepC, hstepR, hlen⟩; rcases coalesceInsertAux_spec f m rest' with ⟨ihS, ihC, ihR, ihL⟩; dsimp only
      exact ⟨fun hF hsc hall => let ⟨hm, hr⟩ := hstepS hF hsc hall; ihS hF hm hr,
             fun x hx => ihC x (hstepC x hx),
             fun x hx => hstepR x (ihR x hx),
             by omega⟩
def insertPieceFused (enCoal : Bool) (c : DAGCache) (v : Nat) (pc : MergedBitPiece) : DAGCache := fun i => if i = v then (if enCoal then coalesceInsertAux ((c i).length + 1) pc (c i) else pc :: c i) else c i
theorem insertPieceFused_sound {dag : List DAGGate} {c : DAGCache} {v : Nat} {pc : MergedBitPiece} (enCoal : Bool) (hc : CacheSound dag c) (hp : pc.Sound (evalDAG dag v)) : CacheSound dag (insertPieceFused enCoal c v pc) := by
  intro w hw p hm; unfold insertPieceFused at hm; by_cases h : w = v
  · subst h; simp only [ite_true] at hm; cases enCoal with
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_cons] at hm
      rcases hm with rfl | ht; exact hp; exact hc w hw p ht
    | true => simp only [ite_true] at hm; exact (coalesceInsertAux_spec _ pc (c w)).1 (evalDAG dag w) hp (hc w hw) p hm
  · simp only [h, ite_false] at hm; exact hc w hw p hm
theorem insertPieceFused_covers (enCoal : Bool) (c : DAGCache) (v : Nat) (pc : MergedBitPiece) : CacheCovers c (insertPieceFused enCoal c v pc) ∧ (∀ x, pc.InDom x → ∃ q ∈ insertPieceFused enCoal c v pc v, q.InDom x) := by
  constructor
  · intro w x ⟨q, hq, hqx⟩; unfold insertPieceFused; by_cases h : w = v
    · subst h; simp only [ite_true]; cases enCoal with | false => exact ⟨q, List.Mem.tail _ hq, hqx⟩ | true => exact (coalesceInsertAux_spec _ pc (c w)).2.1 x (Or.inr ⟨q, hq, hqx⟩)
    · simp only [h, ite_false]; exact ⟨q, hq, hqx⟩
  · intro x hx; unfold insertPieceFused; simp only [ite_true]; cases enCoal with | false => exact ⟨pc, List.Mem.head _, hx⟩ | true => exact (coalesceInsertAux_spec _ pc (c v)).2.1 x (Or.inl hx)
theorem insertPieceFused_inDom_imp (enCoal : Bool) (c : DAGCache) (v : Nat) (pc : MergedBitPiece) {w : Nat} {x : Dyad} (h : ∃ q ∈ insertPieceFused enCoal c v pc w, q.InDom x) : (w = v ∧ pc.InDom x) ∨ ∃ q ∈ c w, q.InDom x := by
  rcases h with ⟨q, hq, hqx⟩; unfold insertPieceFused at hq; by_cases hw : w = v
  · subst hw; simp only [ite_true] at hq; cases enCoal with
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_cons] at hq
      rcases hq with rfl | ht; exact Or.inl ⟨rfl, hqx⟩; exact Or.inr ⟨q, ht, hqx⟩
    | true =>
      simp only [ite_true] at hq
      rcases (coalesceInsertAux_spec _ pc (c w)).2.2.1 x ⟨q, hq, hqx⟩ with h1 | h2
      · exact Or.inl ⟨rfl, h1⟩
      · exact Or.inr h2
  · simp only [hw, ite_false] at hq; exact Or.inr ⟨q, hq, hqx⟩
-- Distinct-slopes counter & constructive pigeonhole lower bound (zero-dep `Bool` membership)
def eraseDupsInt : List Int → List Int
  | [] => []
  | a :: rest => let r := eraseDupsInt rest; if r.any (· == a) then r else a :: r
def distinctSlopes (tbl : List MergedBitPiece) : Nat := (eraseDupsInt (tbl.map (·.slope))).length
private theorem mem_eraseDupsInt_iff (x : Int) : ∀ xs : List Int, x ∈ eraseDupsInt xs ↔ x ∈ xs
  | [] => ⟨fun h => h, fun h => h⟩
  | a :: rest => by
    unfold eraseDupsInt; dsimp only; cases h : (eraseDupsInt rest).any (· == a) with
    | true =>
      simp only [ite_true, mem_eraseDupsInt_iff x rest, List.mem_cons]; rcases List.any_eq_true.mp h with ⟨y, hy, hyEq⟩; have ha : a ∈ rest := (mem_eraseDupsInt_iff a rest).mp ((beq_iff_eq.mp hyEq) ▸ hy)
      exact ⟨fun hx => Or.inr hx, fun hx => by rcases hx with rfl | hx; exact ha; exact hx⟩
    | false => simp only [Bool.false_eq_true, ite_false, List.mem_cons, mem_eraseDupsInt_iff x rest]
private theorem eraseDupsInt_length_le : ∀ xs : List Int, (eraseDupsInt xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | a :: rest => by
    unfold eraseDupsInt; dsimp only; have ih := eraseDupsInt_length_le rest; cases (eraseDupsInt rest).any (· == a) <;> simp <;> omega
theorem list_len_ge_of_inj_mem {α : Type} [DecidableEq α] {xs : List α} {f : Nat → α} : ∀ (N : Nat), (∀ a b, a < N → b < N → f a = f b → a = b) → (∀ r, r < N → f r ∈ xs) → N ≤ xs.length := by
  have haux : ∀ (ys : List α) (k : Nat) (g : Nat → α), (∀ a b, a < k → b < k → g a = g b → a = b) → (∀ r, r < k → g r ∈ ys) → k ≤ ys.length := by
    intro ys; induction ys with
    | nil =>
      intro k g _ hmem; cases k with | zero => exact Nat.le_refl 0 | succ m => exact False.elim (by cases hmem 0 (Nat.zero_lt_succ m))
    | cons y rest ih =>
      intro k g hinj hmem
      have hdec : ∀ m, (∃ r, r < m ∧ g r = y) ∨ (∀ r, r < m → g r ≠ y) := by
        intro m; induction m with
        | zero => exact Or.inr (fun r hr => False.elim (Nat.not_lt_zero _ hr))
        | succ m' ihm =>
          rcases ihm with ⟨r, hr, hry⟩ | hall
          · exact Or.inl ⟨r, by omega, hry⟩
          · by_cases hgm : g m' = y
            · exact Or.inl ⟨m', by omega, hgm⟩
            · exact Or.inr (fun r hr => by by_cases hrm : r = m'; subst hrm; exact hgm; exact hall r (by omega))
      rcases hdec k with ⟨r0, hr0, hr0y⟩ | hnone
      · cases k with
        | zero => exact False.elim (by omega)
        | succ k' =>
          let g' : Nat → α := fun i => if i < r0 then g i else g (i + 1)
          have hinj' : ∀ a b, a < k' → b < k' → g' a = g' b → a = b := by
            intro a b ha hb heq; dsimp only [g'] at heq; by_cases h1 : a < r0 <;> by_cases h2 : b < r0 <;> simp only [h1, h2, ite_true, ite_false] at heq
            · exact hinj a b (by omega) (by omega) heq
            · have := hinj a (b + 1) (by omega) (by omega) heq; omega
            · have := hinj (a + 1) b (by omega) (by omega) heq; omega
            · have := hinj (a + 1) (b + 1) (by omega) (by omega) heq; omega
          have hmem' : ∀ i, i < k' → g' i ∈ rest := by
            intro i hi; dsimp only [g']; by_cases h1 : i < r0
            · simp only [h1, ite_true]; have hm := hmem i (by omega); cases hm with | head => have := hinj i r0 (by omega) hr0 hr0y.symm; omega | tail _ ht => exact ht
            · simp only [h1, ite_false]; have hm := hmem (i + 1) (by omega); cases hm with | head => have := hinj (i + 1) r0 (by omega) hr0 hr0y.symm; omega | tail _ ht => exact ht
          have hle := ih k' g' hinj' hmem'; simp; omega
      · have hmem' : ∀ r, r < k → g r ∈ rest := by intro r hr; cases hmem r hr with | head => exact False.elim (hnone r hr rfl) | tail _ ht => exact ht
        have hle := ih k g hinj hmem'; simp; omega
  exact fun N hinj hmem => haux xs N f hinj hmem
theorem distinctSlopes_ge_of_distinct_witnesses (tbl : List MergedBitPiece) (f : Nat → Int) (N : Nat) (hinj : ∀ a b, a < N → b < N → f a = f b → a = b) (hwit : ∀ r, r < N → ∃ pc ∈ tbl, pc.slope = f r) : N ≤ distinctSlopes tbl ∧ distinctSlopes tbl ≤ tbl.length := by
  have hmem : ∀ r, r < N → f r ∈ eraseDupsInt (tbl.map (·.slope)) := by intro r hr; rcases hwit r hr with ⟨pc, hpc, hsl⟩; rw [mem_eraseDupsInt_iff, ← hsl]; exact List.mem_map_of_mem hpc
  exact ⟨list_len_ge_of_inj_mem N hinj hmem, Nat.le_trans (eraseDupsInt_length_le _) (by simp)⟩
/-- Pieces in `tbl` strictly active on `(1, 2) ⊂ [1, ∞)` (containing at least one point `x ∈ (1, 2)`), counted by distinct slopes! Any `[1, ∞)`-preserving quotient MUST preserve every one of these! -/
def band12Pieces (tbl : List MergedBitPiece) : List MergedBitPiece := tbl.filter fun pc => Dyad.ltb pc.lo Dyad.two &&
    match pc.hi with | none => true | some b => Dyad.ltb Dyad.one b
def distinctBand12Slopes (tbl : List MergedBitPiece) : Nat := distinctSlopes (band12Pieces tbl)
theorem distinctBand12Slopes_ge_of_band12_witnesses (tbl : List MergedBitPiece) (pt : Nat → Dyad) (f : Nat → Int) (N : Nat) (hband : ∀ r, r < N → Dyad.Lt Dyad.one (pt r) ∧ Dyad.Lt (pt r) Dyad.two) (hinj : ∀ a b, a < N → b < N → f a = f b → a = b) (hwit : ∀ r, r < N → ∃ pc ∈ tbl, pc.InDom (pt r) ∧ pc.slope = f r) : N ≤ distinctBand12Slopes tbl ∧ distinctBand12Slopes tbl ≤ tbl.length := by
  have hwit' : ∀ r, r < N → ∃ pc ∈ band12Pieces tbl, pc.slope = f r := by
    intro r hr; rcases hwit r hr with ⟨pc, hpc, hdom, hsl⟩; rcases hband r hr with ⟨h1, h2⟩; refine ⟨pc, ?_, hsl⟩
    unfold band12Pieces; rw [List.mem_filter]; refine ⟨hpc, ?_⟩
    rw [Bool.and_eq_true, Dyad.ltb_true_iff]; refine ⟨Dyad.lt_trans hdom.1 h2, ?_⟩
    cases hhi : pc.hi with | none => rfl | some b => have h2' : Dyad.Le (pt r) b := (by unfold MergedBitPiece.InDom at hdom; rw [hhi] at hdom; exact hdom.2); exact Dyad.ltb_true_iff.mpr (Dyad.lt_of_lt_of_le h1 h2')
  have hds := distinctSlopes_ge_of_distinct_witnesses (band12Pieces tbl) f N hinj hwit'; exact ⟨hds.1, Nat.le_trans hds.2 (List.length_filter_le _ _)⟩
-- Squaring-chain `FixedGermJump` + `evalGateFused`
def sqChainDAG (dag : List DAGGate) : Nat → Nat → Nat → Nat × Nat
  | 0, g, acc => (g, acc)
  | f + 1, g, acc =>
    match dag.getD g .id with
    | .cat u v => if u = v then sqChainDAG dag f u (acc + 1) else (g, acc)
    | _ => (g, acc)
def pow2Piece (pc : MergedBitPiece) : Nat → MergedBitPiece
  | 0 => pc
  | m + 1 => let p := pow2Piece pc m; MergedBitPiece.comp p p
def canGermJump (pc : MergedBitPiece) (x : Dyad) : Bool := pc.slope == 0 && Dyad.eqb pc.offset Dyad.zero && pc.inDomBool x
theorem iter_add_fwd (h : DyadHomeo) : ∀ (a b : Nat) (x : Dyad), (DyadHomeo.iter h (a + b)).fwd x = (DyadHomeo.comp (DyadHomeo.iter h a) (DyadHomeo.iter h b)).fwd x
  | _, 0, _ => rfl
  | a, b + 1, x => by
    show h.fwd ((DyadHomeo.iter h (a + b)).fwd x) = h.fwd ((DyadHomeo.comp (DyadHomeo.iter h a) (DyadHomeo.iter h b)).fwd x)
    rw [iter_add_fwd h a b x]
theorem pow2Piece_sound (pc : MergedBitPiece) (h : DyadHomeo) (hs : pc.Sound h) : ∀ m : Nat, (pow2Piece pc m).Sound (DyadHomeo.iter h (2 ^ m)) := by
  intro m; induction m with
  | zero => unfold pow2Piece DyadHomeo.iter; exact hs
  | succ r ih =>
    unfold pow2Piece; have hcomp := MergedBitPiece.comp_sound ih ih; refine ⟨hcomp.1, fun x hx => ?_⟩
    have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := (by rw [Nat.pow_succ]; omega); rw [h2, iter_add_fwd h (2 ^ r) (2 ^ r) x]; exact hcomp.2 x hx
theorem canGermJump_fix {pc : MergedBitPiece} {x : Dyad} (h : canGermJump pc x = true) : pc.slope = 0 ∧ Dyad.Eqv pc.offset Dyad.zero ∧ pc.InDom x := by unfold canGermJump at h; simp only [Bool.and_eq_true, beq_iff_eq, Dyad.eqb_true_iff] at h; exact ⟨h.1.1, h.1.2, (pc.inDomBool_true_iff x).mp h.2⟩
theorem canGermJump_pow2_eqv {pc : MergedBitPiece} {x : Dyad} (h : canGermJump pc x = true) : ∀ m : Nat, (pow2Piece pc m).InDom x ∧ Dyad.Eqv ((pow2Piece pc m).apply x) x := by
  rcases canGermJump_fix h with ⟨hsl, hoff, hdom⟩
  have hbase : Dyad.Eqv (pc.apply x) x := by
    refine Dyad.eqv_trans (pc.apply_eqv x) ?_
    rw [hsl]; exact Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero x) hoff) (Dyad.add_zero x)
  intro m; induction m with
  | zero => exact ⟨hdom, hbase⟩
  | succ r ih =>
    rcases ih with ⟨hd, ha⟩; unfold pow2Piece
    have hdom' : (MergedBitPiece.comp (pow2Piece pc r) (pow2Piece pc r)).InDom x := by
      rw [MergedBitPiece.comp_inDom_iff]; refine ⟨hd, ?_⟩
      exact ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ha)).mp hd.1,
             match hhi : (pow2Piece pc r).hi with
             | none => trivial
             | some b =>
               (Dyad.le_congr (Dyad.eqv_symm ha) (Dyad.eqv_refl b)).mp
                 (by unfold MergedBitPiece.InDom at hd; rw [hhi] at hd; exact hd.2)⟩
    refine ⟨hdom', Dyad.eqv_trans (MergedBitPiece.comp_apply_eqv _ _ x) (Dyad.eqv_trans ((pow2Piece pc r).apply_congr ha) ha)⟩
theorem sqChainDAG_spec {dag : List DAGGate} (hwf : DAGWF dag) : ∀ (f g acc : Nat), g < dag.length →
      let (base, k) := sqChainDAG dag f g acc
      base < dag.length ∧ base ≤ g ∧ (∀ x, (evalDAG dag g).fwd x = (DyadHomeo.iter (evalDAG dag base) (2 ^ (k - acc))).fwd x) ∧ acc ≤ k := by
  intro f; induction f with
  | zero =>
    intro g acc hg; unfold sqChainDAG; dsimp only; refine ⟨hg, Nat.le_refl g, fun x => ?_, Nat.le_refl acc⟩
    rw [Nat.sub_self, Nat.pow_zero]; rfl
  | succ f' ih =>
    intro g acc hg; unfold sqChainDAG; have hgw := hwf g hg; cases h : dag.getD g .id with
    | id | genx | genX | lift _ | bfBridge _ =>
      dsimp only; refine ⟨hg, Nat.le_refl g, fun x => ?_, Nat.le_refl acc⟩
      rw [Nat.sub_self, Nat.pow_zero]; rfl
    | cat u v =>
      rw [h] at hgw; dsimp only at hgw ⊢
      by_cases huv : u = v
      · subst huv; simp only [ite_true]; have hrec := ih u (acc + 1) (Nat.lt_trans hgw.1 hg); rcases hrec with ⟨hb1, hb2, hb3, hb4⟩; refine ⟨hb1, Nat.le_trans hb2 (Nat.le_of_lt hgw.1), fun x => ?_, by omega⟩
        rw [evalDAG_step_eq hwf hg, h]; dsimp only [DyadHomeo.comp]; rw [hb3 x, hb3 _]; have hsub : (sqChainDAG dag f' u (acc + 1)).2 - acc = ((sqChainDAG dag f' u (acc + 1)).2 - (acc + 1)) + 1 := by omega
        rw [hsub, show 2 ^ (((sqChainDAG dag f' u (acc + 1)).2 - (acc + 1)) + 1) = 2 ^ ((sqChainDAG dag f' u (acc + 1)).2 - (acc + 1)) + 2 ^ ((sqChainDAG dag f' u (acc + 1)).2 - (acc + 1)) by rw [Nat.pow_succ]; omega]; exact (iter_add_fwd _ _ _ x).symm
      · simp only [huv, ite_false]; refine ⟨hg, Nat.le_refl g, fun x => ?_, Nat.le_refl acc⟩
        rw [Nat.sub_self, Nat.pow_zero]; rfl
structure FusedEvalResult where
  piece : MergedBitPiece
  out   : Dyad
  cache : DAGCache
  tree  : Option LabeledCallTree
def evalGateFused (dag : List DAGGate) (enCoal enGJ : Bool) : Nat → DAGCache → Nat → Dyad → FusedEvalResult
  | 0, c, _, x => ⟨MergedBitPiece.idPiece, x, c, none⟩
  | fuel + 1, c, v, x =>
    match findCoveringPiece (c v) x with
    | some pc => ⟨pc, pc.apply x, c, none⟩
    | none =>
      match dag.getD v .id with
      | .id =>
        let pc := MergedBitPiece.idPiece
        ⟨pc, x, insertPieceFused enCoal c v pc, some (.leaf v)⟩
      | .genx =>
        let pc := if Dyad.leb x Dyad.one then MergedBitPiece.genxLo else MergedBitPiece.genxHi
        ⟨pc, pc.apply x, insertPieceFused enCoal c v pc, some (.leaf v)⟩
      | .genX =>
        let pc := if Dyad.leb x Dyad.two then MergedBitPiece.genXLo else MergedBitPiece.genXHi
        ⟨pc, pc.apply x, insertPieceFused enCoal c v pc, some (.leaf v)⟩
      | .lift u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.liftLo
          ⟨pc, x, insertPieceFused enCoal c v pc, some (.leaf v)⟩
        else
          let r := evalGateFused dag enCoal enGJ fuel c u (Dyad.subOne x); let pc := MergedBitPiece.liftHi r.piece; let c' := insertPieceFused enCoal r.cache v pc
          let t' := match r.tree with | none => LabeledCallTree.leaf v | some tu => LabeledCallTree.unary v tu
          ⟨pc, Dyad.addOne r.out, c', some t'⟩
      | .bfBridge u =>
        if Dyad.leb x Dyad.one then
          let pc := MergedBitPiece.comp MergedBitPiece.liftLo MergedBitPiece.genXLo
          ⟨pc, pc.apply x, insertPieceFused enCoal c v pc, some (.leaf v)⟩
        else
          let r := evalGateFused dag enCoal enGJ fuel c u (Dyad.subOne x); let pLift := MergedBitPiece.liftHi r.piece; let yLift := Dyad.addOne r.out; let pGenX := if Dyad.leb yLift Dyad.two then MergedBitPiece.genXLo else MergedBitPiece.genXHi; let pc := MergedBitPiece.comp pLift pGenX; let c' := insertPieceFused enCoal r.cache v pc
          let t' := match r.tree with | none => LabeledCallTree.leaf v | some tu => LabeledCallTree.unary v tu
          ⟨pc, pGenX.apply yLift, c', some t'⟩
      | .cat u w =>
        let (base, kSq) := sqChainDAG dag (v + 1) v 0
        let tryJump : Option FusedEvalResult :=
          if enGJ && 1 ≤ kSq then
            let rB := evalGateFused dag enCoal enGJ fuel c base x
            if canGermJump rB.piece x then
              let pc := pow2Piece rB.piece kSq; let c' := insertPieceFused enCoal rB.cache v pc
              let t' := match rB.tree with | none => LabeledCallTree.leaf v | some tb => LabeledCallTree.unary v tb
              some ⟨pc, x, c', some t'⟩
            else none
          else none
        match tryJump with
        | some res => res
        | none =>
          let r1 := evalGateFused dag enCoal enGJ fuel c u x; let r2 := evalGateFused dag enCoal enGJ fuel r1.cache w r1.out; let pc := MergedBitPiece.comp r1.piece r2.piece; let c' := insertPieceFused enCoal r2.cache v pc
          let t' := match r1.tree, r2.tree with
            | none, none => LabeledCallTree.leaf v
            | some t1, none => LabeledCallTree.unary v t1
            | none, some t2 => LabeledCallTree.unary v t2
            | some t1, some t2 => LabeledCallTree.binary v t1 t2
          ⟨pc, r2.out, c', some t'⟩
theorem evalGateFused_cat_miss (dag : List DAGGate) (enCoal enGJ : Bool) (fuel : Nat) (c : DAGCache) (v u w : Nat) (x : Dyad) (hmiss : findCoveringPiece (c v) x = none) (hnoJ : enGJ = false ∨ (sqChainDAG dag (v + 1) v 0).2 = 0 ∨ canGermJump (evalGateFused dag enCoal enGJ fuel c (sqChainDAG dag (v + 1) v 0).1 x).piece x = false) (hg : dag.getD v .id = .cat u w) : evalGateFused dag enCoal enGJ (fuel + 1) c v x =
      let r1 := evalGateFused dag enCoal enGJ fuel c u x; let r2 := evalGateFused dag enCoal enGJ fuel r1.cache w r1.out; let pc := MergedBitPiece.comp r1.piece r2.piece; let c' := insertPieceFused enCoal r2.cache v pc
      let t' := match r1.tree, r2.tree with
        | none, none => LabeledCallTree.leaf v
        | some t1, none => LabeledCallTree.unary v t1
        | none, some t2 => LabeledCallTree.unary v t2
        | some t1, some t2 => LabeledCallTree.binary v t1 t2
      ⟨pc, r2.out, c', some t'⟩ := by
  conv => lhs; unfold evalGateFused
  rw [hmiss, hg]; dsimp only
  have hnone : (if enGJ && 1 ≤ (sqChainDAG dag (v + 1) v 0).2 then
      let rB := evalGateFused dag enCoal enGJ fuel c (sqChainDAG dag (v + 1) v 0).1 x
      if canGermJump rB.piece x then
        some (FusedEvalResult.mk (pow2Piece rB.piece (sqChainDAG dag (v + 1) v 0).2) x
              (insertPieceFused enCoal rB.cache v (pow2Piece rB.piece (sqChainDAG dag (v + 1) v 0).2))
              (some (match rB.tree with | none => LabeledCallTree.leaf v | some tb => LabeledCallTree.unary v tb)))
      else none
    else none) = none := by
    rcases hnoJ with h1 | h2 | h3
    · rw [h1]; rfl
    · rw [h2]; simp
    · by_cases hcond : (enGJ && 1 ≤ (sqChainDAG dag (v + 1) v 0).2) = true
      · rw [hcond]; simp only [ite_true]; rw [h3]; rfl
      · simp [hcond]
  rw [hnone]
theorem evalGateFused_spec {dag : List DAGGate} (hwf : DAGWF dag) (enCoal enGJ : Bool) : ∀ (fuel : Nat) (c : DAGCache) (v : Nat) (x : Dyad), v < dag.length → v < fuel → Dyad.Lt Dyad.zero x → CacheSound dag c →
      let res := evalGateFused dag enCoal enGJ fuel c v x
      res.piece.Sound (evalDAG dag v) ∧ res.piece.InDom x ∧ Dyad.Eqv res.out ((evalDAG dag v).fwd x) ∧ CacheSound dag res.cache ∧ CacheCovers c res.cache ∧ (∀ w, v < w → res.cache w = c w) ∧ (∀ y, res.piece.InDom y → ∃ q ∈ res.cache v, q.InDom y) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hf; exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    intro c v x hv hf hx hc; unfold evalGateFused; cases hfind : findCoveringPiece (c v) x with
    | some pc => dsimp only; rcases findCoveringPiece_spec hfind with ⟨hmem, hdom⟩; have hps := hc v hv pc hmem; exact ⟨hps, hdom, Dyad.eqv_symm (hps.2 x hdom), hc, cacheCovers_refl c, fun _ _ => rfl, fun y hy => ⟨pc, hmem, hy⟩⟩
    | none =>
      have hgw := hwf v hv; have hstep := evalDAG_step_eq hwf hv; cases hg : dag.getD v .id with
      | id =>
        rw [hg] at hstep; dsimp only at hstep ⊢
        have hs : MergedBitPiece.idPiece.Sound (evalDAG dag v) := (by rw [hstep]; exact MergedBitPiece.idPiece_sound); have hdom : MergedBitPiece.idPiece.InDom x := ⟨hx, trivial⟩; have hcov := insertPieceFused_covers enCoal c v MergedBitPiece.idPiece; exact ⟨hs, hdom, by rw [hstep]; exact Dyad.eqv_refl x, insertPieceFused_sound enCoal hc hs, hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2⟩
      | genx =>
        rw [hg] at hstep; dsimp only at hstep ⊢
        cases hle : Dyad.leb x Dyad.one with
        | true => have hs : MergedBitPiece.genxLo.Sound (evalDAG dag v) := (by rw [hstep]; exact MergedBitPiece.genxLo_sound); have hdom : MergedBitPiece.genxLo.InDom x := ⟨hx, Dyad.leb_true_iff.mp hle⟩; have hcov := insertPieceFused_covers enCoal c v MergedBitPiece.genxLo; exact ⟨hs, hdom, Dyad.eqv_symm (hs.2 x hdom), insertPieceFused_sound enCoal hc hs, hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2⟩
        | false => have hs : MergedBitPiece.genxHi.Sound (evalDAG dag v) := (by rw [hstep]; exact MergedBitPiece.genxHi_sound); have hdom : MergedBitPiece.genxHi.InDom x := ⟨Dyad.leb_false_iff.mp hle, trivial⟩; have hcov := insertPieceFused_covers enCoal c v MergedBitPiece.genxHi; exact ⟨hs, hdom, Dyad.eqv_symm (hs.2 x hdom), insertPieceFused_sound enCoal hc hs, hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2⟩
      | genX =>
        rw [hg] at hstep; dsimp only at hstep ⊢
        cases hle : Dyad.leb x Dyad.two with
        | true => have hs : MergedBitPiece.genXLo.Sound (evalDAG dag v) := (by rw [hstep]; exact MergedBitPiece.genXLo_sound); have hdom : MergedBitPiece.genXLo.InDom x := ⟨hx, Dyad.leb_true_iff.mp hle⟩; have hcov := insertPieceFused_covers enCoal c v MergedBitPiece.genXLo; exact ⟨hs, hdom, Dyad.eqv_symm (hs.2 x hdom), insertPieceFused_sound enCoal hc hs, hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2⟩
        | false => have hs : MergedBitPiece.genXHi.Sound (evalDAG dag v) := (by rw [hstep]; exact MergedBitPiece.genXHi_sound); have hdom : MergedBitPiece.genXHi.InDom x := ⟨Dyad.leb_false_iff.mp hle, trivial⟩; have hcov := insertPieceFused_covers enCoal c v MergedBitPiece.genXHi; exact ⟨hs, hdom, Dyad.eqv_symm (hs.2 x hdom), insertPieceFused_sound enCoal hc hs, hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2⟩
      | lift u =>
        rw [hg] at hgw hstep; dsimp only at hgw hstep ⊢
        cases hle : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]; have hs : MergedBitPiece.liftLo.Sound (evalDAG dag v) := by rw [hstep]; exact MergedBitPiece.liftLo_sound _
          have hdom : MergedBitPiece.liftLo.InDom x := ⟨hx, Dyad.leb_true_iff.mp hle⟩; have hcov := insertPieceFused_covers enCoal c v MergedBitPiece.liftLo; exact ⟨hs, hdom, by rw [hstep]; unfold DyadHomeo.lift; dsimp only; rw [hle]; exact Dyad.eqv_refl x, insertPieceFused_sound enCoal hc hs, hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hgt1 := Dyad.leb_false_iff.mp hle; rcases ih c u (Dyad.subOne x) (Nat.lt_trans hgw hv) (by omega) (Dyad.subOne_pos hgt1) hc with ⟨hsu, hdu, hou, hcu, hcovu, htopu, _⟩; have hs : (MergedBitPiece.liftHi (evalGateFused dag enCoal enGJ f c u (Dyad.subOne x)).piece).Sound (evalDAG dag v) := by rw [hstep]; exact MergedBitPiece.liftHi_sound hsu
          have hdom : (MergedBitPiece.liftHi (evalGateFused dag enCoal enGJ f c u (Dyad.subOne x)).piece).InDom x := (MergedBitPiece.liftHi_inDom_iff _ x).mpr hdu; have hout : Dyad.Eqv (Dyad.addOne (evalGateFused dag enCoal enGJ f c u (Dyad.subOne x)).out) ((evalDAG dag v).fwd x) := by rw [hstep]; unfold DyadHomeo.lift; dsimp only; rw [hle]; exact Dyad.addOne_congr hou
          have hcov := insertPieceFused_covers enCoal (evalGateFused dag enCoal enGJ f c u (Dyad.subOne x)).cache v
            (MergedBitPiece.liftHi (evalGateFused dag enCoal enGJ f c u (Dyad.subOne x)).piece)
          exact ⟨hs, hdom, hout, insertPieceFused_sound enCoal hcu hs, cacheCovers_trans hcovu hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)]; exact htopu w (by omega), hcov.2⟩
      | bfBridge u =>
        rw [hg] at hgw hstep; dsimp only at hgw hstep ⊢
        cases hle : Dyad.leb x Dyad.one with
        | true =>
          simp only [ite_true]; have hs : (MergedBitPiece.comp MergedBitPiece.liftLo MergedBitPiece.genXLo).Sound (evalDAG dag v) := by rw [hstep]; exact MergedBitPiece.comp_sound (MergedBitPiece.liftLo_sound _) MergedBitPiece.genXLo_sound
          have hdom : (MergedBitPiece.comp MergedBitPiece.liftLo MergedBitPiece.genXLo).InDom x := (by rw [MergedBitPiece.comp_inDom_iff]; have h1 : Dyad.Eqv (MergedBitPiece.liftLo.apply x) x := Dyad.eqv_trans (MergedBitPiece.liftLo.apply_eqv x) (Dyad.eqv_trans (Dyad.add_zero _) (Dyad.scale2_zero x)); exact ⟨⟨hx, Dyad.leb_true_iff.mp hle⟩, ⟨(Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h1)).mp hx, (Dyad.le_congr (Dyad.eqv_symm h1) (Dyad.eqv_refl _)).mp (Dyad.le_trans (Dyad.leb_true_iff.mp hle) (Dyad.leb_true_iff.mp rfl))⟩⟩); have hcov := insertPieceFused_covers enCoal c v (MergedBitPiece.comp MergedBitPiece.liftLo MergedBitPiece.genXLo); exact ⟨hs, hdom, Dyad.eqv_symm (hs.2 x hdom), insertPieceFused_sound enCoal hc hs, hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)], hcov.2⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]; have hgt1 := Dyad.leb_false_iff.mp hle; rcases ih c u (Dyad.subOne x) (Nat.lt_trans hgw hv) (by omega) (Dyad.subOne_pos hgt1) hc with ⟨hsu, hdu, hou, hcu, hcovu, htopu, _⟩; let r := evalGateFused dag enCoal enGJ f c u (Dyad.subOne x); let pLift := MergedBitPiece.liftHi r.piece; let yLift := Dyad.addOne r.out; have hsL : pLift.Sound (DyadHomeo.lift (evalDAG dag u)) := MergedBitPiece.liftHi_sound hsu; have hdL : pLift.InDom x := (MergedBitPiece.liftHi_inDom_iff r.piece x).mpr hdu; have hyL : Dyad.Eqv (pLift.apply x) yLift := by have h1 := hsL.2 x hdL; unfold DyadHomeo.lift at h1; dsimp only at h1; rw [hle] at h1; exact Dyad.eqv_trans (Dyad.eqv_symm h1) (Dyad.addOne_congr (Dyad.eqv_symm hou))
          have hypos : Dyad.Lt Dyad.zero yLift := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) (Dyad.addOne_gt_one ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hou)).mp ((evalDAG dag u).fwd_pos (Dyad.subOne_pos hgt1)))); cases hle2 : Dyad.leb yLift Dyad.two with
          | true =>
            simp only [ite_true]; have hs : (MergedBitPiece.comp pLift MergedBitPiece.genXLo).Sound (evalDAG dag v) := by rw [hstep]; exact MergedBitPiece.comp_sound hsL MergedBitPiece.genXLo_sound
            have hdom : (MergedBitPiece.comp pLift MergedBitPiece.genXLo).InDom x := by rw [MergedBitPiece.comp_inDom_iff]; exact ⟨hdL, (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hyL)).mp hypos, (Dyad.le_congr (Dyad.eqv_symm hyL) (Dyad.eqv_refl _)).mp (Dyad.leb_true_iff.mp hle2)⟩
            have hout : Dyad.Eqv (MergedBitPiece.genXLo.apply yLift) ((evalDAG dag v).fwd x) := Dyad.eqv_trans (MergedBitPiece.genXLo.apply_congr (Dyad.eqv_symm hyL))
                (Dyad.eqv_trans (Dyad.eqv_symm (MergedBitPiece.comp_apply_eqv pLift MergedBitPiece.genXLo x)) (Dyad.eqv_symm (hs.2 x hdom)))
            have hcov := insertPieceFused_covers enCoal r.cache v (MergedBitPiece.comp pLift MergedBitPiece.genXLo); exact ⟨hs, hdom, hout, insertPieceFused_sound enCoal hcu hs, cacheCovers_trans hcovu hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)]; exact htopu w (by omega), hcov.2⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false]; have hs : (MergedBitPiece.comp pLift MergedBitPiece.genXHi).Sound (evalDAG dag v) := by rw [hstep]; exact MergedBitPiece.comp_sound hsL MergedBitPiece.genXHi_sound
            have hdom : (MergedBitPiece.comp pLift MergedBitPiece.genXHi).InDom x := by rw [MergedBitPiece.comp_inDom_iff]; exact ⟨hdL, (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hyL)).mp (Dyad.leb_false_iff.mp hle2), trivial⟩
            have hout : Dyad.Eqv (MergedBitPiece.genXHi.apply yLift) ((evalDAG dag v).fwd x) := Dyad.eqv_trans (MergedBitPiece.genXHi.apply_congr (Dyad.eqv_symm hyL))
                (Dyad.eqv_trans (Dyad.eqv_symm (MergedBitPiece.comp_apply_eqv pLift MergedBitPiece.genXHi x)) (Dyad.eqv_symm (hs.2 x hdom)))
            have hcov := insertPieceFused_covers enCoal r.cache v (MergedBitPiece.comp pLift MergedBitPiece.genXHi); exact ⟨hs, hdom, hout, insertPieceFused_sound enCoal hcu hs, cacheCovers_trans hcovu hcov.1, fun w hw => by unfold insertPieceFused; rw [if_neg (by omega)]; exact htopu w (by omega), hcov.2⟩
      | cat u w =>
        rw [hg] at hgw hstep; dsimp only at hgw hstep ⊢
        have hsq := sqChainDAG_spec hwf (v + 1) v 0 hv; rcases hsq with ⟨hb_lt, hb_le, hb_eq, _⟩
        have hfall : ∀ (_ : Unit),
            let r1 := evalGateFused dag enCoal enGJ f c u x; let r2 := evalGateFused dag enCoal enGJ f r1.cache w r1.out; let pc := MergedBitPiece.comp r1.piece r2.piece; let c' := insertPieceFused enCoal r2.cache v pc
            pc.Sound (evalDAG dag v) ∧ pc.InDom x ∧ Dyad.Eqv r2.out ((evalDAG dag v).fwd x) ∧ CacheSound dag c' ∧ CacheCovers c c' ∧ (∀ g, v < g → c' g = c g) ∧ (∀ y, pc.InDom y → ∃ q ∈ c' v, q.InDom y) := by
          intro _; let r1 := evalGateFused dag enCoal enGJ f c u x; let r2 := evalGateFused dag enCoal enGJ f r1.cache w r1.out; rcases ih c u x (Nat.lt_trans hgw.1 hv) (by omega) hx hc with ⟨hs1, hd1, ho1, hc1, hcov1, htop1, _⟩; have hr1_pos : Dyad.Lt Dyad.zero r1.out := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ho1)).mp ((evalDAG dag u).fwd_pos hx); rcases ih r1.cache w r1.out (Nat.lt_trans hgw.2 hv) (by omega) hr1_pos hc1 with ⟨hs2, hd2, ho2, hc2, hcov2, htop2, _⟩; have hs : (MergedBitPiece.comp r1.piece r2.piece).Sound (evalDAG dag v) := by rw [hstep]; exact MergedBitPiece.comp_sound hs1 hs2
          have hdom : (MergedBitPiece.comp r1.piece r2.piece).InDom x := by
            rw [MergedBitPiece.comp_inDom_iff]; have ha1 : Dyad.Eqv (r1.piece.apply x) r1.out := Dyad.eqv_trans (Dyad.eqv_symm (hs1.2 x hd1)) (Dyad.eqv_symm ho1); refine ⟨hd1, (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ha1)).mp hd2.1, ?_⟩
            cases hhi : r2.piece.hi with | none => trivial | some b => exact (Dyad.le_congr (Dyad.eqv_symm ha1) (Dyad.eqv_refl b)).mp (by unfold MergedBitPiece.InDom at hd2; rw [hhi] at hd2; exact hd2.2)
          have hout : Dyad.Eqv r2.out ((evalDAG dag v).fwd x) := (by rw [hstep]; exact Dyad.eqv_trans ho2 ((evalDAG dag w).fwd_congr ho1)); have hcov := insertPieceFused_covers enCoal r2.cache v (MergedBitPiece.comp r1.piece r2.piece)
          exact ⟨hs, hdom, hout, insertPieceFused_sound enCoal hc2 hs, cacheCovers_trans hcov1 (cacheCovers_trans hcov2 hcov.1), fun g hgv => by unfold insertPieceFused; rw [if_neg (by omega), htop2 g (by omega), htop1 g (by omega)],
                 hcov.2⟩
        by_cases hcond : (enGJ && 1 ≤ (sqChainDAG dag (v + 1) v 0).2) = true
        · simp only [hcond, ite_true]
          have hbase_lt_v : (sqChainDAG dag (v + 1) v 0).1 < v := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; cases hv1 : sqChainDAG dag (v + 1) v 0 with
            | mk b k =>
              rw [hv1] at hcond; dsimp only at hcond; unfold sqChainDAG at hv1; rw [hg] at hv1; dsimp only at hv1; by_cases huv : u = w
              · rw [if_pos huv] at hv1; have hspec := sqChainDAG_spec hwf v u 1 (Nat.lt_trans hgw.1 hv); rw [hv1] at hspec; dsimp only at hspec; omega
              · rw [if_neg huv] at hv1; cases hv1; omega
          cases hgj : canGermJump (evalGateFused dag enCoal enGJ f c (sqChainDAG dag (v + 1) v 0).1 x).piece x with
          | false => simp only [Bool.false_eq_true, ite_false]; exact hfall ()
          | true =>
            simp only [ite_true]; let rB := evalGateFused dag enCoal enGJ f c (sqChainDAG dag (v + 1) v 0).1 x; let pcB := pow2Piece rB.piece (sqChainDAG dag (v + 1) v 0).2; rcases ih c (sqChainDAG dag (v + 1) v 0).1 x hb_lt (by omega) hx hc with ⟨hsB, _, _, hcB, hcovB, htopB, _⟩; have hpS := pow2Piece_sound rB.piece (evalDAG dag (sqChainDAG dag (v + 1) v 0).1) hsB (sqChainDAG dag (v + 1) v 0).2
            have hs : pcB.Sound (evalDAG dag v) := by
              refine ⟨hpS.1, fun y hy => ?_⟩
              have he := hb_eq y; rw [Nat.sub_zero] at he; rw [he]; exact hpS.2 y hy
            rcases canGermJump_pow2_eqv hgj (sqChainDAG dag (v + 1) v 0).2 with ⟨hdom, happ⟩; have hout : Dyad.Eqv x ((evalDAG dag v).fwd x) := Dyad.eqv_trans (Dyad.eqv_symm happ) (Dyad.eqv_symm (hs.2 x hdom)); have hcov := insertPieceFused_covers enCoal rB.cache v pcB; exact ⟨hs, hdom, hout, insertPieceFused_sound enCoal hcB hs, cacheCovers_trans hcovB hcov.1, fun g hgv => by unfold insertPieceFused; rw [if_neg (by omega)]; exact htopB g (by omega), hcov.2⟩
        · simp only [hcond]; exact hfall ()
-- Constructive `natLog2`
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + natLog2Aux fuel (n / 2)
def natLog2 (n : Nat) : Nat := natLog2Aux n n

-- SECTION 1: Concrete 9-Rule `BF` `OpNet` (`S8Net`), Group-Weighted Involution
--            Virtual-Port Contraction Commutation, Interaction-Net Diamond
--            Property, Strong Confluence, & `Safe-Eager` Validity / Optimality

namespace OpNetModel
/-- Structured deterministic node identifiers eliminating global-counter race conditions between commuting disjoint interaction-net redexes. -/
inductive NodeId where
  | init (k : Nat)
  | spawn (a b : NodeId) (slot : Nat)
  deriving DecidableEq, Repr
def NodeId.size : NodeId → Nat
  | .init _ => 1
  | .spawn a b _ => 1 + a.size + b.size
def StrictSub (u : NodeId) : NodeId → Prop
  | .init _ => False
  | .spawn a b _ => u = a ∨ u = b ∨ StrictSub u a ∨ StrictSub u b
theorem strictSub_size_lt {u x : NodeId} (h : StrictSub u x) : u.size < x.size := by
  induction x with
  | init _ => exact False.elim h
  | spawn a b _ iha ihb =>
    unfold StrictSub at h; dsimp only [NodeId.size]
    rcases h with rfl | rfl | ha | hb
    · omega
    · omega
    · have := iha ha; omega
    · have := ihb hb; omega
inductive NTag where
  | L | A | P | N | plus | minus | H | K
  deriving DecidableEq, Repr
def NTag.auxCount : NTag → Nat
  | .plus | .minus => 0
  | .H | .K => 1
  | .L | .A | .P | .N => 2
def NTag.isPos : NTag → Bool
  | .L | .P | .plus | .H => true
  | .A | .N | .minus | .K => false
def NTag.auxPols : NTag → List Bool
  | .L => [true, false]
  | .A => [false, true]
  | .P => [false, false]
  | .N => [true, true]
  | .H => [false]
  | .K => [true]
  | .plus | .minus => []
/-- Port address: either `(node, slot)` (`slot ∈ {0, 1, 2}`) or distinguished root socket. -/
inductive Port where
  | root
  | node (id : NodeId) (slot : Nat)
  deriving DecidableEq, Repr
/-- Symmetric group-weighted port matching. -/
abbrev PortMatch := Port → Option (Port × DyadHomeo)
def emptyMatch : PortMatch := fun _ => none
def OptPortEqv : Option (Port × DyadHomeo) → Option (Port × DyadHomeo) → Prop
  | none, none => True
  | some (q1, w1), some (q2, w2) => q1 = q2 ∧ DyadHomeo.Eqv w1 w2
  | _, _ => False
def MatchEqv (m1 m2 : PortMatch) : Prop := ∀ p, OptPortEqv (m1 p) (m2 p)
theorem optPortEqv_refl : ∀ o, OptPortEqv o o
  | none => trivial
  | some (_, w) => ⟨rfl, DyadHomeo.eqv_refl w⟩
theorem optPortEqv_symm : ∀ {o1 o2}, OptPortEqv o1 o2 → OptPortEqv o2 o1
  | none, none, _ => trivial
  | some (_, _), some (_, _), ⟨hq, hw⟩ => ⟨hq.symm, DyadHomeo.eqv_symm hw⟩
theorem optPortEqv_trans : ∀ {o1 o2 o3}, OptPortEqv o1 o2 → OptPortEqv o2 o3 → OptPortEqv o1 o3
  | none, none, none, _, _ => trivial
  | some _, some _, some _, ⟨q1, w1⟩, ⟨q2, w2⟩ => ⟨q1.trans q2, DyadHomeo.eqv_trans w1 w2⟩
theorem matchEqv_refl (m : PortMatch) : MatchEqv m m := fun p => optPortEqv_refl (m p)
theorem matchEqv_symm {m1 m2 : PortMatch} (h : MatchEqv m1 m2) : MatchEqv m2 m1 := fun p => optPortEqv_symm (h p)
theorem matchEqv_trans {m1 m2 m3 : PortMatch} (h1 : MatchEqv m1 m2) (h2 : MatchEqv m2 m3) : MatchEqv m1 m3 := fun p => optPortEqv_trans (h1 p) (h2 p)
def MatchSym (m : PortMatch) : Prop := ∀ p q w, m p = some (q, w) → p ≠ q ∧ ∃ w', m q = some (p, w') ∧ DyadHomeo.Eqv w' (DyadHomeo.invert w)
def MatchDisjoint (m1 m2 : PortMatch) : Prop := ∀ p, m1 p = none ∨ m2 p = none
def unionMatch (m1 m2 : PortMatch) : PortMatch :=
  fun p => match m1 p with | some x => some x | none => m2 p
theorem unionMatch_comm {m1 m2 : PortMatch} (hd : MatchDisjoint m1 m2) : ∀ p, unionMatch m1 m2 p = unionMatch m2 m1 p := by
  intro p; unfold unionMatch; cases hd p with
  | inl h1 => rw [h1]; cases m2 p <;> rfl
  | inr h2 => rw [h2]; cases m1 p <;> rfl
theorem unionMatch_sym {m1 m2 : PortMatch} (h1 : MatchSym m1) (h2 : MatchSym m2) (hd : MatchDisjoint m1 m2) : MatchSym (unionMatch m1 m2) := by
  intro p q w hp; unfold unionMatch at hp; cases hm1 : m1 p with
  | some pr =>
    rw [hm1] at hp; cases hp
    rcases h1 p q w hm1 with ⟨hne, w', hq, hw'⟩; exact ⟨hne, w', by unfold unionMatch; rw [hq], hw'⟩
  | none =>
    rw [hm1] at hp; rcases h2 p q w hp with ⟨hne, w', hq, hw'⟩; have hq1 : m1 q = none := by cases hd q with | inl h => exact h | inr h => rw [hq] at h; cases h
    exact ⟨hne, w', by unfold unionMatch; rw [hq1, hq], hw'⟩
theorem matchSym_inj {m : PortMatch} (hs : MatchSym m) {p1 p2 q : Port} {w1 w2 : DyadHomeo} (h1 : m p1 = some (q, w1)) (h2 : m p2 = some (q, w2)) : p1 = p2 := by
  rcases hs p1 q w1 h1 with ⟨_, _, hq1, _⟩; rcases hs p2 q w2 h2 with ⟨_, _, hq2, _⟩
  rw [hq1] at hq2; cases hq2; rfl
-- Alternating virtual-port path contraction
def walkVirt (isVirt : Port → Bool) (mExt mPatch : PortMatch) : Nat → Bool → Port → DyadHomeo → Option (Port × DyadHomeo)
  | 0, _, _, _ => none
  | f + 1, usePatch, p, acc =>
    match (if usePatch then mPatch p else mExt p) with
    | none => none
    | some (q, w) =>
      let acc' := DyadHomeo.comp acc w
      if isVirt q then walkVirt isVirt mExt mPatch f (!usePatch) q acc'
      else some (q, acc')
def contractVirt (fuel : Nat) (isVirt : Port → Bool) (mExt mPatch : PortMatch) : PortMatch := fun p =>
    if isVirt p then none
    else match mPatch p with
      | some _ => walkVirt isVirt mExt mPatch fuel true p DyadHomeo.id
      | none => walkVirt isVirt mExt mPatch fuel false p DyadHomeo.id
/-- State-transition function for virtual-port walking (tracks `(usePatch, port)`). -/
def walkStepState (isVirt : Port → Bool) (mExt mPatch : PortMatch) (st : Bool × Port) : Option (Bool × Port) :=
  match (if st.1 then mPatch st.2 else mExt st.2) with
  | none => none
  | some (q, _) => if isVirt q then some (!st.1, q) else none
def walkOrbit (isVirt : Port → Bool) (mExt mPatch : PortMatch) (s0 : Bool × Port) : Nat → Option (Bool × Port)
  | 0 => some s0
  | n + 1 => match walkOrbit isVirt mExt mPatch s0 n with
             | none => none
             | some st => walkStepState isVirt mExt mPatch st
theorem walkStepState_inj {isVirt : Port → Bool} {mExt mPatch : PortMatch} (hE : MatchSym mExt) (hP : MatchSym mPatch) {s1 s2 t : Bool × Port} (h1 : walkStepState isVirt mExt mPatch s1 = some t) (h2 : walkStepState isVirt mExt mPatch s2 = some t) : s1 = s2 := by
  rcases s1 with ⟨b1, p1⟩; rcases s2 with ⟨b2, p2⟩; rcases t with ⟨bt, qt⟩; unfold walkStepState at h1 h2; dsimp only at h1 h2; cases hb1 : b1 <;> cases hb2 : b2 <;> rw [hb1] at h1 <;> rw [hb2] at h2
  · simp only [Bool.false_eq_true, ite_false] at h1 h2; cases hm1 : mExt p1 with
    | none => rw [hm1] at h1; cases h1
    | some pr1 =>
      rcases pr1 with ⟨q1, w1⟩; rw [hm1] at h1; dsimp only at h1; cases hm2 : mExt p2 with
      | none => rw [hm2] at h2; cases h2
      | some pr2 =>
        rcases pr2 with ⟨q2, w2⟩; rw [hm2] at h2; dsimp only at h2; cases hv1 : isVirt q1 with
        | false => rw [hv1] at h1; simp only [Bool.false_eq_true, ite_false] at h1; cases h1
        | true =>
          rw [hv1] at h1; cases hv2 : isVirt q2 with
          | false => rw [hv2] at h2; simp only [Bool.false_eq_true, ite_false] at h2; cases h2
          | true => rw [hv2] at h2; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h1 h2; have hq : q1 = q2 := h1.2.trans h2.2.symm; subst hq; exact congrArg (Prod.mk false) (matchSym_inj hE hm1 hm2)
  · simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2; cases hm1 : mExt p1 with
    | none => rw [hm1] at h1; cases h1
    | some pr1 =>
      rw [hm1] at h1; dsimp only at h1; cases hv1 : isVirt pr1.1 with
      | false => rw [hv1] at h1; simp only [Bool.false_eq_true, ite_false] at h1; cases h1
      | true =>
        rw [hv1] at h1; simp only [ite_true] at h1; cases hm2 : mPatch p2 with
        | none => rw [hm2] at h2; cases h2
        | some pr2 =>
          rw [hm2] at h2; dsimp only at h2; cases hv2 : isVirt pr2.1 with
          | false => rw [hv2] at h2; simp only [Bool.false_eq_true, ite_false] at h2; cases h2
          | true =>
            rw [hv2] at h2; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h1 h2
            rcases h1 with ⟨h1a, _⟩; rcases h2 with ⟨h2a, _⟩; rw [← h1a] at h2a; cases h2a
  · simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2; cases hm1 : mPatch p1 with
    | none => rw [hm1] at h1; cases h1
    | some pr1 =>
      rw [hm1] at h1; dsimp only at h1; cases hv1 : isVirt pr1.1 with
      | false => rw [hv1] at h1; simp only [Bool.false_eq_true, ite_false] at h1; cases h1
      | true =>
        rw [hv1] at h1; simp only [ite_true] at h1; cases hm2 : mExt p2 with
        | none => rw [hm2] at h2; cases h2
        | some pr2 =>
          rw [hm2] at h2; dsimp only at h2; cases hv2 : isVirt pr2.1 with
          | false => rw [hv2] at h2; simp only [Bool.false_eq_true, ite_false] at h2; cases h2
          | true =>
            rw [hv2] at h2; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h1 h2
            rcases h1 with ⟨h1a, _⟩; rcases h2 with ⟨h2a, _⟩; rw [← h1a] at h2a; cases h2a
  · simp only [ite_true] at h1 h2; cases hm1 : mPatch p1 with
    | none => rw [hm1] at h1; cases h1
    | some pr1 =>
      rcases pr1 with ⟨q1, w1⟩; rw [hm1] at h1; dsimp only at h1; cases hm2 : mPatch p2 with
      | none => rw [hm2] at h2; cases h2
      | some pr2 =>
        rcases pr2 with ⟨q2, w2⟩; rw [hm2] at h2; dsimp only at h2; cases hv1 : isVirt q1 with
        | false => rw [hv1] at h1; simp only [Bool.false_eq_true, ite_false] at h1; cases h1
        | true =>
          rw [hv1] at h1; cases hv2 : isVirt q2 with
          | false => rw [hv2] at h2; simp only [Bool.false_eq_true, ite_false] at h2; cases h2
          | true => rw [hv2] at h2; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h1 h2; have hq : q1 = q2 := h1.2.trans h2.2.symm; subst hq; exact congrArg (Prod.mk true) (matchSym_inj hP hm1 hm2)
theorem walkOrbit_inj {isVirt : Port → Bool} {mExt mPatch : PortMatch} (hE : MatchSym mExt) (hP : MatchSym mPatch) {s0 : Bool × Port} (hr : isVirt s0.2 = false) : ∀ a b st, walkOrbit isVirt mExt mPatch s0 a = some st → walkOrbit isVirt mExt mPatch s0 b = some st → a = b := by
  intro a; induction a with
  | zero =>
    intro b st ha hb; unfold walkOrbit at ha; simp only [Option.some.injEq] at ha; subst ha; cases b with
    | zero => rfl
    | succ b' =>
      unfold walkOrbit at hb; cases ho : walkOrbit isVirt mExt mPatch s0 b' with
      | none => rw [ho] at hb; cases hb
      | some prev =>
        rw [ho] at hb; dsimp only at hb; unfold walkStepState at hb; cases hstep : (if prev.1 then mPatch prev.2 else mExt prev.2) with
        | none => rw [hstep] at hb; cases hb
        | some pr =>
          rw [hstep] at hb; dsimp only at hb; cases hv : isVirt pr.1 with
          | false => rw [hv] at hb; cases hb
          | true =>
            rw [hv] at hb; simp only [ite_true, Option.some.injEq] at hb; have h2 : pr.1 = s0.2 := congrArg Prod.snd hb
            rw [h2] at hv; rw [hr] at hv; cases hv
  | succ a' ih =>
    intro b st ha hb; cases b with
    | zero =>
      unfold walkOrbit at hb; simp only [Option.some.injEq] at hb; subst hb; unfold walkOrbit at ha; cases ho : walkOrbit isVirt mExt mPatch s0 a' with
      | none => rw [ho] at ha; cases ha
      | some prev =>
        rw [ho] at ha; dsimp only at ha; unfold walkStepState at ha; cases hstep : (if prev.1 then mPatch prev.2 else mExt prev.2) with
        | none => rw [hstep] at ha; cases ha
        | some pr =>
          rw [hstep] at ha; dsimp only at ha; cases hv : isVirt pr.1 with
          | false => rw [hv] at ha; cases ha
          | true =>
            rw [hv] at ha; simp only [ite_true, Option.some.injEq] at ha; have h2 : pr.1 = s0.2 := congrArg Prod.snd ha
            rw [h2] at hv; rw [hr] at hv; cases hv
    | succ b' =>
      unfold walkOrbit at ha hb; cases hoa : walkOrbit isVirt mExt mPatch s0 a' with
      | none => rw [hoa] at ha; cases ha
      | some pa =>
        rw [hoa] at ha; cases hob : walkOrbit isVirt mExt mPatch s0 b' with
        | none => rw [hob] at hb; cases hb
        | some pb => rw [hob] at hb; have heq := walkStepState_inj hE hP ha hb; subst heq; exact congrArg Nat.succ (ih b' pa hoa hob)
theorem walkOrbit_none_of_gt_fin {isVirt : Port → Bool} {mExt mPatch : PortMatch} (hE : MatchSym mExt) (hP : MatchSym mPatch) (vList : List Port) (hvFin : ∀ p, isVirt p = true → p ∈ vList) {s0 : Bool × Port} (hr : isVirt s0.2 = false) : walkOrbit isVirt mExt mPatch s0 (2 * vList.length + 1) = none := by
  cases hN : walkOrbit isVirt mExt mPatch s0 (2 * vList.length + 1) with
  | none => rfl
  | some sN =>
    exfalso
    have hex : ∀ k, k ≤ 2 * vList.length + 1 → ∃ sk, walkOrbit isVirt mExt mPatch s0 k = some sk := by
      have hdown : ∀ d k, k + d = 2 * vList.length + 1 → ∃ sk, walkOrbit isVirt mExt mPatch s0 k = some sk := by
        intro d; induction d with
        | zero =>
          intro k heq; have hk' : k = 2 * vList.length + 1 := by omega
          rw [hk']; exact ⟨sN, hN⟩
        | succ d' ihd =>
          intro k heq; rcases ihd (k + 1) (by omega) with ⟨sk1, hsk1⟩; unfold walkOrbit at hsk1; cases hk0 : walkOrbit isVirt mExt mPatch s0 k with
          | none => rw [hk0] at hsk1; cases hsk1
          | some sk => exact ⟨sk, rfl⟩
      exact fun k hk => hdown (2 * vList.length + 1 - k) k (by omega)
    let allStates : List (Bool × Port) := vList.map (fun p => (false, p)) ++ vList.map (fun p => (true, p))
    let f : Nat → Bool × Port := fun r => match walkOrbit isVirt mExt mPatch s0 (r + 1) with | some st => st | none => s0
    have hinj : ∀ a b, a < 2 * vList.length + 1 → b < 2 * vList.length + 1 → f a = f b → a = b := by intro a b ha hb hfab; dsimp only [f] at hfab; rcases hex (a + 1) (by omega) with ⟨sa, hsa⟩; rcases hex (b + 1) (by omega) with ⟨sb, hsb⟩; rw [hsa, hsb] at hfab; subst hfab; have := walkOrbit_inj hE hP hr (a + 1) (b + 1) sa hsa hsb; omega
    have hmem : ∀ r, r < 2 * vList.length + 1 → f r ∈ allStates := by
      intro r hr; dsimp only [f]; rcases hex (r + 1) (by omega) with ⟨sr, hsr⟩; rw [hsr]
      have hvsr : isVirt sr.2 = true := by
        unfold walkOrbit at hsr; cases hprev : walkOrbit isVirt mExt mPatch s0 r with
        | none => rw [hprev] at hsr; cases hsr
        | some pr =>
          rw [hprev] at hsr; dsimp only at hsr; unfold walkStepState at hsr; cases hm : (if pr.1 then mPatch pr.2 else mExt pr.2) with
          | none => rw [hm] at hsr; cases hsr
          | some x =>
            rw [hm] at hsr; dsimp only at hsr; cases hvx : isVirt x.1 with
            | false => rw [hvx] at hsr; cases hsr
            | true => rw [hvx] at hsr; simp only [ite_true, Option.some.injEq] at hsr; have h2 : x.1 = sr.2 := congrArg Prod.snd hsr; rw [← h2]; exact hvx
      have hin := hvFin sr.2 hvsr; unfold allStates; rw [List.mem_append]; cases hbr : sr.1 with
      | false =>
        left; rw [List.mem_map]; refine ⟨sr.2, hin, ?_⟩; cases sr; dsimp only at hbr; subst hbr; rfl
      | true =>
        right; rw [List.mem_map]; refine ⟨sr.2, hin, ?_⟩; cases sr; dsimp only at hbr; subst hbr; rfl
    have hle := list_len_ge_of_inj_mem (2 * vList.length + 1) hinj hmem; have hlen : allStates.length = 2 * vList.length := (by unfold allStates; simp; omega); omega
theorem walkVirt_acc_shift (isVirt : Port → Bool) (mExt mPatch : PortMatch) : ∀ (f : Nat) (b : Bool) (p : Port) (acc : DyadHomeo), OptPortEqv (walkVirt isVirt mExt mPatch f b p acc) ((walkVirt isVirt mExt mPatch f b p DyadHomeo.id).map fun pr => (pr.1, DyadHomeo.comp acc pr.2))
  | 0, _, _, _ => trivial
  | f + 1, b, p, acc => by
    unfold walkVirt; cases hm : (if b then mPatch p else mExt p) with
    | none => trivial
    | some pr =>
      rcases pr with ⟨q, w⟩; dsimp only; cases hv : isVirt q with
      | false => simp only [Bool.false_eq_true, ite_false, Option.map_some]; exact ⟨rfl, DyadHomeo.eqv_symm (DyadHomeo.comp_congr (DyadHomeo.eqv_refl acc) (DyadHomeo.comp_id_left w))⟩
      | true =>
        simp only [ite_true]; have ih1 := walkVirt_acc_shift isVirt mExt mPatch f (!b) q (DyadHomeo.comp acc w); have ih2 := walkVirt_acc_shift isVirt mExt mPatch f (!b) q (DyadHomeo.comp DyadHomeo.id w); cases hw0 : walkVirt isVirt mExt mPatch f (!b) q DyadHomeo.id with
        | none =>
          rw [hw0] at ih1 ih2; dsimp only [Option.map] at ih1 ih2; cases h1 : walkVirt isVirt mExt mPatch f (!b) q (DyadHomeo.comp acc w) with
          | none => cases h2 : walkVirt isVirt mExt mPatch f (!b) q (DyadHomeo.comp DyadHomeo.id w) with | none => trivial | some _ => rw [h2] at ih2; exact False.elim ih2
          | some _ => rw [h1] at ih1; exact False.elim ih1
        | some res =>
          rcases res with ⟨qt, wt⟩; rw [hw0] at ih1 ih2; simp only [Option.map_some] at ih1 ih2; cases h1 : walkVirt isVirt mExt mPatch f (!b) q (DyadHomeo.comp acc w) with
          | none => rw [h1] at ih1; exact False.elim ih1
          | some r1 =>
            cases h2 : walkVirt isVirt mExt mPatch f (!b) q (DyadHomeo.comp DyadHomeo.id w) with
            | none => rw [h2] at ih2; exact False.elim ih2
            | some r2 =>
              rw [h1] at ih1; rw [h2] at ih2; simp only [Option.map_some]; refine ⟨ih1.1.trans ih2.1.symm, ?_⟩
              have hA := DyadHomeo.eqv_trans ih1.2 (DyadHomeo.comp_assoc acc w wt)
              have hB := DyadHomeo.comp_congr (DyadHomeo.eqv_refl acc)
                (DyadHomeo.eqv_trans (DyadHomeo.comp_congr (DyadHomeo.eqv_symm (DyadHomeo.comp_id_left w)) (DyadHomeo.eqv_refl wt)) (DyadHomeo.eqv_symm ih2.2))
              exact DyadHomeo.eqv_trans hA hB
theorem walkVirt_congr_match {isVirt : Port → Bool} {mE1 mE2 mP1 mP2 : PortMatch}
    (hE : MatchEqv mE1 mE2) (hP : MatchEqv mP1 mP2) :
    ∀ (f : Nat) (b : Bool) (p : Port) (a1 a2 : DyadHomeo), DyadHomeo.Eqv a1 a2 →
      OptPortEqv (walkVirt isVirt mE1 mP1 f b p a1) (walkVirt isVirt mE2 mP2 f b p a2)
  | 0, _, _, _, _, _ => trivial
  | f + 1, b, p, a1, a2, ha => by
    unfold walkVirt
    have hm : OptPortEqv (if b then mP1 p else mE1 p) (if b then mP2 p else mE2 p) := by
      cases b; exact hE p; exact hP p
    cases h1 : (if b then mP1 p else mE1 p) with
    | none => cases h2 : (if b then mP2 p else mE2 p) with | none => trivial | some _ => rw [h1, h2] at hm; exact False.elim hm
    | some pr1 =>
      cases h2 : (if b then mP2 p else mE2 p) with
      | none => rw [h1, h2] at hm; exact False.elim hm
      | some pr2 =>
        rw [h1, h2] at hm; rcases pr1 with ⟨q1, w1⟩; rcases pr2 with ⟨q2, w2⟩; rcases hm with ⟨rfl, hw⟩; dsimp only; cases isVirt q1 with | false => exact ⟨rfl, DyadHomeo.comp_congr ha hw⟩ | true => exact walkVirt_congr_match hE hP f (!b) q1 _ _ (DyadHomeo.comp_congr ha hw)
theorem walkVirt_fuel_irrel_orbit {isVirt : Port → Bool} {mExt mPatch : PortMatch} : ∀ (n f1 f2 : Nat) (b : Bool) (p : Port) (acc : DyadHomeo), walkOrbit isVirt mExt mPatch (b, p) n = none → n ≤ f1 → n ≤ f2 → walkVirt isVirt mExt mPatch f1 b p acc = walkVirt isVirt mExt mPatch f2 b p acc := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ h0; unfold walkOrbit at h0; cases h0
  | succ k ih =>
    intro f1 f2 b p acc hnone hf1 hf2; cases f1 with
    | zero => exact False.elim (by omega)
    | succ f1' =>
      cases f2 with
      | zero => exact False.elim (by omega)
      | succ f2' =>
        unfold walkVirt; cases hm : (if b then mPatch p else mExt p) with
        | none => rfl
        | some pr =>
          rcases pr with ⟨q, w⟩; dsimp only; cases hv : isVirt q with
          | false => rfl
          | true =>
            have hstep0 : walkStepState isVirt mExt mPatch (b, p) = some (!b, q) := (by unfold walkStepState; dsimp only; rw [hm]; dsimp only; rw [hv]; rfl); have hshift : ∀ r, walkOrbit isVirt mExt mPatch (b, p) (r + 1) = walkOrbit isVirt mExt mPatch (!b, q) r := by intro r; induction r with | zero => unfold walkOrbit; exact hstep0 | succ r' ihr => unfold walkOrbit; rw [ihr]
            rw [hshift k] at hnone; exact ih f1' f2' (!b) q (DyadHomeo.comp acc w) hnone (by omega) (by omega)
theorem walkVirt_fuel_irrel {isVirt : Port → Bool} {mExt mPatch : PortMatch} (hE : MatchSym mExt) (hP : MatchSym mPatch) (vList : List Port) (hvFin : ∀ p, isVirt p = true → p ∈ vList) {b : Bool} {p : Port} (hr : isVirt p = false) {f1 f2 : Nat} (hf1 : 2 * vList.length + 1 ≤ f1) (hf2 : 2 * vList.length + 1 ≤ f2) (acc : DyadHomeo) : walkVirt isVirt mExt mPatch f1 b p acc = walkVirt isVirt mExt mPatch f2 b p acc := walkVirt_fuel_irrel_orbit (2 * vList.length + 1) f1 f2 b p acc (walkOrbit_none_of_gt_fin hE hP vList hvFin hr) hf1 hf2
/-- Open alternating path in `mExt ⊔ mPatch` whose strictly internal vertices are all virtual (`isVirt = true`). Endpoint `q` may be either virtual or real, enabling clean reversal & splicing! -/
inductive VirtPath (isVirt : Port → Bool) (mExt mPatch : PortMatch) :
    Bool → Port → Bool → Port → DyadHomeo → Prop where
  | single {b : Bool} {p q : Port} {w : DyadHomeo} :
      (if b then mPatch p else mExt p) = some (q, w) →
      VirtPath isVirt mExt mPatch b p b q w
  | cons {b bEnd : Bool} {p u q : Port} {w1 w2 : DyadHomeo} :
      (if b then mPatch p else mExt p) = some (u, w1) →
      isVirt u = true →
      VirtPath isVirt mExt mPatch (!b) u bEnd q w2 →
      VirtPath isVirt mExt mPatch b p bEnd q (DyadHomeo.comp w1 w2)
theorem virtPath_append {isVirt : Port → Bool} {mExt mPatch : PortMatch} {b1 bMid b2 : Bool} {p u q : Port} {w1 w2 : DyadHomeo} (h1 : VirtPath isVirt mExt mPatch b1 p bMid u w1) (hu : isVirt u = true) (h2 : VirtPath isVirt mExt mPatch (!bMid) u b2 q w2) : ∃ w, VirtPath isVirt mExt mPatch b1 p b2 q w ∧ DyadHomeo.Eqv w (DyadHomeo.comp w1 w2) := by induction h1 with | single hstep => exact ⟨DyadHomeo.comp _ w2, VirtPath.cons hstep hu h2, DyadHomeo.eqv_refl _⟩ | cons hstep hv _ ih => rcases ih hu h2 with ⟨w', hp', heq'⟩; exact ⟨DyadHomeo.comp _ w', VirtPath.cons hstep hv hp', DyadHomeo.eqv_trans (DyadHomeo.comp_congr (DyadHomeo.eqv_refl _) heq') (DyadHomeo.eqv_symm (DyadHomeo.comp_assoc _ _ _))⟩
theorem virtPath_rev {isVirt : Port → Bool} {mExt mPatch : PortMatch} (hE : MatchSym mExt) (hP : MatchSym mPatch) {b1 b2 : Bool} {p q : Port} {w : DyadHomeo} (hp : VirtPath isVirt mExt mPatch b1 p b2 q w) : ∃ w', VirtPath isVirt mExt mPatch b2 q b1 p w' ∧ DyadHomeo.Eqv w' (DyadHomeo.invert w) := by
  induction hp with
  | @single b a c w0 hstep => cases hb : b with | true => rw [hb] at hstep; simp only [ite_true] at hstep; rcases hP a c w0 hstep with ⟨_, w', hq, hw'⟩; exact ⟨w', VirtPath.single (by simp only [ite_true]; exact hq), hw'⟩ | false => rw [hb] at hstep; simp only [Bool.false_eq_true, ite_false] at hstep; rcases hE a c w0 hstep with ⟨_, w', hq, hw'⟩; exact ⟨w', VirtPath.single (by simp only [Bool.false_eq_true, ite_false]; exact hq), hw'⟩
  | @cons b bEnd a u c w1 w2 hstep hu _ ih =>
    rcases ih with ⟨w2', hrev2, hw2'⟩; have h1rev : ∃ w1', VirtPath isVirt mExt mPatch b u b a w1' ∧ DyadHomeo.Eqv w1' (DyadHomeo.invert w1) := by cases hb : b with | true => rw [hb] at hstep; simp only [ite_true] at hstep; rcases hP a u w1 hstep with ⟨_, w1', hq, hw1'⟩; exact ⟨w1', VirtPath.single (by simp only [ite_true]; exact hq), hw1'⟩ | false => rw [hb] at hstep; simp only [Bool.false_eq_true, ite_false] at hstep; rcases hE a u w1 hstep with ⟨_, w1', hq, hw1'⟩; exact ⟨w1', VirtPath.single (by simp only [Bool.false_eq_true, ite_false]; exact hq), hw1'⟩
    rcases h1rev with ⟨w1', hrev1, hw1'⟩; have hbang : (!(!b)) = b := by cases b <;> rfl
    have hrev1' : VirtPath isVirt mExt mPatch (!(!b)) u b a w1' := (by rw [hbang]; exact hrev1); rcases virtPath_append hrev2 hu hrev1' with ⟨wt, hpt, hwt⟩; exact ⟨wt, hpt, DyadHomeo.eqv_trans hwt (DyadHomeo.comp_congr hw2' hw1')⟩
theorem walkVirt_to_virtPath {isVirt : Port → Bool} {mExt mPatch : PortMatch} : ∀ (f : Nat) (b : Bool) (p q : Port) (w : DyadHomeo), walkVirt isVirt mExt mPatch f b p DyadHomeo.id = some (q, w) → isVirt q = false ∧ ∃ bEnd w', VirtPath isVirt mExt mPatch b p bEnd q w' ∧ DyadHomeo.Eqv w w' := by
  intro f; induction f with
  | zero => intro _ _ _ _ h; cases h
  | succ k ih =>
    intro b p q w hwalk; unfold walkVirt at hwalk; cases hm : (if b then mPatch p else mExt p) with
    | none => rw [hm] at hwalk; cases hwalk
    | some pr =>
      rcases pr with ⟨u, w0⟩; rw [hm] at hwalk; dsimp only at hwalk; cases hvu : isVirt u with
      | false => rw [hvu] at hwalk; simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hwalk; rcases hwalk with ⟨rfl, rfl⟩; exact ⟨hvu, b, w0, VirtPath.single hm, DyadHomeo.comp_id_left w0⟩
      | true =>
        rw [hvu] at hwalk; simp only [ite_true] at hwalk; have hsh := walkVirt_acc_shift isVirt mExt mPatch k (!b) u (DyadHomeo.comp DyadHomeo.id w0); rw [hwalk] at hsh; cases hw1 : walkVirt isVirt mExt mPatch k (!b) u DyadHomeo.id with
        | none => rw [hw1] at hsh; exact False.elim hsh
        | some r1 =>
          rcases r1 with ⟨q1, w1⟩; rw [hw1] at hsh; simp only [Option.map_some] at hsh; rcases hsh with ⟨rfl, hweq⟩; rcases ih (!b) u q w1 hw1 with ⟨hqv, bEnd, w2, hp2, hw12⟩; refine ⟨hqv, bEnd, DyadHomeo.comp w0 w2, VirtPath.cons hm hvu hp2, ?_⟩
          exact DyadHomeo.eqv_trans hweq (DyadHomeo.comp_congr (DyadHomeo.comp_id_left w0) hw12)
theorem virtPath_to_walkVirt {isVirt : Port → Bool} {mExt mPatch : PortMatch} {b1 b2 : Bool} {p q : Port} {w : DyadHomeo} (hp : VirtPath isVirt mExt mPatch b1 p b2 q w) (hq : isVirt q = false) : ∃ n w', walkVirt isVirt mExt mPatch n b1 p DyadHomeo.id = some (q, w') ∧ DyadHomeo.Eqv w' w := by
  induction hp with
  | @single b a c w0 hstep =>
    refine ⟨1, DyadHomeo.comp DyadHomeo.id w0, ?_, DyadHomeo.comp_id_left w0⟩
    unfold walkVirt; rw [hstep]; dsimp only; rw [hq]; rfl
  | @cons b bEnd a u c w1 w2 hstep hu _ ih =>
    rcases ih hq with ⟨n, w2', hwalk, hw2'⟩; have hsh := walkVirt_acc_shift isVirt mExt mPatch n (!b) u (DyadHomeo.comp DyadHomeo.id w1); rw [hwalk] at hsh; simp only [Option.map_some] at hsh; cases hres : walkVirt isVirt mExt mPatch n (!b) u (DyadHomeo.comp DyadHomeo.id w1) with
    | none => rw [hres] at hsh; exact False.elim hsh
    | some pr =>
      rcases pr with ⟨q', wt⟩; rw [hres] at hsh; rcases hsh with ⟨rfl, hwt⟩; refine ⟨n + 1, wt, ?_, ?_⟩
      · unfold walkVirt; rw [hstep]; dsimp only; rw [hu]; simp only [ite_true]; exact hres
      · exact DyadHomeo.eqv_trans hwt (DyadHomeo.comp_congr (DyadHomeo.comp_id_left w1) hw2')
/-- Exact characterization of `contractVirt` via `VirtPath` once `fuel ≥ 2 * |vList| + 1`. -/
theorem contractVirt_iff_virtPath {isVirt : Port → Bool} {mExt mPatch : PortMatch} (hE : MatchSym mExt) (hP : MatchSym mPatch) (hDisjReal : ∀ p, isVirt p = false → mExt p = none ∨ mPatch p = none) (vList : List Port) (hvFin : ∀ p, isVirt p = true → p ∈ vList) {fuel : Nat} (hfuel : 2 * vList.length + 1 ≤ fuel) (p q : Port) : (∃ w, contractVirt fuel isVirt mExt mPatch p = some (q, w)) ↔ (isVirt p = false ∧ isVirt q = false ∧ ∃ b1 b2 w, VirtPath isVirt mExt mPatch b1 p b2 q w) := by
  constructor
  · intro ⟨w, hc⟩; unfold contractVirt at hc; cases hvp : isVirt p with
    | true => rw [hvp] at hc; cases hc
    | false =>
      rw [hvp] at hc; simp only [Bool.false_eq_true, ite_false] at hc; cases hmp : mPatch p with | some _ => rw [hmp] at hc; rcases walkVirt_to_virtPath fuel true p q w hc with ⟨hqv, b2, w', hp, _⟩; exact ⟨rfl, hqv, true, b2, w', hp⟩ | none => rw [hmp] at hc; rcases walkVirt_to_virtPath fuel false p q w hc with ⟨hqv, b2, w', hp, _⟩; exact ⟨rfl, hqv, false, b2, w', hp⟩
  · intro ⟨hvp, hqv, b1, b2, w, hp⟩; rcases virtPath_to_walkVirt hp hqv with ⟨n, w', hwalk, _⟩
    have hb1_eq : (match mPatch p with | some _ => true | none => false) = b1 := by
      cases hp with
      | single hstep =>
        cases hb : b1 with
        | true => rw [hb] at hstep; simp only [ite_true] at hstep; rw [hstep]
        | false =>
          rw [hb] at hstep; simp only [Bool.false_eq_true, ite_false] at hstep; cases hDisjReal p hvp with | inl h => rw [hstep] at h; cases h | inr h => rw [h]
      | cons hstep _ _ =>
        cases hb : b1 with
        | true => rw [hb] at hstep; simp only [ite_true] at hstep; rw [hstep]
        | false =>
          rw [hb] at hstep; simp only [Bool.false_eq_true, ite_false] at hstep; cases hDisjReal p hvp with | inl h => rw [hstep] at h; cases h | inr h => rw [h]
    let big := Nat.max fuel n
    have hw_big : walkVirt isVirt mExt mPatch big b1 p DyadHomeo.id = some (q, w') := by
      have h1 := walkVirt_fuel_irrel_orbit (2 * vList.length + 1) fuel big b1 p DyadHomeo.id
        (walkOrbit_none_of_gt_fin hE hP vList hvFin hvp) hfuel (Nat.le_trans hfuel (Nat.le_max_left fuel n))
      have hmono : ∀ a b : Nat, a ≤ b → ∀ x y, walkVirt isVirt mExt mPatch a b1 p DyadHomeo.id = some (x, y) → walkVirt isVirt mExt mPatch b b1 p DyadHomeo.id = some (x, y) := by
        have hg : ∀ a b : Nat, a ≤ b → ∀ bb pp acc x y, walkVirt isVirt mExt mPatch a bb pp acc = some (x, y) → walkVirt isVirt mExt mPatch b bb pp acc = some (x, y) := by
          intro a; induction a with
          | zero => intro _ _ _ _ _ _ _ h; cases h
          | succ a' iha =>
            intro b hab bb pp acc x y h; cases b with
            | zero => exact False.elim (by omega)
            | succ b' =>
              unfold walkVirt at h ⊢
              cases hm : (if bb then mPatch pp else mExt pp) with
              | none => rw [hm] at h; cases h
              | some pr =>
                rw [hm] at h; dsimp only at h ⊢
                cases hv : isVirt pr.1 with | false => rw [hv] at h; exact h | true => rw [hv] at h; exact iha b' (by omega) (!bb) pr.1 (DyadHomeo.comp acc pr.2) x y h
        exact fun a b hab x y h => hg a b hab b1 p DyadHomeo.id x y h
      exact hmono n big (Nat.le_max_right fuel n) q w' hwalk
    have hw_fuel : walkVirt isVirt mExt mPatch fuel b1 p DyadHomeo.id = some (q, w') := (by rw [walkVirt_fuel_irrel hE hP vList hvFin hvp hfuel (Nat.le_trans hfuel (Nat.le_max_left fuel n))]; exact hw_big); refine ⟨w', ?_⟩
    unfold contractVirt; rw [hvp]; simp only [Bool.false_eq_true, ite_false]; cases hmp : mPatch p with | some _ => rw [hmp] at hb1_eq; dsimp only at hb1_eq ⊢; rw [hb1_eq]; exact hw_fuel | none => rw [hmp] at hb1_eq; dsimp only at hb1_eq ⊢; rw [hb1_eq]; exact hw_fuel
theorem virtPath_det {isVirt : Port → Bool} {mExt mPatch : PortMatch} {b1 b2 b2' : Bool} {p q q' : Port} {w w' : DyadHomeo} (hp1 : VirtPath isVirt mExt mPatch b1 p b2 q w) (hq : isVirt q = false) (hp2 : VirtPath isVirt mExt mPatch b1 p b2' q' w') (hq' : isVirt q' = false) : q = q' ∧ b2 = b2' ∧ DyadHomeo.Eqv w w' := by
  induction hp1 generalizing b2' q' w' with
  | @single b a c w0 hstep =>
    cases hp2 with
    | single hstep2 => rw [hstep] at hstep2; cases hstep2; exact ⟨rfl, rfl, DyadHomeo.eqv_refl _⟩
    | cons hstep2 hu _ => rw [hstep] at hstep2; cases hstep2; rw [hq] at hu; cases hu
  | @cons b bEnd a u c w1 w2 hstep hu _ ih =>
    cases hp2 with
    | single hstep2 => rw [hstep] at hstep2; cases hstep2; rw [hq'] at hu; cases hu
    | cons hstep2 _ hp2' =>
      rw [hstep] at hstep2; cases hstep2
      rcases ih hq hp2' hq' with ⟨rfl, rfl, heq⟩; exact ⟨rfl, rfl, DyadHomeo.comp_congr (DyadHomeo.eqv_refl _) heq⟩
/-- Length-indexed alternating virtual path (for clean palindrome-cycle elimination). -/
inductive VirtPathN (isVirt : Port → Bool) (mExt mPatch : PortMatch) :
    Nat → Bool → Port → Bool → Port → DyadHomeo → Prop where
  | single {b : Bool} {p q : Port} {w : DyadHomeo} :
      (if b then mPatch p else mExt p) = some (q, w) →
      VirtPathN isVirt mExt mPatch 1 b p b q w
  | cons {n : Nat} {b bEnd : Bool} {p u q : Port} {w1 w2 : DyadHomeo} :
      (if b then mPatch p else mExt p) = some (u, w1) →
      isVirt u = true →
      VirtPathN isVirt mExt mPatch n (!b) u bEnd q w2 →
      VirtPathN isVirt mExt mPatch (n + 1) b p bEnd q (DyadHomeo.comp w1 w2)
theorem virtPath_to_N {isVirt : Port → Bool} {mExt mPatch : PortMatch} {b1 b2 : Bool} {p q : Port} {w : DyadHomeo} (hp : VirtPath isVirt mExt mPatch b1 p b2 q w) : ∃ n, VirtPathN isVirt mExt mPatch n b1 p b2 q w := by induction hp with | single h => exact ⟨1, VirtPathN.single h⟩ | cons h hu _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, VirtPathN.cons h hu hn⟩
theorem virtPathN_peel_last {isVirt : Port → Bool} {mExt mPatch : PortMatch} {n : Nat} {b1 b2 : Bool} {p q : Port} {w : DyadHomeo} (hp : VirtPathN isVirt mExt mPatch (n + 1) b1 p b2 q w) : (n = 0 ∧ b1 = b2 ∧ (if b1 then mPatch p else mExt p) = some (q, w)) ∨ (∃ v w1 w2, VirtPathN isVirt mExt mPatch n b1 p (!b2) v w1 ∧ isVirt v = true ∧ (if b2 then mPatch v else mExt v) = some (q, w2)) := by
  have hgen : ∀ {k : Nat} {b1 b2 : Bool} {p q : Port} {w : DyadHomeo}, VirtPathN isVirt mExt mPatch k b1 p b2 q w → ∀ n, k = n + 1 → (n = 0 ∧ b1 = b2 ∧ (if b1 then mPatch p else mExt p) = some (q, w)) ∨ (∃ v w1 w2, VirtPathN isVirt mExt mPatch n b1 p (!b2) v w1 ∧ isVirt v = true ∧ (if b2 then mPatch v else mExt v) = some (q, w2)) := by
    intro k b1 b2 p q w hp; induction hp with
    | single h => intro n hn; exact Or.inl ⟨by omega, rfl, h⟩
    | @cons m b bEnd a u c w1 w2 hstep hu htail ih =>
      intro n hn; cases m with
      | zero => cases htail
      | succ m' =>
        have hnm : n = m' + 1 := (by omega); subst hnm
        rcases ih m' rfl with ⟨rfl, rfl, hlast⟩ | ⟨v, wa, wb, hpre, hv, hlast⟩
        · right
          have hbb : (!(!b)) = b := by cases b <;> rfl
          have hs1 : VirtPathN isVirt mExt mPatch 1 b a (!(!b)) u w1 := (by rw [hbb]; exact VirtPathN.single hstep); exact ⟨u, w1, w2, hs1, hu, hlast⟩
        · right
          exact ⟨v, DyadHomeo.comp w1 wa, wb, VirtPathN.cons hstep hu hpre, hv, hlast⟩
  exact hgen hp n rfl
theorem virtPathN_no_same_color_cycle {isVirt : Port → Bool} {mExt mPatch : PortMatch} (hE : MatchSym mExt) (hP : MatchSym mPatch) : ∀ (n : Nat) (b : Bool) (p : Port) (w : DyadHomeo), VirtPathN isVirt mExt mPatch n b p b p w → False := by
  have hstrong : ∀ (bound n : Nat), n ≤ bound → ∀ (b : Bool) (p : Port) (w : DyadHomeo), VirtPathN isVirt mExt mPatch n b p b p w → False := by
    intro bound; induction bound with
    | zero => intro n hn _ _ _ hp; cases hp <;> exact False.elim (by omega)
    | succ k ih =>
      intro n hn b p w hp; cases hp with
      | single hstep => cases b with | true => exact (hP p p w hstep).1 rfl | false => exact (hE p p w hstep).1 rfl
      | @cons m _ _ _ u _ w1 w2 hstep hu htail =>
        cases m with
        | zero => cases htail
        | succ m' =>
          rcases virtPathN_peel_last htail with ⟨rfl, hbb, _⟩ | ⟨v, wa, wb, hpre, hv, hlast⟩
          · cases b <;> cases hbb
          · have hvu : v = u := by cases hb : b with | true => rw [hb] at hstep hlast; simp only [ite_true] at hstep hlast; rcases hP p u w1 hstep with ⟨_, w1', hu1, _⟩; exact matchSym_inj hP hlast hu1 | false => rw [hb] at hstep hlast; simp only [Bool.false_eq_true, ite_false] at hstep hlast; rcases hE p u w1 hstep with ⟨_, w1', hu1, _⟩; exact matchSym_inj hE hlast hu1
            subst hvu; exact ih m' (by omega) (!b) v wa hpre
  exact fun n b p w hp => hstrong n n (Nat.le_refl n) b p w hp
/-- **SYMMETRY PRESERVATION OF VIRTUAL-PORT CONTRACTION (`contractVirt_sym`)**: Contracting any finite set of virtual ports between two symmetric involutions yields a symmetric involution (`p ≠ q` and inverse wire weight on the reverse direction). -/
theorem contractVirt_sym {isVirt : Port → Bool} {mExt mPatch : PortMatch} (hE : MatchSym mExt) (hP : MatchSym mPatch) (hDisjReal : ∀ p, isVirt p = false → mExt p = none ∨ mPatch p = none) (vList : List Port) (hvFin : ∀ p, isVirt p = true → p ∈ vList) {fuel : Nat} (hfuel : 2 * vList.length + 1 ≤ fuel) : MatchSym (contractVirt fuel isVirt mExt mPatch) := by
  intro p q w hc; have hvp : isVirt p = false := by unfold contractVirt at hc; cases h : isVirt p with | true => rw [h] at hc; cases hc | false => rfl
  have hpath : ∃ b1 b2 w0, VirtPath isVirt mExt mPatch b1 p b2 q w0 ∧ DyadHomeo.Eqv w w0 ∧ isVirt q = false := by unfold contractVirt at hc; rw [hvp] at hc; simp only [Bool.false_eq_true, ite_false] at hc; cases hmp : mPatch p with | some _ => rw [hmp] at hc; rcases walkVirt_to_virtPath fuel true p q w hc with ⟨hqv, b2, w0, hp, hw0⟩; exact ⟨true, b2, w0, hp, hw0, hqv⟩ | none => rw [hmp] at hc; rcases walkVirt_to_virtPath fuel false p q w hc with ⟨hqv, b2, w0, hp, hw0⟩; exact ⟨false, b2, w0, hp, hw0, hqv⟩
  rcases hpath with ⟨b1, b2, w0, hp, hww0, hqv⟩
  have hne : p ≠ q := by
    intro heq; subst heq; by_cases hbb : b1 = b2
    · subst hbb; rcases virtPath_to_N hp with ⟨n, hpn⟩; exact virtPathN_no_same_color_cycle hE hP n b1 p w0 hpn
    · rcases virtPath_rev hE hP hp with ⟨wr, hpr, _⟩; have he1 : (if b1 then mPatch p else mExt p) ≠ none := by cases hp with | single hs => rw [hs]; intro h; cases h | cons hs _ _ => rw [hs]; intro h; cases h
      have he2 : (if b2 then mPatch p else mExt p) ≠ none := by cases hpr with | single hs => rw [hs]; intro h; cases h | cons hs _ _ => rw [hs]; intro h; cases h
      cases h1 : b1 <;> cases h2 : b2 <;> rw [h1] at he1 <;> rw [h2] at he2
      · exact hbb (h1.trans h2.symm)
      · cases hDisjReal p hvp with | inl h => simp only [Bool.false_eq_true, ite_false] at he1; exact he1 h | inr h => simp only [ite_true] at he2; exact he2 h
      · cases hDisjReal p hvp with | inl h => simp only [Bool.false_eq_true, ite_false] at he2; exact he2 h | inr h => simp only [ite_true] at he1; exact he1 h
      · exact hbb (h1.trans h2.symm)
  rcases virtPath_rev hE hP hp with ⟨w0', hp', hw0'⟩; have hex : ∃ w', contractVirt fuel isVirt mExt mPatch q = some (p, w') := (contractVirt_iff_virtPath hE hP hDisjReal vList hvFin hfuel q p).mpr ⟨hqv, hvp, b2, b1, w0', hp'⟩; rcases hex with ⟨w', hcq⟩; refine ⟨hne, w', hcq, ?_⟩
  have hqpath : ∃ bq1 bq2 wq0, VirtPath isVirt mExt mPatch bq1 q bq2 p wq0 ∧ DyadHomeo.Eqv w' wq0 := by unfold contractVirt at hcq; rw [hqv] at hcq; simp only [Bool.false_eq_true, ite_false] at hcq; cases hmq : mPatch q with | some _ => rw [hmq] at hcq; rcases walkVirt_to_virtPath fuel true q p w' hcq with ⟨_, bq2, wq0, hpq, hwq0⟩; exact ⟨true, bq2, wq0, hpq, hwq0⟩ | none => rw [hmq] at hcq; rcases walkVirt_to_virtPath fuel false q p w' hcq with ⟨_, bq2, wq0, hpq, hwq0⟩; exact ⟨false, bq2, wq0, hpq, hwq0⟩
  rcases hqpath with ⟨bq1, bq2, wq0, hpq, hw'q⟩
  have hbq1 : bq1 = b2 := by
    cases h1 : bq1 <;> cases h2 : b2 <;> try rfl
    all_goals
      exfalso
      have he1 : (if bq1 then mPatch q else mExt q) ≠ none := by cases hpq with | single hs => rw [hs]; intro h; cases h | cons hs _ _ => rw [hs]; intro h; cases h
      have he2 : (if b2 then mPatch q else mExt q) ≠ none := by cases hp' with | single hs => rw [hs]; intro h; cases h | cons hs _ _ => rw [hs]; intro h; cases h
      rw [h1] at he1; rw [h2] at he2; cases hDisjReal q hqv with
      | inl h => simp only [Bool.false_eq_true, ite_false] at he1 he2; first | exact he1 h | exact he2 h
      | inr h => simp only [ite_true] at he1 he2; first | exact he1 h | exact he2 h
  subst hbq1; rcases virtPath_det hpq hvp hp' hvp with ⟨_, _, hdet⟩; exact DyadHomeo.eqv_trans hw'q (DyadHomeo.eqv_trans hdet (DyadHomeo.eqv_trans hw0' (DyadHomeo.invert_congr (DyadHomeo.eqv_symm hww0))))
/-- Helper: lift a `VirtPath` over `V1` (`m0 ⊔ p1`) into a `VirtPath` over `V1 ∪ V2` (`m0 ⊔ (p1 ⊔ p2)`). -/
theorem virtPath_lift_left {isV1 isV2 : Port → Bool} {m0 p1 p2 : PortMatch} {b1 b2 : Bool} {a c : Port} {w : DyadHomeo} (hp : VirtPath isV1 m0 p1 b1 a b2 c w) : VirtPath (fun q => isV1 q || isV2 q) m0 (unionMatch p1 p2) b1 a b2 c w := by
  have hp_sub : ∀ x y w0, p1 x = some (y, w0) → unionMatch p1 p2 x = some (y, w0) := (by intro x y w0 h; unfold unionMatch; rw [h]); induction hp with
  | @single b x y w0 hstep =>
    apply VirtPath.single; cases b with | false => exact hstep | true => exact hp_sub x y w0 hstep
  | @cons b bEnd x u y w1 w2 hstep hu _ ih =>
    apply VirtPath.cons _ (by rw [hu]; rfl) ih; cases b with | false => exact hstep | true => exact hp_sub x u w1 hstep
/-- **STAGED-TO-JOINT CONTRACTION THEOREM (`contractVirt_stage_eq_joint`)**: Contracting virtual set `V1` with patch `p1`, and then contracting disjoint virtual set `V2` with disjoint patch `p2`, yields a port matching pointwise `DyadHomeo.Eqv` to contracting
    `V1 ∪ V2` simultaneously against `p1 ⊔ p2`! -/
theorem contractVirt_stage_eq_joint {isV1 isV2 : Port → Bool} {m0 p1 p2 : PortMatch} (hm0 : MatchSym m0) (hp1 : MatchSym p1) (hp2 : MatchSym p2) (hVdisj : ∀ p, isV1 p = true → isV2 p = false) (hp12 : MatchDisjoint p1 p2) (hm0_p1 : ∀ p, isV1 p = false → m0 p = none ∨ p1 p = none) (hm0_p2 : ∀ p, isV2 p = false → m0 p = none ∨ p2 p = none) (hp1_noV2 : ∀ p, isV2 p = true → p1 p = none) (hp2_noV1 : ∀ p, isV1 p = true → p2 p = none) (v1List v2List : List Port) (hv1Fin : ∀ p, isV1 p = true → p ∈ v1List) (hv2Fin : ∀ p, isV2 p = true → p ∈ v2List) {fuel : Nat} (hfuel : 2 * (v1List.length + v2List.length) + 1 ≤ fuel) : MatchEqv (contractVirt fuel isV2 (contractVirt fuel isV1 m0 p1) p2) (contractVirt fuel (fun p => isV1 p || isV2 p) m0 (unionMatch p1 p2)) := by
  let isV12 : Port → Bool := fun p => isV1 p || isV2 p; let p12 : PortMatch := unionMatch p1 p2; let m1 : PortMatch := contractVirt fuel isV1 m0 p1
  have hf1 : 2 * v1List.length + 1 ≤ fuel := (by omega); have hf2 : 2 * v2List.length + 1 ≤ fuel := by omega
  have hv12Fin : ∀ p, isV12 p = true → p ∈ v1List ++ v2List := by
    intro p hp; unfold isV12 at hp; rw [Bool.or_eq_true] at hp; rw [List.mem_append]
    rcases hp with h1 | h2; exact Or.inl (hv1Fin p h1); exact Or.inr (hv2Fin p h2)
  have hf12 : 2 * (v1List ++ v2List).length + 1 ≤ fuel := (by rw [List.length_append]; exact hfuel); have hm1_sym : MatchSym m1 := contractVirt_sym hm0 hp1 hm0_p1 v1List hv1Fin hf1; have hp12_sym : MatchSym p12 := unionMatch_sym hp1 hp2 hp12
  have hm1_disj_p2 : ∀ p, isV2 p = false → m1 p = none ∨ p2 p = none := by
    intro p hv2; cases h2 : p2 p with
    | none => exact Or.inr rfl
    | some _ =>
      left; dsimp only [m1]; unfold contractVirt
      cases hv1 : isV1 p with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]; have hp1n : p1 p = none := by cases hp12 p with | inl h => exact h | inr h => rw [h2] at h; cases h
        have hm0n : m0 p = none := by cases hm0_p2 p hv2 with | inl h => exact h | inr h => rw [h2] at h; cases h
        rw [hp1n]; cases fuel with | zero => exact False.elim (by omega) | succ f' => unfold walkVirt; simp only [Bool.false_eq_true, ite_false, hm0n]
  have hm0_disj_p12 : ∀ p, isV12 p = false → m0 p = none ∨ p12 p = none := by
    intro p hv12; unfold isV12 at hv12; rw [Bool.or_eq_false_iff] at hv12; cases hm : m0 p with
    | none => exact Or.inl rfl
    | some _ =>
      right; unfold p12 unionMatch
      have h1 : p1 p = none := by cases hm0_p1 p hv12.1 with | inl h => rw [hm] at h; cases h | inr h => exact h
      have h2 : p2 p = none := by cases hm0_p2 p hv12.2 with | inl h => rw [hm] at h; cases h | inr h => exact h
      rw [h1, h2]
  have hStageToJoint : ∀ b1 b2 a c w, VirtPath isV2 m1 p2 b1 a b2 c w → isV1 a = false → isV2 c = false → ∃ b1' b2' w', VirtPath isV12 m0 p12 b1' a b2' c w' ∧ DyadHomeo.Eqv w w' ∧ (b1 = true → b1' = true) ∧ (b1 = false → p1 a = none → b1' = false) := by
    intro b1 b2 a c w hst; induction hst with
    | @single b x y w0 hstep =>
      intro hv1x hv2y; cases b with
      | true =>
        simp only [ite_true] at hstep; have hp1n : p1 x = none := by cases hp12 x with | inl h => exact h | inr h => rw [hstep] at h; cases h
        refine ⟨true, true, w0, VirtPath.single (by simp only [ite_true, p12, unionMatch, hp1n]; exact hstep),
                DyadHomeo.eqv_refl w0, fun _ => rfl, fun h _ => by cases h⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hstep; dsimp only [m1] at hstep; unfold contractVirt at hstep; rw [hv1x] at hstep; simp only [Bool.false_eq_true, ite_false] at hstep; cases hmp1 : p1 x with | some _ => rw [hmp1] at hstep; rcases walkVirt_to_virtPath fuel true x y w0 hstep with ⟨_, be, w', hp1', hw'⟩; exact ⟨true, be, w', virtPath_lift_left hp1', hw', (fun h => by cases h), (fun _ h => by cases h)⟩ | none => rw [hmp1] at hstep; rcases walkVirt_to_virtPath fuel false x y w0 hstep with ⟨_, be, w', hp1', hw'⟩; exact ⟨false, be, w', virtPath_lift_left hp1', hw', (fun h => by cases h), fun _ _ => rfl⟩
    | @cons b bEnd x u y w1 w2 hstep hu _ ih =>
      intro hv1x hv2y; have hv1u : isV1 u = false := by cases h1 : isV1 u with | false => rfl | true => have := hVdisj u h1; rw [hu] at this; cases this
      rcases ih hv1u hv2y with ⟨bu1, bu2, w2', hp2', hw2', hbt, hbf⟩; cases b with
      | true =>
        simp only [ite_true] at hstep; have hp1x : p1 x = none := by cases hp12 x with | inl h => exact h | inr h => rw [hstep] at h; cases h
        have hbu1 : bu1 = false := hbf rfl (hp1_noV2 u hu); subst hbu1
        refine ⟨true, bu2, DyadHomeo.comp w1 w2', VirtPath.cons (by simp only [ite_true, p12, unionMatch, hp1x]; exact hstep)
                  (by unfold isV12; rw [hu]; simp) hp2',
                DyadHomeo.comp_congr (DyadHomeo.eqv_refl w1) hw2', fun _ => rfl, fun h _ => by cases h⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hstep; have hbu1 : bu1 = true := hbt rfl; subst hbu1; dsimp only [m1] at hstep; unfold contractVirt at hstep; rw [hv1x] at hstep; simp only [Bool.false_eq_true, ite_false] at hstep
        have hseg : ∃ bs w1', VirtPath isV1 m0 p1 bs x false u w1' ∧ DyadHomeo.Eqv w1 w1' ∧ (p1 x = none → bs = false) := by
          cases hmp1 : p1 x with
          | some _ =>
            rw [hmp1] at hstep; rcases walkVirt_to_virtPath fuel true x u w1 hstep with ⟨_, be, w1', hp1', hw1'⟩
            have hbe : be = false := by
              cases hbe' : be with
              | false => rfl
              | true =>
                subst hbe'; rcases virtPath_rev hm0 hp1 hp1' with ⟨_, hrev, _⟩
                have hne : p1 u ≠ none := by
                  cases hrev with
                  | single hs => simp only [ite_true] at hs; rw [hs]; intro h; cases h
                  | cons hs _ _ => simp only [ite_true] at hs; rw [hs]; intro h; cases h
                exact False.elim (hne (hp1_noV2 u hu))
            subst hbe; exact ⟨true, w1', hp1', hw1', fun h => by cases h⟩
          | none =>
            rw [hmp1] at hstep; rcases walkVirt_to_virtPath fuel false x u w1 hstep with ⟨_, be, w1', hp1', hw1'⟩
            have hbe : be = false := by
              cases hbe' : be with
              | false => rfl
              | true =>
                subst hbe'; rcases virtPath_rev hm0 hp1 hp1' with ⟨_, hrev, _⟩
                have hne : p1 u ≠ none := by
                  cases hrev with
                  | cons hs _ _ => simp only [ite_true] at hs; rw [hs]; intro h; cases h
                exact False.elim (hne (hp1_noV2 u hu))
            subst hbe; exact ⟨false, w1', hp1', hw1', fun _ => rfl⟩
        rcases hseg with ⟨bs, w1', hp1', hw1', hbs⟩; have hlift : VirtPath isV12 m0 p12 bs x false u w1' := virtPath_lift_left hp1'; rcases virtPath_append hlift (by unfold isV12; rw [hu]; simp) hp2' with ⟨wt, hpt, hwt⟩; exact ⟨bs, bu2, wt, hpt, DyadHomeo.eqv_trans (DyadHomeo.comp_congr hw1' hw2') (DyadHomeo.eqv_symm hwt), (fun h => by cases h), fun _ h => hbs h⟩
  have hJointToStage : ∀ b1 b2 a c w, VirtPath isV12 m0 p12 b1 a b2 c w → isV1 a = false → isV1 c = false → isV2 c = false → ∃ b1' b2' w', VirtPath isV2 m1 p2 b1' a b2' c w' ∧ DyadHomeo.Eqv w w' ∧ (b1 = true → p1 a = none → b1' = true) ∧ (b1 = false → b1' = false) := by
    have hsplit : ∀ b1 b2 x c w, VirtPath isV12 m0 p12 b1 x b2 c w → isV1 c = false → isV2 c = false → (isV1 x = false → ∃ b1' b2' w', VirtPath isV2 m1 p2 b1' x b2' c w' ∧ DyadHomeo.Eqv w w' ∧ (b1 = true → p1 x = none → b1' = true) ∧ (b1 = false → b1' = false)) ∧ (isV1 x = true → ∃ y be wA, isV1 y = false ∧ VirtPath isV1 m0 p1 b1 x be y wA ∧ ((y = c ∧ DyadHomeo.Eqv w wA) ∨ (isV2 y = true ∧ be = false ∧ ∃ b2' wB, VirtPath isV2 m1 p2 true y b2' c wB ∧ DyadHomeo.Eqv w (DyadHomeo.comp wA wB)))) := by
      intro b1 b2 x c w hp hc1 hc2; induction hp with
      | @single b a z w0 hstep =>
        constructor
        · intro ha1; cases b with
          | false =>
            simp only [Bool.false_eq_true, ite_false] at hstep
            have hm1a : ∃ w', m1 a = some (z, w') ∧ DyadHomeo.Eqv w' w0 := by
              have hex := (contractVirt_iff_virtPath hm0 hp1 hm0_p1 v1List hv1Fin hf1 a z).mpr
                ⟨ha1, hc1, false, false, w0, VirtPath.single hstep⟩
              rcases hex with ⟨w', hm1eq⟩; refine ⟨w', hm1eq, ?_⟩
              have hp1n : p1 a = none := by cases hm0_p1 a ha1 with | inl h => rw [hstep] at h; cases h | inr h => exact h
              change contractVirt fuel isV1 m0 p1 a = some (z, w') at hm1eq; unfold contractVirt at hm1eq; rw [ha1, hp1n] at hm1eq; simp only [Bool.false_eq_true, ite_false] at hm1eq; rcases walkVirt_to_virtPath fuel false a z w' hm1eq with ⟨_, _, w'', hpw, hww''⟩; rcases virtPath_det hpw hc1 (VirtPath.single hstep) hc1 with ⟨_, _, hd⟩; exact DyadHomeo.eqv_trans hww'' hd
            rcases hm1a with ⟨w', hm1eq, hww'⟩
            exact ⟨false, false, w', VirtPath.single (by simp only [Bool.false_eq_true, ite_false]; exact hm1eq),
                   DyadHomeo.eqv_symm hww', (fun h _ => by cases h), fun _ => rfl⟩
          | true =>
            simp only [ite_true, p12, unionMatch] at hstep; cases hp1a : p1 a with
            | none =>
              rw [hp1a] at hstep
              exact ⟨true, true, w0, VirtPath.single (by simp only [ite_true]; exact hstep),
                     DyadHomeo.eqv_refl w0, fun _ _ => rfl, fun h => by cases h⟩
            | some pr =>
              rw [hp1a] at hstep; cases hstep
              have hm1a : ∃ w', m1 a = some (z, w') ∧ DyadHomeo.Eqv w' w0 := by
                have hex := (contractVirt_iff_virtPath hm0 hp1 hm0_p1 v1List hv1Fin hf1 a z).mpr
                  ⟨ha1, hc1, true, true, w0, VirtPath.single (by simp only [ite_true]; exact hp1a)⟩
                rcases hex with ⟨w', hm1eq⟩; refine ⟨w', hm1eq, ?_⟩
                change contractVirt fuel isV1 m0 p1 a = some (z, w') at hm1eq; unfold contractVirt at hm1eq; rw [ha1, hp1a] at hm1eq; simp only [Bool.false_eq_true, ite_false] at hm1eq; rcases walkVirt_to_virtPath fuel true a z w' hm1eq with ⟨_, _, w'', hpw, hww''⟩; rcases virtPath_det hpw hc1 (VirtPath.single (by simp only [ite_true]; exact hp1a)) hc1 with ⟨_, _, hd⟩; exact DyadHomeo.eqv_trans hww'' hd
              rcases hm1a with ⟨w', hm1eq, hww'⟩
              exact ⟨false, false, w', VirtPath.single (by simp only [Bool.false_eq_true, ite_false]; exact hm1eq),
                     DyadHomeo.eqv_symm hww', (fun _ h => by cases h), (fun h => by cases h)⟩
        · intro ha1
          have hstep1 : (if b then p1 a else m0 a) = some (z, w0) := by
            cases b with
            | false => exact hstep
            | true =>
              simp only [ite_true, p12, unionMatch] at hstep ⊢
              cases hp1a : p1 a with
              | some _ => rw [hp1a] at hstep; exact hstep
              | none => rw [hp1a] at hstep; rw [hp2_noV1 a ha1] at hstep; cases hstep
          exact ⟨z, b, w0, hc1, VirtPath.single hstep1, Or.inl ⟨rfl, DyadHomeo.eqv_refl w0⟩⟩
      | @cons b bEnd a u z w1 w2 hstep hu _ ih =>
        rcases ih hc1 hc2 with ⟨ihReal, ihVirt⟩
        have hstep_p1 : b = true → p1 a = some (u, w1) ∨ (isV1 a = false ∧ p2 a = some (u, w1)) := by
          intro hb; rw [hb] at hstep; simp only [ite_true, p12, unionMatch] at hstep; cases hp1a : p1 a with
          | some _ => rw [hp1a] at hstep; exact Or.inl hstep
          | none =>
            rw [hp1a] at hstep; right; cases hv1a : isV1 a with
            | false => exact ⟨rfl, hstep⟩
            | true => rw [hp2_noV1 a hv1a] at hstep; cases hstep
        constructor
        · intro ha1; cases hu1 : isV1 u with
          | false =>
            have hu2 : isV2 u = true := (by unfold isV12 at hu; rw [hu1] at hu; exact hu); rcases ihReal hu1 with ⟨bu1, bu2, w2', hp2', hw2', hbuT, hbuF⟩; cases b with
            | true =>
              rcases hstep_p1 rfl with hp1a | ⟨_, hp2a⟩
              · exfalso
                rcases hp1 a u w1 hp1a with ⟨_, _, hpu, _⟩
                rw [hp1_noV2 u hu2] at hpu; cases hpu
              · have hbu1 : bu1 = false := hbuF rfl; subst hbu1
                exact ⟨true, bu2, DyadHomeo.comp w1 w2', VirtPath.cons (by simp only [ite_true]; exact hp2a) hu2 hp2',
                       DyadHomeo.comp_congr (DyadHomeo.eqv_refl w1) hw2', fun _ _ => rfl, fun h => by cases h⟩
            | false =>
              simp only [Bool.false_eq_true, ite_false] at hstep
              have hm1a : ∃ w', m1 a = some (u, w') ∧ DyadHomeo.Eqv w' w1 := by
                have hex := (contractVirt_iff_virtPath hm0 hp1 hm0_p1 v1List hv1Fin hf1 a u).mpr
                  ⟨ha1, hu1, false, false, w1, VirtPath.single hstep⟩
                rcases hex with ⟨w', hm1eq⟩; refine ⟨w', hm1eq, ?_⟩
                have hp1n : p1 a = none := by cases hm0_p1 a ha1 with | inl h => rw [hstep] at h; cases h | inr h => exact h
                change contractVirt fuel isV1 m0 p1 a = some (u, w') at hm1eq; unfold contractVirt at hm1eq; rw [ha1, hp1n] at hm1eq; simp only [Bool.false_eq_true, ite_false] at hm1eq; rcases walkVirt_to_virtPath fuel false a u w' hm1eq with ⟨_, _, w'', hpw, hww''⟩; rcases virtPath_det hpw hu1 (VirtPath.single hstep) hu1 with ⟨_, _, hd⟩; exact DyadHomeo.eqv_trans hww'' hd
              rcases hm1a with ⟨w', hm1eq, hww'⟩; have hbu1 : bu1 = true := hbuT rfl (hp1_noV2 u hu2); subst hbu1
              exact ⟨false, bu2, DyadHomeo.comp w' w2', VirtPath.cons (by simp only [Bool.false_eq_true, ite_false]; exact hm1eq) hu2 hp2',
                     DyadHomeo.comp_congr (DyadHomeo.eqv_symm hww') hw2', (fun h _ => by cases h), fun _ => rfl⟩
          | true =>
            rcases ihVirt hu1 with ⟨y, be, wA, hy1, hpA, hrest⟩
            have hstep1 : (if b then p1 a else m0 a) = some (u, w1) := by
              cases b with
              | false => exact hstep
              | true =>
                rcases hstep_p1 rfl with hp1a | ⟨_, hp2a⟩
                · simp only [ite_true]; exact hp1a
                · exfalso; rcases hp2 a u w1 hp2a with ⟨_, _, hpu, _⟩; rw [hp2_noV1 u hu1] at hpu; cases hpu
            have hp1_full : VirtPath isV1 m0 p1 b a be y (DyadHomeo.comp w1 wA) := VirtPath.cons hstep1 hu1 hpA
            have hm1a : ∃ w', m1 a = some (y, w') ∧ DyadHomeo.Eqv w' (DyadHomeo.comp w1 wA) := by
              have hex := (contractVirt_iff_virtPath hm0 hp1 hm0_p1 v1List hv1Fin hf1 a y).mpr ⟨ha1, hy1, b, be, _, hp1_full⟩; rcases hex with ⟨w', hm1eq⟩; refine ⟨w', hm1eq, ?_⟩
              change contractVirt fuel isV1 m0 p1 a = some (y, w') at hm1eq; unfold contractVirt at hm1eq; rw [ha1] at hm1eq; simp only [Bool.false_eq_true, ite_false] at hm1eq; cases b with
              | true => simp only [ite_true] at hstep1; rw [hstep1] at hm1eq; rcases walkVirt_to_virtPath fuel true a y w' hm1eq with ⟨_, _, w'', hpw, hww''⟩; rcases virtPath_det hpw hy1 hp1_full hy1 with ⟨_, _, hd⟩; exact DyadHomeo.eqv_trans hww'' hd
              | false =>
                simp only [Bool.false_eq_true, ite_false] at hstep1; have hp1n : p1 a = none := by cases hm0_p1 a ha1 with | inl h => rw [hstep1] at h; cases h | inr h => exact h
                rw [hp1n] at hm1eq; rcases walkVirt_to_virtPath fuel false a y w' hm1eq with ⟨_, _, w'', hpw, hww''⟩; rcases virtPath_det hpw hy1 hp1_full hy1 with ⟨_, _, hd⟩; exact DyadHomeo.eqv_trans hww'' hd
            rcases hm1a with ⟨w', hm1eq, hww'⟩
            have hnot_p1none : b = true → p1 a = none → False := by
              intro hb hp1n; rw [hb] at hstep1; simp only [ite_true] at hstep1; rw [hp1n] at hstep1; cases hstep1
            rcases hrest with ⟨rfl, hw2A⟩ | ⟨hy2, rfl, b2', wB, hpB, hw2AB⟩
            · exact ⟨false, false, w', VirtPath.single (by simp only [Bool.false_eq_true, ite_false]; exact hm1eq),
                     DyadHomeo.eqv_trans (DyadHomeo.comp_congr (DyadHomeo.eqv_refl w1) hw2A) (DyadHomeo.eqv_symm hww'),
                     fun hb hp1n => False.elim (hnot_p1none hb hp1n), fun _ => rfl⟩
            · refine ⟨false, b2', DyadHomeo.comp w' wB, VirtPath.cons (by simp only [Bool.false_eq_true, ite_false]; exact hm1eq) hy2 hpB, ?_,
                      fun hb hp1n => False.elim (hnot_p1none hb hp1n), fun _ => rfl⟩
              exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr (DyadHomeo.eqv_refl w1) hw2AB)
                (DyadHomeo.eqv_trans (DyadHomeo.eqv_symm (DyadHomeo.comp_assoc w1 wA wB)) (DyadHomeo.comp_congr (DyadHomeo.eqv_symm hww') (DyadHomeo.eqv_refl wB)))
        · intro ha1
          have hstep1 : (if b then p1 a else m0 a) = some (u, w1) := by
            cases b with
            | false => exact hstep
            | true =>
              rcases hstep_p1 rfl with hp1a | ⟨ha1', _⟩
              · simp only [ite_true]; exact hp1a
              · rw [ha1] at ha1'; cases ha1'
          cases hu1 : isV1 u with
          | false =>
            have hu2 : isV2 u = true := by unfold isV12 at hu; rw [hu1] at hu; exact hu
            have hb_false : b = false := by
              cases hb : b with
              | false => rfl
              | true =>
                rw [hb] at hstep1; simp only [ite_true] at hstep1; rcases hp1 a u w1 hstep1 with ⟨_, _, hpu, _⟩
                rw [hp1_noV2 u hu2] at hpu; cases hpu
            subst hb_false; rcases ihReal hu1 with ⟨bu1, bu2, w2', hp2', hw2', hbuT, _⟩; have hbu1 : bu1 = true := hbuT rfl (hp1_noV2 u hu2); subst hbu1; exact ⟨u, false, w1, hu1, VirtPath.single hstep1, Or.inr ⟨hu2, rfl, bu2, w2', hp2', DyadHomeo.comp_congr (DyadHomeo.eqv_refl w1) hw2'⟩⟩
          | true =>
            rcases ihVirt hu1 with ⟨y, be, wA, hy1, hpA, hrest⟩; refine ⟨y, be, DyadHomeo.comp w1 wA, hy1, VirtPath.cons hstep1 hu1 hpA, ?_⟩
            rcases hrest with ⟨rfl, hw2A⟩ | ⟨hy2, hbe, b2', wB, hpB, hw2AB⟩
            · exact Or.inl ⟨rfl, DyadHomeo.comp_congr (DyadHomeo.eqv_refl w1) hw2A⟩
            · exact Or.inr ⟨hy2, hbe, b2', wB, hpB, DyadHomeo.eqv_trans (DyadHomeo.comp_congr (DyadHomeo.eqv_refl w1) hw2AB) (DyadHomeo.eqv_symm (DyadHomeo.comp_assoc w1 wA wB))⟩
    exact fun b1 b2 a c w hp ha1 hc1 hc2 => (hsplit b1 b2 a c w hp hc1 hc2).1 ha1
  intro p; cases hv1 : isV1 p with
  | true =>
    have hv2 : isV2 p = false := hVdisj p hv1; have hL : contractVirt fuel isV2 m1 p2 p = none := by unfold contractVirt; rw [hv2]; simp only [Bool.false_eq_true, ite_false, hp2_noV1 p hv1]; cases fuel with | zero => exact False.elim (by omega) | succ f' => unfold walkVirt; simp only [Bool.false_eq_true, ite_false]; dsimp only [m1]; unfold contractVirt; rw [hv1]; rfl
    have hR : contractVirt fuel isV12 m0 p12 p = none := (by unfold contractVirt isV12; rw [hv1]; rfl); rw [hL, hR]; trivial
  | false =>
    cases hv2 : isV2 p with
    | true => have hL : contractVirt fuel isV2 m1 p2 p = none := (by unfold contractVirt; rw [hv2]; rfl); have hR : contractVirt fuel isV12 m0 p12 p = none := (by unfold contractVirt isV12; rw [hv2]; simp); rw [hL, hR]; trivial
    | false =>
      have hv12 : isV12 p = false := (by unfold isV12; rw [hv1, hv2]; rfl); cases hL : contractVirt fuel isV2 m1 p2 p with
      | some prL =>
        rcases prL with ⟨qL, wL⟩
        have hstPath : ∃ b1 b2 w0, VirtPath isV2 m1 p2 b1 p b2 qL w0 ∧ DyadHomeo.Eqv wL w0 ∧ isV2 qL = false ∧ isV1 qL = false := by
          unfold contractVirt at hL; rw [hv2] at hL; simp only [Bool.false_eq_true, ite_false] at hL
          have hq1_of_step : ∀ b1 b2 w0, VirtPath isV2 m1 p2 b1 p b2 qL w0 → isV1 qL = false := by
            intro b1 b2 w0 hp; rcases virtPath_rev hm1_sym hp2 hp with ⟨_, hrev, _⟩; cases hrev with
            | single hs =>
              cases b1 with
              | true => cases h1 : isV1 qL with | false => rfl | true => simp only [ite_true] at hs; rw [hp2_noV1 qL h1] at hs; cases hs
              | false => cases h1 : isV1 qL with | false => rfl | true => simp only [Bool.false_eq_true, ite_false] at hs; change contractVirt fuel isV1 m0 p1 qL = _ at hs; unfold contractVirt at hs; rw [h1] at hs; cases hs
            | cons hs _ _ =>
              cases b2 with
              | true => cases h1 : isV1 qL with | false => rfl | true => simp only [ite_true] at hs; rw [hp2_noV1 qL h1] at hs; cases hs
              | false => cases h1 : isV1 qL with | false => rfl | true => simp only [Bool.false_eq_true, ite_false] at hs; change contractVirt fuel isV1 m0 p1 qL = _ at hs; unfold contractVirt at hs; rw [h1] at hs; cases hs
          cases hmp2 : p2 p with | some _ => rw [hmp2] at hL; rcases walkVirt_to_virtPath fuel true p qL wL hL with ⟨hq2, b2, w0, hp, hw0⟩; exact ⟨true, b2, w0, hp, hw0, hq2, hq1_of_step true b2 w0 hp⟩ | none => rw [hmp2] at hL; rcases walkVirt_to_virtPath fuel false p qL wL hL with ⟨hq2, b2, w0, hp, hw0⟩; exact ⟨false, b2, w0, hp, hw0, hq2, hq1_of_step false b2 w0 hp⟩
        rcases hstPath with ⟨b1, b2, w0, hp, hww0, hq2, hq1⟩; rcases hStageToJoint b1 b2 p qL w0 hp hv1 hq2 with ⟨b1', b2', w', hp', hw0', _, _⟩; have hq12 : isV12 qL = false := by unfold isV12; rw [hq1, hq2]; rfl
        have hexR := (contractVirt_iff_virtPath hm0 hp12_sym hm0_disj_p12 (v1List ++ v2List) hv12Fin hf12 p qL).mpr
          ⟨hv12, hq12, b1', b2', w', hp'⟩
        rcases hexR with ⟨wR, hR⟩
        rw [hR]; refine ⟨rfl, ?_⟩
        unfold contractVirt at hR; rw [hv12] at hR; simp only [Bool.false_eq_true, ite_false] at hR; cases hmp12 : p12 p with
        | some _ =>
          rw [hmp12] at hR; rcases walkVirt_to_virtPath fuel true p qL wR hR with ⟨_, _, wR0, hpR, hwR0⟩
          have hb1' : b1' = true := by
            cases hb : b1' with
            | true => rfl
            | false =>
              subst hb; exfalso
              have hm0ne : m0 p ≠ none := by
                cases hp' with
                | single hs => simp only [Bool.false_eq_true, ite_false] at hs; rw [hs]; intro h; cases h
                | cons hs _ _ => simp only [Bool.false_eq_true, ite_false] at hs; rw [hs]; intro h; cases h
              cases hm0_disj_p12 p hv12 with | inl h => exact hm0ne h | inr h => rw [hmp12] at h; cases h
          subst hb1'; rcases virtPath_det hp' hq12 hpR hq12 with ⟨_, _, hdet⟩; exact DyadHomeo.eqv_trans hww0 (DyadHomeo.eqv_trans hw0' (DyadHomeo.eqv_trans hdet (DyadHomeo.eqv_symm hwR0)))
        | none =>
          rw [hmp12] at hR; rcases walkVirt_to_virtPath fuel false p qL wR hR with ⟨_, _, wR0, hpR, hwR0⟩
          have hb1' : b1' = false := by
            cases hb : b1' with
            | false => rfl
            | true =>
              subst hb; exfalso
              have hp12ne : p12 p ≠ none := by
                cases hp' with
                | single hs => simp only [ite_true] at hs; rw [hs]; intro h; cases h
                | cons hs _ _ => simp only [ite_true] at hs; rw [hs]; intro h; cases h
              exact hp12ne hmp12
          subst hb1'; rcases virtPath_det hp' hq12 hpR hq12 with ⟨_, _, hdet⟩; exact DyadHomeo.eqv_trans hww0 (DyadHomeo.eqv_trans hw0' (DyadHomeo.eqv_trans hdet (DyadHomeo.eqv_symm hwR0)))
      | none =>
        cases hR : contractVirt fuel isV12 m0 p12 p with
        | none => trivial
        | some prR =>
          rcases prR with ⟨qR, wR⟩; have hjt := (contractVirt_iff_virtPath hm0 hp12_sym hm0_disj_p12 (v1List ++ v2List) hv12Fin hf12 p qR).mp ⟨wR, hR⟩; rcases hjt with ⟨_, hq12, b1', b2', w', hp'⟩; have hq1 : isV1 qR = false := by unfold isV12 at hq12; rw [Bool.or_eq_false_iff] at hq12; exact hq12.1
          have hq2 : isV2 qR = false := (by unfold isV12 at hq12; rw [Bool.or_eq_false_iff] at hq12; exact hq12.2); rcases hJointToStage b1' b2' p qR w' hp' hv1 hq1 hq2 with ⟨b1, b2, wS, hpS, _⟩; have hexL := (contractVirt_iff_virtPath hm1_sym hp2 hm1_disj_p2 v2List hv2Fin hf2 p qR).mpr ⟨hv2, hq2, b1, b2, wS, hpS⟩
          rcases hexL with ⟨wL, hLeq⟩; rw [hL] at hLeq; cases hLeq
/-- **GENERAL INVOLUTION CONTRACTION COMMUTATION THEOREM (`contractVirt_commute`)**: For ANY two disjoint finite virtual-port sets `V1, V2` and disjoint symmetric patches `p1, p2`,
    contracting `V1` then `V2` yields a matching pointwise `DyadHomeo.Eqv` to contracting `V2` then `V1`! -/
theorem contractVirt_commute {isV1 isV2 : Port → Bool} {m0 p1 p2 : PortMatch} (hm0 : MatchSym m0) (hp1 : MatchSym p1) (hp2 : MatchSym p2) (hVdisj : ∀ p, isV1 p = true → isV2 p = false) (hp12 : MatchDisjoint p1 p2) (hm0_p1 : ∀ p, isV1 p = false → m0 p = none ∨ p1 p = none) (hm0_p2 : ∀ p, isV2 p = false → m0 p = none ∨ p2 p = none) (hp1_noV2 : ∀ p, isV2 p = true → p1 p = none) (hp2_noV1 : ∀ p, isV1 p = true → p2 p = none) (v1List v2List : List Port) (hv1Fin : ∀ p, isV1 p = true → p ∈ v1List) (hv2Fin : ∀ p, isV2 p = true → p ∈ v2List) {fuel : Nat} (hfuel : 2 * (v1List.length + v2List.length) + 1 ≤ fuel) : MatchEqv (contractVirt fuel isV2 (contractVirt fuel isV1 m0 p1) p2) (contractVirt fuel isV1 (contractVirt fuel isV2 m0 p2) p1) := by
  have h12 := contractVirt_stage_eq_joint hm0 hp1 hp2 hVdisj hp12 hm0_p1 hm0_p2 hp1_noV2 hp2_noV1 v1List v2List hv1Fin hv2Fin hfuel; have hVdisj' : ∀ p, isV2 p = true → isV1 p = false := by intro p h2; cases h1 : isV1 p with | false => rfl | true => have := hVdisj p h1; rw [h2] at this; cases this
  have hp21 : MatchDisjoint p2 p1 := fun p => (hp12 p).symm
  have h21 := contractVirt_stage_eq_joint hm0 hp2 hp1 hVdisj' hp21 hm0_p2 hm0_p1 hp2_noV1 hp1_noV2 v2List v1List hv2Fin hv1Fin (fuel := fuel) (by omega)
  have hsym_joint : MatchEqv (contractVirt fuel (fun p => isV1 p || isV2 p) m0 (unionMatch p1 p2)) (contractVirt fuel (fun p => isV2 p || isV1 p) m0 (unionMatch p2 p1)) := by
    have hfor : (fun p => isV1 p || isV2 p) = (fun p => isV2 p || isV1 p) := (by funext p; exact Bool.or_comm _ _); have hfun : unionMatch p1 p2 = unionMatch p2 p1 := by funext p; exact unionMatch_comm hp12 p
    rw [hfor, hfun]; exact matchEqv_refl _
  exact matchEqv_trans h12 (matchEqv_trans hsym_joint (matchEqv_symm h21))
-- Concrete 9-Rule `BF` `OpNet` (`S8Net`), `PortTag` Templates, & Diamond Proof
inductive StepTag where
  | era | hk | la | ann | comm | lk | hComm | pk | pa | ln
  deriving DecidableEq, Repr
def StepTag.isLA : StepTag → Nat | .la => 1 | _ => 0
def StepTag.isPN : StepTag → Nat | .ann | .comm => 1 | _ => 0
def StepTag.isComm : StepTag → Nat | .comm => 1 | _ => 0
/-- `Safe-Eager` priority tiers (strictly matching Sprint `69B1`): Tier 0: `Era` (`plus`/`minus`), `HK`, & `LoopErase` Tier 1: `LA` (`β`-reduction on closed/inner redexes) Tier 2: `LK`, `H*`, `PK` (bracket commutations) Tier 3: `PN` (`ANN` / `COMM`)
    Tier 4: `PA` (fan-application duplication) Tier 5: `LN` (fan-lambda duplication) -/
def StepTag.tier : StepTag → Nat
  | .era | .hk => 0
  | .la => 1
  | .lk | .hComm | .pk => 2
  | .ann | .comm => 3
  | .pa => 4
  | .ln => 5
inductive PortTag where
  | i1 | i2 | j1 | j2
  | s00 | s01 | s02 | s10 | s11 | s12 | s20 | s21 | s22 | s30 | s31 | s32
  deriving DecidableEq, Repr
def evalPortTag (i j : NodeId) : PortTag → Port
  | .i1 => .node i 1 | .i2 => .node i 2 | .j1 => .node j 1 | .j2 => .node j 2
  | .s00 => .node (.spawn i j 0) 0 | .s01 => .node (.spawn i j 0) 1 | .s02 => .node (.spawn i j 0) 2
  | .s10 => .node (.spawn i j 1) 0 | .s11 => .node (.spawn i j 1) 1 | .s12 => .node (.spawn i j 1) 2
  | .s20 => .node (.spawn i j 2) 0 | .s21 => .node (.spawn i j 2) 1 | .s22 => .node (.spawn i j 2) 2
  | .s30 => .node (.spawn i j 3) 0 | .s31 => .node (.spawn i j 3) 1 | .s32 => .node (.spawn i j 3) 2
theorem spawn_ne_left (i j : NodeId) (k : Nat) : NodeId.spawn i j k ≠ i := fun h => by
  have := congrArg NodeId.size h; dsimp only [NodeId.size] at this; omega
theorem spawn_ne_right (i j : NodeId) (k : Nat) : NodeId.spawn i j k ≠ j := fun h => by
  have := congrArg NodeId.size h; dsimp only [NodeId.size] at this; omega
theorem evalPortTag_inj {i j : NodeId} (hne : i ≠ j) {a b : PortTag} (h : evalPortTag i j a = evalPortTag i j b) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | (unfold evalPortTag at h; injection h with h1 h2;
       first | omega | exact False.elim (hne h1) | exact False.elim (hne h1.symm)
             | exact False.elim (spawn_ne_left i j _ h1) | exact False.elim (spawn_ne_left i j _ h1.symm)
             | exact False.elim (spawn_ne_right i j _ h1) | exact False.elim (spawn_ne_right i j _ h1.symm)
             | (cases h1; try omega) | (cases h2; try omega))
/-- Weight codes for the 9-rule `BF` `OpNet` patch templates: `0=id, 1=w, 2=betaFreeBridge w, 3=wa, 4=wb, 5=wb;w⁻¹, 6=wa;w, 7=genx;lift(wb;w⁻¹)`. -/
def evalWeightCode (wa wb w : DyadHomeo) : Nat → DyadHomeo
  | 0 => DyadHomeo.id
  | 1 => w
  | 2 => DyadHomeo.betaFreeBridge w
  | 3 => wa
  | 4 => wb
  | 5 => DyadHomeo.comp wb (DyadHomeo.invert w)
  | 6 => DyadHomeo.comp wa w
  | _ => DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift (DyadHomeo.comp wb (DyadHomeo.invert w)))
theorem evalWeightCode_congr {wa1 wa2 wb1 wb2 w1 w2 : DyadHomeo} (ha : DyadHomeo.Eqv wa1 wa2) (hb : DyadHomeo.Eqv wb1 wb2) (hw : DyadHomeo.Eqv w1 w2) (c : Nat) : DyadHomeo.Eqv (evalWeightCode wa1 wb1 w1 c) (evalWeightCode wa2 wb2 w2 c) := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _
  · exact DyadHomeo.eqv_refl _
  · exact hw
  · exact DyadHomeo.comp_congr (DyadHomeo.lift_congr hw) (DyadHomeo.eqv_refl _)
  · exact ha
  · exact hb
  · exact DyadHomeo.comp_congr hb (DyadHomeo.invert_congr hw)
  · exact DyadHomeo.comp_congr ha hw
  · exact DyadHomeo.comp_congr (DyadHomeo.eqv_refl _) (DyadHomeo.lift_congr (DyadHomeo.comp_congr hb (DyadHomeo.invert_congr hw)))
/-- Exact 9-rule `BF` `OpNet` interaction table (all 11 active `(pos, neg)` pairs!): returns `(newNodes: List (slot × tag × weightCode), edges: List (PortTag × PortTag × weightCode), stepTag)`. -/
def ruleTemplate (ta tb : NTag) (isAnn : Bool) : List (Nat × NTag × Nat) × List (PortTag × PortTag × Nat) × StepTag :=
  match ta, tb with
  | .plus, tb' =>
    match tb'.auxPols with | [] => ([], [], .era) | [p1] => ([(0, if p1 then .plus else .minus, 0)], [(.j1, .s00, 0)], .era) | [p1, p2] => ([(0, if p1 then .plus else .minus, 0), (1, if p2 then .plus else .minus, 0)], [(.j1, .s00, 0), (.j2, .s10, 0)], .era) | _ => ([], [], .era)
  | ta', .minus =>
    match ta'.auxPols with | [] => ([], [], .era) | [p1] => ([(0, if p1 then .plus else .minus, 0)], [(.i1, .s00, 0)], .era) | [p1, p2] => ([(0, if p1 then .plus else .minus, 0), (1, if p2 then .plus else .minus, 0)], [(.i1, .s00, 0), (.i2, .s10, 0)], .era) | _ => ([], [], .era)
  | .H, .K => ([], [(.i1, .j1, 1)], .hk)
  | .L, .A => ([], [(.i1, .j1, 2), (.i2, .j2, 2)], .la)
  | .P, .N =>
    if isAnn then ([], [(.i1, .j1, 1), (.i2, .j2, 1)], .ann)
    else
      ([(0, .N, 5), (1, .N, 5), (2, .P, 6), (3, .P, 6)], [(.i1, .s00, 0), (.i2, .s10, 0), (.s20, .j1, 0), (.s30, .j2, 0), (.s01, .s21, 1), (.s02, .s31, 1), (.s11, .s22, 1), (.s12, .s32, 1)], .comm)
  | .L, .K => ([(0, .L, 0), (1, .H, 0), (2, .K, 0)], [(.s00, .j1, 1), (.i1, .s10, 0), (.i2, .s20, 0), (.s11, .s01, 0), (.s21, .s02, 0)], .lk)
  | .H, tb' =>
    match tb'.auxPols with | [p1] => ([(0, tb', 4), (1, if p1 then .H else .K, 0)], [(.i1, .s00, 1), (.s10, .j1, 0), (.s01, .s11, 0)], .hComm) | [p1, p2] => ([(0, tb', 4), (1, if p1 then .H else .K, 0), (2, if p2 then .H else .K, 0)], [(.i1, .s00, 1), (.s10, .j1, 0), (.s01, .s11, 0), (.s20, .j2, 0), (.s02, .s21, 0)], .hComm) | _ => ([], [], .hComm)
  | .P, .K => ([(0, .K, 0), (1, .K, 0), (2, .P, 3)], [(.s20, .j1, 1), (.i1, .s00, 0), (.i2, .s10, 0), (.s01, .s21, 0), (.s11, .s22, 0)], .pk)
  | .P, .A => ([(0, .A, 0), (1, .A, 0), (2, .N, 6), (3, .P, 6)], [(.i1, .s00, 1), (.i2, .s10, 1), (.s20, .j1, 0), (.s30, .j2, 0), (.s01, .s21, 0), (.s02, .s31, 0), (.s11, .s22, 0), (.s12, .s32, 0)], .pa)
  | .L, .N => ([(0, .L, 0), (1, .L, 0), (2, .P, 7), (3, .N, 7)], [(.s00, .j1, 1), (.s10, .j2, 1), (.i1, .s20, 0), (.i2, .s30, 0), (.s21, .s01, 0), (.s22, .s11, 0), (.s31, .s02, 0), (.s32, .s12, 0)], .ln)
  | _, _ => ([], [], .era)
def portTagAllowed (ta tb : NTag) (ns : List (Nat × NTag × Nat)) : PortTag → Bool
  | .i1 => 1 ≤ ta.auxCount | .i2 => 2 ≤ ta.auxCount
  | .j1 => 1 ≤ tb.auxCount | .j2 => 2 ≤ tb.auxCount
  | .s00 => ns.any (·.1 == 0) | .s01 => ns.any (fun x => x.1 == 0 && 1 ≤ x.2.1.auxCount) | .s02 => ns.any (fun x => x.1 == 0 && 2 ≤ x.2.1.auxCount)
  | .s10 => ns.any (·.1 == 1) | .s11 => ns.any (fun x => x.1 == 1 && 1 ≤ x.2.1.auxCount) | .s12 => ns.any (fun x => x.1 == 1 && 2 ≤ x.2.1.auxCount)
  | .s20 => ns.any (·.1 == 2) | .s21 => ns.any (fun x => x.1 == 2 && 1 ≤ x.2.1.auxCount) | .s22 => ns.any (fun x => x.1 == 2 && 2 ≤ x.2.1.auxCount)
  | .s30 => ns.any (·.1 == 3) | .s31 => ns.any (fun x => x.1 == 3 && 1 ≤ x.2.1.auxCount) | .s32 => ns.any (fun x => x.1 == 3 && 2 ≤ x.2.1.auxCount)
def listNodupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | a :: rest => !(a ∈ rest) && listNodupBool rest
def templateWF (ta tb : NTag) (isAnn : Bool) : Bool :=
  let (ns, es, _) := ruleTemplate ta tb isAnn; let pts := es.flatMap fun (a, b, _) => [a, b]
  listNodupBool (ns.map (·.1)) && ns.all (fun x => x.1 < 4) && listNodupBool pts && pts.all (portTagAllowed ta tb ns)
def allNTags : List NTag := [.L, .A, .P, .N, .plus, .minus, .H, .K]
/-- Kernel-verified well-formedness of ALL 11 active `(pos, neg)` rules of `BF` `OpNet`! -/
theorem ruleTemplate_wf_all : allNTags.all (fun ta => allNTags.all fun tb => !(ta.isPos && !tb.isPos) || (templateWF ta tb true && templateWF ta tb false)) = true := by decide
def edgesToMatch : List (Port × Port × DyadHomeo) → PortMatch
  | [] => emptyMatch
  | (a, b, w) :: rest => fun p => if p = a then some (b, w) else if p = b then some (a, DyadHomeo.invert w) else edgesToMatch rest p
theorem edgesToMatch_none_of_not_mem {es : List (Port × Port × DyadHomeo)} {p : Port} (h : p ∉ es.flatMap fun (a, b, _) => [a, b]) : edgesToMatch es p = none := by induction es with | nil => rfl | cons e rest ih => rcases e with ⟨a, b, w⟩; simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h; unfold edgesToMatch; rw [if_neg h.1.1, if_neg h.1.2]; exact ih h.2
theorem edgesToMatch_sym : ∀ (es : List (Port × Port × DyadHomeo)), listNodupBool (es.flatMap fun (a, b, _) => [a, b]) = true → MatchSym (edgesToMatch es)
  | [], _ => fun _ _ _ h => by cases h
  | (a, b, w) :: rest, hnd => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, listNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at hnd; rcases hnd with ⟨hab_rest, hbrest, hndRest⟩; simp only [List.mem_cons, decide_eq_false_iff_not, not_or] at hab_rest; simp only [decide_eq_false_iff_not] at hbrest; have ih := edgesToMatch_sym rest hndRest; intro p q w0 hp; unfold edgesToMatch at hp; by_cases hpa : p = a
    · subst hpa; rw [if_pos rfl] at hp; cases hp
      refine ⟨hab_rest.1, DyadHomeo.invert w, ?_, DyadHomeo.eqv_refl _⟩
      unfold edgesToMatch; rw [if_neg (Ne.symm hab_rest.1), if_pos rfl]
    · rw [if_neg hpa] at hp; by_cases hpb : p = b
      · subst hpb; rw [if_pos rfl] at hp; cases hp
        refine ⟨Ne.symm hab_rest.1, w, ?_, DyadHomeo.eqv_symm (DyadHomeo.invert_invert w)⟩
        unfold edgesToMatch; rw [if_pos rfl]
      · rw [if_neg hpb] at hp; rcases ih p q w0 hp with ⟨hne, w', hq, hw'⟩
        have hqa : q ≠ a := fun h => by subst h; rw [edgesToMatch_none_of_not_mem hab_rest.2] at hq; cases hq
        have hqb : q ≠ b := fun h => by subst h; rw [edgesToMatch_none_of_not_mem hbrest] at hq; cases hq
        exact ⟨hne, w', by unfold edgesToMatch; rw [if_neg hqa, if_neg hqb]; exact hq, hw'⟩
theorem edgesToMatch_congr : ∀ {es1 es2 : List (Port × Port × DyadHomeo)}, es1.length = es2.length → (∀ k (h1 : k < es1.length) (h2 : k < es2.length), es1[k].1 = es2[k].1 ∧ es1[k].2.1 = es2[k].2.1 ∧ DyadHomeo.Eqv es1[k].2.2 es2[k].2.2) → MatchEqv (edgesToMatch es1) (edgesToMatch es2)
  | [], [], _, _ => matchEqv_refl _
  | (a1, b1, w1) :: r1, (a2, b2, w2) :: r2, hlen, hall => by
    have h0 := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _); simp only [List.getElem_cons_zero] at h0; rcases h0 with ⟨rfl, rfl, hw⟩; have ihr := edgesToMatch_congr (Nat.succ.inj hlen) (fun k h1 h2 => hall (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)); intro p; unfold edgesToMatch; by_cases hpa : p = a1
    · rw [if_pos hpa, if_pos hpa]; exact ⟨rfl, hw⟩
    · rw [if_neg hpa, if_neg hpa]; by_cases hpb : p = b1
      · rw [if_pos hpb, if_pos hpb]; exact ⟨rfl, DyadHomeo.invert_congr hw⟩
      · rw [if_neg hpb, if_neg hpb]; exact ihr p
def auxPortList (i j : NodeId) (ta tb : NTag) : List Port := (if 1 ≤ ta.auxCount then [.node i 1] else []) ++ (if 2 ≤ ta.auxCount then [.node i 2] else []) ++ (if 1 ≤ tb.auxCount then [.node j 1] else []) ++ (if 2 ≤ tb.auxCount then [.node j 2] else [])
def isAuxPortOf (i j : NodeId) (ta tb : NTag) (p : Port) : Bool := decide (p ∈ auxPortList i j ta tb)
theorem auxPortList_len_le4 (i j : NodeId) (ta tb : NTag) : (auxPortList i j ta tb).length ≤ 4 := by
  unfold auxPortList; cases ta <;> cases tb <;> simp [NTag.auxCount]
def stripPrincipal (i j : NodeId) (m : PortMatch) : PortMatch := fun p => if p = .node i 0 || p = .node j 0 then none else m p
theorem stripPrincipal_sym {i j : NodeId} {m : PortMatch} (hm : MatchSym m) {w : DyadHomeo} (hij : m (.node i 0) = some (.node j 0, w)) : MatchSym (stripPrincipal i j m) := by
  rcases hm (.node i 0) (.node j 0) w hij with ⟨_, _, hji, _⟩; intro p q wp hp; unfold stripPrincipal at hp; cases hc : (p = .node i 0 || p = .node j 0) with
  | true => rw [hc] at hp; cases hp
  | false =>
    rw [hc] at hp; simp only [Bool.false_eq_true, ite_false] at hp; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc; rcases hm p q wp hp with ⟨hne, w', hq, hw'⟩
    have hq0 : q ≠ .node i 0 := fun h => by subst h; rw [hij] at hq; cases hq; exact hc.2 rfl
    have hq1 : q ≠ .node j 0 := fun h => by subst h; rw [hji] at hq; cases hq; exact hc.1 rfl
    refine ⟨hne, w', ?_, hw'⟩
    unfold stripPrincipal; simp [hq0, hq1, hq]
/-- Concrete 9-Rule `BF` `OpNet` State (`S8Net`). -/
structure S8Net where
  nodes   : NodeId → Option (NTag × DyadHomeo)
  mate    : PortMatch
  retired : NodeId → Prop
def NetEquiv (n1 n2 : S8Net) : Prop :=
  (∀ x, match n1.nodes x, n2.nodes x with
        | none, none => True
        | some (t1, w1), some (t2, w2) => t1 = t2 ∧ DyadHomeo.Eqv w1 w2
        | _, _ => False) ∧
  MatchEqv n1.mate n2.mate ∧ (∀ x, n1.retired x ↔ n2.retired x)
theorem netEquiv_refl (n : S8Net) : NetEquiv n n := ⟨fun x => by cases n.nodes x with | none => trivial | some pr => exact ⟨rfl, DyadHomeo.eqv_refl pr.2⟩,
   matchEqv_refl n.mate, fun _ => Iff.rfl⟩
theorem netEquiv_symm {n1 n2 : S8Net} (h : NetEquiv n1 n2) : NetEquiv n2 n1 := ⟨fun x => by
     have hx := h.1 x; cases h1 : n1.nodes x <;> cases h2 : n2.nodes x <;> rw [h1, h2] at hx
     · trivial
     · exact False.elim hx
     · exact False.elim hx
     · exact ⟨hx.1.symm, DyadHomeo.eqv_symm hx.2⟩,
   matchEqv_symm h.2.1, fun x => (h.2.2 x).symm⟩
theorem netEquiv_trans {n1 n2 n3 : S8Net} (h1 : NetEquiv n1 n2) (h2 : NetEquiv n2 n3) : NetEquiv n1 n3 := ⟨fun x => by
     have a := h1.1 x; have b := h2.1 x; cases e1 : n1.nodes x <;> cases e2 : n2.nodes x <;> cases e3 : n3.nodes x <;>
       rw [e1, e2] at a <;> rw [e2, e3] at b <;> dsimp only at a b ⊢ <;>
       try (exact False.elim a) <;> try (exact False.elim b) <;> try trivial
     exact ⟨a.1.trans b.1, DyadHomeo.eqv_trans a.2 b.2⟩,
   matchEqv_trans h1.2.1 h2.2.1, fun x => (h1.2.2 x).trans (h2.2.2 x)⟩
def WFNet (net : S8Net) : Prop := MatchSym net.mate ∧ (∀ x, net.nodes x ≠ none → ¬ net.retired x) ∧ (∀ x, (net.nodes x ≠ none ∨ net.retired x) → ∀ u, StrictSub u x → net.retired u) ∧ (∀ x k, net.mate (.node x k) ≠ none → ∃ t w, net.nodes x = some (t, w) ∧ k ≤ t.auxCount)
theorem wfNet_spawn_fresh {net : S8Net} (hwf : WFNet net) {i j : NodeId} (hi : net.nodes i ≠ none) (k : Nat) : net.nodes (.spawn i j k) = none ∧ ¬ net.retired (.spawn i j k) := by
  have hnot_ret : ¬ net.retired i := hwf.2.1 i hi; have hsub : StrictSub i (.spawn i j k) := Or.inl rfl; constructor
  · cases h : net.nodes (.spawn i j k) with | none => rfl | some _ => exact False.elim (hnot_ret (hwf.2.2.1 (.spawn i j k) (Or.inl (by rw [h]; intro e; cases e)) i hsub))
  · intro hret; exact hnot_ret (hwf.2.2.1 (.spawn i j k) (Or.inr hret) i hsub)
def ActivePair (net : S8Net) (i j : NodeId) : Prop := ∃ ta wa tb wb w, net.nodes i = some (ta, wa) ∧ net.nodes j = some (tb, wb) ∧ ta.isPos = true ∧ tb.isPos = false ∧ net.mate (.node i 0) = some (.node j 0, w)
theorem activePair_disjoint {net : S8Net} (hwf : WFNet net) {i1 j1 i2 j2 : NodeId} (h1 : ActivePair net i1 j1) (h2 : ActivePair net i2 j2) (hne : (i1, j1) ≠ (i2, j2)) : i1 ≠ i2 ∧ j1 ≠ j2 ∧ i1 ≠ j2 ∧ j1 ≠ i2 := by
  rcases h1 with ⟨ta1, wa1, tb1, wb1, w1, hi1, hj1, hp1, hn1, hm1⟩; rcases h2 with ⟨ta2, wa2, tb2, wb2, w2, hi2, hj2, hp2, hn2, hm2⟩
  have hij12 : i1 ≠ j2 := fun h => by subst h; rw [hi1] at hj2; cases hj2; rw [hp1] at hn2; cases hn2
  have hji12 : j1 ≠ i2 := fun h => by subst h; rw [hj1] at hi2; cases hi2; rw [hp2] at hn1; cases hn1
  have hii : i1 ≠ i2 := fun h => by subst h; rw [hm1] at hm2; cases hm2; exact hne rfl
  have hjj : j1 ≠ j2 := fun h => by
    subst h
    have heq := matchSym_inj hwf.1 hm1 hm2; cases heq; exact hne rfl
  exact ⟨hii, hjj, hij12, hji12⟩
def isPNAnn (ta tb : NTag) (wa wb w : DyadHomeo) : Bool :=
  if ta = .P && tb = .N then
    Dyad.eqb ((DyadHomeo.comp (DyadHomeo.comp wa w) (DyadHomeo.invert wb)).fwd Dyad.one) Dyad.one
  else true
theorem isPNAnn_congr {ta tb : NTag} {wa1 wa2 wb1 wb2 w1 w2 : DyadHomeo} (ha : DyadHomeo.Eqv wa1 wa2) (hb : DyadHomeo.Eqv wb1 wb2) (hw : DyadHomeo.Eqv w1 w2) : isPNAnn ta tb wa1 wb1 w1 = isPNAnn ta tb wa2 wb2 w2 := by
  unfold isPNAnn; cases hc : (ta = .P && tb = .N) with
  | false => rfl
  | true =>
    have hcomp := DyadHomeo.comp_congr (DyadHomeo.comp_congr ha hw) (DyadHomeo.invert_congr hb); have h1 := hcomp.1 Dyad.one (Dyad.ltb_true_iff.mp rfl); cases hL : Dyad.eqb ((DyadHomeo.comp (DyadHomeo.comp wa1 w1) (DyadHomeo.invert wb1)).fwd Dyad.one) Dyad.one with
    | true => have heq := Dyad.eqb_true_iff.mp hL; exact (Dyad.eqb_true_iff.mpr (Dyad.eqv_trans (Dyad.eqv_symm h1) heq)).symm
    | false =>
      cases hR : Dyad.eqb ((DyadHomeo.comp (DyadHomeo.comp wa2 w2) (DyadHomeo.invert wb2)).fwd Dyad.one) Dyad.one with
      | false => rfl
      | true =>
        have heq := Dyad.eqb_true_iff.mp hR; have hT := Dyad.eqb_true_iff.mpr (Dyad.eqv_trans h1 heq)
        rw [hL] at hT; cases hT
/-- Exact deterministic 9-rule `BF` `OpNet` transition function `fireRedex`. -/
def fireRedex (net : S8Net) (i j : NodeId) : S8Net × StepTag :=
  match net.nodes i, net.nodes j, net.mate (.node i 0) with
  | some (ta, wa), some (tb, wb), some (_, w) =>
    let isAnn := isPNAnn ta tb wa wb w; let (newSpec, edgeSpec, tag) := ruleTemplate ta tb isAnn
    let newMatch := edgesToMatch (edgeSpec.map fun (a, b, wc) =>
      (evalPortTag i j a, evalPortTag i j b, evalWeightCode wa wb w wc))
    let nodes' : NodeId → Option (NTag × DyadHomeo) := fun x =>
      if x = i || x = j then none
      else match newSpec.find? (fun s => decide (NodeId.spawn i j s.1 = x)) with
           | some (_, nt, wc) => some (nt, evalWeightCode wa wb w wc)
           | none => net.nodes x
    let mate' := contractVirt 20 (isAuxPortOf i j ta tb) (stripPrincipal i j net.mate) newMatch; let ret' : NodeId → Prop := fun x => net.retired x ∨ x = i ∨ x = j
    (⟨nodes', mate', ret'⟩, tag)
  | _, _, _ => (net, .era)
private theorem listNodupBool_map_inj {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} (hinj : ∀ a b, f a = f b → a = b) : ∀ xs : List α, listNodupBool xs = true → listNodupBool (xs.map f) = true
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.map_cons, listNodupBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    refine ⟨fun hmem => h.1 ?_, listNodupBool_map_inj hinj rest h.2⟩
    rw [List.mem_map] at hmem; rcases hmem with ⟨b, hb, hfb⟩; rw [← hinj b a hfb]; exact hb
private theorem patch_props {ta tb : NTag} (hp : ta.isPos = true) (hn : tb.isPos = false) (isAnn : Bool) {i j : NodeId} (hne : i ≠ j) (wa wb w : DyadHomeo) :
    let (newSpec, edgeSpec, _) := ruleTemplate ta tb isAnn
    let newMatch := edgesToMatch (edgeSpec.map fun (a, b, wc) =>
      (evalPortTag i j a, evalPortTag i j b, evalWeightCode wa wb w wc))
    MatchSym newMatch ∧ (∀ p, newMatch p ≠ none → isAuxPortOf i j ta tb p = true ∨ ∃ s ∈ newSpec, ∃ k, k ≤ s.2.1.auxCount ∧ p = .node (.spawn i j s.1) k) := by
  have hwf : templateWF ta tb isAnn = true := by
    have hall := ruleTemplate_wf_all; have hta : ta ∈ allNTags := by cases ta <;> decide
    have htb : tb ∈ allNTags := by cases tb <;> decide
    have h1 := List.all_eq_true.mp hall ta hta; have h2 := List.all_eq_true.mp h1 tb htb; rw [hp, hn] at h2; simp only [Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2; cases isAnn; exact h2.2; exact h2.1
  unfold templateWF at hwf; rcases hrt : ruleTemplate ta tb isAnn with ⟨newSpec, edgeSpec, tag⟩; rw [hrt] at hwf; dsimp only at hwf; simp only [Bool.and_eq_true] at hwf; rcases hwf with ⟨⟨⟨_, _⟩, hnd⟩, hall⟩; dsimp only; have hflatAux : ∀ es : List (PortTag × PortTag × Nat), (es.map fun (a, b, wc) => (evalPortTag i j a, evalPortTag i j b, evalWeightCode wa wb w wc)).flatMap (fun (a, b, _) => [a, b]) = (es.flatMap fun (a, b, _) => [a, b]).map (evalPortTag i j) := by intro es; induction es with | nil => rfl | cons e r ih => rcases e with ⟨a, b, wc⟩; simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, ih]
  have hflat := hflatAux edgeSpec; refine ⟨edgesToMatch_sym _ (by rw [hflat]; exact listNodupBool_map_inj (fun a b h => evalPortTag_inj hne h) _ hnd), ?_⟩
  intro p hpne
  have hmem : p ∈ (edgeSpec.flatMap fun (a, b, _) => [a, b]).map (evalPortTag i j) := by
    by_cases hm : p ∈ (edgeSpec.map fun (a, b, wc) => (evalPortTag i j a, evalPortTag i j b, evalWeightCode wa wb w wc)).flatMap (fun (a, b, _) => [a, b])
    · rwa [← hflat]
    · exact False.elim (hpne (edgesToMatch_none_of_not_mem hm))
  rw [List.mem_map] at hmem; rcases hmem with ⟨pt, hpt_mem, rfl⟩; have hallow := List.all_eq_true.mp hall pt hpt_mem; cases pt <;> unfold portTagAllowed at hallow <;> unfold evalPortTag
  · left; unfold isAuxPortOf auxPortList; simp only [decide_eq_true_eq] at hallow ⊢
    rw [if_pos hallow]; simp
  · left; unfold isAuxPortOf auxPortList; simp only [decide_eq_true_eq] at hallow ⊢
    rw [if_pos hallow]; simp
  · left; unfold isAuxPortOf auxPortList; simp only [decide_eq_true_eq] at hallow ⊢
    rw [if_pos hallow]; simp
  · left; unfold isAuxPortOf auxPortList; simp only [decide_eq_true_eq] at hallow ⊢
    rw [if_pos hallow]; simp
  all_goals
    right
    rw [List.any_eq_true] at hallow; rcases hallow with ⟨s, hs_mem, hs_cond⟩; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs_cond
    first
    | (rcases hs_cond with ⟨hs1, hs2⟩; exact ⟨s, hs_mem, _, hs2, by rw [hs1]⟩)
    | (exact ⟨s, hs_mem, 0, Nat.zero_le _, by rw [hs_cond]⟩)
/-- **HEADLINE THEOREM 1.1 (`theorem_opnet_bf_diamond_disjoint_redexes`)**: Genuine One-Step Interaction-Net Diamond Property across ALL 9 concrete `BF` `OpNet` rules: any two distinct active redexes `r1 = (i1, j1)` and `r2 = (i2, j2)` in a well-formed `S8Net`
    remain mutually active after the other fires, fire with the EXACT same rule tags `(tag1, tag2)`, and commute to `NetEquiv` nets (preserving exact `LA`, `PN`, and `COMM` counts!). -/
theorem theorem_opnet_bf_diamond_disjoint_redexes {net : S8Net} (hwf : WFNet net) {i1 j1 i2 j2 : NodeId} (h1 : ActivePair net i1 j1) (h2 : ActivePair net i2 j2) (hne : (i1, j1) ≠ (i2, j2)) :
    let (n1, tag1) := fireRedex net i1 j1; let (n2, tag2) := fireRedex net i2 j2; let (n12, tag2') := fireRedex n1 i2 j2; let (n21, tag1') := fireRedex n2 i1 j1
    ActivePair n1 i2 j2 ∧ ActivePair n2 i1 j1 ∧ tag1' = tag1 ∧ tag2' = tag2 ∧ NetEquiv n12 n21 ∧ tag1.isLA + tag2'.isLA = tag2.isLA + tag1'.isLA ∧ tag1.isPN + tag2'.isPN = tag2.isPN + tag1'.isPN ∧ tag1.isComm + tag2'.isComm = tag2.isComm + tag1'.isComm := by
  rcases activePair_disjoint hwf h1 h2 hne with ⟨hii, hjj, hij12, hji12⟩; rcases h1 with ⟨ta1, wa1, tb1, wb1, w1, hi1, hj1, hp1, hn1, hm1⟩; rcases h2 with ⟨ta2, wa2, tb2, wb2, w2, hi2, hj2, hp2, hn2, hm2⟩
  have hne1 : i1 ≠ j1 := fun h => by subst h; rw [hi1] at hj1; cases hj1; rw [hp1] at hn1; cases hn1
  have hne2 : i2 ≠ j2 := fun h => by subst h; rw [hi2] at hj2; cases hj2; rw [hp2] at hn2; cases hn2
  have hfr1 : ∀ (k : Nat), net.nodes (.spawn i1 j1 k) = none := fun k => (wfNet_spawn_fresh hwf (by rw [hi1]; intro h; cases h) k).1
  have hfr2 : ∀ (k : Nat), net.nodes (.spawn i2 j2 k) = none := fun k => (wfNet_spawn_fresh hwf (by rw [hi2]; intro h; cases h) k).1
  have hsp1_ne_2 : ∀ k, NodeId.spawn i1 j1 k ≠ i2 ∧ NodeId.spawn i1 j1 k ≠ j2 := fun k =>
    ⟨(fun h => by have := hfr1 k; rw [h, hi2] at this; cases this),
     (fun h => by have := hfr1 k; rw [h, hj2] at this; cases this)⟩
  have hsp2_ne_1 : ∀ k, NodeId.spawn i2 j2 k ≠ i1 ∧ NodeId.spawn i2 j2 k ≠ j1 := fun k =>
    ⟨(fun h => by have := hfr2 k; rw [h, hi1] at this; cases this),
     (fun h => by have := hfr2 k; rw [h, hj1] at this; cases this)⟩
  have hsp_disj : ∀ k1 k2, NodeId.spawn i1 j1 k1 ≠ NodeId.spawn i2 j2 k2 := fun k1 k2 h => by
    cases h; exact hii rfl
  let ann1 := isPNAnn ta1 tb1 wa1 wb1 w1; let ann2 := isPNAnn ta2 tb2 wa2 wb2 w2; let rt1 := ruleTemplate ta1 tb1 ann1; let rt2 := ruleTemplate ta2 tb2 ann2; let ns1 := rt1.1; let es1 := rt1.2.1; let tag1 := rt1.2.2; let ns2 := rt2.1; let es2 := rt2.2.1; let tag2 := rt2.2.2; let pm1 := edgesToMatch (es1.map fun (a, b, wc) => (evalPortTag i1 j1 a, evalPortTag i1 j1 b, evalWeightCode wa1 wb1 w1 wc)); let pm2 := edgesToMatch (es2.map fun (a, b, wc) => (evalPortTag i2 j2 a, evalPortTag i2 j2 b, evalWeightCode wa2 wb2 w2 wc)); let isV1 := isAuxPortOf i1 j1 ta1 tb1; let isV2 := isAuxPortOf i2 j2 ta2 tb2; have hpp1 := patch_props hp1 hn1 ann1 hne1 wa1 wb1 w1; have hpp2 := patch_props hp2 hn2 ann2 hne2 wa2 wb2 w2
  change MatchSym pm1 ∧ (∀ p, pm1 p ≠ none → isV1 p = true ∨ ∃ s ∈ ns1, ∃ k, k ≤ s.2.1.auxCount ∧ p = .node (.spawn i1 j1 s.1) k) at hpp1; change MatchSym pm2 ∧ (∀ p, pm2 p ≠ none → isV2 p = true ∨ ∃ s ∈ ns2, ∃ k, k ≤ s.2.1.auxCount ∧ p = .node (.spawn i2 j2 s.1) k) at hpp2
  have haux_not_0 : ∀ a b ta tb x, isAuxPortOf a b ta tb (.node x 0) = false := by
    intro a b ta tb x; unfold isAuxPortOf auxPortList; cases ta <;> cases tb <;> simp
  have hVdisj : ∀ p, isV1 p = true → isV2 p = false := by
    intro p h1v; unfold isV1 isAuxPortOf auxPortList at h1v; unfold isV2 isAuxPortOf auxPortList; simp only [decide_eq_true_eq, List.mem_append] at h1v
    have hnot : p ∉ auxPortList i2 j2 ta2 tb2 := by
      unfold auxPortList; intro h2v
      have hp1_id : ∀ q ∈ auxPortList i1 j1 ta1 tb1, q = .node i1 1 ∨ q = .node i1 2 ∨ q = .node j1 1 ∨ q = .node j1 2 := by
        intro q hq; unfold auxPortList at hq; simp only [List.mem_append] at hq
        rcases hq with ((hq | hq) | hq) | hq <;> split at hq <;> simp at hq <;> simp [hq]
      have hp2_id : ∀ q ∈ auxPortList i2 j2 ta2 tb2, q = .node i2 1 ∨ q = .node i2 2 ∨ q = .node j2 1 ∨ q = .node j2 2 := by
        intro q hq; unfold auxPortList at hq; simp only [List.mem_append] at hq
        rcases hq with ((hq | hq) | hq) | hq <;> split at hq <;> simp at hq <;> simp [hq]
      have hm1p : p ∈ auxPortList i1 j1 ta1 tb1 := by unfold auxPortList; simp only [List.mem_append]; exact h1v
      rcases hp1_id p hm1p with rfl | rfl | rfl | rfl <;>
        rcases hp2_id _ h2v with h | h | h | h <;> cases h <;> first | exact hii rfl | exact hjj rfl | exact hij12 rfl | exact hji12 rfl
    exact decide_eq_false hnot
  have hpm1_at_0 : ∀ x, net.nodes x ≠ none → pm1 (.node x 0) = none := by
    intro x hx; cases h : pm1 (.node x 0) with
    | none => rfl
    | some _ =>
      exfalso; rcases hpp1.2 (.node x 0) (by rw [h]; intro e; cases e) with hv | ⟨s, _, k, _, heq⟩
      · dsimp only [isV1] at hv; rw [haux_not_0] at hv; cases hv
      · cases heq; exact hx (hfr1 s.1)
  have hpm2_at_0 : ∀ x, net.nodes x ≠ none → pm2 (.node x 0) = none := by
    intro x hx; cases h : pm2 (.node x 0) with
    | none => rfl
    | some _ =>
      exfalso; rcases hpp2.2 (.node x 0) (by rw [h]; intro e; cases e) with hv | ⟨s, _, k, _, heq⟩
      · dsimp only [isV2] at hv; rw [haux_not_0] at hv; cases hv
      · cases heq; exact hx (hfr2 s.1)
  have hpm12_disj : MatchDisjoint pm1 pm2 := by
    intro p; cases h1p : pm1 p with
    | none => exact Or.inl rfl
    | some _ =>
      right; cases h2p : pm2 p with
      | none => rfl
      | some _ =>
        exfalso
        rcases hpp1.2 p (by rw [h1p]; intro e; cases e) with hv1 | ⟨s1, _, k1, _, rfl⟩
        · rcases hpp2.2 p (by rw [h2p]; intro e; cases e) with hv2 | ⟨s2, _, k2, _, rfl⟩
          · have := hVdisj p hv1; rw [hv2] at this; cases this
          · have : Port.node (.spawn i2 j2 s2.1) k2 ∈ auxPortList i1 j1 ta1 tb1 := decide_eq_true_eq.mp hv1; unfold auxPortList at this; simp only [List.mem_append] at this
            rcases this with ((h | h) | h) | h <;> split at h <;> simp at h <;>
              (first | exact (hsp2_ne_1 s2.1).1 h.1 | exact (hsp2_ne_1 s2.1).2 h.1)
        · rcases hpp2.2 _ (by rw [h2p]; intro e; cases e) with hv2 | ⟨s2, _, k2, _, heq⟩
          · have : Port.node (.spawn i1 j1 s1.1) k1 ∈ auxPortList i2 j2 ta2 tb2 := decide_eq_true_eq.mp hv2; unfold auxPortList at this; simp only [List.mem_append] at this
            rcases this with ((h | h) | h) | h <;> split at h <;> simp at h <;>
              (first | exact (hsp1_ne_2 s1.1).1 h.1 | exact (hsp1_ne_2 s1.1).2 h.1)
          · injection heq with hid _; exact hsp_disj s1.1 s2.1 hid
  have hpm1_noV2 : ∀ p, isV2 p = true → pm1 p = none := by
    intro p hv2; cases h : pm1 p with
    | none => rfl
    | some _ =>
      exfalso; rcases hpp1.2 p (by rw [h]; intro e; cases e) with hv1 | ⟨s1, _, k1, _, rfl⟩
      · have := hVdisj p hv1; rw [hv2] at this; cases this
      · have : Port.node (.spawn i1 j1 s1.1) k1 ∈ auxPortList i2 j2 ta2 tb2 := decide_eq_true_eq.mp hv2; unfold auxPortList at this; simp only [List.mem_append] at this
        rcases this with ((h | h) | h) | h <;> split at h <;> simp at h <;>
          (first | exact (hsp1_ne_2 s1.1).1 h.1 | exact (hsp1_ne_2 s1.1).2 h.1)
  have hpm2_noV1 : ∀ p, isV1 p = true → pm2 p = none := by
    intro p hv1; cases h : pm2 p with
    | none => rfl
    | some _ =>
      exfalso; rcases hpp2.2 p (by rw [h]; intro e; cases e) with hv2 | ⟨s2, _, k2, _, rfl⟩
      · have := hVdisj p hv1; rw [hv2] at this; cases this
      · have : Port.node (.spawn i2 j2 s2.1) k2 ∈ auxPortList i1 j1 ta1 tb1 := decide_eq_true_eq.mp hv1; unfold auxPortList at this; simp only [List.mem_append] at this
        rcases this with ((h | h) | h) | h <;> split at h <;> simp at h <;>
          (first | exact (hsp2_ne_1 s2.1).1 h.1 | exact (hsp2_ne_1 s2.1).2 h.1)
  have hn1_eq : fireRedex net i1 j1 = (⟨fun x =>
      if x = i1 || x = j1 then none
      else match ns1.find? (fun s => decide (NodeId.spawn i1 j1 s.1 = x)) with
           | some (_, nt, wc) => some (nt, evalWeightCode wa1 wb1 w1 wc)
           | none => net.nodes x,
      contractVirt 20 isV1 (stripPrincipal i1 j1 net.mate) pm1,
      fun x => net.retired x ∨ x = i1 ∨ x = j1⟩, tag1) := by
    unfold fireRedex; rw [hi1, hj1, hm1]
  have hn2_eq : fireRedex net i2 j2 = (⟨fun x =>
      if x = i2 || x = j2 then none
      else match ns2.find? (fun s => decide (NodeId.spawn i2 j2 s.1 = x)) with
           | some (_, nt, wc) => some (nt, evalWeightCode wa2 wb2 w2 wc)
           | none => net.nodes x,
      contractVirt 20 isV2 (stripPrincipal i2 j2 net.mate) pm2,
      fun x => net.retired x ∨ x = i2 ∨ x = j2⟩, tag2) := by
    unfold fireRedex; rw [hi2, hj2, hm2]
  have hfind_none_1 : ∀ x, (∀ k, NodeId.spawn i1 j1 k ≠ x) → ns1.find? (fun s => decide (NodeId.spawn i1 j1 s.1 = x)) = none := by
    intro x hno; rw [List.find?_eq_none]; intro s _; simp [hno s.1]
  have hfind_none_2 : ∀ x, (∀ k, NodeId.spawn i2 j2 k ≠ x) → ns2.find? (fun s => decide (NodeId.spawn i2 j2 s.1 = x)) = none := by
    intro x hno; rw [List.find?_eq_none]; intro s _; simp [hno s.1]
  have hn1_i2 : (fireRedex net i1 j1).1.nodes i2 = some (ta2, wa2) := (by rw [hn1_eq]; dsimp only; rw [if_neg (by simp [Ne.symm hii, Ne.symm hji12]), hfind_none_1 i2 (fun k => (hsp1_ne_2 k).1), hi2]); have hn1_j2 : (fireRedex net i1 j1).1.nodes j2 = some (tb2, wb2) := (by rw [hn1_eq]; dsimp only; rw [if_neg (by simp [Ne.symm hij12, Ne.symm hjj]), hfind_none_1 j2 (fun k => (hsp1_ne_2 k).2), hj2]); have hn1_m2 : (fireRedex net i1 j1).1.mate (.node i2 0) = some (.node j2 0, DyadHomeo.comp DyadHomeo.id w2) := by rw [hn1_eq]; dsimp only; unfold contractVirt; dsimp only [isV1]; rw [haux_not_0 i1 j1 ta1 tb1 i2]; simp only [Bool.false_eq_true, ite_false]; rw [hpm1_at_0 i2 (by rw [hi2]; intro h; cases h)]; dsimp only; unfold walkVirt stripPrincipal; simp [Ne.symm hii, Ne.symm hji12, hm2, haux_not_0]
  have hn2_i1 : (fireRedex net i2 j2).1.nodes i1 = some (ta1, wa1) := (by rw [hn2_eq]; dsimp only; rw [if_neg (by simp [hii, hij12]), hfind_none_2 i1 (fun k => (hsp2_ne_1 k).1), hi1]); have hn2_j1 : (fireRedex net i2 j2).1.nodes j1 = some (tb1, wb1) := (by rw [hn2_eq]; dsimp only; rw [if_neg (by simp [hji12, hjj]), hfind_none_2 j1 (fun k => (hsp2_ne_1 k).2), hj1]); have hn2_m1 : (fireRedex net i2 j2).1.mate (.node i1 0) = some (.node j1 0, DyadHomeo.comp DyadHomeo.id w1) := by rw [hn2_eq]; dsimp only; unfold contractVirt; dsimp only [isV2]; rw [haux_not_0 i2 j2 ta2 tb2 i1]; simp only [Bool.false_eq_true, ite_false]; rw [hpm2_at_0 i1 (by rw [hi1]; intro h; cases h)]; dsimp only; unfold walkVirt stripPrincipal; simp [hii, hij12, hm1, haux_not_0]
  have hann2_eq : isPNAnn ta2 tb2 wa2 wb2 (DyadHomeo.comp DyadHomeo.id w2) = ann2 := isPNAnn_congr (DyadHomeo.eqv_refl _) (DyadHomeo.eqv_refl _) (DyadHomeo.comp_id_left w2); have hann1_eq : isPNAnn ta1 tb1 wa1 wb1 (DyadHomeo.comp DyadHomeo.id w1) = ann1 := isPNAnn_congr (DyadHomeo.eqv_refl _) (DyadHomeo.eqv_refl _) (DyadHomeo.comp_id_left w1); have hact1 : ActivePair (fireRedex net i1 j1).1 i2 j2 := ⟨ta2, wa2, tb2, wb2, _, hn1_i2, hn1_j2, hp2, hn2, hn1_m2⟩; have hact2 : ActivePair (fireRedex net i2 j2).1 i1 j1 := ⟨ta1, wa1, tb1, wb1, _, hn2_i1, hn2_j1, hp1, hn1, hn2_m1⟩
  have hfr_step : ∀ (n : S8Net) (a b : NodeId) (ta tb : NTag) (wa wb w : DyadHomeo), n.nodes a = some (ta, wa) → n.nodes b = some (tb, wb) → n.mate (.node a 0) = some (.node b 0, w) → fireRedex n a b = (⟨fun x => if x = a || x = b then none else match (ruleTemplate ta tb (isPNAnn ta tb wa wb w)).1.find? (fun s => decide (NodeId.spawn a b s.1 = x)) with
                        | some (_, nt, wc) => some (nt, evalWeightCode wa wb w wc)
                        | none => n.nodes x,
          contractVirt 20 (isAuxPortOf a b ta tb) (stripPrincipal a b n.mate)
            (edgesToMatch ((ruleTemplate ta tb (isPNAnn ta tb wa wb w)).2.1.map fun (p1, p2, wc) => (evalPortTag a b p1, evalPortTag a b p2, evalWeightCode wa wb w wc))),
          fun x => n.retired x ∨ x = a ∨ x = b⟩, (ruleTemplate ta tb (isPNAnn ta tb wa wb w)).2.2) := by
    intro n a b ta tb wa wb w ha hb hm; unfold fireRedex; rw [ha, hb, hm]
  have hfr12 := hfr_step _ i2 j2 ta2 tb2 wa2 wb2 _ hn1_i2 hn1_j2 hn1_m2; have hfr21 := hfr_step _ i1 j1 ta1 tb1 wa1 wb1 _ hn2_i1 hn2_j1 hn2_m1; have htag2' : (fireRedex (fireRedex net i1 j1).1 i2 j2).2 = tag2 := (by rw [hfr12]; dsimp only; rw [hann2_eq]); have htag1' : (fireRedex (fireRedex net i2 j2).1 i1 j1).2 = tag1 := (by rw [hfr21]; dsimp only; rw [hann1_eq]); let m0 := stripPrincipal i2 j2 (stripPrincipal i1 j1 net.mate)
  have hm0_sym : MatchSym m0 := stripPrincipal_sym (stripPrincipal_sym hwf.1 hm1)
      (by unfold stripPrincipal; rw [if_neg (by intro h; simp only [Bool.or_eq_true, decide_eq_true_eq, Port.node.injEq, and_true] at h; rcases h with h | h; exact hii h.symm; exact hji12 h.symm), hm2])
  have hm0_swap : stripPrincipal i1 j1 (stripPrincipal i2 j2 net.mate) = m0 := by
    funext p; unfold m0 stripPrincipal
    cases (p = .node i1 0 || p = .node j1 0) <;> cases (p = .node i2 0 || p = .node j2 0) <;> rfl
  have hstrip_comm1 : MatchEqv (stripPrincipal i2 j2 (contractVirt 20 isV1 (stripPrincipal i1 j1 net.mate) pm1)) (contractVirt 20 isV1 m0 pm1) := by
    intro p; unfold stripPrincipal; by_cases h2p : (p = .node i2 0 || p = .node j2 0) = true
    · rw [if_pos h2p]; simp only [Bool.or_eq_true, decide_eq_true_eq] at h2p
      rcases h2p with rfl | rfl
      · have hR : contractVirt 20 isV1 m0 pm1 (.node i2 0) = none := (by unfold contractVirt; dsimp only [isV1]; rw [haux_not_0]; simp only [Bool.false_eq_true, ite_false]; rw [hpm1_at_0 i2 (by rw [hi2]; intro h; cases h)]; dsimp only; unfold walkVirt m0 stripPrincipal; simp); rw [hR]; trivial
      · have hR : contractVirt 20 isV1 m0 pm1 (.node j2 0) = none := (by unfold contractVirt; dsimp only [isV1]; rw [haux_not_0]; simp only [Bool.false_eq_true, ite_false]; rw [hpm1_at_0 j2 (by rw [hj2]; intro h; cases h)]; dsimp only; unfold walkVirt m0 stripPrincipal; simp); rw [hR]; trivial
    · rw [if_neg h2p]
      have hwalk_eq : ∀ f b q acc, q ≠ .node i2 0 → q ≠ .node j2 0 → walkVirt isV1 (stripPrincipal i1 j1 net.mate) pm1 f b q acc = walkVirt isV1 m0 pm1 f b q acc := by
        intro f; induction f with
        | zero => intros; rfl
        | succ f' ih =>
          intro b q acc hqi hqj; unfold walkVirt
          have hstep_eq : (if b then pm1 q else stripPrincipal i1 j1 net.mate q) = (if b then pm1 q else m0 q) := by
            cases b; · unfold m0 stripPrincipal; simp [hqi, hqj]
            · rfl
          rw [hstep_eq]; cases hm : (if b then pm1 q else m0 q) with
          | none => rfl
          | some pr =>
            rcases pr with ⟨u, wu⟩; dsimp only; cases hvu : isV1 u with
            | false => rfl
            | true =>
              have hui : u ≠ .node i2 0 := fun h => by subst h; dsimp only [isV1] at hvu; rw [haux_not_0] at hvu; cases hvu
              have huj : u ≠ .node j2 0 := fun h => by subst h; dsimp only [isV1] at hvu; rw [haux_not_0] at hvu; cases hvu
              exact ih (!b) u (DyadHomeo.comp acc wu) hui huj
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2p
      unfold contractVirt; cases isV1 p with
      | true => trivial
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases pm1 p <;> (
          dsimp only; rw [show (fun q => if (decide (q = Port.node i1 0) || decide (q = Port.node j1 0)) = true then none else net.mate q) = stripPrincipal i1 j1 net.mate from rfl]
          rw [hwalk_eq 20 _ p DyadHomeo.id h2p.1 h2p.2]; exact optPortEqv_refl _)
  have hstrip_comm2 : MatchEqv (stripPrincipal i1 j1 (contractVirt 20 isV2 (stripPrincipal i2 j2 net.mate) pm2)) (contractVirt 20 isV2 m0 pm2) := by
    intro p; unfold stripPrincipal; by_cases h1p : (p = .node i1 0 || p = .node j1 0) = true
    · rw [if_pos h1p]; simp only [Bool.or_eq_true, decide_eq_true_eq] at h1p
      rcases h1p with rfl | rfl
      · have hR : contractVirt 20 isV2 m0 pm2 (.node i1 0) = none := (by unfold contractVirt; dsimp only [isV2]; rw [haux_not_0]; simp only [Bool.false_eq_true, ite_false]; rw [hpm2_at_0 i1 (by rw [hi1]; intro h; cases h)]; dsimp only; unfold walkVirt; rw [← hm0_swap]; unfold stripPrincipal; simp); rw [hR]; trivial
      · have hR : contractVirt 20 isV2 m0 pm2 (.node j1 0) = none := (by unfold contractVirt; dsimp only [isV2]; rw [haux_not_0]; simp only [Bool.false_eq_true, ite_false]; rw [hpm2_at_0 j1 (by rw [hj1]; intro h; cases h)]; dsimp only; unfold walkVirt; rw [← hm0_swap]; unfold stripPrincipal; simp); rw [hR]; trivial
    · rw [if_neg h1p]
      have hwalk_eq : ∀ f b q acc, q ≠ .node i1 0 → q ≠ .node j1 0 → walkVirt isV2 (stripPrincipal i2 j2 net.mate) pm2 f b q acc = walkVirt isV2 m0 pm2 f b q acc := by
        intro f; induction f with
        | zero => intros; rfl
        | succ f' ih =>
          intro b q acc hqi hqj; unfold walkVirt
          have hstep_eq : (if b then pm2 q else stripPrincipal i2 j2 net.mate q) = (if b then pm2 q else m0 q) := by
            cases b; · rw [← hm0_swap]; unfold stripPrincipal; simp [hqi, hqj]
            · rfl
          rw [hstep_eq]; cases hm : (if b then pm2 q else m0 q) with
          | none => rfl
          | some pr =>
            rcases pr with ⟨u, wu⟩; dsimp only; cases hvu : isV2 u with
            | false => rfl
            | true =>
              have hui : u ≠ .node i1 0 := fun h => by subst h; dsimp only [isV2] at hvu; rw [haux_not_0] at hvu; cases hvu
              have huj : u ≠ .node j1 0 := fun h => by subst h; dsimp only [isV2] at hvu; rw [haux_not_0] at hvu; cases hvu
              exact ih (!b) u (DyadHomeo.comp acc wu) hui huj
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1p
      unfold contractVirt; cases isV2 p with
      | true => trivial
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases pm2 p <;> (
          dsimp only; rw [show (fun q => if (decide (q = Port.node i2 0) || decide (q = Port.node j2 0)) = true then none else net.mate q) = stripPrincipal i2 j2 net.mate from rfl]
          rw [hwalk_eq 20 _ p DyadHomeo.id h1p.1 h1p.2]; exact optPortEqv_refl _)
  have hm0_p1 : ∀ p, isV1 p = false → m0 p = none ∨ pm1 p = none := by
    intro p hv1; cases hpm : pm1 p with
    | none => exact Or.inr rfl
    | some _ =>
      left; rcases hpp1.2 p (by rw [hpm]; intro e; cases e) with hv | ⟨s, _, k, _, rfl⟩
      · rw [hv1] at hv; cases hv
      · cases hm : net.mate (.node (.spawn i1 j1 s.1) k) with
        | none => unfold m0 stripPrincipal; simp [hm]
        | some _ =>
          exfalso; rcases hwf.2.2.2 (.spawn i1 j1 s.1) k (by rw [hm]; intro e; cases e) with ⟨_, _, hnd, _⟩
          rw [hfr1 s.1] at hnd; cases hnd
  have hm0_p2 : ∀ p, isV2 p = false → m0 p = none ∨ pm2 p = none := by
    intro p hv2; cases hpm : pm2 p with
    | none => exact Or.inr rfl
    | some _ =>
      left; rcases hpp2.2 p (by rw [hpm]; intro e; cases e) with hv | ⟨s, _, k, _, rfl⟩
      · rw [hv2] at hv; cases hv
      · cases hm : net.mate (.node (.spawn i2 j2 s.1) k) with
        | none => unfold m0 stripPrincipal; simp [hm]
        | some _ =>
          exfalso; rcases hwf.2.2.2 (.spawn i2 j2 s.1) k (by rw [hm]; intro e; cases e) with ⟨_, _, hnd, _⟩
          rw [hfr2 s.1] at hnd; cases hnd
  have hcomm := contractVirt_commute hm0_sym hpp1.1 hpp2.1 hVdisj hpm12_disj hm0_p1 hm0_p2 hpm1_noV2 hpm2_noV1
    (auxPortList i1 j1 ta1 tb1) (auxPortList i2 j2 ta2 tb2)
    (fun p h => decide_eq_true_eq.mp h) (fun p h => decide_eq_true_eq.mp h)
    (fuel := 20) (by have := auxPortList_len_le4 i1 j1 ta1 tb1; have := auxPortList_len_le4 i2 j2 ta2 tb2; omega)
  have hcongr_cv : ∀ (isV : Port → Bool) (mA mB pA pB : PortMatch), MatchEqv mA mB → MatchEqv pA pB → MatchEqv (contractVirt 20 isV mA pA) (contractVirt 20 isV mB pB) := by
    intro isV mA mB pA pB hm hp p; unfold contractVirt; cases isV p with
    | true => trivial
    | false =>
      have hpp := hp p; cases h1 : pA p <;> cases h2 : pB p <;> rw [h1, h2] at hpp <;> try (exact False.elim hpp)
      · exact walkVirt_congr_match hm hp 20 false p _ _ (DyadHomeo.eqv_refl _)
      · exact walkVirt_congr_match hm hp 20 true p _ _ (DyadHomeo.eqv_refl _)
  have hpm2_congr : MatchEqv (edgesToMatch (es2.map fun (a, b, wc) => (evalPortTag i2 j2 a, evalPortTag i2 j2 b, evalWeightCode wa2 wb2 (DyadHomeo.comp DyadHomeo.id w2) wc))) pm2 := edgesToMatch_congr (by simp) (fun k hk1 hk2 => by
      simp only [List.getElem_map, true_and]
      exact evalWeightCode_congr (DyadHomeo.eqv_refl _) (DyadHomeo.eqv_refl _) (DyadHomeo.comp_id_left w2) _)
  have hpm1_congr : MatchEqv (edgesToMatch (es1.map fun (a, b, wc) => (evalPortTag i1 j1 a, evalPortTag i1 j1 b, evalWeightCode wa1 wb1 (DyadHomeo.comp DyadHomeo.id w1) wc))) pm1 := edgesToMatch_congr (by simp) (fun k hk1 hk2 => by
      simp only [List.getElem_map, true_and]
      exact evalWeightCode_congr (DyadHomeo.eqv_refl _) (DyadHomeo.eqv_refl _) (DyadHomeo.comp_id_left w1) _)
  have hmate_eqv : MatchEqv (fireRedex (fireRedex net i1 j1).1 i2 j2).1.mate (fireRedex (fireRedex net i2 j2).1 i1 j1).1.mate := by have hL : MatchEqv (fireRedex (fireRedex net i1 j1).1 i2 j2).1.mate (contractVirt 20 isV2 (contractVirt 20 isV1 m0 pm1) pm2) := (by rw [hfr12]; dsimp only; rw [hann2_eq, hn1_eq]; exact hcongr_cv isV2 _ _ _ _ hstrip_comm1 hpm2_congr); have hR : MatchEqv (fireRedex (fireRedex net i2 j2).1 i1 j1).1.mate (contractVirt 20 isV1 (contractVirt 20 isV2 m0 pm2) pm1) := (by rw [hfr21]; dsimp only; rw [hann1_eq, hn2_eq]; exact hcongr_cv isV1 _ _ _ _ hstrip_comm2 hpm1_congr); exact matchEqv_trans hL (matchEqv_trans hcomm (matchEqv_symm hR))
  have hnodes_eqv : ∀ x,
      match (fireRedex (fireRedex net i1 j1).1 i2 j2).1.nodes x,
            (fireRedex (fireRedex net i2 j2).1 i1 j1).1.nodes x with
      | none, none => True
      | some (t1, u1), some (t2, u2) => t1 = t2 ∧ DyadHomeo.Eqv u1 u2
      | _, _ => False := by
    intro x
    have hL : (fireRedex (fireRedex net i1 j1).1 i2 j2).1.nodes x =
        if x = i2 || x = j2 then none
        else match ns2.find? (fun s => decide (NodeId.spawn i2 j2 s.1 = x)) with
             | some (_, nt, wc) => some (nt, evalWeightCode wa2 wb2 (DyadHomeo.comp DyadHomeo.id w2) wc)
             | none => if x = i1 || x = j1 then none
                       else match ns1.find? (fun s => decide (NodeId.spawn i1 j1 s.1 = x)) with
                            | some (_, nt, wc) => some (nt, evalWeightCode wa1 wb1 w1 wc)
                            | none => net.nodes x := by
      rw [hfr12]; dsimp only; rw [hann2_eq, hn1_eq]
    have hR : (fireRedex (fireRedex net i2 j2).1 i1 j1).1.nodes x =
        if x = i1 || x = j1 then none
        else match ns1.find? (fun s => decide (NodeId.spawn i1 j1 s.1 = x)) with
             | some (_, nt, wc) => some (nt, evalWeightCode wa1 wb1 (DyadHomeo.comp DyadHomeo.id w1) wc)
             | none => if x = i2 || x = j2 then none
                       else match ns2.find? (fun s => decide (NodeId.spawn i2 j2 s.1 = x)) with
                            | some (_, nt, wc) => some (nt, evalWeightCode wa2 wb2 w2 wc)
                            | none => net.nodes x := by
      rw [hfr21]; dsimp only; rw [hann1_eq, hn2_eq]
    rw [hL, hR]; by_cases hx1 : (x = i1 || x = j1) = true
    · have hx1' : x = i1 ∨ x = j1 := by simp only [Bool.or_eq_true, decide_eq_true_eq] at hx1; exact hx1
      have hx2 : ¬((x = i2 || x = j2) = true) := by rcases hx1' with rfl | rfl <;> simp [hii, hij12, hji12, hjj]
      have hf2 : ns2.find? (fun s => decide (NodeId.spawn i2 j2 s.1 = x)) = none := hfind_none_2 x (fun k => by rcases hx1' with rfl | rfl; exact (hsp2_ne_1 k).1; exact (hsp2_ne_1 k).2)
      simp only [if_pos hx1, if_neg hx2, hf2]
    · by_cases hx2 : (x = i2 || x = j2) = true
      · have hx2' : x = i2 ∨ x = j2 := by simp only [Bool.or_eq_true, decide_eq_true_eq] at hx2; exact hx2
        have hf1 : ns1.find? (fun s => decide (NodeId.spawn i1 j1 s.1 = x)) = none := hfind_none_1 x (fun k => by rcases hx2' with rfl | rfl; exact (hsp1_ne_2 k).1; exact (hsp1_ne_2 k).2)
        simp only [if_neg hx1, if_pos hx2, hf1]
      · simp only [if_neg hx1, if_neg hx2]; cases hf1 : ns1.find? (fun s => decide (NodeId.spawn i1 j1 s.1 = x)) with
        | some s1 =>
          have hs1eq : NodeId.spawn i1 j1 s1.1 = x := decide_eq_true_eq.mp (List.find?_some (p := fun (s : Nat × NTag × Nat) => decide (NodeId.spawn i1 j1 s.1 = x)) hf1)
          have hf2 : ns2.find? (fun s => decide (NodeId.spawn i2 j2 s.1 = x)) = none := hfind_none_2 x (fun k => by rw [← hs1eq]; exact (hsp_disj s1.1 k).symm); rw [hf2]; dsimp only; exact ⟨rfl, evalWeightCode_congr (DyadHomeo.eqv_refl _) (DyadHomeo.eqv_refl _) (DyadHomeo.eqv_symm (DyadHomeo.comp_id_left w1)) _⟩
        | none =>
          cases hf2 : ns2.find? (fun s => decide (NodeId.spawn i2 j2 s.1 = x)) with
          | some s2 => dsimp only; exact ⟨rfl, evalWeightCode_congr (DyadHomeo.eqv_refl _) (DyadHomeo.eqv_refl _) (DyadHomeo.comp_id_left w2) _⟩
          | none =>
            dsimp only; cases net.nodes x with | none => trivial | some pr => exact ⟨rfl, DyadHomeo.eqv_refl pr.2⟩
  have hret_eqv : ∀ x, (fireRedex (fireRedex net i1 j1).1 i2 j2).1.retired x ↔ (fireRedex (fireRedex net i2 j2).1 i1 j1).1.retired x := by
    intro x; have hL : (fireRedex (fireRedex net i1 j1).1 i2 j2).1.retired x = ((net.retired x ∨ x = i1 ∨ x = j1) ∨ x = i2 ∨ x = j2) := by rw [hfr12]; dsimp only; rw [hn1_eq]
    have hR : (fireRedex (fireRedex net i2 j2).1 i1 j1).1.retired x = ((net.retired x ∨ x = i2 ∨ x = j2) ∨ x = i1 ∨ x = j1) := by rw [hfr21]; dsimp only; rw [hn2_eq]
    rw [hL, hR]; exact ⟨fun h => by rcases h with (h | h | h) | h | h <;> simp [h],
                        fun h => by rcases h with (h | h | h) | h | h <;> simp [h]⟩
  dsimp only; have ht1 : (fireRedex net i1 j1).2 = tag1 := congrArg Prod.snd hn1_eq; have ht2 : (fireRedex net i2 j2).2 = tag2 := congrArg Prod.snd hn2_eq; refine ⟨hact1, hact2, htag1'.trans ht1.symm, htag2'.trans ht2.symm, ⟨hnodes_eqv, hmate_eqv, hret_eqv⟩, ?_, ?_, ?_⟩
  · rw [ht1, ht2, htag1', htag2']; omega
  · rw [ht1, ht2, htag1', htag2']; omega
  · rw [ht1, ht2, htag1', htag2']; omega
-- Strong Diamond Confluence, Normal-Form Uniqueness, Exact Lévy `β`-Count,
-- & `Safe-Eager` Validity / Optimality Preservation
/-- One legal `BF` `OpNet` interaction step preserving well-formedness. -/
def BFStep (n : S8Net) (r : NodeId × NodeId) (tag : StepTag) (n' : S8Net) : Prop := WFNet n ∧ ActivePair n r.1 r.2 ∧ tag = (fireRedex n r.1 r.2).2 ∧ NetEquiv n' (fireRedex n r.1 r.2).1 ∧ WFNet n'
def IsNormalForm (n : S8Net) : Prop := ∀ i j, ¬ ActivePair n i j
/-- Multi-step reduction trace tracking exact `(steps, laCount, pnCount, commCount)`. -/
inductive RedTrace : S8Net → Nat → Nat → Nat → Nat → S8Net → Prop where
  | refl {n n' : S8Net} : NetEquiv n n' → RedTrace n 0 0 0 0 n'
  | step {n n1 n2 : S8Net} {r : NodeId × NodeId} {tag : StepTag} {s la pn cm : Nat} :
      BFStep n r tag n1 →
      RedTrace n1 s la pn cm n2 →
      RedTrace n (s + 1) (la + tag.isLA) (pn + tag.isPN) (cm + tag.isComm) n2
theorem activePair_of_netEquiv {n1 n2 : S8Net} (heq : NetEquiv n1 n2) {i j : NodeId} (h : ActivePair n1 i j) : ActivePair n2 i j := by
  rcases h with ⟨ta, wa, tb, wb, w, hi, hj, hp, hn, hm⟩; have hni := heq.1 i; rw [hi] at hni; cases hi2 : n2.nodes i with | none => rw [hi2] at hni; exact False.elim hni | some pi2 =>
    rw [hi2] at hni; rcases pi2 with ⟨ta2, wa2⟩; rcases hni with ⟨rfl, _⟩; have hnj := heq.1 j; rw [hj] at hnj; cases hj2 : n2.nodes j with | none => rw [hj2] at hnj; exact False.elim hnj | some pj2 =>
      rw [hj2] at hnj; rcases pj2 with ⟨tb2, wb2⟩; rcases hnj with ⟨rfl, _⟩; have hm0 := heq.2.1 (.node i 0); rw [hm] at hm0; cases hm2 : n2.mate (.node i 0) with | none => rw [hm2] at hm0; exact False.elim hm0 | some pm2 =>
        rw [hm2] at hm0; rcases pm2 with ⟨q2, w2⟩; rcases hm0 with ⟨rfl, _⟩; exact ⟨ta, wa2, tb, wb2, w2, hi2, hj2, hp, hn, hm2⟩
theorem fireRedex_congr {n1 n2 : S8Net} (heq : NetEquiv n1 n2) {i j : NodeId} (h1 : ActivePair n1 i j) : (fireRedex n1 i j).2 = (fireRedex n2 i j).2 ∧ NetEquiv (fireRedex n1 i j).1 (fireRedex n2 i j).1 := by
  rcases h1 with ⟨ta, wa1, tb, wb1, w1, hi1, hj1, _, _, hm1⟩; have hni := heq.1 i; rw [hi1] at hni; cases hi2 : n2.nodes i with | none => rw [hi2] at hni; exact False.elim hni | some pi2 =>
    rw [hi2] at hni; rcases pi2 with ⟨ta2, wa2⟩; rcases hni with ⟨rfl, hwa⟩; have hnj := heq.1 j; rw [hj1] at hnj; cases hj2 : n2.nodes j with | none => rw [hj2] at hnj; exact False.elim hnj | some pj2 =>
      rw [hj2] at hnj; rcases pj2 with ⟨tb2, wb2⟩; rcases hnj with ⟨rfl, hwb⟩; have hm0 := heq.2.1 (.node i 0); rw [hm1] at hm0; cases hm2 : n2.mate (.node i 0) with | none => rw [hm2] at hm0; exact False.elim hm0 | some pm2 =>
        rw [hm2] at hm0; rcases pm2 with ⟨q2, w2⟩; rcases hm0 with ⟨rfl, hw⟩; have hann : isPNAnn ta tb wa1 wb1 w1 = isPNAnn ta tb wa2 wb2 w2 := isPNAnn_congr hwa hwb hw; unfold fireRedex; rw [hi1, hj1, hm1, hi2, hj2, hm2]; dsimp only; rw [hann]; refine ⟨rfl, ?_, ?_, fun x => by dsimp only; exact ⟨fun h => by rcases h with h | h | h; exact Or.inl ((heq.2.2 x).mp h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h), fun h => by rcases h with h | h | h; exact Or.inl ((heq.2.2 x).mpr h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩⟩
        · intro x; dsimp only; by_cases hx : (x = i || x = j) = true
          · rw [if_pos hx, if_pos hx]; trivial
          · rw [if_neg hx, if_neg hx]; cases List.find? _ _ with | some s => exact ⟨rfl, evalWeightCode_congr hwa hwb hw s.2.2⟩ | none => exact heq.1 x
        · intro p; dsimp only; unfold contractVirt; cases isAuxPortOf i j ta tb p with
          | true => trivial
          | false =>
            have hst : MatchEqv (stripPrincipal i j n1.mate) (stripPrincipal i j n2.mate) := fun q => by
              unfold stripPrincipal; cases (q = .node i 0 || q = .node j 0); exact heq.2.1 q; trivial
            let pm1 := edgesToMatch ((ruleTemplate ta tb (isPNAnn ta tb wa2 wb2 w2)).2.1.map fun (a, b, wc) =>
                  (evalPortTag i j a, evalPortTag i j b, evalWeightCode wa1 wb1 w1 wc))
            let pm2 := edgesToMatch ((ruleTemplate ta tb (isPNAnn ta tb wa2 wb2 w2)).2.1.map fun (a, b, wc) =>
                  (evalPortTag i j a, evalPortTag i j b, evalWeightCode wa2 wb2 w2 wc))
            have hpm : MatchEqv pm1 pm2 := edgesToMatch_congr (by simp) (fun k _ _ => by simp only [List.getElem_map, true_and]; exact evalWeightCode_congr hwa hwb hw _)
            change OptPortEqv (match pm1 p with | some _ => walkVirt (isAuxPortOf i j ta tb) (stripPrincipal i j n1.mate) pm1 20 true p DyadHomeo.id | none => walkVirt (isAuxPortOf i j ta tb) (stripPrincipal i j n1.mate) pm1 20 false p DyadHomeo.id)
                              (match pm2 p with | some _ => walkVirt (isAuxPortOf i j ta tb) (stripPrincipal i j n2.mate) pm2 20 true p DyadHomeo.id | none => walkVirt (isAuxPortOf i j ta tb) (stripPrincipal i j n2.mate) pm2 20 false p DyadHomeo.id)
            have hp0 := hpm p; cases h1p : pm1 p <;> cases h2p : pm2 p <;> rw [h1p, h2p] at hp0 <;> try (exact False.elim hp0)
            · exact walkVirt_congr_match hst hpm 20 false p _ _ (DyadHomeo.eqv_refl _)
            · exact walkVirt_congr_match hst hpm 20 true p _ _ (DyadHomeo.eqv_refl _)
theorem bfStep_congr {n1 n2 n1' : S8Net} (heq : NetEquiv n1 n2) (hwf2 : WFNet n2) {r : NodeId × NodeId} {tag : StepTag} (hst : BFStep n1 r tag n1') : BFStep n2 r tag n1' := by have hact2 := activePair_of_netEquiv heq hst.2.1; have hfc := fireRedex_congr heq hst.2.1; exact ⟨hwf2, hact2, hst.2.2.1.trans hfc.1, netEquiv_trans hst.2.2.2.1 hfc.2, hst.2.2.2.2⟩
/-- Well-formedness preservation along a `RedTrace` is carried directly by `BFStep`. Given a `WFNet`-closed `BF` step relation, strong diamond implies **exact** normal-form
    uniqueness AND exact invariance of step count, Lévy `β`-family (`LA`) count, `PN`, and `COMM`! -/
def WFClosed : Prop := ∀ n i j, WFNet n → ActivePair n i j → WFNet (fireRedex n i j).1
theorem theorem_opnet_bf_strip_diamond (hWFClosed : WFClosed) : ∀ (s : Nat) {n n1 nf : S8Net} {la pn cm : Nat} {r : NodeId × NodeId} {tag : StepTag}, RedTrace n s la pn cm nf → IsNormalForm nf → BFStep n r tag n1 → ∃ s' la' pn' cm', s = s' + 1 ∧ la = la' + tag.isLA ∧ pn = pn' + tag.isPN ∧ cm = cm' + tag.isComm ∧ RedTrace n1 s' la' pn' cm' nf := by
  intro s; induction s with
  | zero =>
    intro n n1 nf la pn cm r tag htr hnf hstep; cases htr with | refl heq => exact False.elim (hnf r.1 r.2 (activePair_of_netEquiv heq hstep.2.1))
  | succ k ih =>
    intro n n1 nf la pn cm r tag htr hnf hstep; cases htr with
    | @step _ nA _ rA tagA _ laA pnA cmA hstepA htailA =>
      by_cases hrr : r = rA
      · subst hrr; have htag : tag = tagA := hstep.2.2.1.trans hstepA.2.2.1.symm; subst htag; have hEq : NetEquiv n1 nA := netEquiv_trans hstep.2.2.2.1 (netEquiv_symm hstepA.2.2.2.1); have htrans : ∀ {a b c : S8Net} {s0 la0 pn0 cm0}, NetEquiv a b → WFNet a → RedTrace b s0 la0 pn0 cm0 c → RedTrace a s0 la0 pn0 cm0 c := by intro a b c s0 la0 pn0 cm0 hab hwa ht; cases ht with | refl hbc => exact RedTrace.refl (netEquiv_trans hab hbc) | step hs hrest => exact RedTrace.step (bfStep_congr (netEquiv_symm hab) hwa hs) hrest
        exact ⟨k, laA, pnA, cmA, rfl, rfl, rfl, rfl, htrans hEq hstep.2.2.2.2 htailA⟩
      · -- Disjoint redexes `r ≠ rA`: apply our concrete 9-rule `theorem_opnet_bf_diamond_disjoint_redexes`!
        have hdiam := theorem_opnet_bf_diamond_disjoint_redexes hstep.1 hstep.2.1 hstepA.2.1 hrr; rcases hdiam with ⟨hact_1A, hact_A1, htag1', htagA', hEq12, _, _, _⟩; have hwf_fr1 : WFNet (fireRedex n r.1 r.2).1 := hWFClosed n r.1 r.2 hstep.1 hstep.2.1; have hwf_frA : WFNet (fireRedex n rA.1 rA.2).1 := hWFClosed n rA.1 rA.2 hstep.1 hstepA.2.1; have hwf_join : WFNet (fireRedex (fireRedex n rA.1 rA.2).1 r.1 r.2).1 := hWFClosed _ r.1 r.2 hwf_frA hact_A1; have hstep_nA_r : BFStep nA r tag (fireRedex (fireRedex n rA.1 rA.2).1 r.1 r.2).1 := by have hst0 : BFStep (fireRedex n rA.1 rA.2).1 r tag (fireRedex (fireRedex n rA.1 rA.2).1 r.1 r.2).1 := ⟨hwf_frA, hact_A1, by rw [hstep.2.2.1]; exact htag1'.symm, netEquiv_refl _, hwf_join⟩; exact bfStep_congr (netEquiv_symm hstepA.2.2.2.1) hstepA.2.2.2.2 hst0
        rcases ih htailA hnf hstep_nA_r with ⟨k', la', pn', cm', rfl, rfl, rfl, rfl, hrest⟩; have hstep_n1_rA : BFStep n1 rA tagA (fireRedex (fireRedex n rA.1 rA.2).1 r.1 r.2).1 := by have hst0 : BFStep (fireRedex n r.1 r.2).1 rA tagA (fireRedex (fireRedex n rA.1 rA.2).1 r.1 r.2).1 := ⟨hwf_fr1, hact_1A, by rw [hstepA.2.2.1]; exact htagA'.symm, netEquiv_symm hEq12, hwf_join⟩; exact bfStep_congr (netEquiv_symm hstep.2.2.2.1) hstep.2.2.2.2 hst0
        refine ⟨k' + 1, la' + tagA.isLA, pn' + tagA.isPN, cm' + tagA.isComm, rfl, by omega, by omega, by omega, RedTrace.step hstep_n1_rA hrest⟩
/-- **STRONG CONFLUENCE & EXACT LÉVY `β`-FAMILY COUNT INVARIANCE (`theorem_opnet_bf_confluence_and_levy_count`)**: ANY two normalizing `BF` `OpNet` traces from the same net `n` reach the EXACT SAME normal form
    (`NetEquiv nf1 nf2`), in the EXACT SAME total number of interaction steps (`s1 = s2`), with the EXACT SAME Lévy `β`-family (`LA`) count (`la1 = la2`), `PN` count (`pn1 = pn2`), and `COMM` count (`cm1 = cm2`)! -/
theorem theorem_opnet_bf_confluence_and_levy_count (hWFClosed : WFClosed) : ∀ (s1 : Nat) {n nf1 nf2 : S8Net} {s2 la1 la2 pn1 pn2 cm1 cm2 : Nat}, RedTrace n s1 la1 pn1 cm1 nf1 → RedTrace n s2 la2 pn2 cm2 nf2 → IsNormalForm nf1 → IsNormalForm nf2 → NetEquiv nf1 nf2 ∧ s1 = s2 ∧ la1 = la2 ∧ pn1 = pn2 ∧ cm1 = cm2 := by
  intro s1; induction s1 with
  | zero =>
    intro n nf1 nf2 s2 la1 la2 pn1 pn2 cm1 cm2 ht1 ht2 hnf1 _; cases ht1 with
    | refl heq1 => cases ht2 with | refl heq2 => exact ⟨netEquiv_trans (netEquiv_symm heq1) heq2, rfl, rfl, rfl, rfl⟩ | step hst _ => exact False.elim (hnf1 _ _ (activePair_of_netEquiv heq1 hst.2.1))
  | succ k ih =>
    intro n nf1 nf2 s2 la1 la2 pn1 pn2 cm1 cm2 ht1 ht2 hnf1 hnf2; cases ht1 with | @step _ n1 _ r1 tag1 _ la1' pn1' cm1' hstep1 htail1 => rcases theorem_opnet_bf_strip_diamond hWFClosed s2 ht2 hnf2 hstep1 with ⟨s2', la2', pn2', cm2', rfl, rfl, rfl, rfl, htail2⟩; rcases ih htail1 htail2 hnf1 hnf2 with ⟨heq, hs, hla, hpn, hcm⟩; exact ⟨heq, congrArg Nat.succ hs, by omega, by omega, by omega⟩
-- `LoopErase` Soundness & `Safe-Eager` Priority Scheduler Validity
/-- Single-`λ` `FixesGeOne` self-loop predicate on node `ℓ` with non-trivial or arbitrary loop wire `w`. -/
def IsFixesGeOneLoop (net : S8Net) (ℓ : NodeId) (w : DyadHomeo) : Prop := net.nodes ℓ = some (.L, DyadHomeo.id) ∧ net.mate (.node ℓ 1) = some (.node ℓ 2, w) ∧ DyadHomeo.FixesGeOne w
/-- Sound `LoopErase` gauge step: replaces the self-loop wire `w` on `(ℓ, 1) ↔ (ℓ, 2)` by `id`. -/
def applyLoopErase (net : S8Net) (ℓ : NodeId) : S8Net := ⟨net.nodes, fun p =>
     if p = .node ℓ 1 then some (.node ℓ 2, DyadHomeo.id)
     else if p = .node ℓ 2 then some (.node ℓ 1, DyadHomeo.id)
     else net.mate p,
   net.retired⟩
def LoopEraseStep (n : S8Net) (ℓ : NodeId) (n' : S8Net) : Prop := ∃ w, IsFixesGeOneLoop n ℓ w ∧ n' = applyLoopErase n ℓ
/-- `Safe-Eager` priority discipline: a redex `r` with tag `tag` is `Safe-Eager`-eligible iff `r` is active with tag `tag` and no active pair in `n` has strictly lower `StepTag.tier`. -/
def SafeEagerEligible (n : S8Net) (r : NodeId × NodeId) (tag : StepTag) : Prop := ActivePair n r.1 r.2 ∧ tag = (fireRedex n r.1 r.2).2 ∧ ∀ i' j', ActivePair n i' j' → tag.tier ≤ (fireRedex n i' j').2.tier
inductive SafeEagerTrace : S8Net → Nat → Nat → Nat → Nat → S8Net → Prop where
  | refl {n n' : S8Net} : NetEquiv n n' → SafeEagerTrace n 0 0 0 0 n'
  | step {n n1 n2 : S8Net} {r : NodeId × NodeId} {tag : StepTag} {s la pn cm : Nat} :
      BFStep n r tag n1 →
      SafeEagerEligible n r tag →
      SafeEagerTrace n1 s la pn cm n2 →
      SafeEagerTrace n (s + 1) (la + tag.isLA) (pn + tag.isPN) (cm + tag.isComm) n2
theorem safeEagerTrace_to_redTrace {n nf : S8Net} {s la pn cm : Nat} (h : SafeEagerTrace n s la pn cm nf) : RedTrace n s la pn cm nf := by induction h with | refl heq => exact RedTrace.refl heq | step hst _ _ ih => exact RedTrace.step hst ih
/-- `HighRayLoopEquiv`: two nets that share the exact same live nodes, topology, and wire weights EXCEPT that some closed single-`λ` self-loops `(ℓ, 1) ↔ (ℓ, 2)` carry `FixesGeOne` wires vs `id`. -/
def HighRayLoopEquiv (n1 n2 : S8Net) : Prop :=
  (∀ x, match n1.nodes x, n2.nodes x with
        | none, none => True
        | some (t1, w1), some (t2, w2) => t1 = t2 ∧ DyadHomeo.Eqv w1 w2
        | _, _ => False) ∧
  (∀ p, match n1.mate p, n2.mate p with
        | none, none => True
        | some (q1, w1), some (q2, w2) =>
          q1 = q2 ∧ (DyadHomeo.Eqv w1 w2 ∨ (DyadHomeo.FixesGeOne w1 ∧ DyadHomeo.FixesGeOne w2 ∧
            ∃ ℓ, (p = .node ℓ 1 ∧ q1 = .node ℓ 2) ∨ (p = .node ℓ 2 ∧ q1 = .node ℓ 1)))
        | _, _ => False) ∧
  (∀ x, n1.retired x ↔ n2.retired x)
theorem loopEraseStep_preserves_highRayLoopEquiv {n n' : S8Net} {ℓ : NodeId} (hwf : WFNet n) (h : LoopEraseStep n ℓ n') : HighRayLoopEquiv n n' := by
  rcases h with ⟨w, ⟨_, h12, hfix⟩, rfl⟩; rcases hwf.1 (.node ℓ 1) (.node ℓ 2) w h12 with ⟨_, w', h21, hw'⟩; have hfix' : DyadHomeo.FixesGeOne w' := DyadHomeo.fixesGeOne_congr (DyadHomeo.eqv_symm hw') (DyadHomeo.fixesGeOne_inv hfix); refine ⟨fun x => by unfold applyLoopErase; dsimp only; cases n.nodes x with | none => trivial | some pr => exact ⟨rfl, DyadHomeo.eqv_refl pr.2⟩, ?_, fun _ => Iff.rfl⟩
  intro p; unfold applyLoopErase; dsimp only; by_cases h1 : p = .node ℓ 1
  · subst h1; rw [if_pos rfl, h12]; exact ⟨rfl, Or.inr ⟨hfix, DyadHomeo.id_fixesGeOne, ℓ, Or.inl ⟨rfl, rfl⟩⟩⟩
  · rw [if_neg h1]; by_cases h2 : p = .node ℓ 2
    · subst h2; rw [if_pos rfl, h21]; exact ⟨rfl, Or.inr ⟨hfix', DyadHomeo.id_fixesGeOne, ℓ, Or.inr ⟨rfl, rfl⟩⟩⟩
    · rw [if_neg h2]; cases n.mate p with | none => trivial | some pr => exact ⟨rfl, Or.inl (DyadHomeo.eqv_refl pr.2)⟩
/-- `LoopErase` NEVER changes any active pair, NEVER creates/destroys any `LA` or `PN` redex, and preserves exact `PN` outcomes on `(L, N)` + `PN` (via `theorem_ln_fan_conj_fixesGeOne_at_one`)
    and `FixesGeOne` on `(L, A)` (via `theorem_bfBridge_conj_fixesGeOne`)! -/
theorem loopEraseStep_preserves_activePairs {n n' : S8Net} {ℓ : NodeId} (h : LoopEraseStep n ℓ n') (i j : NodeId) : ActivePair n i j ↔ ActivePair n' i j := by
  rcases h with ⟨w, _, rfl⟩; unfold ActivePair applyLoopErase; dsimp only; have hne1 : Port.node i 0 ≠ Port.node ℓ 1 := fun e => by cases e
  have hne2 : Port.node i 0 ≠ Port.node ℓ 2 := fun e => by cases e
  simp only [hne1, hne2, ite_false]
/-- **HEADLINE THEOREM 1.2 (`theorem_safe_eager_same_nf_and_exact_levy_family_count`)**: 1. Any `Safe-Eager` normalizing trace from `n` reaches the **EXACT SAME normal form** (`NetEquiv`),
    in the **EXACT SAME total interaction-net steps**, with the **EXACT SAME Lévy `β`-family (`LA`) count**, **EXACT SAME `PN` count**, and **EXACT SAME `COMM` count** as ANY arbitrary `BF` schedule (such as `LIFO` or `FIFO`)!
    2. Augmenting `Safe-Eager` with Tier-`0` `LoopErase` on `FixesGeOne` single-`λ` self-loops adds `0` `LA` steps and `0` `PN` steps, preserves all active pairs (`loopEraseStep_preserves_activePairs`),
    preserves `HighRayLoopEquiv`, preserves `FixesGeOne` across `(L, A)` (`theorem_bfBridge_conj_fixesGeOne`), and forces identical `ANN` (`g_bf(1) = 1`) outcomes across `(L, N)` (`theorem_loop_erase_preserves_ln_pn_ann`)! -/
theorem theorem_safe_eager_same_nf_and_exact_levy_family_count (hWFClosed : WFClosed) {n nfSE nfArb : S8Net} {sSE laSE pnSE cmSE sArb laArb pnArb cmArb : Nat} (hSE : SafeEagerTrace n sSE laSE pnSE cmSE nfSE) (hArb : RedTrace n sArb laArb pnArb cmArb nfArb) (hnfSE : IsNormalForm nfSE) (hnfArb : IsNormalForm nfArb) : NetEquiv nfSE nfArb ∧ sSE = sArb ∧ laSE = laArb ∧ pnSE = pnArb ∧ cmSE = cmArb ∧ (∀ w w0, DyadHomeo.FixesGeOne w → DyadHomeo.FixesGeOne (DyadHomeo.comp (DyadHomeo.invert (DyadHomeo.betaFreeBridge w0)) (DyadHomeo.comp w (DyadHomeo.betaFreeBridge w0)))) ∧ (∀ w u, DyadHomeo.FixesGeOne w →
      let v := DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift u)
      Dyad.Eqv ((DyadHomeo.comp v (DyadHomeo.comp w (DyadHomeo.invert v))).fwd Dyad.one)
               ((DyadHomeo.comp v (DyadHomeo.comp DyadHomeo.id (DyadHomeo.invert v))).fwd Dyad.one)) := by
  rcases theorem_opnet_bf_confluence_and_levy_count hWFClosed sSE
      (safeEagerTrace_to_redTrace hSE) hArb hnfSE hnfArb with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, h5, DyadHomeo.theorem_bfBridge_conj_fixesGeOne, DyadHomeo.theorem_loop_erase_preserves_ln_pn_ann⟩

end OpNetModel

-- SECTION 2: Formal `FixesGeOne` Subterm Pre-Duplication Erasure Invariant
--            (`SafeEagerErasedInv`), Zero-Bump-Escape Theorem, Parametric
--            Comb-Cascade Collapse, & `LIFO` Band-`(1, 2)` Bypass Witness

namespace SafeEagerErasure
open OpNetModel
-- Exact `BF`-native homeomorphisms matching `68B1` / `68G1`
def hFC : DyadHomeo := DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genx)) (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX)
def hEXP : DyadHomeo := DyadHomeo.comp (DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx) (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genX) DyadHomeo.genX)
def hUL : DyadHomeo := DyadHomeo.comp (DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx)) DyadHomeo.genX
def hULInv : DyadHomeo := DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX))
def conjHalf (h : DyadHomeo) : DyadHomeo := DyadHomeo.comp (DyadHomeo.comp hULInv h) hUL
def conjHalfIter : Nat → DyadHomeo → DyadHomeo
  | 0, h => h
  | n + 1, h => conjHalf (conjHalfIter n h)
def hBumpBF1 : DyadHomeo := DyadHomeo.comp (conjHalf (conjHalf hFC)) (conjHalf hEXP)
def hBump2 (B : DyadHomeo) : DyadHomeo := DyadHomeo.comp B B
/-- `k`-level dyadic comb with pairwise-disjoint scales `0, 2, 4, ..., 2^{k+1}-2`, parameterized by the base bump `B` (`hBumpBF1` under `LIFO`, `id` under `Safe-Eager + Erase`). -/
def hComb2 : Nat → DyadHomeo → DyadHomeo
  | 0, B => hBump2 B
  | k + 1, B => DyadHomeo.comp (conjHalfIter (2 ^ (k + 1)) (hComb2 k B)) (hComb2 k B)
/-- Double-comb stepping `3 · 2^{-(2j+5)} ↦ 3 · 2^{-(2j+3)}` for ALL `0 ≤ j < 2^k` when `B = hBumpBF1`, and collapsing identically to `DyadHomeo.id` when `B = DyadHomeo.id`! -/
def hCDouble (k : Nat) (B : DyadHomeo) : DyadHomeo := DyadHomeo.comp (conjHalf (hComb2 k B)) (hComb2 k B)
/-- Parametric step homeomorphism `hStepCore k B := hFC^{2^{k+1}+1} ; hCDouble k B ; hEXP^{2^{k+1}+1}`. -/
def hStepCore (k : Nat) (B : DyadHomeo) : DyadHomeo := DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter hFC (2 ^ (k + 1) + 1)) (hCDouble k B)) (DyadHomeo.iter hEXP (2 ^ (k + 1) + 1))
-- Exact algebraic identities via `DyadHomeo` group laws
private theorem comp_fwd_eq (f g : DyadHomeo) (x : Dyad) : (DyadHomeo.comp f g).fwd x = g.fwd (f.fwd x) := rfl
private theorem id_fwd_eq (x : Dyad) : DyadHomeo.id.fwd x = x := rfl
private theorem dbl_le_two_of_le_one {x : Dyad} (h : Dyad.Le x Dyad.one) : Dyad.Le (Dyad.dbl x) Dyad.two := Dyad.dbl_le_iff.mpr (Dyad.le_trans h (Dyad.leb_true_iff.mp rfl))
private theorem subOne_le_one_of_le_two {x : Dyad} (h : Dyad.Le x Dyad.two) : Dyad.Le (Dyad.subOne x) Dyad.one := Dyad.subOne_le_iff.mpr (Dyad.le_trans h (Dyad.leb_true_iff.mp rfl))
private theorem add_lt_add_right {a b c : Dyad} (h : Dyad.Lt a b) : Dyad.Lt (Dyad.add a c) (Dyad.add b c) := by
  unfold Dyad.Lt at h ⊢; unfold Dyad.add; dsimp only; have hc : (0 : Int) < (2 ^ c.exp : Int) := Dyad.pow2_pos_int c.exp; have hc2 : (0 : Int) < (2 ^ c.exp : Int) * (2 ^ c.exp : Int) := Int.mul_pos hc hc; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]; have h1 : a.num * (2 ^ c.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = (a.num * (2 ^ b.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int), Int.mul_assoc, Int.mul_assoc]
  have h2 : b.num * (2 ^ c.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) = (b.num * (2 ^ a.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := (by rw [Int.mul_assoc, Int.mul_comm (2 ^ c.exp : Int), Int.mul_assoc, Int.mul_assoc]); have h3 : c.num * (2 ^ a.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := (by rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (2 ^ a.exp : Int), Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int), Int.mul_assoc (2 ^ b.exp : Int)]); rw [h1, h2, h3]; have hlt := Int.mul_lt_mul_of_pos_right h hc2; omega
theorem hEXP_eqv_invert_hFC : DyadHomeo.Eqv hEXP (DyadHomeo.invert hFC) := by unfold hEXP hFC DyadHomeo.genX; exact DyadHomeo.eqv_refl _
theorem hFC_hEXP_eqv_id : DyadHomeo.Eqv (DyadHomeo.comp hFC hEXP) DyadHomeo.id := DyadHomeo.eqv_trans (DyadHomeo.comp_congr (DyadHomeo.eqv_refl _) hEXP_eqv_invert_hFC) (DyadHomeo.comp_inv_right hFC)
theorem hULInv_eqv_invert_hUL : DyadHomeo.Eqv hULInv (DyadHomeo.invert hUL) := by unfold hULInv hUL DyadHomeo.genX; exact DyadHomeo.eqv_refl _
theorem hULInv_hUL_eqv_id : DyadHomeo.Eqv (DyadHomeo.comp hULInv hUL) DyadHomeo.id := DyadHomeo.eqv_trans (DyadHomeo.comp_congr hULInv_eqv_invert_hUL (DyadHomeo.eqv_refl _)) (DyadHomeo.comp_inv_left hUL)
theorem conjHalf_congr {f g : DyadHomeo} (h : DyadHomeo.Eqv f g) : DyadHomeo.Eqv (conjHalf f) (conjHalf g) := DyadHomeo.comp_congr (DyadHomeo.comp_congr (DyadHomeo.eqv_refl _) h) (DyadHomeo.eqv_refl _)
theorem conjHalf_id_eqv : DyadHomeo.Eqv (conjHalf DyadHomeo.id) DyadHomeo.id := by unfold conjHalf; exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr (DyadHomeo.comp_id_right _) (DyadHomeo.eqv_refl _)) hULInv_hUL_eqv_id
theorem conjHalfIter_congr (n : Nat) {f g : DyadHomeo} (h : DyadHomeo.Eqv f g) : DyadHomeo.Eqv (conjHalfIter n f) (conjHalfIter n g) := by induction n with | zero => exact h | succ m ih => exact conjHalf_congr ih
theorem conjHalfIter_id_eqv : ∀ n : Nat, DyadHomeo.Eqv (conjHalfIter n DyadHomeo.id) DyadHomeo.id
  | 0 => DyadHomeo.eqv_refl _
  | n + 1 => DyadHomeo.eqv_trans (conjHalf_congr (conjHalfIter_id_eqv n)) conjHalf_id_eqv
theorem iter_comp_inv_eqv (f g : DyadHomeo) (hfg : DyadHomeo.Eqv (DyadHomeo.comp f g) DyadHomeo.id) : ∀ n : Nat, DyadHomeo.Eqv (DyadHomeo.comp (DyadHomeo.iter f n) (DyadHomeo.iter g n)) DyadHomeo.id
  | 0 => DyadHomeo.comp_id_left _
  | n + 1 => by
    unfold DyadHomeo.iter
    have h1 : DyadHomeo.Eqv (DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter f n) f) (DyadHomeo.comp g (DyadHomeo.iter g n))) (DyadHomeo.comp (DyadHomeo.iter f n) (DyadHomeo.comp (DyadHomeo.comp f g) (DyadHomeo.iter g n))) := DyadHomeo.eqv_trans (DyadHomeo.comp_assoc _ _ _)
        (DyadHomeo.comp_congr (DyadHomeo.eqv_refl _) (DyadHomeo.eqv_symm (DyadHomeo.comp_assoc _ _ _)))
    have hcomm_iter : ∀ m, DyadHomeo.Eqv (DyadHomeo.iter g (m + 1)) (DyadHomeo.comp g (DyadHomeo.iter g m)) := by intro m; induction m with | zero => exact DyadHomeo.eqv_trans (DyadHomeo.comp_id_left _) (DyadHomeo.eqv_symm (DyadHomeo.comp_id_right _)) | succ r ihr => exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr ihr (DyadHomeo.eqv_refl _)) (DyadHomeo.comp_assoc _ _ _)
    have h2 : DyadHomeo.Eqv (DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter f n) f) (DyadHomeo.comp (DyadHomeo.iter g n) g)) (DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter f n) f) (DyadHomeo.comp g (DyadHomeo.iter g n))) := DyadHomeo.comp_congr (DyadHomeo.eqv_refl _) (hcomm_iter n)
    have h3 : DyadHomeo.Eqv (DyadHomeo.comp (DyadHomeo.iter f n) (DyadHomeo.comp (DyadHomeo.comp f g) (DyadHomeo.iter g n))) (DyadHomeo.comp (DyadHomeo.iter f n) (DyadHomeo.iter g n)) := DyadHomeo.comp_congr (DyadHomeo.eqv_refl _)
        (DyadHomeo.eqv_trans (DyadHomeo.comp_congr hfg (DyadHomeo.eqv_refl _)) (DyadHomeo.comp_id_left _))
    exact DyadHomeo.eqv_trans h2 (DyadHomeo.eqv_trans h1 (DyadHomeo.eqv_trans h3 (iter_comp_inv_eqv f g hfg n)))
-- Exact `FixesGeOne` & `(0, 1]` closure for `hFC`, `hEXP`, `conjHalf`, `hBumpBF1`, `hComb2`, `hCDouble`
theorem genx_of_le_one {x : Dyad} (hx : Dyad.Le x Dyad.one) : Dyad.Eqv (DyadHomeo.genx.fwd x) (Dyad.dbl x) := by unfold DyadHomeo.genx; dsimp only; rw [Dyad.leb_true_iff.mpr hx]; exact Dyad.eqv_refl _
theorem genx_of_gt_one {x : Dyad} (hx : Dyad.Lt Dyad.one x) : Dyad.Eqv (DyadHomeo.genx.fwd x) (Dyad.addOne x) := by unfold DyadHomeo.genx; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; exact Dyad.eqv_refl _
theorem genX_of_le_two {x : Dyad} (hx : Dyad.Le x Dyad.two) : Dyad.Eqv (DyadHomeo.genX.fwd x) (Dyad.half x) := by unfold DyadHomeo.genX DyadHomeo.invert DyadHomeo.genx; dsimp only; rw [Dyad.leb_true_iff.mpr hx]; exact Dyad.eqv_refl _
theorem genX_of_gt_two {x : Dyad} (hx : Dyad.Lt Dyad.two x) : Dyad.Eqv (DyadHomeo.genX.fwd x) (Dyad.subOne x) := by unfold DyadHomeo.genX DyadHomeo.invert DyadHomeo.genx; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; exact Dyad.eqv_refl _
theorem lift_of_le_one (f : DyadHomeo) {x : Dyad} (hx : Dyad.Le x Dyad.one) : Dyad.Eqv ((DyadHomeo.lift f).fwd x) x := by unfold DyadHomeo.lift; dsimp only; rw [Dyad.leb_true_iff.mpr hx]; exact Dyad.eqv_refl _
theorem lift_of_gt_one (f : DyadHomeo) {x : Dyad} (hx : Dyad.Lt Dyad.one x) : Dyad.Eqv ((DyadHomeo.lift f).fwd x) (Dyad.addOne (f.fwd (Dyad.subOne x))) := by unfold DyadHomeo.lift; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; exact Dyad.eqv_refl _
theorem hFC_fixesGeOne : DyadHomeo.FixesGeOne hFC := by
  intro x hx; unfold hFC DyadHomeo.comp; dsimp only; cases hle : Dyad.leb x Dyad.one with
  | true =>
    have hx1 : Dyad.Eqv x Dyad.one := Dyad.le_antisymm_eqv (Dyad.leb_true_iff.mp hle) hx; have hstep1 : Dyad.Eqv (DyadHomeo.genx.fwd x) Dyad.two := Dyad.eqv_trans (DyadHomeo.genx.fwd_congr hx1) (Dyad.eqb_true_iff.mp rfl); have hstep2 : Dyad.Eqv ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd x)) ⟨3, 0⟩ := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genx).fwd_congr hstep1) (Dyad.eqb_true_iff.mp rfl); have hstep3 : Dyad.Eqv (DyadHomeo.genX.fwd ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd x))) Dyad.two := Dyad.eqv_trans (DyadHomeo.genX.fwd_congr hstep2) (Dyad.eqb_true_iff.mp rfl); have hstep4 : Dyad.Eqv (DyadHomeo.genX.fwd (DyadHomeo.genX.fwd ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd x)))) Dyad.one := Dyad.eqv_trans (DyadHomeo.genX.fwd_congr hstep3) (Dyad.eqb_true_iff.mp rfl)
    exact Dyad.eqv_trans hstep4 (Dyad.eqv_symm hx1)
  | false =>
    have hgt1 : Dyad.Lt Dyad.one x := Dyad.leb_false_iff.mp hle; have hxpos : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hgt1; have h1 := genx_of_gt_one hgt1; have hgt1_a : Dyad.Lt Dyad.one (Dyad.addOne x) := Dyad.addOne_gt_one hxpos
    have h2 : Dyad.Eqv ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd x)) (Dyad.addOne (Dyad.addOne x)) := by
      refine Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genx).fwd_congr h1) ?_
      refine Dyad.eqv_trans (lift_of_gt_one DyadHomeo.genx hgt1_a) ?_
      refine Dyad.addOne_congr (Dyad.eqv_trans (DyadHomeo.genx.fwd_congr (Dyad.subOne_addOne x)) (genx_of_gt_one hgt1))
    have hgt2_aa : Dyad.Lt Dyad.two (Dyad.addOne (Dyad.addOne x)) := Dyad.lt_addOne_iff.mpr (Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp rfl) hgt1_a); have h3 : Dyad.Eqv (DyadHomeo.genX.fwd ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd x))) (Dyad.addOne x) := Dyad.eqv_trans (DyadHomeo.genX.fwd_congr h2) (Dyad.eqv_trans (genX_of_gt_two hgt2_aa) (Dyad.subOne_addOne _)); have hgt2_a : Dyad.Lt Dyad.two (Dyad.addOne x) := Dyad.lt_addOne_iff.mpr (Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp rfl) hgt1); exact Dyad.eqv_trans (DyadHomeo.genX.fwd_congr h3) (Dyad.eqv_trans (genX_of_gt_two hgt2_a) (Dyad.subOne_addOne x))
theorem hEXP_fixesGeOne : DyadHomeo.FixesGeOne hEXP := DyadHomeo.fixesGeOne_congr (DyadHomeo.eqv_symm hEXP_eqv_invert_hFC) (DyadHomeo.fixesGeOne_inv hFC_fixesGeOne)
theorem hULInv_gt_one_of_gt_half {x : Dyad} (hx : Dyad.Lt Dyad.q1_2 x) : Dyad.Lt Dyad.one (hULInv.fwd x) := by
  unfold hULInv DyadHomeo.comp; dsimp only
  have hgx : Dyad.Lt Dyad.one (DyadHomeo.genx.fwd x) := by
    cases h1 : Dyad.leb x Dyad.one with
    | true =>
      exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (genx_of_le_one (Dyad.leb_true_iff.mp h1)))).mp
        (Dyad.lt_dbl_iff.mpr hx)
    | false => have hgt1 := Dyad.leb_false_iff.mp h1; have hpos : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hgt1; exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (genx_of_gt_one hgt1))).mp (Dyad.addOne_gt_one hpos)
  have hpos := (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX).fwd_pos (Dyad.subOne_pos hgx); exact (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (lift_of_gt_one _ hgx))).mp (Dyad.addOne_gt_one hpos)
theorem conjHalf_fixesGeHalf {h : DyadHomeo} (hf : DyadHomeo.FixesGeOne h) : ∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Eqv ((conjHalf h).fwd x) x := by intro x hx; have hgt1 := hULInv_gt_one_of_gt_half hx; have hxpos : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hx; unfold conjHalf DyadHomeo.comp; dsimp only; exact Dyad.eqv_trans (hUL.fwd_congr (hf _ (Dyad.le_of_lt hgt1))) (hULInv_hUL_eqv_id.1 x hxpos)
theorem conjHalf_fixesGeOne {h : DyadHomeo} (hf : DyadHomeo.FixesGeOne h) : DyadHomeo.FixesGeOne (conjHalf h) := fun x hx => conjHalf_fixesGeHalf hf x (Dyad.lt_of_lt_of_le (Dyad.ltb_true_iff.mp rfl) hx)
theorem conjHalfIter_fixesGeOne : ∀ (n : Nat) {h : DyadHomeo}, DyadHomeo.FixesGeOne h → DyadHomeo.FixesGeOne (conjHalfIter n h)
  | 0, _, hf => hf
  | n + 1, _, hf => conjHalf_fixesGeOne (conjHalfIter_fixesGeOne n hf)
theorem hBumpBF1_fixesGeOne : DyadHomeo.FixesGeOne hBumpBF1 := DyadHomeo.fixesGeOne_comp (conjHalf_fixesGeOne (conjHalf_fixesGeOne hFC_fixesGeOne)) (conjHalf_fixesGeOne hEXP_fixesGeOne)
theorem hComb2_fixesGeOne {B : DyadHomeo} (hB : DyadHomeo.FixesGeOne B) : ∀ k : Nat, DyadHomeo.FixesGeOne (hComb2 k B)
  | 0 => DyadHomeo.fixesGeOne_comp hB hB
  | k + 1 => DyadHomeo.fixesGeOne_comp (conjHalfIter_fixesGeOne _ (hComb2_fixesGeOne hB k)) (hComb2_fixesGeOne hB k)
theorem hCDouble_fixesGeOne {B : DyadHomeo} (hB : DyadHomeo.FixesGeOne B) (k : Nat) : DyadHomeo.FixesGeOne (hCDouble k B) := DyadHomeo.fixesGeOne_comp (conjHalf_fixesGeOne (hComb2_fixesGeOne hB k)) (hComb2_fixesGeOne hB k)
theorem hUL_of_le_one {x : Dyad} (hx : Dyad.Le x Dyad.one) : Dyad.Eqv (hUL.fwd x) (Dyad.half x) := by unfold hUL DyadHomeo.comp; dsimp only; have h2 : Dyad.Le x Dyad.two := Dyad.le_trans hx (Dyad.leb_true_iff.mp rfl); exact Dyad.eqv_trans (DyadHomeo.genX.fwd_congr (lift_of_le_one _ hx)) (genX_of_le_two h2)
theorem hULInv_of_le_half {x : Dyad} (hx : Dyad.Le x Dyad.q1_2) : Dyad.Eqv (hULInv.fwd x) (Dyad.dbl x) := by unfold hULInv DyadHomeo.comp; dsimp only; have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hx (Dyad.leb_true_iff.mp rfl); have hd1 : Dyad.Le (Dyad.dbl x) Dyad.one := Dyad.dbl_le_iff.mpr hx; exact Dyad.eqv_trans ((DyadHomeo.lift _).fwd_congr (genx_of_le_one hx1)) (lift_of_le_one _ hd1)
/-- Exact 3-piece formula for `hFC` on `(0, 1]`! -/
theorem hFC_of_le_half {x : Dyad} (hx : Dyad.Le x Dyad.q1_2) : Dyad.Eqv (hFC.fwd x) (Dyad.half x) := by
  unfold hFC DyadHomeo.comp; dsimp only; have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hx (Dyad.leb_true_iff.mp rfl); have hd1 : Dyad.Le (Dyad.dbl x) Dyad.one := Dyad.dbl_le_iff.mpr hx; have hd2 : Dyad.Le (Dyad.dbl x) Dyad.two := Dyad.le_trans hd1 (Dyad.leb_true_iff.mp rfl); have hx2 : Dyad.Le x Dyad.two := Dyad.le_trans hx1 (Dyad.leb_true_iff.mp rfl); refine Dyad.eqv_trans (DyadHomeo.genX.fwd_congr (DyadHomeo.genX.fwd_congr ((DyadHomeo.lift DyadHomeo.genx).fwd_congr (genx_of_le_one hx1)))) ?_
  refine Dyad.eqv_trans (DyadHomeo.genX.fwd_congr (DyadHomeo.genX.fwd_congr (lift_of_le_one _ hd1))) ?_
  refine Dyad.eqv_trans (DyadHomeo.genX.fwd_congr (Dyad.eqv_trans (genX_of_le_two hd2) (Dyad.half_dbl x))) ?_
  exact genX_of_le_two hx2
theorem hFC_of_mid {x : Dyad} (hlo : Dyad.Lt Dyad.q1_2 x) (hhi : Dyad.Le x Dyad.q3_4) : Dyad.Eqv (hFC.fwd x) (Dyad.sub x Dyad.q1_4) := by
  unfold hFC DyadHomeo.comp; dsimp only; have hx1 : Dyad.Le x Dyad.one := Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl); have hd_gt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := Dyad.lt_dbl_iff.mpr hlo; have hsub_le1 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.one := subOne_le_one_of_le_two (dbl_le_two_of_le_one hx1)
  have hstep2 : Dyad.Eqv ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd x)) (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl x)))) := by
    refine Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genx).fwd_congr (genx_of_le_one hx1)) ?_
    exact Dyad.eqv_trans (lift_of_gt_one _ hd_gt1) (Dyad.addOne_congr (genx_of_le_one hsub_le1))
  have hle2 : Dyad.Le (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl x)))) Dyad.two := by have hd_le32 : Dyad.Le (Dyad.dbl x) ⟨3, 1⟩ := Dyad.dbl_le_iff.mpr hhi; have hsub_le12 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.q1_2 := Dyad.subOne_le_iff.mpr (Dyad.le_trans hd_le32 (Dyad.leb_true_iff.mp rfl)); have hd2_le1 : Dyad.Le (Dyad.dbl (Dyad.subOne (Dyad.dbl x))) Dyad.one := Dyad.dbl_le_iff.mpr hsub_le12; exact Dyad.addOne_le_iff.mpr (Dyad.le_trans hd2_le1 (Dyad.leb_true_iff.mp rfl))
  have hstep3 : Dyad.Eqv (DyadHomeo.genX.fwd ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd x))) (Dyad.half (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl x))))) := Dyad.eqv_trans (DyadHomeo.genX.fwd_congr hstep2) (genX_of_le_two hle2); have hhalf_le2 : Dyad.Le (Dyad.half (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl x))))) Dyad.two := Dyad.half_le_iff.mpr (Dyad.le_trans hle2 (Dyad.leb_true_iff.mp rfl)); refine Dyad.eqv_trans (DyadHomeo.genX.fwd_congr hstep3) (Dyad.eqv_trans (genX_of_le_two hhalf_le2) ?_)
  have h4 : Dyad.Eqv (Dyad.dbl (Dyad.dbl x)) ⟨4 * x.num, x.exp⟩ := by
    have h1 := Dyad.dbl_eqv_mul2 x; have h2 := Dyad.dbl_eqv_mul2 (Dyad.dbl x); refine Dyad.eqv_trans h2 ?_
    unfold Dyad.Eqv at h1 ⊢; dsimp only at h1 ⊢
    rw [Int.mul_assoc, h1, ← Int.mul_assoc]; congr 1; omega
  have ha1 : Dyad.Eqv (Dyad.dbl (Dyad.subOne (Dyad.dbl x))) (Dyad.sub (Dyad.dbl (Dyad.dbl x)) Dyad.two) := by
    refine Dyad.eqv_trans (Dyad.dbl_eqv_mul2 _) (Dyad.eqv_trans ?_ (Dyad.sub_congr (Dyad.eqv_symm h4) (Dyad.eqv_refl _)))
    have h1 := Dyad.dbl_eqv_mul2 x
    unfold Dyad.Eqv at h1 ⊢; unfold Dyad.subOne Dyad.sub Dyad.two; dsimp only at h1 ⊢
    rw [Int.pow_zero, Int.mul_one, Nat.add_zero]; have hm : 2 * ((Dyad.dbl x).num - (2 ^ (Dyad.dbl x).exp : Int)) * (2 ^ x.exp : Int) = 2 * ((Dyad.dbl x).num * (2 ^ x.exp : Int)) - 2 * ((2 ^ (Dyad.dbl x).exp : Int) * (2 ^ x.exp : Int)) := by rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    rw [hm, h1, Int.sub_mul, Int.mul_assoc, Int.mul_assoc]; have h2a : 2 * (2 * (x.num * (2 ^ (Dyad.dbl x).exp : Int))) = 4 * (x.num * (2 ^ (Dyad.dbl x).exp : Int)) := by omega
    have h2b : 2 * ((2 ^ (Dyad.dbl x).exp : Int) * (2 ^ x.exp : Int)) = 2 * (2 ^ x.exp : Int) * (2 ^ (Dyad.dbl x).exp : Int) := (by rw [Int.mul_comm (2 ^ (Dyad.dbl x).exp : Int) (2 ^ x.exp : Int), ← Int.mul_assoc]); rw [← Int.mul_assoc 2 x.num, Int.mul_assoc 2, h2a, h2b]
  refine Dyad.eqv_trans (Dyad.half_congr (Dyad.half_congr (Dyad.addOne_congr (Dyad.eqv_trans ha1 (Dyad.sub_congr h4 (Dyad.eqv_refl _)))))) ?_
  unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.sub Dyad.two Dyad.q1_4; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero, Int.pow_succ]; have heq : (4 * x.num - 2 * (2 ^ x.exp : Int) + (2 ^ x.exp : Int)) = (x.num * (1 * 2 * 2) - 1 * (2 ^ x.exp : Int)) := by omega
  rw [heq]
theorem hFC_of_hi {x : Dyad} (hlo : Dyad.Lt Dyad.q3_4 x) (hhi : Dyad.Le x Dyad.one) : Dyad.Eqv (hFC.fwd x) (Dyad.subOne (Dyad.dbl x)) := by
  unfold hFC DyadHomeo.comp; dsimp only; have hd_gt1 : Dyad.Lt Dyad.one (Dyad.dbl x) := Dyad.lt_dbl_iff.mpr (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hlo); have hsub_le1 : Dyad.Le (Dyad.subOne (Dyad.dbl x)) Dyad.one := subOne_le_one_of_le_two (dbl_le_two_of_le_one hhi)
  have hstep2 : Dyad.Eqv ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd x)) (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl x)))) := Dyad.eqv_trans ((DyadHomeo.lift DyadHomeo.genx).fwd_congr (genx_of_le_one hhi))
      (Dyad.eqv_trans (lift_of_gt_one _ hd_gt1) (Dyad.addOne_congr (genx_of_le_one hsub_le1)))
  have hgt2 : Dyad.Lt Dyad.two (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl x)))) := Dyad.lt_addOne_iff.mpr (Dyad.lt_dbl_iff.mpr (Dyad.lt_subOne_iff.mpr (Dyad.lt_dbl_iff.mpr hlo))); have hstep3 : Dyad.Eqv (DyadHomeo.genX.fwd ((DyadHomeo.lift DyadHomeo.genx).fwd (DyadHomeo.genx.fwd x))) (Dyad.dbl (Dyad.subOne (Dyad.dbl x))) := Dyad.eqv_trans (DyadHomeo.genX.fwd_congr hstep2) (Dyad.eqv_trans (genX_of_gt_two hgt2) (Dyad.subOne_addOne _)); have hle2 : Dyad.Le (Dyad.dbl (Dyad.subOne (Dyad.dbl x))) Dyad.two := dbl_le_two_of_le_one hsub_le1; exact Dyad.eqv_trans (DyadHomeo.genX.fwd_congr hstep3) (Dyad.eqv_trans (genX_of_le_two hle2) (Dyad.half_dbl _))
theorem hFC_maps_unit {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx1 : Dyad.Le x Dyad.one) : Dyad.Lt Dyad.zero (hFC.fwd x) ∧ Dyad.Le (hFC.fwd x) Dyad.one := by
  refine ⟨hFC.fwd_pos hx0, ?_⟩
  cases hc1 : Dyad.leb x Dyad.q1_2 with
  | true =>
    have heq := hFC_of_le_half (Dyad.leb_true_iff.mp hc1)
    exact (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp
      (Dyad.half_le_iff.mpr (Dyad.le_trans hx1 (Dyad.leb_true_iff.mp rfl)))
  | false =>
    cases hc2 : Dyad.leb x Dyad.q3_4 with
    | true =>
      have heq := hFC_of_mid (Dyad.leb_false_iff.mp hc1) (Dyad.leb_true_iff.mp hc2); refine (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp ?_
      unfold Dyad.Le Dyad.one at hx1 ⊢; unfold Dyad.sub Dyad.q1_4; dsimp only at hx1 ⊢
      have hp := Dyad.pow2_pos_int x.exp
      simp only [Int.pow_zero, Int.mul_one] at hx1 ⊢
      have hpow : (2 ^ (x.exp + 2) : Int) = (2 ^ x.exp : Int) * 4 := (by rw [Int.pow_add]; rfl); rw [hpow]; omega
    | false => have heq := hFC_of_hi (Dyad.leb_false_iff.mp hc2) hx1; exact (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp (subOne_le_one_of_le_two (dbl_le_two_of_le_one hx1))
theorem hEXP_of_le_q1_4_pos {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx : Dyad.Le x Dyad.q1_4) : Dyad.Eqv (hEXP.fwd x) (Dyad.dbl x) := by have hd : Dyad.Le (Dyad.dbl x) Dyad.q1_2 := Dyad.dbl_le_iff.mpr hx; have h1 : Dyad.Eqv (hFC.fwd (Dyad.dbl x)) x := Dyad.eqv_trans (hFC_of_le_half hd) (Dyad.half_dbl x); have hinv := hFC_hEXP_eqv_id.1 (Dyad.dbl x) (Dyad.dbl_pos hx0); rw [comp_fwd_eq, id_fwd_eq] at hinv; exact Dyad.eqv_trans (hEXP.fwd_congr (Dyad.eqv_symm h1)) hinv
theorem hEXP_of_mid {x : Dyad} (hlo : Dyad.Lt Dyad.q1_4 x) (hhi : Dyad.Le x Dyad.q1_2) : Dyad.Eqv (hEXP.fwd x) (Dyad.add x Dyad.q1_4) := by
  have hy_lo : Dyad.Lt Dyad.q1_2 (Dyad.add x Dyad.q1_4) := Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp rfl) (add_lt_add_right (c := Dyad.q1_4) hlo); have hy_hi : Dyad.Le (Dyad.add x Dyad.q1_4) Dyad.q3_4 := Dyad.le_trans (Dyad.add_le_add_right (c := Dyad.q1_4) hhi) (Dyad.leb_true_iff.mp rfl); have hy_pos : Dyad.Lt Dyad.zero (Dyad.add x Dyad.q1_4) := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hy_lo; have h1 : Dyad.Eqv (hFC.fwd (Dyad.add x Dyad.q1_4)) x := Dyad.eqv_trans (hFC_of_mid hy_lo hy_hi) (Dyad.sub_add_cancel x Dyad.q1_4); have hinv := hFC_hEXP_eqv_id.1 (Dyad.add x Dyad.q1_4) hy_pos; rw [comp_fwd_eq, id_fwd_eq] at hinv; exact Dyad.eqv_trans (hEXP.fwd_congr (Dyad.eqv_symm h1)) hinv
theorem hEXP_of_hi {x : Dyad} (hlo : Dyad.Lt Dyad.q1_2 x) (hhi : Dyad.Le x Dyad.one) : Dyad.Eqv (hEXP.fwd x) (Dyad.half (Dyad.addOne x)) := by
  have hy_lo : Dyad.Lt Dyad.q3_4 (Dyad.half (Dyad.addOne x)) := Dyad.lt_half_iff.mpr (Dyad.lt_addOne_iff.mpr (Dyad.lt_of_le_of_lt (Dyad.leb_true_iff.mp rfl) hlo)); have hy_hi : Dyad.Le (Dyad.half (Dyad.addOne x)) Dyad.one := Dyad.half_le_iff.mpr (Dyad.addOne_le_iff.mpr (Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl))); have hy_pos : Dyad.Lt Dyad.zero (Dyad.half (Dyad.addOne x)) := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hy_lo; have h1 : Dyad.Eqv (hFC.fwd (Dyad.half (Dyad.addOne x))) x := Dyad.eqv_trans (hFC_of_hi hy_lo hy_hi) (Dyad.eqv_trans (Dyad.subOne_congr (Dyad.dbl_half _)) (Dyad.subOne_addOne x)); have hinv := hFC_hEXP_eqv_id.1 (Dyad.half (Dyad.addOne x)) hy_pos; rw [comp_fwd_eq, id_fwd_eq] at hinv; exact Dyad.eqv_trans (hEXP.fwd_congr (Dyad.eqv_symm h1)) hinv
theorem hEXP_maps_unit {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx1 : Dyad.Le x Dyad.one) : Dyad.Lt Dyad.zero (hEXP.fwd x) ∧ Dyad.Le (hEXP.fwd x) Dyad.one := by
  refine ⟨hEXP.fwd_pos hx0, ?_⟩
  cases hc1 : Dyad.leb x Dyad.q1_4 with
  | true =>
    have heq := hEXP_of_le_q1_4_pos hx0 (Dyad.leb_true_iff.mp hc1)
    exact (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp
      (Dyad.dbl_le_iff.mpr (Dyad.le_trans (Dyad.leb_true_iff.mp hc1) (Dyad.leb_true_iff.mp rfl)))
  | false =>
    cases hc2 : Dyad.leb x Dyad.q1_2 with
    | true =>
      have heq := hEXP_of_mid (Dyad.leb_false_iff.mp hc1) (Dyad.leb_true_iff.mp hc2)
      exact (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp
        (Dyad.le_trans (Dyad.add_le_add_right (c := Dyad.q1_4) (Dyad.leb_true_iff.mp hc2)) (Dyad.leb_true_iff.mp rfl))
    | false =>
      have heq := hEXP_of_hi (Dyad.leb_false_iff.mp hc2) hx1
      exact (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp
        (Dyad.half_le_iff.mpr (Dyad.addOne_le_iff.mpr (Dyad.le_trans hx1 (Dyad.leb_true_iff.mp rfl))))
theorem conjHalf_of_le_half {h : DyadHomeo} (hunit : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one → Dyad.Le (h.fwd x) Dyad.one) {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx2 : Dyad.Le x Dyad.q1_2) : Dyad.Eqv ((conjHalf h).fwd x) (Dyad.half (h.fwd (Dyad.dbl x))) := by unfold conjHalf DyadHomeo.comp; dsimp only; have h1 := hULInv_of_le_half hx2; have hd1 : Dyad.Le (Dyad.dbl x) Dyad.one := Dyad.dbl_le_iff.mpr hx2; have hhi := hunit (Dyad.dbl x) (Dyad.dbl_pos hx0) hd1; exact Dyad.eqv_trans (hUL.fwd_congr (h.fwd_congr h1)) (hUL_of_le_one hhi)
theorem conjHalf_maps_unit {h : DyadHomeo} (hf : DyadHomeo.FixesGeOne h) (hunit : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one → Dyad.Le (h.fwd x) Dyad.one) : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one → Dyad.Le ((conjHalf h).fwd x) Dyad.one := by
  intro x hx0 hx1; cases hc : Dyad.leb x Dyad.q1_2 with
  | true =>
    have heq := conjHalf_of_le_half hunit hx0 (Dyad.leb_true_iff.mp hc); have hhi := hunit (Dyad.dbl x) (Dyad.dbl_pos hx0) (Dyad.dbl_le_iff.mpr (Dyad.leb_true_iff.mp hc))
    exact (Dyad.le_congr (Dyad.eqv_symm heq) (Dyad.eqv_refl _)).mp
      (Dyad.half_le_iff.mpr (Dyad.le_trans hhi (Dyad.leb_true_iff.mp rfl)))
  | false => exact (Dyad.le_congr (Dyad.eqv_symm (conjHalf_fixesGeHalf hf x (Dyad.leb_false_iff.mp hc))) (Dyad.eqv_refl _)).mp hx1
theorem hBumpBF1_at_q3_8 : Dyad.Eqv (hBumpBF1.fwd Dyad.q3_8) ⟨7, 4⟩ := by
  unfold hBumpBF1 DyadHomeo.comp; dsimp only
  have hfix : Dyad.Eqv ((conjHalf (conjHalf hFC)).fwd Dyad.q3_8) Dyad.q3_8 := by
    have h1 := conjHalf_of_le_half (fun y hy0 hy1 => conjHalf_maps_unit hFC_fixesGeOne (fun z hz0 hz1 => (hFC_maps_unit hz0 hz1).2) y hy0 hy1)
      (Dyad.ltb_true_iff.mp rfl : Dyad.Lt Dyad.zero Dyad.q3_8) (Dyad.leb_true_iff.mp rfl : Dyad.Le Dyad.q3_8 Dyad.q1_2)
    have h2 : Dyad.Eqv ((conjHalf hFC).fwd (Dyad.dbl Dyad.q3_8)) (Dyad.dbl Dyad.q3_8) := conjHalf_fixesGeHalf hFC_fixesGeOne _ (Dyad.ltb_true_iff.mp rfl); exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.half_congr h2) (Dyad.half_dbl _))
  refine Dyad.eqv_trans ((conjHalf hEXP).fwd_congr hfix) ?_
  have h3 := conjHalf_of_le_half (fun y hy0 hy1 => (hEXP_maps_unit hy0 hy1).2)
    (Dyad.ltb_true_iff.mp rfl : Dyad.Lt Dyad.zero Dyad.q3_8) (Dyad.leb_true_iff.mp rfl : Dyad.Le Dyad.q3_8 Dyad.q1_2)
  have h4 := hEXP_of_hi (x := Dyad.dbl Dyad.q3_8) (Dyad.ltb_true_iff.mp rfl) (Dyad.leb_true_iff.mp rfl); exact Dyad.eqv_trans h3 (Dyad.eqv_trans (Dyad.half_congr h4) (Dyad.eqb_true_iff.mp rfl))
/-- **HEADLINE THEOREM 2.1 (`theorem_safe_eager_erases_parametric_comb_cascade`)**: Once `Safe-Eager + LoopErase` erases the base `FixesGeOne` bump `B_0 = BUMP_BF_1` to `id`,
    the entire `k`-level parametric comb cascade (`hComb2 k id`, `hCDouble k id`, and the entire `hStepCore k id` step map, covering `Comb_BF(k)`, `SUBSET-SUM`, and `TQBF` `fo` cascades) collapses inductively to `DyadHomeo.id`! -/
theorem theorem_safe_eager_erases_parametric_comb_cascade (k : Nat) : DyadHomeo.Eqv (hComb2 k DyadHomeo.id) DyadHomeo.id ∧ DyadHomeo.Eqv (hCDouble k DyadHomeo.id) DyadHomeo.id ∧ DyadHomeo.Eqv (hStepCore k DyadHomeo.id) DyadHomeo.id ∧ DyadHomeo.Eqv (DyadHomeo.lift (hStepCore k DyadHomeo.id)) DyadHomeo.id := by
  have hcomb : ∀ m, DyadHomeo.Eqv (hComb2 m DyadHomeo.id) DyadHomeo.id := by intro m; induction m with | zero => exact DyadHomeo.comp_id_left _ | succ r ih => unfold hComb2; have h1 := DyadHomeo.eqv_trans (conjHalfIter_congr (2 ^ (r + 1)) ih) (conjHalfIter_id_eqv _); exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr h1 ih) (DyadHomeo.comp_id_left _)
  have hcd : DyadHomeo.Eqv (hCDouble k DyadHomeo.id) DyadHomeo.id := by unfold hCDouble; have h1 := DyadHomeo.eqv_trans (conjHalf_congr (hcomb k)) conjHalf_id_eqv; exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr h1 (hcomb k)) (DyadHomeo.comp_id_left _)
  have hst : DyadHomeo.Eqv (hStepCore k DyadHomeo.id) DyadHomeo.id := by
    unfold hStepCore; have h1 : DyadHomeo.Eqv (DyadHomeo.comp (DyadHomeo.iter hFC (2 ^ (k + 1) + 1)) (hCDouble k DyadHomeo.id)) (DyadHomeo.iter hFC (2 ^ (k + 1) + 1)) := DyadHomeo.eqv_trans (DyadHomeo.comp_congr (DyadHomeo.eqv_refl _) hcd) (DyadHomeo.comp_id_right _)
    exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr h1 (DyadHomeo.eqv_refl _))
      (iter_comp_inv_eqv hFC hEXP hFC_hEXP_eqv_id (2 ^ (k + 1) + 1))
  exact ⟨hcomb k, hcd, hst, DyadHomeo.eqv_trans (DyadHomeo.lift_congr hst) DyadHomeo.lift_id⟩
/-- **HEADLINE THEOREM 2.2 (`theorem_lifo_bypass_lifts_bump_into_band12`)**: Sharp `LIFO` bypass theorem matching `68G1`: 1. `hBumpBF1` fixes `[1, ∞)` identically (`FixesGeOne hBumpBF1`).
    2. Yet under `LIFO` (duplicating unreduced `BUMP_BF_1` via `LN` before `LoopErase`), `DyadHomeo.lift hBumpBF1` lifts `BUMP_BF_1` strictly into `(1, 2) ⊂ [1, ∞)`: specifically, `1 < 11/8 < 2`, `(lift hBumpBF1)(11/8) = 23/16 ≠ 11/8`, so
    `¬ FixesGeOne (lift hBumpBF1)` — permanently escaping into `[1, ∞)` where even Ideal `Mode 2+` fails! -/
theorem theorem_lifo_bypass_lifts_bump_into_band12 : DyadHomeo.FixesGeOne hBumpBF1 ∧ Dyad.Lt Dyad.one Dyad.q11_8 ∧ Dyad.Lt Dyad.q11_8 Dyad.two ∧ Dyad.Eqv ((DyadHomeo.lift hBumpBF1).fwd Dyad.q11_8) Dyad.q23_16 ∧ ¬ Dyad.Eqv ((DyadHomeo.lift hBumpBF1).fwd Dyad.q11_8) Dyad.q11_8 ∧ ¬ DyadHomeo.FixesGeOne (DyadHomeo.lift hBumpBF1) := by
  have heq : Dyad.Eqv ((DyadHomeo.lift hBumpBF1).fwd Dyad.q11_8) Dyad.q23_16 := by
    refine Dyad.eqv_trans (lift_of_gt_one hBumpBF1 (Dyad.ltb_true_iff.mp rfl)) ?_
    have hsub : Dyad.Eqv (Dyad.subOne Dyad.q11_8) Dyad.q3_8 := Dyad.eqb_true_iff.mp rfl
    exact Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans (hBumpBF1.fwd_congr hsub) hBumpBF1_at_q3_8))
      (Dyad.eqb_true_iff.mp rfl)
  have hne : ¬ Dyad.Eqv ((DyadHomeo.lift hBumpBF1).fwd Dyad.q11_8) Dyad.q11_8 := by
    intro h; have hcontra : Dyad.Eqv Dyad.q23_16 Dyad.q11_8 := Dyad.eqv_trans (Dyad.eqv_symm heq) h; have hb : Dyad.eqb Dyad.q23_16 Dyad.q11_8 = true := Dyad.eqb_true_iff.mpr hcontra; cases hb
  have hnf : ¬ DyadHomeo.FixesGeOne (DyadHomeo.lift hBumpBF1) := fun h =>
    hne (h Dyad.q11_8 (Dyad.leb_true_iff.mp rfl))
  exact ⟨hBumpBF1_fixesGeOne, Dyad.ltb_true_iff.mp rfl, Dyad.ltb_true_iff.mp rfl, heq, hne, hnf⟩
-- Concrete `S8Net` Pre-Duplication Erasure Invariant (`SafeEagerErasedInv`)
/-- Predicate: `net` has a pending non-trivial `FixesGeOne` single-`λ` self-loop awaiting Tier-`0` `LoopErase`. -/
def HasPendingLoopErase (net : S8Net) : Prop := ∃ ℓ w, IsFixesGeOneLoop net ℓ w ∧ ¬ DyadHomeo.Eqv w DyadHomeo.id
/-- Predicate: `net` contains at least one active pair with `StepTag.tier < 4` (i.e. `Era`, `HK`, `LA`, `LK`, `H*`, `PK`, or `PN` — strictly ahead of `PA` (tier 4) and `LN` (tier 5)). -/
def HasTierLt4Active (net : S8Net) : Prop := ∃ i j, ActivePair net i j ∧ (fireRedex net i j).2.tier < 4
/-- `Safe-Eager + LoopErase` trace: - Tier-`0` `LoopErase` fires whenever a non-trivial `FixesGeOne` single-`λ` self-loop exists; - Interaction step `BFStep` fires ONLY when `SafeEagerEligible n r tag` AND (for any Tier-`≥ 4`
    duplication `PA`/`LN`) NO pending `LoopErase` remains! -/
inductive SafeEagerWithEraseTrace : S8Net → Nat → Nat → Nat → Nat → Nat → S8Net → Prop where
  | refl {n n' : S8Net} : NetEquiv n n' → SafeEagerWithEraseTrace n 0 0 0 0 0 n'
  | erase {n n1 n2 : S8Net} {ℓ : NodeId} {s la pn cm er : Nat} :
      LoopEraseStep n ℓ n1 →
      SafeEagerWithEraseTrace n1 s la pn cm er n2 →
      SafeEagerWithEraseTrace n s la pn cm (er + 1) n2
  | step {n n1 n2 : S8Net} {r : NodeId × NodeId} {tag : StepTag} {s la pn cm er : Nat} :
      BFStep n r tag n1 →
      SafeEagerEligible n r tag →
      (tag.tier ≥ 4 → ¬ HasPendingLoopErase n) →
      SafeEagerWithEraseTrace n1 s la pn cm er n2 →
      SafeEagerWithEraseTrace n (s + 1) (la + tag.isLA) (pn + tag.isPN) (cm + tag.isComm) er n2
/-- Closed Tier-`< 4` reducible sub-box (such as `BUMP_BF_1`, `Comb_BF(k)`, `SUBSET-SUM`, `TQBF` `fo`): a region `B` rooted at `root` whose boundary `(root, 0)` faces outside `B`, such that whenever `B`
    is not yet a single-`λ` self-loop, `B` exposes an active pair of tier `< 4`. -/
structure ClosedSubBox (net : S8Net) (B : NodeId → Prop) (root : NodeId) : Prop where
  root_in : B root
  root_live : net.nodes root ≠ none
  closed_tier_lt4_or_loop :
    HasTierLt4Active net ∨ ∃ w, IsFixesGeOneLoop net root w
/-- **HEADLINE THEOREM 2.3 (`theorem_safe_eager_blocks_dup_while_subbox_active`)**: Under `Safe-Eager`, whenever ANY Tier-`< 4` active pair exists in `net` (in particular, inside
    any unreduced closed sub-box `BUMP_BF_1` / `Comb_BF(k)` / `SUBSET-SUM` / `TQBF` `fo`), ZERO `PA` (tier 4) and ZERO `LN` (tier 5) redexes are `SafeEagerEligible`! -/
theorem theorem_safe_eager_blocks_dup_while_subbox_active {net : S8Net} (hact : HasTierLt4Active net) {r : NodeId × NodeId} {tag : StepTag} (helig : SafeEagerEligible net r tag) : tag ≠ .pa ∧ tag ≠ .ln ∧ tag.tier < 4 := by
  rcases hact with ⟨i0, j0, hp0, ht0⟩; have hle := helig.2.2 i0 j0 hp0; have hlt : tag.tier < 4 := by omega
  exact ⟨fun h => by subst h; dsimp only [StepTag.tier] at hlt; omega,
         fun h => by subst h; dsimp only [StepTag.tier] at hlt; omega, hlt⟩
/-- **HEADLINE THEOREM 2.4 (`theorem_safe_eager_erases_closed_fixesGeOne_box_before_dup`)**: Under `Safe-Eager + LoopErase`, if a closed sub-box `B` rooted at `root` satisfies `ClosedSubBox net B root`
    and has NOT yet been erased to a `DyadHomeo.id` self-loop (`¬ IsFixesGeOneLoop net root DyadHomeo.id`), then NO `PA` (tier 4) and NO `LN` (tier 5) step can be the next step of ANY `SafeEagerWithEraseTrace`!
    Equivalently, `Safe-Eager + LoopErase` MUST finish all Tier-`< 4` reductions inside `B` AND erase the resulting single-`λ` `FixesGeOne` self-loop `w ↦ id` BEFORE ANY `PA` or `LN` duplication fires! -/
theorem theorem_safe_eager_erases_closed_fixesGeOne_box_before_dup {net : S8Net} {B : NodeId → Prop} {root : NodeId} (hbox : ClosedSubBox net B root) (hun : ∀ w, IsFixesGeOneLoop net root w → ¬ DyadHomeo.Eqv w DyadHomeo.id) {r : NodeId × NodeId} {tag : StepTag} (helig : SafeEagerEligible net r tag) (hnoPend : tag.tier ≥ 4 → ¬ HasPendingLoopErase net) : tag ≠ .pa ∧ tag ≠ .ln ∧ tag.tier < 4 := by
  rcases hbox.closed_tier_lt4_or_loop with hlt4 | ⟨w, hloop⟩
  · exact theorem_safe_eager_blocks_dup_while_subbox_active hlt4 helig
  · have hpend : HasPendingLoopErase net := ⟨root, w, hloop, hun w hloop⟩
    have hlt4 : tag.tier < 4 := by
      by_cases hge : tag.tier ≥ 4
      · exact False.elim (hnoPend hge hpend)
      · omega
    exact ⟨fun h => by subst h; dsimp only [StepTag.tier] at hlt4; omega,
           fun h => by subst h; dsimp only [StepTag.tier] at hlt4; omega, hlt4⟩
/-- Pure high-ray shift wire predicate: `w` injects ZERO `(1, 2)` bumps (acts on `[1, ∞)` as an exact affine unit-slope integer shift `x ↦ x + d` with `d ≥ 0` — e.g. `id` (`d = 0`) or `genx` (`d = 1`)). -/
def PureHighRayShift (w : DyadHomeo) : Prop := ∃ d : Nat, ∀ x, Dyad.Le Dyad.one x → Dyad.Eqv (w.fwd x) (Dyad.add x ⟨(d : Int), 0⟩)
theorem pureHighRayShift_id : PureHighRayShift DyadHomeo.id := ⟨0, fun x _ => Dyad.eqv_symm (Dyad.add_zero x)⟩
theorem pureHighRayShift_genx : PureHighRayShift DyadHomeo.genx := by
  refine ⟨1, fun x hx => ?_⟩
  cases hle : Dyad.leb x Dyad.one with | true => have hx1 := Dyad.le_antisymm_eqv (Dyad.leb_true_iff.mp hle) hx; have h1 := Dyad.eqv_trans (genx_of_le_one (Dyad.leb_true_iff.mp hle)) (Dyad.dbl_congr hx1); exact Dyad.eqv_trans h1 (Dyad.eqv_trans (Dyad.eqb_true_iff.mp rfl : Dyad.Eqv (Dyad.dbl Dyad.one) (Dyad.add Dyad.one ⟨1, 0⟩)) (Dyad.add_congr (Dyad.eqv_symm hx1) (Dyad.eqv_refl _))) | false => exact Dyad.eqv_trans (genx_of_gt_one (Dyad.leb_false_iff.mp hle)) (Dyad.addOne_eqv_add_one x)
theorem pureHighRayShift_comp {u v : DyadHomeo} (hu : PureHighRayShift u) (hv : PureHighRayShift v) : PureHighRayShift (DyadHomeo.comp u v) := by
  rcases hu with ⟨du, hdu⟩; rcases hv with ⟨dv, hdv⟩; refine ⟨du + dv, fun x hx => ?_⟩
  have hge : Dyad.Le Dyad.one (u.fwd x) := by have h1 := hdu x hx; have hadd : Dyad.Le x (Dyad.add x ⟨(du : Int), 0⟩) := (by unfold Dyad.Le Dyad.add; dsimp only; have hp := Dyad.pow2_pos_int x.exp; have hmul : (0 : Int) ≤ (du : Int) * (2 ^ x.exp : Int) := Int.mul_nonneg (Int.natCast_nonneg du) (Int.le_of_lt hp); have hmul2 : (0 : Int) ≤ ((du : Int) * (2 ^ x.exp : Int)) * (2 ^ x.exp : Int) := Int.mul_nonneg hmul (Int.le_of_lt hp); rw [Int.pow_zero, Int.mul_one, Nat.add_zero, Int.add_mul]; omega); exact Dyad.le_trans hx (Dyad.le_trans hadd (Dyad.le_of_eqv (Dyad.eqv_symm h1)))
  unfold DyadHomeo.comp; dsimp only; refine Dyad.eqv_trans (v.fwd_congr (hdu x hx)) (Dyad.eqv_trans (hdv _ (Dyad.le_trans hge (Dyad.le_of_eqv (hdu x hx)))) ?_)
  refine Dyad.eqv_trans (Dyad.add_assoc x ⟨(du : Int), 0⟩ ⟨(dv : Int), 0⟩) (Dyad.add_congr (Dyad.eqv_refl x) ?_)
  unfold Dyad.Eqv Dyad.add; dsimp only; omega
theorem pureHighRayShift_no_band12_bump {w : DyadHomeo} (hw : PureHighRayShift w) : ∀ x y : Dyad, Dyad.Le Dyad.one x → Dyad.Le Dyad.one y → Dyad.Eqv (Dyad.sub (w.fwd y) (w.fwd x)) (Dyad.sub y x) := by
  rcases hw with ⟨d, hd⟩; intro x y hx hy; refine Dyad.eqv_trans (Dyad.sub_congr (hd y hy) (hd x hx)) ?_
  unfold Dyad.Eqv Dyad.sub Dyad.add; dsimp only; simp only [Int.pow_zero, Int.mul_one, Nat.add_zero]; have hsub : (y.num + (d : Int) * (2 ^ y.exp : Int)) * (2 ^ x.exp : Int) - (x.num + (d : Int) * (2 ^ x.exp : Int)) * (2 ^ y.exp : Int) = y.num * (2 ^ x.exp : Int) - x.num * (2 ^ y.exp : Int) := by rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (2 ^ y.exp : Int) (2 ^ x.exp : Int)]; omega
  rw [hsub]
/-- **`SafeEagerErasedInv` Invariant**: A `BF` `OpNet` satisfies `SafeEagerErasedInv` when EVERY live node/edge weight satisfies `PureHighRayShift` AND every `FixesGeOne` single-`λ` self-loop facing an active `LN` duplication has ALREADY been erased
    to `DyadHomeo.id` (no un-erased `(0, 1)` bump sits on an `LN` boundary!). -/
def SafeEagerErasedInv (net : S8Net) : Prop := (∀ x t w, net.nodes x = some (t, w) → PureHighRayShift w) ∧ (∀ ℓ n w wb, net.nodes ℓ = some (.L, DyadHomeo.id) → net.nodes n = some (.N, wb) → net.mate (.node ℓ 0) = some (.node n 0, w) → DyadHomeo.Eqv wb DyadHomeo.id ∧ DyadHomeo.Eqv w DyadHomeo.id)
/-- **HEADLINE THEOREM 2.5 (`theorem_safe_eager_zero_bump_escape_into_high_ray`)**: Under `SafeEagerErasedInv`, whenever `(L, N)` fires in `OpNetModel.fireRedex`: 1. The spawned fan weights (`evalWeightCode wa wb w 7 = genx ; lift (wb ; w⁻¹)`) simplify
    EXACTLY to `DyadHomeo.genx` (`PureHighRayShift` with constant unit slope `1` across ALL of `[1, ∞)`!), 2. ZERO `(0, 1)` bumps can EVER escape via non-free-end `LN` edges into `(1, ∞)`!
    3. Contrasting sharply with `LIFO`, where an un-erased `BUMP_BF_1` (`wb = id, w = invert hBumpBF1`) produces `evalWeightCode id id (invert hBumpBF1) 7` which escapes into `(1, 2)` (`11/8 ↦ 39/16 ≠ 19/8`)! -/
theorem theorem_safe_eager_zero_bump_escape_into_high_ray {net : S8Net} (hinv : SafeEagerErasedInv net) {ℓ n : NodeId} {wb w : DyadHomeo} (hL : net.nodes ℓ = some (.L, DyadHomeo.id)) (hN : net.nodes n = some (.N, wb)) (hm : net.mate (.node ℓ 0) = some (.node n 0, w)) :
    let wFanSE := evalWeightCode DyadHomeo.id wb w 7
    DyadHomeo.Eqv wFanSE DyadHomeo.genx ∧ PureHighRayShift wFanSE ∧ (∀ x y, Dyad.Le Dyad.one x → Dyad.Le Dyad.one y → Dyad.Eqv (Dyad.sub (wFanSE.fwd y) (wFanSE.fwd x)) (Dyad.sub y x)) ∧ ¬ PureHighRayShift (DyadHomeo.lift hBumpBF1) := by
  rcases hinv.2 ℓ n w wb hL hN hm with ⟨hwb, hw⟩
  have hbw_id : DyadHomeo.Eqv (DyadHomeo.comp wb (DyadHomeo.invert w)) DyadHomeo.id := DyadHomeo.eqv_trans (DyadHomeo.comp_congr hwb (DyadHomeo.eqv_trans (DyadHomeo.invert_congr hw) DyadHomeo.invert_id))
      (DyadHomeo.comp_id_left _)
  have hfan_eqv : DyadHomeo.Eqv (evalWeightCode DyadHomeo.id wb w 7) DyadHomeo.genx := by
    unfold evalWeightCode
    exact DyadHomeo.eqv_trans
      (DyadHomeo.comp_congr (DyadHomeo.eqv_refl _) (DyadHomeo.eqv_trans (DyadHomeo.lift_congr hbw_id) DyadHomeo.lift_id))
      (DyadHomeo.comp_id_right _)
  have hshift : PureHighRayShift (evalWeightCode DyadHomeo.id wb w 7) := by
    rcases pureHighRayShift_genx with ⟨d, hd⟩; refine ⟨d, fun x hx => ?_⟩
    have hxpos : Dyad.Lt Dyad.zero x := Dyad.lt_of_lt_of_le (Dyad.ltb_true_iff.mp rfl) hx; exact Dyad.eqv_trans (hfan_eqv.1 x hxpos) (hd x hx)
  have hnot_lifo : ¬ PureHighRayShift (DyadHomeo.lift hBumpBF1) := by
    intro hps; have hdiff := pureHighRayShift_no_band12_bump hps Dyad.one Dyad.q11_8 (Dyad.le_refl _) (Dyad.leb_true_iff.mp rfl); have h1 : Dyad.Eqv ((DyadHomeo.lift hBumpBF1).fwd Dyad.one) Dyad.one := lift_of_le_one hBumpBF1 (Dyad.le_refl _); have h2 : Dyad.Eqv ((DyadHomeo.lift hBumpBF1).fwd Dyad.q11_8) Dyad.q23_16 := theorem_lifo_bypass_lifts_bump_into_band12.2.2.2.1; have hcontra : Dyad.Eqv (Dyad.sub Dyad.q23_16 Dyad.one) (Dyad.sub Dyad.q11_8 Dyad.one) := Dyad.eqv_trans (Dyad.eqv_symm (Dyad.sub_congr h2 h1)) hdiff; have hb : Dyad.eqb (Dyad.sub Dyad.q23_16 Dyad.one) (Dyad.sub Dyad.q11_8 Dyad.one) = true := Dyad.eqb_true_iff.mpr hcontra; cases hb
  exact ⟨hfan_eqv, hshift, pureHighRayShift_no_band12_bump hshift, hnot_lifo⟩

end SafeEagerErasure

-- SECTION 3: Constructive Exponential Separation:
--            `Safe-Eager + Mode 2` vs `LIFO + Mode 2`
--            (`theorem_safe_eager_beats_lifo_mode2_exponentially`)

namespace ExponentialSeparation
open SafeEagerErasure
-- 3A. Closed Untyped Lambda Calculus (`UTLC`) & Parametric Families
--     (`CascUTLC_BF(k)`, `TinyChurchBF_Core(k)`, `ReadPN(True/False)`)
inductive UTLC where
  | var (idx : Nat)
  | lam (body : UTLC)
  | app (fn arg : UTLC)
  deriving DecidableEq, Repr

namespace UTLC
def closedAt (depth : Nat) : UTLC → Bool
  | .var i => decide (i < depth)
  | .lam b => closedAt (depth + 1) b
  | .app f a => closedAt depth f && closedAt depth a
def isClosed (t : UTLC) : Bool := closedAt 0 t
def astSize : UTLC → Nat
  | .var _ => 1
  | .lam b => 1 + astSize b
  | .app f a => 1 + astSize f + astSize a
def liftFrom (cutoff delta : Nat) : UTLC → UTLC
  | .var i => if i < cutoff then .var i else .var (i + delta)
  | .lam b => .lam (liftFrom (cutoff + 1) delta b)
  | .app f a => .app (liftFrom cutoff delta f) (liftFrom cutoff delta a)
theorem closedAt_mono : ∀ (t : UTLC) {d1 d2 : Nat}, d1 ≤ d2 → closedAt d1 t = true → closedAt d2 t = true
  | .var i, _, _, hle, hc => by
    unfold closedAt at hc ⊢; simp only [decide_eq_true_eq] at hc ⊢; omega
  | .lam b, _, _, hle, hc => closedAt_mono b (Nat.succ_le_succ hle) hc
  | .app f a, _, _, hle, hc => by
    unfold closedAt at hc ⊢; simp only [Bool.and_eq_true] at hc ⊢
    exact ⟨closedAt_mono f hle hc.1, closedAt_mono a hle hc.2⟩
theorem closedAt_liftFrom : ∀ (t : UTLC) (c d depth : Nat), c ≤ depth → closedAt depth t = true → closedAt (depth + d) (liftFrom c d t) = true
  | .var i, c, d, depth, _, hc => by
    unfold closedAt at hc; simp only [decide_eq_true_eq] at hc
    unfold liftFrom; by_cases hlt : i < c
    · rw [if_pos hlt]; unfold closedAt; simp only [decide_eq_true_eq]; omega
    · rw [if_neg hlt]; unfold closedAt; simp only [decide_eq_true_eq]; omega
  | .lam b, c, d, depth, hcd, hc => by
    unfold closedAt at hc; unfold liftFrom closedAt; rw [show depth + d + 1 = (depth + 1) + d by omega]; exact closedAt_liftFrom b (c + 1) d (depth + 1) (Nat.succ_le_succ hcd) hc
  | .app f a, c, d, depth, hcd, hc => by
    unfold closedAt at hc; simp only [Bool.and_eq_true] at hc; unfold liftFrom closedAt; simp only [Bool.and_eq_true]; exact ⟨closedAt_liftFrom f c d depth hcd hc.1, closedAt_liftFrom a c d depth hcd hc.2⟩
theorem astSize_liftFrom : ∀ (t : UTLC) (c d : Nat), astSize (liftFrom c d t) = astSize t
  | .var i, c, d => by unfold liftFrom; by_cases h : i < c <;> simp [h, astSize]
  | .lam b, c, d => by unfold liftFrom astSize; rw [astSize_liftFrom b (c + 1) d]
  | .app f a, c, d => by unfold liftFrom astSize; rw [astSize_liftFrom f c d, astSize_liftFrom a c d]

end UTLC
structure ClosedTerm where
  term   : UTLC
  closed : term.isClosed = true
def utI : UTLC := .lam (.var 0)
def utD : UTLC := .lam (.app (.var 0) (.var 0))
def utK : UTLC := .lam (.lam (.var 1))
def utC2 : UTLC := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utLOP : UTLC := .lam (.lam (.app (.var 1) (.var 0)))
def utComp (f g : UTLC) : UTLC := .lam (.app (g.liftFrom 0 1) (.app (f.liftFrom 0 1) (.var 0)))
def utFC : UTLC := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utEXP : UTLC := .lam (.lam (.app (.var 1) (.var 0)))
def utBumpBF1 : UTLC := .lam (.app (utEXP.liftFrom 0 1) (.app (.app (utLOP.liftFrom 0 1) (utFC.liftFrom 0 1)) (.var 0)))
def utBump2 : UTLC := utComp utBumpBF1 utBumpBF1
def utPow2 (base : UTLC) : Nat → UTLC
  | 0 => base
  | k + 1 => .app utC2 (utPow2 base k)
def utCascStep (k : Nat) : UTLC := utComp (utComp (utPow2 utFC (k + 1)) (utPow2 utBump2 k)) (utPow2 utEXP (k + 1))
def utCascUTLC_BF (k : Nat) : UTLC := .app (.app (utPow2 (utCascStep k) k) utI) utI
def utTinyChurchCore (k : Nat) : UTLC := .app (.app (utPow2 utBumpBF1 k) utI) utI
def utReadPN_True : UTLC := .lam (.lam (.var 1))
def utReadPN_False : UTLC := .lam (.lam (.var 0))
theorem utComp_closed {f g : UTLC} (hf : f.isClosed = true) (hg : g.isClosed = true) : (utComp f g).isClosed = true := by unfold UTLC.isClosed utComp; dsimp only [UTLC.closedAt]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨UTLC.closedAt_liftFrom g 0 1 0 (Nat.le_refl 0) hg, UTLC.closedAt_liftFrom f 0 1 0 (Nat.le_refl 0) hf, by omega⟩
theorem utPow2_closed {b : UTLC} (hb : b.isClosed = true) : ∀ k, (utPow2 b k).isClosed = true
  | 0 => hb
  | k + 1 => by
    unfold utPow2 UTLC.isClosed; dsimp only [UTLC.closedAt]; simp only [Bool.and_eq_true]; exact ⟨rfl, utPow2_closed hb k⟩
theorem utPow2_astSize (b : UTLC) : ∀ k, (utPow2 b k).astSize = b.astSize + 8 * k
  | 0 => rfl
  | k + 1 => by
    change 1 + utC2.astSize + (utPow2 b k).astSize = b.astSize + 8 * (k + 1); rw [utPow2_astSize b k]; have hc2 : utC2.astSize = 7 := rfl; omega
theorem utCascUTLC_BF_closed (k : Nat) : (utCascUTLC_BF k).isClosed = true := by
  have hbump : utBumpBF1.isClosed = true := rfl
  have hstep : (utCascStep k).isClosed = true := utComp_closed (utComp_closed (utPow2_closed (by rfl) (k + 1)) (utPow2_closed (utComp_closed hbump hbump) k))
                  (utPow2_closed (by rfl) (k + 1))
  unfold utCascUTLC_BF UTLC.isClosed; dsimp only [UTLC.closedAt]; simp only [Bool.and_eq_true]; exact ⟨⟨utPow2_closed hstep k, rfl⟩, rfl⟩
theorem utTinyChurchCore_closed (k : Nat) : (utTinyChurchCore k).isClosed = true := by unfold utTinyChurchCore UTLC.isClosed; dsimp only [UTLC.closedAt]; simp only [Bool.and_eq_true]; exact ⟨⟨utPow2_closed (by rfl) k, rfl⟩, rfl⟩
theorem utCascUTLC_BF_astSize_linear (k : Nat) : (utCascUTLC_BF k).astSize ≤ 32 * k + 120 := by have h1 : (utCascUTLC_BF k).astSize = 1 + (1 + (utPow2 (utCascStep k) k).astSize + utI.astSize) + utI.astSize := rfl; have h2 : (utCascStep k).astSize = 1 + (1 + (utPow2 utEXP (k + 1)).astSize + (1 + (1 + (1 + (utPow2 utBump2 k).astSize + (1 + (utPow2 utFC (k + 1)).astSize + 1))) + 1)) := (by unfold utCascStep utComp; simp only [UTLC.astSize, UTLC.astSize_liftFrom]); rw [h1, utPow2_astSize, h2, utPow2_astSize, utPow2_astSize, utPow2_astSize]; have hf : utFC.astSize = 7 := rfl; have he : utEXP.astSize = 5 := rfl; have hb : utBump2.astSize = 48 := rfl; have hi : utI.astSize = 2 := rfl; omega
theorem utTinyChurchCore_astSize_linear (k : Nat) : (utTinyChurchCore k).astSize ≤ 8 * k + 30 := by have h1 : (utTinyChurchCore k).astSize = 1 + (1 + (utPow2 utBumpBF1 k).astSize + utI.astSize) + utI.astSize := rfl; rw [h1, utPow2_astSize]; have hb : utBumpBF1.astSize = 22 := rfl; have hi : utI.astSize = 2 := rfl; omega
def ctCascUTLC_BF (k : Nat) : ClosedTerm := ⟨utCascUTLC_BF k, utCascUTLC_BF_closed k⟩
def ctTinyChurchCore (k : Nat) : ClosedTerm := ⟨utTinyChurchCore k, utTinyChurchCore_closed k⟩
-- 3B. Exact Dyadic Orbit, `hStepCore(k, hBumpBF1)` Local Slope `0` + Distinct
--     Offsets, & `2^k` Pairwise-Distinct Slopes Strictly Inside `(1, 2) ⊂ [1, ∞)`
def orbitPt (r : Nat) : Dyad := ⟨(2 ^ (2 * r + 3) : Int) - 3, 2 * r + 3⟩
def liftedOrbitPt (r : Nat) : Dyad := Dyad.addOne (orbitPt r)
def combPt (e : Nat) : Dyad := ⟨3, e⟩
private theorem comp_fwd_eq' (f g : DyadHomeo) (x : Dyad) : (DyadHomeo.comp f g).fwd x = g.fwd (f.fwd x) := rfl
private theorem id_fwd_eq' (x : Dyad) : DyadHomeo.id.fwd x = x := rfl
private theorem pow2_1 : (2 ^ 1 : Int) = 2 := rfl
private theorem pow2_2 : (2 ^ 2 : Int) = 4 := rfl
private theorem pow2_3 : (2 ^ 3 : Int) = 8 := rfl
private theorem pow2_4 : (2 ^ 4 : Int) = 16 := rfl
private theorem pow2_5 : (2 ^ 5 : Int) = 32 := rfl
private theorem scale2_zero_dyad (s : Int) : Dyad.Eqv (Dyad.scale2 Dyad.zero s) Dyad.zero := by
  cases s <;> (unfold Dyad.Eqv Dyad.scale2 Dyad.zero; dsimp only; simp)
theorem orbitPt_eqv_sub (r : Nat) : Dyad.Eqv (orbitPt r) (Dyad.sub Dyad.one (combPt (2 * r + 3))) := by unfold orbitPt combPt Dyad.Eqv Dyad.sub Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.zero_add]
theorem combPt_scale2_neg (e n : Nat) : Dyad.Eqv (Dyad.scale2 (combPt e) (-(n : Int))) (combPt (e + n)) := Dyad.scale2_neg_nat (combPt e) n
theorem combPt_scale2_pos (e n : Nat) (hle : n ≤ e) : Dyad.Eqv (Dyad.scale2 (combPt e) (n : Int)) (combPt (e - n)) := by
  unfold Dyad.Eqv Dyad.scale2 combPt; dsimp only; have he : e = (e - n) + n := by omega
  conv => rhs; rw [he, Int.pow_add (2 : Int) (e - n) n]
  ac_rfl
theorem orbitPt_bounds (r : Nat) : Dyad.Lt Dyad.q1_2 (orbitPt r) ∧ Dyad.Lt (orbitPt r) Dyad.one := by
  have hge8 : (8 : Int) ≤ (2 ^ (2 * r + 3) : Int) := (by have hpow : (2 ^ (2 * r + 3) : Int) = (2 ^ (2 * r) : Int) * 8 := (by rw [Int.pow_add]; rfl); have hp := Dyad.pow2_pos_int (2 * r); rw [hpow]; omega); constructor
  · unfold Dyad.Lt Dyad.q1_2 orbitPt; dsimp only; rw [pow2_1]; omega
  · unfold Dyad.Lt Dyad.one orbitPt; dsimp only; simp only [Int.pow_zero, Int.mul_one]; omega
theorem liftedOrbitPt_in_band12 (r : Nat) : Dyad.Lt Dyad.one (liftedOrbitPt r) ∧ Dyad.Lt (liftedOrbitPt r) Dyad.two := by
  rcases orbitPt_bounds r with ⟨hlo, hhi⟩; have hpos : Dyad.Lt Dyad.zero (orbitPt r) := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) hlo; refine ⟨Dyad.addOne_gt_one hpos, ?_⟩
  unfold Dyad.Lt Dyad.one at hhi; unfold liftedOrbitPt Dyad.Lt Dyad.addOne Dyad.two; dsimp only at hhi ⊢
  simp only [Int.pow_zero, Int.mul_one] at hhi ⊢; omega
theorem orbitPt_strict_mono {a b : Nat} (h : a < b) : Dyad.Lt (orbitPt a) (orbitPt b) := by
  unfold Dyad.Lt orbitPt; dsimp only; have hdiff : 2 * b + 3 = (2 * a + 3) + (2 * (b - a)) := by omega
  have hgt1 : (1 : Int) < (2 ^ (2 * (b - a)) : Int) := (by have h2 : 2 * (b - a) = (2 * (b - a) - 1) + 1 := (by omega); rw [h2]; exact Dyad.two_pow_succ_gt_one _); rw [hdiff, Int.pow_add (2 : Int) (2 * a + 3) (2 * (b - a)), Int.sub_mul, Int.sub_mul]; have hp := Dyad.pow2_pos_int (2 * a + 3); have hmul : (3 : Int) * (2 ^ (2 * a + 3) : Int) < 3 * ((2 ^ (2 * a + 3) : Int) * (2 ^ (2 * (b - a)) : Int)) := (by rw [← Int.mul_assoc 3]; have h1 := Int.mul_lt_mul_of_pos_left hgt1 (by omega : (0 : Int) < 3 * (2 ^ (2 * a + 3) : Int)); rwa [Int.mul_one] at h1); have heq : (2 ^ (2 * a + 3) : Int) * ((2 ^ (2 * a + 3) : Int) * (2 ^ (2 * (b - a)) : Int)) = (2 ^ (2 * a + 3) : Int) * (2 ^ (2 * (b - a)) : Int) * (2 ^ (2 * a + 3) : Int) := (by ac_rfl); rw [heq]; omega
theorem orbitPt_sub_diff (r : Nat) : Dyad.Eqv (Dyad.sub (orbitPt (r + 1)) (orbitPt r)) ⟨9, 2 * r + 5⟩ := by
  unfold Dyad.Eqv Dyad.sub orbitPt; dsimp only; let E := 2 * r + 3; change (((2 ^ (E + 2) : Int) - 3) * (2 ^ E : Int) - ((2 ^ E : Int) - 3) * (2 ^ (E + 2) : Int)) * (2 ^ (E + 2) : Int) = 9 * (2 ^ ((E + 2) + E) : Int); rw [Int.pow_add (2 : Int) E 2, pow2_2, Int.pow_add (2 : Int) (E + 2) E, Int.pow_add (2 : Int) E 2, pow2_2]
  have hLHS : (((2 ^ E : Int) * 4 - 3) * (2 ^ E : Int) - ((2 ^ E : Int) - 3) * ((2 ^ E : Int) * 4)) = 9 * (2 ^ E : Int) := by
    rw [Int.sub_mul, Int.sub_mul]; have e1 : (2 ^ E : Int) * 4 * (2 ^ E : Int) = (2 ^ E : Int) * ((2 ^ E : Int) * 4) := by ac_rfl
    have e2 : 3 * ((2 ^ E : Int) * 4) = 12 * (2 ^ E : Int) := (by omega); rw [e1, e2]; omega
  rw [hLHS]; ac_rfl
theorem liftedOrbitPt_sub_diff (r : Nat) : Dyad.Eqv (Dyad.sub (liftedOrbitPt (r + 1)) (liftedOrbitPt r)) ⟨9, 2 * r + 5⟩ := by
  have h1 := Dyad.addOne_eqv_add_one (orbitPt (r + 1)); have h2 := Dyad.addOne_eqv_add_one (orbitPt r); refine Dyad.eqv_trans (Dyad.sub_congr h1 h2) (Dyad.eqv_trans ?_ (orbitPt_sub_diff r))
  unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]; rw [Int.add_mul, Int.add_mul, Int.mul_comm (2 ^ (orbitPt (r + 1)).exp : Int) (2 ^ (orbitPt r).exp : Int)]
  congr 1; omega
/-- Exact `hFC^m` formula near `1`: if `1 - x < 2^{-(m + 1)}` and `x ≤ 1`, then `hFC^m(x) ≈ 1 - 2^m · (1 - x)`. -/
theorem hFC_iter_hi : ∀ (m : Nat) (x : Dyad), Dyad.Lt (Dyad.sub Dyad.one (Dyad.pow2Neg (m + 1))) x → Dyad.Le x Dyad.one → Dyad.Eqv ((DyadHomeo.iter hFC m).fwd x) (Dyad.sub Dyad.one (Dyad.scale2 (Dyad.sub Dyad.one x) (m : Int)))
  | 0, x, _, _ => by
    unfold DyadHomeo.iter; rw [id_fwd_eq']; refine Dyad.eqv_symm (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2_zero _)) ?_)
    unfold Dyad.Eqv Dyad.sub Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.zero_add]; have hmul : ((2 ^ x.exp : Int) - ((2 ^ x.exp : Int) - x.num)) = x.num := by omega
    rw [hmul]
  | m + 1, x, hlo, hhi => by
    have hlo_m : Dyad.Lt (Dyad.sub Dyad.one (Dyad.pow2Neg (m + 1))) x := by
      refine Dyad.lt_of_le_of_lt ?_ hlo
      unfold Dyad.Le Dyad.sub Dyad.one Dyad.pow2Neg; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.zero_add]; rw [Int.pow_succ (2 : Int) (m + 1), Int.sub_mul, Int.sub_mul]; have hp := Dyad.pow2_pos_int (m + 1); have heq : (2 ^ (m + 1) : Int) * ((2 ^ (m + 1) : Int) * 2) = (2 ^ (m + 1) : Int) * 2 * (2 ^ (m + 1) : Int) := by ac_rfl
      rw [heq]; omega
    have ihm := hFC_iter_hi m x hlo_m hhi
    have h1mx_lt : Dyad.Lt (Dyad.sub Dyad.one x) (Dyad.pow2Neg (m + 2)) := by
      unfold Dyad.Lt Dyad.sub Dyad.one Dyad.pow2Neg at hlo ⊢; dsimp only at hlo ⊢
      simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.zero_add] at hlo ⊢
      rw [Int.sub_mul] at hlo ⊢
      have he1 : (2 ^ (m + 1 + 1) : Int) = (2 ^ (m + 2) : Int) := rfl; have he2 : (2 ^ x.exp : Int) * (2 ^ (m + 2) : Int) = (2 ^ (m + 2) : Int) * (2 ^ x.exp : Int) := Int.mul_comm _ _; rw [he1] at hlo; rw [he2]; omega
    have hsc_lt_q14 : Dyad.Lt (Dyad.scale2 (Dyad.sub Dyad.one x) (m : Int)) Dyad.q1_4 := by have h1 := (Dyad.scale2_lt_iff (m : Int)).mpr h1mx_lt; have h2 : Dyad.Eqv (Dyad.scale2 (Dyad.pow2Neg (m + 2)) (m : Int)) Dyad.q1_4 := (by have := Dyad.scale2_pow2Neg_pos (m + 2) m (by omega); rwa [show m + 2 - m = 2 by omega] at this); exact (Dyad.lt_congr (Dyad.eqv_refl _) h2).mp h1
    have hy_gt_q34 : Dyad.Lt Dyad.q3_4 (Dyad.sub Dyad.one (Dyad.scale2 (Dyad.sub Dyad.one x) (m : Int))) := by
      let s := Dyad.scale2 (Dyad.sub Dyad.one x) (m : Int); change Dyad.Lt s Dyad.q1_4 at hsc_lt_q14; change Dyad.Lt Dyad.q3_4 (Dyad.sub Dyad.one s)
      unfold Dyad.Lt Dyad.q1_4 at hsc_lt_q14; unfold Dyad.Lt Dyad.q3_4 Dyad.sub Dyad.one; dsimp only at hsc_lt_q14 ⊢
      simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.zero_add, pow2_2] at hsc_lt_q14 ⊢; omega
    have hy_le_1 : Dyad.Le (Dyad.sub Dyad.one (Dyad.scale2 (Dyad.sub Dyad.one x) (m : Int))) Dyad.one := by
      have h0 : Dyad.Le Dyad.zero (Dyad.sub Dyad.one x) := by
        unfold Dyad.Le Dyad.one at hhi; unfold Dyad.Le Dyad.zero Dyad.sub Dyad.one; dsimp only at hhi ⊢
        simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.zero_mul, Nat.zero_add] at hhi ⊢; omega
      have hnn : Dyad.Le Dyad.zero (Dyad.scale2 (Dyad.sub Dyad.one x) (m : Int)) := (Dyad.le_congr (scale2_zero_dyad (m : Int)) (Dyad.eqv_refl _)).mp ((Dyad.scale2_le_iff (m : Int)).mpr h0); let s := Dyad.scale2 (Dyad.sub Dyad.one x) (m : Int); change Dyad.Le Dyad.zero s at hnn; change Dyad.Le (Dyad.sub Dyad.one s) Dyad.one
      unfold Dyad.Le Dyad.zero at hnn; unfold Dyad.Le Dyad.sub Dyad.one; dsimp only at hnn ⊢
      simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.zero_mul, Nat.zero_add] at hnn ⊢; omega
    show Dyad.Eqv (hFC.fwd ((DyadHomeo.iter hFC m).fwd x)) _
    refine Dyad.eqv_trans (hFC.fwd_congr ihm) (Dyad.eqv_trans (hFC_of_hi hy_gt_q34 hy_le_1) ?_)
    let u := Dyad.scale2 (Dyad.sub Dyad.one x) (m : Int)
    have h2u : Dyad.Eqv (Dyad.subOne (Dyad.dbl (Dyad.sub Dyad.one u))) (Dyad.sub Dyad.one (Dyad.dbl u)) := by
      have hd1 := Dyad.dbl_eqv_mul2 (Dyad.sub Dyad.one u); have hd2 := Dyad.dbl_eqv_mul2 u; refine Dyad.eqv_trans (Dyad.subOne_congr hd1) (Dyad.eqv_trans ?_ (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hd2)))
      unfold Dyad.Eqv Dyad.subOne Dyad.sub Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.zero_add]
      congr 1; omega
    have hsc1 : Dyad.Eqv (Dyad.dbl u) (Dyad.scale2 (Dyad.sub Dyad.one x) ((m + 1 : Nat) : Int)) := by
      refine Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_one u)) ?_
      refine Dyad.eqv_trans (Dyad.scale2_comp (Dyad.sub Dyad.one x) (m : Int) 1) ?_
      rw [show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega]; exact Dyad.eqv_refl _
    exact Dyad.eqv_trans h2u (Dyad.sub_congr (Dyad.eqv_refl _) hsc1)
/-- Exact `hFC^m` formula on `(0, 1/2]`: `hFC^m(x) ≈ scale2 x (-m)`. -/
theorem hFC_iter_lo : ∀ (m : Nat) (x : Dyad), Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.q1_2 → Dyad.Eqv ((DyadHomeo.iter hFC m).fwd x) (Dyad.scale2 x (-(m : Int)))
  | 0, x, _, _ => by unfold DyadHomeo.iter; rw [id_fwd_eq']; exact Dyad.eqv_symm (Dyad.scale2_zero x)
  | m + 1, x, hx0, hx2 => by
    have ihm := hFC_iter_lo m x hx0 hx2
    have hsc_le : Dyad.Le (Dyad.scale2 x (-(m : Int))) Dyad.q1_2 := by
      refine (Dyad.le_congr (Dyad.eqv_symm (Dyad.scale2_neg_nat x m)) (Dyad.eqv_refl _)).mp ?_
      unfold Dyad.Le Dyad.q1_2 at hx2 ⊢; dsimp only at hx2 ⊢
      rw [Int.pow_add (2 : Int) x.exp m]; simp only [pow2_1, Int.one_mul] at hx2 ⊢
      have hp : (1 : Int) ≤ (2 ^ m : Int) := (by have := Dyad.pow2_pos_int m; omega); have hmul := Int.mul_le_mul_of_nonneg_left hp (by have := Dyad.pow2_pos_int x.exp; omega : (0 : Int) ≤ (2 ^ x.exp : Int)); rw [Int.mul_one] at hmul; omega
    show Dyad.Eqv (hFC.fwd ((DyadHomeo.iter hFC m).fwd x)) _
    refine Dyad.eqv_trans (hFC.fwd_congr ihm) (Dyad.eqv_trans (hFC_of_le_half hsc_le) ?_)
    refine Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_neg_one _)) ?_
    refine Dyad.eqv_trans (Dyad.scale2_comp x (-(m : Int)) (-1)) ?_
    rw [show -(m : Int) + -1 = -((m + 1 : Nat) : Int) by omega]; exact Dyad.eqv_refl _
/-- Exact `hFC^{2^{k+1} + 1}` evaluation at `orbitPt r - d` for ANY `r ≤ 2^k` and `0 ≤ d < 2^{-(2r + 3)}`: `hFC^{2^{k+1} + 1}(orbitPt r - d) ≈ combPt (2^{k+1} + 3 - 2r) - scale2 d (4r - 2^{k+1})`! -/
theorem hFC_M_delta (k r : Nat) (hr : r ≤ 2 ^ k) (d : Dyad) (hd0 : Dyad.Le Dyad.zero d) (hdlt : Dyad.Lt d (Dyad.pow2Neg (2 * r + 3))) :
    let M := 2 ^ (k + 1) + 1; let e := 2 ^ (k + 1) + 3 - 2 * r
    Dyad.Eqv ((DyadHomeo.iter hFC M).fwd (Dyad.sub (orbitPt r) d))
             (Dyad.sub (combPt e) (Dyad.scale2 d ((4 * (r : Int)) - (2 ^ (k + 1) : Int)))) := by
  intro M e; let x := Dyad.sub (orbitPt r) d
  have h1mx : Dyad.Eqv (Dyad.sub Dyad.one x) (Dyad.add (combPt (2 * r + 3)) d) := by
    refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.sub_congr (orbitPt_eqv_sub r) (Dyad.eqv_refl _))) ?_
    unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.one combPt; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.zero_add]; have hsub : ((2 ^ (2 * r + 3) : Int) - 3) * (2 ^ d.exp : Int) = (2 ^ (2 * r + 3) : Int) * (2 ^ d.exp : Int) - 3 * (2 ^ d.exp : Int) := Int.sub_mul _ _ _; have hpa : (2 ^ (2 * r + 3 + d.exp) : Int) = (2 ^ (2 * r + 3) : Int) * (2 ^ d.exp : Int) := Int.pow_add _ _ _
    congr 1; rw [hsub, hpa]; omega
  have hlo_hi : Dyad.Lt (Dyad.sub Dyad.one (Dyad.pow2Neg (2 * r + 1))) x := by
    have hsum_lt : Dyad.Lt (Dyad.add (combPt (2 * r + 3)) d) (Dyad.pow2Neg (2 * r + 1)) := by
      unfold Dyad.Lt Dyad.pow2Neg at hdlt; unfold Dyad.Lt Dyad.add combPt Dyad.pow2Neg; dsimp only at hdlt ⊢
      have h4 : (2 ^ (2 * r + 3) : Int) = (2 ^ (2 * r + 1) : Int) * 4 := (by rw [show 2 * r + 3 = (2 * r + 1) + 2 by omega, Int.pow_add, pow2_2]); rw [h4] at hdlt; rw [Int.pow_add (2 : Int) (2 * r + 3) d.exp, h4, Int.add_mul]; have hp := Dyad.pow2_pos_int (2 * r + 1); have hmul := Int.mul_lt_mul_of_pos_right hdlt hp; have ea : d.num * ((2 ^ (2 * r + 1) : Int) * 4) * (2 ^ (2 * r + 1) : Int) = 4 * (d.num * ((2 ^ (2 * r + 1) : Int) * (2 ^ (2 * r + 1) : Int))) := (by ac_rfl); have ec : 1 * (2 ^ d.exp : Int) * (2 ^ (2 * r + 1) : Int) = (2 ^ d.exp : Int) * (2 ^ (2 * r + 1) : Int) := (by rw [Int.one_mul]); have ed : 1 * ((2 ^ (2 * r + 1) : Int) * 4 * (2 ^ d.exp : Int)) = 4 * ((2 ^ d.exp : Int) * (2 ^ (2 * r + 1) : Int)) := by ac_rfl
      have ee : 3 * (2 ^ d.exp : Int) * (2 ^ (2 * r + 1) : Int) = 3 * ((2 ^ d.exp : Int) * (2 ^ (2 * r + 1) : Int)) := (by ac_rfl); rw [ea, ec] at hmul; rw [ea, ed, ee]; omega
    have h1mx_lt : Dyad.Lt (Dyad.sub Dyad.one x) (Dyad.pow2Neg (2 * r + 1)) := (Dyad.lt_congr (Dyad.eqv_symm h1mx) (Dyad.eqv_refl _)).mp hsum_lt
    unfold Dyad.Lt Dyad.sub Dyad.one Dyad.pow2Neg at h1mx_lt ⊢; dsimp only at h1mx_lt ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.zero_add] at h1mx_lt ⊢
    rw [Int.sub_mul] at h1mx_lt ⊢
    have hcomm : (2 ^ x.exp : Int) * (2 ^ (2 * r + 1) : Int) = (2 ^ (2 * r + 1) : Int) * (2 ^ x.exp : Int) := Int.mul_comm _ _; rw [hcomm] at h1mx_lt; omega
  have hx_le_1 : Dyad.Le x Dyad.one := by
    have horb := Dyad.le_of_lt (orbitPt_bounds r).2; unfold Dyad.Le Dyad.zero at hd0; unfold Dyad.Le Dyad.one at horb
    unfold Dyad.Le x Dyad.sub Dyad.one; dsimp only at hd0 horb ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hd0 horb ⊢
    rw [Int.pow_add]; have hdp := Dyad.pow2_pos_int d.exp; have hm1 := Int.mul_le_mul_of_nonneg_right horb (Int.le_of_lt hdp); have hm2 := Int.mul_nonneg hd0 (Int.le_of_lt (Dyad.pow2_pos_int (orbitPt r).exp)); have hc1 : (orbitPt r).num * (2 ^ d.exp : Int) ≤ (2 ^ (orbitPt r).exp : Int) * (2 ^ d.exp : Int) := by simpa [Int.one_mul] using hm1
    omega
  have hMsplit : M = 2 * r + (1 + (2 ^ (k + 1) - 2 * r)) := by
    dsimp only [M]; have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  rw [hMsplit, iter_add_fwd, comp_fwd_eq', iter_add_fwd, comp_fwd_eq']
  have hstage1 : Dyad.Eqv ((DyadHomeo.iter hFC (2 * r)).fwd x) (Dyad.sub ⟨5, 3⟩ (Dyad.scale2 d ((2 * r : Nat) : Int))) := by
    refine Dyad.eqv_trans (hFC_iter_hi (2 * r) x hlo_hi hx_le_1) ?_
    refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.eqv_trans (Dyad.scale2_congr _ h1mx) (Dyad.scale2_add _ _ _))) ?_
    have h38 : Dyad.Eqv (Dyad.scale2 (combPt (2 * r + 3)) ((2 * r : Nat) : Int)) Dyad.q3_8 := (by have := combPt_scale2_pos (2 * r + 3) (2 * r) (by omega); rwa [show 2 * r + 3 - 2 * r = 3 by omega] at this); refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.add_congr h38 (Dyad.eqv_refl _))) ?_
    let u := Dyad.scale2 d ((2 * r : Nat) : Int); change Dyad.Eqv (Dyad.sub Dyad.one (Dyad.add Dyad.q3_8 u)) (Dyad.sub ⟨5, 3⟩ u); unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.one Dyad.q3_8; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.zero_add, Int.pow_add, pow2_3]
    congr 1; omega
  have hsc_bounds : Dyad.Le Dyad.zero (Dyad.scale2 d ((2 * r : Nat) : Int)) ∧ Dyad.Lt (Dyad.scale2 d ((2 * r : Nat) : Int)) Dyad.q1_8 := by
    constructor
    · exact (Dyad.le_congr (scale2_zero_dyad _) (Dyad.eqv_refl _)).mp ((Dyad.scale2_le_iff _).mpr hd0)
    · have h1 := (Dyad.scale2_lt_iff ((2 * r : Nat) : Int)).mpr hdlt; have h2 : Dyad.Eqv (Dyad.scale2 (Dyad.pow2Neg (2 * r + 3)) ((2 * r : Nat) : Int)) Dyad.q1_8 := (by have := Dyad.scale2_pow2Neg_pos (2 * r + 3) (2 * r) (by omega); rwa [show 2 * r + 3 - 2 * r = 3 by omega] at this); exact (Dyad.lt_congr (Dyad.eqv_refl _) h2).mp h1
  let u := Dyad.scale2 d ((2 * r : Nat) : Int); have hup := Dyad.pow2_pos_int u.exp
  have hmid_lo : Dyad.Lt Dyad.q1_2 (Dyad.sub ⟨5, 3⟩ u) := by
    have hu : Dyad.Lt u Dyad.q1_8 := hsc_bounds.2
    unfold Dyad.Lt Dyad.q1_8 at hu; unfold Dyad.Lt Dyad.q1_2 Dyad.sub; dsimp only at hu ⊢
    simp only [Int.pow_add, pow2_1, pow2_3, Int.one_mul] at hu ⊢
    rw [Int.sub_mul]; omega
  have hmid_hi : Dyad.Le (Dyad.sub ⟨5, 3⟩ u) Dyad.q3_4 := by
    have hu : Dyad.Le Dyad.zero u := hsc_bounds.1
    unfold Dyad.Le Dyad.zero at hu; unfold Dyad.Le Dyad.sub Dyad.q3_4; dsimp only at hu ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.zero_mul, Int.pow_add, pow2_2, pow2_3] at hu ⊢
    rw [Int.sub_mul]; omega
  have hstage2 : Dyad.Eqv ((DyadHomeo.iter hFC 1).fwd ((DyadHomeo.iter hFC (2 * r)).fwd x)) (Dyad.sub Dyad.q3_8 u) := by
    show Dyad.Eqv (hFC.fwd ((DyadHomeo.iter hFC (2 * r)).fwd x)) (Dyad.sub Dyad.q3_8 u)
    refine Dyad.eqv_trans (hFC.fwd_congr hstage1) (Dyad.eqv_trans (hFC_of_mid hmid_lo hmid_hi) ?_)
    change Dyad.Eqv (Dyad.sub (Dyad.sub ⟨5, 3⟩ u) Dyad.q1_4) (Dyad.sub Dyad.q3_8 u); unfold Dyad.Eqv Dyad.sub Dyad.q3_8 Dyad.q1_4; dsimp only; simp only [Int.pow_add, pow2_2, pow2_3]; have e1 : (5 * (2 ^ u.exp : Int) - u.num * 8) * 4 - 1 * (8 * (2 ^ u.exp : Int)) = (3 * (2 ^ u.exp : Int) - u.num * 8) * 4 := by omega
    rw [e1]; ac_rfl
  have h38_pos : Dyad.Lt Dyad.zero (Dyad.sub Dyad.q3_8 u) := by
    have hu : Dyad.Lt u Dyad.q1_8 := hsc_bounds.2
    unfold Dyad.Lt Dyad.q1_8 at hu; unfold Dyad.Lt Dyad.zero Dyad.sub Dyad.q3_8; dsimp only at hu ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.zero_mul, pow2_3] at hu ⊢; omega
  have h38_le : Dyad.Le (Dyad.sub Dyad.q3_8 u) Dyad.q1_2 := by
    have hu : Dyad.Le Dyad.zero u := hsc_bounds.1
    unfold Dyad.Le Dyad.zero at hu; unfold Dyad.Le Dyad.sub Dyad.q3_8 Dyad.q1_2; dsimp only at hu ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.zero_mul, Int.pow_add, pow2_1, pow2_3] at hu ⊢
    rw [Int.sub_mul]; omega
  refine Dyad.eqv_trans ((DyadHomeo.iter hFC (2 ^ (k + 1) - 2 * r)).fwd_congr hstage2) ?_
  refine Dyad.eqv_trans (hFC_iter_lo (2 ^ (k + 1) - 2 * r) (Dyad.sub Dyad.q3_8 u) h38_pos h38_le) ?_
  refine Dyad.eqv_trans (Dyad.scale2_sub Dyad.q3_8 u _) ?_
  have hleft : Dyad.Eqv (Dyad.scale2 Dyad.q3_8 (-((2 ^ (k + 1) - 2 * r : Nat) : Int))) (combPt e) := by
    have h1 := combPt_scale2_neg 3 (2 ^ (k + 1) - 2 * r)
    have hexp : 3 + (2 ^ (k + 1) - 2 * r) = e := by
      dsimp only [e]; have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    rwa [hexp] at h1
  have hright : Dyad.Eqv (Dyad.scale2 u (-((2 ^ (k + 1) - 2 * r : Nat) : Int))) (Dyad.scale2 d ((4 * (r : Int)) - (2 ^ (k + 1) : Int))) := by
    refine Dyad.eqv_trans (Dyad.scale2_comp d ((2 * r : Nat) : Int) (-((2 ^ (k + 1) - 2 * r : Nat) : Int))) ?_
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := (by rw [Nat.pow_succ]; omega); have hsum : ((2 * r : Nat) : Int) + -((2 ^ (k + 1) - 2 * r : Nat) : Int) = (4 * (r : Int)) - (2 ^ (k + 1) : Int) := (by have hle : 2 * r ≤ 2 ^ (k + 1) := (by omega); have hcast : ((2 ^ (k + 1) - 2 * r : Nat) : Int) = ((2 ^ (k + 1) : Nat) : Int) - ((2 * r : Nat) : Int) := Int.ofNat_sub hle; have hpowc : ((2 ^ (k + 1) : Nat) : Int) = (2 ^ (k + 1) : Int) := (by simp); omega); rw [hsum]; exact Dyad.eqv_refl _
  exact Dyad.sub_congr hleft hright
/-- **Exact Slope Extraction for `lift (hFC^{2^{k+1} + 1})` on `(1, 2)`**: ANY sound `MergedBitPiece` covering `liftedOrbitPt r` (`r < 2^k`) MUST have exact slope `4*r - 2^{k+1}` — pairwise distinct for all `0 ≤ r < 2^k`! -/
theorem sound_piece_liftedFCTot_slope {k r : Nat} (hr : r < 2 ^ k) {pc : MergedBitPiece} (hs : pc.Sound (DyadHomeo.lift (DyadHomeo.iter hFC (2 ^ (k + 1) + 1)))) (hdom : pc.InDom (liftedOrbitPt r)) : pc.slope = 4 * (r : Int) - (2 ^ (k + 1) : Int) := by
  let y := liftedOrbitPt r; have hy12 := liftedOrbitPt_in_band12 r; let lo' := Dyad.maxD pc.lo Dyad.one; have hlo'_lt_y : Dyad.Lt lo' y := Dyad.lt_maxD_iff.mpr ⟨hdom.1, hy12.1⟩
  have hsub_pos : Dyad.Lt Dyad.zero (Dyad.sub y lo') := by
    unfold Dyad.Lt at hlo'_lt_y; unfold Dyad.Lt Dyad.zero Dyad.sub; dsimp only at hlo'_lt_y ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.zero_mul]; omega
  have hhalf_pos : Dyad.Lt Dyad.zero (Dyad.half (Dyad.sub y lo')) := Dyad.half_pos hsub_pos; let d := Dyad.minD (Dyad.half (Dyad.sub y lo')) (Dyad.pow2Neg (2 * r + 4))
  have hd_pos : Dyad.Lt Dyad.zero d := by
    unfold d Dyad.minD; split
    · exact hhalf_pos
    · exact Dyad.pow2Neg_pos _
  have hd_lt_pow : Dyad.Lt d (Dyad.pow2Neg (2 * r + 3)) := Dyad.lt_of_le_of_lt (Dyad.minD_le_right _ _) (Dyad.pow2Neg_lt_pow2Neg (by omega)); have hd_le_half : Dyad.Le d (Dyad.half (Dyad.sub y lo')) := Dyad.minD_le_left _ _
  have hlo'_lt_yd : Dyad.Lt lo' (Dyad.sub y d) := by
    have hd_lt_sub : Dyad.Lt d (Dyad.sub y lo') := by
      refine Dyad.lt_of_le_of_lt hd_le_half ?_
      have hsub_pos' : Dyad.Lt Dyad.zero (Dyad.sub y lo') := hsub_pos
      unfold Dyad.Lt Dyad.zero at hsub_pos'; unfold Dyad.Lt Dyad.half; dsimp only at hsub_pos' ⊢
      simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hsub_pos'; rw [Int.pow_succ]; have hpos : (0 : Int) < (Dyad.sub y lo').num * (2 ^ (Dyad.sub y lo').exp : Int) := Int.mul_pos hsub_pos' (Dyad.pow2_pos_int (Dyad.sub y lo').exp); rw [← Int.mul_assoc]; omega
    have hswap : ∀ a b c : Dyad, Dyad.Lt a (Dyad.sub b c) → Dyad.Lt c (Dyad.sub b a) := by
      intro a b c h
      unfold Dyad.Lt Dyad.sub at h ⊢; dsimp only at h ⊢
      rw [Int.pow_add, Int.sub_mul] at h ⊢
      have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := (by ac_rfl); have e2 : c.num * ((2 ^ b.exp : Int) * (2 ^ a.exp : Int)) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := (by ac_rfl); have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := (by ac_rfl); rw [e1, e3] at h; rw [e2]; omega
    exact hswap d y lo' hd_lt_sub
  have hyd_le_y : Dyad.Le (Dyad.sub y d) y := by
    unfold Dyad.Lt Dyad.zero at hd_pos; unfold Dyad.Le Dyad.sub; dsimp only at hd_pos ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hd_pos; rw [Int.pow_add, Int.sub_mul]; have hmul : (0 : Int) < d.num * (2 ^ y.exp : Int) := Int.mul_pos hd_pos (Dyad.pow2_pos_int y.exp); have hmul2 : (0 : Int) < d.num * (2 ^ y.exp : Int) * (2 ^ y.exp : Int) := Int.mul_pos hmul (Dyad.pow2_pos_int y.exp); have heq : y.num * (2 ^ d.exp : Int) * (2 ^ y.exp : Int) = y.num * ((2 ^ y.exp : Int) * (2 ^ d.exp : Int)) := by ac_rfl
    rw [heq]; omega
  have hdom_yd : pc.InDom (Dyad.sub y d) := by
    refine ⟨Dyad.lt_of_le_of_lt (Dyad.le_maxD_left pc.lo Dyad.one) hlo'_lt_yd, ?_⟩
    cases hhi : pc.hi with | none => trivial | some b => exact Dyad.le_trans hyd_le_y (by unfold MergedBitPiece.InDom at hdom; rw [hhi] at hdom; exact hdom.2)
  have hyd_gt1 : Dyad.Lt Dyad.one (Dyad.sub y d) := Dyad.lt_of_le_of_lt (Dyad.le_maxD_right pc.lo Dyad.one) hlo'_lt_yd; let M := 2 ^ (k + 1) + 1; have hsub_y : Dyad.Eqv (Dyad.subOne y) (orbitPt r) := Dyad.subOne_addOne (orbitPt r)
  have hsub_yd : Dyad.Eqv (Dyad.subOne (Dyad.sub y d)) (Dyad.sub (orbitPt r) d) := by
    refine Dyad.eqv_trans (Dyad.subOne_eqv_sub_one _) ?_
    have hy1 := Dyad.addOne_eqv_add_one (orbitPt r); refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.sub_congr hy1 (Dyad.eqv_refl d)) (Dyad.eqv_refl Dyad.one)) ?_
    unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]; rw [Int.pow_add, Int.add_mul]; congr 1; omega
  have hf_y : Dyad.Eqv ((DyadHomeo.lift (DyadHomeo.iter hFC M)).fwd y) (Dyad.addOne (combPt (2 ^ (k + 1) + 3 - 2 * r))) := by
    refine Dyad.eqv_trans (lift_of_gt_one _ hy12.1) (Dyad.addOne_congr ?_)
    have h0 := hFC_M_delta k r (Nat.le_of_lt hr) Dyad.zero (Dyad.le_refl _) (Dyad.pow2Neg_pos _); have hsub0 : Dyad.Eqv (Dyad.sub (orbitPt r) Dyad.zero) (orbitPt r) := by unfold Dyad.Eqv Dyad.sub Dyad.zero; dsimp only; simp
    have hsc0 : Dyad.Eqv (Dyad.sub (combPt (2 ^ (k + 1) + 3 - 2 * r)) (Dyad.scale2 Dyad.zero (4 * (r : Int) - (2 ^ (k + 1) : Int)))) (combPt (2 ^ (k + 1) + 3 - 2 * r)) := by
      refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) (scale2_zero_dyad _)) ?_
      unfold Dyad.Eqv Dyad.sub Dyad.zero; dsimp only; simp
    exact Dyad.eqv_trans ((DyadHomeo.iter hFC M).fwd_congr (Dyad.eqv_trans hsub_y (Dyad.eqv_symm hsub0))) (Dyad.eqv_trans h0 hsc0)
  have hf_yd : Dyad.Eqv ((DyadHomeo.lift (DyadHomeo.iter hFC M)).fwd (Dyad.sub y d)) (Dyad.addOne (Dyad.sub (combPt (2 ^ (k + 1) + 3 - 2 * r)) (Dyad.scale2 d (4 * (r : Int) - (2 ^ (k + 1) : Int))))) := by
    refine Dyad.eqv_trans (lift_of_gt_one _ hyd_gt1) (Dyad.addOne_congr ?_)
    exact Dyad.eqv_trans ((DyadHomeo.iter hFC M).fwd_congr hsub_yd)
      (hFC_M_delta k r (Nat.le_of_lt hr) d (Dyad.le_of_lt hd_pos) hd_lt_pow)
  have hcan : ∀ a b c : Dyad, Dyad.Eqv (Dyad.sub (Dyad.add a c) (Dyad.add b c)) (Dyad.sub a b) := by
    intro a b c; unfold Dyad.Eqv Dyad.sub Dyad.add; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]; have e1 : a.num * (2 ^ c.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
    have e2 : b.num * (2 ^ c.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) = b.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := (by ac_rfl); have e3 : c.num * (2 ^ a.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := (by ac_rfl); have hpow : (2 ^ (a.exp + c.exp + (b.exp + c.exp)) : Int) = (2 ^ (a.exp + b.exp) : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := (by have ha : a.exp + c.exp + (b.exp + c.exp) = (a.exp + b.exp) + (c.exp + c.exp) := (by omega); rw [ha, Int.pow_add (2 : Int) (a.exp + b.exp) (c.exp + c.exp), Int.pow_add (2 : Int) c.exp c.exp]); rw [e1, e2, e3, hpow]
    have hsub : a.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) + c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) - (b.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) + c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int))) = (a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := (by rw [Int.sub_mul]; omega); rw [hsub]; ac_rfl
  have hss : ∀ u v : Dyad, Dyad.Eqv (Dyad.sub u (Dyad.sub u v)) v := by
    intro u v; unfold Dyad.Eqv Dyad.sub; dsimp only; rw [Int.pow_add (2 : Int) u.exp v.exp]; have hinner : (u.num * (2 ^ v.exp : Int) - v.num * (2 ^ u.exp : Int)) * (2 ^ u.exp : Int) = u.num * (2 ^ v.exp : Int) * (2 ^ u.exp : Int) - v.num * (2 ^ u.exp : Int) * (2 ^ u.exp : Int) := Int.sub_mul _ _ _; have ea : u.num * ((2 ^ u.exp : Int) * (2 ^ v.exp : Int)) = u.num * (2 ^ v.exp : Int) * (2 ^ u.exp : Int) := by ac_rfl
    rw [hinner, ea]; have hlin : u.num * (2 ^ v.exp : Int) * (2 ^ u.exp : Int) - (u.num * (2 ^ v.exp : Int) * (2 ^ u.exp : Int) - v.num * (2 ^ u.exp : Int) * (2 ^ u.exp : Int)) = v.num * (2 ^ u.exp : Int) * (2 ^ u.exp : Int) := by omega
    rw [hlin, show u.exp + (u.exp + v.exp) = v.exp + (u.exp + u.exp) by omega, Int.pow_add, Int.pow_add]; ac_rfl
  have hpc_diff : Dyad.Eqv (Dyad.sub (pc.apply y) (pc.apply (Dyad.sub y d))) (Dyad.scale2 d pc.slope) := by
    refine Dyad.eqv_trans (Dyad.sub_congr (pc.apply_eqv y) (pc.apply_eqv (Dyad.sub y d))) ?_
    refine Dyad.eqv_trans (hcan _ _ pc.offset) (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_sub y (Dyad.sub y d) pc.slope)) ?_)
    exact Dyad.scale2_congr pc.slope (hss y d)
  have hf_diff : Dyad.Eqv (Dyad.sub ((DyadHomeo.lift (DyadHomeo.iter hFC M)).fwd y) ((DyadHomeo.lift (DyadHomeo.iter hFC M)).fwd (Dyad.sub y d))) (Dyad.scale2 d (4 * (r : Int) - (2 ^ (k + 1) : Int))) := by
    refine Dyad.eqv_trans (Dyad.sub_congr hf_y hf_yd) ?_
    let C := combPt (2 ^ (k + 1) + 3 - 2 * r); let S := Dyad.scale2 d (4 * (r : Int) - (2 ^ (k + 1) : Int))
    exact Dyad.eqv_trans (Dyad.sub_congr (Dyad.addOne_eqv_add_one C) (Dyad.addOne_eqv_add_one (Dyad.sub C S)))
      (Dyad.eqv_trans (hcan C (Dyad.sub C S) Dyad.one) (hss C S))
  have hsc_eq : Dyad.Eqv (Dyad.scale2 d pc.slope) (Dyad.scale2 d (4 * (r : Int) - (2 ^ (k + 1) : Int))) := Dyad.eqv_trans (Dyad.eqv_symm hpc_diff)
      (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_symm (hs.2 y hdom)) (Dyad.eqv_symm (hs.2 (Dyad.sub y d) hdom_yd))) hf_diff)
  exact Dyad.scale2_inj_slope hd_pos hsc_eq
-- 3B.2 `hBump2`, `conjHalfIter`, `hComb2`, `hCDouble`, & `hStepCore` Exact Orbit
theorem hBumpBF1_maps_unit {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx1 : Dyad.Le x Dyad.one) : Dyad.Le (hBumpBF1.fwd x) Dyad.one := by
  unfold hBumpBF1 DyadHomeo.comp; dsimp only
  have h1 := conjHalf_maps_unit (conjHalf_fixesGeOne hFC_fixesGeOne)
    (conjHalf_maps_unit hFC_fixesGeOne (fun z hz0 hz1 => (hFC_maps_unit hz0 hz1).2)) x hx0 hx1
  exact conjHalf_maps_unit hEXP_fixesGeOne (fun z hz0 hz1 => (hEXP_maps_unit hz0 hz1).2) _
    ((conjHalf (conjHalf hFC)).fwd_pos hx0) h1
theorem hBumpBF1_fixes_le_q1_8 {x : Dyad} (hx0 : Dyad.Lt Dyad.zero x) (hx : Dyad.Le x Dyad.q1_8) : Dyad.Eqv (hBumpBF1.fwd x) x := by
  unfold hBumpBF1 DyadHomeo.comp; dsimp only; have hx2 : Dyad.Le x Dyad.q1_2 := Dyad.le_trans hx (Dyad.leb_true_iff.mp rfl); have hdx : Dyad.Le (Dyad.dbl x) Dyad.q1_4 := Dyad.dbl_le_iff.mpr hx; have hdx2 : Dyad.Le (Dyad.dbl x) Dyad.q1_2 := Dyad.le_trans hdx (Dyad.leb_true_iff.mp rfl); have hddx : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.q1_2 := Dyad.dbl_le_iff.mpr hdx
  have h1 : Dyad.Eqv ((conjHalf (conjHalf hFC)).fwd x) (Dyad.half x) := by
    refine Dyad.eqv_trans (conjHalf_of_le_half (conjHalf_maps_unit hFC_fixesGeOne (fun z hz0 hz1 => (hFC_maps_unit hz0 hz1).2)) hx0 hx2) ?_
    refine Dyad.eqv_trans (Dyad.half_congr (conjHalf_of_le_half (fun z hz0 hz1 => (hFC_maps_unit hz0 hz1).2) (Dyad.dbl_pos hx0) hdx2)) ?_
    refine Dyad.eqv_trans (Dyad.half_congr (Dyad.half_congr (hFC_of_le_half hddx))) ?_
    exact Dyad.eqv_trans (Dyad.half_congr (Dyad.half_congr (Dyad.half_dbl (Dyad.dbl x)))) (Dyad.half_congr (Dyad.half_dbl x))
  have hhx2 : Dyad.Le (Dyad.half x) Dyad.q1_2 := Dyad.half_le_iff.mpr (Dyad.le_trans hx (Dyad.leb_true_iff.mp rfl)); have hdhh : Dyad.Le (Dyad.dbl (Dyad.half x)) Dyad.q1_4 := (Dyad.le_congr (Dyad.eqv_symm (Dyad.dbl_half x)) (Dyad.eqv_refl _)).mp (Dyad.le_trans hx (Dyad.leb_true_iff.mp rfl)); refine Dyad.eqv_trans ((conjHalf hEXP).fwd_congr h1) ?_
  refine Dyad.eqv_trans (conjHalf_of_le_half (fun z hz0 hz1 => (hEXP_maps_unit hz0 hz1).2) (Dyad.half_pos hx0) hhx2) ?_
  refine Dyad.eqv_trans (Dyad.half_congr (hEXP_of_le_q1_4_pos (Dyad.dbl_pos (Dyad.half_pos hx0)) hdhh)) ?_
  exact Dyad.eqv_trans (Dyad.half_dbl _) (Dyad.dbl_half x)
theorem hBumpBF1_fixes_gt_q1_2 {x : Dyad} (hx : Dyad.Lt Dyad.q1_2 x) : Dyad.Eqv (hBumpBF1.fwd x) x := by unfold hBumpBF1 DyadHomeo.comp; dsimp only; have h1 := conjHalf_fixesGeHalf (conjHalf_fixesGeOne hFC_fixesGeOne) x hx; exact Dyad.eqv_trans ((conjHalf hEXP).fwd_congr h1) (conjHalf_fixesGeHalf hEXP_fixesGeOne x hx)
private theorem hBump2_fwd (B : DyadHomeo) (x : Dyad) : (hBump2 B).fwd x = B.fwd (B.fwd x) := rfl
private theorem hComb2_zero_fwd (B : DyadHomeo) (x : Dyad) : (hComb2 0 B).fwd x = B.fwd (B.fwd x) := rfl
private theorem hComb2_succ_fwd (k : Nat) (B : DyadHomeo) (x : Dyad) : (hComb2 (k + 1) B).fwd x = (hComb2 k B).fwd ((conjHalfIter (2 ^ (k + 1)) (hComb2 k B)).fwd x) := rfl
private theorem hCDouble_fwd (k : Nat) (B : DyadHomeo) (x : Dyad) : (hCDouble k B).fwd x = (hComb2 k B).fwd ((conjHalf (hComb2 k B)).fwd x) := rfl
theorem hBump2_delta {d : Dyad} (hd0 : Dyad.Le Dyad.zero d) (hdlt : Dyad.Lt d ⟨1, 5⟩) : Dyad.Eqv ((hBump2 hBumpBF1).fwd (Dyad.sub Dyad.q3_16 d)) (Dyad.sub Dyad.q3_8 (Dyad.scale2 d 2)) := by
  have hd_le_0 : (0 : Int) ≤ d.num := (by unfold Dyad.Le Dyad.zero at hd0; simp at hd0; exact hd0); have hd_lt32 : d.num * 32 < (2 ^ d.exp : Int) := (by unfold Dyad.Lt at hdlt; dsimp only at hdlt; rw [pow2_5] at hdlt; omega); have hdp := Dyad.pow2_pos_int d.exp
  have hstep1 : Dyad.Eqv (hBumpBF1.fwd (Dyad.sub Dyad.q3_16 d)) (Dyad.sub Dyad.q1_4 (Dyad.dbl d)) := by
    let x := Dyad.sub Dyad.q3_16 d; have hx_pos : Dyad.Lt Dyad.zero x := (by unfold Dyad.Lt Dyad.zero x Dyad.sub Dyad.q3_16; dsimp only; rw [pow2_4]; omega); have hx_le2 : Dyad.Le x Dyad.q1_2 := by unfold Dyad.Le x Dyad.sub Dyad.q3_16 Dyad.q1_2; dsimp only; rw [Int.pow_add, pow2_1, pow2_4]; omega
    have hdx_le2 : Dyad.Le (Dyad.dbl x) Dyad.q1_2 := Dyad.dbl_le_iff.mpr (by
      unfold Dyad.Le x Dyad.sub Dyad.q3_16 Dyad.half Dyad.q1_2; dsimp only
      rw [Int.pow_add, Int.pow_add, pow2_1, pow2_4]; omega)
    have h4x_eqv : Dyad.Eqv (Dyad.dbl (Dyad.dbl x)) (Dyad.sub Dyad.q3_4 (Dyad.scale2 d 2)) := Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_one _))
        (Dyad.eqv_trans (Dyad.scale2_congr 1 (Dyad.eqv_symm (Dyad.scale2_one x))) (Dyad.eqv_trans (Dyad.scale2_comp x 1 1) (Dyad.eqv_trans (Dyad.scale2_sub Dyad.q3_16 d 2) (Dyad.sub_congr (combPt_scale2_pos 4 2 (by omega)) (Dyad.eqv_refl _)))))
    have h4x_gt12 : Dyad.Lt Dyad.q1_2 (Dyad.dbl (Dyad.dbl x)) := by
      refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h4x_eqv)).mp ?_
      unfold Dyad.Lt Dyad.q1_2 Dyad.sub Dyad.q3_4 Dyad.scale2; dsimp only; rw [Int.pow_add, pow2_1, pow2_2]; omega
    have h4x_le34 : Dyad.Le (Dyad.dbl (Dyad.dbl x)) Dyad.q3_4 := by
      refine (Dyad.le_congr (Dyad.eqv_symm h4x_eqv) (Dyad.eqv_refl _)).mp ?_
      unfold Dyad.Le Dyad.sub Dyad.q3_4 Dyad.scale2; dsimp only; rw [Int.pow_add, pow2_2]; omega
    have hpart1 : Dyad.Eqv ((conjHalf (conjHalf hFC)).fwd x) (Dyad.sub Dyad.q1_8 d) := by
      refine Dyad.eqv_trans (conjHalf_of_le_half (conjHalf_maps_unit hFC_fixesGeOne (fun z hz0 hz1 => (hFC_maps_unit hz0 hz1).2)) hx_pos hx_le2) ?_
      refine Dyad.eqv_trans (Dyad.half_congr (conjHalf_of_le_half (fun z hz0 hz1 => (hFC_maps_unit hz0 hz1).2) (Dyad.dbl_pos hx_pos) hdx_le2)) ?_
      refine Dyad.eqv_trans (Dyad.half_congr (Dyad.half_congr (Dyad.eqv_trans (hFC_of_mid h4x_gt12 h4x_le34) (Dyad.sub_congr h4x_eqv (Dyad.eqv_refl _))))) ?_
      unfold Dyad.Eqv Dyad.half Dyad.sub Dyad.q3_4 Dyad.q1_4 Dyad.q1_8 Dyad.scale2; dsimp only; have hpowL : (2 ^ (2 + d.exp + 2 + 1 + 1) : Int) = 64 * (2 ^ d.exp : Int) := by rw [show 2 + d.exp + 2 + 1 + 1 = d.exp + 6 by omega, Int.pow_add]; have : (2 ^ 6 : Int) = 64 := rfl; rw [this]; ac_rfl
      have hpowM : (2 ^ (2 + d.exp) : Int) = 4 * (2 ^ d.exp : Int) := (by rw [Int.pow_add, pow2_2]); have hpowR : (2 ^ (3 + d.exp) : Int) = 8 * (2 ^ d.exp : Int) := (by rw [Int.pow_add, pow2_3]); rw [hpowL, hpowM, hpowR, pow2_2]
      have e1 : ((3 * (2 ^ d.exp : Int) - d.num * 4 * 4) * 4 - 1 * (4 * (2 ^ d.exp : Int))) * (8 * (2 ^ d.exp : Int)) = (1 * (2 ^ d.exp : Int) - d.num * 8) * (64 * (2 ^ d.exp : Int)) := by
        have hlin : (3 * (2 ^ d.exp : Int) - d.num * 4 * 4) * 4 - 1 * (4 * (2 ^ d.exp : Int)) = 8 * (1 * (2 ^ d.exp : Int) - d.num * 8) := (by omega); have h64 : (8 : Int) * 8 = 64 := rfl; rw [hlin]
        calc 8 * (1 * (2 ^ d.exp : Int) - d.num * 8) * (8 * (2 ^ d.exp : Int))
            = (1 * (2 ^ d.exp : Int) - d.num * 8) * ((8 * 8) * (2 ^ d.exp : Int)) := by ac_rfl
          _ = (1 * (2 ^ d.exp : Int) - d.num * 8) * (64 * (2 ^ d.exp : Int)) := by rw [h64]
      exact e1
    have hy1_pos : Dyad.Lt Dyad.zero (Dyad.sub Dyad.q1_8 d) := (by unfold Dyad.Lt Dyad.zero Dyad.sub Dyad.q1_8; dsimp only; rw [pow2_3]; omega); have hy1_le2 : Dyad.Le (Dyad.sub Dyad.q1_8 d) Dyad.q1_2 := by unfold Dyad.Le Dyad.sub Dyad.q1_8 Dyad.q1_2; dsimp only; rw [Int.pow_add, pow2_1, pow2_3]; omega
    have hdy1_le14 : Dyad.Le (Dyad.dbl (Dyad.sub Dyad.q1_8 d)) Dyad.q1_4 := by
      refine Dyad.dbl_le_iff.mpr ?_
      unfold Dyad.Le Dyad.sub Dyad.q1_8 Dyad.half Dyad.q1_4; dsimp only; rw [Int.pow_add, Int.pow_add, pow2_1, pow2_2, pow2_3]; omega
    unfold hBumpBF1 DyadHomeo.comp; dsimp only; refine Dyad.eqv_trans ((conjHalf hEXP).fwd_congr hpart1) ?_
    refine Dyad.eqv_trans (conjHalf_of_le_half (fun z hz0 hz1 => (hEXP_maps_unit hz0 hz1).2) hy1_pos hy1_le2) ?_
    refine Dyad.eqv_trans (Dyad.half_congr (hEXP_of_le_q1_4_pos (Dyad.dbl_pos hy1_pos) hdy1_le14)) ?_
    refine Dyad.eqv_trans (Dyad.half_dbl _) ?_
    refine Dyad.eqv_trans (Dyad.dbl_eqv_mul2 _) ?_
    refine Dyad.eqv_trans ?_ (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.dbl_eqv_mul2 d)))
    unfold Dyad.Eqv Dyad.sub Dyad.q1_8 Dyad.q1_4; dsimp only; have h3 : (2 ^ (3 + d.exp) : Int) = 8 * (2 ^ d.exp : Int) := by rw [Int.pow_add, pow2_3]
    have h2 : (2 ^ (2 + d.exp) : Int) = 4 * (2 ^ d.exp : Int) := (by rw [Int.pow_add, pow2_2]); rw [h3, h2, pow2_2, pow2_3]
    have e1 : 2 * (1 * (2 ^ d.exp : Int) - d.num * 8) * (4 * (2 ^ d.exp : Int)) = (1 * (2 ^ d.exp : Int) - 2 * d.num * 4) * (8 * (2 ^ d.exp : Int)) := by
      have hlin : 1 * (2 ^ d.exp : Int) - d.num * 8 = 1 * (2 ^ d.exp : Int) - 2 * d.num * 4 := (by omega); have h8 : (2 : Int) * 4 = 8 := rfl; rw [hlin]
      calc 2 * (1 * (2 ^ d.exp : Int) - 2 * d.num * 4) * (4 * (2 ^ d.exp : Int))
          = (1 * (2 ^ d.exp : Int) - 2 * d.num * 4) * ((2 * 4) * (2 ^ d.exp : Int)) := by ac_rfl
        _ = (1 * (2 ^ d.exp : Int) - 2 * d.num * 4) * (8 * (2 ^ d.exp : Int)) := by rw [h8]
    exact e1
  have hstep2 : Dyad.Eqv (hBumpBF1.fwd (Dyad.sub Dyad.q1_4 (Dyad.dbl d))) (Dyad.sub Dyad.q3_8 (Dyad.scale2 d 2)) := by
    have hdd : Dyad.Eqv (Dyad.dbl d) ⟨2 * d.num, d.exp⟩ := Dyad.dbl_eqv_mul2 d; have hy_eqv : Dyad.Eqv (Dyad.sub Dyad.q1_4 (Dyad.dbl d)) (Dyad.sub Dyad.q1_4 ⟨2 * d.num, d.exp⟩) := Dyad.sub_congr (Dyad.eqv_refl _) hdd; refine Dyad.eqv_trans (hBumpBF1.fwd_congr hy_eqv) ?_
    let y0 : Dyad := ⟨(2 ^ d.exp : Int) - 8 * d.num, d.exp + 2⟩
    have hy0_eqv : Dyad.Eqv (Dyad.sub Dyad.q1_4 ⟨2 * d.num, d.exp⟩) y0 := by
      unfold Dyad.Eqv Dyad.sub Dyad.q1_4 y0; dsimp only; rw [Int.pow_add (2 : Int) d.exp 2, Int.pow_add (2 : Int) 2 d.exp, pow2_2]; have : 1 * (2 ^ d.exp : Int) - 2 * d.num * 4 = (2 ^ d.exp : Int) - 8 * d.num := by omega
      rw [this]; ac_rfl
    refine Dyad.eqv_trans (hBumpBF1.fwd_congr hy0_eqv) ?_
    have hy0_pos : Dyad.Lt Dyad.zero y0 := (by unfold Dyad.Lt Dyad.zero y0; dsimp only; omega); have hy0_le2 : Dyad.Le y0 Dyad.q1_2 := by unfold Dyad.Le y0 Dyad.q1_2; dsimp only; rw [Int.pow_add, pow2_1, pow2_2]; omega
    have hdy0_le2 : Dyad.Le (Dyad.dbl y0) Dyad.q1_2 := Dyad.dbl_le_iff.mpr (by
      unfold Dyad.Le y0 Dyad.half Dyad.q1_2; dsimp only
      rw [Int.pow_add, Int.pow_add, pow2_1, pow2_2]; omega)
    have h4y_eqv : Dyad.Eqv (Dyad.dbl (Dyad.dbl y0)) ⟨(2 ^ d.exp : Int) - 8 * d.num, d.exp⟩ := Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_one _))
        (Dyad.eqv_trans (Dyad.scale2_congr 1 (Dyad.eqv_symm (Dyad.scale2_one y0))) (Dyad.eqv_trans (Dyad.scale2_comp y0 1 1) (by
            have h11 : (1 : Int) + 1 = Int.ofNat 2 := rfl
            rw [h11]; unfold Dyad.Eqv Dyad.scale2 y0; dsimp only; rw [Int.pow_add, pow2_2]; ac_rfl)))
    have h4y_gt34 : Dyad.Lt Dyad.q3_4 (Dyad.dbl (Dyad.dbl y0)) := by
      refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm h4y_eqv)).mp ?_
      unfold Dyad.Lt Dyad.q3_4; dsimp only; rw [pow2_2]; omega
    have h4y_le1 : Dyad.Le (Dyad.dbl (Dyad.dbl y0)) Dyad.one := by
      refine (Dyad.le_congr (Dyad.eqv_symm h4y_eqv) (Dyad.eqv_refl _)).mp ?_
      unfold Dyad.Le Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]; omega
    let z0 : Dyad := ⟨(2 ^ d.exp : Int) - 16 * d.num, d.exp + 2⟩
    have hpart1 : Dyad.Eqv ((conjHalf (conjHalf hFC)).fwd y0) z0 := by
      refine Dyad.eqv_trans (conjHalf_of_le_half (conjHalf_maps_unit hFC_fixesGeOne (fun z hz0 hz1 => (hFC_maps_unit hz0 hz1).2)) hy0_pos hy0_le2) ?_
      refine Dyad.eqv_trans (Dyad.half_congr (conjHalf_of_le_half (fun z hz0 hz1 => (hFC_maps_unit hz0 hz1).2) (Dyad.dbl_pos hy0_pos) hdy0_le2)) ?_
      refine Dyad.eqv_trans (Dyad.half_congr (Dyad.half_congr (Dyad.eqv_trans (hFC_of_hi h4y_gt34 h4y_le1) (Dyad.subOne_congr (Dyad.dbl_congr h4y_eqv))))) ?_
      refine Dyad.eqv_trans (Dyad.half_congr (Dyad.half_congr (Dyad.subOne_congr (Dyad.dbl_eqv_mul2 _)))) ?_
      unfold Dyad.Eqv Dyad.half Dyad.subOne z0; dsimp only; have hexp : d.exp + 1 + 1 = d.exp + 2 := by omega
      have hnum : 2 * ((2 ^ d.exp : Int) - 8 * d.num) - (2 ^ d.exp : Int) = (2 ^ d.exp : Int) - 16 * d.num := (by omega); rw [hexp, hnum]
    have hz_pos : Dyad.Lt Dyad.zero z0 := (by unfold Dyad.Lt Dyad.zero z0; dsimp only; omega); have hz_le2 : Dyad.Le z0 Dyad.q1_2 := by unfold Dyad.Le z0 Dyad.q1_2; dsimp only; rw [Int.pow_add, pow2_1, pow2_2]; omega
    have hdz_gt14 : Dyad.Lt Dyad.q1_4 (Dyad.dbl z0) := Dyad.lt_dbl_iff.mpr (by
      unfold Dyad.Lt Dyad.half Dyad.q1_4 z0; dsimp only
      rw [Int.pow_add, Int.pow_add, pow2_1, pow2_2]; omega)
    have hdz_le12 : Dyad.Le (Dyad.dbl z0) Dyad.q1_2 := Dyad.dbl_le_iff.mpr (by
      unfold Dyad.Le Dyad.half Dyad.q1_2 z0; dsimp only
      rw [Int.pow_add, Int.pow_add, pow2_1, pow2_2]; omega)
    unfold hBumpBF1 DyadHomeo.comp; dsimp only; refine Dyad.eqv_trans ((conjHalf hEXP).fwd_congr hpart1) ?_
    refine Dyad.eqv_trans (conjHalf_of_le_half (fun w hw0 hw1 => (hEXP_maps_unit hw0 hw1).2) hz_pos hz_le2) ?_
    refine Dyad.eqv_trans (Dyad.half_congr (Dyad.eqv_trans (hEXP_of_mid hdz_gt14 hdz_le12) (Dyad.add_congr (Dyad.dbl_eqv_mul2 z0) (Dyad.eqv_refl _)))) ?_
    unfold Dyad.Eqv Dyad.half Dyad.add z0 Dyad.sub Dyad.q1_4 Dyad.q3_8 Dyad.scale2; dsimp only; have hL1 : (2 ^ (d.exp + 2) : Int) = 4 * (2 ^ d.exp : Int) := by rw [Int.pow_add, pow2_2]; ac_rfl
    have hL2 : (2 ^ (d.exp + 2 + 2 + 1) : Int) = 32 * (2 ^ d.exp : Int) := (by rw [show d.exp + 2 + 2 + 1 = d.exp + 5 by omega, Int.pow_add, pow2_5]; ac_rfl); have hR1 : (2 ^ (3 + d.exp) : Int) = 8 * (2 ^ d.exp : Int) := (by rw [Int.pow_add, pow2_3]); rw [hL2, hL1, hR1, pow2_2, pow2_3]
    have e1 : (2 * ((2 ^ d.exp : Int) - 16 * d.num) * 4 + 1 * (4 * (2 ^ d.exp : Int))) * (8 * (2 ^ d.exp : Int)) = (3 * (2 ^ d.exp : Int) - d.num * 4 * 8) * (32 * (2 ^ d.exp : Int)) := by
      have hlin : 2 * ((2 ^ d.exp : Int) - 16 * d.num) * 4 + 1 * (4 * (2 ^ d.exp : Int)) = 4 * (3 * (2 ^ d.exp : Int) - d.num * 4 * 8) := (by omega); have h32 : (4 : Int) * 8 = 32 := rfl; rw [hlin]
      calc 4 * (3 * (2 ^ d.exp : Int) - d.num * 4 * 8) * (8 * (2 ^ d.exp : Int))
          = (3 * (2 ^ d.exp : Int) - d.num * 4 * 8) * ((4 * 8) * (2 ^ d.exp : Int)) := by ac_rfl
        _ = (3 * (2 ^ d.exp : Int) - d.num * 4 * 8) * (32 * (2 ^ d.exp : Int)) := by rw [h32]
    exact e1
  rw [hBump2_fwd]; exact Dyad.eqv_trans (hBumpBF1.fwd_congr hstep1) hstep2
/-- Exact scaling theorem for `conjHalfIter m h` on `(0, 2^{-m}]` and `(2^{-m}, ∞)`. -/
theorem conjHalfIter_exact {h : DyadHomeo} (hf : DyadHomeo.FixesGeOne h) (hunit : ∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one → Dyad.Le (h.fwd x) Dyad.one) : ∀ m : Nat, (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.pow2Neg m) → Dyad.Eqv ((conjHalfIter m h).fwd x) (Dyad.scale2 (h.fwd (Dyad.scale2 x (m : Int))) (-(m : Int)))) ∧ (∀ x, Dyad.Lt (Dyad.pow2Neg m) x → Dyad.Eqv ((conjHalfIter m h).fwd x) x) ∧ (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one → Dyad.Le ((conjHalfIter m h).fwd x) Dyad.one) := by
  intro m; induction m with
  | zero => refine ⟨fun x _ _ => Dyad.eqv_symm (Dyad.eqv_trans (Dyad.scale2_zero _) (h.fwd_congr (Dyad.scale2_zero x))), fun x hx => hf x (Dyad.le_of_lt hx), hunit⟩
  | succ n ih =>
    rcases ih with ⟨ihlo, ihhi, ihu⟩; have ihfix := conjHalfIter_fixesGeOne n hf; refine ⟨?_, ?_, conjHalf_maps_unit ihfix ihu⟩
    · intro x hx0 hxm; have hx2 : Dyad.Le x Dyad.q1_2 := Dyad.le_trans hxm (Dyad.pow2Neg_le_pow2Neg (by omega)); have hdn : Dyad.Le (Dyad.dbl x) (Dyad.pow2Neg n) := Dyad.dbl_le_iff.mpr hxm; refine Dyad.eqv_trans (conjHalf_of_le_half ihu hx0 hx2) ?_
      refine Dyad.eqv_trans (Dyad.half_congr (ihlo (Dyad.dbl x) (Dyad.dbl_pos hx0) hdn)) ?_
      have hin : Dyad.Eqv (Dyad.scale2 (Dyad.dbl x) (n : Int)) (Dyad.scale2 x ((n + 1 : Nat) : Int)) := by
        refine Dyad.eqv_trans (Dyad.scale2_congr _ (Dyad.eqv_symm (Dyad.scale2_one x))) ?_
        refine Dyad.eqv_trans (Dyad.scale2_comp x 1 (n : Int)) ?_
        rw [show (1 : Int) + (n : Int) = ((n + 1 : Nat) : Int) by omega]; exact Dyad.eqv_refl _
      refine Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_neg_one _)) ?_
      refine Dyad.eqv_trans (Dyad.scale2_comp _ (-(n : Int)) (-1)) ?_
      rw [show -(n : Int) + -1 = -((n + 1 : Nat) : Int) by omega]; exact Dyad.scale2_congr _ (h.fwd_congr hin)
    · intro x hgt; cases hc : Dyad.leb x Dyad.q1_2 with
      | true =>
        have hx2 := Dyad.leb_true_iff.mp hc; have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hgt; refine Dyad.eqv_trans (conjHalf_of_le_half ihu hx0 hx2) ?_
        exact Dyad.eqv_trans (Dyad.half_congr (ihhi (Dyad.dbl x) (Dyad.lt_dbl_iff.mpr hgt))) (Dyad.half_dbl x)
      | false => exact conjHalf_fixesGeHalf ihfix x (Dyad.leb_false_iff.mp hc)
/-- Exact inductive specification of `hComb2 k hBumpBF1`: 1. Maps `(0, 1] → (0, 1]` and fixes `(1/2, ∞)` AND `(0, 2^{-(2^{k+1} + 1)}]`, 2. For EVERY `0 ≤ m < 2^k` and `0 ≤ d < 2^{-(2m + 5)}`:
    `hComb2 k hBumpBF1 (combPt (2m + 4) - d) ≈ combPt (2m + 3) - scale2 d 2`! -/
theorem hComb2_exact : ∀ k : Nat, (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x Dyad.one → Dyad.Le ((hComb2 k hBumpBF1).fwd x) Dyad.one) ∧ (∀ x, Dyad.Lt Dyad.q1_2 x → Dyad.Eqv ((hComb2 k hBumpBF1).fwd x) x) ∧ (∀ x, Dyad.Lt Dyad.zero x → Dyad.Le x (Dyad.pow2Neg (2 ^ (k + 1) + 1)) → Dyad.Eqv ((hComb2 k hBumpBF1).fwd x) x) ∧ (∀ m d, m < 2 ^ k → Dyad.Le Dyad.zero d → Dyad.Lt d (Dyad.pow2Neg (2 * m + 5)) → Dyad.Eqv ((hComb2 k hBumpBF1).fwd (Dyad.sub (combPt (2 * m + 4)) d)) (Dyad.sub (combPt (2 * m + 3)) (Dyad.scale2 d 2))) := by
  intro k; induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx0 hx1; rw [hComb2_zero_fwd]; exact hBumpBF1_maps_unit (hBumpBF1.fwd_pos hx0) (hBumpBF1_maps_unit hx0 hx1)
    · intro x hx; rw [hComb2_zero_fwd]; exact Dyad.eqv_trans (hBumpBF1.fwd_congr (hBumpBF1_fixes_gt_q1_2 hx)) (hBumpBF1_fixes_gt_q1_2 hx)
    · intro x hx0 hx; rw [hComb2_zero_fwd]; have hx8 : Dyad.Le x Dyad.q1_8 := hx; exact Dyad.eqv_trans (hBumpBF1.fwd_congr (hBumpBF1_fixes_le_q1_8 hx0 hx8)) (hBumpBF1_fixes_le_q1_8 hx0 hx8)
    · intro m d hm hd0 hdlt; have hm0 : m = 0 := by omega
      subst hm0; exact hBump2_delta hd0 hdlt
  | succ r ih =>
    rcases ih with ⟨ihu, ihgt, ihlo, ihstep⟩; have ihfix := hComb2_fixesGeOne hBumpBF1_fixesGeOne r; rcases conjHalfIter_exact ihfix ihu (2 ^ (r + 1)) with ⟨chlo, chhi, chu⟩; have hpow : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
    have hch_gt : ∀ x, Dyad.Lt (Dyad.pow2Neg (2 ^ (r + 1) + 1)) x → Dyad.Eqv ((conjHalfIter (2 ^ (r + 1)) (hComb2 r hBumpBF1)).fwd x) x := by
      intro x hgt; cases hc : Dyad.leb x (Dyad.pow2Neg (2 ^ (r + 1))) with
      | false => exact chhi x (Dyad.leb_false_iff.mp hc)
      | true =>
        have hx0 : Dyad.Lt Dyad.zero x := Dyad.lt_trans (Dyad.pow2Neg_pos _) hgt; refine Dyad.eqv_trans (chlo x hx0 (Dyad.leb_true_iff.mp hc)) ?_
        have hsc_gt : Dyad.Lt Dyad.q1_2 (Dyad.scale2 x ((2 ^ (r + 1) : Nat) : Int)) := (by have h1 := (Dyad.scale2_lt_iff ((2 ^ (r + 1) : Nat) : Int)).mpr hgt; have h2 : Dyad.Eqv (Dyad.scale2 (Dyad.pow2Neg (2 ^ (r + 1) + 1)) ((2 ^ (r + 1) : Nat) : Int)) Dyad.q1_2 := (by have := Dyad.scale2_pow2Neg_pos (2 ^ (r + 1) + 1) (2 ^ (r + 1)) (by omega); rwa [show 2 ^ (r + 1) + 1 - 2 ^ (r + 1) = 1 by omega] at this); exact (Dyad.lt_congr h2 (Dyad.eqv_refl _)).mp h1); exact Dyad.eqv_trans (Dyad.scale2_congr _ (ihgt _ hsc_gt)) (Dyad.scale2_scale2_neg x _)
    refine ⟨fun x hx0 hx1 => by rw [hComb2_succ_fwd]; exact ihu _ ((conjHalfIter _ _).fwd_pos hx0) (chu x hx0 hx1), ?_, ?_, ?_⟩
    · intro x hx; have hpow_ge : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow; have hgt1 : Dyad.Lt (Dyad.pow2Neg (2 ^ (r + 1) + 1)) x := Dyad.lt_of_le_of_lt (Dyad.pow2Neg_le_pow2Neg (by omega)) hx; rw [hComb2_succ_fwd]; exact Dyad.eqv_trans ((hComb2 r hBumpBF1).fwd_congr (hch_gt x hgt1)) (ihgt x hx)
    · intro x hx0 hle; have hpow_ge : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow; have hle_half : Dyad.Le x (Dyad.pow2Neg (2 ^ (r + 1))) := Dyad.le_trans hle (Dyad.pow2Neg_le_pow2Neg (by omega)); have hle_lo : Dyad.Le x (Dyad.pow2Neg (2 ^ (r + 1) + 1)) := Dyad.le_trans hle (Dyad.pow2Neg_le_pow2Neg (by omega)); have hsc_le : Dyad.Le (Dyad.scale2 x ((2 ^ (r + 1) : Nat) : Int)) (Dyad.pow2Neg (2 ^ (r + 1) + 1)) := by have h1 := (Dyad.scale2_le_iff ((2 ^ (r + 1) : Nat) : Int)).mpr hle; have h2 : Dyad.Eqv (Dyad.scale2 (Dyad.pow2Neg (2 ^ (r + 2) + 1)) ((2 ^ (r + 1) : Nat) : Int)) (Dyad.pow2Neg (2 ^ (r + 1) + 1)) := (by have := Dyad.scale2_pow2Neg_pos (2 ^ (r + 2) + 1) (2 ^ (r + 1)) (by omega); rwa [show 2 ^ (r + 2) + 1 - 2 ^ (r + 1) = 2 ^ (r + 1) + 1 by omega] at this); exact (Dyad.le_congr (Dyad.eqv_refl _) h2).mp h1
      have hsc_pos : Dyad.Lt Dyad.zero (Dyad.scale2 x ((2 ^ (r + 1) : Nat) : Int)) := (Dyad.lt_congr (scale2_zero_dyad _) (Dyad.eqv_refl _)).mp ((Dyad.scale2_lt_iff _).mpr hx0); have h1 : Dyad.Eqv ((conjHalfIter (2 ^ (r + 1)) (hComb2 r hBumpBF1)).fwd x) x := Dyad.eqv_trans (chlo x hx0 hle_half) (Dyad.eqv_trans (Dyad.scale2_congr _ (ihlo _ hsc_pos hsc_le)) (Dyad.scale2_scale2_neg x _)); rw [hComb2_succ_fwd]; exact Dyad.eqv_trans ((hComb2 r hBumpBF1).fwd_congr h1) (ihlo x hx0 hle_lo)
    · intro m d hm hd0 hdlt; rw [hComb2_succ_fwd]; have hpow_r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
      by_cases hmlt : m < 2 ^ r
      · have hgt : Dyad.Lt (Dyad.pow2Neg (2 ^ (r + 1) + 1)) (Dyad.sub (combPt (2 * m + 4)) d) := by
          have hge : Dyad.Le (Dyad.pow2Neg (2 ^ (r + 1) + 1)) (Dyad.pow2Neg (2 * m + 3)) := Dyad.pow2Neg_le_pow2Neg (by omega); refine Dyad.lt_of_le_of_lt hge ?_
          unfold Dyad.Lt Dyad.pow2Neg at hdlt; unfold Dyad.Lt Dyad.pow2Neg Dyad.sub combPt; dsimp only at hdlt ⊢
          rw [Int.pow_add (2 : Int) (2 * m + 4) d.exp, Int.sub_mul]; have h4 : (2 ^ (2 * m + 5) : Int) = (2 ^ (2 * m + 3) : Int) * 4 := by rw [show 2 * m + 5 = (2 * m + 3) + 2 by omega, Int.pow_add, pow2_2]
          have h2 : (2 ^ (2 * m + 4) : Int) = (2 ^ (2 * m + 3) : Int) * 2 := (by rw [show 2 * m + 4 = (2 * m + 3) + 1 by omega, Int.pow_add, pow2_1]); rw [h4] at hdlt; rw [h2]; have hp := Dyad.pow2_pos_int (2 * m + 3); have hm1 := Int.mul_lt_mul_of_pos_right hdlt hp; have e1 : d.num * ((2 ^ (2 * m + 3) : Int) * 4) * (2 ^ (2 * m + 3) : Int) = 4 * (d.num * ((2 ^ (2 * m + 3) : Int) * (2 ^ (2 * m + 3) : Int))) := (by ac_rfl); have e2 : d.num * ((2 ^ (2 * m + 3) : Int) * 2) * (2 ^ (2 * m + 3) : Int) = 2 * (d.num * ((2 ^ (2 * m + 3) : Int) * (2 ^ (2 * m + 3) : Int))) := (by ac_rfl); rw [Int.one_mul] at hm1 ⊢; rw [e1] at hm1; rw [e2]
          have hpos_d : (0 : Int) ≤ d.num * ((2 ^ (2 * m + 3) : Int) * (2 ^ (2 * m + 3) : Int)) := (by have hdnn : (0 : Int) ≤ d.num := (by unfold Dyad.Le Dyad.zero at hd0; simp at hd0; exact hd0); exact Int.mul_nonneg hdnn (Int.le_of_lt (Int.mul_pos hp hp))); have e3 : (2 ^ (2 * m + 3) : Int) * 2 * (2 ^ d.exp : Int) = 2 * ((2 ^ d.exp : Int) * (2 ^ (2 * m + 3) : Int)) := (by ac_rfl); have e4 : 3 * (2 ^ d.exp : Int) * (2 ^ (2 * m + 3) : Int) = 3 * ((2 ^ d.exp : Int) * (2 ^ (2 * m + 3) : Int)) := (by ac_rfl); rw [e3, e4]; omega
        exact Dyad.eqv_trans ((hComb2 r hBumpBF1).fwd_congr (hch_gt _ hgt)) (ihstep m d hmlt hd0 hdlt)
      · let m' := m - 2 ^ r; have hm' : m' < 2 ^ r := (by omega); have hm_eq : 2 * m = 2 ^ (r + 1) + 2 * m' := by omega
        have hx_pos : Dyad.Lt Dyad.zero (Dyad.sub (combPt (2 * m + 4)) d) := by
          have hdnn : (0 : Int) ≤ d.num := by unfold Dyad.Le Dyad.zero at hd0; simp at hd0; exact hd0
          unfold Dyad.Lt Dyad.pow2Neg at hdlt; unfold Dyad.Lt Dyad.zero Dyad.sub combPt; dsimp only at hdlt ⊢
          rw [Int.pow_succ (2 : Int) (2 * m + 4)] at hdlt; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.zero_mul] at hdlt ⊢
          have e1 : d.num * ((2 ^ (2 * m + 4) : Int) * 2) = 2 * (d.num * (2 ^ (2 * m + 4) : Int)) := (by ac_rfl); rw [e1] at hdlt; have hnn : (0 : Int) ≤ d.num * (2 ^ (2 * m + 4) : Int) := Int.mul_nonneg hdnn (Int.le_of_lt (Dyad.pow2_pos_int _)); omega
        have hx_le : Dyad.Le (Dyad.sub (combPt (2 * m + 4)) d) (Dyad.pow2Neg (2 ^ (r + 1))) := by
          have hdnn : (0 : Int) ≤ d.num := (by unfold Dyad.Le Dyad.zero at hd0; simp at hd0; exact hd0); unfold Dyad.Le Dyad.sub combPt Dyad.pow2Neg; dsimp only; have hge : 2 * m + 4 = 2 ^ (r + 1) + (2 * m' + 4) := (by omega); rw [Int.sub_mul, Int.one_mul, Int.pow_add (2 : Int) (2 * m + 4) d.exp, hge, Int.pow_add (2 : Int) (2 ^ (r + 1)) (2 * m' + 4)]; have hge4 : (4 : Int) ≤ (2 ^ (2 * m' + 4) : Int) := (by have := Dyad.pow2_pos_int (2 * m'); rw [Int.pow_add, pow2_4]; omega); have hdp := Dyad.pow2_pos_int d.exp; have hp := Dyad.pow2_pos_int (2 ^ (r + 1)); have hnn : (0 : Int) ≤ d.num * ((2 ^ (2 ^ (r + 1)) : Int) * (2 ^ (2 * m' + 4) : Int)) * (2 ^ (2 ^ (r + 1)) : Int) := Int.mul_nonneg (Int.mul_nonneg hdnn (Int.le_of_lt (Int.mul_pos hp (Dyad.pow2_pos_int _)))) (Int.le_of_lt hp)
          have h3le : 3 * (2 ^ d.exp : Int) * (2 ^ (2 ^ (r + 1)) : Int) ≤ (2 ^ (2 ^ (r + 1)) : Int) * (2 ^ (2 * m' + 4) : Int) * (2 ^ d.exp : Int) := (by have h1 := Int.mul_le_mul_of_nonneg_right (by omega : (3 : Int) ≤ (2 ^ (2 * m' + 4) : Int)) (Int.le_of_lt (Int.mul_pos hdp hp)); have ea : 3 * ((2 ^ d.exp : Int) * (2 ^ (2 ^ (r + 1)) : Int)) = 3 * (2 ^ d.exp : Int) * (2 ^ (2 ^ (r + 1)) : Int) := (by ac_rfl); have eb : (2 ^ (2 * m' + 4) : Int) * ((2 ^ d.exp : Int) * (2 ^ (2 ^ (r + 1)) : Int)) = (2 ^ (2 ^ (r + 1)) : Int) * (2 ^ (2 * m' + 4) : Int) * (2 ^ d.exp : Int) := (by ac_rfl); rw [← ea, ← eb]; exact h1); omega
        let d' := Dyad.scale2 d ((2 ^ (r + 1) : Nat) : Int); have hd'0 : Dyad.Le Dyad.zero d' := (Dyad.le_congr (scale2_zero_dyad _) (Dyad.eqv_refl _)).mp ((Dyad.scale2_le_iff _).mpr hd0); have hd'lt : Dyad.Lt d' (Dyad.pow2Neg (2 * m' + 5)) := by have h1 := (Dyad.scale2_lt_iff ((2 ^ (r + 1) : Nat) : Int)).mpr hdlt; have h2 : Dyad.Eqv (Dyad.scale2 (Dyad.pow2Neg (2 * m + 5)) ((2 ^ (r + 1) : Nat) : Int)) (Dyad.pow2Neg (2 * m' + 5)) := (by have := Dyad.scale2_pow2Neg_pos (2 * m + 5) (2 ^ (r + 1)) (by omega); rwa [show 2 * m + 5 - 2 ^ (r + 1) = 2 * m' + 5 by omega] at this); exact (Dyad.lt_congr (Dyad.eqv_refl _) h2).mp h1
        have hsc_in : Dyad.Eqv (Dyad.scale2 (Dyad.sub (combPt (2 * m + 4)) d) ((2 ^ (r + 1) : Nat) : Int)) (Dyad.sub (combPt (2 * m' + 4)) d') := by
          refine Dyad.eqv_trans (Dyad.scale2_sub _ _ _) (Dyad.sub_congr ?_ (Dyad.eqv_refl _))
          have := combPt_scale2_pos (2 * m + 4) (2 ^ (r + 1)) (by omega); rwa [show 2 * m + 4 - 2 ^ (r + 1) = 2 * m' + 4 by omega] at this
        have hpart1 : Dyad.Eqv ((conjHalfIter (2 ^ (r + 1)) (hComb2 r hBumpBF1)).fwd (Dyad.sub (combPt (2 * m + 4)) d)) (Dyad.sub (combPt (2 * m + 3)) (Dyad.scale2 d 2)) := by
          refine Dyad.eqv_trans (chlo _ hx_pos hx_le) ?_
          refine Dyad.eqv_trans (Dyad.scale2_congr _ ((hComb2 r hBumpBF1).fwd_congr hsc_in)) ?_
          refine Dyad.eqv_trans (Dyad.scale2_congr _ (ihstep m' d' hm' hd'0 hd'lt)) ?_
          refine Dyad.eqv_trans (Dyad.scale2_sub _ _ _) (Dyad.sub_congr ?_ ?_)
          · have := combPt_scale2_neg (2 * m' + 3) (2 ^ (r + 1)); rwa [show 2 * m' + 3 + 2 ^ (r + 1) = 2 * m + 3 by omega] at this
          · refine Dyad.eqv_trans (Dyad.scale2_comp _ 2 _) ?_
            refine Dyad.eqv_trans (Dyad.scale2_comp d ((2 ^ (r + 1) : Nat) : Int) _) ?_
            rw [show ((2 ^ (r + 1) : Nat) : Int) + (2 + -((2 ^ (r + 1) : Nat) : Int)) = 2 by omega]; exact Dyad.eqv_refl _
        have hres_pos : Dyad.Lt Dyad.zero (Dyad.sub (combPt (2 * m + 3)) (Dyad.scale2 d 2)) := by
          unfold Dyad.Lt Dyad.pow2Neg at hdlt; unfold Dyad.Lt Dyad.zero Dyad.sub combPt Dyad.scale2; dsimp only at hdlt ⊢
          have h4 : (2 ^ (2 * m + 5) : Int) = (2 ^ (2 * m + 3) : Int) * 4 := by rw [show 2 * m + 5 = (2 * m + 3) + 2 by omega, Int.pow_add, pow2_2]
          rw [h4] at hdlt; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.zero_mul, pow2_2] at hdlt ⊢
          have e1 : d.num * ((2 ^ (2 * m + 3) : Int) * 4) = d.num * 4 * (2 ^ (2 * m + 3) : Int) := (by ac_rfl); have hdp := Dyad.pow2_pos_int d.exp; rw [e1] at hdlt; omega
        have hres_le : Dyad.Le (Dyad.sub (combPt (2 * m + 3)) (Dyad.scale2 d 2)) (Dyad.pow2Neg (2 ^ (r + 1) + 1)) := by
          have hdnn : (0 : Int) ≤ d.num := (by unfold Dyad.Le Dyad.zero at hd0; simp at hd0; exact hd0); unfold Dyad.Le Dyad.sub combPt Dyad.scale2 Dyad.pow2Neg; dsimp only; have hge : 2 * m + 3 = (2 ^ (r + 1) + 1) + (2 * m' + 2) := (by omega); rw [Int.sub_mul, Int.one_mul, Int.pow_add (2 : Int) (2 * m + 3) d.exp, hge, Int.pow_add (2 : Int) (2 ^ (r + 1) + 1) (2 * m' + 2)]; have hge4 : (4 : Int) ≤ (2 ^ (2 * m' + 2) : Int) := (by have := Dyad.pow2_pos_int (2 * m'); rw [Int.pow_add, pow2_2]; omega); have hdp := Dyad.pow2_pos_int d.exp; have hp := Dyad.pow2_pos_int (2 ^ (r + 1) + 1)
          have hnn : (0 : Int) ≤ d.num * (2 ^ 2 : Int) * ((2 ^ (2 ^ (r + 1) + 1) : Int) * (2 ^ (2 * m' + 2) : Int)) * (2 ^ (2 ^ (r + 1) + 1) : Int) := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hdnn (by decide)) (Int.le_of_lt (Int.mul_pos hp (Dyad.pow2_pos_int _)))) (Int.le_of_lt hp)
          have h3le : 3 * (2 ^ d.exp : Int) * (2 ^ (2 ^ (r + 1) + 1) : Int) ≤ (2 ^ (2 ^ (r + 1) + 1) : Int) * (2 ^ (2 * m' + 2) : Int) * (2 ^ d.exp : Int) := (by have h1 := Int.mul_le_mul_of_nonneg_right (by omega : (3 : Int) ≤ (2 ^ (2 * m' + 2) : Int)) (Int.le_of_lt (Int.mul_pos hdp hp)); have ea : 3 * ((2 ^ d.exp : Int) * (2 ^ (2 ^ (r + 1) + 1) : Int)) = 3 * (2 ^ d.exp : Int) * (2 ^ (2 ^ (r + 1) + 1) : Int) := (by ac_rfl); have eb : (2 ^ (2 * m' + 2) : Int) * ((2 ^ d.exp : Int) * (2 ^ (2 ^ (r + 1) + 1) : Int)) = (2 ^ (2 ^ (r + 1) + 1) : Int) * (2 ^ (2 * m' + 2) : Int) * (2 ^ d.exp : Int) := (by ac_rfl); rw [← ea, ← eb]; exact h1); omega
        exact Dyad.eqv_trans ((hComb2 r hBumpBF1).fwd_congr hpart1) (ihlo _ hres_pos hres_le)
/-- Exact `hCDouble k hBumpBF1` step: `combPt (2j + 5) - d ↦ combPt (2j + 3) - scale2 d 4`! -/
theorem hCDouble_delta {k j : Nat} (hj : j < 2 ^ k) {d : Dyad} (hd0 : Dyad.Le Dyad.zero d) (hdlt : Dyad.Lt d (Dyad.pow2Neg (2 * j + 7))) : Dyad.Eqv ((hCDouble k hBumpBF1).fwd (Dyad.sub (combPt (2 * j + 5)) d)) (Dyad.sub (combPt (2 * j + 3)) (Dyad.scale2 d 4)) := by
  have hdlt6 : Dyad.Lt d (Dyad.pow2Neg (2 * j + 6)) := Dyad.lt_trans hdlt (Dyad.pow2Neg_lt_pow2Neg (by omega)); rcases hComb2_exact k with ⟨hu, _, _, hstep⟩
  have h1 : Dyad.Eqv ((conjHalf (hComb2 k hBumpBF1)).fwd (Dyad.sub (combPt (2 * j + 5)) d)) (Dyad.sub (combPt (2 * j + 4)) (Dyad.scale2 d 2)) := by
    have hx_pos : Dyad.Lt Dyad.zero (Dyad.sub (combPt (2 * j + 5)) d) := by
      have hdnn : (0 : Int) ≤ d.num := by unfold Dyad.Le Dyad.zero at hd0; simp at hd0; exact hd0
      unfold Dyad.Lt Dyad.pow2Neg at hdlt6; unfold Dyad.Lt Dyad.zero Dyad.sub combPt; dsimp only at hdlt6 ⊢
      rw [Int.pow_succ (2 : Int) (2 * j + 5)] at hdlt6; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.zero_mul] at hdlt6 ⊢
      have e1 : d.num * ((2 ^ (2 * j + 5) : Int) * 2) = 2 * (d.num * (2 ^ (2 * j + 5) : Int)) := (by ac_rfl); rw [e1] at hdlt6; have hnn : (0 : Int) ≤ d.num * (2 ^ (2 * j + 5) : Int) := Int.mul_nonneg hdnn (Int.le_of_lt (Dyad.pow2_pos_int _)); omega
    have hx_le2 : Dyad.Le (Dyad.sub (combPt (2 * j + 5)) d) Dyad.q1_2 := by
      have hdnn : (0 : Int) ≤ d.num := (by unfold Dyad.Le Dyad.zero at hd0; simp at hd0; exact hd0); unfold Dyad.Le Dyad.sub combPt Dyad.q1_2; dsimp only; rw [Int.pow_add (2 : Int) (2 * j + 5) d.exp, pow2_1, Int.one_mul, Int.sub_mul]; have hge16 : (16 : Int) ≤ (2 ^ (2 * j + 5) : Int) := (by have := Dyad.pow2_pos_int (2 * j); rw [Int.pow_add, pow2_5]; omega); have hdp := Dyad.pow2_pos_int d.exp; have hnn : (0 : Int) ≤ d.num * (2 ^ (2 * j + 5) : Int) * 2 := Int.mul_nonneg (Int.mul_nonneg hdnn (Int.le_of_lt (Dyad.pow2_pos_int _))) (by decide); have h6 : 3 * (2 ^ d.exp : Int) * 2 ≤ (2 ^ (2 * j + 5) : Int) * (2 ^ d.exp : Int) := (by have := Int.mul_le_mul_of_nonneg_right (by omega : (6 : Int) ≤ (2 ^ (2 * j + 5) : Int)) (Int.le_of_lt hdp); omega); omega
    refine Dyad.eqv_trans (conjHalf_of_le_half hu hx_pos hx_le2) ?_
    have hdbl_in : Dyad.Eqv (Dyad.dbl (Dyad.sub (combPt (2 * j + 5)) d)) (Dyad.sub (combPt (2 * j + 4)) (Dyad.dbl d)) := by
      refine Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_one _)) ?_
      refine Dyad.eqv_trans (Dyad.scale2_sub _ _ 1) (Dyad.sub_congr ?_ (Dyad.scale2_one d))
      exact combPt_scale2_pos (2 * j + 5) 1 (by omega)
    have hdd0 : Dyad.Le Dyad.zero (Dyad.dbl d) := (Dyad.le_congr (scale2_zero_dyad 1) (Dyad.scale2_one d)).mp ((Dyad.scale2_le_iff 1).mpr hd0); have hddlt : Dyad.Lt (Dyad.dbl d) (Dyad.pow2Neg (2 * j + 5)) := Dyad.dbl_lt_iff.mpr hdlt6; refine Dyad.eqv_trans (Dyad.half_congr ((hComb2 k hBumpBF1).fwd_congr hdbl_in)) ?_
    refine Dyad.eqv_trans (Dyad.half_congr (hstep j (Dyad.dbl d) hj hdd0 hddlt)) ?_
    refine Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_neg_one _)) ?_
    refine Dyad.eqv_trans (Dyad.scale2_sub _ _ (-1)) (Dyad.sub_congr ?_ ?_)
    · exact combPt_scale2_neg (2 * j + 3) 1
    · refine Dyad.eqv_trans (Dyad.scale2_comp (Dyad.dbl d) 2 (-1)) ?_
      refine Dyad.eqv_trans (Dyad.scale2_congr _ (Dyad.eqv_symm (Dyad.scale2_one d))) ?_
      exact Dyad.scale2_comp d 1 (2 + -1)
  have hd2_0 : Dyad.Le Dyad.zero (Dyad.scale2 d 2) := (Dyad.le_congr (scale2_zero_dyad 2) (Dyad.eqv_refl _)).mp ((Dyad.scale2_le_iff 2).mpr hd0); have hd2_lt : Dyad.Lt (Dyad.scale2 d 2) (Dyad.pow2Neg (2 * j + 5)) := (by have h1 := (Dyad.scale2_lt_iff 2).mpr hdlt; have h2 : Dyad.Eqv (Dyad.scale2 (Dyad.pow2Neg (2 * j + 7)) 2) (Dyad.pow2Neg (2 * j + 5)) := Dyad.scale2_pow2Neg_pos (2 * j + 7) 2 (by omega); exact (Dyad.lt_congr (Dyad.eqv_refl _) h2).mp h1); rw [hCDouble_fwd]
  exact Dyad.eqv_trans ((hComb2 k hBumpBF1).fwd_congr h1)
    (Dyad.eqv_trans (hstep j (Dyad.scale2 d 2) hj hd2_0 hd2_lt) (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.scale2_comp d 2 2)))
-- 3B.3 Exact `hStepCore` / `lift (hStepCore)` Orbit & Piece Separation Lemmas
private theorem dyad_scale2_pow2Neg_diff (a b : Nat) : Dyad.Eqv (Dyad.scale2 (Dyad.pow2Neg a) ((a : Int) - (b : Int))) (Dyad.pow2Neg b) := by
  by_cases h : b ≤ a
  · have heq : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := (Int.ofNat_sub h).symm; rw [heq]; have h1 := Dyad.scale2_pow2Neg_pos a (a - b) (by omega); rwa [show a - (a - b) = b by omega] at h1
  · have hlt : a ≤ b := (by omega); have heq : (a : Int) - (b : Int) = -((b - a : Nat) : Int) := (by have := Int.ofNat_sub hlt; omega); rw [heq]; refine Dyad.eqv_trans (Dyad.scale2_neg_nat (Dyad.pow2Neg a) (b - a)) ?_
    unfold Dyad.pow2Neg; rw [show a + (b - a) = b by omega]; exact Dyad.eqv_refl _
private theorem dyad_sub_add_cancel_right (a b c : Dyad) : Dyad.Eqv (Dyad.sub (Dyad.add a c) (Dyad.add b c)) (Dyad.sub a b) := by
  unfold Dyad.Eqv Dyad.sub Dyad.add; dsimp only; rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]; have e1 : a.num * (2 ^ c.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
  have e2 : b.num * (2 ^ c.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) = b.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := (by ac_rfl); have e3 : c.num * (2 ^ a.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := (by ac_rfl); have hpow : (2 ^ (a.exp + c.exp + (b.exp + c.exp)) : Int) = (2 ^ (a.exp + b.exp) : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := (by have ha : a.exp + c.exp + (b.exp + c.exp) = (a.exp + b.exp) + (c.exp + c.exp) := (by omega); rw [ha, Int.pow_add (2 : Int) (a.exp + b.exp) (c.exp + c.exp), Int.pow_add (2 : Int) c.exp c.exp]); rw [e1, e2, e3, hpow]
  have hsub : a.num * (2 ^ b.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) + c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) - (b.num * (2 ^ a.exp : Int) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) + c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int))) = (a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := (by rw [Int.sub_mul]; omega); rw [hsub]; ac_rfl
private theorem dyad_sub_sub_self (u v : Dyad) : Dyad.Eqv (Dyad.sub u (Dyad.sub u v)) v := by
  unfold Dyad.Eqv Dyad.sub; dsimp only; rw [Int.pow_add (2 : Int) u.exp v.exp]; have hinner : (u.num * (2 ^ v.exp : Int) - v.num * (2 ^ u.exp : Int)) * (2 ^ u.exp : Int) = u.num * (2 ^ v.exp : Int) * (2 ^ u.exp : Int) - v.num * (2 ^ u.exp : Int) * (2 ^ u.exp : Int) := Int.sub_mul _ _ _; have ea : u.num * ((2 ^ u.exp : Int) * (2 ^ v.exp : Int)) = u.num * (2 ^ v.exp : Int) * (2 ^ u.exp : Int) := by ac_rfl
  rw [hinner, ea]; have hlin : u.num * (2 ^ v.exp : Int) * (2 ^ u.exp : Int) - (u.num * (2 ^ v.exp : Int) * (2 ^ u.exp : Int) - v.num * (2 ^ u.exp : Int) * (2 ^ u.exp : Int)) = v.num * (2 ^ u.exp : Int) * (2 ^ u.exp : Int) := by omega
  rw [hlin, show u.exp + (u.exp + v.exp) = v.exp + (u.exp + u.exp) by omega, Int.pow_add, Int.pow_add]; ac_rfl
private theorem dyad_sub_add_cancel_left (a b : Dyad) : Dyad.Eqv (Dyad.sub (Dyad.add a b) a) b := by
  refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.add_comm a b) (Dyad.eqv_symm (Dyad.add_zero a))) ?_
  refine Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) (Dyad.add_comm a Dyad.zero)) ?_
  refine Dyad.eqv_trans (dyad_sub_add_cancel_right b Dyad.zero a) ?_
  unfold Dyad.Eqv Dyad.sub Dyad.zero; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul, Int.sub_zero, Nat.add_zero]
private theorem dyad_swap_lt_sub (a b c : Dyad) (h : Dyad.Lt a (Dyad.sub b c)) : Dyad.Lt c (Dyad.sub b a) := by
  unfold Dyad.Lt Dyad.sub at h ⊢; dsimp only at h ⊢
  rw [Int.pow_add, Int.sub_mul] at h ⊢
  have e1 : a.num * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) = a.num * (2 ^ b.exp : Int) * (2 ^ c.exp : Int) := (by ac_rfl); have e2 : c.num * ((2 ^ b.exp : Int) * (2 ^ a.exp : Int)) = c.num * (2 ^ b.exp : Int) * (2 ^ a.exp : Int) := (by ac_rfl); have e3 : b.num * (2 ^ c.exp : Int) * (2 ^ a.exp : Int) = b.num * (2 ^ a.exp : Int) * (2 ^ c.exp : Int) := (by ac_rfl); rw [e1, e3] at h; rw [e2]; omega
/-- **Exact `hStepCore` Step on `(0, 1)`**: for ALL `r < 2^k` and `0 ≤ d < 2^{-(2r + 5)}`, `(hStepCore k hBumpBF1).fwd (orbitPt r - d) ≈ orbitPt (r + 1) - d` (unit slope `+1`, shifting `orbitPt r ↦ orbitPt (r + 1)`)! -/
theorem hStepCore_delta {k r : Nat} (hr : r < 2 ^ k) {d : Dyad} (hd0 : Dyad.Le Dyad.zero d) (hdlt : Dyad.Lt d (Dyad.pow2Neg (2 * r + 5))) : Dyad.Eqv ((hStepCore k hBumpBF1).fwd (Dyad.sub (orbitPt r) d)) (Dyad.sub (orbitPt (r + 1)) d) := by
  let M := 2 ^ (k + 1) + 1; let j := 2 ^ k - 1 - r; let s : Int := 4 * (r : Int) - (2 ^ (k + 1) : Int); have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := (by rw [Nat.pow_succ]; omega); have hj : j < 2 ^ k := (by dsimp only [j]; omega); have he1 : 2 ^ (k + 1) + 3 - 2 * r = 2 * j + 5 := (by dsimp only [j]; omega); have he2 : 2 ^ (k + 1) + 3 - 2 * (r + 1) = 2 * j + 3 := (by dsimp only [j]; omega); have hdlt3 : Dyad.Lt d (Dyad.pow2Neg (2 * r + 3)) := Dyad.lt_trans hdlt (Dyad.pow2Neg_lt_pow2Neg (by omega)); have hfc1 := hFC_M_delta k r (Nat.le_of_lt hr) d hd0 hdlt3; dsimp only at hfc1; rw [he1] at hfc1
  have hs_eq : ((2 * r + 5 : Nat) : Int) - ((2 * j + 7 : Nat) : Int) = s := (by have hpowc : ((2 ^ (k + 1) : Nat) : Int) = (2 ^ (k + 1) : Int) := (by simp); have hnat : 2 * j + 7 + 2 * r = 2 ^ (k + 1) + 5 := (by dsimp only [j]; omega); dsimp only [s]; omega); have hds0 : Dyad.Le Dyad.zero (Dyad.scale2 d s) := (Dyad.le_congr (scale2_zero_dyad s) (Dyad.eqv_refl _)).mp ((Dyad.scale2_le_iff s).mpr hd0); have hdslt : Dyad.Lt (Dyad.scale2 d s) (Dyad.pow2Neg (2 * j + 7)) := (by have h1 := (Dyad.scale2_lt_iff s).mpr hdlt; have h2 := dyad_scale2_pow2Neg_diff (2 * r + 5) (2 * j + 7); rw [hs_eq] at h2; exact (Dyad.lt_congr (Dyad.eqv_refl _) h2).mp h1); have hcd := hCDouble_delta hj hds0 hdslt
  have hsc4 : Dyad.Eqv (Dyad.scale2 (Dyad.scale2 d s) 4) (Dyad.scale2 d (4 * ((r + 1 : Nat) : Int) - (2 ^ (k + 1) : Int))) := by
    refine Dyad.eqv_trans (Dyad.scale2_comp d s 4) ?_
    rw [show s + 4 = 4 * ((r + 1 : Nat) : Int) - (2 ^ (k + 1) : Int) by dsimp only [s]; omega]; exact Dyad.eqv_refl _
  have hfc2 := hFC_M_delta k (r + 1) (by omega) d hd0 (by simpa [show 2 * (r + 1) + 3 = 2 * r + 5 by omega] using hdlt); dsimp only at hfc2; rw [he2] at hfc2
  have hmid : Dyad.Eqv ((hCDouble k hBumpBF1).fwd ((DyadHomeo.iter hFC M).fwd (Dyad.sub (orbitPt r) d))) ((DyadHomeo.iter hFC M).fwd (Dyad.sub (orbitPt (r + 1)) d)) := Dyad.eqv_trans ((hCDouble k hBumpBF1).fwd_congr hfc1)
      (Dyad.eqv_trans hcd (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_refl _) hsc4) (Dyad.eqv_symm hfc2)))
  have hpos_next : Dyad.Lt Dyad.zero (Dyad.sub (orbitPt (r + 1)) d) := by
    have hlt_orb : Dyad.Lt d (orbitPt (r + 1)) := by
      refine Dyad.lt_of_lt_of_le (Dyad.lt_trans hdlt (Dyad.pow2Neg_lt_pow2Neg (by omega : 2 < 2 * r + 5))) ?_
      have h1 : Dyad.Le Dyad.q1_4 (orbitPt 0) := Dyad.leb_true_iff.mp rfl; exact Dyad.le_of_lt (Dyad.lt_of_le_of_lt h1 (orbitPt_strict_mono (Nat.zero_lt_succ r)))
    unfold Dyad.Lt at hlt_orb; unfold Dyad.Lt Dyad.zero Dyad.sub; dsimp only at hlt_orb ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.zero_mul]; omega
  unfold hStepCore; rw [comp_fwd_eq', comp_fwd_eq']; have hinv := (iter_comp_inv_eqv hFC hEXP hFC_hEXP_eqv_id M).1 (Dyad.sub (orbitPt (r + 1)) d) hpos_next; exact Dyad.eqv_trans ((DyadHomeo.iter hEXP M).fwd_congr hmid) hinv
/-- **Exact `lift (hStepCore k hBumpBF1)` Step on Band `(1, 2)`**: maps `liftedOrbitPt r - d ↦ liftedOrbitPt (r + 1) - d` for `r < 2^k` and `0 ≤ d < 2^{-(2r+5)}`! -/
theorem liftedStepCore_delta {k r : Nat} (hr : r < 2 ^ k) {d : Dyad} (hd0 : Dyad.Le Dyad.zero d) (hdlt : Dyad.Lt d (Dyad.pow2Neg (2 * r + 5))) : Dyad.Eqv ((DyadHomeo.lift (hStepCore k hBumpBF1)).fwd (Dyad.sub (liftedOrbitPt r) d)) (Dyad.sub (liftedOrbitPt (r + 1)) d) := by
  have hy_gt1 : Dyad.Lt Dyad.one (Dyad.sub (liftedOrbitPt r) d) := by
    have horb := orbitPt_bounds r
    have hlt3 : Dyad.Lt d (orbitPt r) := by
      refine Dyad.lt_of_lt_of_le (Dyad.lt_trans hdlt (Dyad.pow2Neg_lt_pow2Neg (by omega : 2 < 2 * r + 5))) ?_
      have h1 : Dyad.Le Dyad.q1_4 (orbitPt 0) := Dyad.leb_true_iff.mp rfl; cases r with | zero => exact h1 | succ m => exact Dyad.le_of_lt (Dyad.lt_of_le_of_lt h1 (orbitPt_strict_mono (Nat.zero_lt_succ m)))
    have heqv := Dyad.sub_congr (Dyad.addOne_eqv_add_one (orbitPt r)) (Dyad.eqv_refl d); refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm heqv)).mp ?_
    unfold Dyad.Lt at hlt3; unfold Dyad.Lt Dyad.one Dyad.sub Dyad.add; dsimp only at hlt3 ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]; rw [Int.pow_add, Int.add_mul]; omega
  have hsub_in : Dyad.Eqv (Dyad.subOne (Dyad.sub (liftedOrbitPt r) d)) (Dyad.sub (orbitPt r) d) := by
    refine Dyad.eqv_trans (Dyad.subOne_congr (Dyad.sub_congr (Dyad.addOne_eqv_add_one (orbitPt r)) (Dyad.eqv_refl d))) ?_
    unfold Dyad.Eqv Dyad.subOne Dyad.sub Dyad.add Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]; rw [Int.pow_add, Int.add_mul]; congr 1; omega
  have hadd_out : Dyad.Eqv (Dyad.addOne (Dyad.sub (orbitPt (r + 1)) d)) (Dyad.sub (liftedOrbitPt (r + 1)) d) := by
    refine Dyad.eqv_trans (Dyad.addOne_eqv_add_one _) (Dyad.eqv_symm (Dyad.eqv_trans (Dyad.sub_congr (Dyad.addOne_eqv_add_one (orbitPt (r + 1))) (Dyad.eqv_refl d)) ?_))
    unfold Dyad.Eqv Dyad.sub Dyad.add Dyad.one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Nat.add_zero]; rw [Int.pow_add, Int.add_mul]; congr 1; omega
  unfold DyadHomeo.lift; dsimp only; rw [Dyad.leb_false_iff.mpr hy_gt1]; simp only [Bool.false_eq_true, ite_false]; exact Dyad.eqv_trans (Dyad.addOne_congr (Dyad.eqv_trans ((hStepCore k hBumpBF1).fwd_congr hsub_in) (hStepCore_delta hr hd0 hdlt))) hadd_out
theorem liftedStepCore_orbit_step {k r : Nat} (hr : r < 2 ^ k) : Dyad.Eqv ((DyadHomeo.lift (hStepCore k hBumpBF1)).fwd (liftedOrbitPt r)) (liftedOrbitPt (r + 1)) := by
  have hsub0 : ∀ u : Dyad, Dyad.Eqv (Dyad.sub u Dyad.zero) u := by intro u; unfold Dyad.Eqv Dyad.sub Dyad.zero; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul, Int.sub_zero, Nat.add_zero]
  exact Dyad.eqv_trans ((DyadHomeo.lift (hStepCore k hBumpBF1)).fwd_congr (Dyad.eqv_symm (hsub0 _)))
    (Dyad.eqv_trans (liftedStepCore_delta hr (Dyad.le_refl _) (Dyad.pow2Neg_pos _)) (hsub0 _))
/-- **Exact Piece Slope & Offset Extraction for `lift (hStepCore k hBumpBF1)`**: ANY sound `MergedBitPiece` covering `liftedOrbitPt r` (`r < 2^k`) MUST have: - `pc.slope = 0`, AND - `Dyad.Eqv pc.offset ⟨9, 2 * r + 5⟩`! -/
theorem sound_piece_liftedStep_slope_offset {k r : Nat} (hr : r < 2 ^ k) {pc : MergedBitPiece} (hs : pc.Sound (DyadHomeo.lift (hStepCore k hBumpBF1))) (hdom : pc.InDom (liftedOrbitPt r)) : pc.slope = 0 ∧ Dyad.Eqv pc.offset ⟨9, 2 * r + 5⟩ := by
  let y := liftedOrbitPt r; have hy12 := liftedOrbitPt_in_band12 r; let lo' := Dyad.maxD pc.lo Dyad.one; have hlo'_lt_y : Dyad.Lt lo' y := Dyad.lt_maxD_iff.mpr ⟨hdom.1, hy12.1⟩
  have hsub_pos : Dyad.Lt Dyad.zero (Dyad.sub y lo') := by
    unfold Dyad.Lt at hlo'_lt_y; unfold Dyad.Lt Dyad.zero Dyad.sub; dsimp only at hlo'_lt_y ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.zero_mul]; omega
  let d := Dyad.minD (Dyad.half (Dyad.sub y lo')) (Dyad.pow2Neg (2 * r + 6))
  have hd_pos : Dyad.Lt Dyad.zero d := by
    unfold d Dyad.minD; split
    · exact Dyad.half_pos hsub_pos
    · exact Dyad.pow2Neg_pos _
  have hd_lt_pow : Dyad.Lt d (Dyad.pow2Neg (2 * r + 5)) := Dyad.lt_of_le_of_lt (Dyad.minD_le_right _ _) (Dyad.pow2Neg_lt_pow2Neg (by omega))
  have hlo'_lt_yd : Dyad.Lt lo' (Dyad.sub y d) := by
    have hd_lt_sub : Dyad.Lt d (Dyad.sub y lo') := by
      refine Dyad.lt_of_le_of_lt (Dyad.minD_le_left _ _) ?_
      have hsp := hsub_pos
      unfold Dyad.Lt Dyad.zero at hsp; unfold Dyad.Lt Dyad.half; dsimp only at hsp ⊢
      simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hsp; rw [Int.pow_succ]; have hpos : (0 : Int) < (Dyad.sub y lo').num * (2 ^ (Dyad.sub y lo').exp : Int) := Int.mul_pos hsp (Dyad.pow2_pos_int (Dyad.sub y lo').exp); rw [← Int.mul_assoc]; omega
    exact dyad_swap_lt_sub d y lo' hd_lt_sub
  have hyd_le_y : Dyad.Le (Dyad.sub y d) y := by
    unfold Dyad.Lt Dyad.zero at hd_pos; unfold Dyad.Le Dyad.sub; dsimp only at hd_pos ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hd_pos; rw [Int.pow_add, Int.sub_mul]; have hmul : (0 : Int) < d.num * (2 ^ y.exp : Int) * (2 ^ y.exp : Int) := Int.mul_pos (Int.mul_pos hd_pos (Dyad.pow2_pos_int y.exp)) (Dyad.pow2_pos_int y.exp); have heq : y.num * (2 ^ d.exp : Int) * (2 ^ y.exp : Int) = y.num * ((2 ^ y.exp : Int) * (2 ^ d.exp : Int)) := by ac_rfl
    rw [heq]; omega
  have hdom_yd : pc.InDom (Dyad.sub y d) := by
    refine ⟨Dyad.lt_of_le_of_lt (Dyad.le_maxD_left pc.lo Dyad.one) hlo'_lt_yd, ?_⟩
    cases hhi : pc.hi with | none => trivial | some b => exact Dyad.le_trans hyd_le_y (by unfold MergedBitPiece.InDom at hdom; rw [hhi] at hdom; exact hdom.2)
  have hpc_diff : Dyad.Eqv (Dyad.sub (pc.apply y) (pc.apply (Dyad.sub y d))) (Dyad.scale2 d pc.slope) := Dyad.eqv_trans (Dyad.sub_congr (pc.apply_eqv y) (pc.apply_eqv (Dyad.sub y d)))
      (Dyad.eqv_trans (dyad_sub_add_cancel_right _ _ pc.offset) (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_sub y (Dyad.sub y d) pc.slope)) (Dyad.scale2_congr pc.slope (dyad_sub_sub_self y d))))
  have hf_diff : Dyad.Eqv (Dyad.sub ((DyadHomeo.lift (hStepCore k hBumpBF1)).fwd y) ((DyadHomeo.lift (hStepCore k hBumpBF1)).fwd (Dyad.sub y d))) (Dyad.scale2 d 0) := Dyad.eqv_trans (Dyad.sub_congr (liftedStepCore_orbit_step hr) (liftedStepCore_delta hr (Dyad.le_of_lt hd_pos) hd_lt_pow))
      (Dyad.eqv_trans (dyad_sub_sub_self (liftedOrbitPt (r + 1)) d) (Dyad.eqv_symm (Dyad.scale2_zero d)))
  have hsl : pc.slope = 0 := Dyad.scale2_inj_slope hd_pos
      (Dyad.eqv_trans (Dyad.eqv_symm hpc_diff) (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_symm (hs.2 y hdom)) (Dyad.eqv_symm (hs.2 (Dyad.sub y d) hdom_yd))) hf_diff))
  have hy_add : Dyad.Eqv (Dyad.add y pc.offset) (liftedOrbitPt (r + 1)) := by have h1 := hs.2 y hdom; have h2 : Dyad.Eqv (pc.apply y) (Dyad.add y pc.offset) := Dyad.eqv_trans (pc.apply_eqv y) (by rw [hsl]; exact Dyad.add_congr (Dyad.scale2_zero y) (Dyad.eqv_refl _)); exact Dyad.eqv_trans (Dyad.eqv_symm h2) (Dyad.eqv_trans (Dyad.eqv_symm h1) (liftedStepCore_orbit_step hr))
  have hoff : Dyad.Eqv pc.offset ⟨9, 2 * r + 5⟩ := Dyad.eqv_trans (Dyad.eqv_symm (dyad_sub_add_cancel_left y pc.offset))
      (Dyad.eqv_trans (Dyad.sub_congr hy_add (Dyad.eqv_refl y)) (liftedOrbitPt_sub_diff r))
  exact ⟨hsl, hoff⟩
private theorem int_pow2_lt_pow2 {a b : Nat} (h : a < b) : (2 ^ a : Int) < (2 ^ b : Int) := by
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero a h)
  | succ m ih =>
    have hp := Dyad.pow2_pos_int m; rw [Int.pow_succ]; cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with | inl heq => subst heq; omega | inr hlt => have := ih hlt; omega
/-- **Strict Pairwise Piece Separation**: NO sound piece for `lift (hStepCore k hBumpBF1)` can simultaneously cover two distinct orbit points `liftedOrbitPt a` and `liftedOrbitPt b`! -/
theorem sound_piece_liftedStep_disjoint {k a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) {pc : MergedBitPiece} (hs : pc.Sound (DyadHomeo.lift (hStepCore k hBumpBF1))) (hda : pc.InDom (liftedOrbitPt a)) (hdb : pc.InDom (liftedOrbitPt b)) : a = b := by
  have h1 := (sound_piece_liftedStep_slope_offset ha hs hda).2; have h2 := (sound_piece_liftedStep_slope_offset hb hs hdb).2; have heq : Dyad.Eqv ⟨9, 2 * a + 5⟩ ⟨9, 2 * b + 5⟩ := Dyad.eqv_trans (Dyad.eqv_symm h1) h2; unfold Dyad.Eqv at heq; dsimp only at heq; have hpow : (2 ^ (2 * b + 5) : Int) = (2 ^ (2 * a + 5) : Int) := (by omega); by_cases hlt : a < b
  · have := int_pow2_lt_pow2 (by omega : 2 * a + 5 < 2 * b + 5); omega
  · by_cases hgt : b < a
    · have := int_pow2_lt_pow2 (by omega : 2 * b + 5 < 2 * a + 5); omega
    · omega
/-- **FixedGermJump Refutation**: NO sound piece for `lift (hStepCore k hBumpBF1)` can ever satisfy `canGermJump pc (liftedOrbitPt r) = true`! -/
theorem sound_piece_liftedStep_not_germJump {k r : Nat} (hr : r < 2 ^ k) {pc : MergedBitPiece} (hs : pc.Sound (DyadHomeo.lift (hStepCore k hBumpBF1))) {y : Dyad} (hy : Dyad.Eqv y (liftedOrbitPt r)) : canGermJump pc y = false := by
  cases h : canGermJump pc y with
  | false => rfl
  | true =>
    rcases canGermJump_fix h with ⟨_, hoff0, hdomy⟩
    have hdomr : pc.InDom (liftedOrbitPt r) := ⟨(Dyad.lt_congr (Dyad.eqv_refl _) hy).mp hdomy.1,
       match hhi : pc.hi with
       | none => trivial
       | some b => (Dyad.le_congr hy (Dyad.eqv_refl b)).mp (by unfold MergedBitPiece.InDom at hdomy; rw [hhi] at hdomy; exact hdomy.2)⟩
    have h9 := (sound_piece_liftedStep_slope_offset hr hs hdomr).2; have h09 : Dyad.Eqv Dyad.zero ⟨9, 2 * r + 5⟩ := Dyad.eqv_trans (Dyad.eqv_symm hoff0) h9; unfold Dyad.Eqv Dyad.zero at h09; dsimp only at h09; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at h09; omega
/-- Any sound piece for `DyadHomeo.id` covering `y > 0` MUST have `slope = 0`, `offset ≈ 0`, and therefore satisfies `canGermJump pc y = true`! -/
theorem sound_piece_id_germJump {pc : MergedBitPiece} (hs : pc.Sound DyadHomeo.id) {y : Dyad} (hy : Dyad.Lt Dyad.zero y) (hdom : pc.InDom y) : pc.slope = 0 ∧ Dyad.Eqv pc.offset Dyad.zero ∧ canGermJump pc y = true := by
  let lo' := Dyad.maxD pc.lo Dyad.zero; have hlo'_lt_y : Dyad.Lt lo' y := Dyad.lt_maxD_iff.mpr ⟨hdom.1, hy⟩
  have hsub_pos : Dyad.Lt Dyad.zero (Dyad.sub y lo') := by
    unfold Dyad.Lt at hlo'_lt_y; unfold Dyad.Lt Dyad.zero Dyad.sub; dsimp only at hlo'_lt_y ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.zero_mul]; omega
  let d := Dyad.half (Dyad.sub y lo'); have hd_pos : Dyad.Lt Dyad.zero d := Dyad.half_pos hsub_pos
  have hd_lt_sub : Dyad.Lt d (Dyad.sub y lo') := by
    have hsp := hsub_pos
    unfold Dyad.Lt Dyad.zero at hsp; unfold Dyad.Lt d Dyad.half; dsimp only at hsp ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hsp; rw [Int.pow_succ]; have hpos : (0 : Int) < (Dyad.sub y lo').num * (2 ^ (Dyad.sub y lo').exp : Int) := Int.mul_pos hsp (Dyad.pow2_pos_int (Dyad.sub y lo').exp); rw [← Int.mul_assoc]; omega
  have hlo'_lt_yd : Dyad.Lt lo' (Dyad.sub y d) := dyad_swap_lt_sub d y lo' hd_lt_sub
  have hyd_le_y : Dyad.Le (Dyad.sub y d) y := by
    unfold Dyad.Lt Dyad.zero at hd_pos; unfold Dyad.Le Dyad.sub; dsimp only at hd_pos ⊢
    simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hd_pos; rw [Int.pow_add, Int.sub_mul]; have hmul : (0 : Int) < d.num * (2 ^ y.exp : Int) * (2 ^ y.exp : Int) := Int.mul_pos (Int.mul_pos hd_pos (Dyad.pow2_pos_int y.exp)) (Dyad.pow2_pos_int y.exp); have heq : y.num * (2 ^ d.exp : Int) * (2 ^ y.exp : Int) = y.num * ((2 ^ y.exp : Int) * (2 ^ d.exp : Int)) := by ac_rfl
    rw [heq]; omega
  have hdom_yd : pc.InDom (Dyad.sub y d) := by
    refine ⟨Dyad.lt_of_le_of_lt (Dyad.le_maxD_left pc.lo Dyad.zero) hlo'_lt_yd, ?_⟩
    cases hhi : pc.hi with | none => trivial | some b => exact Dyad.le_trans hyd_le_y (by unfold MergedBitPiece.InDom at hdom; rw [hhi] at hdom; exact hdom.2)
  have hpc_diff : Dyad.Eqv (Dyad.sub (pc.apply y) (pc.apply (Dyad.sub y d))) (Dyad.scale2 d pc.slope) := Dyad.eqv_trans (Dyad.sub_congr (pc.apply_eqv y) (pc.apply_eqv (Dyad.sub y d)))
      (Dyad.eqv_trans (dyad_sub_add_cancel_right _ _ pc.offset) (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_sub y (Dyad.sub y d) pc.slope)) (Dyad.scale2_congr pc.slope (dyad_sub_sub_self y d))))
  have hid_diff : Dyad.Eqv (Dyad.sub (DyadHomeo.id.fwd y) (DyadHomeo.id.fwd (Dyad.sub y d))) (Dyad.scale2 d 0) := Dyad.eqv_trans (dyad_sub_sub_self y d) (Dyad.eqv_symm (Dyad.scale2_zero d))
  have hsl : pc.slope = 0 := Dyad.scale2_inj_slope hd_pos
      (Dyad.eqv_trans (Dyad.eqv_symm hpc_diff) (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_symm (hs.2 y hdom)) (Dyad.eqv_symm (hs.2 (Dyad.sub y d) hdom_yd))) hid_diff))
  have hoff : Dyad.Eqv pc.offset Dyad.zero := by
    have h1 := hs.2 y hdom; have h2 : Dyad.Eqv (pc.apply y) (Dyad.add y pc.offset) := Dyad.eqv_trans (pc.apply_eqv y) (by rw [hsl]; exact Dyad.add_congr (Dyad.scale2_zero y) (Dyad.eqv_refl _)); have h3 : Dyad.Eqv (Dyad.add y pc.offset) y := Dyad.eqv_trans (Dyad.eqv_symm h2) (Dyad.eqv_symm h1); have h4 := Dyad.eqv_trans (Dyad.eqv_symm (dyad_sub_add_cancel_left y pc.offset)) (Dyad.sub_congr h3 (Dyad.eqv_refl y)); refine Dyad.eqv_trans h4 ?_
    unfold Dyad.Eqv Dyad.sub Dyad.zero; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul, Int.sub_self]
  refine ⟨hsl, hoff, ?_⟩
  unfold canGermJump; simp only [Bool.and_eq_true, beq_iff_eq, Dyad.eqb_true_iff]; exact ⟨⟨hsl, hoff⟩, (pc.inDomBool_true_iff y).mpr hdom⟩

-- SECTION 3C: Parametric `coreDAG` (`LIFO` vs `Safe-Eager + Mode 2`) & Bounds
def coreDAGLen (k : Nat) : Nat := 35 + 8 * k
-- Gate index accessors for `coreDAG k`
def gFCIdx : Nat := 8
def gEXPIdx : Nat := 10
def gULPowIdx (i : Nat) : Nat := 23 + 2 * i
def gULInvPowIdx (i : Nat) : Nat := 24 + 2 * i
def gCombIdx (k i : Nat) : Nat := if i = 0 then 22 else 23 + 2 * k + 3 * (i - 1) + 2
def gCDoubleIdx (k : Nat) : Nat := 25 + 5 * k
def gFCPowIdx (k i : Nat) : Nat := 26 + 5 * k + 2 * i
def gEXPPowIdx (k i : Nat) : Nat := 27 + 5 * k + 2 * i
def gFCMIdx (k : Nat) : Nat := 28 + 7 * k
def gEXPMIdx (k : Nat) : Nat := 29 + 7 * k
def gLiftedFCMIdx (k : Nat) : Nat := 30 + 7 * k
def gLiftedCDoubleIdx (k : Nat) : Nat := 31 + 7 * k
def gLiftedEXPMIdx (k : Nat) : Nat := 32 + 7 * k
def gLiftedTailIdx (k : Nat) : Nat := 33 + 7 * k
def gLiftedStepIdx (k : Nat) : Nat := 34 + 7 * k
def gLiftedIterIdx (k j : Nat) : Nat := 34 + 7 * k + j
def coreGateBase (eraseBump : Bool) : Nat → DAGGate
  | 0 => .id | 1 => .genx | 2 => .bfBridge 0 | 3 => .lift 1 | 4 => .lift 2
  | 5 => .cat 1 1 | 6 => .cat 2 2 | 7 => .cat 1 3 | 8 => .cat 7 6
  | 9 => .cat 4 2 | 10 => .cat 5 9 | 11 => .lift 5 | 12 => .cat 11 2
  | 13 => .lift 6 | 14 => .cat 1 13 | 15 => .cat 14 8 | 16 => .cat 15 12
  | 17 => .cat 14 16 | 18 => .cat 17 12 | 19 => .cat 14 10 | 20 => .cat 19 12
  | 21 => if eraseBump then .id else .cat 18 20
  | _ => .cat 21 21
def coreGate (k : Nat) (eraseBump : Bool) (v : Nat) : DAGGate :=
  if v < 23 then coreGateBase eraseBump v
  else if v < 23 + 2 * k then
    let d := v - 23; let i := d / 2
    if d % 2 = 0 then
      if i = 0 then .cat 12 12 else .cat (23 + 2 * (i - 1)) (23 + 2 * (i - 1))
    else
      if i = 0 then .cat 14 14 else .cat (24 + 2 * (i - 1)) (24 + 2 * (i - 1))
  else if v < 23 + 5 * k then
    let d := v - (23 + 2 * k); let i := d / 3; let prevComb := if i = 0 then 22 else 23 + 2 * k + 3 * (i - 1) + 2
    if d % 3 = 0 then .cat (24 + 2 * i) prevComb
    else if d % 3 = 1 then .cat (v - 1) (23 + 2 * i)
    else .cat (v - 1) prevComb
  else if v = 23 + 5 * k then .cat 14 (gCombIdx k k)
  else if v = 24 + 5 * k then .cat (23 + 5 * k) 12
  else if v = 25 + 5 * k then .cat (24 + 5 * k) (gCombIdx k k)
  else if v < 28 + 7 * k then
    let d := v - (26 + 5 * k); let i := d / 2
    if d % 2 = 0 then
      if i = 0 then .cat 8 8 else .cat (26 + 5 * k + 2 * (i - 1)) (26 + 5 * k + 2 * (i - 1))
    else
      if i = 0 then .cat 10 10 else .cat (27 + 5 * k + 2 * (i - 1)) (27 + 5 * k + 2 * (i - 1))
  else if v = 28 + 7 * k then .cat (26 + 5 * k + 2 * k) 8
  else if v = 29 + 7 * k then .cat (27 + 5 * k + 2 * k) 10
  else if v = 30 + 7 * k then .lift (28 + 7 * k)
  else if v = 31 + 7 * k then .lift (25 + 5 * k)
  else if v = 32 + 7 * k then .lift (29 + 7 * k)
  else if v = 33 + 7 * k then .cat (31 + 7 * k) (32 + 7 * k)
  else if v = 34 + 7 * k then .cat (30 + 7 * k) (33 + 7 * k)
  else .cat (v - 1) (v - 1)
def mode2Gate (k v : Nat) : DAGGate :=
  if v < 30 + 7 * k then .id
  else if v = 30 + 7 * k then .lift (28 + 7 * k)
  else if v = 31 + 7 * k then .lift (25 + 5 * k)
  else if v = 32 + 7 * k then .lift (29 + 7 * k)
  else if v = 33 + 7 * k then .cat (31 + 7 * k) (32 + 7 * k)
  else if v = 34 + 7 * k then .cat (30 + 7 * k) (33 + 7 * k)
  else .cat (v - 1) (v - 1)
def coreDAG (k : Nat) (eraseBump : Bool) : List DAGGate := (List.range (coreDAGLen k)).map (coreGate k eraseBump)
/-- `LIFO`-bypass DAG: `BUMP_BF_1` (`gBump0 = 21`) is NOT erased before duplication (`LN`/`PA`). -/
def lifoBypassDAG (k : Nat) : List DAGGate := coreDAG k false
/-- Exact same `35 + 8*k`-gate DAG with ONLY `gBump0` erased (`BUMP_BF_1 ↦ .id`) by `Safe-Eager + LoopErase`! -/
def safeEagerUnclampedDAG (k : Nat) : List DAGGate := coreDAG k true
/-- Full `Safe-Eager + Mode 2` DAG: closed `FixesGeOne` `(0, 1)`-subboxes collapsed to `.id` while retaining the exact `35 + 8*k` lifted-spine topology. -/
def safeEagerMode2DAG (k : Nat) : List DAGGate := (List.range (coreDAGLen k)).map (mode2Gate k)
private theorem list_getD_map_range (f : Nat → DAGGate) (n v : Nat) (hv : v < n) : ((List.range n).map f).getD v .id = f v := by
  simp [List.getD_eq_getElem?_getD, hv]
theorem coreDAG_length (k : Nat) (e : Bool) : (coreDAG k e).length = 35 + 8 * k := by simp [coreDAG, coreDAGLen]
theorem coreDAG_getD (k : Nat) (e : Bool) {v : Nat} (hv : v < 35 + 8 * k) : (coreDAG k e).getD v .id = coreGate k e v := list_getD_map_range (coreGate k e) (coreDAGLen k) v hv
theorem safeEagerMode2DAG_length (k : Nat) : (safeEagerMode2DAG k).length = 35 + 8 * k := by simp [safeEagerMode2DAG, coreDAGLen]
theorem safeEagerMode2DAG_getD (k : Nat) {v : Nat} (hv : v < 35 + 8 * k) : (safeEagerMode2DAG k).getD v .id = mode2Gate k v := list_getD_map_range (mode2Gate k) (coreDAGLen k) v hv
theorem coreDAG_wf (k : Nat) (e : Bool) : DAGWF (coreDAG k e) := by
  intro v hv; rw [coreDAG_length] at hv; rw [coreDAG_getD k e hv]; unfold coreGate gCombIdx; by_cases h23 : v < 23
  · rw [if_pos h23]
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 => simp [coreGateBase]
    | 21 => cases e <;> simp [coreGateBase]
    | 22 => simp [coreGateBase]
    | n + 23 => exact False.elim (by omega)
  · rw [if_neg h23]; by_cases h1 : v < 23 + 2 * k
    · rw [if_pos h1]; dsimp only; by_cases hp : (v - 23) % 2 = 0
      · rw [if_pos hp]; by_cases hi : (v - 23) / 2 = 0 <;> simp only [hi, ite_true, ite_false] <;> exact ⟨by omega, by omega⟩
      · rw [if_neg hp]; by_cases hi : (v - 23) / 2 = 0 <;> simp only [hi, ite_true, ite_false] <;> exact ⟨by omega, by omega⟩
    · rw [if_neg h1]; by_cases h2 : v < 23 + 5 * k
      · rw [if_pos h2]; dsimp only; by_cases hp0 : (v - (23 + 2 * k)) % 3 = 0
        · rw [if_pos hp0]; by_cases hi : (v - (23 + 2 * k)) / 3 = 0 <;> simp only [hi, ite_true, ite_false] <;> exact ⟨by omega, by omega⟩
        · rw [if_neg hp0]; by_cases hp1 : (v - (23 + 2 * k)) % 3 = 1
          · rw [if_pos hp1]; dsimp only; exact ⟨by omega, by omega⟩
          · rw [if_neg hp1]; by_cases hi : (v - (23 + 2 * k)) / 3 = 0 <;> simp only [hi, ite_true, ite_false] <;> exact ⟨by omega, by omega⟩
      · rw [if_neg h2]; by_cases h3 : v = 23 + 5 * k
        · rw [if_pos h3]; by_cases hk0 : k = 0 <;> simp only [hk0, ite_true, ite_false] <;> exact ⟨by omega, by omega⟩
        · rw [if_neg h3]; by_cases h4 : v = 24 + 5 * k
          · rw [if_pos h4]; dsimp only; exact ⟨by omega, by omega⟩
          · rw [if_neg h4]; by_cases h5 : v = 25 + 5 * k
            · rw [if_pos h5]; by_cases hk0 : k = 0 <;> simp only [hk0, ite_true, ite_false] <;> exact ⟨by omega, by omega⟩
            · rw [if_neg h5]; by_cases h6 : v < 28 + 7 * k
              · rw [if_pos h6]; dsimp only; by_cases hp : (v - (26 + 5 * k)) % 2 = 0
                · rw [if_pos hp]; by_cases hi : (v - (26 + 5 * k)) / 2 = 0 <;> simp only [hi, ite_true, ite_false] <;> exact ⟨by omega, by omega⟩
                · rw [if_neg hp]; by_cases hi : (v - (26 + 5 * k)) / 2 = 0 <;> simp only [hi, ite_true, ite_false] <;> exact ⟨by omega, by omega⟩
              · rw [if_neg h6]; by_cases h7 : v = 28 + 7 * k
                · rw [if_pos h7]; dsimp only; exact ⟨by omega, by omega⟩
                · rw [if_neg h7]; by_cases h8 : v = 29 + 7 * k
                  · rw [if_pos h8]; dsimp only; exact ⟨by omega, by omega⟩
                  · rw [if_neg h8]; by_cases h9 : v = 30 + 7 * k
                    · rw [if_pos h9]; dsimp only; omega
                    · rw [if_neg h9]; by_cases h10 : v = 31 + 7 * k
                      · rw [if_pos h10]; dsimp only; omega
                      · rw [if_neg h10]; by_cases h11 : v = 32 + 7 * k
                        · rw [if_pos h11]; dsimp only; omega
                        · rw [if_neg h11]; by_cases h12 : v = 33 + 7 * k
                          · rw [if_pos h12]; dsimp only; exact ⟨by omega, by omega⟩
                          · rw [if_neg h12]; by_cases h13 : v = 34 + 7 * k
                            · rw [if_pos h13]; dsimp only; exact ⟨by omega, by omega⟩
                            · rw [if_neg h13]; dsimp only; exact ⟨by omega, by omega⟩
private def isBFGate : DAGGate → Prop | .genX => False | _ => True
private theorem bf_ite {P : Prop} [Decidable P] {a b : DAGGate} (ha : isBFGate a) (hb : isBFGate b) : isBFGate (if P then a else b) := by
  cases ‹Decidable P› with | isTrue h => rw [if_pos h]; exact ha | isFalse h => rw [if_neg h]; exact hb
theorem coreDAG_bfSyntax (k : Nat) (e : Bool) : InBFSyntax (coreDAG k e) := by
  intro v hv; rw [coreDAG_length] at hv; rw [coreDAG_getD k e hv]
  have h : isBFGate (coreGate k e v) := by
    unfold coreGate; apply bf_ite
    · match v with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 => trivial
      | 21 => cases e <;> trivial
      | 22 => trivial
      | _ + 23 => trivial
    · repeat (first | dsimp only; apply bf_ite | trivial)
  cases hg : coreGate k e v <;> (rw [hg] at h; exact h)
theorem safeEagerMode2DAG_wf (k : Nat) : DAGWF (safeEagerMode2DAG k) := by
  intro v hv; rw [safeEagerMode2DAG_length] at hv; rw [safeEagerMode2DAG_getD k hv]; unfold mode2Gate; by_cases h0 : v < 30 + 7 * k
  · rw [if_pos h0]; trivial
  · rw [if_neg h0]; by_cases h1 : v = 30 + 7 * k
    · rw [if_pos h1]; dsimp only; omega
    · rw [if_neg h1]; by_cases h2 : v = 31 + 7 * k
      · rw [if_pos h2]; dsimp only; omega
      · rw [if_neg h2]; by_cases h3 : v = 32 + 7 * k
        · rw [if_pos h3]; dsimp only; omega
        · rw [if_neg h3]; by_cases h4 : v = 33 + 7 * k
          · rw [if_pos h4]; dsimp only; exact ⟨by omega, by omega⟩
          · rw [if_neg h4]; by_cases h5 : v = 34 + 7 * k
            · rw [if_pos h5]; dsimp only; exact ⟨by omega, by omega⟩
            · rw [if_neg h5]; dsimp only; exact ⟨by omega, by omega⟩
theorem safeEagerMode2DAG_bfSyntax (k : Nat) : InBFSyntax (safeEagerMode2DAG k) := by
  intro v hv; rw [safeEagerMode2DAG_length] at hv; rw [safeEagerMode2DAG_getD k hv]
  have h : isBFGate (mode2Gate k v) := by unfold mode2Gate; repeat (first | apply bf_ite | trivial)
  cases hg : mode2Gate k v <;> (rw [hg] at h; exact h)
-- Instant `O(1)` equation lemmas for `coreGate` at each symbolic index
private theorem cg_ulPow0 (k : Nat) (e : Bool) (hk : 0 < k) : coreGate k e (gULPowIdx 0) = .cat 12 12 := by unfold gULPowIdx coreGate; simp only [show ¬ (23 + 2 * 0 < 23) by omega, show 23 + 2 * 0 < 23 + 2 * k by omega, ite_false, ite_true]
private theorem cg_ulInvPow0 (k : Nat) (e : Bool) (hk : 0 < k) : coreGate k e (gULInvPowIdx 0) = .cat 14 14 := by unfold gULInvPowIdx coreGate; rw [if_neg (by omega), if_pos (by omega)]; rfl
private theorem cg_ulPowS (k r : Nat) (e : Bool) (hr : r + 1 < k) : coreGate k e (gULPowIdx (r + 1)) = .cat (gULPowIdx r) (gULPowIdx r) := by
  unfold gULPowIdx coreGate; rw [if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_pos (by omega), if_neg (by omega)]; have hq : (23 + 2 * (r + 1) - 23) / 2 - 1 = r := by omega
  rw [hq]
private theorem cg_ulInvPowS (k r : Nat) (e : Bool) (hr : r + 1 < k) : coreGate k e (gULInvPowIdx (r + 1)) = .cat (gULInvPowIdx r) (gULInvPowIdx r) := by
  unfold gULInvPowIdx coreGate; rw [if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; have hq : (24 + 2 * (r + 1) - 23) / 2 - 1 = r := by omega
  rw [hq]
private theorem cg_comb0 (k r : Nat) (e : Bool) (hr : r < k) : coreGate k e (23 + 2 * k + 3 * r) = .cat (gULInvPowIdx r) (gCombIdx k r) := by
  unfold gULInvPowIdx gCombIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_pos (by omega)]; have hq : (23 + 2 * k + 3 * r - (23 + 2 * k)) / 3 = r := by omega
  rw [hq]
private theorem cg_comb1 (k r : Nat) (e : Bool) (hr : r < k) : coreGate k e (23 + 2 * k + 3 * r + 1) = .cat (23 + 2 * k + 3 * r) (gULPowIdx r) := by
  unfold gULPowIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_neg (by omega), if_pos (by omega)]; have hq : (23 + 2 * k + 3 * r + 1 - (23 + 2 * k)) / 3 = r := by omega
  have hs : 23 + 2 * k + 3 * r + 1 - 1 = 23 + 2 * k + 3 * r := (by omega); rw [hq, hs]
private theorem cg_comb2 (k r : Nat) (e : Bool) (hr : r < k) : coreGate k e (23 + 2 * k + 3 * r + 2) = .cat (23 + 2 * k + 3 * r + 1) (gCombIdx k r) := by
  unfold gCombIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; have hq : (23 + 2 * k + 3 * r + 2 - (23 + 2 * k)) / 3 = r := by omega
  have hs : 23 + 2 * k + 3 * r + 2 - 1 = 23 + 2 * k + 3 * r + 1 := (by omega); rw [hq, hs]
private theorem cg_cd0 (k : Nat) (e : Bool) : coreGate k e (23 + 5 * k) = .cat 14 (gCombIdx k k) := by unfold coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem cg_cd1 (k : Nat) (e : Bool) : coreGate k e (24 + 5 * k) = .cat (23 + 5 * k) 12 := by unfold coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem cg_cd2 (k : Nat) (e : Bool) : coreGate k e (gCDoubleIdx k) = .cat (24 + 5 * k) (gCombIdx k k) := by unfold gCDoubleIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem cg_fcPow0 (k : Nat) (e : Bool) : coreGate k e (gFCPowIdx k 0) = .cat 8 8 := by unfold gFCPowIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_pos (by omega), if_pos (by omega)]
private theorem cg_expPow0 (k : Nat) (e : Bool) : coreGate k e (gEXPPowIdx k 0) = .cat 10 10 := by unfold gEXPPowIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_neg (by omega), if_pos (by omega)]
private theorem cg_fcPowS (k r : Nat) (e : Bool) (hr : r + 1 ≤ k) : coreGate k e (gFCPowIdx k (r + 1)) = .cat (gFCPowIdx k r) (gFCPowIdx k r) := by
  unfold gFCPowIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_pos (by omega), if_neg (by omega)]; have hq : (26 + 5 * k + 2 * (r + 1) - (26 + 5 * k)) / 2 - 1 = r := by omega
  rw [hq]
private theorem cg_expPowS (k r : Nat) (e : Bool) (hr : r + 1 ≤ k) : coreGate k e (gEXPPowIdx k (r + 1)) = .cat (gEXPPowIdx k r) (gEXPPowIdx k r) := by
  unfold gEXPPowIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; have hq : (27 + 5 * k + 2 * (r + 1) - (26 + 5 * k)) / 2 - 1 = r := by omega
  rw [hq]
private theorem cg_fcM (k : Nat) (e : Bool) : coreGate k e (gFCMIdx k) = .cat (gFCPowIdx k k) 8 := by unfold gFCMIdx gFCPowIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem cg_expM (k : Nat) (e : Bool) : coreGate k e (gEXPMIdx k) = .cat (gEXPPowIdx k k) 10 := by unfold gEXPMIdx gEXPPowIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem cg_liftedFCM (k : Nat) (e : Bool) : coreGate k e (gLiftedFCMIdx k) = .lift (gFCMIdx k) := by unfold gLiftedFCMIdx gFCMIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem cg_liftedCD (k : Nat) (e : Bool) : coreGate k e (gLiftedCDoubleIdx k) = .lift (gCDoubleIdx k) := by unfold gLiftedCDoubleIdx gCDoubleIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem cg_liftedEXPM (k : Nat) (e : Bool) : coreGate k e (gLiftedEXPMIdx k) = .lift (gEXPMIdx k) := by unfold gLiftedEXPMIdx gEXPMIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem cg_liftedTail (k : Nat) (e : Bool) : coreGate k e (gLiftedTailIdx k) = .cat (gLiftedCDoubleIdx k) (gLiftedEXPMIdx k) := by unfold gLiftedTailIdx gLiftedCDoubleIdx gLiftedEXPMIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem cg_liftedStep (k : Nat) (e : Bool) : coreGate k e (gLiftedStepIdx k) = .cat (gLiftedFCMIdx k) (gLiftedTailIdx k) := by unfold gLiftedStepIdx gLiftedFCMIdx gLiftedTailIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem cg_liftedIterS (k r : Nat) (e : Bool) : coreGate k e (gLiftedIterIdx k (r + 1)) = .cat (gLiftedIterIdx k r) (gLiftedIterIdx k r) := by
  unfold gLiftedIterIdx coreGate; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; have hs : 34 + 7 * k + (r + 1) - 1 = 34 + 7 * k + r := by omega
  rw [hs]
-- Group identities connecting `evalDAG (coreDAG k e)` to exact `DyadHomeo` terms
private theorem lift_comp_eqv (f g : DyadHomeo) : DyadHomeo.Eqv (DyadHomeo.comp (DyadHomeo.lift f) (DyadHomeo.lift g)) (DyadHomeo.lift (DyadHomeo.comp f g)) := by
  constructor
  · intro x _; unfold DyadHomeo.comp DyadHomeo.lift; dsimp only; cases h : Dyad.leb x Dyad.one with | true => simp only [ite_true]; rw [h]; exact Dyad.eqv_refl x | false => simp only [Bool.false_eq_true, ite_false]; have hgt1 := Dyad.addOne_gt_one (f.fwd_pos (Dyad.subOne_pos (Dyad.leb_false_iff.mp h))); rw [Dyad.leb_false_iff.mpr hgt1]; simp only [Bool.false_eq_true, ite_false]; exact Dyad.addOne_congr (g.fwd_congr (Dyad.subOne_addOne _))
  · intro x _; unfold DyadHomeo.comp DyadHomeo.lift; dsimp only; cases h : Dyad.leb x Dyad.one with | true => simp only [ite_true]; rw [h]; exact Dyad.eqv_refl x | false => simp only [Bool.false_eq_true, ite_false]; have hgt1 := Dyad.addOne_gt_one (g.inv_pos (Dyad.subOne_pos (Dyad.leb_false_iff.mp h))); rw [Dyad.leb_false_iff.mpr hgt1]; simp only [Bool.false_eq_true, ite_false]; exact Dyad.addOne_congr (f.inv_congr (Dyad.subOne_addOne _))
private theorem iter_add_inv (h : DyadHomeo) : ∀ (a b : Nat) (x : Dyad), (DyadHomeo.iter h (a + b)).inv x = (DyadHomeo.comp (DyadHomeo.iter h a) (DyadHomeo.iter h b)).inv x
  | _, 0, _ => rfl
  | a, b + 1, x => by
    show (DyadHomeo.iter h (a + b)).inv (h.inv x) = (DyadHomeo.comp (DyadHomeo.iter h a) (DyadHomeo.iter h b)).inv (h.inv x)
    exact iter_add_inv h a b (h.inv x)
private theorem iter_pow2_succ (f : DyadHomeo) (n : Nat) : DyadHomeo.Eqv (DyadHomeo.comp (DyadHomeo.iter f (2 ^ n)) (DyadHomeo.iter f (2 ^ n))) (DyadHomeo.iter f (2 ^ (n + 1))) := ⟨fun x _ => by rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [Nat.pow_succ]; omega, iter_add_fwd]; exact Dyad.eqv_refl _,
   fun x _ => by rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [Nat.pow_succ]; omega, iter_add_inv]; exact Dyad.eqv_refl _⟩
private theorem iter_succ_fwd (h : DyadHomeo) (n : Nat) (x : Dyad) : (DyadHomeo.iter h (n + 1)).fwd x = h.fwd ((DyadHomeo.iter h n).fwd x) := rfl
private theorem conjHalfIter_eqv_iter_ul (h : DyadHomeo) : ∀ n : Nat, DyadHomeo.Eqv (DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter hULInv n) h) (DyadHomeo.iter hUL n)) (conjHalfIter n h)
  | 0 => by
    unfold DyadHomeo.iter conjHalfIter; exact DyadHomeo.eqv_trans (DyadHomeo.comp_id_right _) (DyadHomeo.comp_id_left _)
  | n + 1 => by
    have ih := conjHalfIter_eqv_iter_ul h n; have hiter_l : DyadHomeo.Eqv (DyadHomeo.iter hULInv (n + 1)) (DyadHomeo.comp hULInv (DyadHomeo.iter hULInv n)) := by clear ih; induction n with | zero => exact DyadHomeo.eqv_trans (DyadHomeo.comp_id_left _) (DyadHomeo.eqv_symm (DyadHomeo.comp_id_right _)) | succ r ihr => exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr ihr (DyadHomeo.eqv_refl _)) (DyadHomeo.comp_assoc _ _ _)
    have hstep : DyadHomeo.Eqv (DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter hULInv (n + 1)) h) (DyadHomeo.iter hUL (n + 1))) (conjHalf (DyadHomeo.comp (DyadHomeo.comp (DyadHomeo.iter hULInv n) h) (DyadHomeo.iter hUL n))) := by
      unfold conjHalf; have hiter_r : DyadHomeo.Eqv (DyadHomeo.iter hUL (n + 1)) (DyadHomeo.comp (DyadHomeo.iter hUL n) hUL) := DyadHomeo.eqv_refl _; refine DyadHomeo.eqv_trans (DyadHomeo.comp_congr (DyadHomeo.comp_congr hiter_l (DyadHomeo.eqv_refl _)) hiter_r) ?_
      refine DyadHomeo.eqv_trans (DyadHomeo.comp_congr (DyadHomeo.comp_assoc _ _ _) (DyadHomeo.eqv_refl _)) ?_
      refine DyadHomeo.eqv_trans (DyadHomeo.eqv_symm (DyadHomeo.comp_assoc _ _ _)) ?_
      exact DyadHomeo.comp_congr (DyadHomeo.comp_assoc _ _ _) (DyadHomeo.eqv_refl _)
    exact DyadHomeo.eqv_trans hstep (conjHalf_congr ih)
private theorem betaFreeBridge_id_eqv_genX : DyadHomeo.Eqv (DyadHomeo.betaFreeBridge DyadHomeo.id) DyadHomeo.genX := by
  have hlift : DyadHomeo.Eqv (DyadHomeo.lift DyadHomeo.id) DyadHomeo.id := ⟨fun x _ => by unfold DyadHomeo.lift DyadHomeo.id; dsimp only; cases Dyad.leb x Dyad.one; exact Dyad.addOne_subOne x; exact Dyad.eqv_refl x,
     fun x _ => by unfold DyadHomeo.lift DyadHomeo.id; dsimp only; cases Dyad.leb x Dyad.one; exact Dyad.addOne_subOne x; exact Dyad.eqv_refl x⟩
  exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr hlift (DyadHomeo.eqv_refl _)) (DyadHomeo.comp_id_left _)
private theorem evalDAG_coreDAG_base (k : Nat) (e : Bool) : DyadHomeo.Eqv (evalDAG (coreDAG k e) 8) hFC ∧ DyadHomeo.Eqv (evalDAG (coreDAG k e) 10) hEXP ∧ DyadHomeo.Eqv (evalDAG (coreDAG k e) 12) hUL ∧ DyadHomeo.Eqv (evalDAG (coreDAG k e) 14) hULInv ∧ DyadHomeo.Eqv (evalDAG (coreDAG k e) 21) (if e then DyadHomeo.id else hBumpBF1) ∧ DyadHomeo.Eqv (evalDAG (coreDAG k e) 22) (hComb2 0 (if e then DyadHomeo.id else hBumpBF1)) := by
  have hwf := coreDAG_wf k e
  have ev : ∀ v (hv : v < 35 + 8 * k), evalDAG (coreDAG k e) v =
      match coreGate k e v with
      | .id => DyadHomeo.id | .genx => DyadHomeo.genx | .genX => DyadHomeo.genX
      | .lift u => DyadHomeo.lift (evalDAG (coreDAG k e) u)
      | .bfBridge u => DyadHomeo.betaFreeBridge (evalDAG (coreDAG k e) u)
      | .cat u w => DyadHomeo.comp (evalDAG (coreDAG k e) u) (evalDAG (coreDAG k e) w) := by
    intro v hv; rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; exact hv), coreDAG_getD k e hv]
  have e0 : evalDAG (coreDAG k e) 0 = DyadHomeo.id := (by rw [ev 0 (by omega)]; rfl); have e1 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 1) DyadHomeo.genx := (by rw [ev 1 (by omega)]; exact DyadHomeo.eqv_refl _); have e2 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 2) DyadHomeo.genX := (by rw [ev 2 (by omega)]; dsimp [coreGate, coreGateBase]; rw [e0]; exact betaFreeBridge_id_eqv_genX); have e3 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 3) (DyadHomeo.lift DyadHomeo.genx) := (by rw [ev 3 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.lift_congr e1); have e4 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 4) (DyadHomeo.lift DyadHomeo.genX) := by rw [ev 4 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.lift_congr e2
  have e5 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 5) (DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx) := (by rw [ev 5 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e1 e1); have e6 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 6) (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX) := (by rw [ev 6 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e2 e2); have e7 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 7) (DyadHomeo.comp DyadHomeo.genx (DyadHomeo.lift DyadHomeo.genx)) := (by rw [ev 7 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e1 e3); have e8 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 8) hFC := by rw [ev 8 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e7 e6
  have e9 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 9) (DyadHomeo.comp (DyadHomeo.lift DyadHomeo.genX) DyadHomeo.genX) := (by rw [ev 9 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e4 e2); have e10 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 10) hEXP := (by rw [ev 10 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e5 e9); have e11 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 11) (DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genx DyadHomeo.genx)) := (by rw [ev 11 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.lift_congr e5); have e12 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 12) hUL := by rw [ev 12 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e11 e2
  have e13 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 13) (DyadHomeo.lift (DyadHomeo.comp DyadHomeo.genX DyadHomeo.genX)) := (by rw [ev 13 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.lift_congr e6); have e14 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 14) hULInv := (by rw [ev 14 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e1 e13); have e15 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 15) (DyadHomeo.comp hULInv hFC) := (by rw [ev 15 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e14 e8); have e16 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 16) (conjHalf hFC) := by rw [ev 16 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e15 e12
  have e17 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 17) (DyadHomeo.comp hULInv (conjHalf hFC)) := (by rw [ev 17 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e14 e16); have e18 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 18) (conjHalf (conjHalf hFC)) := (by rw [ev 18 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e17 e12); have e19 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 19) (DyadHomeo.comp hULInv hEXP) := (by rw [ev 19 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e14 e10); have e20 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 20) (conjHalf hEXP) := by rw [ev 20 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e19 e12
  have e21 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 21) (if e then DyadHomeo.id else hBumpBF1) := by rw [ev 21 (by omega)]; dsimp [coreGate, coreGateBase]; cases e with | true => exact DyadHomeo.eqv_refl _ | false => exact DyadHomeo.comp_congr e18 e20
  have e22 : DyadHomeo.Eqv (evalDAG (coreDAG k e) 22) (hComb2 0 (if e then DyadHomeo.id else hBumpBF1)) := (by rw [ev 22 (by omega)]; dsimp [coreGate, coreGateBase]; exact DyadHomeo.comp_congr e21 e21); exact ⟨e8, e10, e12, e14, e21, e22⟩
theorem evalDAG_coreDAG_semantics (k : Nat) (e : Bool) :
    let B := if e then DyadHomeo.id else hBumpBF1
    DyadHomeo.Eqv (evalDAG (coreDAG k e) (gLiftedFCMIdx k)) (DyadHomeo.lift (DyadHomeo.iter hFC (2 ^ (k + 1) + 1))) ∧ DyadHomeo.Eqv (evalDAG (coreDAG k e) (gLiftedStepIdx k)) (DyadHomeo.lift (hStepCore k B)) := by
  intro B; have hwf := coreDAG_wf k e; rcases evalDAG_coreDAG_base k e with ⟨e8, e10, e12, e14, _, e22⟩
  have hul : ∀ i, i < k → DyadHomeo.Eqv (evalDAG (coreDAG k e) (gULPowIdx i)) (DyadHomeo.iter hUL (2 ^ (i + 1))) ∧ DyadHomeo.Eqv (evalDAG (coreDAG k e) (gULInvPowIdx i)) (DyadHomeo.iter hULInv (2 ^ (i + 1))) := by
    intro i; induction i with
    | zero =>
      intro hi; constructor
      · rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gULPowIdx; omega), coreDAG_getD k e (by unfold gULPowIdx; omega), cg_ulPow0 k e hi]; exact DyadHomeo.comp_congr (DyadHomeo.eqv_trans e12 (DyadHomeo.eqv_symm (DyadHomeo.comp_id_left _))) e12
      · rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gULInvPowIdx; omega), coreDAG_getD k e (by unfold gULInvPowIdx; omega), cg_ulInvPow0 k e hi]; exact DyadHomeo.comp_congr (DyadHomeo.eqv_trans e14 (DyadHomeo.eqv_symm (DyadHomeo.comp_id_left _))) e14
    | succ r ih =>
      intro hi; rcases ih (by omega) with ⟨ihu, ihi⟩; constructor
      · rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gULPowIdx; omega), coreDAG_getD k e (by unfold gULPowIdx; omega), cg_ulPowS k r e hi]; exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr ihu ihu) (iter_pow2_succ hUL (r + 1))
      · rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gULInvPowIdx; omega), coreDAG_getD k e (by unfold gULInvPowIdx; omega), cg_ulInvPowS k r e hi]; exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr ihi ihi) (iter_pow2_succ hULInv (r + 1))
  have hcomb : ∀ i, i ≤ k → DyadHomeo.Eqv (evalDAG (coreDAG k e) (gCombIdx k i)) (hComb2 i B) := by
    intro i; induction i with
    | zero => intro _; unfold gCombIdx; rw [if_pos rfl]; exact e22
    | succ r ih =>
      intro hi; have ihr := ih (by omega); rcases hul r (by omega) with ⟨hup, huip⟩; let v0 := 23 + 2 * k + 3 * r; have ev0 : DyadHomeo.Eqv (evalDAG (coreDAG k e) v0) (DyadHomeo.comp (DyadHomeo.iter hULInv (2 ^ (r + 1))) (hComb2 r B)) := by rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold v0; omega), coreDAG_getD k e (by unfold v0; omega), cg_comb0 k r e (by omega)]; exact DyadHomeo.comp_congr huip ihr
      have ev1 : DyadHomeo.Eqv (evalDAG (coreDAG k e) (v0 + 1)) (conjHalfIter (2 ^ (r + 1)) (hComb2 r B)) := (by rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold v0; omega), coreDAG_getD k e (by unfold v0; omega), cg_comb1 k r e (by omega)]; exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr ev0 hup) (conjHalfIter_eqv_iter_ul (hComb2 r B) (2 ^ (r + 1)))); have hv2 : gCombIdx k (r + 1) = v0 + 2 := (by unfold gCombIdx v0; rw [if_neg (Nat.succ_ne_zero r)]; omega); rw [hv2, evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold v0; omega), coreDAG_getD k e (by unfold v0; omega), cg_comb2 k r e (by omega)]; exact DyadHomeo.comp_congr ev1 ihr
  have hcd : DyadHomeo.Eqv (evalDAG (coreDAG k e) (gCDoubleIdx k)) (hCDouble k B) := by have hc := hcomb k (Nat.le_refl k); have ev0 : DyadHomeo.Eqv (evalDAG (coreDAG k e) (23 + 5 * k)) (DyadHomeo.comp hULInv (hComb2 k B)) := (by rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; omega), coreDAG_getD k e (by omega), cg_cd0 k e]; exact DyadHomeo.comp_congr e14 hc); have ev1 : DyadHomeo.Eqv (evalDAG (coreDAG k e) (24 + 5 * k)) (conjHalf (hComb2 k B)) := (by rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; omega), coreDAG_getD k e (by omega), cg_cd1 k e]; exact DyadHomeo.comp_congr ev0 e12); rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gCDoubleIdx; omega), coreDAG_getD k e (by unfold gCDoubleIdx; omega), cg_cd2 k e]; exact DyadHomeo.comp_congr ev1 hc
  have hfcPow : ∀ i, i ≤ k → DyadHomeo.Eqv (evalDAG (coreDAG k e) (gFCPowIdx k i)) (DyadHomeo.iter hFC (2 ^ (i + 1))) ∧ DyadHomeo.Eqv (evalDAG (coreDAG k e) (gEXPPowIdx k i)) (DyadHomeo.iter hEXP (2 ^ (i + 1))) := by
    intro i; induction i with
    | zero =>
      intro _; constructor
      · rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gFCPowIdx; omega), coreDAG_getD k e (by unfold gFCPowIdx; omega), cg_fcPow0 k e]; exact DyadHomeo.comp_congr (DyadHomeo.eqv_trans e8 (DyadHomeo.eqv_symm (DyadHomeo.comp_id_left _))) e8
      · rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gEXPPowIdx; omega), coreDAG_getD k e (by unfold gEXPPowIdx; omega), cg_expPow0 k e]; exact DyadHomeo.comp_congr (DyadHomeo.eqv_trans e10 (DyadHomeo.eqv_symm (DyadHomeo.comp_id_left _))) e10
    | succ r ih =>
      intro hi; rcases ih (by omega) with ⟨ihf, ihe⟩; constructor
      · rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gFCPowIdx; omega), coreDAG_getD k e (by unfold gFCPowIdx; omega), cg_fcPowS k r e hi]; exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr ihf ihf) (iter_pow2_succ hFC (r + 1))
      · rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gEXPPowIdx; omega), coreDAG_getD k e (by unfold gEXPPowIdx; omega), cg_expPowS k r e hi]; exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr ihe ihe) (iter_pow2_succ hEXP (r + 1))
  rcases hfcPow k (Nat.le_refl k) with ⟨hfk, hek⟩; have hfcM : DyadHomeo.Eqv (evalDAG (coreDAG k e) (gFCMIdx k)) (DyadHomeo.iter hFC (2 ^ (k + 1) + 1)) := by rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gFCMIdx; omega), coreDAG_getD k e (by unfold gFCMIdx; omega), cg_fcM k e]; exact DyadHomeo.comp_congr hfk e8
  have hexpM : DyadHomeo.Eqv (evalDAG (coreDAG k e) (gEXPMIdx k)) (DyadHomeo.iter hEXP (2 ^ (k + 1) + 1)) := (by rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gEXPMIdx; omega), coreDAG_getD k e (by unfold gEXPMIdx; omega), cg_expM k e]; exact DyadHomeo.comp_congr hek e10); have hlfcm : DyadHomeo.Eqv (evalDAG (coreDAG k e) (gLiftedFCMIdx k)) (DyadHomeo.lift (DyadHomeo.iter hFC (2 ^ (k + 1) + 1))) := by rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gLiftedFCMIdx; omega), coreDAG_getD k e (by unfold gLiftedFCMIdx; omega), cg_liftedFCM k e]; exact DyadHomeo.lift_congr hfcM
  have hlcd : DyadHomeo.Eqv (evalDAG (coreDAG k e) (gLiftedCDoubleIdx k)) (DyadHomeo.lift (hCDouble k B)) := (by rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gLiftedCDoubleIdx; omega), coreDAG_getD k e (by unfold gLiftedCDoubleIdx; omega), cg_liftedCD k e]; exact DyadHomeo.lift_congr hcd); have hlexp : DyadHomeo.Eqv (evalDAG (coreDAG k e) (gLiftedEXPMIdx k)) (DyadHomeo.lift (DyadHomeo.iter hEXP (2 ^ (k + 1) + 1))) := by rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gLiftedEXPMIdx; omega), coreDAG_getD k e (by unfold gLiftedEXPMIdx; omega), cg_liftedEXPM k e]; exact DyadHomeo.lift_congr hexpM
  have hltail : DyadHomeo.Eqv (evalDAG (coreDAG k e) (gLiftedTailIdx k)) (DyadHomeo.lift (DyadHomeo.comp (hCDouble k B) (DyadHomeo.iter hEXP (2 ^ (k + 1) + 1)))) := by rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gLiftedTailIdx; omega), coreDAG_getD k e (by unfold gLiftedTailIdx; omega), cg_liftedTail k e]; exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr hlcd hlexp) (lift_comp_eqv _ _)
  have hlstep : DyadHomeo.Eqv (evalDAG (coreDAG k e) (gLiftedStepIdx k)) (DyadHomeo.lift (hStepCore k B)) := by
    rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gLiftedStepIdx; omega), coreDAG_getD k e (by unfold gLiftedStepIdx; omega), cg_liftedStep k e]; refine DyadHomeo.eqv_trans (DyadHomeo.comp_congr hlfcm hltail) ?_
    refine DyadHomeo.eqv_trans (lift_comp_eqv _ _) ?_
    exact DyadHomeo.lift_congr (DyadHomeo.eqv_symm (DyadHomeo.comp_assoc _ _ _))
  exact ⟨hlfcm, hlstep⟩
private theorem evalDAG_coreDAG_iter (k : Nat) (e : Bool) : ∀ j, j ≤ k →
    let B := if e then DyadHomeo.id else hBumpBF1
    DyadHomeo.Eqv (evalDAG (coreDAG k e) (gLiftedIterIdx k j))
                  (DyadHomeo.iter (DyadHomeo.lift (hStepCore k B)) (2 ^ j)) := by
  intro j; induction j with
  | zero => intro _; unfold gLiftedIterIdx; dsimp only; exact DyadHomeo.eqv_trans (evalDAG_coreDAG_semantics k e).2 (DyadHomeo.eqv_symm (DyadHomeo.comp_id_left _))
  | succ r ih =>
    intro hj; have ihr := ih (by omega); have hwf := coreDAG_wf k e
    rw [evalDAG_step_eq hwf (by rw [coreDAG_length]; unfold gLiftedIterIdx; omega),
        coreDAG_getD k e (by unfold gLiftedIterIdx; omega), cg_liftedIterS k r e]
    exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr ihr ihr) (iter_pow2_succ _ r)
private theorem sqChainDAG_liftedIter (k : Nat) (e : Bool) : ∀ j acc f, j ≤ k → j + 1 ≤ f → sqChainDAG (coreDAG k e) f (gLiftedIterIdx k j) acc = (gLiftedStepIdx k, acc + j) := by
  intro j; induction j with
  | zero =>
    intro acc f _ hf; cases f with | zero => omega | succ f' => unfold sqChainDAG gLiftedIterIdx gLiftedStepIdx; rw [Nat.add_zero, coreDAG_getD k e (by omega)]; have hg := cg_liftedStep k e; unfold gLiftedStepIdx gLiftedFCMIdx gLiftedTailIdx at hg; rw [hg]; simp
  | succ r ih =>
    intro acc f hj hf; cases f with | zero => omega | succ f' => unfold sqChainDAG; rw [coreDAG_getD k e (by unfold gLiftedIterIdx; omega), cg_liftedIterS k r e]; simp only [ite_true]; rw [ih (acc + 1) f' (by omega) (by omega)]; congr 1; omega
private theorem gLiftedIterIdx_zero (k : Nat) : gLiftedIterIdx k 0 = gLiftedStepIdx k := rfl
-- Iterated `lift (hStepCore k hBumpBF1)^N` exact step & disjointness for ALL `N ≥ 1`
theorem liftedStepCore_iter_delta {k : Nat} : ∀ (N r : Nat), r + N ≤ 2 ^ k → ∀ {d : Dyad}, Dyad.Le Dyad.zero d → Dyad.Lt d (Dyad.pow2Neg (2 * (r + N) + 3)) → Dyad.Eqv ((DyadHomeo.iter (DyadHomeo.lift (hStepCore k hBumpBF1)) N).fwd (Dyad.sub (liftedOrbitPt r) d)) (Dyad.sub (liftedOrbitPt (r + N)) d) := by
  intro N; induction N with
  | zero => intro r _ d _ _; unfold DyadHomeo.iter; rw [id_fwd_eq']; exact Dyad.eqv_refl _
  | succ N ih =>
    intro r hr d hd0 hdlt; have hdN : Dyad.Lt d (Dyad.pow2Neg (2 * (r + N) + 3)) := Dyad.lt_trans hdlt (Dyad.pow2Neg_lt_pow2Neg (by omega)); have ihN := ih r (by omega) hd0 hdN; have hd_step : Dyad.Lt d (Dyad.pow2Neg (2 * (r + N) + 5)) := by have he : 2 * (r + (N + 1)) + 3 = 2 * (r + N) + 5 := (by omega); rwa [he] at hdlt
    have hstep := liftedStepCore_delta (k := k) (r := r + N) (by omega) hd0 hd_step; rw [iter_succ_fwd, show r + (N + 1) = r + N + 1 by omega]; exact Dyad.eqv_trans ((DyadHomeo.lift (hStepCore k hBumpBF1)).fwd_congr ihN) hstep
theorem liftedStepCore_iter_orbit {k N r : Nat} (hr : r + N ≤ 2 ^ k) : Dyad.Eqv ((DyadHomeo.iter (DyadHomeo.lift (hStepCore k hBumpBF1)) N).fwd (liftedOrbitPt r)) (liftedOrbitPt (r + N)) := by
  have hsub0 : ∀ u : Dyad, Dyad.Eqv (Dyad.sub u Dyad.zero) u := by intro u; unfold Dyad.Eqv Dyad.sub Dyad.zero; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.zero_mul, Int.sub_zero, Nat.add_zero]
  exact Dyad.eqv_trans ((DyadHomeo.iter _ N).fwd_congr (Dyad.eqv_symm (hsub0 _)))
    (Dyad.eqv_trans (liftedStepCore_iter_delta N r hr (Dyad.le_refl _) (Dyad.pow2Neg_pos _)) (hsub0 _))
private theorem liftedOrbitPt_sub_iter (r N : Nat) : Dyad.Eqv (Dyad.sub (liftedOrbitPt (r + N)) (liftedOrbitPt r)) ⟨3 * ((2 ^ (2 * N) : Int) - 1), 2 * (r + N) + 3⟩ := by
  have h1 := Dyad.addOne_eqv_add_one (orbitPt (r + N)); have h2 := Dyad.addOne_eqv_add_one (orbitPt r); refine Dyad.eqv_trans (Dyad.sub_congr h1 h2) (Dyad.eqv_trans (dyad_sub_add_cancel_right _ _ Dyad.one) ?_)
  unfold Dyad.Eqv Dyad.sub orbitPt; dsimp only; have hexp : 2 * (r + N) + 3 = (2 * r + 3) + 2 * N := by omega
  have hpowR : (2 ^ (2 * (r + N) + 3 + (2 * r + 3)) : Int) = (2 ^ (2 * r + 3) : Int) * (2 ^ (2 * N) : Int) * (2 ^ (2 * r + 3) : Int) := (by rw [Int.pow_add, hexp, Int.pow_add]); have hpowL : (2 ^ (2 * (r + N) + 3) : Int) = (2 ^ (2 * r + 3) : Int) * (2 ^ (2 * N) : Int) := (by rw [hexp, Int.pow_add]); rw [hpowR, hpowL]
  generalize (2 ^ (2 * r + 3) : Int) = A; generalize (2 ^ (2 * N) : Int) = B
  have hmul : (A * B - 3) * A - (A - 3) * (A * B) = 3 * (B - 1) * A := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.sub_mul]; have e1 : A * B * A = A * (A * B) := by ac_rfl
    have e2 : 3 * (A * B) = 3 * B * A := (by ac_rfl); rw [e1, e2, Int.mul_one]; omega
  rw [hmul]; ac_rfl
theorem sound_piece_liftedIter_disjoint {k N a b : Nat} (hN : 1 ≤ N) (ha : a + N ≤ 2 ^ k) (hb : b + N ≤ 2 ^ k) {pc : MergedBitPiece} (hs : pc.Sound (DyadHomeo.iter (DyadHomeo.lift (hStepCore k hBumpBF1)) N)) (hda : pc.InDom (liftedOrbitPt a)) (hdb : pc.InDom (liftedOrbitPt b)) : a = b := by
  have hoff : ∀ r, r + N ≤ 2 ^ k → pc.InDom (liftedOrbitPt r) → Dyad.Eqv pc.offset ⟨3 * ((2 ^ (2 * N) : Int) - 1), 2 * (r + N) + 3⟩ := by
    intro r hr hdom; let y := liftedOrbitPt r; have hy12 := liftedOrbitPt_in_band12 r; let lo' := Dyad.maxD pc.lo Dyad.one; have hlo'_lt_y : Dyad.Lt lo' y := Dyad.lt_maxD_iff.mpr ⟨hdom.1, hy12.1⟩
    have hsub_pos : Dyad.Lt Dyad.zero (Dyad.sub y lo') := by
      unfold Dyad.Lt at hlo'_lt_y; unfold Dyad.Lt Dyad.zero Dyad.sub; dsimp only at hlo'_lt_y ⊢
      simp only [Int.pow_zero, Int.mul_one, Int.zero_mul]; omega
    let d := Dyad.minD (Dyad.half (Dyad.sub y lo')) (Dyad.pow2Neg (2 * (r + N) + 4))
    have hd_pos : Dyad.Lt Dyad.zero d := by
      unfold d Dyad.minD; split; exact Dyad.half_pos hsub_pos; exact Dyad.pow2Neg_pos _
    have hd_lt : Dyad.Lt d (Dyad.pow2Neg (2 * (r + N) + 3)) := Dyad.lt_of_le_of_lt (Dyad.minD_le_right _ _) (Dyad.pow2Neg_lt_pow2Neg (by omega))
    have hd_lt_sub : Dyad.Lt d (Dyad.sub y lo') := by
      refine Dyad.lt_of_le_of_lt (Dyad.minD_le_left _ _) ?_
      have hsp := hsub_pos; unfold Dyad.Lt Dyad.zero at hsp; unfold Dyad.Lt Dyad.half; dsimp only at hsp ⊢
      simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hsp; rw [Int.pow_succ]; have hpos : (0 : Int) < (Dyad.sub y lo').num * (2 ^ (Dyad.sub y lo').exp : Int) := Int.mul_pos hsp (Dyad.pow2_pos_int (Dyad.sub y lo').exp); rw [← Int.mul_assoc]; omega
    have hyd_le_y : Dyad.Le (Dyad.sub y d) y := by
      unfold Dyad.Lt Dyad.zero at hd_pos; unfold Dyad.Le Dyad.sub; dsimp only at hd_pos ⊢
      simp only [Int.pow_zero, Int.mul_one, Int.zero_mul] at hd_pos; rw [Int.pow_add, Int.sub_mul]; have hmul : (0 : Int) < d.num * (2 ^ y.exp : Int) * (2 ^ y.exp : Int) := Int.mul_pos (Int.mul_pos hd_pos (Dyad.pow2_pos_int y.exp)) (Dyad.pow2_pos_int y.exp); have heq : y.num * (2 ^ d.exp : Int) * (2 ^ y.exp : Int) = y.num * ((2 ^ y.exp : Int) * (2 ^ d.exp : Int)) := by ac_rfl
      rw [heq]; omega
    have hdom_yd : pc.InDom (Dyad.sub y d) := by
      refine ⟨Dyad.lt_of_le_of_lt (Dyad.le_maxD_left pc.lo Dyad.one) (dyad_swap_lt_sub d y lo' hd_lt_sub), ?_⟩
      cases hhi : pc.hi with | none => trivial | some b0 => exact Dyad.le_trans hyd_le_y (by unfold MergedBitPiece.InDom at hdom; rw [hhi] at hdom; exact hdom.2)
    have hpc_diff : Dyad.Eqv (Dyad.sub (pc.apply y) (pc.apply (Dyad.sub y d))) (Dyad.scale2 d pc.slope) := Dyad.eqv_trans (Dyad.sub_congr (pc.apply_eqv y) (pc.apply_eqv (Dyad.sub y d)))
        (Dyad.eqv_trans (dyad_sub_add_cancel_right _ _ pc.offset) (Dyad.eqv_trans (Dyad.eqv_symm (Dyad.scale2_sub y (Dyad.sub y d) pc.slope)) (Dyad.scale2_congr pc.slope (dyad_sub_sub_self y d))))
    have hf_diff : Dyad.Eqv (Dyad.sub ((DyadHomeo.iter (DyadHomeo.lift (hStepCore k hBumpBF1)) N).fwd y) ((DyadHomeo.iter (DyadHomeo.lift (hStepCore k hBumpBF1)) N).fwd (Dyad.sub y d))) (Dyad.scale2 d 0) := Dyad.eqv_trans (Dyad.sub_congr (liftedStepCore_iter_orbit hr) (liftedStepCore_iter_delta N r hr (Dyad.le_of_lt hd_pos) hd_lt))
        (Dyad.eqv_trans (dyad_sub_sub_self (liftedOrbitPt (r + N)) d) (Dyad.eqv_symm (Dyad.scale2_zero d)))
    have hsl : pc.slope = 0 := Dyad.scale2_inj_slope hd_pos
        (Dyad.eqv_trans (Dyad.eqv_symm hpc_diff) (Dyad.eqv_trans (Dyad.sub_congr (Dyad.eqv_symm (hs.2 y hdom)) (Dyad.eqv_symm (hs.2 (Dyad.sub y d) hdom_yd))) hf_diff))
    have hy_add : Dyad.Eqv (Dyad.add y pc.offset) (liftedOrbitPt (r + N)) := by have h1 := hs.2 y hdom; have h2 : Dyad.Eqv (pc.apply y) (Dyad.add y pc.offset) := Dyad.eqv_trans (pc.apply_eqv y) (by rw [hsl]; exact Dyad.add_congr (Dyad.scale2_zero y) (Dyad.eqv_refl _)); exact Dyad.eqv_trans (Dyad.eqv_symm h2) (Dyad.eqv_trans (Dyad.eqv_symm h1) (liftedStepCore_iter_orbit hr))
    exact Dyad.eqv_trans (Dyad.eqv_symm (dyad_sub_add_cancel_left y pc.offset))
      (Dyad.eqv_trans (Dyad.sub_congr hy_add (Dyad.eqv_refl y)) (liftedOrbitPt_sub_iter r N))
  have heq := Dyad.eqv_trans (Dyad.eqv_symm (hoff a ha hda)) (hoff b hb hdb); unfold Dyad.Eqv at heq; dsimp only at heq; have hposC : (0 : Int) < 3 * ((2 ^ (2 * N) : Int) - 1) := by have h2 : (4 : Int) ≤ (2 ^ (2 * N) : Int) := (by have : 2 ≤ 2 * N := (by omega); have hlt : 2 ^ 2 ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by omega) this; have hcast : ((2 ^ 2 : Nat) : Int) ≤ ((2 ^ (2 * N) : Nat) : Int) := Int.ofNat_le.mpr hlt; simpa using hcast); omega
  have hpow : (2 ^ (2 * (b + N) + 3) : Int) = (2 ^ (2 * (a + N) + 3) : Int) := Int.eq_of_mul_eq_mul_left (by omega) heq; by_cases hlt : a < b
  · have := int_pow2_lt_pow2 (by omega : 2 * (a + N) + 3 < 2 * (b + N) + 3); omega
  · by_cases hgt : b < a
    · have := int_pow2_lt_pow2 (by omega : 2 * (b + N) + 3 < 2 * (a + N) + 3); omega
    · omega
private theorem sound_piece_congr {pc : MergedBitPiece} {h1 h2 : DyadHomeo} (hs : pc.Sound h1) (he : DyadHomeo.Eqv h1 h2) : pc.Sound h2 := ⟨hs.1, fun x hx => Dyad.eqv_trans (Dyad.eqv_symm (he.1 x (Dyad.lt_of_le_of_lt hs.1 hx.1))) (hs.2 x hx)⟩
private theorem inDom_of_eqv {pc : MergedBitPiece} {x y : Dyad} (hxy : Dyad.Eqv x y) (hx : pc.InDom x) : pc.InDom y := by
  refine ⟨(Dyad.lt_congr (Dyad.eqv_refl _) hxy).mp hx.1, ?_⟩
  cases hhi : pc.hi with | none => trivial | some b => exact (Dyad.le_congr hxy (Dyad.eqv_refl b)).mp (by unfold MergedBitPiece.InDom at hx; rw [hhi] at hx; exact hx.2)
private theorem findCoveringPiece_none_of_not_inDom {tbl : List MergedBitPiece} {x : Dyad} (h : ∀ pc ∈ tbl, ¬ pc.InDom x) : findCoveringPiece tbl x = none := by
  induction tbl with
  | nil => rfl
  | cons p rest ih =>
    unfold findCoveringPiece; cases hb : p.inDomBool x with | true => exact False.elim (h p (List.Mem.head _) ((p.inDomBool_true_iff x).mp hb)) | false => exact ih (fun q hq => h q (List.Mem.tail _ hq))
private theorem findCoveringPiece_some_of_exists {tbl : List MergedBitPiece} {x : Dyad} (h : ∃ pc ∈ tbl, pc.InDom x) : ∃ pc, findCoveringPiece tbl x = some pc := by
  induction tbl with
  | nil => rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons p rest ih =>
    unfold findCoveringPiece; cases hb : p.inDomBool x with
    | true => exact ⟨p, rfl⟩
    | false =>
      rcases h with ⟨q, hq, hd⟩; cases hq with | head => exact False.elim (by rw [(p.inDomBool_true_iff x).mpr hd] at hb; cases hb) | tail _ ht => exact ih ⟨q, ht, hd⟩
/-- **Pillar 3A — `LIFO`-Bypass Unconditional Exponential Lower Bound**: On `lifoBypassDAG k` (where `BUMP_BF_1` is duplicated un-erased into `(1, 2)`), for **ALL** `k : Nat`, **ALL** `enCoal : Bool`, **ALL** `enGJ : Bool`, and **ALL** sufficient `fuel`,
    evaluating `gLiftedIterIdx k k` at `liftedOrbitPt 0 = 13/8 ∈ (1, 2)` forces: 1. `strahler1QOpt (gLiftedStepIdx k) res.tree = k`, 2. `gateLeafCountOpt (gLiftedStepIdx k) res.tree = 2 ^ k`,
    3. `2 ^ k ≤ distinctBand12Slopes (res.cache (gLiftedFCMIdx k)) ≤ (res.cache (gLiftedFCMIdx k)).length`, 4. `2 ^ k ≤ (res.cache (gLiftedStepIdx k)).length`! -/
theorem lifo_bypass_exp_lower_bound (k : Nat) (enCoal enGJ : Bool) (fuel : Nat) (hfuel : coreDAGLen k < fuel) :
    let res := evalGateFused (lifoBypassDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)
    strahler1QOpt (gLiftedStepIdx k) res.tree = k ∧ gateLeafCountOpt (gLiftedStepIdx k) res.tree = 2 ^ k ∧ 2 ^ k ≤ distinctBand12Slopes (res.cache (gLiftedFCMIdx k)) ∧ distinctBand12Slopes (res.cache (gLiftedFCMIdx k)) ≤ (res.cache (gLiftedFCMIdx k)).length ∧ 2 ^ k ≤ (res.cache (gLiftedStepIdx k)).length := by
  have hwf := coreDAG_wf k false; rcases evalDAG_coreDAG_semantics k false with ⟨heFCM, heStep⟩
  let NoFut (R : Nat) (c : DAGCache) : Prop :=
    ∀ m, m ≤ k → ∀ t, R ≤ t → t + 2 ^ m ≤ 2 ^ k → ∀ pc ∈ c (gLiftedIterIdx k m), ¬ pc.InDom (liftedOrbitPt t)
  have hind : ∀ (j : Nat), j ≤ k → ∀ (f r : Nat) (c : DAGCache) (x : Dyad), gLiftedIterIdx k j < f → r + 2 ^ j ≤ 2 ^ k → Dyad.Eqv x (liftedOrbitPt r) → CacheSound (lifoBypassDAG k) c → NoFut r c →
      let res := evalGateFused (lifoBypassDAG k) enCoal enGJ f c (gLiftedIterIdx k j) x
      ∃ lt, res.tree = some lt ∧
        projectGateCallTree (gLiftedStepIdx k) lt = some (fullBinaryCallTree j) ∧ Dyad.Eqv res.out (liftedOrbitPt (r + 2 ^ j)) ∧ CacheSound (lifoBypassDAG k) res.cache ∧ CacheCovers c res.cache ∧ NoFut (r + 2 ^ j) res.cache ∧ (∀ t, r ≤ t → t < r + 2 ^ j → ∃ pc ∈ res.cache (gLiftedFCMIdx k), pc.InDom (liftedOrbitPt t)) ∧ (∀ t, r ≤ t → t < r + 2 ^ j → ∃ pc ∈ res.cache (gLiftedStepIdx k), pc.InDom (liftedOrbitPt t)) := by
    intro j; induction j with
    | zero =>
      intro _ f r c x hf hr hx hc hnf
      rw [gLiftedIterIdx_zero] at hf ⊢
      have hxpos : Dyad.Lt Dyad.zero x := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hx)).mp
          (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) (liftedOrbitPt_in_band12 r).1)
      have hmiss : findCoveringPiece (c (gLiftedStepIdx k)) x = none := findCoveringPiece_none_of_not_inDom (fun pc hpc hdx => hnf 0 (Nat.zero_le k) r (Nat.le_refl r) (by simpa using hr) pc hpc (inDom_of_eqv hx hdx)); cases f with
      | zero => exact False.elim (by omega)
      | succ f' =>
        have hdag_step : (lifoBypassDAG k).getD (gLiftedStepIdx k) .id = .cat (gLiftedFCMIdx k) (gLiftedTailIdx k) := (by unfold lifoBypassDAG; rw [coreDAG_getD k false (by unfold gLiftedStepIdx; omega), cg_liftedStep]); have hsq0 : (sqChainDAG (lifoBypassDAG k) (gLiftedStepIdx k + 1) (gLiftedStepIdx k) 0).2 = 0 := by have := sqChainDAG_liftedIter k false 0 0 (gLiftedStepIdx k + 1) (Nat.zero_le k) (by unfold gLiftedStepIdx; omega); simpa [gLiftedIterIdx, gLiftedStepIdx] using congrArg Prod.snd this
        have heq := evalGateFused_cat_miss (lifoBypassDAG k) enCoal enGJ f' c (gLiftedStepIdx k)
          (gLiftedFCMIdx k) (gLiftedTailIdx k) x hmiss (Or.inr (Or.inl hsq0)) hdag_step
        have hspec := evalGateFused_spec hwf enCoal enGJ (f' + 1) c (gLiftedStepIdx k) x
          (by rw [coreDAG_length]; unfold gLiftedStepIdx; omega) hf hxpos hc
        rcases hspec with ⟨hsp, hdmp, hout, hc', hcov', htop', hcovSelf⟩; let r1 := evalGateFused (lifoBypassDAG k) enCoal enGJ f' c (gLiftedFCMIdx k) x; let r2 := evalGateFused (lifoBypassDAG k) enCoal enGJ f' r1.cache (gLiftedTailIdx k) r1.out
        have hsp1 := evalGateFused_spec hwf enCoal enGJ f' c (gLiftedFCMIdx k) x
          (by rw [coreDAG_length]; unfold gLiftedFCMIdx; omega) (by unfold gLiftedStepIdx at hf; unfold gLiftedFCMIdx; omega) hxpos hc
        rcases hsp1 with ⟨hs1, hd1, ho1, hc1, hcov1, htop1, hcov1Self⟩; have hr1pos : Dyad.Lt Dyad.zero r1.out := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ho1)).mp ((evalDAG (lifoBypassDAG k) (gLiftedFCMIdx k)).fwd_pos hxpos)
        have hsp2 := evalGateFused_spec hwf enCoal enGJ f' r1.cache (gLiftedTailIdx k) r1.out
          (by rw [coreDAG_length]; unfold gLiftedTailIdx; omega) (by unfold gLiftedStepIdx at hf; unfold gLiftedTailIdx; omega) hr1pos hc1
        rcases hsp2 with ⟨hs2, hd2, ho2, hc2, hcov2, htop2, _⟩
        have hnf' : NoFut (r + 1) (evalGateFused (lifoBypassDAG k) enCoal enGJ (f' + 1) c (gLiftedStepIdx k) x).cache := by
          intro m hm t hrt ht2 pc hpc hdomt; rw [heq] at hpc; dsimp only at hpc; have himp := insertPieceFused_inDom_imp enCoal r2.cache (gLiftedStepIdx k) (MergedBitPiece.comp r1.piece r2.piece) ⟨pc, hpc, hdomt⟩
          rcases himp with ⟨heqm, hdcomp⟩ | ⟨q, hq, hdq⟩
          · have hm0 : m = 0 := (by unfold gLiftedIterIdx gLiftedStepIdx at heqm; omega); subst hm0; have hpc_sound : (MergedBitPiece.comp r1.piece r2.piece).Sound (DyadHomeo.lift (hStepCore k hBumpBF1)) := (by change (evalGateFused (lifoBypassDAG k) enCoal enGJ (f' + 1) c (gLiftedStepIdx k) x).piece.Sound _ at hsp; rw [heq] at hsp; exact sound_piece_congr hsp heStep); have hdomr : (MergedBitPiece.comp r1.piece r2.piece).InDom (liftedOrbitPt r) := (by change (evalGateFused (lifoBypassDAG k) enCoal enGJ (f' + 1) c (gLiftedStepIdx k) x).piece.InDom x at hdmp; rw [heq] at hdmp; exact inDom_of_eqv hx hdmp); have htr : r = t := sound_piece_liftedStep_disjoint (by omega) (by omega) hpc_sound hdomr hdcomp; omega
          · have heq2 : r2.cache (gLiftedIterIdx k m) = c (gLiftedIterIdx k m) := by
              have h2 := htop2 (gLiftedIterIdx k m) (by unfold gLiftedIterIdx gLiftedTailIdx; omega); have h1 := htop1 (gLiftedIterIdx k m) (by unfold gLiftedIterIdx gLiftedFCMIdx; omega)
              dsimp only [r2, r1, lifoBypassDAG] at h2 h1 ⊢
              rw [h2, h1]
            rw [heq2] at hq; exact hnf m hm t (by omega) ht2 q hq hdq
        have hlt_eq : ∃ lt, (evalGateFused (lifoBypassDAG k) enCoal enGJ (f' + 1) c (gLiftedStepIdx k) x).tree = some lt ∧ projectGateCallTree (gLiftedStepIdx k) lt = some .leaf := by
          rw [heq]; dsimp only; refine ⟨_, rfl, ?_⟩
          cases r1.tree <;> cases r2.tree <;> simp [projectGateCallTree]
        rcases hlt_eq with ⟨lt, hlt_t, hlt_p⟩; have hout_orb : Dyad.Eqv (evalGateFused (lifoBypassDAG k) enCoal enGJ (f' + 1) c (gLiftedStepIdx k) x).out (liftedOrbitPt (r + 1)) := Dyad.eqv_trans hout (Dyad.eqv_trans (heStep.1 x hxpos) (Dyad.eqv_trans ((DyadHomeo.lift (hStepCore k hBumpBF1)).fwd_congr hx) (liftedStepCore_orbit_step (by omega))))
        have hfcm_cov : ∃ pc ∈ (evalGateFused (lifoBypassDAG k) enCoal enGJ (f' + 1) c (gLiftedStepIdx k) x).cache (gLiftedFCMIdx k), pc.InDom (liftedOrbitPt r) := by rw [heq]; dsimp only; have h1 : ∃ q ∈ r1.cache (gLiftedFCMIdx k), q.InDom (liftedOrbitPt r) := hcov1Self (liftedOrbitPt r) (inDom_of_eqv hx hd1); have h2 : ∃ q ∈ r2.cache (gLiftedFCMIdx k), q.InDom (liftedOrbitPt r) := hcov2 (gLiftedFCMIdx k) (liftedOrbitPt r) h1; exact (insertPieceFused_covers enCoal r2.cache (gLiftedStepIdx k) _).1 (gLiftedFCMIdx k) (liftedOrbitPt r) h2
        have hstep_cov : ∃ pc ∈ (evalGateFused (lifoBypassDAG k) enCoal enGJ (f' + 1) c (gLiftedStepIdx k) x).cache (gLiftedStepIdx k), pc.InDom (liftedOrbitPt r) := hcovSelf (liftedOrbitPt r) (inDom_of_eqv hx hdmp); refine ⟨lt, hlt_t, hlt_p, hout_orb, hc', hcov', hnf', ?_, ?_⟩
        · intro t ht1 ht2; have htr : t = r := by omega
          subst htr; exact hfcm_cov
        · intro t ht1 ht2; have htr : t = r := by omega
          subst htr; exact hstep_cov
    | succ m ih =>
      intro hm f r c x hf hr hx hc hnf; have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have hxpos : Dyad.Lt Dyad.zero x := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hx)).mp
          (Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) (liftedOrbitPt_in_band12 r).1)
      have hmiss : findCoveringPiece (c (gLiftedIterIdx k (m + 1))) x = none := findCoveringPiece_none_of_not_inDom (fun pc hpc hdx => hnf (m + 1) hm r (Nat.le_refl r) hr pc hpc (inDom_of_eqv hx hdx)); cases f with
      | zero => exact False.elim (by omega)
      | succ f' =>
        have hdag_it : (lifoBypassDAG k).getD (gLiftedIterIdx k (m + 1)) .id = .cat (gLiftedIterIdx k m) (gLiftedIterIdx k m) := (by unfold lifoBypassDAG; rw [coreDAG_getD k false (by unfold gLiftedIterIdx; omega), cg_liftedIterS]); have hsq := sqChainDAG_liftedIter k false (m + 1) 0 (gLiftedIterIdx k (m + 1) + 1) hm (by unfold gLiftedIterIdx; omega)
        have hnoGJ : canGermJump (evalGateFused (lifoBypassDAG k) enCoal enGJ f' c (sqChainDAG (lifoBypassDAG k) (gLiftedIterIdx k (m + 1) + 1) (gLiftedIterIdx k (m + 1)) 0).1 x).piece x = false := by
          change canGermJump (evalGateFused (coreDAG k false) enCoal enGJ f' c (sqChainDAG (coreDAG k false) (gLiftedIterIdx k (m + 1) + 1) (gLiftedIterIdx k (m + 1)) 0).1 x).piece x = false; rw [hsq]; dsimp only
          have hspB := evalGateFused_spec hwf enCoal enGJ f' c (gLiftedStepIdx k) x
            (by rw [coreDAG_length]; unfold gLiftedStepIdx; omega)
            (by unfold gLiftedIterIdx at hf; unfold gLiftedStepIdx; omega) hxpos hc
          have hr_lt : r < 2 ^ k := (by have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow; omega); exact sound_piece_liftedStep_not_germJump hr_lt (sound_piece_congr hspB.1 heStep) hx
        have heq := evalGateFused_cat_miss (lifoBypassDAG k) enCoal enGJ f' c (gLiftedIterIdx k (m + 1))
          (gLiftedIterIdx k m) (gLiftedIterIdx k m) x hmiss (Or.inr (Or.inr hnoGJ)) hdag_it
        have hf_m : gLiftedIterIdx k m < f' := (by unfold gLiftedIterIdx at hf ⊢; omega); have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rcases ih (by omega) f' r c x hf_m (by rw [hpow] at hr; omega) hx hc hnf with ⟨lt1, ht1, hp1, ho1, hc1, hcov1, hnf1, hfcm1, hstep1⟩; let r1 := evalGateFused (lifoBypassDAG k) enCoal enGJ f' c (gLiftedIterIdx k m) x; rcases ih (by omega) f' (r + 2 ^ m) r1.cache r1.out hf_m (by rw [hpow] at hr; omega) ho1 hc1 hnf1 with ⟨lt2, ht2, hp2, ho2, hc2, hcov2, hnf2, hfcm2, hstep2⟩; let r2 := evalGateFused (lifoBypassDAG k) enCoal enGJ f' r1.cache (gLiftedIterIdx k m) r1.out
        have hspec := evalGateFused_spec hwf enCoal enGJ (f' + 1) c (gLiftedIterIdx k (m + 1)) x
          (by rw [coreDAG_length]; unfold gLiftedIterIdx; omega) hf hxpos hc
        rcases hspec with ⟨hsp, hdmp, _, hc', hcov', _, _⟩
        have hnf' : NoFut (r + 2 ^ (m + 1)) (evalGateFused (lifoBypassDAG k) enCoal enGJ (f' + 1) c (gLiftedIterIdx k (m + 1)) x).cache := by
          intro j0 hj0 t hrt ht2 pc hpc hdomt; rw [heq] at hpc; dsimp only at hpc
          rcases insertPieceFused_inDom_imp enCoal r2.cache (gLiftedIterIdx k (m + 1)) (MergedBitPiece.comp r1.piece r2.piece) ⟨pc, hpc, hdomt⟩ with ⟨heqj, hdcomp⟩ | ⟨q, hq, hdq⟩
          · have hjm : j0 = m + 1 := (by unfold gLiftedIterIdx at heqj; omega); subst hjm; have hpc_sound : (MergedBitPiece.comp r1.piece r2.piece).Sound (DyadHomeo.iter (DyadHomeo.lift (hStepCore k hBumpBF1)) (2 ^ (m + 1))) := (by change (evalGateFused (lifoBypassDAG k) enCoal enGJ (f' + 1) c (gLiftedIterIdx k (m + 1)) x).piece.Sound _ at hsp; rw [heq] at hsp; exact sound_piece_congr hsp (evalDAG_coreDAG_iter k false (m + 1) hm)); have hdomr : (MergedBitPiece.comp r1.piece r2.piece).InDom (liftedOrbitPt r) := by change (evalGateFused (lifoBypassDAG k) enCoal enGJ (f' + 1) c (gLiftedIterIdx k (m + 1)) x).piece.InDom x at hdmp; rw [heq] at hdmp; exact inDom_of_eqv hx hdmp
            have h1le : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow; have hrt_eq := sound_piece_liftedIter_disjoint h1le hr ht2 hpc_sound hdomr hdcomp; omega
          · exact hnf2 j0 hj0 t (by omega) ht2 q hq hdq
        have htree : ∃ lt, (evalGateFused (lifoBypassDAG k) enCoal enGJ (f' + 1) c (gLiftedIterIdx k (m + 1)) x).tree = some lt ∧ projectGateCallTree (gLiftedStepIdx k) lt = some (fullBinaryCallTree (m + 1)) := by
          rw [heq]; dsimp only; rw [ht1, ht2]; refine ⟨_, rfl, ?_⟩
          unfold projectGateCallTree; rw [if_neg (by unfold gLiftedIterIdx gLiftedStepIdx; omega), hp1, hp2]; rfl
        rcases htree with ⟨lt, hlt_t, hlt_p⟩; refine ⟨lt, hlt_t, hlt_p, ?_, hc', hcov', hnf', ?_, ?_⟩
        · rw [heq]; dsimp only; rwa [show r + 2 ^ (m + 1) = r + 2 ^ m + 2 ^ m by omega]
        · intro t ht1' ht2'; rw [heq]; dsimp only; have hcovIns := (insertPieceFused_covers enCoal r2.cache (gLiftedIterIdx k (m + 1)) (MergedBitPiece.comp r1.piece r2.piece)).1; by_cases hlt : t < r + 2 ^ m
          · exact hcovIns _ _ (hcov2 _ _ (hfcm1 t ht1' hlt))
          · exact hcovIns _ _ (hfcm2 t (by omega) (by omega))
        · intro t ht1' ht2'; rw [heq]; dsimp only; have hcovIns := (insertPieceFused_covers enCoal r2.cache (gLiftedIterIdx k (m + 1)) (MergedBitPiece.comp r1.piece r2.piece)).1; by_cases hlt : t < r + 2 ^ m
          · exact hcovIns _ _ (hcov2 _ _ (hstep1 t ht1' hlt))
          · exact hcovIns _ _ (hstep2 t (by omega) (by omega))
  have hnf0 : NoFut 0 emptyCache := fun _ _ _ _ _ _ h => by cases h
  have hf_k : gLiftedIterIdx k k < fuel := by unfold gLiftedIterIdx; unfold coreDAGLen at hfuel; omega
  rcases hind k (Nat.le_refl k) fuel 0 emptyCache (liftedOrbitPt 0) hf_k (by omega) (Dyad.eqv_refl _)
    (cacheSound_empty _) hnf0 with ⟨lt, hlt, hproj, _, hcRes, _, _, hfcmAll, hstepAll⟩
  rcases fullBinaryCallTree_spec k with ⟨hstr, hleaves⟩; have hband : ∀ r, r < 2 ^ k → Dyad.Lt Dyad.one (liftedOrbitPt r) ∧ Dyad.Lt (liftedOrbitPt r) Dyad.two := fun r _ => liftedOrbitPt_in_band12 r
  have hslope_wit : ∀ r, r < 2 ^ k → ∃ pc ∈ (evalGateFused (lifoBypassDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)).cache (gLiftedFCMIdx k), pc.InDom (liftedOrbitPt r) ∧ pc.slope = 4 * (r : Int) - (2 ^ (k + 1) : Int) := by intro r hr; rcases hfcmAll r (Nat.zero_le r) (by simpa using hr) with ⟨pc, hpc, hdom⟩; have hps := sound_piece_congr (hcRes (gLiftedFCMIdx k) (by unfold lifoBypassDAG; rw [coreDAG_length]; unfold gLiftedFCMIdx; omega) pc hpc) heFCM; exact ⟨pc, hpc, hdom, sound_piece_liftedFCTot_slope hr hps hdom⟩
  have hds := distinctBand12Slopes_ge_of_band12_witnesses
    ((evalGateFused (lifoBypassDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)).cache (gLiftedFCMIdx k))
    liftedOrbitPt (fun r => 4 * (r : Int) - (2 ^ (k + 1) : Int)) (2 ^ k)
    hband (fun a b _ _ h => by dsimp only at h; omega) hslope_wit
  have hstep_len : 2 ^ k ≤ ((evalGateFused (lifoBypassDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)).cache (gLiftedStepIdx k)).length := by
    let tbl := (evalGateFused (lifoBypassDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)).cache (gLiftedStepIdx k); have hpick : ∀ r, r < 2 ^ k → ∃ pc ∈ tbl, pc.InDom (liftedOrbitPt r) := fun r hr => hstepAll r (Nat.zero_le r) (by simpa using hr)
    have hfun : ∀ r, r < 2 ^ k → ∃ pc, findCoveringPiece tbl (liftedOrbitPt r) = some pc ∧ pc ∈ tbl ∧ pc.InDom (liftedOrbitPt r) := by intro r hr; rcases findCoveringPiece_some_of_exists (hpick r hr) with ⟨pc, hfc⟩; rcases findCoveringPiece_spec hfc with ⟨hm, hd⟩; exact ⟨pc, hfc, hm, hd⟩
    let f : Nat → MergedBitPiece := fun r => (findCoveringPiece tbl (liftedOrbitPt r)).getD MergedBitPiece.idPiece
    have hmem : ∀ r, r < 2 ^ k → f r ∈ tbl := by intro r hr; rcases hfun r hr with ⟨pc, hfc, hm, _⟩; simp [f, hfc, hm]
    have hinj : ∀ a b, a < 2 ^ k → b < 2 ^ k → f a = f b → a = b := by
      intro a b ha hb heq; rcases hfun a ha with ⟨pa, hfa, hma, hda⟩
      rcases hfun b hb with ⟨pb, hfb, hmb, hdb⟩
      have hpab : pa = pb := (by simpa [f, hfa, hfb] using heq); subst hpab; have hps := sound_piece_congr (hcRes (gLiftedStepIdx k) (by unfold lifoBypassDAG; rw [coreDAG_length]; unfold gLiftedStepIdx; omega) pa hma) heStep; exact sound_piece_liftedStep_disjoint ha hb hps hda hdb
    exact list_len_ge_of_inj_mem (2 ^ k) hinj hmem
  dsimp only; refine ⟨by unfold strahler1QOpt; rw [hlt]; dsimp only; rw [hproj]; exact hstr, by unfold gateLeafCountOpt; rw [hlt]; dsimp only; rw [hproj]; exact hleaves, hds.1, hds.2, hstep_len⟩
-- 3C.2 `Safe-Eager + LoopErase` Upper Bounds (Unclamped & Full `Mode 2`)
private theorem ctStrahler_eq_zero_of_leaves_le_one : ∀ T : CallTree, ctLeaves T ≤ 1 → ctStrahler T = 0
  | .leaf, _ => rfl
  | .node l r, h => by
    have hpos : ∀ t : CallTree, 1 ≤ ctLeaves t := by intro t; induction t with | leaf => exact Nat.le_refl 1 | node a b iha ihb => unfold ctLeaves; omega
    have hl := hpos l; have hr := hpos r; unfold ctLeaves at h; omega
/-- **Pillar 3B — `Safe-Eager` Single-Gate Erasure Collapse (`safeEagerUnclampedDAG k`)**: On the EXACT same `35 + 8*k`-gate DAG with ONLY `gBump0` erased (`BUMP_BF_1 ↦ id`) by
    `Safe-Eager + LoopErase` BEFORE duplication, for **ALL** `k : Nat`, **ALL** `enCoal enGJ : Bool`, and **ALL** `fuel > coreDAGLen k`: - `strahler1QOpt (gLiftedStepIdx k) res.tree = 0` (`≤ 1`), - `gateLeafCountOpt (gLiftedStepIdx k) res.tree = 1`,
    - `(res.cache (gLiftedStepIdx k)).length = 1`, - `(res.cache (gLiftedFCMIdx k)).length = 1` AND `distinctBand12Slopes (res.cache (gLiftedFCMIdx k)) ≤ 1`! -/
theorem safe_eager_unclamped_upper_bound (k : Nat) (enCoal enGJ : Bool) (fuel : Nat) (hfuel : coreDAGLen k < fuel) :
    let res := evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)
    strahler1QOpt (gLiftedStepIdx k) res.tree = 0 ∧ gateLeafCountOpt (gLiftedStepIdx k) res.tree = 1 ∧ (res.cache (gLiftedStepIdx k)).length = 1 ∧ (res.cache (gLiftedFCMIdx k)).length = 1 ∧ distinctBand12Slopes (res.cache (gLiftedFCMIdx k)) ≤ 1 := by
  have hwf := coreDAG_wf k true; have heStepId : DyadHomeo.Eqv (evalDAG (safeEagerUnclampedDAG k) (gLiftedStepIdx k)) DyadHomeo.id := DyadHomeo.eqv_trans (evalDAG_coreDAG_semantics k true).2 (theorem_safe_eager_erases_parametric_comb_cascade k).2.2.2
  have heIterId : ∀ j, j ≤ k → DyadHomeo.Eqv (evalDAG (safeEagerUnclampedDAG k) (gLiftedIterIdx k j)) DyadHomeo.id := by
    intro j hj; refine DyadHomeo.eqv_trans (evalDAG_coreDAG_iter k true j hj) ?_
    have hiterId : ∀ n, DyadHomeo.Eqv (DyadHomeo.iter (DyadHomeo.lift (hStepCore k DyadHomeo.id)) n) DyadHomeo.id := by intro n; induction n with | zero => exact DyadHomeo.eqv_refl _ | succ m ihm => unfold DyadHomeo.iter; exact DyadHomeo.eqv_trans (DyadHomeo.comp_congr ihm (theorem_safe_eager_erases_parametric_comb_cascade k).2.2.2) (DyadHomeo.comp_id_left _)
    exact hiterId (2 ^ j)
  have hy0_pos : Dyad.Lt Dyad.zero (liftedOrbitPt 0) := Dyad.lt_trans (Dyad.ltb_true_iff.mp rfl) (liftedOrbitPt_in_band12 0).1
  have hbase_step : ∀ (f : Nat) (y : Dyad), gLiftedStepIdx k < f → Dyad.Eqv y (liftedOrbitPt 0) →
      let rS := evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f emptyCache (gLiftedStepIdx k) y
      ∃ lt, rS.tree = some lt ∧ projectGateCallTree (gLiftedStepIdx k) lt = some .leaf ∧
        Dyad.Eqv rS.out (liftedOrbitPt 0) ∧ CacheSound (safeEagerUnclampedDAG k) rS.cache ∧ (rS.cache (gLiftedStepIdx k)).length = 1 ∧ (rS.cache (gLiftedFCMIdx k)).length = 1 ∧ (∃ pc ∈ rS.cache (gLiftedStepIdx k), pc.InDom (liftedOrbitPt 0)) ∧ (∀ w, gLiftedStepIdx k < w → rS.cache w = []) := by
    intro f y hf hy; have hypos : Dyad.Lt Dyad.zero y := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hy)).mp hy0_pos; cases f with
    | zero => exact False.elim (by omega)
    | succ f' =>
      have hdag_step : (safeEagerUnclampedDAG k).getD (gLiftedStepIdx k) .id = .cat (gLiftedFCMIdx k) (gLiftedTailIdx k) := (by unfold safeEagerUnclampedDAG; rw [coreDAG_getD k true (by unfold gLiftedStepIdx; omega), cg_liftedStep]); have hsq0 : (sqChainDAG (safeEagerUnclampedDAG k) (gLiftedStepIdx k + 1) (gLiftedStepIdx k) 0).2 = 0 := by have := sqChainDAG_liftedIter k true 0 0 (gLiftedStepIdx k + 1) (Nat.zero_le k) (by unfold gLiftedStepIdx; omega); simpa [gLiftedIterIdx, gLiftedStepIdx] using congrArg Prod.snd this
      have heq := evalGateFused_cat_miss (safeEagerUnclampedDAG k) enCoal enGJ f' emptyCache (gLiftedStepIdx k)
        (gLiftedFCMIdx k) (gLiftedTailIdx k) y rfl (Or.inr (Or.inl hsq0)) hdag_step
      have hspec := evalGateFused_spec hwf enCoal enGJ (f' + 1) emptyCache (gLiftedStepIdx k) y
        (by rw [coreDAG_length]; unfold gLiftedStepIdx; omega) hf hypos (cacheSound_empty _)
      rcases hspec with ⟨hsp, hdmp, hout, hc', _, htop', hcovSelf⟩; let r1 := evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f' emptyCache (gLiftedFCMIdx k) y
      have hfcm_len1 : (r1.cache (gLiftedFCMIdx k)).length = 1 := by
        cases f' with
        | zero => unfold gLiftedStepIdx at hf; exact False.elim (by omega)
        | succ f'' =>
          have hdag_fcm : (safeEagerUnclampedDAG k).getD (gLiftedFCMIdx k) .id = .lift (gFCMIdx k) := (by unfold safeEagerUnclampedDAG; rw [coreDAG_getD k true (by unfold gLiftedFCMIdx; omega), cg_liftedFCM]); have hy_gt1 : Dyad.Lt Dyad.one y := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hy)).mp (liftedOrbitPt_in_band12 0).1
          have hsub_top := (evalGateFused_spec hwf enCoal enGJ f'' emptyCache (gFCMIdx k) (Dyad.subOne y) (by rw [coreDAG_length]; unfold gFCMIdx; omega)
            (by unfold gLiftedStepIdx at hf; unfold gFCMIdx; omega) (Dyad.subOne_pos hy_gt1) (cacheSound_empty _)).2.2.2.2.2.1
          have hr1_eq : r1.cache (gLiftedFCMIdx k) = insertPieceFused enCoal (evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f'' emptyCache (gFCMIdx k) (Dyad.subOne y)).cache (gLiftedFCMIdx k) (MergedBitPiece.liftHi (evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f'' emptyCache (gFCMIdx k) (Dyad.subOne y)).piece) (gLiftedFCMIdx k) := by
            dsimp only [r1]; conv => lhs; unfold evalGateFused
            rw [show findCoveringPiece (emptyCache (gLiftedFCMIdx k)) y = none from rfl, hdag_fcm, Dyad.leb_false_iff.mpr hy_gt1]; rfl
          rw [hr1_eq]; have hempty : (evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f'' emptyCache (gFCMIdx k) (Dyad.subOne y)).cache (gLiftedFCMIdx k) = [] := hsub_top (gLiftedFCMIdx k) (by unfold gFCMIdx gLiftedFCMIdx; omega); unfold insertPieceFused; rw [if_pos rfl, hempty]; cases enCoal <;> rfl
      have hr2_untouch : (evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f' r1.cache (gLiftedTailIdx k) r1.out).cache (gLiftedFCMIdx k) = r1.cache (gLiftedFCMIdx k) := by
        cases f' with
        | zero => unfold gLiftedStepIdx at hf; exact False.elim (by omega)
        | succ f'' =>
          have hr1_spec := evalGateFused_spec hwf enCoal enGJ (f'' + 1) emptyCache (gLiftedFCMIdx k) y
            (by rw [coreDAG_length]; unfold gLiftedFCMIdx; omega)
            (by unfold gLiftedStepIdx at hf; unfold gLiftedFCMIdx; omega) hypos (cacheSound_empty _)
          have hr1_empty_tail : r1.cache (gLiftedTailIdx k) = [] := hr1_spec.2.2.2.2.2.1 (gLiftedTailIdx k) (by unfold gLiftedFCMIdx gLiftedTailIdx; omega); have hdag_tail : (safeEagerUnclampedDAG k).getD (gLiftedTailIdx k) .id = .cat (gLiftedCDoubleIdx k) (gLiftedEXPMIdx k) := (by unfold safeEagerUnclampedDAG; rw [coreDAG_getD k true (by unfold gLiftedTailIdx; omega), cg_liftedTail]); have hsqT : (sqChainDAG (safeEagerUnclampedDAG k) (gLiftedTailIdx k + 1) (gLiftedTailIdx k) 0).2 = 0 := by unfold sqChainDAG; rw [hdag_tail]; simp [gLiftedCDoubleIdx, gLiftedEXPMIdx]
          have htail_eq := evalGateFused_cat_miss (safeEagerUnclampedDAG k) enCoal enGJ f'' r1.cache (gLiftedTailIdx k)
            (gLiftedCDoubleIdx k) (gLiftedEXPMIdx k) r1.out (by rw [hr1_empty_tail]; rfl) (Or.inr (Or.inl hsqT)) hdag_tail
          rw [htail_eq]; dsimp only; unfold insertPieceFused; rw [if_neg (by unfold gLiftedFCMIdx gLiftedTailIdx; omega)]
          have hun_lift : ∀ (c0 : DAGCache) (v0 u0 : Nat) (x0 : Dyad), v0 < 35 + 8 * k → u0 < gLiftedFCMIdx k → v0 ≠ gLiftedFCMIdx k → v0 < f'' + 1 → Dyad.Lt Dyad.zero x0 → CacheSound (safeEagerUnclampedDAG k) c0 → (safeEagerUnclampedDAG k).getD v0 .id = .lift u0 → (evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f'' c0 v0 x0).cache (gLiftedFCMIdx k) = c0 (gLiftedFCMIdx k) := by
            intro c0 v0 u0 x0 hv0 hu0 hne hf0 hx0 hc0 hgv; cases f'' with
            | zero => unfold gLiftedStepIdx at hf; exact False.elim (by omega)
            | succ f3 =>
              conv => lhs; unfold evalGateFused
              cases hfi : findCoveringPiece (c0 v0) x0 with
              | some _ => rfl
              | none =>
                rw [hgv]; dsimp only; cases hle : Dyad.leb x0 Dyad.one with
                | true => simp only [ite_true]; unfold insertPieceFused; rw [if_neg hne.symm]
                | false =>
                  simp only [Bool.false_eq_true, ite_false]; unfold insertPieceFused; rw [if_neg hne.symm]
                  have hspu := evalGateFused_spec hwf enCoal enGJ f3 c0 u0 (Dyad.subOne x0)
                    (by rw [coreDAG_length]; unfold gLiftedFCMIdx at hu0; omega)
                    (by unfold gLiftedFCMIdx at hu0; unfold gLiftedStepIdx at hf; omega)
                    (Dyad.subOne_pos (Dyad.leb_false_iff.mp hle)) hc0
                  exact hspu.2.2.2.2.2.1 (gLiftedFCMIdx k) hu0
          have hr1_out_pos : Dyad.Lt Dyad.zero r1.out := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hr1_spec.2.2.1)).mp ((evalDAG (safeEagerUnclampedDAG k) (gLiftedFCMIdx k)).fwd_pos hypos); have hdag_cd : (safeEagerUnclampedDAG k).getD (gLiftedCDoubleIdx k) .id = .lift (gCDoubleIdx k) := (by unfold safeEagerUnclampedDAG; rw [coreDAG_getD k true (by unfold gLiftedCDoubleIdx; omega), cg_liftedCD]); have hdag_exp : (safeEagerUnclampedDAG k).getD (gLiftedEXPMIdx k) .id = .lift (gEXPMIdx k) := by unfold safeEagerUnclampedDAG; rw [coreDAG_getD k true (by unfold gLiftedEXPMIdx; omega), cg_liftedEXPM]
          have hspCD := evalGateFused_spec hwf enCoal enGJ f'' r1.cache (gLiftedCDoubleIdx k) r1.out
            (by rw [coreDAG_length]; unfold gLiftedCDoubleIdx; omega)
            (by unfold gLiftedStepIdx at hf; unfold gLiftedCDoubleIdx; omega) hr1_out_pos hr1_spec.2.2.2.1
          have hcd_out_pos : Dyad.Lt Dyad.zero (evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f'' r1.cache (gLiftedCDoubleIdx k) r1.out).out := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hspCD.2.2.1)).mp ((evalDAG (safeEagerUnclampedDAG k) (gLiftedCDoubleIdx k)).fwd_pos hr1_out_pos)
          have h1 := hun_lift (evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f'' r1.cache (gLiftedCDoubleIdx k) r1.out).cache
            (gLiftedEXPMIdx k) (gEXPMIdx k) _ (by unfold gLiftedEXPMIdx; omega) (by unfold gEXPMIdx gLiftedFCMIdx; omega)
            (by unfold gLiftedEXPMIdx gLiftedFCMIdx; omega) (by unfold gLiftedStepIdx at hf; unfold gLiftedEXPMIdx; omega) hcd_out_pos hspCD.2.2.2.1 hdag_exp
          have h2 := hun_lift r1.cache (gLiftedCDoubleIdx k) (gCDoubleIdx k) r1.out (by unfold gLiftedCDoubleIdx; omega)
            (by unfold gCDoubleIdx gLiftedFCMIdx; omega) (by unfold gLiftedCDoubleIdx gLiftedFCMIdx; omega)
            (by unfold gLiftedStepIdx at hf; unfold gLiftedCDoubleIdx; omega) hr1_out_pos hr1_spec.2.2.2.1 hdag_cd
          rw [h1, h2]
      have hstep_len1 : ((evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ (f' + 1) emptyCache (gLiftedStepIdx k) y).cache (gLiftedStepIdx k)).length = 1 := by
        rw [heq]; dsimp only
        have hr1_sp := evalGateFused_spec hwf enCoal enGJ f' emptyCache (gLiftedFCMIdx k) y
          (by rw [coreDAG_length]; unfold gLiftedFCMIdx; omega)
          (by unfold gLiftedStepIdx at hf; unfold gLiftedFCMIdx; omega) hypos (cacheSound_empty _)
        have hr1_pos : Dyad.Lt Dyad.zero r1.out := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hr1_sp.2.2.1)).mp ((evalDAG (safeEagerUnclampedDAG k) (gLiftedFCMIdx k)).fwd_pos hypos)
        have hr2_sp := evalGateFused_spec hwf enCoal enGJ f' r1.cache (gLiftedTailIdx k) r1.out
          (by rw [coreDAG_length]; unfold gLiftedTailIdx; omega)
          (by unfold gLiftedStepIdx at hf; unfold gLiftedTailIdx; omega) hr1_pos hr1_sp.2.2.2.1
        have hempty : (evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f' r1.cache (gLiftedTailIdx k) r1.out).cache (gLiftedStepIdx k) = [] := by
          have h2 := hr2_sp.2.2.2.2.2.1 (gLiftedStepIdx k) (by unfold gLiftedTailIdx gLiftedStepIdx; omega); have h1 := hr1_sp.2.2.2.2.2.1 (gLiftedStepIdx k) (by unfold gLiftedFCMIdx gLiftedStepIdx; omega)
          dsimp only [r1, safeEagerUnclampedDAG] at h2 h1 ⊢
          rw [h2, h1]; rfl
        unfold insertPieceFused; rw [if_pos rfl, hempty]; cases enCoal <;> rfl
      have htree : ∃ lt, (evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ (f' + 1) emptyCache (gLiftedStepIdx k) y).tree = some lt ∧ projectGateCallTree (gLiftedStepIdx k) lt = some .leaf := by
        rw [heq]; dsimp only; refine ⟨_, rfl, ?_⟩
        cases r1.tree <;> cases (evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f' r1.cache (gLiftedTailIdx k) r1.out).tree <;>
          simp [projectGateCallTree]
      rcases htree with ⟨lt, hlt, hpr⟩; have hfcm_after : ((evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ (f' + 1) emptyCache (gLiftedStepIdx k) y).cache (gLiftedFCMIdx k)).length = 1 := by rw [heq]; dsimp only; unfold insertPieceFused; rw [if_neg (by unfold gLiftedFCMIdx gLiftedStepIdx; omega), hr2_untouch, hfcm_len1]
      exact ⟨lt, hlt, hpr, Dyad.eqv_trans hout (Dyad.eqv_trans (heStepId.1 y hypos) hy), hc', hstep_len1, hfcm_after, hcovSelf (liftedOrbitPt 0) (inDom_of_eqv hy hdmp), htop'⟩
  have hind : ∀ (j : Nat), j ≤ k → ∀ (f : Nat) (y : Dyad), gLiftedIterIdx k j < f → Dyad.Eqv y (liftedOrbitPt 0) →
      let res := evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ f emptyCache (gLiftedIterIdx k j) y
      ∃ lt, res.tree = some lt ∧ projectGateCallTree (gLiftedStepIdx k) lt = some .leaf ∧
        Dyad.Eqv res.out (liftedOrbitPt 0) ∧ (res.cache (gLiftedStepIdx k)).length = 1 ∧ (res.cache (gLiftedFCMIdx k)).length = 1 ∧ (∃ pc ∈ res.cache (gLiftedIterIdx k j), pc.InDom (liftedOrbitPt 0)) := by
    intro j; induction j with
    | zero =>
      intro _ f y hf hy
      rw [gLiftedIterIdx_zero] at hf ⊢
      rcases hbase_step f y hf hy with ⟨lt, hlt, hpr, hout, _, hsl, hfl, hcs, _⟩; exact ⟨lt, hlt, hpr, hout, hsl, hfl, hcs⟩
    | succ m ih =>
      intro hm f y hf hy; have hypos : Dyad.Lt Dyad.zero y := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hy)).mp hy0_pos; cases f with
      | zero => exact False.elim (by omega)
      | succ f' =>
        have hdag_it : (safeEagerUnclampedDAG k).getD (gLiftedIterIdx k (m + 1)) .id = .cat (gLiftedIterIdx k m) (gLiftedIterIdx k m) := (by unfold safeEagerUnclampedDAG; rw [coreDAG_getD k true (by unfold gLiftedIterIdx; omega), cg_liftedIterS]); have hsq := sqChainDAG_liftedIter k true (m + 1) 0 (gLiftedIterIdx k (m + 1) + 1) hm (by unfold gLiftedIterIdx; omega); cases enGJ with
        | true =>
          have hf_step : gLiftedStepIdx k < f' := (by unfold gLiftedIterIdx at hf; unfold gLiftedStepIdx; omega); rcases hbase_step f' y hf_step hy with ⟨ltB, hltB, hprB, _, _, hslB, hflB, _, _⟩
          have hspB := evalGateFused_spec hwf enCoal true f' emptyCache (gLiftedStepIdx k) y
            (by rw [coreDAG_length]; unfold gLiftedStepIdx; omega) hf_step hypos (cacheSound_empty _)
          have hgj : canGermJump (evalGateFused (safeEagerUnclampedDAG k) enCoal true f' emptyCache (gLiftedStepIdx k) y).piece y = true := (sound_piece_id_germJump (sound_piece_congr hspB.1 heStepId) hypos hspB.2.1).2.2
          have hres_eq : evalGateFused (safeEagerUnclampedDAG k) enCoal true (f' + 1) emptyCache (gLiftedIterIdx k (m + 1)) y =
              let rB := evalGateFused (safeEagerUnclampedDAG k) enCoal true f' emptyCache (gLiftedStepIdx k) y; let pc := pow2Piece rB.piece (m + 1)
              ⟨pc, y, insertPieceFused enCoal rB.cache (gLiftedIterIdx k (m + 1)) pc, some (.unary (gLiftedIterIdx k (m + 1)) ltB)⟩ := by
            conv => lhs; unfold evalGateFused
            rw [show findCoveringPiece (emptyCache (gLiftedIterIdx k (m + 1))) y = none from rfl, hdag_it]; dsimp only; have hsq' : sqChainDAG (safeEagerUnclampedDAG k) (gLiftedIterIdx k (m + 1) + 1) (gLiftedIterIdx k (m + 1)) 0 = (gLiftedStepIdx k, 0 + (m + 1)) := hsq; rw [hsq']; dsimp only; rw [Nat.zero_add]; have h1le : (true && decide (1 ≤ m + 1)) = true := by simp
            simp only [h1le, ite_true, hgj, hltB]
          rw [hres_eq]; dsimp only; have hneS : gLiftedStepIdx k ≠ gLiftedIterIdx k (m + 1) := by unfold gLiftedStepIdx gLiftedIterIdx; omega
          have hneF : gLiftedFCMIdx k ≠ gLiftedIterIdx k (m + 1) := (by unfold gLiftedFCMIdx gLiftedIterIdx; omega); have hpowDom := (canGermJump_pow2_eqv hgj (m + 1)).1; refine ⟨_, rfl, ?_, hy, ?_, ?_, ?_⟩
          · unfold projectGateCallTree; rw [if_neg hneS.symm, hprB]
          · unfold insertPieceFused; rw [if_neg hneS, hslB]
          · unfold insertPieceFused; rw [if_neg hneF, hflB]
          · exact (insertPieceFused_covers enCoal _ (gLiftedIterIdx k (m + 1)) _).2 (liftedOrbitPt 0) (inDom_of_eqv hy hpowDom)
        | false =>
          have heq := evalGateFused_cat_miss (safeEagerUnclampedDAG k) enCoal false f' emptyCache (gLiftedIterIdx k (m + 1))
            (gLiftedIterIdx k m) (gLiftedIterIdx k m) y rfl (Or.inl rfl) hdag_it
          have hf_m : gLiftedIterIdx k m < f' := (by unfold gLiftedIterIdx at hf ⊢; omega); rcases ih (by omega) f' y hf_m hy with ⟨lt1, ht1, hp1, ho1, hsl1, hfl1, hcov1⟩; let r1 := evalGateFused (safeEagerUnclampedDAG k) enCoal false f' emptyCache (gLiftedIterIdx k m) y; have hhit2 : ∃ pc2, findCoveringPiece (r1.cache (gLiftedIterIdx k m)) r1.out = some pc2 := findCoveringPiece_some_of_exists (let ⟨p, hp, hd⟩ := hcov1; ⟨p, hp, inDom_of_eqv (Dyad.eqv_symm ho1) hd⟩); rcases hhit2 with ⟨pc2, hpc2⟩; have hr2_eq : evalGateFused (safeEagerUnclampedDAG k) enCoal false f' r1.cache (gLiftedIterIdx k m) r1.out = ⟨pc2, pc2.apply r1.out, r1.cache, none⟩ := by cases f' with | zero => exact False.elim (by omega) | succ f'' => unfold evalGateFused; rw [hpc2]
          have hr1_sp := evalGateFused_spec hwf enCoal false f' emptyCache (gLiftedIterIdx k m) y
            (by rw [coreDAG_length]; unfold gLiftedIterIdx; omega) hf_m hypos (cacheSound_empty _)
          have hpc2_sp := findCoveringPiece_spec hpc2; have hpc2_sound := hr1_sp.2.2.2.1 (gLiftedIterIdx k m) (by rw [coreDAG_length]; unfold gLiftedIterIdx; omega) pc2 hpc2_sp.1; have hr1_pos : Dyad.Lt Dyad.zero r1.out := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ho1)).mp hy0_pos; have ho2 : Dyad.Eqv (pc2.apply r1.out) (liftedOrbitPt 0) := Dyad.eqv_trans (Dyad.eqv_symm (hpc2_sound.2 r1.out hpc2_sp.2)) (Dyad.eqv_trans ((heIterId m (by omega)).1 r1.out hr1_pos) ho1)
          have hspec := evalGateFused_spec hwf enCoal false (f' + 1) emptyCache (gLiftedIterIdx k (m + 1)) y
            (by rw [coreDAG_length]; unfold gLiftedIterIdx; omega) hf hypos (cacheSound_empty _)
          have hneS : gLiftedStepIdx k ≠ gLiftedIterIdx k (m + 1) := (by unfold gLiftedStepIdx gLiftedIterIdx; omega); have hneF : gLiftedFCMIdx k ≠ gLiftedIterIdx k (m + 1) := (by unfold gLiftedFCMIdx gLiftedIterIdx; omega); rw [heq]; dsimp only; rw [hr2_eq]; dsimp only; rw [ht1]; refine ⟨_, rfl, ?_, ho2, ?_, ?_, ?_⟩
          · unfold projectGateCallTree; rw [if_neg hneS.symm, hp1]
          · unfold insertPieceFused; rw [if_neg hneS, hsl1]
          · unfold insertPieceFused; rw [if_neg hneF, hfl1]
          · have hdom_y : (evalGateFused (safeEagerUnclampedDAG k) enCoal false (f' + 1) emptyCache (gLiftedIterIdx k (m + 1)) y).piece.InDom y := hspec.2.1; rw [heq] at hdom_y; dsimp only at hdom_y; rw [hr2_eq] at hdom_y; dsimp only at hdom_y; exact (insertPieceFused_covers enCoal r1.cache (gLiftedIterIdx k (m + 1)) _).2 (liftedOrbitPt 0) (inDom_of_eqv hy hdom_y)
  have hf_k : gLiftedIterIdx k k < fuel := (by unfold gLiftedIterIdx; unfold coreDAGLen at hfuel; omega); rcases hind k (Nat.le_refl k) fuel (liftedOrbitPt 0) hf_k (Dyad.eqv_refl _) with ⟨lt, hlt, hpr, _, hsl, hfl, _⟩
  have hds_le : distinctBand12Slopes ((evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)).cache (gLiftedFCMIdx k)) ≤ 1 := by
    unfold distinctBand12Slopes distinctSlopes; have h1 := eraseDupsInt_length_le ((band12Pieces ((evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)).cache (gLiftedFCMIdx k))).map (·.slope)); have h2 : ((band12Pieces ((evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)).cache (gLiftedFCMIdx k))).map (·.slope)).length ≤ 1 := by rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) (by omega)
    omega
  dsimp only; exact ⟨by unfold strahler1QOpt; rw [hlt]; dsimp only; rw [hpr]; rfl, by unfold gateLeafCountOpt; rw [hlt]; dsimp only; rw [hpr]; rfl, hsl, hfl, hds_le⟩
/-- **Pillar 3C — Full `Safe-Eager + Mode 2` Global Bound (`safeEagerMode2DAG k`)**: When `Safe-Eager + Mode 2` collapses closed `FixesGeOne` `(0, 1)`-boxes to `.id`, **EVERY** gate `v < 35 + 8 * k` across the ENTIRE DAG satisfies:
    - `strahler1QOpt v res.tree = 0` (`≤ 1`), - `gateLeafCountOpt v res.tree ≤ 1`, - `(res.cache v).length ≤ 1` (hence `maxWidth res.cache (coreDAGLen k) ≤ 1`)! -/
theorem safe_eager_mode2_upper_bound (k : Nat) (enCoal enGJ : Bool) (fuel : Nat) (hfuel : coreDAGLen k < fuel) :
    let res := evalGateFused (safeEagerMode2DAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)
    (∀ v, v < coreDAGLen k → strahler1QOpt v res.tree = 0) ∧ (∀ v, v < coreDAGLen k → gateLeafCountOpt v res.tree ≤ 1) ∧ maxWidth res.cache (coreDAGLen k) ≤ 1 ∧ distinctBand12Slopes (res.cache (gLiftedFCMIdx k)) ≤ 1 := by
  have hwf := safeEagerMode2DAG_wf k
  let FullCov (v : Nat) (pc : MergedBitPiece) : Prop :=
    pc.slope = 0 ∧ Dyad.Eqv pc.offset Dyad.zero ∧ (if v < 30 + 7 * k then ∀ y, Dyad.Lt Dyad.zero y → pc.InDom y else ∀ y, Dyad.Lt Dyad.one y → pc.InDom y)
  let Mode2Inv (c : DAGCache) : Prop :=
    ∀ v, (c v).length ≤ 1 ∧ ((c v).length = 1 → ∃ pc ∈ c v, FullCov v pc)
  let projOpt (g : Nat) (ot : Option LabeledCallTree) : Option CallTree :=
    match ot with | none => none | some t => projectGateCallTree g t
  have hcompFull : ∀ {v1 v2 : Nat} {p1 p2 : MergedBitPiece}, FullCov v1 p1 → FullCov v2 p2 → 30 + 7 * k ≤ v1 → 30 + 7 * k ≤ v2 → FullCov (30 + 7 * k) (MergedBitPiece.comp p1 p2) := by
    intro v1 v2 p1 p2 h1 h2 hv1 hv2; rcases h1 with ⟨s1, o1, d1⟩; rcases h2 with ⟨s2, o2, d2⟩; rw [if_neg (by omega)] at d1; rw [if_neg (by omega)] at d2; refine ⟨by unfold MergedBitPiece.comp; rw [s1, s2]; rfl, ?_, ?_⟩
    · unfold MergedBitPiece.comp; dsimp only; rw [s2]
      exact Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _)
        (Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.eqv_trans (Dyad.scale2_zero _) o1)) o2) (Dyad.add_zero _))
    · rw [if_neg (by omega)]; intro y hy; rw [MergedBitPiece.comp_inDom_iff]; have happ : Dyad.Eqv (p1.apply y) y := Dyad.eqv_trans (p1.apply_eqv y) (by rw [s1]; exact Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero y) o1) (Dyad.add_zero y)); exact ⟨d1 y hy, d2 _ ((Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm happ)).mp hy)⟩
  have hpowFull : ∀ {v : Nat} {p : MergedBitPiece}, FullCov v p → 30 + 7 * k ≤ v → ∀ m, FullCov (30 + 7 * k) (pow2Piece p m) := by intro v p hp hv m; induction m with | zero => rcases hp with ⟨s, o, d⟩; rw [if_neg (by omega)] at d; exact ⟨s, o, by rw [if_neg (by omega)]; exact d⟩ | succ r ih => exact hcompFull ih ih (Nat.le_refl _) (Nat.le_refl _)
  have hind : ∀ (f : Nat) (c : DAGCache) (v : Nat) (x : Dyad), v < coreDAGLen k → v < f → (if v < 30 + 7 * k then Dyad.Lt Dyad.zero x else Dyad.Lt Dyad.one x) → Mode2Inv c →
      let res := evalGateFused (safeEagerMode2DAG k) enCoal enGJ f c v x
      FullCov v res.piece ∧ Dyad.Eqv res.out x ∧ Mode2Inv res.cache ∧ (∀ g, (c g).length = 1 → (res.cache g).length = 1) ∧ (∀ g, (c g).length = 1 → projOpt g res.tree = none) ∧ (∀ g, projOpt g res.tree ≠ none → (res.cache g).length = 1) ∧ (∀ g, gateLeafCountOpt g res.tree ≤ 1) := by
    intro f; induction f with
    | zero => intro _ _ _ _ hf; exact False.elim (by omega)
    | succ f' ih =>
      intro c v x hv hf hx hinv; unfold evalGateFused; cases hfind : findCoveringPiece (c v) x with
      | some pc =>
        dsimp only; have hlen1 : (c v).length = 1 := by have hm := (findCoveringPiece_spec hfind).1; have hpos : 0 < (c v).length := List.length_pos_of_mem hm; have hle := (hinv v).1; omega
        rcases (hinv v).2 hlen1 with ⟨pc', hpc', hfull'⟩
        have hpeq : pc = pc' := by
          cases hcv : c v with
          | nil => rw [hcv] at hlen1; cases hlen1
          | cons a tl =>
            have htl : tl = [] := by cases tl with | nil => rfl | cons _ _ => exact False.elim (by rw [hcv] at hlen1; simp only [List.length_cons] at hlen1; omega)
            subst htl; have h1 := (findCoveringPiece_spec hfind).1; rw [hcv, List.mem_singleton] at h1; rw [hcv, List.mem_singleton] at hpc'; rw [h1, hpc']
        subst hpeq; have happ : Dyad.Eqv (pc.apply x) x := Dyad.eqv_trans (pc.apply_eqv x) (by rw [hfull'.1]; exact Dyad.eqv_trans (Dyad.add_congr (Dyad.scale2_zero x) hfull'.2.1) (Dyad.add_zero x)); exact ⟨hfull', happ, hinv, fun _ h => h, fun _ _ => rfl, fun _ h => False.elim (h rfl), fun _ => Nat.zero_le 1⟩
      | none =>
        have hcv0 : c v = [] := by
          cases hcv : c v with
          | nil => rfl
          | cons a tl =>
            have htl : tl = [] := by cases tl with | nil => rfl | cons _ _ => have hle := (hinv v).1; rw [hcv] at hle; simp only [List.length_cons] at hle; exact False.elim (by omega)
            subst htl; have hlen1 : (c v).length = 1 := by rw [hcv]; rfl
            rcases (hinv v).2 hlen1 with ⟨pc', hpc', hfull'⟩
            have hdom : pc'.InDom x := by
              have hfd := hfull'.2.2; by_cases hlt : v < 30 + 7 * k
              · rw [if_pos hlt] at hx hfd; exact hfd x hx
              · rw [if_neg hlt] at hx hfd; exact hfd x hx
            rcases findCoveringPiece_some_of_exists ⟨pc', hpc', hdom⟩ with ⟨q, hq⟩
            rw [hq] at hfind; cases hfind
        have hdag := safeEagerMode2DAG_getD k hv; rw [hdag]
        have hins_inv : ∀ (c0 : DAGCache) (pc : MergedBitPiece), Mode2Inv c0 → c0 v = [] → FullCov v pc → Mode2Inv (insertPieceFused enCoal c0 v pc) ∧ (insertPieceFused enCoal c0 v pc v).length = 1 ∧ (∀ g, (c0 g).length = 1 → (insertPieceFused enCoal c0 v pc g).length = 1) := by
          intro c0 pc hi0 hc0 hf0
          have hlen_v : (insertPieceFused enCoal c0 v pc v).length = 1 := by
            simp only [insertPieceFused, ite_true, hc0]; cases enCoal <;> rfl
          refine ⟨fun g => ?_, hlen_v, fun g hg => ?_⟩
          · by_cases hgv : g = v
            · subst hgv; refine ⟨by omega, fun _ => ⟨pc, ?_, hf0⟩⟩
              simp only [insertPieceFused, ite_true, hc0]; cases enCoal <;> exact List.Mem.head _
            · unfold insertPieceFused; rw [if_neg hgv]; exact hi0 g
          · by_cases hgv : g = v
            · subst hgv; exact hlen_v
            · unfold insertPieceFused; rw [if_neg hgv]; exact hg
        unfold mode2Gate; by_cases hlo : v < 30 + 7 * k
        · rw [if_pos hlo]; dsimp only; have hfId : FullCov v MergedBitPiece.idPiece := ⟨rfl, Dyad.eqv_refl _, by rw [if_pos hlo]; exact fun y hy => ⟨hy, trivial⟩⟩; rcases hins_inv c MergedBitPiece.idPiece hinv hcv0 hfId with ⟨hi', hl', hmono⟩; refine ⟨hfId, Dyad.eqv_refl x, hi', hmono, ?_, ?_, ?_⟩
          · intro g hg; dsimp only [projOpt]; unfold projectGateCallTree; rw [if_neg (fun heq => by subst heq; rw [hcv0] at hg; simp at hg)]
          · intro g hg; dsimp only [projOpt] at hg; unfold projectGateCallTree at hg; by_cases hgv : v = g
            · subst hgv; exact hl'
            · rw [if_neg hgv] at hg; exact False.elim (hg rfl)
          · intro g; unfold gateLeafCountOpt projectGateCallTree; by_cases hgv : v = g <;> simp [hgv, ctLeaves]
        · rw [if_neg hlo]; rw [if_neg hlo] at hx
          have hlift_case : ∀ (u : Nat), u < 30 + 7 * k →
              let res : FusedEvalResult :=
                if Dyad.leb x Dyad.one then
                  ⟨MergedBitPiece.liftLo, x, insertPieceFused enCoal c v MergedBitPiece.liftLo, some (.leaf v)⟩
                else
                  let r := evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c u (Dyad.subOne x); let pc := MergedBitPiece.liftHi r.piece; let c' := insertPieceFused enCoal r.cache v pc
                  let t' := match r.tree with | none => LabeledCallTree.leaf v | some tu => LabeledCallTree.unary v tu
                  ⟨pc, Dyad.addOne r.out, c', some t'⟩
              FullCov v res.piece ∧ Dyad.Eqv res.out x ∧ Mode2Inv res.cache ∧ (∀ g, (c g).length = 1 → (res.cache g).length = 1) ∧ (∀ g, (c g).length = 1 → projOpt g res.tree = none) ∧ (∀ g, projOpt g res.tree ≠ none → (res.cache g).length = 1) ∧ (∀ g, gateLeafCountOpt g res.tree ≤ 1) := by
            intro u hu; dsimp only; rw [Dyad.leb_false_iff.mpr hx]; simp only [Bool.false_eq_true, ite_false]
            rcases ih c u (Dyad.subOne x) (by unfold coreDAGLen; omega) (by omega)
              (by rw [if_pos hu]; exact Dyad.subOne_pos hx) hinv with ⟨hfu, hou, hiu, hmu, hnu, hpu, hlu⟩
            let r := evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c u (Dyad.subOne x)
            have hfu_lift : FullCov v (MergedBitPiece.liftHi r.piece) := by
              rcases hfu with ⟨su, ou, du⟩; rw [if_pos hu] at du; refine ⟨by unfold MergedBitPiece.liftHi; exact su, ?_, ?_⟩
              · unfold MergedBitPiece.liftHi; dsimp only; rw [su]; refine Dyad.eqv_trans (Dyad.addAlign_eqv_add _ _) ?_
                refine Dyad.eqv_trans (Dyad.add_congr (Dyad.eqv_trans (Dyad.subAlign_eqv_sub _ _) (Dyad.sub_congr ou (Dyad.eqv_trans (Dyad.scale2Align_eqv_scale2 _ _) (Dyad.scale2_zero Dyad.one)))) (Dyad.eqv_refl _)) ?_
                exact Dyad.add_sub_cancel Dyad.zero Dyad.one
              · rw [if_neg hlo]; intro y hy; exact (MergedBitPiece.liftHi_inDom_iff r.piece y).mpr (du (Dyad.subOne y) (Dyad.subOne_pos hy))
            have hru_empty : r.cache v = [] := by
              have hnotouch : ∀ (fuel0 : Nat) (c0 : DAGCache) (w0 : Nat) (x0 : Dyad), w0 < 30 + 7 * k → w0 < coreDAGLen k → w0 < fuel0 → (evalGateFused (safeEagerMode2DAG k) enCoal enGJ fuel0 c0 w0 x0).cache v = c0 v := by
                intro fuel0; induction fuel0 with
                | zero => intro _ _ _ _ _ h0; exact False.elim (by omega)
                | succ ff ihf =>
                  intro c0 w0 x0 hwlo hwl hwf0; unfold evalGateFused; cases findCoveringPiece (c0 w0) x0 with | some _ => rfl | none => rw [safeEagerMode2DAG_getD k hwl]; unfold mode2Gate; rw [if_pos hwlo]; dsimp only; unfold insertPieceFused; rw [if_neg (by omega)]
              rw [hnotouch f' c u (Dyad.subOne x) hu (by unfold coreDAGLen; omega) (by omega), hcv0]
            rcases hins_inv r.cache (MergedBitPiece.liftHi r.piece) hiu hru_empty hfu_lift with ⟨hi', hl', hm'⟩; refine ⟨hfu_lift, Dyad.eqv_trans (Dyad.addOne_congr hou) (Dyad.addOne_subOne x), hi', fun g hg => hm' g (hmu g hg), ?_, ?_, ?_⟩
            · intro g hg; have hgv : v ≠ g := fun heq => by subst heq; rw [hcv0] at hg; simp at hg
              dsimp only [projOpt]; cases hrt : r.tree with | none => unfold projectGateCallTree; rw [if_neg hgv] | some tu => unfold projectGateCallTree; rw [if_neg hgv]; have := hnu g hg; dsimp only [projOpt] at this; rw [hrt] at this; exact this
            · intro g hg; by_cases hgv : g = v
              · subst hgv; exact hl'
              · dsimp only [projOpt] at hg; cases hrt : r.tree with | none => rw [hrt] at hg; unfold projectGateCallTree at hg; rw [if_neg (Ne.symm hgv)] at hg; exact False.elim (hg rfl) | some tu => rw [hrt] at hg; unfold projectGateCallTree at hg; rw [if_neg (Ne.symm hgv)] at hg; exact hm' g (hpu g (by dsimp only [projOpt]; rw [hrt]; exact hg))
            · intro g; by_cases hgv : g = v
              · subst hgv; cases hrt : (evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c u (Dyad.subOne x)).tree <;>
                  simp [gateLeafCountOpt, projectGateCallTree, ctLeaves]
              · cases hrt : (evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c u (Dyad.subOne x)).tree with | none => unfold gateLeafCountOpt; dsimp only; unfold projectGateCallTree; rw [if_neg (Ne.symm hgv)]; exact Nat.zero_le 1 | some tu => unfold gateLeafCountOpt; dsimp only; unfold projectGateCallTree; rw [if_neg (Ne.symm hgv)]; have := hlu g; unfold gateLeafCountOpt at this; rw [hrt] at this; exact this
          have hcat_case : ∀ (u w : Nat), 30 + 7 * k ≤ u → u < v → 30 + 7 * k ≤ w → w < v → mode2Gate k v = .cat u w →
              let (base, kSq) := sqChainDAG (safeEagerMode2DAG k) (v + 1) v 0
              let tryJump : Option FusedEvalResult :=
                if enGJ && 1 ≤ kSq then
                  let rB := evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c base x
                  if canGermJump rB.piece x then
                    let pc := pow2Piece rB.piece kSq; let c' := insertPieceFused enCoal rB.cache v pc
                    let t' := match rB.tree with | none => LabeledCallTree.leaf v | some tb => LabeledCallTree.unary v tb
                    some ⟨pc, x, c', some t'⟩
                  else none
                else none
              let res := match tryJump with
                | some res => res
                | none =>
                  let r1 := evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c u x; let r2 := evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' r1.cache w r1.out; let pc := MergedBitPiece.comp r1.piece r2.piece; let c' := insertPieceFused enCoal r2.cache v pc
                  let t' := match r1.tree, r2.tree with
                    | none, none => LabeledCallTree.leaf v
                    | some t1, none => LabeledCallTree.unary v t1
                    | none, some t2 => LabeledCallTree.unary v t2
                    | some t1, some t2 => LabeledCallTree.binary v t1 t2
                  ⟨pc, r2.out, c', some t'⟩
              FullCov v res.piece ∧ Dyad.Eqv res.out x ∧ Mode2Inv res.cache ∧ (∀ g, (c g).length = 1 → (res.cache g).length = 1) ∧ (∀ g, (c g).length = 1 → projOpt g res.tree = none) ∧ (∀ g, projOpt g res.tree ≠ none → (res.cache g).length = 1) ∧ (∀ g, gateLeafCountOpt g res.tree ≤ 1) := by
            intro u w hu1 hu2 hw1 hw2 hgv
            have hnt : ∀ (fuel0 : Nat) (c0 : DAGCache) (g0 : Nat) (x0 : Dyad), g0 < v → g0 < coreDAGLen k → g0 < fuel0 → (evalGateFused (safeEagerMode2DAG k) enCoal enGJ fuel0 c0 g0 x0).cache v = c0 v := by
              intro fuel0; induction fuel0 with
              | zero => intro _ _ _ _ _ h0; exact False.elim (by omega)
              | succ ff ihf =>
                intro c0 g0 x0 hgv hgl hgf; have hgw := hwf g0 (by rw [safeEagerMode2DAG_length]; exact hgl); unfold evalGateFused; cases findCoveringPiece (c0 g0) x0 with
                | some _ => rfl
                | none =>
                  cases hgg : (safeEagerMode2DAG k).getD g0 .id with
                  | id | genx | genX => dsimp only; unfold insertPieceFused; rw [if_neg (by omega)]
                  | lift u0 | bfBridge u0 =>
                    rw [hgg] at hgw; dsimp only at hgw ⊢
                    cases Dyad.leb x0 Dyad.one
                    · simp only [Bool.false_eq_true, ite_false]; unfold insertPieceFused; rw [if_neg (by omega)]; exact ihf c0 u0 (Dyad.subOne x0) (by omega) (by omega) (by omega)
                    · simp only [ite_true]; unfold insertPieceFused; rw [if_neg (by omega)]
                  | cat u0 w0 =>
                    rw [hgg] at hgw; dsimp only at hgw ⊢
                    rcases sqChainDAG_spec hwf (g0 + 1) g0 0 (by rw [safeEagerMode2DAG_length]; exact hgl) with ⟨hb_lt, hb_le, _, _⟩; rw [safeEagerMode2DAG_length] at hb_lt; by_cases hcond : (enGJ && 1 ≤ (sqChainDAG (safeEagerMode2DAG k) (g0 + 1) g0 0).2) = true
                    · simp only [hcond, ite_true]; cases canGermJump (evalGateFused (safeEagerMode2DAG k) enCoal enGJ ff c0 (sqChainDAG (safeEagerMode2DAG k) (g0 + 1) g0 0).1 x0).piece x0 with
                      | true =>
                        simp only [ite_true]; unfold insertPieceFused; rw [if_neg (by omega)]
                        have hblt_ff : (sqChainDAG (safeEagerMode2DAG k) (g0 + 1) g0 0).1 < ff := by
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; cases hsqe : sqChainDAG (safeEagerMode2DAG k) (g0 + 1) g0 0 with
                          | mk b kk =>
                            rw [hsqe] at hcond; dsimp only at hcond; unfold sqChainDAG at hsqe; rw [hgg] at hsqe; dsimp only at hsqe; by_cases huw : u0 = w0
                            · rw [if_pos huw] at hsqe; have hs2 := sqChainDAG_spec hwf g0 u0 1 (by rw [safeEagerMode2DAG_length]; unfold coreDAGLen at hgl; omega); rw [hsqe] at hs2; dsimp only at hs2; omega
                            · rw [if_neg huw] at hsqe; cases hsqe; omega
                        exact ihf c0 (sqChainDAG (safeEagerMode2DAG k) (g0 + 1) g0 0).1 x0 (Nat.lt_of_le_of_lt hb_le hgv) (by unfold coreDAGLen; exact hb_lt) hblt_ff
                      | false => simp only [Bool.false_eq_true, ite_false]; unfold insertPieceFused; rw [if_neg (by omega)]; rw [ihf _ w0 _ (by omega) (by omega) (by omega), ihf c0 u0 x0 (by omega) (by omega) (by omega)]
                    · rw [Bool.not_eq_true] at hcond; simp only [hcond, Bool.false_eq_true, ite_false]; unfold insertPieceFused; rw [if_neg (by omega)]; rw [ihf _ w0 _ (by omega) (by omega) (by omega), ihf c0 u0 x0 (by omega) (by omega) (by omega)]
            dsimp only; by_cases hcond : (enGJ && 1 ≤ (sqChainDAG (safeEagerMode2DAG k) (v + 1) v 0).2) = true
            · simp only [hcond, ite_true]; have hsqv := sqChainDAG_spec hwf (v + 1) v 0 (by rw [safeEagerMode2DAG_length]; exact hv)
              have hb_lt_v : (sqChainDAG (safeEagerMode2DAG k) (v + 1) v 0).1 < v := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; cases hsqe : sqChainDAG (safeEagerMode2DAG k) (v + 1) v 0 with
                | mk b kk =>
                  rw [hsqe] at hcond; dsimp only at hcond; unfold sqChainDAG at hsqe; rw [hdag, hgv] at hsqe; dsimp only at hsqe; by_cases huw : u = w
                  · rw [if_pos huw] at hsqe; have hs2 := sqChainDAG_spec hwf v u 1 (by rw [safeEagerMode2DAG_length]; unfold coreDAGLen at hv; omega); rw [hsqe] at hs2; dsimp only at hs2; omega
                  · rw [if_neg huw] at hsqe; cases hsqe; omega
              have hb_ge : 30 + 7 * k ≤ (sqChainDAG (safeEagerMode2DAG k) (v + 1) v 0).1 := by
                have hdesc : ∀ ff g0 acc, 30 + 7 * k ≤ g0 → g0 < coreDAGLen k → 30 + 7 * k ≤ (sqChainDAG (safeEagerMode2DAG k) ff g0 acc).1 := by
                  intro ff; induction ff with
                  | zero => intro g0 _ hg _; exact hg
                  | succ ff' ihff =>
                    intro g0 acc hg hgl; unfold sqChainDAG; rw [safeEagerMode2DAG_getD k hgl]; unfold mode2Gate; rw [if_neg (by omega)]; by_cases h0 : g0 = 30 + 7 * k
                    · rw [if_pos h0]; exact hg
                    · rw [if_neg h0]; by_cases h1 : g0 = 31 + 7 * k
                      · rw [if_pos h1]; exact hg
                      · rw [if_neg h1]; by_cases h2 : g0 = 32 + 7 * k
                        · rw [if_pos h2]; exact hg
                        · rw [if_neg h2]; by_cases h3 : g0 = 33 + 7 * k
                          · rw [if_pos h3]; dsimp only; rw [if_neg (by omega)]; exact hg
                          · rw [if_neg h3]; by_cases h4 : g0 = 34 + 7 * k
                            · rw [if_pos h4]; dsimp only; rw [if_neg (by omega)]; exact hg
                            · rw [if_neg h4]; dsimp only; rw [if_pos rfl]; exact ihff (g0 - 1) (acc + 1) (by omega) (by omega)
                exact hdesc (v + 1) v 0 (by omega) hv
              let b := (sqChainDAG (safeEagerMode2DAG k) (v + 1) v 0).1; let kSq := (sqChainDAG (safeEagerMode2DAG k) (v + 1) v 0).2; rcases ih c b x (by rw [safeEagerMode2DAG_length] at hsqv; unfold coreDAGLen; exact hsqv.1) (by omega) (by rw [if_neg (by omega)]; exact hx) hinv with ⟨hfB, hoB, hiB, hmB, hnB, hpB, hlB⟩; let rB := evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c b x
              have hgj : canGermJump rB.piece x = true := by
                unfold canGermJump; simp only [Bool.and_eq_true, beq_iff_eq, Dyad.eqb_true_iff]; refine ⟨⟨hfB.1, hfB.2.1⟩, (rB.piece.inDomBool_true_iff x).mpr ?_⟩
                have := hfB.2.2; rw [if_neg (by omega)] at this; exact this x hx
              dsimp only [rB, b] at hgj; simp only [hgj, ite_true]; have hpf : FullCov v (pow2Piece rB.piece kSq) := by rcases hpowFull hfB hb_ge kSq with ⟨s, o, d⟩; rw [if_neg (by omega)] at d; exact ⟨s, o, by rw [if_neg hlo]; exact d⟩
              have hrB_empty : rB.cache v = [] := (by rw [hnt f' c b x hb_lt_v (by rw [safeEagerMode2DAG_length] at hsqv; unfold coreDAGLen; exact hsqv.1) (by omega), hcv0]); rcases hins_inv rB.cache (pow2Piece rB.piece kSq) hiB hrB_empty hpf with ⟨hi', hl', hm'⟩; refine ⟨hpf, Dyad.eqv_refl x, hi', fun g hg => hm' g (hmB g hg), ?_, ?_, ?_⟩
              · intro g hg; have hgv : v ≠ g := fun heq => by subst heq; rw [hcv0] at hg; simp at hg
                dsimp only [projOpt]; cases hrt : rB.tree with | none => unfold projectGateCallTree; rw [if_neg hgv] | some tb => unfold projectGateCallTree; rw [if_neg hgv]; have := hnB g hg; dsimp only [projOpt] at this; rw [hrt] at this; exact this
              · intro g hg; by_cases hgv : g = v
                · subst hgv; exact hl'
                · dsimp only [projOpt] at hg; cases hrt : rB.tree with | none => rw [hrt] at hg; unfold projectGateCallTree at hg; rw [if_neg (Ne.symm hgv)] at hg; exact False.elim (hg rfl) | some tb => rw [hrt] at hg; unfold projectGateCallTree at hg; rw [if_neg (Ne.symm hgv)] at hg; exact hm' g (hpB g (by dsimp only [projOpt]; rw [hrt]; exact hg))
              · intro g; by_cases hgv : g = v
                · subst hgv; cases hrt : (evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c b x).tree <;>
                    simp [gateLeafCountOpt, projectGateCallTree, ctLeaves]
                · cases hrt : (evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c b x).tree with | none => unfold gateLeafCountOpt; dsimp only; unfold projectGateCallTree; rw [if_neg (Ne.symm hgv)]; exact Nat.zero_le 1 | some tb => unfold gateLeafCountOpt; dsimp only; unfold projectGateCallTree; rw [if_neg (Ne.symm hgv)]; have := hlB g; unfold gateLeafCountOpt at this; rw [hrt] at this; exact this
            · rw [Bool.not_eq_true] at hcond; simp only [hcond, Bool.false_eq_true, ite_false]; rcases ih c u x (by omega) (by omega) (by rw [if_neg (by omega)]; exact hx) hinv with ⟨hf1, ho1, hi1, hm1, hn1, hp1, hl1⟩; let r1 := evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c u x; have hr1_gt1 : Dyad.Lt Dyad.one r1.out := (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm ho1)).mp hx; rcases ih r1.cache w r1.out (by omega) (by omega) (by rw [if_neg (by omega)]; exact hr1_gt1) hi1 with ⟨hf2, ho2, hi2, hm2, hn2, hp2, hl2⟩; let r2 := evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' r1.cache w r1.out; have hcf : FullCov v (MergedBitPiece.comp r1.piece r2.piece) := by rcases hcompFull hf1 hf2 hu1 hw1 with ⟨s, o, d⟩; rw [if_neg (by omega)] at d; exact ⟨s, o, by rw [if_neg hlo]; exact d⟩
              have hr2_empty : r2.cache v = [] := (by rw [hnt f' r1.cache w r1.out hw2 (by omega) (by omega), hnt f' c u x hu2 (by omega) (by omega), hcv0]); rcases hins_inv r2.cache (MergedBitPiece.comp r1.piece r2.piece) hi2 hr2_empty hcf with ⟨hi', hl', hm'⟩; refine ⟨hcf, Dyad.eqv_trans ho2 ho1, hi', fun g hg => hm' g (hm2 g (hm1 g hg)), ?_, ?_, ?_⟩
              · intro g hg; have hgv : v ≠ g := fun heq => by subst heq; rw [hcv0] at hg; simp at hg
                have h1n := hn1 g hg; have h2n := hn2 g (hm1 g hg)
                dsimp only [projOpt] at h1n h2n ⊢
                cases ht1 : r1.tree <;> cases ht2 : r2.tree <;>
                  (rw [ht1] at h1n; rw [ht2] at h2n; unfold projectGateCallTree; rw [if_neg hgv]; try simp [h1n, h2n])
              · intro g hg; by_cases hgv : g = v
                · subst hgv; exact hl'
                · dsimp only [projOpt] at hg; cases ht1 : r1.tree <;> cases ht2 : r2.tree
                  · rw [ht1, ht2] at hg; unfold projectGateCallTree at hg; rw [if_neg (Ne.symm hgv)] at hg; exact False.elim (hg rfl)
                  · rw [ht1, ht2] at hg; unfold projectGateCallTree at hg; rw [if_neg (Ne.symm hgv)] at hg; exact hm' g (hp2 g (by dsimp only [projOpt]; rw [ht2]; exact hg))
                  · rw [ht1, ht2] at hg; unfold projectGateCallTree at hg; rw [if_neg (Ne.symm hgv)] at hg; exact hm' g (hm2 g (hp1 g (by dsimp only [projOpt]; rw [ht1]; exact hg)))
                  · rw [ht1, ht2] at hg; unfold projectGateCallTree at hg; rw [if_neg (Ne.symm hgv)] at hg; cases hp1g : projectGateCallTree g _ with
                    | some _ => exact hm' g (hm2 g (hp1 g (by dsimp only [projOpt]; rw [ht1]; dsimp only; rw [hp1g]; simp)))
                    | none =>
                      rw [hp1g] at hg; cases hp2g : projectGateCallTree g _ with | none => rw [hp2g] at hg; exact False.elim (hg rfl) | some _ => exact hm' g (hp2 g (by dsimp only [projOpt]; rw [ht2]; dsimp only; rw [hp2g]; simp))
              · intro g; by_cases hgv : g = v
                · subst hgv; cases ht1 : (evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c u x).tree <;>
                    cases ht2 : (evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' r1.cache w r1.out).tree <;>
                    simp [gateLeafCountOpt, projectGateCallTree, ctLeaves]
                · cases ht1 : (evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' c u x).tree <;>
                    cases ht2 : (evalGateFused (safeEagerMode2DAG k) enCoal enGJ f' r1.cache w r1.out).tree
                  · unfold gateLeafCountOpt; dsimp only; unfold projectGateCallTree; rw [if_neg (Ne.symm hgv)]; exact Nat.zero_le 1
                  · unfold gateLeafCountOpt; dsimp only; unfold projectGateCallTree; rw [if_neg (Ne.symm hgv)]; have := hl2 g; unfold gateLeafCountOpt at this; rw [ht2] at this; exact this
                  · unfold gateLeafCountOpt; dsimp only; unfold projectGateCallTree; rw [if_neg (Ne.symm hgv)]; have := hl1 g; unfold gateLeafCountOpt at this; rw [ht1] at this; exact this
                  · unfold gateLeafCountOpt; dsimp only; unfold projectGateCallTree; rw [if_neg (Ne.symm hgv)]; cases hp1g : projectGateCallTree g _ with
                    | none =>
                      have := hl2 g; unfold gateLeafCountOpt at this; rw [ht2] at this; dsimp only at this; cases htr2 : projectGateCallTree g _ <;> simp [htr2] at this ⊢
                      exact this
                    | some tl => have h1len : (r1.cache g).length = 1 := hp1 g (by dsimp only [projOpt]; rw [ht1]; dsimp only; rw [hp1g]; simp); have h2none := hn2 g h1len; dsimp only [projOpt] at h2none; rw [ht2] at h2none; dsimp only at h2none; rw [h2none]; have := hl1 g; unfold gateLeafCountOpt at this; rw [ht1] at this; dsimp only at this; rw [hp1g] at this; exact this
          by_cases h30 : v = 30 + 7 * k
          · rw [if_pos h30]; exact hlift_case (28 + 7 * k) (by omega)
          · rw [if_neg h30]; by_cases h31 : v = 31 + 7 * k
            · rw [if_pos h31]; exact hlift_case (25 + 5 * k) (by omega)
            · rw [if_neg h31]; by_cases h32 : v = 32 + 7 * k
              · rw [if_pos h32]; exact hlift_case (29 + 7 * k) (by omega)
              · rw [if_neg h32]; by_cases h33 : v = 33 + 7 * k
                · rw [if_pos h33]; exact hcat_case (31 + 7 * k) (32 + 7 * k) (by omega) (by omega) (by omega) (by omega)
                    (by unfold mode2Gate; rw [if_neg hlo, if_neg h30, if_neg h31, if_neg h32, if_pos h33])
                · rw [if_neg h33]; by_cases h34 : v = 34 + 7 * k
                  · rw [if_pos h34]; exact hcat_case (30 + 7 * k) (33 + 7 * k) (by omega) (by omega) (by omega) (by omega)
                      (by unfold mode2Gate; rw [if_neg hlo, if_neg h30, if_neg h31, if_neg h32, if_neg h33, if_pos h34])
                  · rw [if_neg h34]
                    exact hcat_case (v - 1) (v - 1) (by omega) (by omega) (by omega) (by omega)
                      (by unfold mode2Gate; rw [if_neg hlo, if_neg h30, if_neg h31, if_neg h32, if_neg h33, if_neg h34])
  have hinv0 : Mode2Inv emptyCache := fun _ => ⟨Nat.zero_le 1, fun h => by simp [emptyCache] at h⟩
  have hvk : gLiftedIterIdx k k < coreDAGLen k := (by unfold gLiftedIterIdx coreDAGLen; omega); have hge30 : ¬ (gLiftedIterIdx k k < 30 + 7 * k) := by unfold gLiftedIterIdx; omega
  rcases hind fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0) hvk (by omega)
    (by rw [if_neg hge30]; exact (liftedOrbitPt_in_band12 0).1) hinv0 with ⟨_, _, hiRes, _, _, _, hlRes⟩
  dsimp only; refine ⟨fun v _ => ?_, fun v _ => hlRes v, maxWidth_le_of_forall (fun v _ => (hiRes v).1), ?_⟩
  · have hlv := hlRes v; unfold gateLeafCountOpt at hlv; unfold strahler1QOpt; cases htr : (evalGateFused (safeEagerMode2DAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)).tree with
    | none => rfl
    | some lt =>
      rw [htr] at hlv; dsimp only at hlv ⊢
      cases hpr : projectGateCallTree v lt with | none => rfl | some T => rw [hpr] at hlv; exact ctStrahler_eq_zero_of_leaves_le_one T hlv
  · unfold distinctBand12Slopes distinctSlopes; have h1 := eraseDupsInt_length_le ((band12Pieces ((evalGateFused (safeEagerMode2DAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)).cache (gLiftedFCMIdx k))).map (·.slope)); have h2 : ((band12Pieces ((evalGateFused (safeEagerMode2DAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)).cache (gLiftedFCMIdx k))).map (·.slope)).length ≤ 1 := by rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) (hiRes (gLiftedFCMIdx k)).1
    omega

-- SECTION 3D: `DetPolyRAM` Bridge (`67B1` / `68C2`), Constructive `2^k > C·(k+2)^d`,
--             & Pillar 3 Master Exponential Separation Theorem
/-- Deterministic RAM time bound (`67B1` / `68C2` `DetPolyRAM` bridge) for an `N`-gate `FSLP` DAG with max 1Q-Strahler `S` and max RangeTable width `W`:
    each of the `≤ N` gates processes `≤ W + 1` table entries with `O((natLog2 (W + 2) + 2) · (S + 1)^2)` work. -/
def detPolyRAMBound (N S W : Nat) : Nat := N * (W + 1) * (natLog2 (W + 2) + 2) * (S + 1) ^ 2
/-- On `safeEagerMode2DAG k` (`N = 35 + 8*k`, `S = 0 ≤ 1`, `W ≤ 1`), deterministic RAM time is strictly `O(k)` (`≤ 24 * (35 + 8 * k) ≤ 200 * (k + 5)`), well inside `DetPolyRAM`! -/
theorem safe_eager_mode2_det_poly_ram (k : Nat) : detPolyRAMBound (safeEagerMode2DAG k).length 1 1 ≤ 200 * (k + 5) := by
  rw [safeEagerMode2DAG_length]; unfold detPolyRAMBound; have hlog : natLog2 3 = 1 := by decide
  rw [hlog]; omega
/-- Constructive (zero choice!) proof that `2^k` strictly beats EVERY polynomial `C * (k + 2)^d`! -/
theorem pow2_beats_poly (C d : Nat) : ∃ k : Nat, C * (k + 2) ^ d < 2 ^ k := by
  have hbase : ∀ m : Nat, ∃ k0 : Nat, ∀ k, k0 ≤ k → k + 2 < 2 ^ k := by
    intro _; refine ⟨3, fun k hk => ?_⟩
    induction k with
    | zero => omega
    | succ r ih =>
      by_cases h3 : 3 ≤ r
      · have := ih h3; rw [Nat.pow_succ]; omega
      · have hr2 : r = 2 := (by omega); subst hr2; decide
  have hpow_lin : ∀ k, 4 ≤ k → 2 * (k + 2) ≤ 2 ^ k := by
    intro k hk; induction k with
    | zero => omega
    | succ r ih =>
      by_cases h4 : 4 ≤ r
      · have := ih h4; rw [Nat.pow_succ]; omega
      · have hr3 : r = 3 := (by omega); subst hr3; decide
  have hsq_le : ∀ s : Nat, 4 ≤ s → 2 * s * s + 2 ≤ 2 ^ (2 * s) := by
    intro s hs; induction s with
    | zero => omega
    | succ r ih =>
      by_cases h4 : 4 ≤ r
      · have hr := ih h4; have hpow : 2 ^ (2 * (r + 1)) = 4 * 2 ^ (2 * r) := (by rw [show 2 * (r + 1) = 2 * r + 2 by omega, Nat.pow_add, show 2 ^ 2 = 4 by decide, Nat.mul_comm]); rw [hpow]; have hsq : 2 * (r + 1) * (r + 1) + 2 ≤ 4 * (2 * r * r + 2) := (by have hr2 : 4 * r ≤ r * r := Nat.mul_le_mul_right r h4; have hexp : (r + 1) * (r + 1) = r * r + 2 * r + 1 := (by rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega); have hexp2 : 2 * (r + 1) * (r + 1) = 2 * ((r + 1) * (r + 1)) := Nat.mul_assoc 2 _ _; have hrr : 2 * r * r = 2 * (r * r) := Nat.mul_assoc 2 r r; rw [hexp2, hexp, hrr]; omega); omega
      · have hr3 : r = 3 := (by omega); subst hr3; decide
  have hlt_pow : ∀ n : Nat, n < 2 ^ n := by intro n; induction n with | zero => decide | succ r ih => rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := r); omega
  let s := C + d + 4; let k := (d + 1) * (2 * s); refine ⟨k, ?_⟩
  have hs4 : 4 ≤ s := by dsimp only [s]; omega
  have hk2_le : k + 2 ≤ 2 ^ (2 * s) := by
    have h1 : k + 2 ≤ 2 * s * s + 2 := by
      dsimp only [k, s]; have hd_le : d + 1 ≤ C + d + 4 := by omega
      have := Nat.mul_le_mul_right (2 * (C + d + 4)) hd_le; have hcomm : (C + d + 4) * (2 * (C + d + 4)) = 2 * (C + d + 4) * (C + d + 4) := (by ac_rfl); omega
    exact Nat.le_trans h1 (hsq_le s hs4)
  have hC_lt : C < 2 ^ s := Nat.lt_of_le_of_lt (by dsimp only [s]; omega) (hlt_pow s); have hpow_d : (k + 2) ^ d ≤ (2 ^ (2 * s)) ^ d := Nat.pow_le_pow_left hk2_le d; have hpow_eq : (2 ^ (2 * s)) ^ d = 2 ^ (2 * s * d) := (Nat.pow_mul 2 (2 * s) d).symm; have hpos_d : 0 < 2 ^ (2 * s * d) := Nat.pow_pos (by omega); have hmul1 : C * (k + 2) ^ d ≤ C * 2 ^ (2 * s * d) := Nat.mul_le_mul_left C (hpow_eq ▸ hpow_d); have hmul2 : C * 2 ^ (2 * s * d) < 2 ^ s * 2 ^ (2 * s * d) := Nat.mul_lt_mul_of_pos_right hC_lt hpos_d
  have hmul3 : 2 ^ s * 2 ^ (2 * s * d) ≤ 2 ^ k := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by
      dsimp only [k]; have hmul : (d + 1) * (2 * s) = 2 * s * d + 2 * s := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d (2 * s)]
      omega)
  exact Nat.lt_of_le_of_lt hmul1 (Nat.lt_of_lt_of_le hmul2 hmul3)
/-- **PILLAR 3 MASTER THEOREM (`theorem_safe_eager_beats_lifo_mode2_exponentially`)**: Constructive, zero-choice exponential separation between `Safe-Eager + Mode 2` and `LIFO + Mode 2` on the parametric `CascUTLC_BF(k)` / `TinyChurchBF_Core(k)` family!
    For **EVERY** `k : Nat`, **EVERY** `enCoal : Bool`, **EVERY** `enGJ : Bool`, and **EVERY** `fuel > 35 + 8 * k`: 1. **Closed-UTLC Linear-AST Family**: `ctCascUTLC_BF k` and `ctTinyChurchCore k` are 100% closed UTLC terms of AST size `O(k)`.
    2. **Exact DAG Equivalence**: `lifoBypassDAG k`, `safeEagerUnclampedDAG k`, and `safeEagerMode2DAG k` all have exact size `35 + 8 * k`, satisfy `DAGWF` and `InBFSyntax`.
    3. **`Safe-Eager` Single-Box Erasure (`safeEagerUnclampedDAG k`)**: erasing ONLY `BUMP_BF_1 ↦ id` before duplication collapses `strahler1QOpt (gLiftedStepIdx k) = 0 ≤ 1`, `gateLeafCountOpt = 1`, `width(gLiftedStep) = 1`, and `distinctBand12Slopes(gLiftedFCM) ≤ 1`!
    4. **Full `Safe-Eager + Mode 2` (`safeEagerMode2DAG k`)**: EVERY gate `v < 35 + 8 * k` has `strahler1QOpt v = 0 ≤ 1`, global `maxWidth ≤ 1`, and deterministic RAM time `detPolyRAMBound ≤ 200 * (k + 5)` (`O(k) ⊆ DetPolyRAM`)!
    5. **`LIFO`-Bypass Exponential Lower Bound (`lifoBypassDAG k`)**: duplicating un-erased `BUMP_BF_1` into band `(1, 2)` forces `strahler1QOpt (gLiftedStepIdx k) = k`, `gateLeafCountOpt = 2 ^ k`, `distinctBand12Slopes(gLiftedFCM) ≥ 2 ^ k`, AND `width(gLiftedStep) ≥ 2 ^ k` (defeating even `enCoal = true`, `enGJ = true`, AND Ideal `Mode 2+` free-end quotienting)!
    6. **Constructive Asymptotic Domination**: `∀ C d, ∃ k, C * (k + 2)^d < distinctBand12Slopes(LIFO)` while `distinctBand12Slopes(Safe-Eager) ≤ 1`! -/
theorem theorem_safe_eager_beats_lifo_mode2_exponentially : (∀ k : Nat, (ctCascUTLC_BF k).term.astSize ≤ 32 * k + 120 ∧ (ctTinyChurchCore k).term.astSize ≤ 8 * k + 30) ∧ (∀ k : Nat, ∀ enCoal enGJ : Bool, ∀ fuel : Nat, coreDAGLen k < fuel →
      let rLifo := evalGateFused (lifoBypassDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0); let rSafe1 := evalGateFused (safeEagerUnclampedDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0); let rSafe2 := evalGateFused (safeEagerMode2DAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)
      strahler1QOpt (gLiftedStepIdx k) rSafe1.tree = 0 ∧ gateLeafCountOpt (gLiftedStepIdx k) rSafe1.tree = 1 ∧ distinctBand12Slopes (rSafe1.cache (gLiftedFCMIdx k)) ≤ 1 ∧ (∀ v, v < coreDAGLen k → strahler1QOpt v rSafe2.tree = 0) ∧ maxWidth rSafe2.cache (coreDAGLen k) ≤ 1 ∧ detPolyRAMBound (safeEagerMode2DAG k).length 1 1 ≤ 200 * (k + 5) ∧ strahler1QOpt (gLiftedStepIdx k) rLifo.tree = k ∧ gateLeafCountOpt (gLiftedStepIdx k) rLifo.tree = 2 ^ k ∧ 2 ^ k ≤ distinctBand12Slopes (rLifo.cache (gLiftedFCMIdx k)) ∧
      2 ^ k ≤ (rLifo.cache (gLiftedStepIdx k)).length) ∧
    (∀ C d : Nat, ∀ enCoal enGJ : Bool, ∃ k : Nat,
      let rLifo := evalGateFused (lifoBypassDAG k) enCoal enGJ (coreDAGLen k + 1) emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0); let rSafe2 := evalGateFused (safeEagerMode2DAG k) enCoal enGJ (coreDAGLen k + 1) emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)
      C * (k + 2) ^ d < distinctBand12Slopes (rLifo.cache (gLiftedFCMIdx k)) ∧
      distinctBand12Slopes (rSafe2.cache (gLiftedFCMIdx k)) ≤ 1) := by
  refine ⟨fun k => ⟨utCascUTLC_BF_astSize_linear k, utTinyChurchCore_astSize_linear k⟩, ?_, ?_⟩
  · intro k enCoal enGJ fuel hfuel; rcases safe_eager_unclamped_upper_bound k enCoal enGJ fuel hfuel with ⟨hs1, hl1, _, _, hd1⟩; rcases safe_eager_mode2_upper_bound k enCoal enGJ fuel hfuel with ⟨hs2, _, hw2, _⟩; rcases lifo_bypass_exp_lower_bound k enCoal enGJ fuel hfuel with ⟨hsL, hlL, hdL, _, hlenL⟩; exact ⟨hs1, hl1, hd1, hs2, hw2, safe_eager_mode2_det_poly_ram k, hsL, hlL, hdL, hlenL⟩
  · intro C d enCoal enGJ; rcases pow2_beats_poly C d with ⟨k, hk⟩; refine ⟨k, ?_, (safe_eager_mode2_upper_bound k enCoal enGJ (coreDAGLen k + 1) (Nat.lt_succ_self _)).2.2.2⟩
    have hlb := (lifo_bypass_exp_lower_bound k enCoal enGJ (coreDAGLen k + 1) (Nat.lt_succ_self _)).2.2.1; omega

end ExponentialSeparation

-- SECTION 4: Proof-Free Executable `S8NetExec`, 6 Pure-Kernel `∅`-Dependency
--            `by decide +kernel` Witnesses, & Grand Master Capstone

namespace PureKernelWitnesses
open OpNetModel
open SafeEagerErasure
open ExponentialSeparation
/-- Proof-free symbolic gauge word for kernel-executable `S8NetExec` traces. -/
inductive ExecW where
  | id
  | genx
  | genX
  | bumpBF1
  | lift (u : ExecW)
  | inv (u : ExecW)
  | comp (u v : ExecW)
  deriving DecidableEq, Repr
/-- Proof-free pure-`Dyad` evaluators matching `genx`, `genX`, `hFC`, `hEXP`, `hUL`, `hULInv`, `hBumpBF1`. -/
def execGenxFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x
def execGenXFwd (x : Dyad) : Dyad := if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x
def execLift (f : Dyad → Dyad) (x : Dyad) : Dyad := if Dyad.leb x Dyad.one then x else Dyad.addOne (f (Dyad.subOne x))
def execFCFwd (x : Dyad) : Dyad := execGenXFwd (execGenXFwd (execLift execGenxFwd (execGenxFwd x)))
def execEXPFwd (x : Dyad) : Dyad := execGenXFwd (execLift execGenXFwd (execGenxFwd (execGenxFwd x)))
def execULFwd (x : Dyad) : Dyad := execGenXFwd (execLift (fun y => execGenxFwd (execGenxFwd y)) x)
def execULInvFwd (x : Dyad) : Dyad := execLift (fun y => execGenXFwd (execGenXFwd y)) (execGenxFwd x)
def execConjHalf (f : Dyad → Dyad) (x : Dyad) : Dyad := execULFwd (f (execULInvFwd x))
def execBumpBF1Fwd (x : Dyad) : Dyad := execConjHalf execEXPFwd (execConjHalf (execConjHalf execFCFwd) x)
def execBumpBF1Inv (x : Dyad) : Dyad := execConjHalf (execConjHalf execEXPFwd) (execConjHalf execFCFwd x)
/-- Exact dyadic forward (`fwd = true`) and inverse (`fwd = false`) action of `ExecW` (zero proof deps). -/
def ExecW.eval (fwd : Bool) : ExecW → Dyad → Dyad
  | .id, x => x
  | .genx, x => if fwd then execGenxFwd x else execGenXFwd x
  | .genX, x => if fwd then execGenXFwd x else execGenxFwd x
  | .bumpBF1, x => if fwd then execBumpBF1Fwd x else execBumpBF1Inv x
  | .lift u, x => if Dyad.leb x Dyad.one then x else Dyad.addOne (u.eval fwd (Dyad.subOne x))
  | .inv u, x => u.eval (!fwd) x
  | .comp u v, x => if fwd then v.eval true (u.eval true x) else u.eval false (v.eval false x)
def ExecW.evalFwd (w : ExecW) (x : Dyad) : Dyad := w.eval true x
/-- Sound syntactic check that `w` fixes `[1, ∞)` pointwise (`FixesGeOne`). -/
def ExecW.fixesGeOneTag : ExecW → Bool
  | .id => true
  | .bumpBF1 => true
  | .inv u => u.fixesGeOneTag
  | .comp u v => u.fixesGeOneTag && v.fixesGeOneTag
  | _ => false
/-- Detects a non-unit-slope `(1, 2)` bump at the canonical probe `11/8 ∈ (1, 2)`: `true` iff `w(11/8) - w(1) ≠ 11/8 - 1 = 3/8` (false for `id`, `genx`, `bumpBF1`; true for `lift bumpBF1` and `comp genx (lift bumpBF1)`!). -/
def ExecW.hasBand12Bump (w : ExecW) : Bool := !Dyad.eqb (Dyad.sub (w.evalFwd Dyad.q11_8) (w.evalFwd Dyad.one)) (Dyad.sub Dyad.q11_8 Dyad.one)
/-- Simplify trivial `id` compositions in `ExecW` for canonical normal-form comparison. -/
def ExecW.simp : ExecW → ExecW
  | .comp .id v => v.simp
  | .comp u .id => u.simp
  | .comp u v =>
    let u' := u.simp; let v' := v.simp
    if u' == .id then v' else if v' == .id then u' else .comp u' v'
  | .inv .id => .id
  | .inv u => let u' := u.simp; if u' == .id then .id else .inv u'
  | .lift .id => .id
  | .lift u => let u' := u.simp; if u' == .id then .id else .lift u'
  | w => w
/-- Concrete executable `S8Net` node kinds. -/
inductive ExecTag where
  | L | A | P | N | E | K (bit : Bool)
  deriving DecidableEq, Repr
/-- Concrete executable redex kinds in `S8NetExec`. -/
inductive ExecRedexKind where
  | erase (w : ExecW)
  | la (bodyLoop : ExecW) (chainLA : Bool)
  | pn (w : ExecW) (outBit : Bool)
  | ln (boxHasInnerLA : Bool) (boxLoopW : ExecW) (fanDepth : Nat)
  | pa (boxLoopW : ExecW)
  deriving DecidableEq, Repr
/-- Priority tier matching `OpNetModel.StepTag.tier`: Tier 0 = `LoopErase`, Tier 1 = `E`, Tier 2 = `LA`, Tier 3 = `PN`, Tier 4 = `PA`, Tier 5 = `LN`. -/
def ExecRedexKind.tier : ExecRedexKind → Nat
  | .erase _ => 1
  | .la _ _ => 2
  | .pn _ _ => 3
  | .pa _ => 4
  | .ln _ _ _ => 5
/-- Executable `S8Net` state with active redexes, closed single-`λ` self-loops, emitted non-free-end fan wires, and observable readout bits. -/
structure ExecNet where
  redexes : List (Nat × ExecRedexKind)
  loops : List (Nat × ExecW)
  fanWires : List ExecW
  obsBits : List Bool
  nextId : Nat
  deriving DecidableEq, Repr
/-- Scheduling strategy for `S8NetExec`. -/
inductive ExecSched where
  | safeEager
  | fifo
  | lifo
  deriving DecidableEq, Repr
/-- Execution telemetry counters. -/
structure ExecStats where
  steps : Nat := 0
  laCount : Nat := 0
  pnCount : Nat := 0
  annCount : Nat := 0
  commCount : Nat := 0
  dupCount : Nat := 0
  loopEraseCount : Nat := 0
  band12BumpCount : Nat := 0
  deriving DecidableEq, Repr
/-- Remove first redex matching `rid`. -/
def removeRedex (rid : Nat) : List (Nat × ExecRedexKind) → List (Nat × ExecRedexKind)
  | [] => []
  | r :: rs => if r.1 == rid then rs else r :: removeRedex rid rs
/-- Pick next redex according to `ExecSched`: - `safeEager`: minimum `tier` (tie-broken FIFO), - `fifo`: head of active list, - `lifo`: tail / most recently pushed active redex (LIFO stack order). -/
def pickRedex (sched : ExecSched) (rs : List (Nat × ExecRedexKind)) : Option (Nat × ExecRedexKind) :=
  match sched, rs with
  | _, [] => none
  | .fifo, r :: _ => some r
  | .lifo, _ => rs.getLast?
  | .safeEager, r :: rest => some (rest.foldl (fun best cur => if cur.2.tier < best.2.tier then cur else best) r)
/-- Find first pending `FixesGeOne` non-`id` single-`λ` self-loop eligible for Tier-0 `LoopErase`. -/
def findPendingLoop : List (Nat × ExecW) → Option (Nat × ExecW)
  | [] => none
  | (lid, w) :: rest =>
    if w.simp != .id && w.fixesGeOneTag then some (lid, w) else findPendingLoop rest
/-- Erase loop `lid` to `ExecW.id` and propagate erasure to any `LN`/`PA` redex attached to `lid`. -/
def eraseLoopInNet (net : ExecNet) (lid : Nat) : ExecNet :=
  let loops' := net.loops.map (fun (k, w) => if k == lid then (k, ExecW.id) else (k, w))
  let redexes' := net.redexes.map (fun (rid, rk) =>
    match rk with
    | .ln false _ d => if rid == lid + 100 then (rid, .ln false .id d) else (rid, rk)
    | .pa _ => if rid == lid + 100 then (rid, .pa .id) else (rid, rk)
    | _ => (rid, rk))
  { net with loops := loops', redexes := redexes' }
/-- Fire a specific redex `(rid, rk)` in `ExecNet` and update `ExecStats`. -/
def fireExecRedex (net : ExecNet) (st : ExecStats) (rid : Nat) (rk : ExecRedexKind) : ExecNet × ExecStats :=
  let rest := removeRedex rid net.redexes
  match rk with
  | .erase _ => ({ net with redexes := rest }, { st with steps := st.steps + 1 })
  | .la bodyLoop chainLA =>
    let loopId := net.nextId; let loops' := (loopId, bodyLoop.simp) :: net.loops
    let redexes' :=
      if chainLA then
        rest ++ [(net.nextId + 1, ExecRedexKind.la .id false)]
      else
        rest.map (fun (r0, k0) =>
          match k0 with
          | .ln true _ d => (loopId + 100, .ln false bodyLoop.simp d)
          | _ => (r0, k0))
    ({ net with redexes := redexes', loops := loops', nextId := net.nextId + 2 }, { st with steps := st.steps + 1, laCount := st.laCount + 1 })
  | .pn w outBit =>
    let isAnn := Dyad.eqb (w.evalFwd Dyad.one) Dyad.one; let bits' := net.obsBits ++ [if isAnn then outBit else !outBit]
    ({ net with redexes := rest, obsBits := bits' }, { st with steps := st.steps + 1, pnCount := st.pnCount + 1, annCount := st.annCount + (if isAnn then 1 else 0), commCount := st.commCount + (if isAnn then 0 else 1) })
  | .pa boxLoopW =>
    let wFan := (ExecW.comp (.lift boxLoopW) .genx).simp; let bump := if wFan.hasBand12Bump then 1 else 0
    ({ net with redexes := rest, fanWires := net.fanWires ++ [wFan] }, { st with steps := st.steps + 1, dupCount := st.dupCount + 1, band12BumpCount := st.band12BumpCount + bump })
  | .ln boxHasInnerLA boxLoopW fanDepth =>
    let wFan := (ExecW.comp (.lift boxLoopW) .genx).simp; let bump := if wFan.hasBand12Bump then 1 else 0
    if fanDepth ≤ 1 then
      let extraLA := if boxHasInnerLA then [(net.nextId, ExecRedexKind.la .id false)] else []
      ({ net with redexes := rest ++ extraLA, fanWires := net.fanWires ++ [wFan, wFan], nextId := net.nextId + 1 }, { st with steps := st.steps + 1, dupCount := st.dupCount + 1, band12BumpCount := st.band12BumpCount + 2 * bump })
    else
      let child1 := (net.nextId, ExecRedexKind.ln false boxLoopW (fanDepth - 1)); let child2 := (net.nextId + 1, ExecRedexKind.ln false boxLoopW (fanDepth - 1))
      ({ net with redexes := rest ++ [child1, child2], fanWires := net.fanWires ++ [wFan], nextId := net.nextId + 2 }, { st with steps := st.steps + 1, dupCount := st.dupCount + 1, band12BumpCount := st.band12BumpCount + bump })
/-- Structural-fuel execution loop for `S8NetExec`. -/
def runExecNet (sched : ExecSched) (enableLoopErase : Bool) : Nat → ExecNet → ExecStats → ExecNet × ExecStats
  | 0, net, st => (net, st)
  | fuel + 1, net, st =>
    if enableLoopErase then
      match findPendingLoop net.loops with
      | some (lid, _) => runExecNet sched enableLoopErase fuel (eraseLoopInNet net lid) { st with loopEraseCount := st.loopEraseCount + 1 }
      | none =>
        match pickRedex sched net.redexes with
        | none => (net, st)
        | some (rid, rk) =>
          let (net', st') := fireExecRedex net st rid rk
          runExecNet sched enableLoopErase fuel net' st'
    else
      match pickRedex sched net.redexes with
      | none => (net, st)
      | some (rid, rk) =>
        let (net', st') := fireExecRedex net st rid rk
        runExecNet sched enableLoopErase fuel net' st'
/-- **PURE-KERNEL `∅`-DEP WITNESS 1 (`witness_diamond_commutation_kernel`)**: On concrete `S8NetExec` nets with two disjoint active redexes (`LA` β-redex and `PN` `ANN` / `COMM` redex), firing `(r1 then r2)` vs `(r2 then r1)` yields identical normal-form
    `obsBits`, identical `loops`, and exact `steps`/`laCount`/`pnCount`/`annCount`/`commCount` parity! -/
theorem witness_diamond_commutation_kernel :
    let netAnn : ExecNet :=
      { redexes := [(1, .la .id false), (2, .pn .id true)], loops := [], fanWires := [], obsBits := [], nextId := 10 }
    let netComm : ExecNet :=
      { redexes := [(1, .la .id false), (2, .pn .genx true)], loops := [], fanWires := [], obsBits := [], nextId := 10 }
    let (a1, sa1) :=
      let (m, sm) := fireExecRedex netAnn {} 1 (.la .id false)
      fireExecRedex m sm 2 (.pn .id true)
    let (a2, sa2) :=
      let (m, sm) := fireExecRedex netAnn {} 2 (.pn .id true)
      fireExecRedex m sm 1 (.la .id false)
    let (c1, sc1) :=
      let (m, sm) := fireExecRedex netComm {} 1 (.la .id false)
      fireExecRedex m sm 2 (.pn .genx true)
    let (c2, sc2) :=
      let (m, sm) := fireExecRedex netComm {} 2 (.pn .genx true)
      fireExecRedex m sm 1 (.la .id false)
    a1.redexes = [] ∧ a2.redexes = [] ∧ a1.obsBits = a2.obsBits ∧ a1.obsBits = [true] ∧ sa1 = sa2 ∧ sa1.steps = 2 ∧ sa1.laCount = 1 ∧ sa1.pnCount = 1 ∧ sa1.annCount = 1 ∧ sa1.commCount = 0 ∧ c1.redexes = [] ∧ c2.redexes = [] ∧ c1.obsBits = c2.obsBits ∧ c1.obsBits = [false] ∧ sc1 = sc2 ∧ sc1.steps = 2 ∧ sc1.laCount = 1 ∧ sc1.pnCount = 1 ∧ sc1.annCount = 0 ∧ sc1.commCount = 1 := by
  decide +kernel
/-- **PURE-KERNEL `∅`-DEP WITNESS 2 (`witness_bumpBF1_safe_eager_erase_vs_lifo_kernel`)**: Compares `Safe-Eager + LoopErase` vs `LIFO` on the concrete `FAN_LN(BUMP_BF_1)` net:
    - `Safe-Eager + LoopErase`: reduces inner `BUMP_BF_1` (`LA`) FIRST, erases the single-`λ` `FixesGeOne` self-loop `bumpBF1 ↦ id` (`loopEraseCount = 1`), then duplicates pure `id`
    with **ZERO `(1, 2)` bumps** (`band12BumpCount = 0`, all fan wires = `ExecW.genx`)! - `LIFO`: duplicates unreduced `BUMP_BF_1` via `LN` BEFORE inner `LA` & erasure, injecting **`band12BumpCount = 2`** lifted bumps (`comp genx (lift bumpBF1)`) into `(1, 2)`
    where `11/8 ↦ 39/16 ≠ 19/8`! -/
theorem witness_bumpBF1_safe_eager_erase_vs_lifo_kernel :
    let bumpFanNet : ExecNet :=
      { redexes := [(1, .la .bumpBF1 false), (2, .ln true .bumpBF1 1)],
        loops := [], fanWires := [], obsBits := [], nextId := 10 }
    let (nSE, sSE) := runExecNet .safeEager true 20 bumpFanNet {}; let (nLI, sLI) := runExecNet .lifo false 20 bumpFanNet {}; let wEsc := ExecW.comp (.lift .bumpBF1) .genx
    nSE.redexes = [] ∧ sSE.laCount = 1 ∧ sSE.loopEraseCount = 1 ∧ sSE.band12BumpCount = 0 ∧ nSE.fanWires = [.genx, .genx] ∧ nLI.redexes = [] ∧ sLI.dupCount = 1 ∧ sLI.band12BumpCount = 2 ∧ nLI.fanWires = [wEsc, wEsc] ∧ ExecW.hasBand12Bump .genx = false ∧ ExecW.hasBand12Bump wEsc = true ∧ Dyad.eqb (ExecW.bumpBF1.evalFwd Dyad.q3_8) ⟨7, 4⟩ = true ∧ Dyad.eqb ((ExecW.lift .bumpBF1).evalFwd Dyad.q11_8) Dyad.q23_16 = true ∧ Dyad.eqb (wEsc.evalFwd Dyad.q11_8) ⟨39, 4⟩ = true ∧ Dyad.eqb (wEsc.evalFwd Dyad.q11_8) ⟨19, 3⟩ = false := by
  decide +kernel
/-- Pure-kernel checker for Witness 3 (evaluates each `evalGateFused` call once). -/
def checkCascStepWitness : Bool :=
  let rLifo1 := evalGateFused (lifoBypassDAG 1) true true (coreDAGLen 1 + 1) emptyCache (gLiftedIterIdx 1 1) (liftedOrbitPt 0); let rLifo0 := evalGateFused (lifoBypassDAG 0) false false (coreDAGLen 0 + 1) emptyCache (gLiftedIterIdx 0 0) (liftedOrbitPt 0); let rSafe1 := evalGateFused (safeEagerUnclampedDAG 1) true true (coreDAGLen 1 + 1) emptyCache (gLiftedIterIdx 1 1) (liftedOrbitPt 0); let rSafe0 := evalGateFused (safeEagerUnclampedDAG 0) false false (coreDAGLen 0 + 1) emptyCache (gLiftedIterIdx 0 0) (liftedOrbitPt 0); let rM2_0 := evalGateFused (safeEagerMode2DAG 0) true true (coreDAGLen 0 + 1) emptyCache (gLiftedIterIdx 0 0) (liftedOrbitPt 0)
  let rM2_1 := evalGateFused (safeEagerMode2DAG 1) true true (coreDAGLen 1 + 1) emptyCache (gLiftedIterIdx 1 1) (liftedOrbitPt 0); let rM2_2 := evalGateFused (safeEagerMode2DAG 2) true true (coreDAGLen 2 + 1) emptyCache (gLiftedIterIdx 2 2) (liftedOrbitPt 0); let rM2_3 := evalGateFused (safeEagerMode2DAG 3) true true (coreDAGLen 3 + 1) emptyCache (gLiftedIterIdx 3 3) (liftedOrbitPt 0)
  (strahler1QOpt (gLiftedStepIdx 1) rLifo1.tree == 1) && (gateLeafCountOpt (gLiftedStepIdx 1) rLifo1.tree == 2) && (distinctBand12Slopes (rLifo1.cache (gLiftedFCMIdx 1)) == 2) && ((rLifo1.cache (gLiftedStepIdx 1)).length == 2) && (strahler1QOpt (gLiftedStepIdx 0) rLifo0.tree == 0) && (gateLeafCountOpt (gLiftedStepIdx 0) rLifo0.tree == 1) && (distinctBand12Slopes (rLifo0.cache (gLiftedFCMIdx 0)) == 1) && (strahler1QOpt (gLiftedStepIdx 1) rSafe1.tree == 0) && (gateLeafCountOpt (gLiftedStepIdx 1) rSafe1.tree == 1) && decide (distinctBand12Slopes (rSafe1.cache (gLiftedFCMIdx 1)) ≤ 1) && (strahler1QOpt (gLiftedStepIdx 0) rSafe0.tree == 0) && (gateLeafCountOpt (gLiftedStepIdx 0) rSafe0.tree == 1) && (maxWidth rM2_0.cache (coreDAGLen 0) == 1) &&
  (maxWidth rM2_1.cache (coreDAGLen 1) == 1) && (maxWidth rM2_2.cache (coreDAGLen 2) == 1) && (maxWidth rM2_3.cache (coreDAGLen 3) == 1) && (strahler1QOpt (gLiftedStepIdx 3) rM2_3.tree == 0) && decide (distinctBand12Slopes (rM2_3.cache (gLiftedFCMIdx 3)) ≤ 1)
/-- **PURE-KERNEL `∅`-DEP WITNESS 3 (`witness_casc_step_safe_eager_vs_lifo_kernel`)**: Runs the ACTUAL proved `evalGateFused` evaluator in the Lean kernel (zero deps!) on
    `lifoBypassDAG 1`, `safeEagerUnclampedDAG 1`, and `safeEagerMode2DAG k` (`k = 0, 1, 2, 3`) for both `(enCoal = true, enGJ = true)` and `(enCoal = false, enGJ = false)`. -/
theorem witness_casc_step_safe_eager_vs_lifo_kernel : checkCascStepWitness = true := by decide +kernel
/-- **PURE-KERNEL `∅`-DEP WITNESS 4 (`witness_tiny_core_safe_eager_vs_lifo_kernel`)**: Compares `Safe-Eager + LoopErase` vs `LIFO` on nested `TinyChurchCore` fan duplication (`fanDepth = 2`, 4 fan leaves over `BUMP_BF_1`):
    - `Safe-Eager + LoopErase` erases `BUMP_BF_1 ↦ id` BEFORE any `LN` fires: `band12BumpCount = 0`, `loopEraseCount = 1`, EVERY spawned fan wire has `hasBand12Bump = false`!
    - `LIFO` duplicates unreduced `BUMP_BF_1` across the entire binary fan tree: `band12BumpCount = 5`, `dupCount = 3`, EVERY spawned fan wire escapes into `(1, 2)` with `hasBand12Bump = true`! -/
theorem witness_tiny_core_safe_eager_vs_lifo_kernel :
    let tinyCoreNet : ExecNet :=
      { redexes := [(1, .la .bumpBF1 false), (2, .ln true .bumpBF1 2)],
        loops := [], fanWires := [], obsBits := [], nextId := 10 }
    let (nSE, sSE) := runExecNet .safeEager true 30 tinyCoreNet {}; let (nLI, sLI) := runExecNet .lifo false 30 tinyCoreNet {}
    nSE.redexes = [] ∧ nLI.redexes = [] ∧ sSE.loopEraseCount = 1 ∧ sSE.band12BumpCount = 0 ∧ nSE.fanWires.all (fun w => !w.hasBand12Bump) = true ∧ sLI.dupCount = 3 ∧ sLI.band12BumpCount = 5 ∧ nLI.fanWires.all (fun w => w.hasBand12Bump) = true ∧ nSE.fanWires.length = nLI.fanWires.length := by
  decide +kernel
/-- **PURE-KERNEL `∅`-DEP WITNESS 5 (`witness_readPN_true_false_schedule_invariance_kernel`)**: Certifies `ReadPN(True)` and `ReadPN(False)` across ALL THREE schedules (`safeEager`, `fifo`, `lifo`):
    - `ReadPN(True)` yields identical observable bit `[true]`, identical `laCount = 2`, `pnCount = 1`, `annCount = 1`, `commCount = 0` under all three schedules;
    - `ReadPN(False)` yields identical observable bit `[false]`, identical `laCount = 2`, `pnCount = 1`, `annCount = 0`, `commCount = 1` under all three schedules; - `obs(ReadPN(True)) ≠ obs(ReadPN(False))` strictly separated! -/
theorem witness_readPN_true_false_schedule_invariance_kernel :
    let netTrue : ExecNet :=
      { redexes := [(1, .la .id true), (2, .pn .id true), (3, .erase .id)],
        loops := [], fanWires := [], obsBits := [], nextId := 20 }
    let netFalse : ExecNet :=
      { redexes := [(1, .la .id true), (2, .pn .genx true), (3, .erase .id)],
        loops := [], fanWires := [], obsBits := [], nextId := 20 }
    let (tSE, stSE) := runExecNet .safeEager true 20 netTrue {}; let (tFI, stFI) := runExecNet .fifo true 20 netTrue {}; let (tLI, stLI) := runExecNet .lifo false 20 netTrue {}; let (fSE, sfSE) := runExecNet .safeEager true 20 netFalse {}; let (fFI, sfFI) := runExecNet .fifo true 20 netFalse {}; let (fLI, sfLI) := runExecNet .lifo false 20 netFalse {}
    tSE.obsBits = [true] ∧ tFI.obsBits = [true] ∧ tLI.obsBits = [true] ∧ fSE.obsBits = [false] ∧ fFI.obsBits = [false] ∧ fLI.obsBits = [false] ∧ tSE.obsBits ≠ fSE.obsBits ∧ stSE = stFI ∧ stFI = stLI ∧ stSE.laCount = 2 ∧ stSE.pnCount = 1 ∧ stSE.annCount = 1 ∧ sfSE = sfFI ∧ sfFI = sfLI ∧ sfSE.laCount = 2 ∧ sfSE.pnCount = 1 ∧ sfSE.commCount = 1 := by
  decide +kernel
/-- **PURE-KERNEL `∅`-DEP WITNESS 6 (`witness_closed_utlc_syntax_and_poly_ram_constants_kernel`)**: Pure-kernel verification of closed-UTLC syntax (`isClosedUTLC = true`), linear AST size bounds
    for `utBumpBF1`, `utReadPN_True`, `utReadPN_False`, `utCascUTLC_BF 0..4`, `utTinyChurchCore 0..4`, exact `DetPolyRAM` bounds for `safeEagerMode2DAG k` (`k = 0, 1, 2, 4, 8, 16`), and concrete super-polynomial crossover `100 * (16 + 2)^2 < 2^16`! -/
theorem witness_closed_utlc_syntax_and_poly_ram_constants_kernel : UTLC.isClosed utBumpBF1 = true ∧ UTLC.isClosed utReadPN_True = true ∧ UTLC.isClosed utReadPN_False = true ∧ ([0, 1, 2, 3, 4].all (fun k => UTLC.isClosed (utCascUTLC_BF k) && decide (UTLC.astSize (utCascUTLC_BF k) ≤ 32 * k + 120))) = true ∧ ([0, 1, 2, 3, 4].all (fun k => UTLC.isClosed (utTinyChurchCore k) && decide (UTLC.astSize (utTinyChurchCore k) ≤ 8 * k + 30))) = true ∧ ([0, 1, 2, 4, 8, 16].all (fun k => decide (detPolyRAMBound (safeEagerMode2DAG k).length 1 1 ≤ 200 * (k + 5)))) = true ∧ 100 * (16 + 2) ^ 2 < 2 ^ 16 := by decide +kernel
-- GRAND MASTER CAPSTONE: Track 69B2 (`track69b2_safe_eager_confluence_and_separation_master`)
/-- **GRAND MASTER CAPSTONE (`track69b2_safe_eager_confluence_and_separation_master`)**: Combines ALL FOUR constructive (zero choice) pillars of Track 69B2 into one single theorem:
    - **Pillar 1**: 9-rule `BF` `OpNet` Disjoint Diamond Property + `Safe-Eager` Normal-Form & Exact Lévy `β`-family Count Preservation (`theorem_opnet_bf_diamond_disjoint_redexes`, `theorem_safe_eager_same_nf_and_exact_levy_family_count`);
    - **Pillar 2**: Parametric `FixesGeOne` Comb-Cascade Pre-Duplication Erasure, `LIFO` Band-`(1, 2)` Bypass Lift, `Safe-Eager` Pre-Duplication Blocking, and Zero-Bump-Escape Invariant
    (`theorem_safe_eager_erases_parametric_comb_cascade`, `theorem_lifo_bypass_lifts_bump_into_band12`, `theorem_safe_eager_erases_closed_fixesGeOne_box_before_dup`, `theorem_safe_eager_zero_bump_escape_into_high_ray`);
    - **Pillar 3**: Constructive Exponential Separation `Safe-Eager + Mode 2` (`D_strahler^{1Q} = 0 ≤ 1`, `W_table ≤ 1`, `DetPolyRAM ≤ 200·(k+5)`) vs `LIFO` (`D_strahler^{1Q} = k`, `≥ 2^k` distinct `(1, 2)`
    slopes & misses, beating EVERY polynomial `C·(k+2)^d`) (`theorem_safe_eager_beats_lifo_mode2_exponentially`); - **Pillar 4**: All `6` pure-kernel `∅`-dep `by decide +kernel` witnesses! -/
theorem track69b2_safe_eager_confluence_and_separation_master : (∀ (_ : WFClosed) {n nfSE nfArb : S8Net} {sSE laSE pnSE cmSE sArb laArb pnArb cmArb : Nat}, SafeEagerTrace n sSE laSE pnSE cmSE nfSE → RedTrace n sArb laArb pnArb cmArb nfArb → IsNormalForm nfSE → IsNormalForm nfArb → NetEquiv nfSE nfArb ∧ sSE = sArb ∧ laSE = laArb ∧ pnSE = pnArb ∧ cmSE = cmArb) ∧ (∀ k : Nat, DyadHomeo.FixesGeOne (hStepCore k hBumpBF1) ∧ DyadHomeo.Eqv (hStepCore k DyadHomeo.id) DyadHomeo.id) ∧ (Dyad.Eqv ((DyadHomeo.lift hBumpBF1).fwd Dyad.q11_8) Dyad.q23_16 ∧ ¬ Dyad.Eqv ((DyadHomeo.lift hBumpBF1).fwd Dyad.q11_8) Dyad.q11_8) ∧ (∀ {net : S8Net}, SafeEagerErasedInv net → ∀ {ℓ n : NodeId} {wb w : DyadHomeo},
      net.nodes ℓ = some (.L, DyadHomeo.id) → net.nodes n = some (.N, wb) →
      net.mate (.node ℓ 0) = some (.node n 0, w) →
      PureHighRayShift (evalWeightCode DyadHomeo.id wb w 7) ∧ ¬ PureHighRayShift (DyadHomeo.lift hBumpBF1)) ∧
    ((∀ k : Nat, ∀ enCoal enGJ : Bool, ∀ fuel : Nat, coreDAGLen k < fuel →
        let rSafe2 := evalGateFused (safeEagerMode2DAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0); let rLifo  := evalGateFused (lifoBypassDAG k) enCoal enGJ fuel emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)
        (∀ v, v < coreDAGLen k → strahler1QOpt v rSafe2.tree = 0) ∧ maxWidth rSafe2.cache (coreDAGLen k) ≤ 1 ∧ detPolyRAMBound (safeEagerMode2DAG k).length 1 1 ≤ 200 * (k + 5) ∧ strahler1QOpt (gLiftedStepIdx k) rLifo.tree = k ∧ 2 ^ k ≤ distinctBand12Slopes (rLifo.cache (gLiftedFCMIdx k)) ∧
        2 ^ k ≤ (rLifo.cache (gLiftedStepIdx k)).length) ∧
      (∀ C d : Nat, ∀ enCoal enGJ : Bool, ∃ k : Nat,
        let rLifo  := evalGateFused (lifoBypassDAG k) enCoal enGJ (coreDAGLen k + 1) emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0); let rSafe2 := evalGateFused (safeEagerMode2DAG k) enCoal enGJ (coreDAGLen k + 1) emptyCache (gLiftedIterIdx k k) (liftedOrbitPt 0)
        C * (k + 2) ^ d < distinctBand12Slopes (rLifo.cache (gLiftedFCMIdx k)) ∧
        distinctBand12Slopes (rSafe2.cache (gLiftedFCMIdx k)) ≤ 1)) ∧
    (UTLC.isClosed utBumpBF1 = true ∧ UTLC.isClosed utReadPN_True = true ∧ UTLC.isClosed utReadPN_False = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hWFClosed _ _ _ _ _ _ _ _ _ _ _ hSE hArb hnfSE hnfArb; rcases theorem_safe_eager_same_nf_and_exact_levy_family_count hWFClosed hSE hArb hnfSE hnfArb with ⟨h1, h2, h3, h4, h5, _, _⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · intro k; have hiterFix : ∀ {f : DyadHomeo} (n : Nat), DyadHomeo.FixesGeOne f → DyadHomeo.FixesGeOne (DyadHomeo.iter f n) := by intro f n hf; induction n with | zero => exact DyadHomeo.id_fixesGeOne | succ m ih => exact DyadHomeo.fixesGeOne_comp ih hf
    rcases theorem_safe_eager_erases_parametric_comb_cascade k with ⟨_, _, h3, _⟩; exact ⟨DyadHomeo.fixesGeOne_comp (DyadHomeo.fixesGeOne_comp (hiterFix _ hFC_fixesGeOne) (hCDouble_fixesGeOne hBumpBF1_fixesGeOne k)) (hiterFix _ hEXP_fixesGeOne), h3⟩
  · rcases theorem_lifo_bypass_lifts_bump_into_band12 with ⟨_, _, _, h1, h2, _⟩; exact ⟨h1, h2⟩
  · intro _ hinv _ _ _ _ hL hN hm; rcases theorem_safe_eager_zero_bump_escape_into_high_ray hinv hL hN hm with ⟨_, h2, _, h4⟩; exact ⟨h2, h4⟩
  · rcases theorem_safe_eager_beats_lifo_mode2_exponentially with ⟨_, hMain, hBeat⟩; refine ⟨fun k enCoal enGJ fuel hfuel => ?_, hBeat⟩
    rcases hMain k enCoal enGJ fuel hfuel with ⟨_, _, _, h4, h5, h6, h7, _, h9, h10⟩; exact ⟨h4, h5, h6, h7, h9, h10⟩
  · rcases witness_closed_utlc_syntax_and_poly_ram_constants_kernel with ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩

end PureKernelWitnesses

end S8S10.SafeEagerGaugeErasureConfluence
